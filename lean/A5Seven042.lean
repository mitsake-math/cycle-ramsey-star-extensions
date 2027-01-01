import A5Seven041
namespace A5.SevenCert
variable {p : Coloring} (h : Bad p)
include h
theorem c9323 (_x42 : ¬ p true 5 6) (_x2 : ¬ p false 0 2) (_x37 : ¬ p true 3 4) (_x23 : p true 0 2) (_x25 : ¬ p true 0 4) (_x32 : p true 1 6) (_x6 : p false 0 6) (_x14 : ¬ p false 2 5) (_x1 : ¬ p false 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : ¬ p true 3 5 := fun t => c9290 h _x23 _x32 t h1 h0 _x40 _x26 _x29
  have h3 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h4 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h5 : p true 3 6 := Classical.byContradiction (fun t => c9322 h t _x42 _x2 _x25 _x32 _x6 _x14 _x1 _x40 _x26 _x29)
  have h6 : ¬ p true 2 6 := fun t => c283 h _x26 h0 _x29 h5 t h1
  have h7 : ¬ p true 0 6 := fun t => c331 h t _x23 h1 h3 _x29 h5
  have h8 : ¬ p true 2 3 := fun t => c303 h _x26 h0 _x32 h5 t h1
  have h9 : ¬ p true 0 3 := fun t => c333 h t _x23 h1 h3 _x32 h5
  exact c1743 h h9 h8 _x37 h2 h7 h6 h4 _x42
theorem c9324 (_x42 : p true 5 6) (_x23 : p true 0 2) (_x25 : ¬ p true 0 4) (_x32 : p true 1 6) (_x35 : p true 2 5) (_x22 : p true 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 3 5 := fun t => c9290 h _x23 _x32 t _x35 _x22 _x40 _x26 _x29
  have h1 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h2 : ¬ p true 0 3 := fun t => c337 h t _x23 _x35 _x42 _x32 _x29
  have h3 : ¬ p true 2 3 := fun t => c325 h _x26 _x23 t _x29 _x32 _x42
  have h4 : ¬ p true 3 6 := fun t => c285 h _x23 _x22 _x29 t _x42 _x35
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c1643 h h2 h3 h0 h4 _x25 t _x40 h1)
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c1644 h h2 h3 h0 h4 _x25 t _x40 h1)
  exact c445 h _x26 _x23 h5 h6 _x32 _x42
theorem c9325 (_x37 : ¬ p true 3 4) (_x23 : p true 0 2) (_x25 : ¬ p true 0 4) (_x32 : p true 1 6) (_x6 : p false 0 6) (_x14 : ¬ p false 2 5) (_x1 : ¬ p false 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : ¬ p true 5 6 := fun t => c9324 h t _x23 _x25 _x32 h1 h0 _x40 _x26 _x29
  have h3 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h2)
  have h4 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h5 : p false 3 5 := Classical.byContradiction (fun t => c9321 h t _x6 _x14 _x1 _x40 _x26 _x29)
  have h6 : p false 1 2 := Classical.byContradiction (fun t => c9287 h t _x6 _x14 _x1 _x40 _x26 _x29)
  have h7 : ¬ p false 1 5 := fun t => c9208 h t _x6 _x14 _x1 _x40 _x26 _x29
  have h8 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h9 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h10 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h9)
  have h11 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h12 : p false 0 2 := Classical.byContradiction (fun t => c9323 h h2 t _x37 _x23 _x25 _x32 _x6 _x14 _x1 _x40 _x26 _x29)
  have h13 : ¬ p false 1 4 := fun t => c430 h _x6 h12 h6 t h8 h3
  have h14 : ¬ p false 1 3 := fun t => c310 h _x6 h12 h6 t h5 h3
  have h15 : ¬ p false 2 3 := fun t => c628 h h4 h12 t h5 h3 h10
  have h16 : ¬ p false 2 6 := fun t => c666 h h4 h12 t h3 h5 h11
  have h17 : ¬ p false 2 4 := fun t => c634 h _x6 h12 t h11 h5 h3
  have h18 : ¬ p false 1 6 := fun t => c440 h h4 h12 h6 t h3 h8
  exact c1162 h h14 h13 h7 h18 h15 h17 _x14 h16
theorem c9326 (_x23 : p true 0 2) (_x25 : ¬ p true 0 4) (_x32 : p true 1 6) (_x6 : p false 0 6) (_x14 : ¬ p false 2 5) (_x1 : ¬ p false 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c9321 h t _x6 _x14 _x1 _x40 _x26 _x29)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h5 : ¬ p true 5 6 := fun t => c9324 h t _x23 _x25 _x32 h2 h3 _x40 _x26 _x29
  have h6 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h5)
  have h7 : p true 3 4 := Classical.byContradiction (fun t => c9325 h t _x23 _x25 _x32 _x6 _x14 _x1 _x40 _x26 _x29)
  have h8 : ¬ p true 2 4 := fun t => c39 h _x26 h3 _x29 h7 t h2
  have h9 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h8)
  have h10 : ¬ p false 2 3 := fun t => c706 h _x6 h0 h9 t h1 h6
  have h11 : p true 2 3 := Classical.byContradiction (fun t => c12 h h10 t)
  have h12 : ¬ p true 3 6 := fun t => c303 h _x26 h3 _x32 t h11 h2
  have h13 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h12)
  have h14 : p false 0 2 := Classical.byContradiction (fun t => c9322 h h12 h5 t _x25 _x32 _x6 _x14 _x1 _x40 _x26 _x29)
  exact c638 h _x6 h14 h9 h4 h1 h13
theorem c9327 (_x25 : ¬ p true 0 4) (_x32 : p true 1 6) (_x6 : p false 0 6) (_x14 : ¬ p false 2 5) (_x1 : ¬ p false 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 5 := Classical.byContradiction (fun t => c9321 h t _x6 _x14 _x1 _x40 _x26 _x29)
  have h1 : p false 1 2 := Classical.byContradiction (fun t => c9287 h t _x6 _x14 _x1 _x40 _x26 _x29)
  have h2 : ¬ p false 1 5 := fun t => c9208 h t _x6 _x14 _x1 _x40 _x26 _x29
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h6 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h6)
  have h8 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h9 : ¬ p true 0 2 := fun t => c9326 h t _x25 _x32 _x6 _x14 _x1 _x40 _x26 _x29
  have h10 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h9)
  have h11 : ¬ p false 2 3 := fun t => c626 h _x6 h10 t h0 h5 h7
  have h12 : ¬ p false 1 3 := fun t => c72 h h8 h10 h1 t h0 h5
  have h13 : p true 2 3 := Classical.byContradiction (fun t => c12 h h11 t)
  have h14 : ¬ p true 3 6 := fun t => c303 h _x26 h4 _x32 t h13 h3
  have h15 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h14)
  have h16 : ¬ p false 2 4 := fun t => c638 h _x6 h10 t h5 h0 h15
  have h17 : ¬ p false 2 6 := fun t => c660 h h8 h10 t h15 h0 h5
  have h18 : p true 2 4 := Classical.byContradiction (fun t => c13 h h16 t)
  have h19 : p false 1 6 := Classical.byContradiction (fun t => c1172 h _x1 h12 h2 t h11 h16 _x14 h17)
  have h20 : ¬ p true 3 4 := fun t => c39 h _x26 h4 _x29 t h18 h3
  have h21 : ¬ p false 3 4 := fun t => c198 h h8 h10 h1 h19 h15 t
  exact c16 h h21 h20
theorem c9328 (_x18 : p false 3 6) (_x42 : ¬ p true 5 6) (_x2 : ¬ p false 0 2) (_x32 : p true 1 6) (_x6 : p false 0 6) (_x14 : ¬ p false 2 5) (_x1 : ¬ p false 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h3 : p true 0 4 := Classical.byContradiction (fun t => c9327 h t _x32 _x6 _x14 _x1 _x40 _x26 _x29)
  have h4 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h5 : ¬ p true 3 4 := fun t => c99 h h3 h4 h1 h2 _x29 t
  have h6 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h5)
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h8 : ¬ p true 3 5 := fun t => c9290 h h4 _x32 t h1 h7 _x40 _x26 _x29
  have h9 : p false 3 5 := Classical.byContradiction (fun t => c9321 h t _x6 _x14 _x1 _x40 _x26 _x29)
  have h10 : p false 1 2 := Classical.byContradiction (fun t => c9287 h t _x6 _x14 _x1 _x40 _x26 _x29)
  have h11 : ¬ p false 1 5 := fun t => c9208 h t _x6 _x14 _x1 _x40 _x26 _x29
  have h12 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h13 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h14 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h13)
  have h15 : p false 2 6 := Classical.byContradiction (fun t => c9259 h _x2 t _x32 h9 _x18 _x6 _x14 _x1 _x40 _x26 _x29)
  have h16 : ¬ p false 1 3 := fun t => c784 h t h10 h15 h14 h12 h9
  have h17 : ¬ p false 1 4 := fun t => c780 h t h10 h15 _x18 h9 h12
  have h18 : p true 1 4 := Classical.byContradiction (fun t => c9 h h17 t)
  have h19 : ¬ p true 2 6 := fun t => c473 h _x26 h3 h18 _x32 t h1
  have h20 : ¬ p true 2 3 := fun t => c133 h _x26 h3 h18 _x29 t h1
  have h21 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h20)
  have h22 : ¬ p false 1 6 := fun t => c746 h t h10 h21 h9 h12 h14
  have h23 : ¬ p false 0 4 := fun t => c724 h _x6 t h12 h9 h21 h15
  have h24 : ¬ p false 0 5 := fun t => c740 h _x6 t h12 h6 h21 h15
  have h25 : p false 0 3 := Classical.byContradiction (fun t => c882 h _x2 t h23 h24 h16 h17 h11 h22)
  have h26 : ¬ p false 2 4 := fun t => c670 h _x6 h25 h21 t h12 h0
  have h27 : p true 2 4 := Classical.byContradiction (fun t => c13 h h26 t)
  have h28 : ¬ p true 0 6 := fun t => c497 h t _x26 h1 h27 h18 _x32
  have h29 : ¬ p true 0 3 := fun t => c113 h h3 t _x29 h2 h1 h27
  exact c1743 h h29 h20 h5 h8 h28 h19 h13 _x42
theorem c9329 (_x42 : ¬ p true 5 6) (_x2 : ¬ p false 0 2) (_x32 : p true 1 6) (_x6 : p false 0 6) (_x14 : ¬ p false 2 5) (_x1 : ¬ p false 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c9327 h t _x32 _x6 _x14 _x1 _x40 _x26 _x29)
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h4 : ¬ p true 3 4 := fun t => c99 h h2 h3 h0 h1 _x29 t
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h6 : ¬ p true 3 5 := fun t => c9290 h h3 _x32 t h0 h5 _x40 _x26 _x29
  have h7 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h8 : ¬ p false 3 6 := fun t => c9328 h t _x42 _x2 _x32 _x6 _x14 _x1 _x40 _x26 _x29
  have h9 : p true 3 6 := Classical.byContradiction (fun t => c18 h h8 t)
  have h10 : ¬ p true 2 6 := fun t => c283 h _x26 h5 _x29 h9 t h0
  have h11 : ¬ p true 0 6 := fun t => c331 h t h3 h0 h1 _x29 h9
  have h12 : ¬ p true 2 3 := fun t => c303 h _x26 h5 _x32 h9 t h0
  have h13 : ¬ p true 0 3 := fun t => c333 h t h3 h0 h1 _x32 h9
  exact c1743 h h13 h12 h4 h6 h11 h10 h7 _x42
theorem c9330 (_x2 : ¬ p false 0 2) (_x32 : p true 1 6) (_x6 : p false 0 6) (_x14 : ¬ p false 2 5) (_x1 : ¬ p false 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c9327 h t _x32 _x6 _x14 _x1 _x40 _x26 _x29)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h4 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h5 : ¬ p true 3 5 := fun t => c9290 h h4 _x32 t h1 h2 _x40 _x26 _x29
  have h6 : p true 5 6 := Classical.byContradiction (fun t => c9329 h t _x2 _x32 _x6 _x14 _x1 _x40 _x26 _x29)
  have h7 : ¬ p true 0 3 := fun t => c337 h t h4 h1 h6 _x32 _x29
  have h8 : ¬ p true 2 3 := fun t => c325 h _x26 h4 t _x29 _x32 h6
  have h9 : ¬ p true 3 6 := fun t => c285 h h4 h2 _x29 t h6 h1
  exact c8923 h h0 h6 h8 h7 h1 h2 h5 h9 _x32 h4 _x40 h3
theorem c9331 (_x32 : p true 1 6) (_x6 : p false 0 6) (_x14 : ¬ p false 2 5) (_x1 : ¬ p false 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 5 := Classical.byContradiction (fun t => c9321 h t _x6 _x14 _x1 _x40 _x26 _x29)
  have h1 : p false 1 2 := Classical.byContradiction (fun t => c9287 h t _x6 _x14 _x1 _x40 _x26 _x29)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h4 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h6 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h6)
  have h8 : p true 0 4 := Classical.byContradiction (fun t => c9327 h t _x32 _x6 _x14 _x1 _x40 _x26 _x29)
  have h9 : p false 0 2 := Classical.byContradiction (fun t => c9330 h t _x32 _x6 _x14 _x1 _x40 _x26 _x29)
  have h10 : ¬ p false 2 3 := fun t => c626 h _x6 h9 t h0 h5 h7
  have h11 : ¬ p true 2 3 := fun t => c9298 h t h8 h9 _x32 h1 _x6 h2 h3 h4 _x26 _x29
  exact c12 h h10 h11
theorem c9332 (_x21 : p false 5 6) (_x37 : ¬ p true 3 4) (_x2 : ¬ p false 0 2) (_x25 : ¬ p true 0 4) (_x6 : p false 0 6) (_x14 : ¬ p false 2 5) (_x1 : ¬ p false 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h2 : ¬ p true 1 6 := fun t => c9331 h t _x6 _x14 _x1 _x40 _x26 _x29
  have h3 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h2)
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c9321 h t _x6 _x14 _x1 _x40 _x26 _x29)
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h6 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h7 : ¬ p false 1 3 := fun t => c604 h _x6 h6 h5 h4 t h3
  have h8 : p false 1 2 := Classical.byContradiction (fun t => c9287 h t _x6 _x14 _x1 _x40 _x26 _x29)
  have h9 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h10 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h9)
  have h11 : ¬ p false 2 3 := fun t => c746 h h3 h8 t h4 h5 h10
  have h12 : p true 2 3 := Classical.byContradiction (fun t => c12 h h11 t)
  have h13 : ¬ p false 1 5 := fun t => c9208 h t _x6 _x14 _x1 _x40 _x26 _x29
  have h14 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h15 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h16 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h17 : ¬ p false 2 4 := fun t => c754 h h3 h8 t h0 h4 _x21
  have h18 : p true 2 4 := Classical.byContradiction (fun t => c13 h h17 t)
  have h19 : p false 1 4 := Classical.byContradiction (fun t => c1186 h _x1 h7 t h13 _x2 h11 h17 _x14)
  have h20 : ¬ p false 0 3 := fun t => c574 h _x6 t h4 h5 h19 h3
  have h21 : ¬ p false 2 6 := fun t => c786 h h19 h8 t _x21 h4 h0
  have h22 : p true 0 3 := Classical.byContradiction (fun t => c3 h h20 t)
  have h23 : p true 2 6 := Classical.byContradiction (fun t => c15 h h21 t)
  have h24 : ¬ p true 1 4 := fun t => c111 h _x26 h22 _x29 t h18 h14
  have h25 : ¬ p true 3 6 := fun t => c283 h _x26 h15 _x29 t h23 h14
  have h26 : ¬ p true 0 6 := fun t => c373 h t _x26 h16 _x29 h12 h23
  exact c8361 h _x37 h26 h2 h25 _x40 h22 h24 h1 _x25 h16 _x29
theorem c9333 (_x42 : p true 5 6) (_x2 : ¬ p false 0 2) (_x8 : ¬ p false 1 3) (_x11 : p false 1 6) (_x17 : p false 3 5) (_x7 : p false 1 2) (_x10 : ¬ p false 1 5) (_x14 : ¬ p false 2 5) (_x1 : ¬ p false 0 1) (_x19 : p false 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h1 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h1)
  have h3 : ¬ p false 2 3 := fun t => c746 h _x11 _x7 t _x17 _x19 h2
  have h4 : p true 2 3 := Classical.byContradiction (fun t => c12 h h3 t)
  have h5 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h7 : ¬ p true 3 6 := fun t => c285 h h0 h6 _x29 t _x42 h5
  have h8 : ¬ p true 2 6 := fun t => c277 h _x26 h6 _x29 h4 t _x42
  have h9 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h7)
  have h10 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h8)
  have h11 : ¬ p false 2 4 := fun t => c758 h _x11 _x7 t _x19 _x17 h9
  have h12 : ¬ p false 1 4 := fun t => c780 h t _x7 h10 h9 _x17 _x19
  exact c1186 h _x1 _x8 h12 _x10 _x2 h3 h11 _x14
theorem c9334 (_x2 : ¬ p false 0 2) (_x25 : ¬ p true 0 4) (_x6 : p false 0 6) (_x14 : ¬ p false 2 5) (_x1 : ¬ p false 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 1 6 := fun t => c9331 h t _x6 _x14 _x1 _x40 _x26 _x29
  have h1 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h0)
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c9321 h t _x6 _x14 _x1 _x40 _x26 _x29)
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h4 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h5 : ¬ p false 1 3 := fun t => c604 h _x6 h4 h3 h2 t h1
  have h6 : p false 1 2 := Classical.byContradiction (fun t => c9287 h t _x6 _x14 _x1 _x40 _x26 _x29)
  have h7 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h8 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h7)
  have h9 : ¬ p false 2 3 := fun t => c746 h h1 h6 t h2 h3 h8
  have h10 : p true 2 3 := Classical.byContradiction (fun t => c12 h h9 t)
  have h11 : ¬ p false 1 5 := fun t => c9208 h t _x6 _x14 _x1 _x40 _x26 _x29
  have h12 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h13 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h14 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h15 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h16 : ¬ p true 5 6 := fun t => c9333 h t _x2 h5 h1 h2 h6 h11 _x14 _x1 h3 _x26 _x29
  have h17 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h16)
  have h18 : p true 3 4 := Classical.byContradiction (fun t => c9332 h h17 t _x2 _x25 _x6 _x14 _x1 _x40 _x26 _x29)
  have h19 : ¬ p true 2 4 := fun t => c39 h _x26 h13 _x29 h18 t h12
  have h20 : ¬ p true 1 4 := fun t => c51 h _x26 h13 t h18 h10 h12
  have h21 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h19)
  have h22 : ¬ p false 3 6 := fun t => c758 h h1 h6 h21 h3 h2 t
  have h23 : p true 3 6 := Classical.byContradiction (fun t => c18 h h22 t)
  have h24 : ¬ p true 2 6 := fun t => c283 h _x26 h13 _x29 h23 t h12
  have h25 : ¬ p true 0 6 := fun t => c331 h t h15 h12 h14 _x29 h23
  exact c1855 h _x25 h20 h19 _x40 h25 h0 h24 h16
theorem c9335 (_x25 : ¬ p true 0 4) (_x6 : p false 0 6) (_x14 : ¬ p false 2 5) (_x1 : ¬ p false 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c9287 h t _x6 _x14 _x1 _x40 _x26 _x29)
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c9321 h t _x6 _x14 _x1 _x40 _x26 _x29)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h3 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h3)
  have h5 : ¬ p true 1 6 := fun t => c9331 h t _x6 _x14 _x1 _x40 _x26 _x29
  have h6 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h5)
  have h7 : ¬ p false 2 3 := fun t => c746 h h6 h0 t h1 h2 h4
  have h8 : p true 2 3 := Classical.byContradiction (fun t => c12 h h7 t)
  have h9 : ¬ p false 1 5 := fun t => c9208 h t _x6 _x14 _x1 _x40 _x26 _x29
  have h10 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h11 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h12 : ¬ p false 1 3 := fun t => c604 h _x6 h11 h2 h1 t h6
  have h13 : p false 0 2 := Classical.byContradiction (fun t => c9334 h t _x25 _x6 _x14 _x1 _x40 _x26 _x29)
  have h14 : ¬ p false 5 6 := fun t => c440 h h11 h13 h0 h6 t h2
  have h15 : ¬ p false 0 5 := fun t => c438 h t h13 h0 h6 h4 h2
  have h16 : p true 5 6 := Classical.byContradiction (fun t => c21 h h14 t)
  have h17 : ¬ p false 3 4 := fun t => c9309 h t h14 h15 h13 h11 h6 h0 h9 _x6 _x14 h4
  have h18 : ¬ p true 2 6 := fun t => c277 h _x26 h10 _x29 h8 t h16
  have h19 : p false 0 3 := Classical.byContradiction (fun t => c1685 h t h12 h7 h17 h15 h9 _x14 h14)
  have h20 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h18)
  exact c664 h h19 h13 h20 h4 h2 h1
theorem c9336 (_x6 : p false 0 6) (_x14 : ¬ p false 2 5) (_x1 : ¬ p false 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h4 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h4)
  have h6 : ¬ p false 1 5 := fun t => c9208 h t _x6 _x14 _x1 _x40 _x26 _x29
  have h7 : p false 1 2 := Classical.byContradiction (fun t => c9287 h t _x6 _x14 _x1 _x40 _x26 _x29)
  have h8 : p false 3 5 := Classical.byContradiction (fun t => c9321 h t _x6 _x14 _x1 _x40 _x26 _x29)
  have h9 : ¬ p true 1 6 := fun t => c9331 h t _x6 _x14 _x1 _x40 _x26 _x29
  have h10 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h9)
  have h11 : ¬ p false 2 3 := fun t => c746 h h10 h7 t h8 h3 h5
  have h12 : p true 2 3 := Classical.byContradiction (fun t => c12 h h11 t)
  have h13 : p true 0 4 := Classical.byContradiction (fun t => c9335 h t _x6 _x14 _x1 _x40 _x26 _x29)
  have h14 : ¬ p true 3 4 := fun t => c59 h h13 h1 h2 h0 h12 t
  have h15 : ¬ p true 1 4 := fun t => c133 h _x26 h13 t _x29 h12 h0
  have h16 : ¬ p true 2 4 := fun t => c137 h _x26 h13 t h12 _x29 h2
  have h17 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h14)
  have h18 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h15)
  have h19 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h16)
  have h20 : ¬ p false 0 3 := fun t => c574 h _x6 t h8 h3 h18 h10
  have h21 : ¬ p false 0 5 := fun t => c616 h _x6 t h8 h17 h18 h10
  have h22 : ¬ p false 5 6 := fun t => c754 h h10 h7 h19 h17 h8 t
  have h23 : ¬ p false 3 6 := fun t => c758 h h10 h7 h19 h3 h8 t
  have h24 : p true 5 6 := Classical.byContradiction (fun t => c21 h h22 t)
  have h25 : p false 1 3 := Classical.byContradiction (fun t => c1680 h h20 t h11 h23 h21 h6 _x14 h22)
  have h26 : ¬ p true 2 6 := fun t => c277 h _x26 h1 _x29 h12 t h24
  have h27 : ¬ p false 2 6 := fun t => c814 h h10 h25 h8 h3 h19 t
  exact c15 h h27 h26
theorem c9337 (_x11 : ¬ p false 1 6) (_x3 : ¬ p false 0 3) (_x10 : ¬ p false 1 5) (_x15 : p false 2 6) (_x13 : p false 2 4) (_x7 : ¬ p false 1 2) (_x16 : p false 3 4) (_x18 : p false 3 6) (_x21 : p false 5 6) (_x2 : ¬ p false 0 2) (_x12 : p false 2 3) (_x17 : p false 3 5) (_x6 : ¬ p false 0 6) (_x19 : p false 4 5) : False := by
  have h0 : p false 1 4 := Classical.byContradiction (fun t => c8062 h _x13 _x2 _x17 _x6 _x15 _x19 _x21 _x3 _x12 _x11 _x16 _x18 t)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8137 h _x3 _x6 _x13 _x2 t _x10 _x7 _x17 _x11 _x15 _x18)
  exact c816 h h0 h1 _x17 _x21 _x15 _x13
theorem c9338 (_x3 : ¬ p false 0 3) (_x10 : ¬ p false 1 5) (_x19 : p false 4 5) (_x15 : p false 2 6) (_x13 : p false 2 4) (_x7 : ¬ p false 1 2) (_x16 : p false 3 4) (_x18 : p false 3 6) (_x21 : p false 5 6) (_x2 : ¬ p false 0 2) (_x12 : p false 2 3) (_x17 : p false 3 5) (_x6 : ¬ p false 0 6) : False := by
  have h0 : p false 1 6 := Classical.byContradiction (fun t => c9337 h t _x3 _x10 _x15 _x13 _x7 _x16 _x18 _x21 _x2 _x12 _x17 _x6 _x19)
  have h1 : ¬ p false 1 4 := fun t => c844 h h0 t _x19 _x17 _x12 _x15
  have h2 : ¬ p false 1 3 := fun t => c790 h h0 t _x12 _x13 _x19 _x21
  exact c8103 h _x3 _x2 _x10 _x13 _x6 h2 _x7 _x17 h1 _x15 _x18
theorem c9339 (_x34 : ¬ p true 2 4) (_x7 : ¬ p false 1 2) (_x16 : p false 3 4) (_x42 : ¬ p true 5 6) (_x38 : ¬ p true 3 5) (_x2 : ¬ p false 0 2) (_x32 : p true 1 6) (_x25 : ¬ p true 0 4) (_x6 : ¬ p false 0 6) (_x35 : p true 2 5) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h3 : ¬ p true 3 6 := fun t => c331 h h1 h2 _x35 h0 _x29 t
  have h4 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h3)
  have h5 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h6 : ¬ p true 2 3 := fun t => c377 h h1 _x26 _x35 t _x29 _x32
  have h7 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h6)
  have h8 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h9 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t _x6 _x29)
  have h10 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h11 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h12 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h13 : p true 0 3 := Classical.byContradiction (fun t => c1643 h t h6 _x38 h3 _x25 _x34 _x40 h11)
  have h14 : ¬ p true 2 6 := fun t => c353 h _x26 h13 _x29 _x32 t _x35
  have h15 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h14)
  have h16 : ¬ p false 1 5 := fun t => c8957 h h9 h8 _x35 _x42 _x34 h14 h3 _x32 t _x40 _x26 _x29
  have h17 : ¬ p false 0 3 := fun t => c696 h h8 t h9 h5 h15 h12
  exact c9338 h h17 h16 h10 h15 h12 _x7 _x16 h4 h5 _x2 h7 h9 _x6
theorem c9340 (_x7 : ¬ p false 1 2) (_x16 : p false 3 4) (_x42 : ¬ p true 5 6) (_x38 : ¬ p true 3 5) (_x2 : ¬ p false 0 2) (_x32 : p true 1 6) (_x25 : ¬ p true 0 4) (_x6 : ¬ p false 0 6) (_x35 : p true 2 5) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h4 : ¬ p true 3 6 := fun t => c331 h h2 h3 _x35 h1 _x29 t
  have h5 : ¬ p true 2 3 := fun t => c377 h h2 _x26 _x35 t _x29 _x32
  have h6 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h5)
  have h7 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h8 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t _x6 _x29)
  have h9 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h10 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h11 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h10)
  have h12 : p true 2 4 := Classical.byContradiction (fun t => c9339 h t _x7 _x16 _x42 _x38 _x2 _x32 _x25 _x6 _x35 _x40 _x26 _x29)
  have h13 : ¬ p true 1 4 := fun t => c497 h h2 _x26 _x35 h12 t _x32
  have h14 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h13)
  have h15 : ¬ p true 2 6 := fun t => c6831 h h1 _x40 h10 h4 _x26 _x35 _x25 t _x38 h13 h2 _x29
  have h16 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h15)
  have h17 : ¬ p false 1 5 := fun t => c846 h t h14 h11 h16 h6 h8
  have h18 : ¬ p false 0 5 := fun t => c726 h t h7 h11 h16 h6 h8
  have h19 : ¬ p false 0 3 := fun t => c680 h h7 t h6 h16 h0 h9
  have h20 : ¬ p false 1 6 := fun t => c844 h t h14 h9 h8 h6 h16
  have h21 : ¬ p false 1 3 := fun t => c800 h h14 t h6 h16 h0 h9
  exact c874 h _x2 h19 h18 _x6 _x7 h21 h17 h20
theorem c9341 (_x16 : p false 3 4) (_x42 : ¬ p true 5 6) (_x38 : ¬ p true 3 5) (_x2 : ¬ p false 0 2) (_x32 : p true 1 6) (_x25 : ¬ p true 0 4) (_x6 : ¬ p false 0 6) (_x35 : p true 2 5) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h3 : ¬ p true 3 6 := fun t => c331 h h1 h2 _x35 h0 _x29 t
  have h4 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h3)
  have h5 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h6 : ¬ p true 2 3 := fun t => c377 h h1 _x26 _x35 t _x29 _x32
  have h7 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h6)
  have h8 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h9 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t _x6 _x29)
  have h10 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h11 : p false 1 2 := Classical.byContradiction (fun t => c9340 h t _x16 _x42 _x38 _x2 _x32 _x25 _x6 _x35 _x40 _x26 _x29)
  have h12 : ¬ p false 1 4 := fun t => c752 h t h11 h7 h4 h5 h10
  have h13 : p true 1 4 := Classical.byContradiction (fun t => c9 h h12 t)
  have h14 : ¬ p true 2 4 := fun t => c497 h h1 _x26 _x35 t h13 _x32
  have h15 : ¬ p true 2 6 := fun t => c8939 h _x35 h1 h13 _x38 t h3 _x32 _x40 _x26 _x29
  have h16 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h14)
  have h17 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h15)
  have h18 : ¬ p false 0 5 := fun t => c708 h t h8 h16 h7 h4 h5
  have h19 : ¬ p false 0 3 := fun t => c696 h h8 t h9 h5 h17 h16
  exact c8382 h h11 h10 _x16 h18 _x6 h16 h5 h4 h19 h7 h8
theorem c9342 (_x2 : ¬ p false 0 2) (_x32 : p true 1 6) (_x25 : ¬ p true 0 4) (_x6 : ¬ p false 0 6) (_x35 : p true 2 5) (_x22 : p true 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h1 : ¬ p true 2 3 := fun t => c377 h h0 _x26 _x35 t _x29 _x32
  have h2 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h1)
  have h3 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t _x6 _x29)
  have h5 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h7 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h8 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h7)
  have h9 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h10 : ¬ p true 3 5 := fun t => c9290 h h9 _x32 t _x35 _x22 _x40 _x26 _x29
  have h11 : ¬ p true 5 6 := fun t => c9324 h t h9 _x25 _x32 _x35 _x22 _x40 _x26 _x29
  have h12 : ¬ p true 3 6 := fun t => c331 h h0 h9 _x35 h5 _x29 t
  have h13 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h11)
  have h14 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h12)
  have h15 : ¬ p false 3 4 := fun t => c9341 h t h11 h10 _x2 _x32 _x25 _x6 _x35 _x40 _x26 _x29
  have h16 : p true 3 4 := Classical.byContradiction (fun t => c16 h h15 t)
  have h17 : ¬ p true 2 4 := fun t => c39 h _x26 _x22 _x29 h16 t _x35
  have h18 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h17)
  have h19 : p true 0 3 := Classical.byContradiction (fun t => c1643 h t h1 h10 h12 _x25 h17 _x40 h7)
  have h20 : ¬ p false 0 5 := fun t => c708 h t h3 h18 h2 h14 h13
  have h21 : ¬ p true 2 6 := fun t => c353 h _x26 h19 _x29 _x32 t _x35
  have h22 : ¬ p true 1 4 := fun t => c101 h h19 h9 _x35 h5 t h16
  have h23 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h21)
  have h24 : ¬ p false 1 5 := fun t => c8957 h h4 h3 _x35 h11 h17 h21 h12 _x32 t _x40 _x26 _x29
  have h25 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h22)
  have h26 : ¬ p false 0 3 := fun t => c680 h h3 t h2 h23 h13 h6
  have h27 : ¬ p false 1 6 := fun t => c844 h t h25 h6 h4 h2 h23
  have h28 : ¬ p false 1 3 := fun t => c800 h h25 t h2 h23 h13 h6
  have h29 : ¬ p false 1 2 := fun t => c748 h h25 t h2 h4 h13 h8
  exact c874 h _x2 h26 h20 _x6 h29 h28 h24 h27
theorem c9343 (_x39 : ¬ p true 3 6) (_x2 : p false 0 2) (_x32 : p true 1 6) (_x25 : ¬ p true 0 4) (_x17 : p false 3 5) (_x27 : p true 0 6) (_x35 : p true 2 5) (_x22 : p true 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h3 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h4 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h5 : ¬ p false 2 6 := fun t => c660 h h0 _x2 t h4 _x17 h2
  have h6 : p true 2 6 := Classical.byContradiction (fun t => c15 h h5 t)
  have h7 : ¬ p true 3 5 := fun t => c279 h _x27 _x22 _x29 t _x35 h6
  have h8 : ¬ p true 1 4 := fun t => c8939 h _x35 _x27 t h7 h6 _x39 _x32 _x40 _x26 _x29
  exact c6831 h h1 _x40 h3 _x39 _x26 _x35 _x25 h6 h7 h8 _x27 _x29
theorem c9344 (_x32 : p true 1 6) (_x25 : ¬ p true 0 4) (_x6 : ¬ p false 0 6) (_x35 : p true 2 5) (_x22 : p true 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t _x6 _x29)
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h3 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h3)
  have h5 : ¬ p true 2 3 := fun t => c377 h h2 _x26 _x35 t _x29 _x32
  have h6 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h5)
  have h7 : p false 0 2 := Classical.byContradiction (fun t => c9342 h t _x32 _x25 _x6 _x35 _x22 _x40 _x26 _x29)
  have h8 : ¬ p false 5 6 := fun t => c628 h h0 h7 h6 h1 t h4
  have h9 : p true 5 6 := Classical.byContradiction (fun t => c21 h h8 t)
  have h10 : ¬ p true 0 2 := fun t => c9324 h h9 t _x25 _x32 _x35 _x22 _x40 _x26 _x29
  have h11 : p true 3 6 := Classical.byContradiction (fun t => c9343 h t h7 _x32 _x25 h1 h2 _x35 _x22 _x40 _x26 _x29)
  have h12 : ¬ p true 2 6 := fun t => c283 h _x26 _x22 _x29 h11 t _x35
  have h13 : ¬ p true 1 2 := fun t => c375 h h2 _x26 _x35 t _x29 h11
  have h14 : p true 3 4 := Classical.byContradiction (fun t => c1503 h h10 h13 h5 h12 _x25 t _x40 h3)
  have h15 : ¬ p true 1 4 := fun t => c517 h _x26 _x22 t h14 h11 h9
  exact c1504 h h10 h13 h5 h12 _x25 h15 _x40 h3
theorem c9345 (_x33 : p true 2 3) (_x28 : p true 1 2) (_x42 : ¬ p true 5 6) (_x2 : ¬ p false 0 2) (_x25 : ¬ p true 0 4) (_x14 : ¬ p false 2 5) (_x1 : ¬ p false 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : ¬ p false 0 6 := fun t => c9336 h t _x14 _x1 _x40 _x26 _x29
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c6 h h3 t)
  have h5 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h6 : ¬ p true 3 6 := fun t => c331 h h4 h5 h2 h1 _x29 t
  have h7 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h6)
  have h8 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h9 : ¬ p true 1 6 := fun t => c9344 h t _x25 h3 h2 h8 _x40 _x26 _x29
  have h10 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h9)
  have h11 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h12 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t h3 _x29)
  have h13 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h14 : ¬ p true 2 6 := fun t => c373 h h4 _x26 h1 _x29 _x33 t
  have h15 : ¬ p true 0 3 := fun t => c9264 h _x42 _x33 _x25 h5 t h9 h12 _x28 h2 h8 _x40 _x26 _x29
  have h16 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h14)
  have h17 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h15)
  have h18 : ¬ p false 2 3 := fun t => c680 h h11 h17 t h16 h0 h13
  have h19 : ¬ p false 2 4 := fun t => c696 h h11 h17 h12 h0 h16 t
  have h20 : ¬ p false 1 4 := fun t => c8374 h h12 h10 _x33 h13 h17 t h5 h11 h1 _x29
  have h21 : ¬ p false 1 5 := fun t => c580 h h11 h17 h7 h10 t h13
  have h22 : ¬ p false 1 3 := fun t => c560 h h11 h17 t h10 h0 h13
  exact c1186 h _x1 h22 h20 h21 _x2 h18 h19 _x14
theorem c9346 (_x36 : ¬ p true 2 6) (_x33 : ¬ p true 2 3) (_x37 : ¬ p true 3 4) (_x42 : ¬ p true 5 6) (_x39 : ¬ p true 3 6) (_x38 : ¬ p true 3 5) (_x32 : ¬ p true 1 6) (_x25 : ¬ p true 0 4) (_x35 : p true 2 5) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h1 : ¬ p true 0 3 := fun t => c9041 h _x37 _x36 _x25 _x42 _x39 t _x35 _x32 _x40 _x26 _x29
  exact c1742 h h1 _x33 _x37 _x38 _x32 _x36 h0 _x42
theorem c9347 (_x33 : ¬ p true 2 3) (_x37 : ¬ p true 3 4) (_x42 : ¬ p true 5 6) (_x39 : ¬ p true 3 6) (_x38 : ¬ p true 3 5) (_x32 : ¬ p true 1 6) (_x25 : ¬ p true 0 4) (_x27 : p true 0 6) (_x35 : p true 2 5) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h1 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c9346 h t _x33 _x37 _x42 _x39 _x38 _x32 _x25 _x35 _x40 _x26 _x29)
  have h3 : ¬ p true 0 3 := fun t => c351 h _x27 t _x29 h0 _x35 h2
  have h4 : p true 1 4 := Classical.byContradiction (fun t => c6831 h h0 _x40 h1 _x39 _x26 _x35 _x25 h2 _x38 t _x27 _x29)
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c1643 h h3 _x33 _x38 _x39 _x25 t _x40 h1)
  exact c493 h _x27 _x26 h0 h4 h5 h2
theorem c9348 (_x37 : ¬ p true 3 4) (_x42 : ¬ p true 5 6) (_x2 : ¬ p false 0 2) (_x25 : ¬ p true 0 4) (_x14 : ¬ p false 2 5) (_x1 : ¬ p false 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : ¬ p false 0 6 := fun t => c9336 h t _x14 _x1 _x40 _x26 _x29
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c6 h h3 t)
  have h5 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h6 : ¬ p true 3 6 := fun t => c331 h h4 h5 h2 h1 _x29 t
  have h7 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h6)
  have h8 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h9 : ¬ p true 1 6 := fun t => c9344 h t _x25 h3 h2 h8 _x40 _x26 _x29
  have h10 : ¬ p true 3 5 := fun t => c9308 h h5 _x25 h9 t h2 h8 _x40 _x26 _x29
  have h11 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h9)
  have h12 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t h3 _x29)
  have h13 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h14 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h15 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h14)
  have h16 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h17 : p true 2 3 := Classical.byContradiction (fun t => c9347 h t _x37 _x42 h6 h10 h9 _x25 h4 h2 _x40 _x26 _x29)
  have h18 : ¬ p true 2 6 := fun t => c373 h h4 _x26 h1 _x29 h17 t
  have h19 : ¬ p true 1 2 := fun t => c9345 h h17 t _x42 _x2 _x25 _x14 _x1 _x40 _x26 _x29
  have h20 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h18)
  have h21 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h19)
  have h22 : ¬ p false 1 5 := fun t => c782 h t h21 h20 h15 h16 h12
  have h23 : ¬ p false 2 3 := fun t => c746 h h11 h21 t h12 h13 h15
  have h24 : ¬ p false 2 4 := fun t => c754 h h11 h21 t h16 h12 h0
  have h25 : ¬ p false 1 3 := fun t => c784 h t h21 h20 h15 h13 h12
  have h26 : ¬ p false 1 4 := fun t => c780 h t h21 h20 h7 h12 h13
  exact c1186 h _x1 h25 h26 h22 _x2 h23 h24 _x14
theorem c9349 (_x42 : ¬ p true 5 6) (_x2 : ¬ p false 0 2) (_x25 : ¬ p true 0 4) (_x14 : ¬ p false 2 5) (_x1 : ¬ p false 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : ¬ p false 0 6 := fun t => c9336 h t _x14 _x1 _x40 _x26 _x29
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c6 h h2 t)
  have h4 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h5 : ¬ p true 3 6 := fun t => c331 h h3 h4 h1 h0 _x29 t
  have h6 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h5)
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h8 : ¬ p true 1 6 := fun t => c9344 h t _x25 h2 h1 h7 _x40 _x26 _x29
  have h9 : ¬ p true 3 5 := fun t => c9308 h h4 _x25 h8 t h1 h7 _x40 _x26 _x29
  have h10 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h8)
  have h11 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t h2 _x29)
  have h12 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h13 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h14 : p true 3 4 := Classical.byContradiction (fun t => c9348 h t _x42 _x2 _x25 _x14 _x1 _x40 _x26 _x29)
  have h15 : ¬ p true 2 4 := fun t => c39 h _x26 h7 _x29 h14 t h1
  have h16 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h15)
  have h17 : ¬ p false 1 2 := fun t => c758 h h10 t h16 h12 h11 h6
  have h18 : p true 1 2 := Classical.byContradiction (fun t => c7 h h17 t)
  have h19 : ¬ p true 2 3 := fun t => c9345 h t h18 _x42 _x2 _x25 _x14 _x1 _x40 _x26 _x29
  have h20 : p true 2 6 := Classical.byContradiction (fun t => c8248 h _x42 h8 h11 h15 h4 h5 t h18 h1 _x25 h0 _x26 _x29)
  have h21 : p true 0 3 := Classical.byContradiction (fun t => c1643 h t h19 h9 h5 _x25 h15 _x40 h13)
  exact c351 h h3 h21 _x29 h0 h1 h20
theorem c9350 (_x2 : ¬ p false 0 2) (_x25 : ¬ p true 0 4) (_x14 : ¬ p false 2 5) (_x1 : ¬ p false 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : ¬ p false 0 6 := fun t => c9336 h t _x14 _x1 _x40 _x26 _x29
  have h3 : ¬ p true 1 6 := fun t => c9344 h t _x25 h2 h1 h0 _x40 _x26 _x29
  have h4 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h3)
  have h5 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t h2 _x29)
  have h6 : p true 0 6 := Classical.byContradiction (fun t => c6 h h2 t)
  have h7 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h8 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h9 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h10 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h9)
  have h11 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h12 : ¬ p true 3 5 := fun t => c9308 h h11 _x25 h3 t h1 h0 _x40 _x26 _x29
  have h13 : ¬ p true 3 6 := fun t => c331 h h6 h11 h1 h7 _x29 t
  have h14 : p true 5 6 := Classical.byContradiction (fun t => c9349 h t _x2 _x25 _x14 _x1 _x40 _x26 _x29)
  have h15 : ¬ p true 2 3 := fun t => c275 h h6 h0 _x29 t h1 h14
  have h16 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h15)
  have h17 : ¬ p false 1 2 := fun t => c746 h h4 t h16 h5 h8 h10
  have h18 : p true 1 2 := Classical.byContradiction (fun t => c7 h h17 t)
  have h19 : ¬ p true 0 3 := fun t => c347 h h6 t _x29 h18 h1 h14
  have h20 : p true 2 4 := Classical.byContradiction (fun t => c1643 h h19 h15 h12 h13 _x25 t _x40 h9)
  have h21 : p true 1 4 := Classical.byContradiction (fun t => c1644 h h19 h15 h12 h13 _x25 t _x40 h9)
  exact c395 h h6 h0 h21 h20 h1 h14
theorem c9351 (_x21 : p false 5 6) (_x2 : p false 0 2) (_x11 : p false 1 6) (_x4 : p false 0 4) (_x17 : p false 3 5) (_x27 : p true 0 6) (_x35 : p true 2 5) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h2 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h2)
  have h4 : ¬ p false 1 2 := fun t => c440 h _x4 _x2 t _x11 _x21 h1
  have h5 : ¬ p false 2 3 := fun t => c628 h _x4 _x2 t _x17 _x21 h3
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h h4 t)
  have h7 : p true 2 3 := Classical.byContradiction (fun t => c12 h h5 t)
  have h8 : ¬ p true 3 6 := fun t => c375 h _x27 _x26 _x35 h6 _x29 t
  have h9 : ¬ p true 2 6 := fun t => c373 h _x27 _x26 h0 _x29 h7 t
  have h10 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h8)
  have h11 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h9)
  exact c660 h _x4 _x2 h11 h10 _x17 h1
theorem c9352 (_x25 : ¬ p true 0 4) (_x14 : ¬ p false 2 5) (_x1 : ¬ p false 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 0 6 := fun t => c9336 h t _x14 _x1 _x40 _x26 _x29
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t h0 _x29)
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c6 h h0 t)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h6 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h6)
  have h8 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h9 : ¬ p true 1 6 := fun t => c9344 h t _x25 h0 h3 h4 _x40 _x26 _x29
  have h10 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h9)
  have h11 : p false 0 2 := Classical.byContradiction (fun t => c9350 h t _x25 _x14 _x1 _x40 _x26 _x29)
  have h12 : ¬ p false 5 6 := fun t => c9351 h t h11 h10 h8 h1 h2 h3 _x40 _x26 _x29
  have h13 : p true 5 6 := Classical.byContradiction (fun t => c21 h h12 t)
  have h14 : ¬ p true 2 3 := fun t => c275 h h2 h4 _x29 t h3 h13
  have h15 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h14)
  have h16 : ¬ p false 1 2 := fun t => c746 h h10 t h15 h1 h5 h7
  have h17 : p true 1 2 := Classical.byContradiction (fun t => c7 h h16 t)
  have h18 : ¬ p true 3 6 := fun t => c375 h h2 _x26 h3 h17 _x29 t
  have h19 : ¬ p true 0 3 := fun t => c347 h h2 t _x29 h17 h3 h13
  have h20 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h18)
  have h21 : ¬ p false 2 6 := fun t => c660 h h8 h11 t h20 h1 h5
  have h22 : ¬ p false 1 4 := fun t => c208 h h8 h11 h15 h20 h10 t
  have h23 : p true 2 6 := Classical.byContradiction (fun t => c15 h h21 t)
  have h24 : p true 1 4 := Classical.byContradiction (fun t => c9 h h22 t)
  have h25 : ¬ p true 3 5 := fun t => c279 h h2 h4 _x29 t h3 h23
  have h26 : ¬ p true 2 4 := fun t => c397 h _x26 h4 h24 t h23 h13
  exact c1643 h h19 h14 h25 h18 _x25 h26 _x40 h6
theorem c9353 (_x11 : ¬ p false 1 6) (_x15 : p false 2 6) (_x7 : ¬ p false 1 2) (_x21 : p false 5 6) (_x18 : p false 3 6) (_x16 : p false 3 4) (_x2 : ¬ p false 0 2) (_x13 : p false 2 4) (_x12 : p false 2 3) (_x17 : p false 3 5) (_x6 : ¬ p false 0 6) (_x19 : p false 4 5) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h1 : ¬ p false 1 5 := fun t => c8766 h _x15 _x11 _x19 _x13 _x16 _x6 _x2 h0 _x7 _x21 _x12 t
  have h2 : p false 0 3 := Classical.byContradiction (fun t => c9338 h t h1 _x19 _x15 _x13 _x7 _x16 _x18 _x21 _x2 _x12 _x17 _x6)
  have h3 : ¬ p false 0 4 := fun t => c680 h t h2 _x12 _x15 _x21 _x19
  have h4 : ¬ p false 0 5 := fun t => c698 h t h2 _x18 _x15 _x13 _x19
  have h5 : p false 1 4 := Classical.byContradiction (fun t => c868 h _x2 h3 h4 _x6 _x7 t h1 _x11)
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c869 h _x2 h3 h4 _x6 _x7 t h1 _x11)
  exact c800 h h5 h6 _x12 _x15 _x21 _x19
theorem c9354 (_x15 : p false 2 6) (_x7 : ¬ p false 1 2) (_x21 : p false 5 6) (_x18 : p false 3 6) (_x16 : p false 3 4) (_x2 : ¬ p false 0 2) (_x13 : p false 2 4) (_x12 : p false 2 3) (_x17 : p false 3 5) (_x6 : ¬ p false 0 6) (_x19 : p false 4 5) (_x20 : p false 4 6) : False := by
  have h0 : p false 1 6 := Classical.byContradiction (fun t => c9353 h t _x15 _x7 _x21 _x18 _x16 _x2 _x13 _x12 _x17 _x6 _x19)
  have h1 : ¬ p false 1 5 := fun t => c854 h h0 t _x17 _x12 _x13 _x20
  have h2 : ¬ p false 1 4 := fun t => c826 h h0 t _x13 _x12 _x17 _x21
  have h3 : ¬ p false 1 3 := fun t => c790 h h0 t _x12 _x13 _x19 _x21
  have h4 : p false 0 3 := Classical.byContradiction (fun t => c9338 h t h1 _x19 _x15 _x13 _x7 _x16 _x18 _x21 _x2 _x12 _x17 _x6)
  have h5 : ¬ p false 0 4 := fun t => c680 h t h4 _x12 _x15 _x21 _x19
  have h6 : ¬ p false 0 5 := fun t => c698 h t h4 _x18 _x15 _x13 _x19
  exact c871 h _x2 h5 h6 _x6 _x7 h3 h2 h1
theorem c9355 (_x36 : p true 2 6) (_x39 : ¬ p true 3 6) (_x38 : ¬ p true 3 5) (_x32 : p true 1 6) (_x25 : p true 0 4) (_x27 : p true 0 6) (_x35 : p true 2 5) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h1 : ¬ p true 2 4 := fun t => c479 h _x27 _x25 t _x35 h0 _x32
  have h2 : ¬ p true 2 3 := fun t => c377 h _x27 _x26 _x35 t _x29 _x32
  have h3 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h4 : ¬ p true 0 3 := fun t => c353 h _x26 t _x29 _x32 _x36 _x35
  have h5 : ¬ p true 1 4 := fun t => c471 h _x27 _x25 t h0 _x35 _x36
  exact c1642 h h4 h2 _x38 _x39 h5 h1 _x40 h3
theorem c9356 (_x15 : p false 2 6) (_x21 : p false 5 6) (_x20 : p false 4 6) (_x18 : p false 3 6) (_x16 : p false 3 4) (_x2 : ¬ p false 0 2) (_x13 : p false 2 4) (_x12 : p false 2 3) (_x17 : p false 3 5) (_x6 : ¬ p false 0 6) (_x19 : p false 4 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c9354 h _x15 t _x21 _x18 _x16 _x2 _x13 _x12 _x17 _x6 _x19 _x20)
  have h1 : ¬ p false 1 6 := fun t => c746 h t h0 _x12 _x17 _x19 _x20
  have h2 : ¬ p false 1 4 := fun t => c752 h t h0 _x12 _x18 _x21 _x19
  have h3 : p false 0 3 := Classical.byContradiction (fun t => c8062 h _x13 _x2 _x17 _x6 _x15 _x19 _x21 t _x12 h1 _x16 _x18 h2)
  have h4 : ¬ p false 0 4 := fun t => c680 h t h3 _x12 _x15 _x21 _x19
  have h5 : ¬ p false 0 5 := fun t => c698 h t h3 _x18 _x15 _x13 _x19
  exact c8058 h h0 h5 h4 _x6 _x15 _x19 _x21 h1 _x16 _x18 h2
theorem c9357 (_x2 : ¬ p false 0 2) (_x32 : p true 1 6) (_x25 : p true 0 4) (_x6 : ¬ p false 0 6) (_x35 : p true 2 5) (_x22 : p true 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h2 : ¬ p true 2 4 := fun t => c479 h h0 _x25 t _x35 h1 _x32
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h2)
  have h4 : ¬ p true 2 3 := fun t => c377 h h0 _x26 _x35 t _x29 _x32
  have h5 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h4)
  have h6 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t _x6 _x29)
  have h7 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h8 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h9 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h8)
  have h10 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h11 : ¬ p true 3 5 := fun t => c9290 h h10 _x32 t _x35 _x22 _x40 _x26 _x29
  have h12 : ¬ p true 3 4 := fun t => c99 h _x25 h10 _x35 h1 _x29 t
  have h13 : ¬ p true 3 6 := fun t => c331 h h0 h10 _x35 h1 _x29 t
  have h14 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h12)
  have h15 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h13)
  have h16 : ¬ p true 2 6 := fun t => c9355 h t h13 h11 _x32 _x25 h0 _x35 _x40 _x26 _x29
  have h17 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h16)
  have h18 : ¬ p false 5 6 := fun t => c9356 h h17 t h9 h15 h14 _x2 h3 h5 h6 _x6 h7
  have h19 : p true 5 6 := Classical.byContradiction (fun t => c21 h h18 t)
  have h20 : p true 0 3 := Classical.byContradiction (fun t => c8923 h _x25 h19 h4 t _x35 _x22 h11 h13 _x32 h10 _x40 h8)
  exact c337 h h20 h10 _x35 h19 _x32 _x29
theorem c9358 (_x9 : p false 1 4) (_x11 : ¬ p false 1 6) (_x15 : p false 2 6) (_x3 : ¬ p false 0 3) (_x4 : ¬ p false 0 4) (_x21 : p false 5 6) (_x7 : ¬ p false 1 2) (_x5 : ¬ p false 0 5) (_x18 : p false 3 6) (_x13 : p false 2 4) (_x12 : p false 2 3) (_x17 : p false 3 5) (_x6 : ¬ p false 0 6) (_x19 : p false 4 5) : False := by
  have h0 : ¬ p false 1 5 := fun t => c832 h t _x9 _x13 _x15 _x18 _x17
  have h1 : ¬ p false 1 3 := fun t => c800 h _x9 t _x12 _x15 _x21 _x19
  exact c864 h _x3 _x4 _x5 _x6 _x7 h1 h0 _x11
theorem c9359 (_x11 : ¬ p false 1 6) (_x15 : p false 2 6) (_x3 : ¬ p false 0 3) (_x4 : ¬ p false 0 4) (_x21 : p false 5 6) (_x7 : ¬ p false 1 2) (_x5 : ¬ p false 0 5) (_x18 : p false 3 6) (_x13 : p false 2 4) (_x12 : p false 2 3) (_x17 : p false 3 5) (_x6 : ¬ p false 0 6) (_x19 : p false 4 5) (_x20 : p false 4 6) : False := by
  have h0 : ¬ p false 1 4 := fun t => c9358 h t _x11 _x15 _x3 _x4 _x21 _x7 _x5 _x18 _x13 _x12 _x17 _x6 _x19
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c863 h _x3 _x4 _x5 _x6 _x7 h0 t _x11)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c865 h _x3 _x4 _x5 _x6 _x7 t h0 _x11)
  exact c798 h h1 h2 _x12 _x15 _x20 _x19
theorem c9360 (_x15 : p false 2 6) (_x3 : ¬ p false 0 3) (_x20 : p false 4 6) (_x4 : ¬ p false 0 4) (_x21 : p false 5 6) (_x7 : ¬ p false 1 2) (_x5 : ¬ p false 0 5) (_x18 : p false 3 6) (_x13 : p false 2 4) (_x12 : p false 2 3) (_x17 : p false 3 5) (_x6 : ¬ p false 0 6) (_x19 : p false 4 5) : False := by
  have h0 : p false 1 6 := Classical.byContradiction (fun t => c9359 h t _x15 _x3 _x4 _x21 _x7 _x5 _x18 _x13 _x12 _x17 _x6 _x19 _x20)
  have h1 : ¬ p false 1 5 := fun t => c854 h h0 t _x17 _x12 _x13 _x20
  have h2 : ¬ p false 1 4 := fun t => c826 h h0 t _x13 _x12 _x17 _x21
  have h3 : ¬ p false 1 3 := fun t => c790 h h0 t _x12 _x13 _x19 _x21
  exact c866 h _x3 _x4 _x5 _x6 _x7 h3 h2 h1
theorem c9361 (_x21 : p false 5 6) (_x7 : ¬ p false 1 2) (_x18 : p false 3 6) (_x2 : p false 0 2) (_x13 : p false 2 4) (_x32 : p true 1 6) (_x6 : ¬ p false 0 6) (_x35 : p true 2 5) (_x19 : p false 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h0)
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h3 : ¬ p true 2 3 := fun t => c377 h h2 _x26 _x35 t _x29 _x32
  have h4 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h3)
  have h5 : ¬ p false 0 5 := fun t => c630 h t _x2 h4 _x18 h1 _x19
  have h6 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t _x6 _x29)
  have h7 : ¬ p false 0 4 := fun t => c628 h t _x2 h4 h6 _x21 h1
  have h8 : ¬ p false 0 3 := fun t => c644 h t _x2 _x13 h1 _x21 h6
  have h9 : p true 0 3 := Classical.byContradiction (fun t => c3 h h8 t)
  have h10 : ¬ p true 2 6 := fun t => c353 h _x26 h9 _x29 _x32 t _x35
  have h11 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h10)
  exact c9360 h h11 h8 h1 h7 _x21 _x7 h5 _x18 _x13 h4 h6 _x6 _x19
theorem c9362 (_x7 : ¬ p false 1 2) (_x39 : ¬ p true 3 6) (_x32 : p true 1 6) (_x25 : p true 0 4) (_x6 : ¬ p false 0 6) (_x35 : p true 2 5) (_x22 : p true 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c9357 h t _x32 _x25 _x6 _x35 _x22 _x40 _x26 _x29)
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h3 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h4 : ¬ p true 2 4 := fun t => c479 h h2 _x25 t _x35 h3 _x32
  have h5 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h4)
  have h6 : ¬ p true 2 3 := fun t => c377 h h2 _x26 _x35 t _x29 _x32
  have h7 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t _x6 _x29)
  have h8 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h9 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h10 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h9)
  have h11 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h12 : ¬ p false 5 6 := fun t => c9361 h t _x7 h0 h1 h5 _x32 _x6 _x35 h8 _x26 _x29
  have h13 : p true 5 6 := Classical.byContradiction (fun t => c21 h h12 t)
  have h14 : ¬ p true 1 4 := fun t => c467 h h2 _x25 t h11 _x35 h13
  have h15 : ¬ p true 0 3 := fun t => c347 h h2 t _x29 h11 _x35 h13
  have h16 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h15)
  have h17 : p true 3 5 := Classical.byContradiction (fun t => c1642 h h15 h6 t _x39 h14 h4 _x40 h9)
  have h18 : ¬ p false 2 6 := fun t => c664 h h16 h1 t h10 h8 h7
  have h19 : ¬ p true 2 6 := fun t => c279 h h2 _x22 _x29 h17 _x35 t
  exact c15 h h18 h19
theorem c9364 (_x15 : p false 2 6) (_x10 : ¬ p false 1 5) (_x11 : ¬ p false 1 6) (_x7 : p false 1 2) (_x5 : ¬ p false 0 5) (_x18 : p false 3 6) (_x2 : p false 0 2) (_x17 : p false 3 5) (_x6 : ¬ p false 0 6) (_x19 : p false 4 5) (_x20 : p false 4 6) : False := by
  have h0 : ¬ p false 0 4 := fun t => c660 h t _x2 _x15 _x18 _x17 _x19
  have h1 : ¬ p false 0 3 := fun t => c664 h t _x2 _x15 _x20 _x19 _x17
  have h2 : ¬ p false 1 3 := fun t => c784 h t _x7 _x15 _x20 _x19 _x17
  have h3 : ¬ p false 1 4 := fun t => c780 h t _x7 _x15 _x18 _x17 _x19
  exact c862 h h1 h0 _x5 _x6 h2 h3 _x10 _x11
theorem c9365 (_x39 : ¬ p true 3 6) (_x32 : p true 1 6) (_x25 : p true 0 4) (_x6 : ¬ p false 0 6) (_x35 : p true 2 5) (_x22 : p true 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 2 := Classical.byContradiction (fun t => c9357 h t _x32 _x25 _x6 _x35 _x22 _x40 _x26 _x29)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h2 : ¬ p true 2 3 := fun t => c377 h h1 _x26 _x35 t _x29 _x32
  have h3 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h2)
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t _x6 _x29)
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h6 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h6)
  have h8 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h9 : ¬ p false 0 5 := fun t => c630 h t h0 h3 h8 h7 h5
  have h10 : p false 1 2 := Classical.byContradiction (fun t => c9362 h t _x39 _x32 _x25 _x6 _x35 _x22 _x40 _x26 _x29)
  have h11 : ¬ p false 1 6 := fun t => c746 h t h10 h3 h4 h5 h7
  have h12 : ¬ p false 1 5 := fun t => c750 h t h10 h3 h8 h7 h5
  have h13 : ¬ p false 2 6 := fun t => c9364 h t h12 h11 h10 h9 h8 h0 h4 _x6 h5 h7
  have h14 : p true 2 6 := Classical.byContradiction (fun t => c15 h h13 t)
  have h15 : ¬ p true 3 5 := fun t => c279 h h1 _x22 _x29 t _x35 h14
  exact c9355 h h14 _x39 h15 _x32 _x25 h1 _x35 _x40 _x26 _x29
theorem c9366 (_x32 : p true 1 6) (_x25 : p true 0 4) (_x6 : ¬ p false 0 6) (_x35 : p true 2 5) (_x22 : p true 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t _x6 _x29)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h4 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h4)
  have h6 : ¬ p true 2 3 := fun t => c377 h h1 _x26 _x35 t _x29 _x32
  have h7 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h6)
  have h8 : p false 0 2 := Classical.byContradiction (fun t => c9357 h t _x32 _x25 _x6 _x35 _x22 _x40 _x26 _x29)
  have h9 : p true 3 6 := Classical.byContradiction (fun t => c9365 h t _x32 _x25 _x6 _x35 _x22 _x40 _x26 _x29)
  have h10 : ¬ p true 2 6 := fun t => c283 h _x26 _x22 _x29 h9 t _x35
  have h11 : ¬ p true 0 2 := fun t => c331 h h1 t _x35 h2 _x29 h9
  have h12 : ¬ p true 3 4 := fun t => c601 h _x26 _x25 t h9 _x32 h2
  have h13 : ¬ p true 1 2 := fun t => c375 h h1 _x26 _x35 t _x29 h9
  have h14 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h10)
  have h15 : p true 1 4 := Classical.byContradiction (fun t => c1502 h h11 h13 h6 h10 t h12 _x40 h4)
  have h16 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h12)
  have h17 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h13)
  have h18 : ¬ p false 0 5 := fun t => c662 h t h8 h14 h5 h16 h0
  have h19 : ¬ p false 1 3 := fun t => c784 h t h17 h14 h5 h3 h0
  have h20 : ¬ p true 5 6 := fun t => c589 h _x26 _x25 h15 _x29 h9 t
  have h21 : ¬ p false 1 6 := fun t => c746 h t h17 h7 h0 h3 h5
  have h22 : ¬ p false 1 5 := fun t => c782 h t h17 h14 h5 h16 h0
  have h23 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h20)
  have h24 : ¬ p false 0 4 := fun t => c628 h t h8 h7 h0 h23 h5
  have h25 : ¬ p false 1 4 := fun t => c748 h t h17 h7 h0 h23 h5
  exact c5630 h h18 _x6 h25 h22 h19 h21 h23 h24 h16 h3 h14
theorem c9367 (_x33 : p true 2 3) (_x28 : p true 1 2) (_x23 : p true 0 2) (_x32 : ¬ p true 1 6) (_x25 : p true 0 4) (_x17 : p false 3 5) (_x27 : p true 0 6) (_x35 : p true 2 5) (_x22 : p true 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h1 : ¬ p true 5 6 := fun t => c275 h _x27 _x22 _x29 _x33 _x35 t
  have h2 : ¬ p true 2 6 := fun t => c373 h _x27 _x26 h0 _x29 _x33 t
  have h3 : ¬ p true 1 4 := fun t => c133 h _x26 _x25 t _x29 _x33 _x35
  have h4 : ¬ p true 2 4 := fun t => c137 h _x26 _x25 t _x33 _x29 h0
  exact c9267 h h2 h1 h3 h4 _x25 _x23 _x32 _x17 _x28 _x35 _x40 _x26 _x29
theorem c9368 (_x15 : p false 2 6) (_x33 : ¬ p true 2 3) (_x28 : p true 1 2) (_x38 : ¬ p true 3 5) (_x2 : ¬ p false 0 2) (_x32 : ¬ p true 1 6) (_x25 : p true 0 4) (_x6 : ¬ p false 0 6) (_x35 : p true 2 5) (_x22 : p true 0 1) (_x31 : p true 1 5) (_x19 : p false 4 5) (_x41 : ¬ p true 4 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h3 : ¬ p true 3 6 := fun t => c331 h h1 h2 _x35 _x31 _x29 t
  have h4 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h3)
  have h5 : ¬ p true 3 4 := fun t => c99 h _x25 h2 _x35 _x31 _x29 t
  have h6 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h5)
  have h7 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h8 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t _x6 _x29)
  have h9 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h10 : ¬ p false 1 4 := fun t => c844 h h7 t _x19 h8 h0 _x15
  have h11 : p true 1 4 := Classical.byContradiction (fun t => c9 h h10 t)
  have h12 : ¬ p true 5 6 := fun t => c467 h h1 _x25 h11 _x28 _x35 t
  have h13 : ¬ p true 2 4 := fun t => c9278 h t _x38 _x33 h5 _x25 h11 _x32 _x28 _x35 _x22 _x31 _x41 _x29
  have h14 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h12)
  have h15 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h13)
  exact c9356 h _x15 h14 h9 h4 h6 _x2 h15 h0 h8 _x6 _x19
theorem c9369 (_x7 : ¬ p false 1 2) (_x2 : ¬ p false 0 2) (_x14 : ¬ p false 2 5) (_x1 : ¬ p false 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : ¬ p false 0 6 := fun t => c9336 h t _x14 _x1 _x40 _x26 _x29
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c6 h h2 t)
  have h4 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h5 : ¬ p true 3 6 := fun t => c331 h h3 h4 h1 h0 _x29 t
  have h6 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h5)
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h8 : p true 0 4 := Classical.byContradiction (fun t => c9352 h t _x14 _x1 _x40 _x26 _x29)
  have h9 : ¬ p true 1 6 := fun t => c9366 h t h8 h2 h1 h7 _x40 _x26 _x29
  have h10 : ¬ p true 3 5 := fun t => c9316 h h4 h8 h9 t h1 h7 _x40 _x26 _x29
  have h11 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h9)
  have h12 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t h2 _x29)
  have h13 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h14 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h15 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h16 : ¬ p true 2 3 := fun t => c9367 h t h15 h4 h9 h8 h12 h3 h1 h7 _x40 _x26 _x29
  have h17 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h16)
  have h18 : ¬ p false 2 6 := fun t => c9368 h t h16 h15 h10 _x2 h9 h8 h2 h1 h7 h0 h13 h14 _x29
  have h19 : p true 2 6 := Classical.byContradiction (fun t => c15 h h18 t)
  have h20 : ¬ p true 1 4 := fun t => c471 h h3 h8 t h0 h1 h19
  have h21 : ¬ p true 0 3 := fun t => c9268 h h19 h20 h8 t h9 h15 h1 h7 _x40 _x26 _x29
  have h22 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h20)
  have h23 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h21)
  have h24 : p true 2 4 := Classical.byContradiction (fun t => c1642 h h21 h16 h10 h5 h20 t _x40 h14)
  have h25 : ¬ p false 0 5 := fun t => c578 h t h23 h6 h11 h22 h13
  have h26 : ¬ p true 5 6 := fun t => c415 h h8 h7 h0 t h19 h24
  have h27 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h26)
  have h28 : ¬ p false 2 4 := fun t => c826 h h11 h22 t h17 h12 h27
  have h29 : ¬ p false 0 4 := fun t => c576 h t h23 h12 h27 h11 h22
  exact c918 h _x1 h29 h25 h2 _x7 h28 _x14 h18
theorem c9370 (_x2 : ¬ p false 0 2) (_x14 : ¬ p false 2 5) (_x1 : ¬ p false 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : ¬ p false 0 6 := fun t => c9336 h t _x14 _x1 _x40 _x26 _x29
  have h3 : p true 0 4 := Classical.byContradiction (fun t => c9352 h t _x14 _x1 _x40 _x26 _x29)
  have h4 : ¬ p true 1 6 := fun t => c9366 h t h3 h2 h1 h0 _x40 _x26 _x29
  have h5 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h4)
  have h6 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t h2 _x29)
  have h7 : p true 0 6 := Classical.byContradiction (fun t => c6 h h2 t)
  have h8 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h9 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h10 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h11 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h10)
  have h12 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h13 : ¬ p true 3 6 := fun t => c331 h h7 h12 h1 h8 _x29 t
  have h14 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h13)
  have h15 : p false 1 2 := Classical.byContradiction (fun t => c9369 h t _x2 _x14 _x1 _x40 _x26 _x29)
  have h16 : ¬ p false 2 3 := fun t => c746 h h5 h15 t h6 h9 h11
  have h17 : ¬ p false 2 4 := fun t => c758 h h5 h15 t h9 h6 h14
  have h18 : p true 2 3 := Classical.byContradiction (fun t => c12 h h16 t)
  have h19 : p true 2 4 := Classical.byContradiction (fun t => c13 h h17 t)
  exact c137 h _x26 h3 h19 h18 _x29 h8
theorem c9371 (_x33 : p true 2 3) (_x28 : p true 1 2) (_x32 : ¬ p true 1 6) (_x25 : p true 0 4) (_x27 : p true 0 6) (_x35 : p true 2 5) (_x22 : p true 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 3 6 := fun t => c375 h _x27 _x26 _x35 _x28 _x29 t
  have h1 : ¬ p true 3 4 := fun t => c139 h _x26 _x25 t _x29 _x28 _x35
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h3 : ¬ p true 5 6 := fun t => c275 h _x27 _x22 _x29 _x33 _x35 t
  have h4 : ¬ p true 2 6 := fun t => c373 h _x27 _x26 h2 _x29 _x33 t
  have h5 : ¬ p true 1 4 := fun t => c133 h _x26 _x25 t _x29 _x33 _x35
  have h6 : ¬ p true 2 4 := fun t => c137 h _x26 _x25 t _x33 _x29 h2
  exact c1837 h h5 h6 h1 _x40 _x32 h4 h0 h3
theorem c9372 (_x15 : p false 2 6) (_x12 : p false 2 3) (_x16 : p false 3 4) (_x7 : ¬ p false 1 2) (_x2 : p false 0 2) (_x11 : p false 1 6) (_x6 : ¬ p false 0 6) (_x35 : p true 2 5) (_x19 : p false 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h0)
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : ¬ p true 3 6 := fun t => c375 h h2 _x26 _x35 h3 _x29 t
  have h5 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h4)
  have h6 : ¬ p false 0 5 := fun t => c630 h t _x2 _x12 h5 h1 _x19
  have h7 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t _x6 _x29)
  have h8 : ¬ p false 0 3 := fun t => c664 h t _x2 _x15 h1 _x19 h7
  have h9 : ¬ p false 1 5 := fun t => c860 h _x11 t _x19 _x16 _x12 _x15
  have h10 : ¬ p false 1 4 := fun t => c844 h _x11 t _x19 h7 _x12 _x15
  have h11 : ¬ p false 0 4 := fun t => c660 h t _x2 _x15 h5 h7 _x19
  have h12 : p true 0 3 := Classical.byContradiction (fun t => c3 h h8 t)
  have h13 : p true 1 4 := Classical.byContradiction (fun t => c9 h h10 t)
  have h14 : p false 1 3 := Classical.byContradiction (fun t => c866 h h8 h11 h6 _x6 _x7 t h10 h9)
  have h15 : ¬ p true 2 4 := fun t => c111 h _x26 h12 _x29 h13 t _x35
  have h16 : ¬ p false 2 4 := fun t => c814 h _x11 h14 h7 _x19 t _x15
  exact c13 h h16 h15
theorem c9373 (_x7 : ¬ p false 1 2) (_x14 : ¬ p false 2 5) (_x1 : ¬ p false 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 2 := Classical.byContradiction (fun t => c9370 h t _x14 _x1 _x40 _x26 _x29)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : ¬ p false 0 6 := fun t => c9336 h t _x14 _x1 _x40 _x26 _x29
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c9352 h t _x14 _x1 _x40 _x26 _x29)
  have h5 : ¬ p true 1 6 := fun t => c9366 h t h4 h3 h2 h1 _x40 _x26 _x29
  have h6 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h5)
  have h7 : p true 0 6 := Classical.byContradiction (fun t => c6 h h3 t)
  have h8 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h9 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h10 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h11 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h10)
  have h12 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h13 : ¬ p true 3 4 := fun t => c139 h _x26 h4 t _x29 h12 h2
  have h14 : ¬ p true 3 6 := fun t => c375 h h7 _x26 h2 h12 _x29 t
  have h15 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h13)
  have h16 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h14)
  have h17 : ¬ p true 2 3 := fun t => c9371 h t h12 h5 h4 h7 h2 h1 _x40 _x26 _x29
  have h18 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h17)
  have h19 : ¬ p false 0 5 := fun t => c630 h t h0 h18 h16 h11 h9
  have h20 : ¬ p false 2 6 := fun t => c9372 h t h18 h15 _x7 h0 h6 h3 h2 h9 _x26 _x29
  have h21 : p true 2 6 := Classical.byContradiction (fun t => c15 h h20 t)
  have h22 : ¬ p true 1 4 := fun t => c471 h h7 h4 t h8 h2 h21
  have h23 : ¬ p true 0 3 := fun t => c9268 h h21 h22 h4 t h5 h12 h2 h1 _x40 _x26 _x29
  have h24 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h22)
  have h25 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h23)
  have h26 : ¬ p false 0 4 := fun t => c208 h t h0 h18 h16 h6 h24
  have h27 : ¬ p false 2 4 := fun t => c212 h h25 h0 t h24 h6 h16
  exact c918 h _x1 h26 h19 h3 _x7 h27 _x14 h20
theorem c9374 (_x14 : ¬ p false 2 5) (_x1 : ¬ p false 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h3 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h3)
  have h5 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h6 : ¬ p false 0 6 := fun t => c9336 h t _x14 _x1 _x40 _x26 _x29
  have h7 : p true 0 6 := Classical.byContradiction (fun t => c6 h h6 t)
  have h8 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t h6 _x29)
  have h9 : p true 0 4 := Classical.byContradiction (fun t => c9352 h t _x14 _x1 _x40 _x26 _x29)
  have h10 : ¬ p true 1 6 := fun t => c9366 h t h9 h6 h5 h0 _x40 _x26 _x29
  have h11 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h10)
  have h12 : p false 1 2 := Classical.byContradiction (fun t => c9373 h t _x14 _x1 _x40 _x26 _x29)
  have h13 : ¬ p false 2 3 := fun t => c746 h h11 h12 t h8 h2 h4
  have h14 : p true 2 3 := Classical.byContradiction (fun t => c12 h h13 t)
  have h15 : ¬ p true 3 6 := fun t => c287 h h7 h0 h1 h5 h14 t
  have h16 : ¬ p true 5 6 := fun t => c275 h h7 h0 _x29 h14 h5 t
  have h17 : ¬ p true 2 6 := fun t => c373 h h7 _x26 h1 _x29 h14 t
  have h18 : ¬ p true 3 4 := fun t => c59 h h9 h0 h1 h5 h14 t
  have h19 : ¬ p true 1 4 := fun t => c133 h _x26 h9 t _x29 h14 h5
  have h20 : ¬ p true 2 4 := fun t => c137 h _x26 h9 t h14 _x29 h1
  exact c1837 h h19 h20 h18 _x40 h10 h17 h15 h16
theorem c9375 (_x9 : p false 1 4) (_x11 : ¬ p false 1 6) (_x15 : ¬ p false 2 6) (_x13 : ¬ p false 2 4) (_x12 : ¬ p false 2 3) (_x18 : p false 3 6) (_x21 : p false 5 6) (_x17 : p false 3 5) (_x2 : ¬ p false 0 2) (_x6 : p false 0 6) (_x4 : p false 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : ¬ p false 1 5 := fun t => c590 h _x6 _x4 _x9 t _x17 _x18
  have h1 : ¬ p false 1 3 := fun t => c586 h _x6 _x4 _x9 t _x17 _x21
  exact c1175 h _x1 h1 h0 _x11 _x2 _x12 _x13 _x15
theorem c9376 (_x11 : ¬ p false 1 6) (_x15 : ¬ p false 2 6) (_x18 : p false 3 6) (_x21 : p false 5 6) (_x17 : p false 3 5) (_x2 : ¬ p false 0 2) (_x6 : p false 0 6) (_x32 : p true 1 6) (_x4 : p false 0 4) (_x14 : p false 2 5) (_x1 : ¬ p false 0 1) (_x19 : p false 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h1 : ¬ p false 2 4 := fun t => c710 h _x6 _x4 t _x14 _x17 _x18
  have h2 : ¬ p false 2 3 := fun t => c722 h _x6 _x4 _x19 _x14 t _x18
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h4 : ¬ p false 1 4 := fun t => c9375 h t _x11 _x15 h1 h2 _x18 _x21 _x17 _x2 _x6 _x4 _x1
  have h5 : ¬ p false 1 5 := fun t => c8933 h _x14 _x6 h4 h0 _x18 _x32 h3 t _x19 _x26 _x29
  exact c1170 h _x1 h4 h5 _x11 _x2 h2 h1 _x15
theorem c9377 (_x2 : ¬ p false 0 2) (_x28 : p true 1 2) (_x32 : p true 1 6) (_x35 : p true 2 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c9344 h _x32 _x25 t _x35 h0 _x40 _x26 _x29)
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c9374 h t _x1 _x40 _x26 _x29)
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h5 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h6 : ¬ p true 3 5 := fun t => c9290 h h5 _x32 t _x35 h0 _x40 _x26 _x29
  have h7 : ¬ p true 5 6 := fun t => c9324 h t h5 _x25 _x32 _x35 h0 _x40 _x26 _x29
  have h8 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h6)
  have h9 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h7)
  have h10 : ¬ p true 3 6 := fun t => c9284 h _x32 h8 t _x28 h1 _x35 h0 h4 _x26 _x29
  have h11 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h10)
  have h12 : ¬ p false 2 3 := fun t => c722 h h1 h2 h4 h3 t h11
  have h13 : ¬ p false 2 4 := fun t => c710 h h1 h2 t h3 h8 h11
  have h14 : p true 2 4 := Classical.byContradiction (fun t => c13 h h13 t)
  have h15 : ¬ p true 3 4 := fun t => c39 h _x26 h0 _x29 t h14 _x35
  have h16 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h15)
  have h17 : ¬ p false 2 6 := fun t => c718 h h1 h2 h16 h8 h3 t
  have h18 : p true 2 6 := Classical.byContradiction (fun t => c15 h h17 t)
  have h19 : ¬ p true 0 3 := fun t => c353 h _x26 t _x29 _x32 h18 _x35
  have h20 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h19)
  have h21 : p false 1 6 := Classical.byContradiction (fun t => c9376 h t h17 h11 h9 h8 _x2 h1 _x32 h2 h3 _x1 h4 _x26 _x29)
  have h22 : ¬ p false 1 3 := fun t => c604 h h1 h2 h4 h8 t h21
  have h23 : ¬ p false 1 5 := fun t => c598 h h1 h2 h16 h8 t h21
  have h24 : ¬ p false 1 4 := fun t => c574 h h1 h20 h8 h4 t h21
  exact c1185 h _x1 h22 h24 h23 _x2 h12 h13 h17
theorem c9378 (_x18 : p false 3 6) (_x11 : ¬ p false 1 6) (_x10 : ¬ p false 1 5) (_x17 : ¬ p false 3 5) (_x2 : p false 0 2) (_x7 : ¬ p false 1 2) (_x6 : p false 0 6) (_x4 : p false 0 4) (_x14 : p false 2 5) (_x1 : ¬ p false 0 1) (_x19 : p false 4 5) (_x20 : p false 4 6) : False := by
  have h0 : ¬ p false 3 4 := fun t => c650 h _x6 _x2 _x14 _x19 t _x18
  have h1 : ¬ p false 2 3 := fun t => c722 h _x6 _x4 _x19 _x14 t _x18
  have h2 : ¬ p false 0 3 := fun t => c652 h t _x2 _x14 _x19 _x20 _x18
  exact c1226 h _x1 _x7 _x10 _x11 h2 h1 h0 _x17
theorem c9379 (_x39 : p true 3 6) (_x28 : p true 1 2) (_x6 : p false 0 6) (_x32 : p true 1 6) (_x35 : p true 2 5) (_x14 : p false 2 5) (_x22 : p true 0 1) (_x19 : p false 4 5) (_x20 : p false 4 6) (_x26 : p true 0 5) : False := by
  have h0 : ¬ p true 2 3 := fun t => c303 h _x26 _x22 _x32 _x39 t _x35
  have h1 : ¬ p true 0 3 := fun t => c367 h _x26 t _x39 _x32 _x28 _x35
  have h2 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h0)
  have h3 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h1)
  exact c674 h _x6 h3 h2 _x14 _x19 _x20
theorem c9380 (_x28 : p true 1 2) (_x32 : p true 1 6) (_x35 : p true 2 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c9344 h _x32 _x25 t _x35 h0 _x40 _x26 _x29)
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c9374 h t _x1 _x40 _x26 _x29)
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h5 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h5)
  have h7 : p false 0 2 := Classical.byContradiction (fun t => c9377 h t _x28 _x32 _x35 _x25 _x1 _x40 _x26 _x29)
  have h8 : ¬ p true 3 6 := fun t => c9379 h t _x28 h1 _x32 _x35 h3 h0 h4 h6 _x26
  have h9 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h8)
  have h10 : ¬ p false 3 4 := fun t => c650 h h1 h7 h3 h4 t h9
  have h11 : ¬ p false 3 5 := fun t => c648 h h2 h7 h3 t h9 h6
  have h12 : ¬ p false 2 3 := fun t => c722 h h1 h2 h4 h3 t h9
  have h13 : ¬ p false 0 3 := fun t => c652 h t h7 h3 h4 h6 h9
  have h14 : p true 3 4 := Classical.byContradiction (fun t => c16 h h10 t)
  have h15 : p true 3 5 := Classical.byContradiction (fun t => c17 h h11 t)
  have h16 : p true 2 3 := Classical.byContradiction (fun t => c12 h h12 t)
  have h17 : p true 0 3 := Classical.byContradiction (fun t => c3 h h13 t)
  have h18 : ¬ p true 2 4 := fun t => c39 h _x26 h0 _x29 h14 t _x35
  exact c9209 h h16 h18 h17 h8 _x25 _x32 h15 _x28 _x35 h0 _x40 _x26 _x29
theorem c9381 (_x18 : p false 3 6) (_x30 : p true 1 4) (_x21 : p false 5 6) (_x17 : p false 3 5) (_x2 : ¬ p false 0 2) (_x11 : ¬ p false 1 6) (_x6 : p false 0 6) (_x32 : p true 1 6) (_x35 : p true 2 5) (_x4 : p false 0 4) (_x14 : p false 2 5) (_x1 : ¬ p false 0 1) (_x19 : p false 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : ¬ p false 2 3 := fun t => c722 h _x6 _x4 _x19 _x14 t _x18
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c9376 h _x11 t _x18 _x21 _x17 _x2 _x6 _x32 _x4 _x14 _x1 _x19 _x26 _x29)
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c12 h h1 t)
  have h4 : ¬ p false 3 4 := fun t => c718 h _x6 _x4 t _x17 _x14 h2
  have h5 : ¬ p true 3 4 := fun t => c51 h _x26 h0 _x30 t h3 _x35
  exact c16 h h4 h5
theorem c9382 (_x2 : ¬ p false 0 2) (_x32 : p true 1 6) (_x35 : p true 2 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c9374 h t _x1 _x40 _x26 _x29)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c9344 h _x32 _x25 t _x35 h3 _x40 _x26 _x29)
  have h5 : ¬ p true 1 2 := fun t => c9380 h t _x32 _x35 _x25 _x1 _x40 _x26 _x29
  have h6 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h5)
  have h7 : ¬ p false 1 6 := fun t => c484 h h4 h0 h2 h1 h6 t
  have h8 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h9 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h10 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h9)
  have h11 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h12 : ¬ p true 3 5 := fun t => c9290 h h11 _x32 t _x35 h3 _x40 _x26 _x29
  have h13 : ¬ p true 5 6 := fun t => c9324 h t h11 _x25 _x32 _x35 h3 _x40 _x26 _x29
  have h14 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h12)
  have h15 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h13)
  have h16 : ¬ p false 1 4 := fun t => c466 h h4 h0 t h6 h1 h15
  have h17 : p true 1 4 := Classical.byContradiction (fun t => c9 h h16 t)
  have h18 : ¬ p false 3 6 := fun t => c9381 h t h17 h15 h14 _x2 h7 h4 _x32 _x35 h0 h1 _x1 h2 _x26 _x29
  have h19 : p true 3 6 := Classical.byContradiction (fun t => c18 h h18 t)
  have h20 : ¬ p true 2 6 := fun t => c283 h _x26 h3 _x29 h19 t _x35
  have h21 : ¬ p true 0 3 := fun t => c333 h t h11 _x35 h8 _x32 h19
  have h22 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h20)
  have h23 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h21)
  exact c692 h h0 h23 h14 h1 h22 h10
theorem c9383 (_x39 : ¬ p true 3 6) (_x38 : p true 3 5) (_x32 : p true 1 6) (_x35 : p true 2 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 2 := Classical.byContradiction (fun t => c9382 h t _x32 _x35 _x25 _x1 _x40 _x26 _x29)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c9344 h _x32 _x25 t _x35 h1 _x40 _x26 _x29)
  have h3 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h4 : p false 2 5 := Classical.byContradiction (fun t => c9374 h t _x1 _x40 _x26 _x29)
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h6 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h6)
  have h8 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h9 : ¬ p false 3 4 := fun t => c650 h h2 h0 h4 h5 t h8
  have h10 : ¬ p false 2 3 := fun t => c722 h h2 h3 h5 h4 t h8
  have h11 : ¬ p false 0 3 := fun t => c652 h t h0 h4 h5 h7 h8
  have h12 : p true 3 4 := Classical.byContradiction (fun t => c16 h h9 t)
  have h13 : p true 2 3 := Classical.byContradiction (fun t => c12 h h10 t)
  have h14 : p true 0 3 := Classical.byContradiction (fun t => c3 h h11 t)
  have h15 : ¬ p true 2 4 := fun t => c39 h _x26 h1 _x29 h12 t _x35
  have h16 : ¬ p true 0 6 := fun t => c377 h t _x26 _x35 h13 _x29 _x32
  have h17 : ¬ p true 2 6 := fun t => c299 h _x26 h1 _x32 t h13 _x38
  have h18 : ¬ p true 5 6 := fun t => c307 h h14 h1 _x32 t _x35 h13
  exact c9291 h h18 h15 h17 h16 _x39 h13 _x25 _x35 h1 _x40 _x26
theorem c9384 (_x17 : ¬ p false 3 5) (_x32 : p true 1 6) (_x35 : p true 2 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c9344 h _x32 _x25 t _x35 h0 _x40 _x26 _x29)
  have h2 : ¬ p true 1 2 := fun t => c9380 h t _x32 _x35 _x25 _x1 _x40 _x26 _x29
  have h3 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h2)
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h5 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h5)
  have h7 : p false 0 2 := Classical.byContradiction (fun t => c9382 h t _x32 _x35 _x25 _x1 _x40 _x26 _x29)
  have h8 : ¬ p false 1 5 := fun t => c434 h h1 h7 h3 t h4 h6
  have h9 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h10 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h11 : ¬ p true 0 2 := fun t => c9290 h t _x32 h10 _x35 h0 _x40 _x26 _x29
  have h12 : p true 3 6 := Classical.byContradiction (fun t => c9383 h t h10 _x32 _x35 _x25 _x1 _x40 _x26 _x29)
  have h13 : ¬ p true 2 6 := fun t => c283 h _x26 h0 _x29 h12 t _x35
  have h14 : ¬ p true 2 3 := fun t => c303 h _x26 h0 _x32 h12 t _x35
  have h15 : p true 3 4 := Classical.byContradiction (fun t => c1503 h h11 h2 h14 h13 _x25 t _x40 h5)
  have h16 : p true 1 4 := Classical.byContradiction (fun t => c1504 h h11 h2 h14 h13 _x25 t _x40 h5)
  have h17 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h14)
  have h18 : ¬ p true 5 6 := fun t => c517 h _x26 h0 h16 h15 h12 t
  have h19 : ¬ p false 5 6 := fun t => c9294 h t h17 h9 h7 _x17 h3 h8 h1 _x1 h4 _x29
  exact c21 h h19 h18
theorem c9385 (_x32 : p true 1 6) (_x35 : p true 2 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c9374 h t _x1 _x40 _x26 _x29)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h4 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h4)
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c9344 h _x32 _x25 t _x35 h2 _x40 _x26 _x29)
  have h7 : p false 0 2 := Classical.byContradiction (fun t => c9382 h t _x32 _x35 _x25 _x1 _x40 _x26 _x29)
  have h8 : p false 3 5 := Classical.byContradiction (fun t => c9384 h t _x32 _x35 _x25 _x1 _x40 _x26 _x29)
  have h9 : ¬ p false 3 6 := fun t => c648 h h0 h7 h1 h8 t h5
  have h10 : ¬ p false 2 3 := fun t => c626 h h6 h7 t h8 h3 h5
  have h11 : p true 3 6 := Classical.byContradiction (fun t => c18 h h9 t)
  have h12 : p true 2 3 := Classical.byContradiction (fun t => c12 h h10 t)
  exact c303 h _x26 h2 _x32 h11 h12 _x35
theorem c9386 (_x18 : p false 3 6) (_x17 : p false 3 5) (_x2 : ¬ p false 0 2) (_x6 : p false 0 6) (_x32 : ¬ p true 1 6) (_x35 : p true 2 5) (_x4 : p false 0 4) (_x1 : ¬ p false 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h2 : ¬ p false 1 3 := fun t => c604 h _x6 _x4 h1 _x17 t h0
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c9374 h t _x1 _x40 _x26 _x29)
  have h4 : ¬ p false 1 2 := fun t => c484 h _x6 _x4 h1 h3 t h0
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h6 : ¬ p false 2 3 := fun t => c722 h _x6 _x4 h1 h3 t _x18
  have h7 : ¬ p false 2 4 := fun t => c710 h _x6 _x4 t h3 _x17 _x18
  have h8 : p true 2 4 := Classical.byContradiction (fun t => c13 h h7 t)
  have h9 : ¬ p true 3 4 := fun t => c39 h _x26 h5 _x29 t h8 _x35
  have h10 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h9)
  have h11 : ¬ p false 2 6 := fun t => c718 h _x6 _x4 h10 _x17 h3 t
  have h12 : ¬ p false 1 5 := fun t => c598 h _x6 _x4 h10 _x17 t h0
  have h13 : p false 1 4 := Classical.byContradiction (fun t => c1185 h _x1 h2 t h12 _x2 h6 h7 h11)
  have h14 : p false 0 3 := Classical.byContradiction (fun t => c9272 h _x2 t _x32 _x17 h4 h12 _x6 _x35 h5 _x40 _x26 _x29)
  exact c574 h _x6 h14 _x17 h1 h13 h0
theorem c9387 (_x2 : ¬ p false 0 2) (_x6 : p false 0 6) (_x35 : p true 2 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c9374 h t _x1 _x40 _x26 _x29)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h3 : ¬ p true 1 6 := fun t => c9385 h t _x35 _x25 _x1 _x40 _x26 _x29
  have h4 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h3)
  have h5 : ¬ p false 1 2 := fun t => c484 h _x6 h0 h2 h1 t h4
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h7 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h8 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h7)
  have h9 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h10 : ¬ p true 3 5 := fun t => c9308 h h9 _x25 h3 t _x35 h6 _x40 _x26 _x29
  have h11 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h10)
  have h12 : ¬ p false 3 6 := fun t => c9386 h t h11 _x2 _x6 h3 _x35 h0 _x1 _x40 _x26 _x29
  have h13 : p true 3 6 := Classical.byContradiction (fun t => c18 h h12 t)
  have h14 : ¬ p true 2 6 := fun t => c283 h _x26 h6 _x29 h13 t _x35
  have h15 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h14)
  have h16 : ¬ p false 0 3 := fun t => c692 h h0 t h11 h1 h15 h8
  exact c9270 h h15 _x2 h16 h3 h11 h5 _x6 _x35 h6 _x40 _x26 _x29
theorem c9388 (_x6 : p false 0 6) (_x35 : p true 2 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 1 6 := fun t => c9385 h t _x35 _x25 _x1 _x40 _x26 _x29
  have h1 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h0)
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c9374 h t _x1 _x40 _x26 _x29)
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h6 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h6)
  have h8 : ¬ p false 1 2 := fun t => c484 h _x6 h2 h5 h3 t h1
  have h9 : p true 1 2 := Classical.byContradiction (fun t => c7 h h8 t)
  have h10 : p false 0 2 := Classical.byContradiction (fun t => c9387 h t _x6 _x35 _x25 _x1 _x40 _x26 _x29)
  have h11 : ¬ p false 1 4 := fun t => c454 h _x6 h10 h3 h5 t h1
  have h12 : p true 1 4 := Classical.byContradiction (fun t => c9 h h11 t)
  have h13 : p false 3 5 := Classical.byContradiction (fun t => c7932 h h9 _x29 h11 t)
  have h14 : ¬ p false 2 3 := fun t => c626 h _x6 h10 t h13 h5 h7
  have h15 : ¬ p false 3 4 := fun t => c646 h _x6 h10 h3 h13 t h7
  have h16 : p true 2 3 := Classical.byContradiction (fun t => c12 h h14 t)
  have h17 : p true 3 4 := Classical.byContradiction (fun t => c16 h h15 t)
  exact c51 h _x26 h4 h12 h17 h16 _x35
theorem c9389 (_x33 : p true 2 3) (_x28 : p true 1 2) (_x23 : p true 0 2) (_x35 : p true 2 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 0 6 := fun t => c9388 h t _x35 _x25 _x1 _x40 _x26 _x29
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t h0 _x29)
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c6 h h0 t)
  have h3 : ¬ p true 1 6 := fun t => c9385 h t _x35 _x25 _x1 _x40 _x26 _x29
  have h4 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h5 : p false 2 5 := Classical.byContradiction (fun t => c9374 h t _x1 _x40 _x26 _x29)
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h7 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h8 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h9 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h8)
  have h10 : ¬ p true 5 6 := fun t => c275 h h2 h6 _x29 _x33 _x35 t
  have h11 : ¬ p true 2 6 := fun t => c373 h h2 _x26 h7 _x29 _x33 t
  have h12 : ¬ p true 0 3 := fun t => c9264 h h10 _x33 _x25 _x23 t h3 h1 _x28 _x35 h6 _x40 _x26 _x29
  have h13 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h11)
  have h14 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h12)
  exact c692 h h4 h14 h1 h5 h13 h9
theorem c9390 (_x36 : ¬ p true 2 6) (_x30 : p true 1 4) (_x28 : p true 1 2) (_x23 : p true 0 2) (_x17 : p false 3 5) (_x27 : p true 0 6) (_x32 : ¬ p true 1 6) (_x35 : p true 2 5) (_x25 : ¬ p true 0 4) (_x14 : p false 2 5) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h1 : ¬ p true 3 6 := fun t => c331 h _x27 _x23 _x35 h0 _x29 t
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h3 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h3)
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h6 : ¬ p false 0 3 := fun t => c692 h h2 t _x17 _x14 h5 h4
  have h7 : p true 0 3 := Classical.byContradiction (fun t => c3 h h6 t)
  have h8 : ¬ p true 2 4 := fun t => c111 h _x26 h7 _x29 _x30 t _x35
  have h9 : ¬ p true 5 6 := fun t => c347 h _x27 h7 _x29 _x28 _x35 t
  exact c8247 h _x40 h7 h9 _x32 h8 _x23 h1 _x36 _x35 _x25 h0
theorem c9391 (_x28 : p true 1 2) (_x23 : p true 0 2) (_x35 : p true 2 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h1 : ¬ p false 0 6 := fun t => c9388 h t _x35 _x25 _x1 _x40 _x26 _x29
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c6 h h1 t)
  have h3 : ¬ p true 3 6 := fun t => c331 h h2 _x23 _x35 h0 _x29 t
  have h4 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h3)
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h6 : ¬ p true 1 6 := fun t => c9385 h t _x35 _x25 _x1 _x40 _x26 _x29
  have h7 : ¬ p true 3 5 := fun t => c9308 h _x23 _x25 h6 t _x35 h5 _x40 _x26 _x29
  have h8 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t h1 _x29)
  have h9 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h6)
  have h10 : p false 2 5 := Classical.byContradiction (fun t => c9374 h t _x1 _x40 _x26 _x29)
  have h11 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h12 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h13 : ¬ p true 2 3 := fun t => c9389 h t _x28 _x23 _x35 _x25 _x1 _x40 _x26 _x29
  have h14 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h13)
  have h15 : ¬ p false 1 4 := fun t => c842 h h9 t h11 h10 h14 h4
  have h16 : p true 1 4 := Classical.byContradiction (fun t => c9 h h15 t)
  have h17 : p true 2 6 := Classical.byContradiction (fun t => c9390 h t h16 _x28 _x23 h8 h2 h6 _x35 _x25 h10 _x40 _x26 _x29)
  have h18 : ¬ p true 0 3 := fun t => c351 h h2 t _x29 h0 _x35 h17
  have h19 : ¬ p true 2 4 := fun t => c493 h h2 _x26 h0 h16 t h17
  exact c1643 h h18 h13 h7 h3 _x25 h19 _x40 h12
theorem c9392 (_x23 : p true 0 2) (_x35 : p true 2 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 0 6 := fun t => c9388 h t _x35 _x25 _x1 _x40 _x26 _x29
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t h0 _x29)
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c6 h h0 t)
  have h3 : ¬ p true 1 6 := fun t => c9385 h t _x35 _x25 _x1 _x40 _x26 _x29
  have h4 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h3)
  have h5 : p false 2 5 := Classical.byContradiction (fun t => c9374 h t _x1 _x40 _x26 _x29)
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h7 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h8 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h9 : ¬ p true 3 6 := fun t => c331 h h2 _x23 _x35 h7 _x29 t
  have h10 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h9)
  have h11 : ¬ p true 1 2 := fun t => c9391 h t _x23 _x35 _x25 _x1 _x40 _x26 _x29
  have h12 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h11)
  have h13 : ¬ p false 3 4 := fun t => c770 h h4 h12 h5 h8 t h10
  have h14 : ¬ p false 2 4 := fun t => c758 h h4 h12 t h8 h1 h10
  have h15 : p true 3 4 := Classical.byContradiction (fun t => c16 h h13 t)
  have h16 : p true 2 4 := Classical.byContradiction (fun t => c13 h h14 t)
  exact c39 h _x26 h6 _x29 h15 h16 _x35
theorem c9393 (_x35 : p true 2 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c9374 h t _x1 _x40 _x26 _x29)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h4 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h4)
  have h6 : ¬ p true 1 6 := fun t => c9385 h t _x35 _x25 _x1 _x40 _x26 _x29
  have h7 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h6)
  have h8 : ¬ p false 0 6 := fun t => c9388 h t _x35 _x25 _x1 _x40 _x26 _x29
  have h9 : p true 0 6 := Classical.byContradiction (fun t => c6 h h8 t)
  have h10 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t h8 _x29)
  have h11 : ¬ p true 0 2 := fun t => c9392 h t _x35 _x25 _x1 _x40 _x26 _x29
  have h12 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h11)
  have h13 : ¬ p false 5 6 := fun t => c9351 h t h12 h7 h0 h10 h9 _x35 _x40 _x26 _x29
  have h14 : ¬ p false 3 6 := fun t => c648 h h0 h12 h1 h10 t h5
  have h15 : p true 5 6 := Classical.byContradiction (fun t => c21 h h13 t)
  have h16 : p true 3 6 := Classical.byContradiction (fun t => c18 h h14 t)
  have h17 : ¬ p true 2 3 := fun t => c275 h h9 h2 _x29 t _x35 h15
  have h18 : ¬ p true 1 2 := fun t => c375 h h9 _x26 _x35 t _x29 h16
  have h19 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h17)
  have h20 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h18)
  exact c746 h h7 h20 h19 h10 h3 h5
theorem c9394 (_x34 : ¬ p true 2 4) (_x28 : p true 1 2) (_x24 : p true 0 3) (_x42 : ¬ p true 5 6) (_x32 : p true 1 6) (_x38 : p true 3 5) (_x23 : p true 0 2) (_x25 : ¬ p true 0 4) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h1 : ¬ p false 2 3 := fun t => c5792 h t _x29 _x38 _x23
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c12 h h1 t)
  have h3 : ¬ p true 0 6 := fun t => c327 h t _x23 h2 _x38 h0 _x32
  have h4 : ¬ p true 3 6 := fun t => c329 h _x26 _x23 h2 t _x32 h0
  have h5 : ¬ p true 2 6 := fun t => c339 h _x26 _x23 t _x32 _x29 _x38
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c1853 h _x25 t _x34 _x40 h3 h5 h4 _x42)
  exact c7766 h _x23 h3 _x32 _x40 _x25 _x26 _x24 _x34 _x28 _x29 h6 _x38
theorem c9395 (_x28 : p true 1 2) (_x24 : p true 0 3) (_x42 : ¬ p true 5 6) (_x32 : p true 1 6) (_x38 : p true 3 5) (_x23 : p true 0 2) (_x25 : ¬ p true 0 4) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h1 : ¬ p false 2 3 := fun t => c5792 h t _x29 _x38 _x23
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c12 h h1 t)
  have h3 : ¬ p true 0 6 := fun t => c327 h t _x23 h2 _x38 h0 _x32
  have h4 : ¬ p true 3 6 := fun t => c329 h _x26 _x23 h2 t _x32 h0
  have h5 : ¬ p true 2 6 := fun t => c339 h _x26 _x23 t _x32 _x29 _x38
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c9394 h t _x28 _x24 _x42 _x32 _x38 _x23 _x25 _x40 _x26 _x29)
  have h7 : ¬ p true 3 4 := fun t => c125 h _x26 _x24 t h6 _x28 h0
  have h8 : ¬ p true 1 4 := fun t => c91 h _x26 _x23 h6 t _x29 _x38
  exact c1848 h _x25 h8 h7 _x40 h3 h5 h4 _x42
theorem c9396 (_x32 : p true 1 6) (_x17 : ¬ p false 3 5) (_x23 : p true 0 2) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : ¬ p false 2 3 := fun t => c5792 h t _x29 h0 _x23
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c12 h h1 t)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h4 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h5 : p false 2 5 := Classical.byContradiction (fun t => c9374 h t _x1 _x40 _x26 _x29)
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h7 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h8 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h9 : ¬ p true 2 6 := fun t => c339 h _x26 _x23 t _x32 _x29 h0
  have h10 : ¬ p true 5 6 := fun t => c309 h _x23 h6 _x32 t h0 h2
  have h11 : ¬ p true 3 6 := fun t => c329 h _x26 _x23 h2 t _x32 h7
  have h12 : ¬ p true 0 6 := fun t => c327 h t _x23 h2 h0 h7 _x32
  have h13 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h9)
  have h14 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h10)
  have h15 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h11)
  have h16 : ¬ p false 0 3 := fun t => c700 h h4 t h15 h13 h5 h8
  have h17 : p true 0 3 := Classical.byContradiction (fun t => c3 h h16 t)
  have h18 : ¬ p true 1 2 := fun t => c9395 h t h17 h10 _x32 h0 _x23 _x25 _x40 _x26 _x29
  have h19 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h18)
  have h20 : ¬ p false 1 4 := fun t => c466 h h3 h4 t h19 h5 h14
  have h21 : p true 1 4 := Classical.byContradiction (fun t => c9 h h20 t)
  have h22 : ¬ p true 2 4 := fun t => c7553 h _x25 h6 h10 _x23 t _x29 h20 _x17
  have h23 : ¬ p true 3 4 := fun t => c87 h _x26 _x23 h2 t h21 h7
  exact c1843 h _x25 h22 h23 _x40 h12 h9 h11 h10
theorem c9397 (_x42 : ¬ p true 5 6) (_x27 : ¬ p true 0 6) (_x24 : p true 0 3) (_x36 : ¬ p true 2 6) (_x39 : ¬ p true 3 6) (_x28 : p true 1 2) (_x32 : ¬ p true 1 6) (_x38 : p true 3 5) (_x23 : p true 0 2) (_x25 : ¬ p true 0 4) (_x22 : p true 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 2 3 := fun t => c5792 h t _x29 _x38 _x23
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c12 h h0 t)
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h3 : ¬ p true 2 4 := fun t => c8245 h _x38 _x42 _x32 t _x23 _x22 _x39 _x36 _x25 h2 _x26 _x29
  have h4 : p true 1 4 := Classical.byContradiction (fun t => c8241 h _x32 t _x27 h1 h3 _x22 _x39 _x36 _x28 _x25 _x26)
  exact c7665 h h2 _x23 _x42 _x32 _x26 _x40 _x25 _x24 h3 _x28 _x29 h4 _x38
theorem c9398 (_x34 : ¬ p true 2 4) (_x42 : p true 5 6) (_x27 : ¬ p true 0 6) (_x36 : ¬ p true 2 6) (_x39 : ¬ p true 3 6) (_x28 : p true 1 2) (_x32 : ¬ p true 1 6) (_x38 : p true 3 5) (_x23 : p true 0 2) (_x25 : ¬ p true 0 4) (_x22 : p true 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 2 3 := fun t => c5792 h t _x29 _x38 _x23
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c12 h h0 t)
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c8241 h _x32 t _x27 h1 _x34 _x22 _x39 _x36 _x28 _x25 _x26)
  exact c7667 h _x23 _x36 _x42 _x32 _x26 _x40 _x25 _x34 _x28 _x29 h2 _x38
theorem c9399 (_x27 : ¬ p true 0 6) (_x24 : p true 0 3) (_x36 : ¬ p true 2 6) (_x39 : ¬ p true 3 6) (_x28 : p true 1 2) (_x32 : ¬ p true 1 6) (_x38 : p true 3 5) (_x23 : p true 0 2) (_x25 : ¬ p true 0 4) (_x22 : p true 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h1 : p true 5 6 := Classical.byContradiction (fun t => c9397 h t _x27 _x24 _x36 _x39 _x28 _x32 _x38 _x23 _x25 _x22 _x40 _x26 _x29)
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c9398 h t h1 _x27 _x36 _x39 _x28 _x32 _x38 _x23 _x25 _x22 _x40 _x26 _x29)
  have h3 : ¬ p true 3 4 := fun t => c125 h _x26 _x24 t h2 _x28 h0
  have h4 : ¬ p true 1 4 := fun t => c91 h _x26 _x23 h2 t _x29 _x38
  exact c5202 h _x39 _x25 _x32 _x24 _x36 h0 _x27 h3 h4 _x29 _x23
theorem c9400 (_x36 : ¬ p true 2 6) (_x39 : ¬ p true 3 6) (_x17 : ¬ p false 3 5) (_x23 : p true 0 2) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c9374 h t _x1 _x40 _x26 _x29)
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h5 : ¬ p true 1 6 := fun t => c9396 h t _x17 _x23 _x25 _x1 _x40 _x26 _x29
  have h6 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h5)
  have h7 : ¬ p false 1 2 := fun t => c484 h h4 h1 h3 h2 t h6
  have h8 : p true 1 2 := Classical.byContradiction (fun t => c7 h h7 t)
  have h9 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h10 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h11 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h12 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h13 : ¬ p false 0 3 := fun t => c700 h h1 t h0 h12 h2 h3
  have h14 : p true 0 3 := Classical.byContradiction (fun t => c3 h h13 t)
  have h15 : p true 0 6 := Classical.byContradiction (fun t => c9399 h t h14 _x36 _x39 h8 h5 h9 _x23 _x25 h10 _x40 _x26 _x29)
  have h16 : ¬ p true 5 6 := fun t => c311 h h15 _x23 h8 _x29 h9 t
  have h17 : ¬ p true 2 4 := fun t => c8245 h h9 h16 h5 t _x23 h10 _x39 _x36 _x25 h11 _x26 _x29
  have h18 : p true 1 4 := Classical.byContradiction (fun t => c1852 h _x25 t h17 _x40 h5 _x36 _x39 h16)
  exact c7665 h h11 _x23 h16 h5 _x26 _x40 _x25 h14 h17 h8 _x29 h18 h9
theorem c9401 (_x34 : ¬ p true 2 4) (_x42 : ¬ p true 5 6) (_x27 : ¬ p true 0 6) (_x39 : ¬ p true 3 6) (_x32 : ¬ p true 1 6) (_x33 : p true 2 3) (_x23 : p true 0 2) (_x25 : ¬ p true 0 4) (_x31 : p true 1 5) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) : False := by
  have h0 : p true 3 4 := Classical.byContradiction (fun t => c1844 h _x25 _x34 t _x40 _x27 _x32 _x39 _x42)
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c1854 h _x25 t _x34 _x40 _x27 _x32 _x39 _x42)
  exact c87 h _x26 _x23 _x33 h0 h1 _x31
theorem c9402 (_x39 : ¬ p true 3 6) (_x17 : ¬ p false 3 5) (_x23 : p true 0 2) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c9374 h t _x1 _x40 _x26 _x29)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h4 : ¬ p true 1 6 := fun t => c9396 h t _x17 _x23 _x25 _x1 _x40 _x26 _x29
  have h5 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h4)
  have h6 : ¬ p false 1 2 := fun t => c484 h h3 h0 h2 h1 t h5
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c7 h h6 t)
  have h8 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h9 : ¬ p false 2 3 := fun t => c5792 h t _x29 h8 _x23
  have h10 : p true 2 3 := Classical.byContradiction (fun t => c12 h h9 t)
  have h11 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h12 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h13 : p true 2 6 := Classical.byContradiction (fun t => c9400 h t _x39 _x17 _x23 _x25 _x1 _x40 _x26 _x29)
  have h14 : ¬ p true 0 6 := fun t => c379 h t _x26 h8 _x29 h7 h13
  have h15 : ¬ p true 5 6 := fun t => c281 h _x23 h11 _x29 h8 t h13
  have h16 : p true 2 4 := Classical.byContradiction (fun t => c9401 h t h15 h14 _x39 h4 h10 _x23 _x25 h12 _x40 _x26)
  have h17 : ¬ p true 3 4 := fun t => c95 h _x26 _x23 h16 t _x29 h12
  have h18 : ¬ p true 1 4 := fun t => c91 h _x26 _x23 h16 t _x29 h8
  exact c1849 h _x25 h18 h17 _x40 h14 h4 _x39 h15
theorem c9404 (_x34 : p true 2 4) (_x42 : ¬ p true 5 6) (_x27 : ¬ p true 0 6) (_x36 : ¬ p true 2 6) (_x32 : ¬ p true 1 6) (_x38 : p true 3 5) (_x23 : p true 0 2) (_x25 : ¬ p true 0 4) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h1 : ¬ p true 3 4 := fun t => c95 h _x26 _x23 _x34 t _x29 h0
  have h2 : ¬ p true 1 4 := fun t => c91 h _x26 _x23 _x34 t _x29 _x38
  exact c1850 h _x25 h2 h1 _x40 _x27 _x32 _x36 _x42
theorem c9405 (_x17 : ¬ p false 3 5) (_x23 : p true 0 2) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c9374 h t _x1 _x40 _x26 _x29)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h7 : ¬ p false 2 3 := fun t => c5792 h t _x29 h5 _x23
  have h8 : p true 2 3 := Classical.byContradiction (fun t => c12 h h7 t)
  have h9 : ¬ p true 1 6 := fun t => c9396 h t _x17 _x23 _x25 _x1 _x40 _x26 _x29
  have h10 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h9)
  have h11 : ¬ p false 1 2 := fun t => c484 h h6 h0 h4 h1 t h10
  have h12 : p true 1 2 := Classical.byContradiction (fun t => c7 h h11 t)
  have h13 : p true 3 6 := Classical.byContradiction (fun t => c9402 h t _x17 _x23 _x25 _x1 _x40 _x26 _x29)
  have h14 : ¬ p true 2 6 := fun t => c271 h _x26 h2 h12 t h13 h5
  have h15 : ¬ p true 0 6 := fun t => c371 h t _x26 h3 h12 h8 h13
  have h16 : ¬ p true 5 6 := fun t => c313 h _x26 _x23 h12 _x29 h13 t
  have h17 : ¬ p true 2 4 := fun t => c9404 h t h16 h15 h14 h9 h5 _x23 _x25 _x40 _x26 _x29
  have h18 : p true 1 4 := Classical.byContradiction (fun t => c1855 h _x25 t h17 _x40 h15 h9 h14 h16)
  have h19 : p true 3 4 := Classical.byContradiction (fun t => c1845 h _x25 h17 t _x40 h15 h9 h14 h16)
  exact c87 h _x26 _x23 h8 h19 h18 h3
theorem c9406 (_x11 : ¬ p false 1 6) (_x5 : ¬ p false 0 5) (_x10 : ¬ p false 1 5) (_x6 : ¬ p false 0 6) (_x3 : ¬ p false 0 3) (_x15 : p false 2 6) (_x7 : ¬ p false 1 2) (_x17 : p false 3 5) (_x2 : ¬ p false 0 2) (_x14 : p false 2 5) (_x20 : p false 4 6) : False := by
  have h0 : p false 1 4 := Classical.byContradiction (fun t => c873 h _x2 _x3 _x5 _x6 _x7 t _x10 _x11)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c874 h _x2 _x3 _x5 _x6 _x7 t _x10 _x11)
  exact c812 h h0 h1 _x17 _x14 _x15 _x20
theorem c9407 (_x13 : p false 2 4) (_x15 : p false 2 6) (_x7 : ¬ p false 1 2) (_x18 : p false 3 6) (_x32 : p true 1 6) (_x17 : p false 3 5) (_x2 : ¬ p false 0 2) (_x4 : p false 0 4) (_x14 : p false 2 5) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h0)
  have h2 : ¬ p false 0 3 := fun t => c692 h _x4 t _x17 _x14 _x15 h1
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h4 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h6 : ¬ p false 0 6 := fun t => c710 h t _x4 _x13 _x14 _x17 _x18
  have h7 : ¬ p false 1 5 := fun t => c8961 h _x4 _x14 _x17 _x7 _x13 _x15 _x18 _x32 h3 t h5 h1 _x29
  have h8 : ¬ p false 0 5 := fun t => c712 h t _x4 _x13 _x15 _x18 _x17
  have h9 : p false 1 6 := Classical.byContradiction (fun t => c9406 h t h8 h7 h6 h2 _x15 _x7 _x17 _x2 _x14 h1)
  have h10 : ¬ p false 1 4 := fun t => c8110 h _x14 _x17 h3 h9 t _x15 _x18 h4 _x26 _x29
  have h11 : ¬ p false 1 3 := fun t => c810 h h9 t _x17 _x14 _x13 h1
  exact c876 h _x2 h2 h8 h6 _x7 h11 h10 h7
theorem c9408 (_x9 : p false 1 4) (_x5 : ¬ p false 0 5) (_x6 : ¬ p false 0 6) (_x16 : p false 3 4) (_x3 : ¬ p false 0 3) (_x15 : p false 2 6) (_x7 : ¬ p false 1 2) (_x18 : p false 3 6) (_x17 : p false 3 5) (_x2 : ¬ p false 0 2) (_x14 : p false 2 5) (_x31 : p true 1 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h1 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h1)
  have h3 : ¬ p false 1 3 := fun t => c812 h _x9 t _x17 _x14 _x15 h2
  have h4 : ¬ p false 1 6 := fun t => c8110 h _x14 _x17 h0 t _x9 _x15 _x18 _x31 _x26 _x29
  have h5 : ¬ p false 1 5 := fun t => c840 h t _x9 _x16 _x18 _x15 _x14
  exact c874 h _x2 _x3 _x5 _x6 _x7 h3 h5 h4
theorem c9409 (_x11 : ¬ p false 1 6) (_x12 : p false 2 3) (_x9 : ¬ p false 1 4) (_x5 : ¬ p false 0 5) (_x6 : ¬ p false 0 6) (_x3 : ¬ p false 0 3) (_x15 : p false 2 6) (_x7 : ¬ p false 1 2) (_x2 : ¬ p false 0 2) (_x19 : p false 4 5) (_x20 : p false 4 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c873 h _x2 _x3 _x5 _x6 _x7 _x9 t _x11)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c875 h _x2 _x3 _x5 _x6 _x7 t _x9 _x11)
  exact c798 h h0 h1 _x12 _x15 _x20 _x19
theorem c9410 (_x15 : p false 2 6) (_x7 : ¬ p false 1 2) (_x18 : p false 3 6) (_x32 : p true 1 6) (_x17 : p false 3 5) (_x2 : ¬ p false 0 2) (_x4 : p false 0 4) (_x14 : p false 2 5) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h3 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h3)
  have h5 : ¬ p false 0 3 := fun t => c692 h _x4 t _x17 _x14 _x15 h4
  have h6 : p true 0 3 := Classical.byContradiction (fun t => c3 h h5 t)
  have h7 : ¬ p false 2 4 := fun t => c9407 h t _x15 _x7 _x18 _x32 _x17 _x2 _x4 _x14 _x40 _x26 _x29
  have h8 : p true 2 4 := Classical.byContradiction (fun t => c13 h h7 t)
  have h9 : ¬ p true 3 4 := fun t => c95 h _x26 h0 h8 t _x29 h1
  have h10 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h9)
  have h11 : ¬ p false 0 6 := fun t => c718 h t _x4 h10 _x17 _x14 _x15
  have h12 : ¬ p false 0 5 := fun t => c720 h t _x4 h10 _x18 _x15 _x14
  have h13 : p true 0 6 := Classical.byContradiction (fun t => c6 h h11 t)
  have h14 : ¬ p false 1 4 := fun t => c9408 h t h12 h11 h10 h5 _x15 _x7 _x18 _x17 _x2 _x14 h1 _x26 _x29
  have h15 : p true 1 4 := Classical.byContradiction (fun t => c9 h h14 t)
  have h16 : ¬ p true 2 3 := fun t => c239 h h13 h6 t h8 h15 _x32
  have h17 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h16)
  have h18 : p false 1 6 := Classical.byContradiction (fun t => c9409 h t h17 h14 h12 h11 h5 _x15 _x7 _x2 h2 h4)
  have h19 : ¬ p false 1 3 := fun t => c806 h h18 t h10 h2 _x14 _x15
  have h20 : ¬ p false 1 5 := fun t => c860 h h18 t h2 h10 h17 _x15
  exact c876 h _x2 h5 h12 h11 _x7 h19 h14 h20
theorem c9411 (_x9 : p false 1 4) (_x11 : ¬ p false 1 6) (_x5 : ¬ p false 0 5) (_x12 : p false 2 3) (_x3 : ¬ p false 0 3) (_x6 : ¬ p false 0 6) (_x13 : p false 2 4) (_x21 : p false 5 6) (_x7 : ¬ p false 1 2) (_x18 : p false 3 6) (_x2 : ¬ p false 0 2) (_x14 : p false 2 5) (_x20 : p false 4 6) : False := by
  have h0 : ¬ p false 1 3 := fun t => c824 h _x9 t _x18 _x21 _x14 _x13
  have h1 : ¬ p false 1 5 := fun t => c848 h t _x9 _x20 _x18 _x12 _x14
  exact c874 h _x2 _x3 _x5 _x6 _x7 h0 h1 _x11
theorem c9412 (_x11 : ¬ p false 1 6) (_x5 : ¬ p false 0 5) (_x12 : p false 2 3) (_x3 : ¬ p false 0 3) (_x6 : ¬ p false 0 6) (_x13 : p false 2 4) (_x21 : p false 5 6) (_x7 : ¬ p false 1 2) (_x18 : p false 3 6) (_x2 : ¬ p false 0 2) (_x14 : p false 2 5) (_x19 : p false 4 5) (_x20 : p false 4 6) : False := by
  have h0 : ¬ p false 1 4 := fun t => c9411 h t _x11 _x5 _x12 _x3 _x6 _x13 _x21 _x7 _x18 _x2 _x14 _x20
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c5085 h t h0 _x6 _x2 _x5 _x18 _x3 _x13 _x19 _x7 _x12)
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c873 h _x2 _x3 _x5 _x6 _x7 h0 t _x11)
  exact c792 h h2 h1 _x12 _x13 _x20 _x21
theorem c9413 (_x34 : ¬ p true 2 4) (_x21 : p false 5 6) (_x7 : ¬ p false 1 2) (_x39 : ¬ p true 3 6) (_x32 : p true 1 6) (_x17 : p false 3 5) (_x2 : ¬ p false 0 2) (_x25 : ¬ p true 0 4) (_x14 : p false 2 5) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h2 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h3 : ¬ p false 2 6 := fun t => c9410 h t _x7 h2 _x32 _x17 _x2 h1 _x14 _x40 _x26 _x29
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c15 h h3 t)
  have h5 : ¬ p true 3 5 := fun t => c339 h _x26 h0 h4 _x32 _x29 t
  have h6 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h7 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h8 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h9 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h8)
  have h10 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h11 : p true 0 3 := Classical.byContradiction (fun t => c8940 h _x34 t _x25 _x14 h5 _x39 _x32 h0 _x40 _x26 _x29)
  have h12 : ¬ p false 0 6 := fun t => c710 h t h1 h10 _x14 _x17 h2
  have h13 : ¬ p false 0 3 := fun t => c704 h h1 t h2 _x21 _x14 h10
  have h14 : ¬ p true 2 3 := fun t => c361 h _x26 h11 t h4 _x32 h6
  have h15 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h14)
  have h16 : ¬ p false 0 5 := fun t => c728 h t h1 h9 h2 h15 _x14
  have h17 : p false 1 6 := Classical.byContradiction (fun t => c9412 h t h16 h15 h13 h12 h10 _x21 _x7 h2 _x2 _x14 h7 h9)
  have h18 : ¬ p false 1 3 := fun t => c810 h h17 t _x17 _x14 h10 h9
  have h19 : ¬ p false 1 4 := fun t => c830 h h17 t h10 _x14 _x17 h2
  have h20 : ¬ p false 1 5 := fun t => c854 h h17 t _x17 h15 h10 h9
  exact c876 h _x2 h13 h16 h12 _x7 h18 h19 h20
theorem c9414 (_x6 : p false 0 6) (_x16 : p false 3 4) (_x21 : p false 5 6) (_x15 : ¬ p false 2 6) (_x18 : p false 3 6) (_x32 : p true 1 6) (_x17 : p false 3 5) (_x2 : ¬ p false 0 2) (_x4 : p false 0 4) (_x1 : ¬ p false 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c9374 h t _x1 _x40 _x26 _x29)
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h4 : ¬ p false 2 3 := fun t => c722 h _x6 _x4 h3 h1 t _x18
  have h5 : ¬ p false 2 4 := fun t => c710 h _x6 _x4 t h1 _x17 _x18
  have h6 : p false 1 6 := Classical.byContradiction (fun t => c9376 h t _x15 _x18 _x21 _x17 _x2 _x6 _x32 _x4 h1 _x1 h3 _x26 _x29)
  have h7 : p true 2 3 := Classical.byContradiction (fun t => c12 h h4 t)
  have h8 : ¬ p false 1 5 := fun t => c598 h _x6 _x4 _x16 _x17 t h6
  have h9 : ¬ p false 1 3 := fun t => c604 h _x6 _x4 h3 _x17 t h6
  have h10 : ¬ p true 0 3 := fun t => c361 h _x26 t h7 h0 _x32 h2
  have h11 : p false 1 4 := Classical.byContradiction (fun t => c1185 h _x1 h9 t h8 _x2 h4 h5 _x15)
  have h12 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h10)
  exact c574 h _x6 h12 _x17 h3 h11 h6
theorem c9415 (_x42 : ¬ p true 5 6) (_x7 : ¬ p false 1 2) (_x39 : ¬ p true 3 6) (_x32 : p true 1 6) (_x2 : ¬ p false 0 2) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c9374 h t _x1 _x40 _x26 _x29)
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c9405 h t h0 _x25 _x1 _x40 _x26 _x29)
  have h4 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h5 : ¬ p false 2 6 := fun t => c9410 h t _x7 h4 _x32 h3 _x2 h2 h1 _x40 _x26 _x29
  have h6 : p true 2 6 := Classical.byContradiction (fun t => c15 h h5 t)
  have h7 : ¬ p true 3 5 := fun t => c339 h _x26 h0 h6 _x32 _x29 t
  have h8 : ¬ p true 2 5 := fun t => c9393 h t _x25 _x1 _x40 _x26 _x29
  have h9 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h10 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h11 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h12 : p true 2 4 := Classical.byContradiction (fun t => c9413 h t h11 _x7 _x39 _x32 h3 _x2 _x25 h1 _x40 _x26 _x29)
  have h13 : ¬ p true 3 4 := fun t => c95 h _x26 h0 h12 t _x29 h10
  have h14 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h13)
  have h15 : ¬ p false 0 6 := fun t => c9414 h t h14 h11 h5 h4 _x32 h3 _x2 h2 _x1 _x40 _x26 _x29
  have h16 : p true 0 6 := Classical.byContradiction (fun t => c6 h h15 t)
  have h17 : p true 1 4 := Classical.byContradiction (fun t => c6830 h h8 _x25 h6 h7 h9 t h0 _x42 h16 _x29)
  exact c493 h h16 _x26 h10 h17 h12 h6
theorem c9416 (_x7 : ¬ p false 1 2) (_x39 : ¬ p true 3 6) (_x32 : p true 1 6) (_x2 : ¬ p false 0 2) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c9405 h t h1 _x25 _x1 _x40 _x26 _x29)
  have h3 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h4 : p false 2 5 := Classical.byContradiction (fun t => c9374 h t _x1 _x40 _x26 _x29)
  have h5 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h7 : ¬ p false 2 6 := fun t => c9410 h t _x7 h0 _x32 h2 _x2 h3 h4 _x40 _x26 _x29
  have h8 : p true 2 6 := Classical.byContradiction (fun t => c15 h h7 t)
  have h9 : ¬ p true 3 5 := fun t => c339 h _x26 h1 h8 _x32 _x29 t
  have h10 : p true 5 6 := Classical.byContradiction (fun t => c9415 h t _x7 _x39 _x32 _x2 _x25 _x1 _x40 _x26 _x29)
  have h11 : ¬ p true 0 3 := fun t => c349 h _x26 t _x29 h6 h8 h10
  have h12 : ¬ p true 2 3 := fun t => c325 h _x26 h1 t _x29 _x32 h10
  have h13 : p true 2 4 := Classical.byContradiction (fun t => c1643 h h11 h12 h9 _x39 _x25 t _x40 h5)
  have h14 : p true 1 4 := Classical.byContradiction (fun t => c1644 h h11 h12 h9 _x39 _x25 t _x40 h5)
  exact c445 h _x26 h1 h13 h14 _x32 h10
theorem c9417 (_x13 : p false 2 4) (_x15 : p false 2 6) (_x7 : p false 1 2) (_x18 : p false 3 6) (_x17 : p false 3 5) (_x2 : ¬ p false 0 2) (_x4 : p false 0 4) (_x14 : p false 2 5) (_x19 : p false 4 5) (_x20 : p false 4 6) : False := by
  have h0 : ¬ p false 0 3 := fun t => c692 h _x4 t _x17 _x14 _x15 _x20
  have h1 : ¬ p false 1 3 := fun t => c772 h t _x7 _x14 _x19 _x20 _x18
  have h2 : ¬ p false 1 4 := fun t => c768 h t _x7 _x14 _x17 _x18 _x20
  have h3 : ¬ p false 0 6 := fun t => c710 h t _x4 _x13 _x14 _x17 _x18
  have h4 : ¬ p false 1 6 := fun t => c758 h t _x7 _x13 _x19 _x17 _x18
  have h5 : ¬ p false 1 5 := fun t => c762 h t _x7 _x13 _x20 _x18 _x17
  have h6 : ¬ p false 0 5 := fun t => c712 h t _x4 _x13 _x15 _x18 _x17
  exact c872 h _x2 h0 h6 h3 h1 h2 h5 h4
theorem c9418 (_x15 : p false 2 6) (_x7 : p false 1 2) (_x18 : p false 3 6) (_x17 : p false 3 5) (_x2 : ¬ p false 0 2) (_x4 : p false 0 4) (_x14 : p false 2 5) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h1 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h1)
  have h3 : ¬ p false 1 3 := fun t => c772 h t _x7 _x14 h0 h2 _x18
  have h4 : ¬ p false 1 4 := fun t => c768 h t _x7 _x14 _x17 _x18 h2
  have h5 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h6 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h7 : ¬ p false 0 3 := fun t => c692 h _x4 t _x17 _x14 _x15 h2
  have h8 : ¬ p false 2 4 := fun t => c9417 h t _x15 _x7 _x18 _x17 _x2 _x4 _x14 h0 h2
  have h9 : p true 2 4 := Classical.byContradiction (fun t => c13 h h8 t)
  have h10 : ¬ p true 3 4 := fun t => c95 h _x26 h5 h9 t _x29 h6
  have h11 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h10)
  have h12 : ¬ p false 1 6 := fun t => c766 h t _x7 _x14 _x17 h11 h2
  have h13 : ¬ p false 0 6 := fun t => c718 h t _x4 h11 _x17 _x14 _x15
  have h14 : ¬ p false 0 5 := fun t => c720 h t _x4 h11 _x18 _x15 _x14
  have h15 : ¬ p false 1 5 := fun t => c782 h t _x7 _x15 h2 h11 _x17
  exact c872 h _x2 h7 h14 h13 h3 h4 h15 h12
theorem c9419 (_x34 : ¬ p true 2 4) (_x36 : p true 2 6) (_x7 : p false 1 2) (_x39 : ¬ p true 3 6) (_x32 : p true 1 6) (_x17 : p false 3 5) (_x23 : p true 0 2) (_x25 : ¬ p true 0 4) (_x14 : p false 2 5) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 3 5 := fun t => c339 h _x26 _x23 _x36 _x32 _x29 t
  have h1 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h3 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h3)
  have h5 : ¬ p false 1 3 := fun t => c772 h t _x7 _x14 h2 h4 h1
  have h6 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h7 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h8 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h9 : p true 0 3 := Classical.byContradiction (fun t => c8940 h _x34 t _x25 _x14 h0 _x39 _x32 _x23 _x40 _x26 _x29)
  have h10 : ¬ p false 0 6 := fun t => c710 h t h6 h8 _x14 _x17 h1
  have h11 : ¬ p false 1 6 := fun t => c758 h t _x7 h8 h2 _x17 h1
  have h12 : ¬ p false 1 5 := fun t => c762 h t _x7 h8 h4 h1 _x17
  have h13 : ¬ p true 2 3 := fun t => c361 h _x26 h9 t _x36 _x32 h7
  have h14 : ¬ p true 5 6 := fun t => c345 h h9 _x23 _x36 t h7 _x29
  have h15 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h13)
  have h16 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h14)
  have h17 : ¬ p false 0 5 := fun t => c728 h t h6 h4 h1 h15 _x14
  have h18 : ¬ p false 0 3 := fun t => c704 h h6 t h1 h16 _x14 h8
  exact c5612 h h1 h18 h11 h17 h5 h16 h10 h12 h6 h2 _x7 h15
theorem c9420 (_x39 : ¬ p true 3 6) (_x32 : p true 1 6) (_x2 : ¬ p false 0 2) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c9405 h t h0 _x25 _x1 _x40 _x26 _x29)
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c9374 h t _x1 _x40 _x26 _x29)
  have h4 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h5 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h5)
  have h7 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h8 : p false 1 2 := Classical.byContradiction (fun t => c9416 h t _x39 _x32 _x2 _x25 _x1 _x40 _x26 _x29)
  have h9 : ¬ p false 1 4 := fun t => c768 h t h8 h3 h1 h7 h6
  have h10 : p true 1 4 := Classical.byContradiction (fun t => c9 h h9 t)
  have h11 : ¬ p false 2 6 := fun t => c9418 h t h8 h7 h1 _x2 h2 h3 _x40 _x26 _x29
  have h12 : p true 2 6 := Classical.byContradiction (fun t => c15 h h11 t)
  have h13 : p true 2 4 := Classical.byContradiction (fun t => c9419 h t h12 h8 _x39 _x32 h1 h0 _x25 h3 _x40 _x26 _x29)
  have h14 : ¬ p true 3 4 := fun t => c95 h _x26 h0 h13 t _x29 h4
  have h15 : ¬ p true 5 6 := fun t => c445 h _x26 h0 h13 h10 _x32 t
  have h16 : ¬ p true 0 6 := fun t => c493 h t _x26 h4 h10 h13 h12
  have h17 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h14)
  have h18 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h15)
  have h19 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h16)
  exact c9414 h h19 h17 h18 h11 h7 _x32 h1 _x2 h2 _x1 _x40 _x26 _x29
theorem c9421 (_x11 : ¬ p false 1 6) (_x7 : ¬ p false 1 2) (_x5 : ¬ p false 0 5) (_x6 : ¬ p false 0 6) (_x3 : ¬ p false 0 3) (_x12 : p false 2 3) (_x15 : p false 2 6) (_x17 : p false 3 5) (_x2 : ¬ p false 0 2) (_x14 : p false 2 5) (_x19 : p false 4 5) (_x20 : p false 4 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c9406 h _x11 _x5 t _x6 _x3 _x15 _x7 _x17 _x2 _x14 _x20)
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c9409 h _x11 _x12 t _x5 _x6 _x3 _x15 _x7 _x2 _x19 _x20)
  exact c846 h h0 h1 _x20 _x15 _x12 _x17
theorem c9422 (_x13 : p false 2 4) (_x11 : p false 1 6) (_x21 : p false 5 6) (_x7 : ¬ p false 1 2) (_x5 : ¬ p false 0 5) (_x6 : ¬ p false 0 6) (_x3 : ¬ p false 0 3) (_x12 : p false 2 3) (_x17 : p false 3 5) (_x2 : ¬ p false 0 2) (_x14 : p false 2 5) (_x20 : p false 4 6) : False := by
  have h0 : ¬ p false 1 3 := fun t => c810 h _x11 t _x17 _x14 _x13 _x20
  have h1 : ¬ p false 1 5 := fun t => c854 h _x11 t _x17 _x12 _x13 _x20
  have h2 : ¬ p false 1 4 := fun t => c826 h _x11 t _x13 _x12 _x17 _x21
  exact c876 h _x2 _x3 _x5 _x6 _x7 h0 h2 h1
theorem c9423 (_x7 : ¬ p false 1 2) (_x5 : ¬ p false 0 5) (_x6 : ¬ p false 0 6) (_x3 : ¬ p false 0 3) (_x12 : p false 2 3) (_x15 : p false 2 6) (_x39 : p true 3 6) (_x32 : p true 1 6) (_x17 : p false 3 5) (_x2 : ¬ p false 0 2) (_x14 : p false 2 5) (_x19 : p false 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h2 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h2)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : ¬ p true 5 6 := fun t => c313 h _x26 h1 h4 _x29 _x39 t
  have h6 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h5)
  have h7 : p false 1 6 := Classical.byContradiction (fun t => c9421 h t _x7 _x5 _x6 _x3 _x12 _x15 _x17 _x2 _x14 _x19 h3)
  have h8 : ¬ p false 2 4 := fun t => c9422 h t h7 h6 _x7 _x5 _x6 _x3 _x12 _x17 _x2 _x14 h3
  have h9 : ¬ p false 1 4 := fun t => c844 h h7 t _x19 _x17 _x12 _x15
  have h10 : p true 2 4 := Classical.byContradiction (fun t => c13 h h8 t)
  have h11 : p true 1 4 := Classical.byContradiction (fun t => c9 h h9 t)
  exact c213 h h0 h1 h10 h11 _x32 _x39
theorem c9424 (_x21 : p false 5 6) (_x11 : ¬ p false 1 6) (_x8 : ¬ p false 1 3) (_x7 : p false 1 2) (_x5 : ¬ p false 0 5) (_x6 : ¬ p false 0 6) (_x3 : ¬ p false 0 3) (_x12 : p false 2 3) (_x39 : p true 3 6) (_x17 : p false 3 5) (_x2 : ¬ p false 0 2) (_x31 : p true 1 5) (_x20 : p false 4 6) (_x26 : p true 0 5) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h1 : ¬ p false 1 4 := fun t => c748 h t _x7 _x12 _x17 _x21 _x20
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c9 h h1 t)
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c872 h _x2 _x3 _x5 _x6 _x8 h1 t _x11)
  have h4 : ¬ p true 3 4 := fun t => c613 h h0 _x26 _x31 h2 t _x39
  have h5 : ¬ p false 3 4 := fun t => c744 h h3 _x7 _x12 t _x20 _x21
  exact c16 h h5 h4
theorem c9425 (_x32 : p true 1 6) (_x2 : ¬ p false 0 2) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c9405 h t h0 _x25 _x1 _x40 _x26 _x29)
  have h2 : ¬ p true 2 5 := fun t => c9393 h t _x25 _x1 _x40 _x26 _x29
  have h3 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h4 : p false 2 5 := Classical.byContradiction (fun t => c9374 h t _x1 _x40 _x26 _x29)
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h6 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h7 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h8 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h9 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h8)
  have h10 : p true 3 6 := Classical.byContradiction (fun t => c9420 h t _x32 _x2 _x25 _x1 _x40 _x26 _x29)
  have h11 : ¬ p true 2 6 := fun t => c343 h _x26 h0 t h10 _x29 h6
  have h12 : ¬ p true 2 3 := fun t => c329 h _x26 h0 t h10 _x32 h6
  have h13 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h11)
  have h14 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h12)
  have h15 : ¬ p false 0 3 := fun t => c692 h h3 t h1 h4 h13 h9
  have h16 : ¬ p false 0 6 := fun t => c724 h t h3 h7 h1 h14 h13
  have h17 : ¬ p false 0 5 := fun t => c726 h t h3 h9 h13 h14 h1
  have h18 : p true 0 3 := Classical.byContradiction (fun t => c3 h h15 t)
  have h19 : p false 1 2 := Classical.byContradiction (fun t => c9423 h t h17 h16 h15 h14 h13 h10 _x32 h1 _x2 h4 h7 _x26 _x29)
  have h20 : ¬ p false 1 3 := fun t => c784 h t h19 h13 h9 h7 h1
  have h21 : ¬ p false 1 6 := fun t => c746 h t h19 h14 h1 h7 h9
  have h22 : ¬ p false 5 6 := fun t => c9424 h t h21 h20 h19 h17 h16 h15 h14 h10 h1 _x2 h6 h9 _x26
  have h23 : p true 5 6 := Classical.byContradiction (fun t => c21 h h22 t)
  have h24 : ¬ p true 1 2 := fun t => c317 h h18 h0 t h6 h23 h10
  have h25 : p true 3 4 := Classical.byContradiction (fun t => c1488 h h24 h12 h2 h11 _x25 t _x40 h8)
  have h26 : p true 1 4 := Classical.byContradiction (fun t => c1489 h h24 h12 h2 h11 _x25 t _x40 h8)
  exact c517 h _x26 h5 h26 h25 h10 h23
theorem c9426 (_x6 : p false 0 6) (_x30 : p true 1 4) (_x15 : p false 2 6) (_x18 : p false 3 6) (_x17 : p false 3 5) (_x23 : p true 0 2) (_x4 : p false 0 4) (_x14 : p false 2 5) (_x31 : p true 1 5) (_x19 : p false 4 5) (_x26 : p true 0 5) : False := by
  have h0 : ¬ p false 2 3 := fun t => c722 h _x6 _x4 _x19 _x14 t _x18
  have h1 : ¬ p false 3 4 := fun t => c718 h _x6 _x4 t _x17 _x14 _x15
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c12 h h0 t)
  have h3 : p true 3 4 := Classical.byContradiction (fun t => c16 h h1 t)
  exact c87 h _x26 _x23 h2 h3 _x30 _x31
theorem c9427 (_x33 : p true 2 3) (_x27 : p true 0 6) (_x30 : p true 1 4) (_x24 : p true 0 3) (_x36 : ¬ p true 2 6) (_x39 : ¬ p true 3 6) (_x32 : ¬ p true 1 6) (_x23 : p true 0 2) (_x25 : ¬ p true 0 4) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h1 : ¬ p true 3 4 := fun t => c87 h _x26 _x23 _x33 t _x30 h0
  have h2 : ¬ p true 2 4 := fun t => c119 h _x26 _x24 _x33 t _x30 h0
  have h3 : ¬ p true 5 6 := fun t => c323 h _x27 _x23 _x33 _x29 h0 t
  exact c1842 h _x25 h2 h1 _x40 _x32 _x36 _x39 h3
theorem c9428 (_x36 : ¬ p true 2 6) (_x7 : ¬ p false 1 2) (_x39 : ¬ p true 3 6) (_x32 : ¬ p true 1 6) (_x17 : p false 3 5) (_x2 : ¬ p false 0 2) (_x25 : ¬ p true 0 4) (_x14 : p false 2 5) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h1 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h3 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h4 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h6 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h6)
  have h8 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h9 : ¬ p false 0 3 := fun t => c692 h h3 t _x17 _x14 h8 h7
  have h10 : ¬ p false 1 4 := fun t => c8110 h _x14 _x17 h2 h1 t h8 h0 h4 _x26 _x29
  have h11 : p true 0 3 := Classical.byContradiction (fun t => c3 h h9 t)
  have h12 : p true 1 4 := Classical.byContradiction (fun t => c9 h h10 t)
  have h13 : ¬ p false 0 6 := fun t => c9426 h t h12 h8 h0 _x17 h2 h3 _x14 h4 h5 _x26
  have h14 : p true 0 6 := Classical.byContradiction (fun t => c6 h h13 t)
  have h15 : ¬ p true 2 3 := fun t => c9427 h t h14 h12 h11 _x36 _x39 _x32 h2 _x25 _x40 _x26 _x29
  have h16 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h15)
  have h17 : ¬ p false 0 5 := fun t => c726 h t h3 h7 h8 h16 _x17
  have h18 : ¬ p false 1 3 := fun t => c794 h h1 t h16 _x14 h5 h7
  have h19 : ¬ p false 2 4 := fun t => c5085 h h18 h10 h13 _x2 h17 h0 h9 t h5 _x7 h16
  have h20 : p false 1 5 := Classical.byContradiction (fun t => c876 h _x2 h9 h17 h13 _x7 h18 h10 t)
  have h21 : p true 2 4 := Classical.byContradiction (fun t => c13 h h19 t)
  have h22 : ¬ p false 3 4 := fun t => c860 h h1 h20 h5 t h16 h8
  have h23 : ¬ p true 3 4 := fun t => c95 h _x26 h2 h21 t _x29 h4
  exact c16 h h22 h23
theorem c9429 (_x6 : p false 0 6) (_x36 : p true 2 6) (_x39 : ¬ p true 3 6) (_x2 : ¬ p false 0 2) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h1 : ¬ p true 1 6 := fun t => c9425 h t _x2 _x25 _x1 _x40 _x26 _x29
  have h2 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h1)
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c9405 h t h3 _x25 _x1 _x40 _x26 _x29)
  have h5 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h6 : p false 2 5 := Classical.byContradiction (fun t => c9374 h t _x1 _x40 _x26 _x29)
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h8 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h9 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h10 : ¬ p false 2 3 := fun t => c722 h _x6 h5 h9 h6 t h0
  have h11 : ¬ p false 2 4 := fun t => c710 h _x6 h5 t h6 h4 h0
  have h12 : ¬ p false 1 3 := fun t => c604 h _x6 h5 h9 h4 t h2
  have h13 : p true 2 3 := Classical.byContradiction (fun t => c12 h h10 t)
  have h14 : p true 2 4 := Classical.byContradiction (fun t => c13 h h11 t)
  have h15 : ¬ p true 0 6 := fun t => c373 h t _x26 h8 _x29 h13 _x36
  have h16 : ¬ p true 5 6 := fun t => c277 h _x26 h7 _x29 h13 _x36 t
  have h17 : ¬ p true 3 4 := fun t => c95 h _x26 h3 h14 t _x29 h8
  have h18 : p true 1 4 := Classical.byContradiction (fun t => c1849 h _x25 t h17 _x40 h15 h1 _x39 h16)
  have h19 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h17)
  have h20 : ¬ p false 2 6 := fun t => c9426 h _x6 h18 t h0 h4 h3 h5 h6 h8 h9 _x26
  have h21 : ¬ p true 0 3 := fun t => c119 h _x26 t h13 h14 h18 h8
  have h22 : ¬ p false 1 5 := fun t => c598 h _x6 h5 h19 h4 t h2
  have h23 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h21)
  have h24 : p false 1 4 := Classical.byContradiction (fun t => c1185 h _x1 h12 t h22 _x2 h10 h11 h20)
  exact c574 h _x6 h23 h4 h9 h24 h2
theorem c9430 (_x7 : ¬ p false 1 2) (_x39 : ¬ p true 3 6) (_x2 : ¬ p false 0 2) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h1 : ¬ p true 1 6 := fun t => c9425 h t _x2 _x25 _x1 _x40 _x26 _x29
  have h2 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h1)
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c9405 h t h3 _x25 _x1 _x40 _x26 _x29)
  have h5 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h6 : p false 2 5 := Classical.byContradiction (fun t => c9374 h t _x1 _x40 _x26 _x29)
  have h7 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h8 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h9 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h10 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h9)
  have h11 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h12 : p true 2 6 := Classical.byContradiction (fun t => c9428 h t _x7 _x39 h1 h4 _x2 _x25 h6 _x40 _x26 _x29)
  have h13 : ¬ p false 0 6 := fun t => c9429 h t h12 _x39 _x2 _x25 _x1 _x40 _x26 _x29
  have h14 : p true 0 6 := Classical.byContradiction (fun t => c6 h h13 t)
  have h15 : ¬ p true 3 5 := fun t => c379 h h14 _x26 t _x29 h11 h12
  have h16 : ¬ p true 2 3 := fun t => c373 h h14 _x26 h7 _x29 t h12
  have h17 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h16)
  have h18 : ¬ p false 1 3 := fun t => c794 h h2 t h17 h6 h8 h10
  have h19 : ¬ p false 1 4 := fun t => c842 h h2 t h8 h6 h17 h0
  have h20 : ¬ p false 0 5 := fun t => c728 h t h5 h10 h0 h17 h6
  have h21 : p true 1 4 := Classical.byContradiction (fun t => c9 h h19 t)
  have h22 : ¬ p true 2 4 := fun t => c493 h h14 _x26 h7 h21 t h12
  have h23 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h22)
  have h24 : p true 0 3 := Classical.byContradiction (fun t => c1643 h t h16 h15 _x39 _x25 h22 _x40 h9)
  have h25 : p false 0 3 := Classical.byContradiction (fun t => c5085 h h18 h19 h13 _x2 h20 h0 t h23 h8 _x7 h17)
  have h26 : ¬ p true 5 6 := fun t => c345 h h24 h3 h12 t h7 _x29
  have h27 : ¬ p false 5 6 := fun t => c704 h h5 h25 h0 t h6 h23
  exact c21 h h27 h26
theorem c9431 (_x39 : ¬ p true 3 6) (_x2 : ¬ p false 0 2) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 1 6 := fun t => c9425 h t _x2 _x25 _x1 _x40 _x26 _x29
  have h1 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h0)
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c9405 h t h2 _x25 _x1 _x40 _x26 _x29)
  have h4 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h5 : p false 2 5 := Classical.byContradiction (fun t => c9374 h t _x1 _x40 _x26 _x29)
  have h6 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h7 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h8 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h9 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h8)
  have h10 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h11 : p false 1 2 := Classical.byContradiction (fun t => c9430 h t _x39 _x2 _x25 _x1 _x40 _x26 _x29)
  have h12 : ¬ p false 2 6 := fun t => c9418 h t h11 h10 h3 _x2 h4 h5 _x40 _x26 _x29
  have h13 : ¬ p false 2 3 := fun t => c746 h h1 h11 t h3 h7 h9
  have h14 : ¬ p false 0 6 := fun t => c484 h t h4 h7 h5 h11 h1
  have h15 : p true 2 6 := Classical.byContradiction (fun t => c15 h h12 t)
  have h16 : p true 2 3 := Classical.byContradiction (fun t => c12 h h13 t)
  have h17 : p true 0 6 := Classical.byContradiction (fun t => c6 h h14 t)
  exact c373 h h17 _x26 h6 _x29 h16 h15
theorem c9432 (_x6 : p false 0 6) (_x24 : p true 0 3) (_x36 : ¬ p true 2 6) (_x39 : p true 3 6) (_x32 : ¬ p true 1 6) (_x17 : p false 3 5) (_x23 : p true 0 2) (_x25 : ¬ p true 0 4) (_x14 : p false 2 5) (_x22 : p true 0 1) (_x31 : p true 1 5) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) : False := by
  have h0 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h1 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h4 : ¬ p false 2 3 := fun t => c724 h _x6 h2 h3 _x17 t h0
  have h5 : ¬ p false 1 2 := fun t => c484 h _x6 h2 h3 _x14 t h1
  have h6 : ¬ p false 3 4 := fun t => c718 h _x6 h2 t _x17 _x14 h0
  have h7 : p true 2 3 := Classical.byContradiction (fun t => c12 h h4 t)
  have h8 : p true 1 2 := Classical.byContradiction (fun t => c7 h h5 t)
  have h9 : p true 3 4 := Classical.byContradiction (fun t => c16 h h6 t)
  have h10 : ¬ p true 0 6 := fun t => c371 h t _x26 _x31 h8 h7 _x39
  have h11 : ¬ p true 5 6 := fun t => c297 h _x23 _x22 _x31 t _x39 h7
  have h12 : ¬ p true 2 4 := fun t => c125 h _x26 _x24 h9 t h8 _x31
  have h13 : ¬ p true 1 4 := fun t => c87 h _x26 _x23 h7 h9 t _x31
  exact c1855 h _x25 h13 h12 _x40 h10 _x32 _x36 h11
theorem c9433 (_x7 : ¬ p false 1 2) (_x6 : ¬ p false 0 6) (_x39 : p true 3 6) (_x11 : p false 1 6) (_x17 : p false 3 5) (_x2 : ¬ p false 0 2) (_x4 : p false 0 4) (_x14 : p false 2 5) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h1 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h1)
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h4 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h5 : ¬ p true 2 6 := fun t => c343 h _x26 h3 t _x39 _x29 h4
  have h6 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h5)
  have h7 : ¬ p false 0 3 := fun t => c692 h _x4 t _x17 _x14 h6 h2
  have h8 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h9 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h10 : ¬ p true 5 6 := fun t => c313 h _x26 h3 h9 _x29 _x39 t
  have h11 : ¬ p true 2 3 := fun t => c371 h h0 _x26 h4 h9 t _x39
  have h12 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h10)
  have h13 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h11)
  have h14 : ¬ p false 0 5 := fun t => c726 h t _x4 h2 h6 h13 _x17
  have h15 : ¬ p false 1 4 := fun t => c844 h _x11 t h8 _x17 h13 h6
  have h16 : ¬ p false 2 4 := fun t => c9422 h t _x11 h12 _x7 h14 _x6 h7 h13 _x17 _x2 _x14 h2
  have h17 : p true 1 4 := Classical.byContradiction (fun t => c9 h h15 t)
  have h18 : p true 2 4 := Classical.byContradiction (fun t => c13 h h16 t)
  exact c211 h h0 h3 h18 h17 _x29 _x39
theorem c9434 (_x2 : ¬ p false 0 2) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c9374 h t _x1 _x40 _x26 _x29)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h5 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h5)
  have h7 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h8 : p false 3 5 := Classical.byContradiction (fun t => c9405 h t h7 _x25 _x1 _x40 _x26 _x29)
  have h9 : ¬ p true 1 6 := fun t => c9425 h t _x2 _x25 _x1 _x40 _x26 _x29
  have h10 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h9)
  have h11 : p true 3 6 := Classical.byContradiction (fun t => c9431 h t _x2 _x25 _x1 _x40 _x26 _x29)
  have h12 : ¬ p true 2 6 := fun t => c343 h _x26 h7 t h11 _x29 h3
  have h13 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h12)
  have h14 : ¬ p false 0 3 := fun t => c692 h h0 t h8 h1 h13 h6
  have h15 : p true 0 3 := Classical.byContradiction (fun t => c3 h h14 t)
  have h16 : ¬ p false 0 6 := fun t => c9432 h t h15 h12 h11 h9 h8 h7 _x25 h1 h2 h3 _x40 _x26
  have h17 : p false 1 2 := Classical.byContradiction (fun t => c9433 h t h16 h11 h10 h8 _x2 h0 h1 _x40 _x26 _x29)
  have h18 : ¬ p false 3 6 := fun t => c9418 h h13 h17 t h8 _x2 h0 h1 _x40 _x26 _x29
  have h19 : ¬ p false 1 3 := fun t => c784 h t h17 h13 h6 h4 h8
  have h20 : ¬ p false 2 3 := fun t => c746 h h10 h17 t h8 h4 h6
  have h21 : ¬ p false 0 5 := fun t => c486 h t h0 h6 h10 h17 h1
  have h22 : ¬ p false 3 4 := fun t => c766 h h10 h17 h1 h8 t h6
  exact c975 h _x1 _x2 h21 h16 h19 h20 h22 h18
theorem c9435 (_x7 : ¬ p false 1 2) (_x11 : p false 1 6) (_x10 : ¬ p false 1 5) (_x12 : ¬ p false 2 3) (_x20 : p false 4 6) (_x19 : p false 4 5) (_x14 : p false 2 5) (_x17 : ¬ p false 3 5) (_x2 : p false 0 2) (_x6 : p false 0 6) (_x18 : p false 3 6) : False := by
  have h0 : p false 1 4 := Classical.byContradiction (fun t => c7421 h _x2 _x20 _x10 _x7 _x11 _x12 _x14 _x19 _x18 _x6 t _x17)
  exact c454 h _x6 _x2 _x14 _x19 h0 _x11
theorem c9436 (_x7 : ¬ p false 1 2) (_x10 : ¬ p false 1 5) (_x18 : p false 3 6) (_x6 : p false 0 6) (_x17 : ¬ p false 3 5) (_x2 : p false 0 2) (_x4 : p false 0 4) (_x14 : p false 2 5) (_x1 : ¬ p false 0 1) (_x19 : p false 4 5) (_x20 : p false 4 6) : False := by
  have h0 : ¬ p false 2 3 := fun t => c722 h _x6 _x4 _x19 _x14 t _x18
  have h1 : p false 1 6 := Classical.byContradiction (fun t => c9378 h _x18 t _x10 _x17 _x2 _x7 _x6 _x4 _x14 _x1 _x19 _x20)
  exact c9435 h _x7 h1 _x10 h0 _x20 _x19 _x14 _x17 _x2 _x6 _x18
theorem c9437 (_x32 : p true 1 6) (_x42 : p true 5 6) (_x33 : p true 2 3) (_x24 : p true 0 3) (_x37 : p true 3 4) (_x23 : ¬ p true 0 2) (_x35 : ¬ p true 2 5) (_x25 : ¬ p true 0 4) (_x22 : p true 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 1 2 := fun t => c357 h _x26 _x24 _x33 t _x32 _x42
  have h1 : ¬ p true 1 4 := fun t => c565 h _x26 _x24 _x37 t _x32 _x42
  exact c6275 h _x26 _x40 h1 _x37 _x25 _x35 h0 _x42 _x22 _x33 _x23 _x29
theorem c9438 (_x10 : ¬ p false 1 5) (_x18 : p false 3 6) (_x17 : ¬ p false 3 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c9374 h t _x1 _x40 _x26 _x29)
  have h4 : ¬ p false 2 3 := fun t => c722 h h0 h2 h1 h3 t _x18
  have h5 : p true 2 3 := Classical.byContradiction (fun t => c12 h h4 t)
  have h6 : p false 0 2 := Classical.byContradiction (fun t => c9434 h t _x25 _x1 _x40 _x26 _x29)
  have h7 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h8 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h7)
  have h9 : ¬ p false 0 3 := fun t => c652 h t h6 h3 h1 h8 _x18
  have h10 : p true 0 3 := Classical.byContradiction (fun t => c3 h h9 t)
  have h11 : ¬ p false 3 4 := fun t => c650 h h0 h6 h3 h1 t _x18
  have h12 : p true 3 4 := Classical.byContradiction (fun t => c16 h h11 t)
  have h13 : ¬ p true 0 2 := fun t => c9405 h _x17 t _x25 _x1 _x40 _x26 _x29
  have h14 : ¬ p true 2 5 := fun t => c9393 h t _x25 _x1 _x40 _x26 _x29
  have h15 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h16 : p false 1 2 := Classical.byContradiction (fun t => c9436 h t _x10 _x18 h0 _x17 h6 h2 h3 _x1 h1 h8)
  have h17 : ¬ p false 1 6 := fun t => c484 h h0 h2 h1 h3 h16 t
  have h18 : p false 1 4 := Classical.byContradiction (fun t => c1221 h _x1 t _x10 h17 h9 h4 h11 _x17)
  have h19 : ¬ p false 5 6 := fun t => c430 h h0 h6 h16 h18 h1 t
  have h20 : p true 5 6 := Classical.byContradiction (fun t => c21 h h19 t)
  have h21 : ¬ p true 1 6 := fun t => c9437 h t h20 h5 h10 h12 h13 h14 _x25 h15 _x40 _x26 _x29
  exact c11 h h17 h21
theorem c9439 (_x18 : p false 3 6) (_x17 : ¬ p false 3 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c9434 h t _x25 _x1 _x40 _x26 _x29)
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c9374 h t _x1 _x40 _x26 _x29)
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h5 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h5)
  have h7 : ¬ p false 3 4 := fun t => c650 h h0 h1 h3 h4 t _x18
  have h8 : ¬ p false 0 3 := fun t => c652 h t h1 h3 h4 h6 _x18
  have h9 : ¬ p false 2 3 := fun t => c722 h h0 h2 h4 h3 t _x18
  have h10 : p false 1 5 := Classical.byContradiction (fun t => c9438 h t _x18 _x17 _x25 _x1 _x40 _x26 _x29)
  have h11 : ¬ p false 1 2 := fun t => c434 h h0 h1 t h10 h4 h6
  have h12 : ¬ p false 1 6 := fun t => c452 h h2 h1 h3 h10 t h6
  have h13 : ¬ p false 1 4 := fun t => c450 h h0 h1 h3 h10 t h6
  exact c1231 h _x1 h11 h13 h12 h8 h9 h7 _x17
theorem c9440 (_x12 : ¬ p false 2 3) (_x15 : p false 2 6) (_x11 : ¬ p false 1 6) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) (_x18 : ¬ p false 3 6) (_x6 : p false 0 6) (_x17 : ¬ p false 3 5) (_x2 : p false 0 2) (_x4 : p false 0 4) (_x14 : p false 2 5) (_x1 : ¬ p false 0 1) (_x19 : p false 4 5) (_x20 : p false 4 6) : False := by
  have h0 : p false 0 3 := Classical.byContradiction (fun t => c1224 h _x1 _x7 _x10 _x11 t _x12 _x17 _x18)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c1222 h _x1 _x7 _x10 _x11 _x12 t _x17 _x18)
  have h2 : ¬ p false 0 5 := fun t => c688 h t h0 h1 _x20 _x15 _x14
  exact c6891 h _x6 _x19 _x17 h0 h2 _x4 _x2 _x20 _x15 _x1 h1
theorem c9441 (_x7 : ¬ p false 1 2) (_x17 : ¬ p false 3 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 3 6 := fun t => c9439 h t _x17 _x25 _x1 _x40 _x26 _x29
  have h1 : p true 3 6 := Classical.byContradiction (fun t => c18 h h0 t)
  have h2 : ¬ p true 0 2 := fun t => c9405 h _x17 t _x25 _x1 _x40 _x26 _x29
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h5 : p false 0 2 := Classical.byContradiction (fun t => c9434 h t _x25 _x1 _x40 _x26 _x29)
  have h6 : ¬ p true 2 5 := fun t => c9393 h t _x25 _x1 _x40 _x26 _x29
  have h7 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h8 : p false 2 5 := Classical.byContradiction (fun t => c9374 h t _x1 _x40 _x26 _x29)
  have h9 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h10 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h11 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h12 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h11)
  have h13 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h14 : p false 1 4 := Classical.byContradiction (fun t => c7932 h h13 _x29 t _x17)
  have h15 : ¬ p true 2 6 := fun t => c271 h _x26 h9 h13 t h1 h4
  have h16 : ¬ p false 1 5 := fun t => c450 h h3 h5 h8 t h14 h12
  have h17 : ¬ p false 1 6 := fun t => c454 h h3 h5 h8 h10 h14 t
  have h18 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h15)
  have h19 : p true 1 6 := Classical.byContradiction (fun t => c11 h h17 t)
  have h20 : p false 2 3 := Classical.byContradiction (fun t => c9440 h t h18 h17 h16 _x7 h0 h3 _x17 h5 h7 h8 _x1 h10 h12)
  have h21 : ¬ p false 0 3 := fun t => c674 h h3 t h20 h8 h10 h12
  have h22 : p true 0 3 := Classical.byContradiction (fun t => c3 h h21 t)
  have h23 : p false 3 4 := Classical.byContradiction (fun t => c1223 h _x1 _x7 h16 h17 h21 t _x17 h0)
  have h24 : ¬ p false 5 6 := fun t => c8352 h t h16 _x1 h14 _x17 h21 h0 h23 h17 h3 h8 h7
  have h25 : p true 5 6 := Classical.byContradiction (fun t => c21 h h24 t)
  have h26 : ¬ p true 2 3 := fun t => c357 h _x26 h22 t h13 h19 h25
  have h27 : p true 3 4 := Classical.byContradiction (fun t => c1493 h h2 h26 h6 h15 _x25 t _x40 h11)
  have h28 : p true 1 4 := Classical.byContradiction (fun t => c1494 h h2 h26 h6 h15 _x25 t _x40 h11)
  exact c517 h _x26 h9 h28 h27 h1 h25
theorem c9442 (_x3 : ¬ p false 0 3) (_x12 : ¬ p false 2 3) (_x36 : ¬ p true 2 6) (_x17 : ¬ p false 3 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c9374 h t _x1 _x40 _x26 _x29)
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h5 : p false 1 2 := Classical.byContradiction (fun t => c9441 h t _x17 _x25 _x1 _x40 _x26 _x29)
  have h6 : ¬ p false 1 6 := fun t => c484 h h4 h1 h3 h2 h5 t
  have h7 : p true 1 6 := Classical.byContradiction (fun t => c11 h h6 t)
  have h8 : p false 0 2 := Classical.byContradiction (fun t => c9434 h t _x25 _x1 _x40 _x26 _x29)
  have h9 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h10 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h9)
  have h11 : ¬ p false 1 5 := fun t => c434 h h4 h8 h5 t h3 h10
  have h12 : ¬ p false 3 6 := fun t => c9439 h t _x17 _x25 _x1 _x40 _x26 _x29
  have h13 : ¬ p true 0 2 := fun t => c9405 h _x17 t _x25 _x1 _x40 _x26 _x29
  have h14 : ¬ p true 2 5 := fun t => c9393 h t _x25 _x1 _x40 _x26 _x29
  have h15 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h16 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h17 : p false 1 4 := Classical.byContradiction (fun t => c1219 h _x1 t h11 h6 _x3 _x12 _x17 h12)
  have h18 : ¬ p false 5 6 := fun t => c430 h h4 h8 h5 h17 h3 t
  have h19 : p true 5 6 := Classical.byContradiction (fun t => c21 h h18 t)
  have h20 : ¬ p true 1 2 := fun t => c357 h _x26 h16 h0 t h7 h19
  have h21 : ¬ p true 3 4 := fun t => c9437 h h7 h19 h0 h16 t h13 h14 _x25 h15 _x40 _x26 _x29
  exact c1498 h h13 h20 h14 _x36 _x25 h21 _x40 h9
theorem c9443 (_x12 : ¬ p false 2 3) (_x36 : ¬ p true 2 6) (_x17 : ¬ p false 3 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c9374 h t _x1 _x40 _x26 _x29)
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h5 : p false 1 2 := Classical.byContradiction (fun t => c9441 h t _x17 _x25 _x1 _x40 _x26 _x29)
  have h6 : ¬ p false 1 6 := fun t => c484 h h4 h1 h3 h2 h5 t
  have h7 : p false 0 2 := Classical.byContradiction (fun t => c9434 h t _x25 _x1 _x40 _x26 _x29)
  have h8 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h9 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h8)
  have h10 : ¬ p false 1 5 := fun t => c434 h h4 h7 h5 t h3 h9
  have h11 : ¬ p false 3 6 := fun t => c9439 h t _x17 _x25 _x1 _x40 _x26 _x29
  have h12 : p true 3 6 := Classical.byContradiction (fun t => c18 h h11 t)
  have h13 : ¬ p true 0 2 := fun t => c9405 h _x17 t _x25 _x1 _x40 _x26 _x29
  have h14 : ¬ p true 2 5 := fun t => c9393 h t _x25 _x1 _x40 _x26 _x29
  have h15 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h16 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h17 : p false 0 3 := Classical.byContradiction (fun t => c9442 h t _x12 _x36 _x17 _x25 _x1 _x40 _x26 _x29)
  have h18 : ¬ p false 3 4 := fun t => c8325 h h0 h5 h17 h11 t h3 h7 h2 h1 _x29
  have h19 : p true 3 4 := Classical.byContradiction (fun t => c16 h h18 t)
  have h20 : p false 1 4 := Classical.byContradiction (fun t => c1217 h _x1 t h10 h6 _x12 h18 _x17 h11)
  have h21 : ¬ p false 5 6 := fun t => c430 h h4 h7 h5 h20 h3 t
  have h22 : p true 5 6 := Classical.byContradiction (fun t => c21 h h21 t)
  have h23 : ¬ p true 1 2 := fun t => c265 h _x26 h15 t h16 h12 h22
  have h24 : ¬ p true 1 4 := fun t => c517 h _x26 h15 t h19 h12 h22
  exact c1499 h h13 h23 h14 _x36 _x25 h24 _x40 h8
theorem c9444 (_x33 : p true 2 3) (_x42 : p true 5 6) (_x24 : p true 0 3) (_x36 : ¬ p true 2 6) (_x32 : p true 1 6) (_x23 : ¬ p true 0 2) (_x35 : ¬ p true 2 5) (_x25 : ¬ p true 0 4) (_x22 : p true 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h1 : ¬ p true 1 2 := fun t => c357 h _x26 _x24 _x33 t _x32 _x42
  have h2 : ¬ p true 3 4 := fun t => c9437 h _x32 _x42 _x33 _x24 t _x23 _x35 _x25 _x22 _x40 _x26 _x29
  exact c1498 h _x23 h1 _x35 _x36 _x25 h2 _x40 h0
theorem c9445 (_x36 : ¬ p true 2 6) (_x17 : ¬ p false 3 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c9374 h t _x1 _x40 _x26 _x29)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h4 : p false 1 2 := Classical.byContradiction (fun t => c9441 h t _x17 _x25 _x1 _x40 _x26 _x29)
  have h5 : ¬ p false 1 6 := fun t => c484 h h3 h0 h2 h1 h4 t
  have h6 : p true 1 6 := Classical.byContradiction (fun t => c11 h h5 t)
  have h7 : p false 0 2 := Classical.byContradiction (fun t => c9434 h t _x25 _x1 _x40 _x26 _x29)
  have h8 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h9 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h8)
  have h10 : ¬ p false 1 5 := fun t => c434 h h3 h7 h4 t h2 h9
  have h11 : ¬ p false 3 6 := fun t => c9439 h t _x17 _x25 _x1 _x40 _x26 _x29
  have h12 : p true 3 6 := Classical.byContradiction (fun t => c18 h h11 t)
  have h13 : ¬ p true 0 2 := fun t => c9405 h _x17 t _x25 _x1 _x40 _x26 _x29
  have h14 : ¬ p true 2 5 := fun t => c9393 h t _x25 _x1 _x40 _x26 _x29
  have h15 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h16 : p false 2 3 := Classical.byContradiction (fun t => c9443 h t _x36 _x17 _x25 _x1 _x40 _x26 _x29)
  have h17 : ¬ p false 0 3 := fun t => c674 h h3 t h16 h1 h2 h9
  have h18 : ¬ p false 5 6 := fun t => c9294 h t h16 h0 h7 _x17 h4 h10 h3 _x1 h2 _x29
  have h19 : p true 0 3 := Classical.byContradiction (fun t => c3 h h17 t)
  have h20 : p true 5 6 := Classical.byContradiction (fun t => c21 h h18 t)
  have h21 : ¬ p true 2 3 := fun t => c9444 h t h20 h19 _x36 h6 h13 h14 _x25 h15 _x40 _x26 _x29
  have h22 : p true 3 4 := Classical.byContradiction (fun t => c1493 h h13 h21 h14 _x36 _x25 t _x40 h8)
  have h23 : p true 1 4 := Classical.byContradiction (fun t => c1494 h h13 h21 h14 _x36 _x25 t _x40 h8)
  exact c517 h _x26 h15 h23 h22 h12 h20
theorem c9446 (_x17 : ¬ p false 3 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 2 := Classical.byContradiction (fun t => c9434 h t _x25 _x1 _x40 _x26 _x29)
  have h1 : ¬ p true 2 5 := fun t => c9393 h t _x25 _x1 _x40 _x26 _x29
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c9374 h t _x1 _x40 _x26 _x29)
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h6 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h6)
  have h8 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h9 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h10 : ¬ p true 0 2 := fun t => c9405 h _x17 t _x25 _x1 _x40 _x26 _x29
  have h11 : ¬ p false 3 6 := fun t => c9439 h t _x17 _x25 _x1 _x40 _x26 _x29
  have h12 : p true 3 6 := Classical.byContradiction (fun t => c18 h h11 t)
  have h13 : p false 1 2 := Classical.byContradiction (fun t => c9441 h t _x17 _x25 _x1 _x40 _x26 _x29)
  have h14 : ¬ p false 1 5 := fun t => c434 h h9 h0 h13 t h5 h7
  have h15 : ¬ p false 1 6 := fun t => c484 h h9 h2 h5 h3 h13 t
  have h16 : p true 1 6 := Classical.byContradiction (fun t => c11 h h15 t)
  have h17 : p true 2 6 := Classical.byContradiction (fun t => c9445 h t _x17 _x25 _x1 _x40 _x26 _x29)
  have h18 : ¬ p true 1 2 := fun t => c271 h _x26 h4 t h17 h12 h8
  have h19 : ¬ p true 2 3 := fun t => c299 h _x26 h4 h16 h17 t h8
  have h20 : p true 1 4 := Classical.byContradiction (fun t => c1509 h h10 h18 h19 h1 _x25 t _x40 h6)
  have h21 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h19)
  have h22 : p true 3 4 := Classical.byContradiction (fun t => c1508 h h10 h18 h19 h1 _x25 t _x40 h6)
  have h23 : ¬ p false 5 6 := fun t => c9294 h t h21 h2 h0 _x17 h13 h14 h9 _x1 h5 _x29
  have h24 : ¬ p true 5 6 := fun t => c517 h _x26 h4 h20 h22 h12 t
  exact c21 h h23 h24
theorem c9447 (_x15 : p false 2 6) (_x7 : ¬ p false 1 2) (_x6 : p false 0 6) (_x17 : p false 3 5) (_x2 : p false 0 2) (_x4 : p false 0 4) (_x14 : p false 2 5) (_x1 : ¬ p false 0 1) (_x31 : p true 1 5) (_x19 : p false 4 5) (_x20 : p false 4 6) (_x26 : p true 0 5) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : ¬ p false 3 4 := fun t => c646 h _x6 _x2 _x14 _x17 t _x20
  have h2 : p true 3 4 := Classical.byContradiction (fun t => c16 h h1 t)
  have h3 : ¬ p false 2 3 := fun t => c626 h _x6 _x2 t _x17 _x19 _x20
  have h4 : ¬ p false 3 6 := fun t => c648 h _x4 _x2 _x14 _x17 t _x20
  have h5 : ¬ p false 0 3 := fun t => c692 h _x4 t _x17 _x14 _x15 _x20
  have h6 : p true 0 3 := Classical.byContradiction (fun t => c3 h h5 t)
  have h7 : ¬ p true 2 4 := fun t => c125 h _x26 h6 h2 t h0 _x31
  have h8 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h7)
  have h9 : ¬ p false 1 5 := fun t => c8493 h _x15 h5 _x19 _x17 _x6 _x4 _x14 h8 t
  have h10 : p false 1 6 := Classical.byContradiction (fun t => c1225 h _x1 _x7 h9 t h5 h3 h1 h4)
  have h11 : p false 1 4 := Classical.byContradiction (fun t => c1235 h _x1 _x7 t h9 h5 h3 h1 h4)
  exact c454 h _x6 _x2 _x14 _x19 h11 h10
theorem c9448 (_x7 : ¬ p false 1 2) (_x6 : p false 0 6) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h1 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h1)
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c9446 h t _x25 _x1 _x40 _x26 _x29)
  have h4 : p false 0 2 := Classical.byContradiction (fun t => c9434 h t _x25 _x1 _x40 _x26 _x29)
  have h5 : ¬ p false 2 3 := fun t => c626 h _x6 h4 t h3 h0 h2
  have h6 : p true 2 3 := Classical.byContradiction (fun t => c12 h h5 t)
  have h7 : p false 2 5 := Classical.byContradiction (fun t => c9374 h t _x1 _x40 _x26 _x29)
  have h8 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h9 : ¬ p false 3 6 := fun t => c648 h h8 h4 h7 h3 t h2
  have h10 : p true 3 6 := Classical.byContradiction (fun t => c18 h h9 t)
  have h11 : ¬ p true 2 5 := fun t => c9393 h t _x25 _x1 _x40 _x26 _x29
  have h12 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h13 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h14 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h15 : ¬ p true 0 6 := fun t => c371 h t _x26 h13 h14 h6 h10
  have h16 : ¬ p true 5 6 := fun t => c265 h _x26 h12 h14 h6 h10 t
  have h17 : ¬ p false 2 6 := fun t => c9447 h t _x7 _x6 h3 h4 h8 h7 _x1 h13 h0 h2 _x26
  have h18 : p true 2 6 := Classical.byContradiction (fun t => c15 h h17 t)
  have h19 : ¬ p true 3 5 := fun t => c271 h _x26 h12 h14 h18 h10 t
  have h20 : ¬ p true 0 2 := fun t => c343 h _x26 t h18 h10 _x29 h13
  have h21 : ¬ p true 0 3 := fun t => c369 h _x26 t h10 h18 h14 h13
  exact c1087 h h20 h21 _x25 h15 h11 h19 _x40 h16
theorem c9449 (_x36 : ¬ p true 2 6) (_x6 : p false 0 6) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h1 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h1)
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c9446 h t _x25 _x1 _x40 _x26 _x29)
  have h4 : p false 0 2 := Classical.byContradiction (fun t => c9434 h t _x25 _x1 _x40 _x26 _x29)
  have h5 : ¬ p false 2 3 := fun t => c626 h _x6 h4 t h3 h0 h2
  have h6 : p true 2 3 := Classical.byContradiction (fun t => c12 h h5 t)
  have h7 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h8 : p false 2 5 := Classical.byContradiction (fun t => c9374 h t _x1 _x40 _x26 _x29)
  have h9 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h10 : ¬ p false 3 6 := fun t => c648 h h9 h4 h8 h3 t h2
  have h11 : p true 3 6 := Classical.byContradiction (fun t => c18 h h10 t)
  have h12 : p false 1 2 := Classical.byContradiction (fun t => c9448 h t _x6 _x25 _x1 _x40 _x26 _x29)
  have h13 : ¬ p false 1 6 := fun t => c484 h _x6 h9 h0 h8 h12 t
  have h14 : p true 1 6 := Classical.byContradiction (fun t => c11 h h13 t)
  have h15 : ¬ p true 0 2 := fun t => c329 h _x26 t h6 h11 h14 h7
  have h16 : ¬ p false 1 5 := fun t => c434 h _x6 h4 h12 t h0 h2
  have h17 : ¬ p false 3 4 := fun t => c646 h _x6 h4 h8 h3 t h2
  have h18 : ¬ p true 2 5 := fun t => c9393 h t _x25 _x1 _x40 _x26 _x29
  have h19 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h20 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h21 : ¬ p false 0 3 := fun t => c692 h h9 t h3 h8 h20 h2
  have h22 : p true 0 3 := Classical.byContradiction (fun t => c3 h h21 t)
  have h23 : p false 1 4 := Classical.byContradiction (fun t => c1220 h _x1 t h16 h13 h21 h5 h17 h10)
  have h24 : ¬ p true 5 6 := fun t => c9444 h h6 t h22 _x36 h14 h15 h18 _x25 h19 _x40 _x26 _x29
  have h25 : ¬ p false 5 6 := fun t => c430 h _x6 h4 h12 h23 h0 t
  exact c21 h h25 h24
theorem c9450 (_x6 : p false 0 6) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 5 := Classical.byContradiction (fun t => c9374 h t _x1 _x40 _x26 _x29)
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c9434 h t _x25 _x1 _x40 _x26 _x29)
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h3 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h3)
  have h5 : p false 3 5 := Classical.byContradiction (fun t => c9446 h t _x25 _x1 _x40 _x26 _x29)
  have h6 : ¬ p false 3 6 := fun t => c648 h h2 h1 h0 h5 t h4
  have h7 : p true 3 6 := Classical.byContradiction (fun t => c18 h h6 t)
  have h8 : ¬ p true 2 5 := fun t => c9393 h t _x25 _x1 _x40 _x26 _x29
  have h9 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h10 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h11 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h12 : ¬ p false 2 3 := fun t => c626 h _x6 h1 t h5 h11 h4
  have h13 : p true 2 3 := Classical.byContradiction (fun t => c12 h h12 t)
  have h14 : p false 1 2 := Classical.byContradiction (fun t => c9448 h t _x6 _x25 _x1 _x40 _x26 _x29)
  have h15 : ¬ p false 1 6 := fun t => c484 h _x6 h2 h11 h0 h14 t
  have h16 : p true 1 6 := Classical.byContradiction (fun t => c11 h h15 t)
  have h17 : ¬ p true 0 2 := fun t => c329 h _x26 t h13 h7 h16 h10
  have h18 : p true 2 6 := Classical.byContradiction (fun t => c9449 h t _x6 _x25 _x1 _x40 _x26 _x29)
  have h19 : ¬ p true 3 5 := fun t => c299 h _x26 h9 h16 h18 h13 t
  have h20 : ¬ p true 0 3 := fun t => c361 h _x26 t h13 h18 h16 h10
  have h21 : ¬ p true 0 6 := fun t => c373 h t _x26 h10 _x29 h13 h18
  have h22 : ¬ p true 5 6 := fun t => c277 h _x26 h9 _x29 h13 h18 t
  exact c1087 h h17 h20 _x25 h21 h8 h19 _x40 h22
theorem c9451 (_x36 : ¬ p true 2 6) (_x23 : ¬ p true 0 2) (_x33 : ¬ p true 2 3) (_x27 : p true 0 6) (_x39 : p true 3 6) (_x35 : ¬ p true 2 5) (_x25 : ¬ p true 0 4) (_x31 : p true 1 5) (_x40 : ¬ p true 4 5) (_x41 : ¬ p true 4 6) (_x26 : p true 0 5) : False := by
  have h0 : p true 3 4 := Classical.byContradiction (fun t => c1493 h _x23 _x33 _x35 _x36 _x25 t _x40 _x41)
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c1494 h _x23 _x33 _x35 _x36 _x25 t _x40 _x41)
  exact c613 h _x27 _x26 _x31 h1 h0 _x39
theorem c9452 (_x7 : ¬ p false 1 2) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 0 6 := fun t => c9450 h t _x25 _x1 _x40 _x26 _x29
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c6 h h0 t)
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c9374 h t _x1 _x40 _x26 _x29)
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c9434 h t _x25 _x1 _x40 _x26 _x29)
  have h4 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h5 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h5)
  have h7 : p false 3 5 := Classical.byContradiction (fun t => c9446 h t _x25 _x1 _x40 _x26 _x29)
  have h8 : ¬ p false 3 6 := fun t => c648 h h4 h3 h2 h7 t h6
  have h9 : p true 3 6 := Classical.byContradiction (fun t => c18 h h8 t)
  have h10 : ¬ p true 2 5 := fun t => c9393 h t _x25 _x1 _x40 _x26 _x29
  have h11 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h12 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h13 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h14 : ¬ p true 2 3 := fun t => c371 h h1 _x26 h11 h13 t h9
  have h15 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h14)
  have h16 : ¬ p false 5 6 := fun t => c628 h h4 h3 h15 h7 t h6
  have h17 : p true 5 6 := Classical.byContradiction (fun t => c21 h h16 t)
  have h18 : ¬ p true 0 2 := fun t => c313 h _x26 t h13 _x29 h9 h17
  have h19 : p true 2 6 := Classical.byContradiction (fun t => c9451 h t h18 h14 h1 h9 h10 _x25 h11 _x40 h5 _x26)
  have h20 : ¬ p true 0 3 := fun t => c369 h _x26 t h9 h19 h13 h11
  have h21 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h20)
  have h22 : ¬ p false 2 6 := fun t => c692 h h4 h21 h7 h2 t h6
  have h23 : p false 1 4 := Classical.byContradiction (fun t => c8332 h _x7 t h0 h22 h16 h15 _x1 h8 h12 h3 h4)
  have h24 : ¬ p false 1 5 := fun t => c88 h h4 h3 h15 h7 t h23
  have h25 : ¬ p false 1 3 := fun t => c102 h h4 h3 h2 h7 t h23
  exact c1380 h _x1 _x7 h25 h24 h0 h22 h8 h16
theorem c9453 (_x33 : p true 2 3) (_x23 : p true 0 2) (_x7 : p false 1 2) (_x39 : p true 3 6) (_x2 : p false 0 2) (_x4 : p false 0 4) (_x22 : p true 0 1) (_x31 : p true 1 5) (_x19 : p false 4 5) (_x26 : p true 0 5) : False := by
  have h0 : ¬ p true 1 6 := fun t => c329 h _x26 _x23 _x33 _x39 t _x31
  have h1 : ¬ p true 5 6 := fun t => c297 h _x23 _x22 _x31 t _x39 _x33
  have h2 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h0)
  have h3 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h1)
  exact c440 h _x4 _x2 _x7 h2 h3 _x19
theorem c9454 (_x23 : p true 0 2) (_x36 : ¬ p true 2 6) (_x7 : p false 1 2) (_x27 : p true 0 6) (_x39 : p true 3 6) (_x17 : p false 3 5) (_x2 : p false 0 2) (_x35 : ¬ p true 2 5) (_x25 : ¬ p true 0 4) (_x22 : p true 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h3 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h3)
  have h5 : ¬ p true 2 3 := fun t => c9453 h t _x23 _x7 _x39 _x2 h0 _x22 h1 h2 _x26
  have h6 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h5)
  have h7 : ¬ p false 5 6 := fun t => c628 h h0 _x2 h6 _x17 t h4
  have h8 : p true 5 6 := Classical.byContradiction (fun t => c21 h h7 t)
  have h9 : ¬ p true 1 2 := fun t => c313 h _x26 _x23 t _x29 _x39 h8
  have h10 : p true 3 4 := Classical.byContradiction (fun t => c1488 h h9 h5 _x35 _x36 _x25 t _x40 h3)
  have h11 : p true 1 4 := Classical.byContradiction (fun t => c1489 h h9 h5 _x35 _x36 _x25 t _x40 h3)
  exact c613 h _x27 _x26 h1 h11 h10 _x39
theorem c9455 (_x23 : ¬ p true 0 2) (_x36 : ¬ p true 2 6) (_x26 : p true 0 5) (_x27 : p true 0 6) (_x39 : p true 3 6) (_x35 : ¬ p true 2 5) (_x25 : ¬ p true 0 4) (_x31 : p true 1 5) (_x40 : ¬ p true 4 5) (_x41 : ¬ p true 4 6) : False := by
  have h0 : p true 2 3 := Classical.byContradiction (fun t => c9451 h _x36 _x23 t _x27 _x39 _x35 _x25 _x31 _x40 _x41 _x26)
  have h1 : ¬ p true 1 2 := fun t => c371 h _x27 _x26 _x31 t h0 _x39
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c1499 h _x23 h1 _x35 _x36 _x25 t _x40 _x41)
  have h3 : p true 3 4 := Classical.byContradiction (fun t => c1498 h _x23 h1 _x35 _x36 _x25 t _x40 _x41)
  exact c613 h _x27 _x26 _x31 h2 h3 _x39
theorem c9456 (_x36 : ¬ p true 2 6) (_x7 : p false 1 2) (_x27 : p true 0 6) (_x39 : p true 3 6) (_x17 : p false 3 5) (_x2 : p false 0 2) (_x35 : ¬ p true 2 5) (_x25 : ¬ p true 0 4) (_x22 : p true 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h1 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h2 : ¬ p true 0 2 := fun t => c9454 h t _x36 _x7 _x27 _x39 _x17 _x2 _x35 _x25 _x22 _x40 _x26 _x29
  exact c9455 h h2 _x36 _x26 _x27 _x39 _x35 _x25 h0 _x40 h1
theorem c9457 (_x28 : ¬ p true 1 2) (_x33 : ¬ p true 2 3) (_x23 : ¬ p true 0 2) (_x27 : p true 0 6) (_x39 : p true 3 6) (_x35 : ¬ p true 2 5) (_x25 : ¬ p true 0 4) (_x31 : p true 1 5) (_x40 : ¬ p true 4 5) (_x41 : ¬ p true 4 6) (_x26 : p true 0 5) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c1509 h _x23 _x28 _x33 _x35 _x25 t _x40 _x41)
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c1508 h _x23 _x28 _x33 _x35 _x25 t _x40 _x41)
  exact c613 h _x27 _x26 _x31 h0 h1 _x39
theorem c9458 (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 5 := Classical.byContradiction (fun t => c9374 h t _x1 _x40 _x26 _x29)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h4 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h4)
  have h6 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h7 : ¬ p true 2 5 := fun t => c9393 h t _x25 _x1 _x40 _x26 _x29
  have h8 : p false 0 2 := Classical.byContradiction (fun t => c9434 h t _x25 _x1 _x40 _x26 _x29)
  have h9 : p false 3 5 := Classical.byContradiction (fun t => c9446 h t _x25 _x1 _x40 _x26 _x29)
  have h10 : ¬ p false 3 6 := fun t => c648 h h6 h8 h0 h9 t h5
  have h11 : p true 3 6 := Classical.byContradiction (fun t => c18 h h10 t)
  have h12 : ¬ p false 0 6 := fun t => c9450 h t _x25 _x1 _x40 _x26 _x29
  have h13 : p true 0 6 := Classical.byContradiction (fun t => c6 h h12 t)
  have h14 : p false 1 2 := Classical.byContradiction (fun t => c9452 h t _x25 _x1 _x40 _x26 _x29)
  have h15 : ¬ p false 1 3 := fun t => c72 h h6 h8 h14 t h9 h3
  have h16 : p true 2 6 := Classical.byContradiction (fun t => c9456 h t h14 h13 h11 h9 h8 h7 _x25 h1 _x40 _x26 _x29)
  have h17 : ¬ p true 0 2 := fun t => c343 h _x26 t h16 h11 _x29 h2
  have h18 : ¬ p true 2 3 := fun t => c373 h h13 _x26 h2 _x29 t h16
  have h19 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h18)
  have h20 : ¬ p false 5 6 := fun t => c628 h h6 h8 h19 h9 t h5
  have h21 : p true 1 2 := Classical.byContradiction (fun t => c9457 h t h18 h17 h13 h11 h7 _x25 h2 _x40 h4 _x26)
  have h22 : ¬ p true 0 3 := fun t => c369 h _x26 t h11 h16 h21 h2
  have h23 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h22)
  have h24 : ¬ p false 2 6 := fun t => c692 h h6 h23 h9 h0 t h5
  have h25 : ¬ p false 1 4 := fun t => c76 h h23 h8 h14 t h3 h9
  have h26 : ¬ p false 1 5 := fun t => c116 h h6 h23 h19 h14 t h3
  exact c1370 h _x1 h15 h25 h26 h12 h24 h10 h20
theorem c9459 (_x39 : ¬ p true 3 6) (_x36 : ¬ p true 2 6) (_x27 : ¬ p true 0 6) (_x37 : ¬ p true 3 4) (_x30 : ¬ p true 1 4) (_x34 : ¬ p true 2 4) (_x33 : p true 2 3) (_x23 : p true 0 2) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 6 := Classical.byContradiction (fun t => c1841 h _x30 _x34 _x37 _x40 _x27 t _x36 _x39)
  have h1 : p true 5 6 := Classical.byContradiction (fun t => c1838 h _x30 _x34 _x37 _x40 _x27 _x36 _x39 t)
  exact c325 h _x26 _x23 _x33 _x29 h0 h1
theorem c9460 (_x36 : ¬ p true 2 6) (_x27 : ¬ p true 0 6) (_x37 : ¬ p true 3 4) (_x30 : ¬ p true 1 4) (_x34 : ¬ p true 2 4) (_x33 : p true 2 3) (_x23 : p true 0 2) (_x22 : p true 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h1 : p true 3 6 := Classical.byContradiction (fun t => c9459 h t _x36 _x27 _x37 _x30 _x34 _x33 _x23 _x40 _x26 _x29)
  have h2 : ¬ p true 1 6 := fun t => c329 h _x26 _x23 _x33 h1 t h0
  have h3 : ¬ p true 5 6 := fun t => c297 h _x23 _x22 h0 t h1 _x33
  exact c1840 h _x30 _x34 _x37 _x40 _x27 h2 _x36 h3
theorem c9461 (_x28 : p true 1 2) (_x38 : p true 3 5) (_x23 : p true 0 2) (_x1 : ¬ p false 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c9458 h t _x1 _x40 _x26 _x29)
  have h2 : ¬ p false 2 3 := fun t => c5792 h t _x29 _x38 _x23
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c12 h h2 t)
  have h4 : ¬ p true 1 4 := fun t => c89 h h1 _x23 h3 _x38 h0 t
  have h5 : ¬ p true 2 4 := fun t => c137 h _x26 h1 t h3 _x29 h0
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h7 : ¬ p true 3 4 := fun t => c79 h h1 _x23 _x28 h0 _x38 t
  have h8 : ¬ p true 0 6 := fun t => c6045 h h0 h4 h5 _x40 _x28 _x26 _x23 _x38 t _x29
  have h9 : p true 2 6 := Classical.byContradiction (fun t => c9460 h t h8 h7 h4 h5 h3 _x23 h6 _x40 _x26 _x29)
  have h10 : ¬ p true 3 6 := fun t => c343 h _x26 _x23 h9 t _x29 h0
  have h11 : ¬ p true 1 6 := fun t => c339 h _x26 _x23 h9 t _x29 _x38
  have h12 : ¬ p true 5 6 := fun t => c281 h _x23 h6 _x29 _x38 t h9
  exact c1839 h h4 h5 h7 _x40 h8 h11 h10 h12
theorem c9462 (_x4 : p false 0 4) (_x7 : p false 1 2) (_x9 : p false 1 4) (_x33 : p true 2 3) (_x6 : p false 0 6) (_x23 : p true 0 2) (_x14 : p false 2 5) (_x19 : p false 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 1 6 := fun t => c484 h _x6 _x4 _x19 _x14 _x7 t
  have h1 : ¬ p false 5 6 := fun t => c466 h _x6 _x4 _x9 _x7 _x14 t
  have h2 : p true 1 6 := Classical.byContradiction (fun t => c11 h h0 t)
  have h3 : p true 5 6 := Classical.byContradiction (fun t => c21 h h1 t)
  exact c325 h _x26 _x23 _x33 _x29 h2 h3
theorem c9463 (_x18 : p false 3 6) (_x15 : p false 2 6) (_x7 : p false 1 2) (_x9 : p false 1 4) (_x17 : ¬ p false 3 5) (_x2 : ¬ p false 0 2) (_x14 : p false 2 5) (_x1 : ¬ p false 0 1) (_x19 : p false 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : ¬ p false 2 3 := fun t => c5792 h t _x29 h2 h0
  have h4 : p true 2 3 := Classical.byContradiction (fun t => c12 h h3 t)
  have h5 : ¬ p false 0 4 := fun t => c9462 h t _x7 _x9 h4 h1 h0 _x14 _x19 _x26 _x29
  have h6 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h6)
  have h8 : ¬ p false 0 5 := fun t => c494 h h1 t _x14 _x7 _x9 h7
  have h9 : ¬ p false 1 3 := fun t => c820 h _x9 t _x18 _x15 _x14 _x19
  have h10 : p false 3 4 := Classical.byContradiction (fun t => c986 h _x1 _x2 h5 h8 h9 h3 t _x17)
  have h11 : ¬ p false 1 6 := fun t => c770 h t _x7 _x14 _x19 h10 _x18
  have h12 : ¬ p false 5 6 := fun t => c774 h _x9 _x7 _x14 t _x18 h10
  have h13 : p true 1 6 := Classical.byContradiction (fun t => c11 h h11 t)
  have h14 : p true 5 6 := Classical.byContradiction (fun t => c21 h h12 t)
  exact c325 h _x26 h0 h4 _x29 h13 h14
theorem c9464 (_x15 : p false 2 6) (_x17 : ¬ p false 3 5) (_x2 : ¬ p false 0 2) (_x1 : ¬ p false 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c9374 h t _x1 _x40 _x26 _x29)
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h5 : ¬ p false 2 3 := fun t => c5792 h t _x29 h4 h2
  have h6 : p true 2 3 := Classical.byContradiction (fun t => c12 h h5 t)
  have h7 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h8 : p true 0 4 := Classical.byContradiction (fun t => c9458 h t _x1 _x40 _x26 _x29)
  have h9 : ¬ p true 1 4 := fun t => c89 h h8 h2 h6 h4 h7 t
  have h10 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h9)
  have h11 : ¬ p true 1 2 := fun t => c9461 h t h4 h2 _x1 _x40 _x26 _x29
  have h12 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h11)
  have h13 : ¬ p false 0 4 := fun t => c9462 h t h12 h10 h6 h3 h2 h1 h0 _x26 _x29
  have h14 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h15 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h14)
  have h16 : ¬ p false 0 5 := fun t => c494 h h3 t h1 h12 h10 h15
  have h17 : ¬ p false 3 6 := fun t => c9463 h t _x15 h12 h10 _x17 _x2 h1 _x1 h0 _x26 _x29
  have h18 : p true 3 6 := Classical.byContradiction (fun t => c18 h h17 t)
  have h19 : p false 3 4 := Classical.byContradiction (fun t => c9057 h _x17 t h16 _x2 h13 h17 _x1 h2 _x29)
  have h20 : p false 1 3 := Classical.byContradiction (fun t => c984 h _x1 _x2 h13 h16 t h5 _x17 h17)
  have h21 : ¬ p true 1 6 := fun t => c329 h _x26 h2 h6 h18 t h7
  have h22 : ¬ p false 1 6 := fun t => c806 h t h20 h19 h0 h1 _x15
  exact c11 h h22 h21
theorem c9465 (_x17 : ¬ p false 3 5) (_x2 : ¬ p false 0 2) (_x1 : ¬ p false 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c9458 h t _x1 _x40 _x26 _x29)
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c9374 h t _x1 _x40 _x26 _x29)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h4 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h6 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h6)
  have h8 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h9 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h10 : ¬ p false 2 3 := fun t => c5792 h t _x29 h8 h0
  have h11 : p true 2 3 := Classical.byContradiction (fun t => c12 h h10 t)
  have h12 : ¬ p true 2 4 := fun t => c137 h _x26 h1 t h11 _x29 h4
  have h13 : ¬ p true 1 4 := fun t => c89 h h1 h0 h11 h8 h4 t
  have h14 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h12)
  have h15 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h13)
  have h16 : ¬ p true 1 2 := fun t => c9461 h t h8 h0 _x1 _x40 _x26 _x29
  have h17 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h16)
  have h18 : ¬ p false 0 5 := fun t => c494 h h9 t h2 h17 h15 h7
  have h19 : ¬ p false 0 4 := fun t => c9462 h t h17 h15 h11 h9 h0 h2 h5 _x26 _x29
  have h20 : ¬ p false 2 6 := fun t => c9464 h t _x17 _x2 _x1 _x40 _x26 _x29
  have h21 : p true 2 6 := Classical.byContradiction (fun t => c15 h h20 t)
  have h22 : ¬ p true 3 6 := fun t => c343 h _x26 h0 h21 t _x29 h4
  have h23 : ¬ p true 1 6 := fun t => c339 h _x26 h0 h21 t _x29 h8
  have h24 : ¬ p true 5 6 := fun t => c281 h h0 h3 _x29 h8 t h21
  have h25 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h22)
  have h26 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h23)
  have h27 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h24)
  have h28 : ¬ p false 3 4 := fun t => c770 h h26 h17 h2 h5 t h25
  exact c8442 h h28 _x2 h18 h15 h2 h19 _x1 h10 _x17 h27 h14
theorem c9466 (_x33 : p true 2 3) (_x6 : ¬ p false 0 6) (_x11 : p false 1 6) (_x4 : p false 0 4) (_x18 : p false 3 6) (_x15 : p false 2 6) (_x7 : ¬ p false 1 2) (_x17 : p false 3 5) (_x2 : ¬ p false 0 2) (_x25 : p true 0 4) (_x14 : p false 2 5) (_x31 : p true 1 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h1 : ¬ p false 1 4 := fun t => c8110 h _x14 _x17 h0 _x11 t _x15 _x18 _x31 _x26 _x29
  have h2 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h2)
  have h4 : ¬ p false 0 3 := fun t => c692 h _x4 t _x17 _x14 _x15 h3
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h6 : ¬ p true 2 4 := fun t => c137 h _x26 _x25 t _x33 _x29 _x31
  have h7 : ¬ p true 3 4 := fun t => c141 h _x26 _x25 t _x33 h5 _x31
  have h8 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h6)
  have h9 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h7)
  have h10 : ¬ p false 0 5 := fun t => c712 h t _x4 h8 _x15 _x18 _x17
  have h11 : ¬ p false 1 3 := fun t => c810 h _x11 t _x17 _x14 h8 h3
  have h12 : ¬ p false 1 5 := fun t => c856 h _x11 t _x17 h9 h8 _x15
  exact c876 h _x2 h4 h10 _x6 _x7 h11 h1 h12
theorem c9467 (_x4 : p false 0 4) (_x18 : p false 3 6) (_x15 : p false 2 6) (_x7 : ¬ p false 1 2) (_x2 : ¬ p false 0 2) (_x1 : ¬ p false 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 5 := Classical.byContradiction (fun t => c9465 h t _x2 _x1 _x40 _x26 _x29)
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c9458 h t _x1 _x40 _x26 _x29)
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c9374 h t _x1 _x40 _x26 _x29)
  have h4 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h6 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h6)
  have h8 : ¬ p false 0 3 := fun t => c692 h _x4 t h0 h3 _x15 h7
  have h9 : ¬ p true 1 6 := fun t => c9410 h _x15 _x7 _x18 t h0 _x2 _x4 h3 _x40 _x26 _x29
  have h10 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h9)
  have h11 : ¬ p false 1 4 := fun t => c8110 h h3 h0 h1 h10 t _x15 _x18 h4 _x26 _x29
  have h12 : p true 1 4 := Classical.byContradiction (fun t => c9 h h11 t)
  have h13 : ¬ p false 0 6 := fun t => c9426 h t h12 _x15 _x18 h0 h1 _x4 h3 h4 h5 _x26
  have h14 : ¬ p true 2 3 := fun t => c9466 h t h13 h10 _x4 _x18 _x15 _x7 h0 _x2 h2 h3 h4 _x26 _x29
  have h15 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h14)
  have h16 : ¬ p false 0 5 := fun t => c726 h t _x4 h7 _x15 h15 h0
  have h17 : ¬ p false 1 3 := fun t => c794 h h10 t h15 h3 h5 h7
  have h18 : p false 1 5 := Classical.byContradiction (fun t => c876 h _x2 h8 h16 h13 _x7 h17 h11 t)
  have h19 : ¬ p false 2 4 := fun t => c5085 h h17 h11 h13 _x2 h16 _x18 h8 t h5 _x7 h15
  have h20 : ¬ p false 3 4 := fun t => c860 h h10 h18 h5 t h15 _x15
  have h21 : p true 2 4 := Classical.byContradiction (fun t => c13 h h19 t)
  have h22 : p true 3 4 := Classical.byContradiction (fun t => c16 h h20 t)
  exact c95 h _x26 h1 h21 h22 _x29 h4
theorem c9468 (_x10 : p false 1 5) (_x3 : ¬ p false 0 3) (_x6 : p false 0 6) (_x16 : p false 3 4) (_x13 : p false 2 4) (_x18 : p false 3 6) (_x15 : p false 2 6) (_x7 : ¬ p false 1 2) (_x17 : p false 3 5) (_x14 : p false 2 5) (_x20 : p false 4 6) : False := by
  have h0 : ¬ p false 1 4 := fun t => c840 h _x10 t _x16 _x18 _x15 _x14
  exact c8930 h _x13 _x7 _x16 _x3 _x14 _x6 h0 _x17 _x18 _x10 _x20
theorem c9469 (_x11 : p false 1 6) (_x6 : p false 0 6) (_x16 : p false 3 4) (_x18 : p false 3 6) (_x15 : p false 2 6) (_x2 : ¬ p false 0 2) (_x1 : ¬ p false 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 5 := Classical.byContradiction (fun t => c9465 h t _x2 _x1 _x40 _x26 _x29)
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c9458 h t _x1 _x40 _x26 _x29)
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c9374 h t _x1 _x40 _x26 _x29)
  have h4 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h6 : ¬ p false 1 4 := fun t => c8110 h h3 h0 h1 _x11 t _x15 _x18 h4 _x26 _x29
  exact c8102 h _x6 h5 _x11 _x16 h0 h3 h6 _x15 _x18 h2 h4 _x26 _x29
theorem c9470 (_x6 : p false 0 6) (_x33 : p true 2 3) (_x18 : p false 3 6) (_x15 : p false 2 6) (_x7 : ¬ p false 1 2) (_x2 : ¬ p false 0 2) (_x1 : ¬ p false 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c9458 h t _x1 _x40 _x26 _x29)
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h3 : ¬ p true 3 4 := fun t => c141 h _x26 h1 t _x33 h0 h2
  have h4 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h3)
  have h5 : ¬ p true 2 4 := fun t => c137 h _x26 h1 t _x33 _x29 h2
  have h6 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h5)
  have h7 : ¬ p false 0 4 := fun t => c9467 h t _x18 _x15 _x7 _x2 _x1 _x40 _x26 _x29
  have h8 : p false 3 5 := Classical.byContradiction (fun t => c9465 h t _x2 _x1 _x40 _x26 _x29)
  have h9 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h10 : p false 2 5 := Classical.byContradiction (fun t => c9374 h t _x1 _x40 _x26 _x29)
  have h11 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h12 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h13 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h12)
  have h14 : ¬ p false 0 3 := fun t => c694 h _x6 t h8 h11 h6 _x15
  have h15 : ¬ p false 0 5 := fun t => c736 h _x6 t h8 h4 h6 _x15
  have h16 : ¬ p false 1 5 := fun t => c9468 h t h14 _x6 h4 h6 _x18 _x15 _x7 h8 h10 h13
  have h17 : ¬ p false 1 6 := fun t => c9469 h t _x6 h4 _x18 _x15 _x2 _x1 _x40 _x26 _x29
  have h18 : p true 1 6 := Classical.byContradiction (fun t => c11 h h17 t)
  have h19 : ¬ p false 5 6 := fun t => c9249 h h17 h7 h15 h6 _x2 t h14 _x15 h8 _x7 h16
  have h20 : ¬ p true 5 6 := fun t => c325 h _x26 h9 _x33 _x29 h18 t
  exact c21 h h19 h20
theorem c9471 (_x9 : p false 1 4) (_x11 : ¬ p false 1 6) (_x6 : ¬ p false 0 6) (_x13 : p false 2 4) (_x18 : p false 3 6) (_x15 : p false 2 6) (_x7 : ¬ p false 1 2) (_x17 : p false 3 5) (_x2 : ¬ p false 0 2) (_x14 : p false 2 5) (_x19 : p false 4 5) (_x20 : p false 4 6) : False := by
  have h0 : ¬ p false 1 3 := fun t => c812 h _x9 t _x17 _x14 _x15 _x20
  have h1 : ¬ p false 1 5 := fun t => c832 h t _x9 _x13 _x15 _x18 _x17
  exact c8138 h _x6 _x13 _x2 h0 h1 _x19 _x14 _x7 _x17 _x11 _x15 _x18
theorem c9472 (_x3 : ¬ p false 0 3) (_x9 : ¬ p false 1 4) (_x11 : ¬ p false 1 6) (_x21 : p false 5 6) (_x6 : ¬ p false 0 6) (_x16 : p false 3 4) (_x13 : p false 2 4) (_x4 : ¬ p false 0 4) (_x15 : p false 2 6) (_x7 : ¬ p false 1 2) (_x2 : ¬ p false 0 2) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c878 h _x2 _x3 _x4 _x6 _x7 _x9 t _x11)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c880 h _x2 _x3 _x4 _x6 _x7 t _x9 _x11)
  exact c804 h h0 h1 _x16 _x13 _x15 _x21
theorem c9473 (_x11 : ¬ p false 1 6) (_x21 : p false 5 6) (_x6 : ¬ p false 0 6) (_x16 : p false 3 4) (_x13 : p false 2 4) (_x4 : ¬ p false 0 4) (_x18 : p false 3 6) (_x15 : p false 2 6) (_x7 : ¬ p false 1 2) (_x17 : p false 3 5) (_x2 : ¬ p false 0 2) (_x14 : p false 2 5) (_x19 : p false 4 5) (_x20 : p false 4 6) : False := by
  have h0 : ¬ p false 1 4 := fun t => c9471 h t _x11 _x6 _x13 _x18 _x15 _x7 _x17 _x2 _x14 _x19 _x20
  have h1 : p false 0 3 := Classical.byContradiction (fun t => c9472 h t h0 _x11 _x21 _x6 _x16 _x13 _x4 _x15 _x7 _x2)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8943 h h1 t _x13 _x21 _x11 _x7 _x14 _x6 h0 _x18 _x19 _x20)
  have h3 : ¬ p false 0 5 := fun t => c702 h t h1 _x18 _x20 _x13 _x14
  have h4 : ¬ p false 1 5 := fun t => c808 h t h2 _x16 _x20 _x15 _x14
  exact c868 h _x2 _x4 h3 _x6 _x7 h0 h4 _x11
theorem c9474 (_x33 : p true 2 3) (_x18 : p false 3 6) (_x15 : p false 2 6) (_x7 : ¬ p false 1 2) (_x2 : ¬ p false 0 2) (_x1 : ¬ p false 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 0 4 := fun t => c9467 h t _x18 _x15 _x7 _x2 _x1 _x40 _x26 _x29
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c9465 h t _x2 _x1 _x40 _x26 _x29)
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c9458 h t _x1 _x40 _x26 _x29)
  have h5 : p false 2 5 := Classical.byContradiction (fun t => c9374 h t _x1 _x40 _x26 _x29)
  have h6 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h7 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h8 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h9 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h8)
  have h10 : ¬ p true 2 4 := fun t => c137 h _x26 h4 t _x33 _x29 h6
  have h11 : ¬ p true 3 4 := fun t => c141 h _x26 h4 t _x33 h1 h6
  have h12 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h10)
  have h13 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h11)
  have h14 : ¬ p false 0 6 := fun t => c9470 h t _x33 _x18 _x15 _x7 _x2 _x1 _x40 _x26 _x29
  have h15 : p true 0 6 := Classical.byContradiction (fun t => c6 h h14 t)
  have h16 : ¬ p true 5 6 := fun t => c323 h h15 h3 _x33 _x29 h6 t
  have h17 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h16)
  have h18 : p false 1 6 := Classical.byContradiction (fun t => c9473 h t h17 h14 h13 h12 h0 _x18 _x15 _x7 h2 _x2 h5 h7 h9)
  have h19 : ¬ p false 1 4 := fun t => c8110 h h5 h2 h3 h18 t _x15 _x18 h6 _x26 _x29
  have h20 : ¬ p false 1 3 := fun t => c810 h h18 t h2 h5 h12 h9
  have h21 : ¬ p false 1 5 := fun t => c856 h h18 t h2 h13 h12 _x15
  have h22 : p false 0 5 := Classical.byContradiction (fun t => c871 h _x2 h0 t h14 _x7 h20 h19 h21)
  have h23 : p false 0 3 := Classical.byContradiction (fun t => c881 h _x2 t h0 h14 _x7 h20 h19 h21)
  exact c702 h h22 h23 _x18 h9 h12 h5
theorem c9475 (_x5 : p false 0 5) (_x6 : p false 0 6) (_x12 : p false 2 3) (_x15 : p false 2 6) (_x17 : p false 3 5) (_x23 : p true 0 2) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h2 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h2)
  have h4 : ¬ p false 3 4 := fun t => c740 h _x6 _x5 h1 t _x12 _x15
  have h5 : ¬ p false 2 4 := fun t => c734 h _x6 _x5 _x17 _x12 t h3
  have h6 : p true 3 4 := Classical.byContradiction (fun t => c16 h h4 t)
  have h7 : p true 2 4 := Classical.byContradiction (fun t => c13 h h5 t)
  exact c95 h _x26 _x23 h7 h6 _x29 h0
theorem c9476 (_x11 : ¬ p false 1 6) (_x5 : ¬ p false 0 5) (_x6 : p false 0 6) (_x12 : p false 2 3) (_x4 : ¬ p false 0 4) (_x18 : p false 3 6) (_x15 : p false 2 6) (_x7 : ¬ p false 1 2) (_x17 : p false 3 5) (_x2 : ¬ p false 0 2) (_x25 : p true 0 4) (_x14 : p false 2 5) (_x19 : p false 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h0)
  have h2 : ¬ p false 0 3 := fun t => c674 h _x6 t _x12 _x14 _x19 h1
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h5 : ¬ p false 5 6 := fun t => c5107 h _x11 h1 _x18 _x15 _x4 _x2 h2 _x5 _x14 _x19 t _x7 _x12
  have h6 : p true 5 6 := Classical.byContradiction (fun t => c21 h h5 t)
  have h7 : ¬ p true 3 4 := fun t => c597 h _x26 _x25 t _x29 h4 h6
  have h8 : ¬ p true 2 4 := fun t => c477 h _x26 _x25 t h3 h4 h6
  have h9 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h7)
  have h10 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h8)
  have h11 : ¬ p false 1 5 := fun t => c9468 h t h2 _x6 h9 h10 _x18 _x15 _x7 _x17 _x14 h1
  have h12 : p false 1 3 := Classical.byContradiction (fun t => c884 h _x2 h2 _x4 _x5 _x7 t h11 _x11)
  have h13 : p false 1 4 := Classical.byContradiction (fun t => c883 h _x2 h2 _x4 _x5 _x7 t h11 _x11)
  exact c820 h h13 h12 _x18 _x15 _x14 _x19
theorem c9477 (_x6 : p false 0 6) (_x18 : p false 3 6) (_x15 : p false 2 6) (_x7 : ¬ p false 1 2) (_x2 : ¬ p false 0 2) (_x1 : ¬ p false 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 2 3 := fun t => c9474 h t _x18 _x15 _x7 _x2 _x1 _x40 _x26 _x29
  have h1 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h0)
  have h2 : ¬ p false 0 4 := fun t => c9467 h t _x18 _x15 _x7 _x2 _x1 _x40 _x26 _x29
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c9465 h t _x2 _x1 _x40 _x26 _x29)
  have h4 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h5 : p true 0 4 := Classical.byContradiction (fun t => c9458 h t _x1 _x40 _x26 _x29)
  have h6 : p false 2 5 := Classical.byContradiction (fun t => c9374 h t _x1 _x40 _x26 _x29)
  have h7 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h8 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h9 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h10 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h9)
  have h11 : ¬ p false 0 3 := fun t => c674 h _x6 t h1 h6 h8 h10
  have h12 : ¬ p false 0 5 := fun t => c9475 h t _x6 h1 _x15 h3 h4 _x40 _x26 _x29
  have h13 : p false 1 6 := Classical.byContradiction (fun t => c9476 h t h12 _x6 h1 h2 _x18 _x15 _x7 h3 _x2 h5 h6 h8 _x26 _x29)
  have h14 : ¬ p false 1 4 := fun t => c8110 h h6 h3 h4 h13 t _x15 _x18 h7 _x26 _x29
  have h15 : ¬ p false 3 4 := fun t => c9469 h h13 _x6 t _x18 _x15 _x2 _x1 _x40 _x26 _x29
  have h16 : ¬ p false 1 3 := fun t => c794 h h13 t h1 h6 h8 h10
  have h17 : p true 3 4 := Classical.byContradiction (fun t => c16 h h15 t)
  have h18 : p false 1 5 := Classical.byContradiction (fun t => c886 h _x2 h11 h2 h12 _x7 h16 h14 t)
  have h19 : ¬ p true 2 4 := fun t => c95 h _x26 h4 t h17 _x29 h7
  have h20 : ¬ p false 2 4 := fun t => c858 h h13 h18 h8 t h1 _x18
  exact c13 h h20 h19
theorem c9478 (_x21 : p false 5 6) (_x11 : ¬ p false 1 6) (_x18 : p false 3 6) (_x14 : p false 2 5) (_x2 : ¬ p false 0 2) (_x20 : p false 4 6) (_x4 : ¬ p false 0 4) (_x7 : ¬ p false 1 2) (_x19 : p false 4 5) (_x15 : p false 2 6) (_x6 : ¬ p false 0 6) (_x12 : p false 2 3) : False := by
  have h0 : p false 0 5 := Classical.byContradiction (fun t => c5099 h _x11 _x2 _x15 _x20 _x18 _x6 _x4 t _x14 _x19 _x21 _x7 _x12)
  have h1 : ¬ p false 0 3 := fun t => c678 h h0 t _x12 _x15 _x20 _x19
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c5094 h t _x11 _x4 _x2 _x18 _x20 _x6 h1 _x14 _x7 _x12)
  have h3 : ¬ p false 1 4 := fun t => c800 h t h2 _x12 _x15 _x21 _x19
  have h4 : ¬ p false 1 5 := fun t => c798 h t h2 _x12 _x15 _x20 _x19
  exact c878 h _x2 h1 _x4 _x6 _x7 h3 h4 _x11
theorem c9479 (_x3 : ¬ p false 0 3) (_x9 : ¬ p false 1 4) (_x11 : ¬ p false 1 6) (_x6 : ¬ p false 0 6) (_x12 : p false 2 3) (_x4 : ¬ p false 0 4) (_x18 : p false 3 6) (_x15 : p false 2 6) (_x7 : ¬ p false 1 2) (_x2 : ¬ p false 0 2) (_x14 : p false 2 5) (_x19 : p false 4 5) (_x20 : p false 4 6) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c5094 h t _x11 _x4 _x2 _x18 _x20 _x6 _x3 _x14 _x7 _x12)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c878 h _x2 _x3 _x4 _x6 _x7 _x9 t _x11)
  exact c798 h h1 h0 _x12 _x15 _x20 _x19
theorem c9480 (_x11 : ¬ p false 1 6) (_x6 : ¬ p false 0 6) (_x12 : p false 2 3) (_x4 : ¬ p false 0 4) (_x18 : p false 3 6) (_x15 : p false 2 6) (_x7 : ¬ p false 1 2) (_x17 : p false 3 5) (_x2 : ¬ p false 0 2) (_x25 : p true 0 4) (_x14 : p false 2 5) (_x19 : p false 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h1)
  have h3 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h4 : ¬ p false 5 6 := fun t => c9478 h t _x11 _x18 _x14 _x2 h2 _x4 _x7 _x19 _x15 _x6 _x12
  have h5 : p true 5 6 := Classical.byContradiction (fun t => c21 h h4 t)
  have h6 : ¬ p true 3 4 := fun t => c597 h _x26 _x25 t _x29 h3 h5
  have h7 : ¬ p true 2 4 := fun t => c477 h _x26 _x25 t h0 h3 h5
  have h8 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h6)
  have h9 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h7)
  have h10 : ¬ p false 1 4 := fun t => c9471 h t _x11 _x6 h9 _x18 _x15 _x7 _x17 _x2 _x14 _x19 h2
  have h11 : p false 0 3 := Classical.byContradiction (fun t => c9479 h t h10 _x11 _x6 _x12 _x4 _x18 _x15 _x7 _x2 _x14 _x19 h2)
  have h12 : ¬ p false 0 5 := fun t => c678 h t h11 _x12 _x15 h2 _x19
  have h13 : p false 1 3 := Classical.byContradiction (fun t => c8964 h h11 _x11 _x4 h10 t _x7 h8 _x14 _x15 _x18 _x19 h2)
  have h14 : p false 1 5 := Classical.byContradiction (fun t => c868 h _x2 _x4 h12 _x6 _x7 h10 t _x11)
  exact c798 h h14 h13 _x12 _x15 h2 _x19
theorem c9481 (_x10 : p false 1 5) (_x11 : p false 1 6) (_x12 : p false 2 3) (_x18 : p false 3 6) (_x15 : p false 2 6) (_x23 : p true 0 2) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h2 : ¬ p false 3 4 := fun t => c860 h _x11 _x10 h1 t _x12 _x15
  have h3 : ¬ p false 2 4 := fun t => c858 h _x11 _x10 h1 t _x12 _x18
  have h4 : p true 3 4 := Classical.byContradiction (fun t => c16 h h2 t)
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c13 h h3 t)
  exact c95 h _x26 _x23 h5 h4 _x29 h0
theorem c9482 (_x18 : p false 3 6) (_x15 : p false 2 6) (_x7 : ¬ p false 1 2) (_x2 : ¬ p false 0 2) (_x1 : ¬ p false 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 5 := Classical.byContradiction (fun t => c9465 h t _x2 _x1 _x40 _x26 _x29)
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c9458 h t _x1 _x40 _x26 _x29)
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c9374 h t _x1 _x40 _x26 _x29)
  have h4 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h6 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h6)
  have h8 : ¬ p false 0 4 := fun t => c9467 h t _x18 _x15 _x7 _x2 _x1 _x40 _x26 _x29
  have h9 : ¬ p true 2 3 := fun t => c9474 h t _x18 _x15 _x7 _x2 _x1 _x40 _x26 _x29
  have h10 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h9)
  have h11 : ¬ p false 0 6 := fun t => c9477 h t _x18 _x15 _x7 _x2 _x1 _x40 _x26 _x29
  have h12 : p false 1 6 := Classical.byContradiction (fun t => c9480 h t h11 h10 h8 _x18 _x15 _x7 h0 _x2 h2 h3 h5 _x26 _x29)
  have h13 : ¬ p false 1 4 := fun t => c8110 h h3 h0 h1 h12 t _x15 _x18 h4 _x26 _x29
  have h14 : ¬ p false 1 3 := fun t => c794 h h12 t h10 h3 h5 h7
  have h15 : ¬ p false 1 5 := fun t => c9481 h t h12 h10 _x18 _x15 h1 _x40 _x26 _x29
  have h16 : p false 0 3 := Classical.byContradiction (fun t => c881 h _x2 t h8 h11 _x7 h14 h13 h15)
  have h17 : p false 0 5 := Classical.byContradiction (fun t => c871 h _x2 h8 t h11 _x7 h14 h13 h15)
  exact c678 h h17 h16 h10 _x15 h7 h5
theorem c9483 (_x33 : p true 2 3) (_x4 : p false 0 4) (_x39 : p true 3 6) (_x15 : p false 2 6) (_x28 : p true 1 2) (_x17 : p false 3 5) (_x25 : p true 0 4) (_x14 : p false 2 5) (_x31 : p true 1 5) (_x26 : p true 0 5) : False := by
  have h0 : ¬ p true 3 4 := fun t => c141 h _x26 _x25 t _x33 _x28 _x31
  have h1 : ¬ p true 0 6 := fun t => c371 h t _x26 _x31 _x28 _x33 _x39
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h0)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h1)
  exact c718 h h3 _x4 h2 _x17 _x14 _x15
theorem c9484 (_x4 : p false 0 4) (_x15 : p false 2 6) (_x7 : ¬ p false 1 2) (_x2 : ¬ p false 0 2) (_x1 : ¬ p false 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 3 6 := fun t => c9482 h t _x15 _x7 _x2 _x1 _x40 _x26 _x29
  have h1 : p true 3 6 := Classical.byContradiction (fun t => c18 h h0 t)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c9465 h t _x2 _x1 _x40 _x26 _x29)
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c9458 h t _x1 _x40 _x26 _x29)
  have h5 : p false 2 5 := Classical.byContradiction (fun t => c9374 h t _x1 _x40 _x26 _x29)
  have h6 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h7 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h8 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h9 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h8)
  have h10 : ¬ p false 0 3 := fun t => c692 h _x4 t h3 h5 _x15 h9
  have h11 : ¬ p true 2 3 := fun t => c9483 h t _x4 h1 _x15 h2 h3 h4 h5 h6 _x26
  have h12 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h11)
  have h13 : ¬ p false 0 6 := fun t => c724 h t _x4 h7 h3 h12 _x15
  have h14 : ¬ p false 0 5 := fun t => c726 h t _x4 h9 _x15 h12 h3
  have h15 : ¬ p false 1 6 := fun t => c9433 h _x7 h13 h1 t h3 _x2 _x4 h5 _x40 _x26 _x29
  exact c9421 h h15 _x7 h14 h13 h10 h12 _x15 h3 _x2 h5 h7 h9
theorem c9485 (_x33 : p true 2 3) (_x15 : p false 2 6) (_x7 : ¬ p false 1 2) (_x2 : ¬ p false 0 2) (_x1 : ¬ p false 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 0 4 := fun t => c9484 h t _x15 _x7 _x2 _x1 _x40 _x26 _x29
  have h1 : ¬ p false 3 6 := fun t => c9482 h t _x15 _x7 _x2 _x1 _x40 _x26 _x29
  have h2 : p true 3 6 := Classical.byContradiction (fun t => c18 h h1 t)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c9465 h t _x2 _x1 _x40 _x26 _x29)
  have h5 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h6 : p true 0 4 := Classical.byContradiction (fun t => c9458 h t _x1 _x40 _x26 _x29)
  have h7 : p false 2 5 := Classical.byContradiction (fun t => c9374 h t _x1 _x40 _x26 _x29)
  have h8 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h9 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h10 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h11 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h10)
  have h12 : ¬ p true 2 4 := fun t => c137 h _x26 h6 t _x33 _x29 h8
  have h13 : ¬ p true 3 4 := fun t => c141 h _x26 h6 t _x33 h3 h8
  have h14 : ¬ p true 1 6 := fun t => c329 h _x26 h5 _x33 h2 t h8
  have h15 : ¬ p true 0 6 := fun t => c371 h t _x26 h8 h3 _x33 h2
  have h16 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h12)
  have h17 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h13)
  have h18 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h14)
  have h19 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h15)
  have h20 : ¬ p false 0 3 := fun t => c694 h h19 t h4 h9 h16 _x15
  have h21 : ¬ p false 1 3 := fun t => c810 h h18 t h4 h7 h16 h11
  have h22 : ¬ p false 1 4 := fun t => c838 h h18 t h17 h4 h7 _x15
  exact c8101 h h16 h20 _x2 h0 h19 h21 _x7 h18 h17 h4 h22 _x15
theorem c9486 (_x11 : ¬ p false 1 6) (_x5 : ¬ p false 0 5) (_x3 : ¬ p false 0 3) (_x12 : p false 2 3) (_x4 : ¬ p false 0 4) (_x21 : p false 5 6) (_x39 : p true 3 6) (_x15 : p false 2 6) (_x7 : ¬ p false 1 2) (_x17 : p false 3 5) (_x2 : ¬ p false 0 2) (_x25 : p true 0 4) (_x1 : ¬ p false 0 1) (_x31 : p true 1 5) (_x19 : p false 4 5) (_x20 : p false 4 6) (_x26 : p true 0 5) : False := by
  have h0 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h3 : ¬ p true 3 4 := fun t => c601 h _x26 _x25 t _x39 h2 _x31
  have h4 : ¬ p true 2 4 := fun t => c247 h _x25 h0 _x39 h2 h1 t
  have h5 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h3)
  have h6 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h4)
  have h7 : p false 1 5 := Classical.byContradiction (fun t => c9249 h _x11 _x4 _x5 h6 _x2 _x21 _x3 _x15 _x17 _x7 t)
  have h8 : ¬ p false 1 3 := fun t => c798 h h7 t _x12 _x15 _x20 _x19
  have h9 : ¬ p false 1 4 := fun t => c8638 h _x15 _x3 _x4 _x17 _x1 _x5 _x19 h5 t h6 _x12 h7
  exact c885 h _x2 _x3 _x4 _x5 _x7 h8 h9 _x11
theorem c9487 (_x6 : p false 0 6) (_x15 : p false 2 6) (_x7 : ¬ p false 1 2) (_x2 : ¬ p false 0 2) (_x1 : ¬ p false 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 2 3 := fun t => c9485 h t _x15 _x7 _x2 _x1 _x40 _x26 _x29
  have h1 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h0)
  have h2 : ¬ p false 0 4 := fun t => c9484 h t _x15 _x7 _x2 _x1 _x40 _x26 _x29
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : ¬ p false 3 6 := fun t => c9482 h t _x15 _x7 _x2 _x1 _x40 _x26 _x29
  have h6 : p true 3 6 := Classical.byContradiction (fun t => c18 h h5 t)
  have h7 : ¬ p true 5 6 := fun t => c313 h _x26 h3 h4 _x29 h6 t
  have h8 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h7)
  have h9 : p false 3 5 := Classical.byContradiction (fun t => c9465 h t _x2 _x1 _x40 _x26 _x29)
  have h10 : p true 0 4 := Classical.byContradiction (fun t => c9458 h t _x1 _x40 _x26 _x29)
  have h11 : p false 2 5 := Classical.byContradiction (fun t => c9374 h t _x1 _x40 _x26 _x29)
  have h12 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h13 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h14 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h15 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h14)
  have h16 : ¬ p false 0 3 := fun t => c674 h _x6 t h1 h11 h13 h15
  have h17 : ¬ p false 0 5 := fun t => c9475 h t _x6 h1 _x15 h9 h3 _x40 _x26 _x29
  have h18 : p false 1 6 := Classical.byContradiction (fun t => c9486 h t h17 h16 h1 h2 h8 h6 _x15 _x7 h9 _x2 h10 _x1 h12 h13 h15 _x26)
  have h19 : ¬ p false 1 3 := fun t => c794 h h18 t h1 h11 h13 h15
  have h20 : ¬ p false 1 4 := fun t => c844 h h18 t h13 h9 h1 _x15
  have h21 : p false 1 5 := Classical.byContradiction (fun t => c886 h _x2 h16 h2 h17 _x7 h19 h20 t)
  have h22 : ¬ p false 3 4 := fun t => c860 h h18 h21 h13 t h1 _x15
  have h23 : ¬ p false 2 4 := fun t => c854 h h18 h21 h9 h1 t h15
  have h24 : p true 3 4 := Classical.byContradiction (fun t => c16 h h22 t)
  have h25 : p true 2 4 := Classical.byContradiction (fun t => c13 h h23 t)
  exact c95 h _x26 h3 h25 h24 _x29 h12
theorem c9488 (_x3 : ¬ p false 0 3) (_x10 : ¬ p false 1 5) (_x16 : p false 3 4) (_x11 : ¬ p false 1 6) (_x13 : p false 2 4) (_x6 : ¬ p false 0 6) (_x12 : p false 2 3) (_x4 : ¬ p false 0 4) (_x21 : p false 5 6) (_x15 : p false 2 6) (_x7 : ¬ p false 1 2) (_x2 : ¬ p false 0 2) (_x14 : p false 2 5) (_x20 : p false 4 6) : False := by
  have h0 : p false 1 4 := Classical.byContradiction (fun t => c9472 h _x3 t _x11 _x21 _x6 _x16 _x13 _x4 _x15 _x7 _x2)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c879 h _x2 _x3 _x4 _x6 _x7 t _x10 _x11)
  exact c796 h h0 h1 _x12 _x14 _x21 _x20
theorem c9489 (_x11 : ¬ p false 1 6) (_x13 : p false 2 4) (_x6 : ¬ p false 0 6) (_x12 : p false 2 3) (_x4 : ¬ p false 0 4) (_x21 : p false 5 6) (_x39 : p true 3 6) (_x15 : p false 2 6) (_x7 : ¬ p false 1 2) (_x2 : ¬ p false 0 2) (_x25 : p true 0 4) (_x14 : p false 2 5) (_x31 : p true 1 5) (_x19 : p false 4 5) (_x20 : p false 4 6) (_x26 : p true 0 5) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h1 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h2 : ¬ p true 3 4 := fun t => c601 h _x26 _x25 t _x39 h1 _x31
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h2)
  have h4 : ¬ p false 1 5 := fun t => c8766 h _x15 _x11 _x19 _x13 h3 _x6 _x2 h0 _x7 _x21 _x12 t
  have h5 : p false 0 3 := Classical.byContradiction (fun t => c9488 h t h4 h3 _x11 _x13 _x6 _x12 _x4 _x21 _x15 _x7 _x2 _x14 _x20)
  have h6 : ¬ p false 0 5 := fun t => c678 h t h5 _x12 _x15 _x20 _x19
  have h7 : p false 1 4 := Classical.byContradiction (fun t => c868 h _x2 _x4 h6 _x6 _x7 t h4 _x11)
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c869 h _x2 _x4 h6 _x6 _x7 t h4 _x11)
  exact c796 h h7 h8 _x12 _x14 _x21 _x20
theorem c9490 (_x15 : p false 2 6) (_x7 : ¬ p false 1 2) (_x2 : ¬ p false 0 2) (_x1 : ¬ p false 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c9465 h t _x2 _x1 _x40 _x26 _x29)
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h3 : p true 0 4 := Classical.byContradiction (fun t => c9458 h t _x1 _x40 _x26 _x29)
  have h4 : p false 2 5 := Classical.byContradiction (fun t => c9374 h t _x1 _x40 _x26 _x29)
  have h5 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h7 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h8 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h7)
  have h9 : ¬ p false 3 6 := fun t => c9482 h t _x15 _x7 _x2 _x1 _x40 _x26 _x29
  have h10 : p true 3 6 := Classical.byContradiction (fun t => c18 h h9 t)
  have h11 : ¬ p true 5 6 := fun t => c313 h _x26 h2 h0 _x29 h10 t
  have h12 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h11)
  have h13 : ¬ p false 0 4 := fun t => c9484 h t _x15 _x7 _x2 _x1 _x40 _x26 _x29
  have h14 : ¬ p true 2 3 := fun t => c9485 h t _x15 _x7 _x2 _x1 _x40 _x26 _x29
  have h15 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h14)
  have h16 : ¬ p false 0 6 := fun t => c9487 h t _x15 _x7 _x2 _x1 _x40 _x26 _x29
  have h17 : p true 0 6 := Classical.byContradiction (fun t => c6 h h16 t)
  have h18 : ¬ p true 2 4 := fun t => c255 h h17 h3 t h0 _x29 h10
  have h19 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h18)
  have h20 : p false 1 6 := Classical.byContradiction (fun t => c9489 h t h19 h16 h15 h13 h12 h10 _x15 _x7 _x2 h3 h4 h5 h6 h8 _x26)
  have h21 : ¬ p false 1 3 := fun t => c794 h h20 t h15 h4 h6 h8
  have h22 : ¬ p false 1 4 := fun t => c844 h h20 t h6 h1 h15 _x15
  have h23 : ¬ p false 1 5 := fun t => c854 h h20 t h1 h15 h19 h8
  have h24 : p false 0 3 := Classical.byContradiction (fun t => c881 h _x2 t h13 h16 _x7 h21 h22 h23)
  have h25 : p false 0 5 := Classical.byContradiction (fun t => c871 h _x2 h13 t h16 _x7 h21 h22 h23)
  exact c678 h h25 h24 h15 _x15 h8 h6
theorem c9491 (_x6 : p false 0 6) (_x4 : p false 0 4) (_x18 : p false 3 6) (_x17 : p false 3 5) (_x1 : ¬ p false 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c9458 h t _x1 _x40 _x26 _x29)
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c9374 h t _x1 _x40 _x26 _x29)
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h4 : ¬ p false 2 3 := fun t => c722 h _x6 _x4 h3 h1 t _x18
  have h5 : ¬ p false 2 4 := fun t => c710 h _x6 _x4 t h1 _x17 _x18
  have h6 : p true 2 3 := Classical.byContradiction (fun t => c12 h h4 t)
  have h7 : p true 2 4 := Classical.byContradiction (fun t => c13 h h5 t)
  exact c137 h _x26 h0 h7 h6 _x29 h2
theorem c9492 (_x3 : ¬ p false 0 3) (_x13 : p false 2 4) (_x11 : ¬ p false 1 6) (_x5 : ¬ p false 0 5) (_x12 : p false 2 3) (_x6 : ¬ p false 0 6) (_x18 : p false 3 6) (_x36 : p true 2 6) (_x7 : ¬ p false 1 2) (_x2 : ¬ p false 0 2) (_x14 : p false 2 5) (_x31 : p true 1 5) (_x19 : p false 4 5) (_x20 : p false 4 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h2 : ¬ p false 5 6 := fun t => c9412 h _x11 _x5 _x12 _x3 _x6 _x13 t _x7 _x18 _x2 _x14 _x19 _x20
  have h3 : ¬ p true 5 6 := fun t => c345 h h1 h0 _x36 t _x31 _x29
  exact c21 h h2 h3
theorem c9493 (_x11 : ¬ p false 1 6) (_x4 : p false 0 4) (_x7 : ¬ p false 1 2) (_x2 : ¬ p false 0 2) (_x1 : ¬ p false 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 5 := Classical.byContradiction (fun t => c9374 h t _x1 _x40 _x26 _x29)
  have h1 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h1)
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h4 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h5 : ¬ p false 2 6 := fun t => c9490 h t _x7 _x2 _x1 _x40 _x26 _x29
  have h6 : p true 2 6 := Classical.byContradiction (fun t => c15 h h5 t)
  have h7 : ¬ p true 3 6 := fun t => c343 h _x26 h3 h6 t _x29 h4
  have h8 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h7)
  have h9 : p false 3 5 := Classical.byContradiction (fun t => c9465 h t _x2 _x1 _x40 _x26 _x29)
  have h10 : ¬ p false 0 6 := fun t => c9491 h t _x4 h8 h9 _x1 _x40 _x26 _x29
  have h11 : p true 0 6 := Classical.byContradiction (fun t => c6 h h10 t)
  have h12 : ¬ p true 2 3 := fun t => c373 h h11 _x26 h4 _x29 t h6
  have h13 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h12)
  have h14 : ¬ p false 0 5 := fun t => c728 h t _x4 h2 h8 h13 h0
  have h15 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h16 : ¬ p true 3 5 := fun t => c9461 h h15 t h3 _x1 _x40 _x26 _x29
  have h17 : p true 0 4 := Classical.byContradiction (fun t => c9458 h t _x1 _x40 _x26 _x29)
  have h18 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h19 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h20 : ¬ p true 2 4 := fun t => c481 h _x26 h17 t h6 h19 h4
  have h21 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h20)
  have h22 : p false 0 3 := Classical.byContradiction (fun t => c9492 h t h21 _x11 h14 h13 h10 h8 h6 _x7 _x2 h0 h4 h18 h2 _x29)
  have h23 : ¬ p false 5 6 := fun t => c676 h _x4 h22 h13 h0 t h2
  have h24 : p true 5 6 := Classical.byContradiction (fun t => c21 h h23 t)
  have h25 : ¬ p true 0 3 := fun t => c345 h t h3 h6 h24 h4 _x29
  have h26 : ¬ p true 1 4 := fun t => c469 h _x26 h17 t h15 h6 h24
  exact c1642 h h25 h12 h16 h7 h26 h20 _x40 h1
theorem c9494 (_x4 : p false 0 4) (_x7 : ¬ p false 1 2) (_x2 : ¬ p false 0 2) (_x1 : ¬ p false 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h2 : ¬ p false 2 6 := fun t => c9490 h t _x7 _x2 _x1 _x40 _x26 _x29
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c15 h h2 t)
  have h4 : ¬ p true 3 6 := fun t => c343 h _x26 h0 h3 t _x29 h1
  have h5 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h4)
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h7 : p false 3 5 := Classical.byContradiction (fun t => c9465 h t _x2 _x1 _x40 _x26 _x29)
  have h8 : p true 0 4 := Classical.byContradiction (fun t => c9458 h t _x1 _x40 _x26 _x29)
  have h9 : p false 2 5 := Classical.byContradiction (fun t => c9374 h t _x1 _x40 _x26 _x29)
  have h10 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h11 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h12 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h11)
  have h13 : ¬ p false 0 6 := fun t => c9491 h t _x4 h5 h7 _x1 _x40 _x26 _x29
  have h14 : p true 0 6 := Classical.byContradiction (fun t => c6 h h13 t)
  have h15 : ¬ p true 2 3 := fun t => c373 h h14 _x26 h1 _x29 t h3
  have h16 : ¬ p true 3 4 := fun t => c259 h h14 h8 t _x29 h6 h3
  have h17 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h15)
  have h18 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h16)
  have h19 : ¬ p false 0 5 := fun t => c728 h t _x4 h12 h5 h17 h9
  have h20 : p false 1 6 := Classical.byContradiction (fun t => c9493 h t _x4 _x7 _x2 _x1 _x40 _x26 _x29)
  have h21 : ¬ p false 1 4 := fun t => c842 h h20 t h10 h9 h17 h5
  have h22 : ¬ p false 1 3 := fun t => c794 h h20 t h17 h9 h10 h12
  have h23 : ¬ p false 1 5 := fun t => c9157 h h5 h18 h13 _x1 h7 h9 h2 h20 t h12
  have h24 : p true 1 4 := Classical.byContradiction (fun t => c9 h h21 t)
  have h25 : p false 0 3 := Classical.byContradiction (fun t => c876 h _x2 t h19 h13 _x7 h22 h21 h23)
  have h26 : ¬ p true 5 6 := fun t => c465 h h8 h0 h3 t h1 h24
  have h27 : ¬ p false 5 6 := fun t => c676 h _x4 h25 h17 h9 t h12
  exact c21 h h27 h26
theorem c9495 (_x33 : p true 2 3) (_x6 : p false 0 6) (_x4 : ¬ p false 0 4) (_x36 : p true 2 6) (_x7 : ¬ p false 1 2) (_x17 : p false 3 5) (_x2 : ¬ p false 0 2) (_x25 : p true 0 4) (_x14 : p false 2 5) (_x22 : p true 0 1) (_x31 : p true 1 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h1 : ¬ p true 3 6 := fun t => c343 h _x26 h0 _x36 t _x29 _x31
  have h2 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h1)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h4)
  have h6 : ¬ p true 2 4 := fun t => c137 h _x26 _x25 t _x33 _x29 _x31
  have h7 : ¬ p true 3 4 := fun t => c141 h _x26 _x25 t _x33 h3 _x31
  have h8 : ¬ p true 5 6 := fun t => c277 h _x26 _x22 _x29 _x33 _x36 t
  have h9 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h6)
  have h10 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h7)
  have h11 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h8)
  have h12 : ¬ p false 0 3 := fun t => c690 h _x6 t _x17 _x14 h9 h5
  have h13 : ¬ p false 0 5 := fun t => c732 h _x6 t _x14 h9 h10 h2
  have h14 : p true 0 3 := Classical.byContradiction (fun t => c3 h h12 t)
  have h15 : ¬ p true 1 6 := fun t => c361 h _x26 h14 _x33 _x36 t _x31
  have h16 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h15)
  have h17 : ¬ p false 1 3 := fun t => c802 h h16 t h10 h9 _x14 h11
  have h18 : ¬ p false 1 5 := fun t => c852 h h16 t _x14 h9 h10 h2
  have h19 : ¬ p false 1 4 := fun t => c830 h h16 t h9 _x14 _x17 h2
  exact c886 h _x2 h12 _x4 h13 _x7 h17 h19 h18
theorem c9496 (_x9 : p false 1 4) (_x5 : ¬ p false 0 5) (_x11 : ¬ p false 1 6) (_x21 : p false 5 6) (_x3 : ¬ p false 0 3) (_x12 : p false 2 3) (_x4 : ¬ p false 0 4) (_x18 : p false 3 6) (_x7 : ¬ p false 1 2) (_x2 : ¬ p false 0 2) (_x14 : p false 2 5) (_x20 : p false 4 6) : False := by
  have h0 : ¬ p false 1 5 := fun t => c848 h t _x9 _x20 _x18 _x12 _x14
  have h1 : ¬ p false 1 3 := fun t => c796 h _x9 t _x12 _x14 _x21 _x20
  exact c884 h _x2 _x3 _x4 _x5 _x7 h1 h0 _x11
theorem c9497 (_x11 : ¬ p false 1 6) (_x6 : p false 0 6) (_x7 : ¬ p false 1 2) (_x2 : ¬ p false 0 2) (_x1 : ¬ p false 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 2 6 := fun t => c9490 h t _x7 _x2 _x1 _x40 _x26 _x29
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c15 h h0 t)
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h4 : p false 2 5 := Classical.byContradiction (fun t => c9374 h t _x1 _x40 _x26 _x29)
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h6 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h6)
  have h8 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h9 : p true 0 4 := Classical.byContradiction (fun t => c9458 h t _x1 _x40 _x26 _x29)
  have h10 : p false 3 5 := Classical.byContradiction (fun t => c9465 h t _x2 _x1 _x40 _x26 _x29)
  have h11 : ¬ p false 0 4 := fun t => c9494 h t _x7 _x2 _x1 _x40 _x26 _x29
  have h12 : ¬ p true 2 3 := fun t => c9495 h t _x6 h11 h1 _x7 h10 _x2 h9 h4 h8 h2 _x26 _x29
  have h13 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h12)
  have h14 : ¬ p false 0 3 := fun t => c674 h _x6 t h13 h4 h5 h7
  have h15 : p true 0 3 := Classical.byContradiction (fun t => c3 h h14 t)
  have h16 : ¬ p true 5 6 := fun t => c345 h h15 h3 h1 t h2 _x29
  have h17 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h16)
  have h18 : ¬ p true 3 6 := fun t => c343 h _x26 h3 h1 t _x29 h2
  have h19 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h18)
  have h20 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h21 : ¬ p true 2 4 := fun t => c481 h _x26 h9 t h1 h20 h2
  have h22 : ¬ p true 3 4 := fun t => c219 h h9 h3 h1 h20 _x29 t
  have h23 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h21)
  have h24 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h22)
  have h25 : ¬ p false 0 5 := fun t => c738 h _x6 t h5 h23 h13 h19
  have h26 : ¬ p false 1 4 := fun t => c9496 h t h25 _x11 h17 h14 h13 h11 h19 _x7 _x2 h4 h7
  have h27 : ¬ p false 1 5 := fun t => c8931 h _x7 h24 h14 h4 _x6 h26 h10 h1 h19 h20 t h5 _x26 _x29
  exact c883 h _x2 h14 h11 h25 _x7 h26 h27 _x11
theorem c9498 (_x13 : p false 2 4) (_x8 : ¬ p false 1 3) (_x9 : ¬ p false 1 4) (_x11 : p false 1 6) (_x3 : ¬ p false 0 3) (_x12 : p false 2 3) (_x6 : p false 0 6) (_x4 : ¬ p false 0 4) (_x18 : p false 3 6) (_x7 : ¬ p false 1 2) (_x2 : ¬ p false 0 2) (_x19 : p false 4 5) : False := by
  have h0 : ¬ p false 0 5 := fun t => c738 h _x6 t _x19 _x13 _x12 _x18
  have h1 : ¬ p false 1 5 := fun t => c858 h _x11 t _x19 _x13 _x12 _x18
  exact c886 h _x2 _x3 _x4 h0 _x7 _x8 _x9 h1
theorem c9499 (_x6 : p false 0 6) (_x7 : ¬ p false 1 2) (_x2 : ¬ p false 0 2) (_x1 : ¬ p false 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 0 4 := fun t => c9494 h t _x7 _x2 _x1 _x40 _x26 _x29
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h3 : ¬ p false 2 6 := fun t => c9490 h t _x7 _x2 _x1 _x40 _x26 _x29
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c15 h h3 t)
  have h5 : ¬ p true 3 6 := fun t => c343 h _x26 h1 h4 t _x29 h2
  have h6 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h5)
  have h7 : p false 3 5 := Classical.byContradiction (fun t => c9465 h t _x2 _x1 _x40 _x26 _x29)
  have h8 : p true 0 4 := Classical.byContradiction (fun t => c9458 h t _x1 _x40 _x26 _x29)
  have h9 : p false 2 5 := Classical.byContradiction (fun t => c9374 h t _x1 _x40 _x26 _x29)
  have h10 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h11 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h12 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h13 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h12)
  have h14 : ¬ p true 2 3 := fun t => c9495 h t _x6 h0 h4 _x7 h7 _x2 h8 h9 h10 h2 _x26 _x29
  have h15 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h14)
  have h16 : ¬ p false 0 3 := fun t => c674 h _x6 t h15 h9 h11 h13
  have h17 : p false 1 6 := Classical.byContradiction (fun t => c9497 h t _x6 _x7 _x2 _x1 _x40 _x26 _x29)
  have h18 : ¬ p false 1 4 := fun t => c842 h h17 t h11 h9 h15 h6
  have h19 : ¬ p false 1 3 := fun t => c794 h h17 t h15 h9 h11 h13
  have h20 : ¬ p false 2 4 := fun t => c9498 h t h19 h18 h17 h16 h15 _x6 h0 h6 _x7 _x2 h11
  have h21 : p true 2 4 := Classical.byContradiction (fun t => c13 h h20 t)
  have h22 : ¬ p true 3 4 := fun t => c95 h _x26 h1 h21 t _x29 h2
  have h23 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h22)
  have h24 : ¬ p false 0 5 := fun t => c730 h _x6 t h9 h15 h23 h13
  have h25 : ¬ p false 1 5 := fun t => c850 h h17 t h9 h15 h23 h13
  exact c886 h _x2 h16 h0 h24 _x7 h19 h18 h25
theorem c9500 (_x3 : ¬ p false 0 3) (_x13 : p false 2 4) (_x11 : ¬ p false 1 6) (_x12 : p false 2 3) (_x6 : ¬ p false 0 6) (_x4 : ¬ p false 0 4) (_x18 : p false 3 6) (_x36 : p true 2 6) (_x7 : ¬ p false 1 2) (_x2 : ¬ p false 0 2) (_x14 : p false 2 5) (_x31 : p true 1 5) (_x20 : p false 4 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c5094 h t _x11 _x4 _x2 _x18 _x20 _x6 _x3 _x14 _x7 _x12)
  have h3 : ¬ p true 5 6 := fun t => c345 h h1 h0 _x36 t _x31 _x29
  have h4 : ¬ p false 1 5 := fun t => c822 h t h2 _x18 _x20 _x13 _x14
  have h5 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h3)
  have h6 : p false 1 4 := Classical.byContradiction (fun t => c878 h _x2 _x3 _x4 _x6 _x7 t h4 _x11)
  exact c824 h h6 h2 _x18 h5 _x14 _x13
theorem c9501 (_x42 : p true 5 6) (_x34 : ¬ p true 2 4) (_x33 : ¬ p true 2 3) (_x36 : p true 2 6) (_x38 : ¬ p true 3 5) (_x28 : p true 1 2) (_x23 : p true 0 2) (_x25 : p true 0 4) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h1 : ¬ p true 3 6 := fun t => c343 h _x26 _x23 _x36 t _x29 h0
  have h2 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h3 : ¬ p true 0 3 := fun t => c345 h t _x23 _x36 _x42 h0 _x29
  have h4 : ¬ p true 1 4 := fun t => c469 h _x26 _x25 t _x28 _x36 _x42
  exact c1642 h h3 _x33 _x38 h1 h4 _x34 _x40 h2
theorem c9502 (_x9 : p false 1 4) (_x21 : p false 5 6) (_x5 : ¬ p false 0 5) (_x13 : p false 2 4) (_x11 : ¬ p false 1 6) (_x12 : p false 2 3) (_x6 : ¬ p false 0 6) (_x4 : ¬ p false 0 4) (_x18 : p false 3 6) (_x7 : ¬ p false 1 2) (_x2 : ¬ p false 0 2) (_x14 : p false 2 5) (_x20 : p false 4 6) : False := by
  have h0 : ¬ p false 1 5 := fun t => c848 h t _x9 _x20 _x18 _x12 _x14
  have h1 : ¬ p false 1 3 := fun t => c824 h _x9 t _x18 _x21 _x14 _x13
  exact c869 h _x2 _x4 _x5 _x6 _x7 h1 h0 _x11
theorem c9503 (_x21 : p false 5 6) (_x5 : ¬ p false 0 5) (_x20 : p false 4 6) (_x13 : p false 2 4) (_x11 : ¬ p false 1 6) (_x12 : p false 2 3) (_x6 : ¬ p false 0 6) (_x4 : ¬ p false 0 4) (_x18 : p false 3 6) (_x7 : ¬ p false 1 2) (_x2 : ¬ p false 0 2) (_x14 : p false 2 5) : False := by
  have h0 : ¬ p false 1 4 := fun t => c9502 h t _x21 _x5 _x13 _x11 _x12 _x6 _x4 _x18 _x7 _x2 _x14 _x20
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c870 h _x2 _x4 _x5 _x6 _x7 t h0 _x11)
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c868 h _x2 _x4 _x5 _x6 _x7 h0 t _x11)
  exact c822 h h2 h1 _x18 _x20 _x13 _x14
theorem c9504 (_x11 : ¬ p false 1 6) (_x7 : ¬ p false 1 2) (_x2 : ¬ p false 0 2) (_x1 : ¬ p false 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 2 6 := fun t => c9490 h t _x7 _x2 _x1 _x40 _x26 _x29
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c15 h h0 t)
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h3 : ¬ p false 0 6 := fun t => c9499 h t _x7 _x2 _x1 _x40 _x26 _x29
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c6 h h3 t)
  have h5 : ¬ p true 2 3 := fun t => c373 h h4 _x26 h2 _x29 t h1
  have h6 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h5)
  have h7 : ¬ p false 0 4 := fun t => c9494 h t _x7 _x2 _x1 _x40 _x26 _x29
  have h8 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h9 : ¬ p true 3 6 := fun t => c343 h _x26 h8 h1 t _x29 h2
  have h10 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h9)
  have h11 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h12 : ¬ p true 3 5 := fun t => c9461 h h11 t h8 _x1 _x40 _x26 _x29
  have h13 : p true 0 4 := Classical.byContradiction (fun t => c9458 h t _x1 _x40 _x26 _x29)
  have h14 : p false 2 5 := Classical.byContradiction (fun t => c9374 h t _x1 _x40 _x26 _x29)
  have h15 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h16 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h15)
  have h17 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h18 : ¬ p true 2 4 := fun t => c481 h _x26 h13 t h1 h17 h2
  have h19 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h18)
  have h20 : p false 0 3 := Classical.byContradiction (fun t => c9500 h t h19 _x11 h6 h3 h7 h10 h1 _x7 _x2 h14 h2 h16 _x29)
  have h21 : ¬ p false 0 5 := fun t => c702 h t h20 h10 h16 h19 h14
  have h22 : ¬ p true 5 6 := fun t => c9501 h t h18 h5 h1 h12 h11 h8 h13 _x40 _x26 _x29
  have h23 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h22)
  exact c9503 h h23 h21 h16 h19 _x11 h6 h3 h7 h10 _x7 _x2 h14
theorem c9505 (_x7 : ¬ p false 1 2) (_x2 : ¬ p false 0 2) (_x1 : ¬ p false 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 5 := Classical.byContradiction (fun t => c9465 h t _x2 _x1 _x40 _x26 _x29)
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c9458 h t _x1 _x40 _x26 _x29)
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c9374 h t _x1 _x40 _x26 _x29)
  have h4 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h6 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h6)
  have h8 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h9 : ¬ p false 2 6 := fun t => c9490 h t _x7 _x2 _x1 _x40 _x26 _x29
  have h10 : p true 2 6 := Classical.byContradiction (fun t => c15 h h9 t)
  have h11 : ¬ p true 3 6 := fun t => c343 h _x26 h1 h10 t _x29 h4
  have h12 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h11)
  have h13 : ¬ p false 0 4 := fun t => c9494 h t _x7 _x2 _x1 _x40 _x26 _x29
  have h14 : ¬ p false 0 6 := fun t => c9499 h t _x7 _x2 _x1 _x40 _x26 _x29
  have h15 : p true 0 6 := Classical.byContradiction (fun t => c6 h h14 t)
  have h16 : ¬ p true 2 3 := fun t => c373 h h15 _x26 h4 _x29 t h10
  have h17 : ¬ p true 3 4 := fun t => c259 h h15 h2 t _x29 h8 h10
  have h18 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h16)
  have h19 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h17)
  have h20 : p false 1 6 := Classical.byContradiction (fun t => c9504 h t _x7 _x2 _x1 _x40 _x26 _x29)
  have h21 : ¬ p false 1 5 := fun t => c9157 h h12 h19 h14 _x1 h0 h3 h9 h20 t h7
  have h22 : ¬ p false 1 4 := fun t => c842 h h20 t h5 h3 h18 h12
  have h23 : ¬ p false 1 3 := fun t => c794 h h20 t h18 h3 h5 h7
  have h24 : p true 1 4 := Classical.byContradiction (fun t => c9 h h22 t)
  have h25 : p false 0 5 := Classical.byContradiction (fun t => c871 h _x2 h13 t h14 _x7 h23 h22 h21)
  have h26 : p false 0 3 := Classical.byContradiction (fun t => c881 h _x2 t h13 h14 _x7 h23 h22 h21)
  have h27 : ¬ p true 2 4 := fun t => c493 h h15 _x26 h4 h24 t h10
  have h28 : ¬ p false 2 4 := fun t => c702 h h25 h26 h12 h7 t h3
  exact c13 h h28 h27
theorem c9506 (_x4 : p false 0 4) (_x6 : p false 0 6) (_x15 : p false 2 6) (_x7 : p false 1 2) (_x17 : p false 3 5) (_x2 : ¬ p false 0 2) (_x14 : p false 2 5) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h3 : ¬ p false 3 6 := fun t => c9418 h _x15 _x7 t _x17 _x2 _x4 _x14 _x40 _x26 _x29
  have h4 : ¬ p false 1 6 := fun t => c484 h _x6 _x4 h2 _x14 _x7 t
  have h5 : ¬ p false 2 3 := fun t => c724 h _x6 _x4 h2 _x17 t _x15
  have h6 : p true 3 6 := Classical.byContradiction (fun t => c18 h h3 t)
  have h7 : p true 1 6 := Classical.byContradiction (fun t => c11 h h4 t)
  have h8 : p true 2 3 := Classical.byContradiction (fun t => c12 h h5 t)
  exact c329 h _x26 h0 h8 h6 h7 h1
theorem c9507 (_x11 : ¬ p false 1 6) (_x33 : p true 2 3) (_x6 : p false 0 6) (_x15 : p false 2 6) (_x2 : ¬ p false 0 2) (_x1 : ¬ p false 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c9465 h t _x2 _x1 _x40 _x26 _x29)
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c9458 h t _x1 _x40 _x26 _x29)
  have h3 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h4 : ¬ p true 2 4 := fun t => c137 h _x26 h2 t _x33 _x29 h3
  have h5 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h4)
  have h6 : ¬ p false 0 3 := fun t => c694 h _x6 t h1 h0 h5 _x15
  have h7 : p false 2 5 := Classical.byContradiction (fun t => c9374 h t _x1 _x40 _x26 _x29)
  have h8 : p false 1 2 := Classical.byContradiction (fun t => c9505 h t _x2 _x1 _x40 _x26 _x29)
  have h9 : ¬ p false 0 4 := fun t => c9506 h t _x6 _x15 h8 h1 _x2 h7 _x40 _x26 _x29
  have h10 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h11 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h10)
  have h12 : ¬ p false 1 3 := fun t => c784 h t h8 _x15 h11 h0 h1
  have h13 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h14 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h15 : ¬ p true 3 6 := fun t => c329 h _x26 h13 _x33 t h14 h3
  have h16 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h15)
  have h17 : ¬ p false 1 4 := fun t => c768 h t h8 h7 h1 h16 h11
  have h18 : ¬ p false 1 5 := fun t => c9204 h _x15 h16 _x33 h8 t _x6 _x1 _x40 _x26 _x29
  have h19 : p true 1 4 := Classical.byContradiction (fun t => c9 h h17 t)
  have h20 : p false 0 5 := Classical.byContradiction (fun t => c882 h _x2 h6 h9 t h12 h17 h18 _x11)
  have h21 : ¬ p true 3 4 := fun t => c87 h _x26 h13 _x33 t h19 h3
  have h22 : ¬ p false 3 4 := fun t => c732 h _x6 h20 h7 h5 t h16
  exact c16 h h22 h21
theorem c9508 (_x33 : p true 2 3) (_x6 : p false 0 6) (_x15 : p false 2 6) (_x2 : ¬ p false 0 2) (_x1 : ¬ p false 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 5 := Classical.byContradiction (fun t => c9374 h t _x1 _x40 _x26 _x29)
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c9465 h t _x2 _x1 _x40 _x26 _x29)
  have h2 : p false 1 2 := Classical.byContradiction (fun t => c9505 h t _x2 _x1 _x40 _x26 _x29)
  have h3 : ¬ p false 0 4 := fun t => c9506 h t _x6 _x15 h2 h1 _x2 h0 _x40 _x26 _x29
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h5 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h5)
  have h7 : ¬ p false 1 3 := fun t => c784 h t h2 _x15 h6 h4 h1
  have h8 : p true 0 4 := Classical.byContradiction (fun t => c9458 h t _x1 _x40 _x26 _x29)
  have h9 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h10 : ¬ p true 2 4 := fun t => c137 h _x26 h8 t _x33 _x29 h9
  have h11 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h10)
  have h12 : p false 1 6 := Classical.byContradiction (fun t => c9507 h t _x33 _x6 _x15 _x2 _x1 _x40 _x26 _x29)
  have h13 : ¬ p false 2 3 := fun t => c746 h h12 h2 t h1 h4 h6
  have h14 : ¬ p false 3 4 := fun t => c766 h h12 h2 h0 h1 t h6
  have h15 : ¬ p false 3 6 := fun t => c758 h h12 h2 h11 h4 h1 t
  have h16 : ¬ p false 0 5 := fun t => c500 h _x6 t h4 h11 h2 h12
  exact c985 h _x1 _x2 h3 h16 h7 h13 h14 h15
theorem c9509 (_x18 : p false 3 6) (_x5 : ¬ p false 0 5) (_x3 : ¬ p false 0 3) (_x12 : p false 2 3) (_x4 : ¬ p false 0 4) (_x8 : ¬ p false 1 3) (_x7 : p false 1 2) (_x17 : p false 3 5) (_x2 : ¬ p false 0 2) (_x14 : p false 2 5) (_x19 : p false 4 5) (_x20 : p false 4 6) : False := by
  have h0 : ¬ p false 1 6 := fun t => c746 h t _x7 _x12 _x17 _x19 _x20
  have h1 : ¬ p false 1 4 := fun t => c768 h t _x7 _x14 _x17 _x18 _x20
  have h2 : ¬ p false 1 5 := fun t => c750 h t _x7 _x12 _x18 _x20 _x19
  exact c882 h _x2 _x3 _x4 _x5 _x8 h1 h2 h0
theorem c9510 (_x6 : p false 0 6) (_x36 : ¬ p true 2 6) (_x2 : ¬ p false 0 2) (_x1 : ¬ p false 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h1 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h1)
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c9465 h t _x2 _x1 _x40 _x26 _x29)
  have h4 : p false 1 2 := Classical.byContradiction (fun t => c9505 h t _x2 _x1 _x40 _x26 _x29)
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h6 : ¬ p false 1 3 := fun t => c784 h t h4 h5 h2 h0 h3
  have h7 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h8 : p true 0 4 := Classical.byContradiction (fun t => c9458 h t _x1 _x40 _x26 _x29)
  have h9 : p false 2 5 := Classical.byContradiction (fun t => c9374 h t _x1 _x40 _x26 _x29)
  have h10 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h11 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h12 : ¬ p false 0 4 := fun t => c9506 h t _x6 h5 h4 h3 _x2 h9 _x40 _x26 _x29
  have h13 : ¬ p true 2 3 := fun t => c9508 h t _x6 h5 _x2 _x1 _x40 _x26 _x29
  have h14 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h13)
  have h15 : ¬ p false 1 6 := fun t => c746 h t h4 h14 h3 h0 h2
  have h16 : ¬ p false 0 3 := fun t => c674 h _x6 t h14 h9 h0 h2
  have h17 : ¬ p false 0 5 := fun t => c9475 h t _x6 h14 h5 h3 h7 _x40 _x26 _x29
  have h18 : p true 1 6 := Classical.byContradiction (fun t => c11 h h15 t)
  have h19 : p true 0 3 := Classical.byContradiction (fun t => c3 h h16 t)
  have h20 : ¬ p false 3 6 := fun t => c9509 h t h17 h16 h14 h12 h6 h4 h3 _x2 h9 h0 h2
  have h21 : p true 3 6 := Classical.byContradiction (fun t => c18 h h20 t)
  have h22 : ¬ p true 2 5 := fun t => c333 h h19 h7 t h11 h18 h21
  have h23 : ¬ p true 3 4 := fun t => c601 h _x26 h8 t h21 h18 h11
  have h24 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h23)
  have h25 : ¬ p false 1 5 := fun t => c782 h t h4 h5 h2 h24 h3
  have h26 : p false 1 4 := Classical.byContradiction (fun t => c882 h _x2 h16 h12 h17 h6 t h25 h15)
  have h27 : ¬ p false 5 6 := fun t => c748 h h26 h4 h14 h3 t h2
  have h28 : p true 5 6 := Classical.byContradiction (fun t => c21 h h27 t)
  have h29 : ¬ p true 1 4 := fun t => c589 h _x26 h8 t _x29 h21 h28
  exact c5638 h h11 _x40 h21 h22 h1 h28 h29 h8 _x36 h10 h19 h7
theorem c9511 (_x11 : p false 1 6) (_x18 : ¬ p false 3 6) (_x4 : p false 0 4) (_x6 : ¬ p false 0 6) (_x8 : ¬ p false 1 3) (_x7 : p false 1 2) (_x17 : p false 3 5) (_x2 : ¬ p false 0 2) (_x14 : p false 2 5) (_x1 : ¬ p false 0 1) (_x19 : p false 4 5) (_x20 : p false 4 6) : False := by
  have h0 : ¬ p false 2 3 := fun t => c746 h _x11 _x7 t _x17 _x19 _x20
  have h1 : ¬ p false 0 5 := fun t => c486 h t _x4 _x20 _x11 _x7 _x14
  have h2 : ¬ p false 3 4 := fun t => c766 h _x11 _x7 _x14 _x17 t _x20
  exact c975 h _x1 _x2 h1 _x6 _x8 h0 h2 _x18
theorem c9512 (_x4 : p false 0 4) (_x36 : ¬ p true 2 6) (_x2 : ¬ p false 0 2) (_x1 : ¬ p false 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 0 6 := fun t => c9510 h t _x36 _x2 _x1 _x40 _x26 _x29
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c6 h h0 t)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h3 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h3)
  have h5 : p false 3 5 := Classical.byContradiction (fun t => c9465 h t _x2 _x1 _x40 _x26 _x29)
  have h6 : p false 1 2 := Classical.byContradiction (fun t => c9505 h t _x2 _x1 _x40 _x26 _x29)
  have h7 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h8 : ¬ p false 1 3 := fun t => c784 h t h6 h7 h4 h2 h5
  have h9 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h10 : p true 0 4 := Classical.byContradiction (fun t => c9458 h t _x1 _x40 _x26 _x29)
  have h11 : p false 2 5 := Classical.byContradiction (fun t => c9374 h t _x1 _x40 _x26 _x29)
  have h12 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h13 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h14 : ¬ p false 0 3 := fun t => c692 h _x4 t h5 h11 h7 h4
  have h15 : ¬ p false 3 6 := fun t => c9418 h h7 h6 t h5 _x2 _x4 h11 _x40 _x26 _x29
  have h16 : p true 0 3 := Classical.byContradiction (fun t => c3 h h14 t)
  have h17 : p true 3 6 := Classical.byContradiction (fun t => c18 h h15 t)
  have h18 : ¬ p true 2 5 := fun t => c331 h h1 h9 t h13 _x29 h17
  have h19 : ¬ p false 1 6 := fun t => c9511 h t h15 _x4 h0 h8 h6 h5 _x2 h11 _x1 h2 h4
  have h20 : p true 1 6 := Classical.byContradiction (fun t => c11 h h19 t)
  have h21 : ¬ p true 2 3 := fun t => c329 h _x26 h9 t h17 h20 h13
  have h22 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h21)
  have h23 : ¬ p false 0 5 := fun t => c726 h t _x4 h4 h7 h22 h5
  have h24 : ¬ p false 5 6 := fun t => c9424 h t h19 h8 h6 h23 h0 h14 h22 h17 h5 _x2 h13 h4 _x26
  have h25 : p true 5 6 := Classical.byContradiction (fun t => c21 h h24 t)
  have h26 : ¬ p true 1 4 := fun t => c589 h _x26 h10 t _x29 h17 h25
  exact c5638 h h13 _x40 h17 h18 h3 h25 h26 h10 _x36 h12 h16 h9
theorem c9513 (_x11 : ¬ p false 1 6) (_x13 : p false 2 4) (_x33 : p true 2 3) (_x4 : ¬ p false 0 4) (_x6 : ¬ p false 0 6) (_x8 : ¬ p false 1 3) (_x7 : p false 1 2) (_x17 : p false 3 5) (_x2 : ¬ p false 0 2) (_x14 : p false 2 5) (_x31 : p true 1 5) (_x20 : p false 4 6) (_x26 : p true 0 5) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h1 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h2 : ¬ p true 3 6 := fun t => c329 h _x26 h0 _x33 t h1 _x31
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h2)
  have h4 : ¬ p false 1 4 := fun t => c768 h t _x7 _x14 _x17 h3 _x20
  have h5 : ¬ p false 1 5 := fun t => c762 h t _x7 _x13 _x20 h3 _x17
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c867 h _x2 _x4 t _x6 _x8 h4 h5 _x11)
  have h7 : p false 0 3 := Classical.byContradiction (fun t => c877 h _x2 t _x4 _x6 _x8 h4 h5 _x11)
  exact c702 h h6 h7 h3 _x20 _x13 _x14
theorem c9514 (_x33 : p true 2 3) (_x36 : ¬ p true 2 6) (_x2 : ¬ p false 0 2) (_x1 : ¬ p false 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 0 4 := fun t => c9512 h t _x36 _x2 _x1 _x40 _x26 _x29
  have h1 : ¬ p false 0 6 := fun t => c9510 h t _x36 _x2 _x1 _x40 _x26 _x29
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h3 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h3)
  have h5 : p false 3 5 := Classical.byContradiction (fun t => c9465 h t _x2 _x1 _x40 _x26 _x29)
  have h6 : p false 1 2 := Classical.byContradiction (fun t => c9505 h t _x2 _x1 _x40 _x26 _x29)
  have h7 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h8 : ¬ p false 1 3 := fun t => c784 h t h6 h7 h4 h2 h5
  have h9 : p true 0 4 := Classical.byContradiction (fun t => c9458 h t _x1 _x40 _x26 _x29)
  have h10 : p false 2 5 := Classical.byContradiction (fun t => c9374 h t _x1 _x40 _x26 _x29)
  have h11 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h12 : ¬ p true 2 4 := fun t => c137 h _x26 h9 t _x33 _x29 h11
  have h13 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h12)
  have h14 : p false 1 6 := Classical.byContradiction (fun t => c9513 h t h13 _x33 h0 h1 h8 h6 h5 _x2 h10 h11 h4 _x26)
  have h15 : ¬ p false 2 3 := fun t => c746 h h14 h6 t h5 h2 h4
  have h16 : ¬ p false 3 4 := fun t => c766 h h14 h6 h10 h5 t h4
  have h17 : ¬ p false 3 6 := fun t => c758 h h14 h6 h13 h2 h5 t
  exact c980 h _x1 _x2 h0 h1 h8 h15 h16 h17
theorem c9515 (_x18 : p false 3 6) (_x12 : p false 2 3) (_x4 : ¬ p false 0 4) (_x6 : ¬ p false 0 6) (_x15 : p false 2 6) (_x7 : p false 1 2) (_x17 : p false 3 5) (_x2 : ¬ p false 0 2) (_x14 : p false 2 5) (_x19 : p false 4 5) (_x20 : p false 4 6) : False := by
  have h0 : ¬ p false 1 6 := fun t => c746 h t _x7 _x12 _x17 _x19 _x20
  have h1 : ¬ p false 1 3 := fun t => c784 h t _x7 _x15 _x20 _x19 _x17
  have h2 : ¬ p false 1 4 := fun t => c768 h t _x7 _x14 _x17 _x18 _x20
  have h3 : ¬ p false 1 5 := fun t => c750 h t _x7 _x12 _x18 _x20 _x19
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c867 h _x2 _x4 t _x6 h1 h2 h3 h0)
  have h5 : p false 0 3 := Classical.byContradiction (fun t => c877 h _x2 t _x4 _x6 h1 h2 h3 h0)
  exact c678 h h4 h5 _x12 _x15 _x20 _x19
theorem c9516 (_x42 : p true 5 6) (_x37 : ¬ p true 3 4) (_x39 : p true 3 6) (_x35 : ¬ p true 2 5) (_x33 : ¬ p true 2 3) (_x36 : ¬ p true 2 6) (_x23 : p true 0 2) (_x25 : p true 0 4) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h1 : ¬ p true 1 4 := fun t => c589 h _x26 _x25 t _x29 _x39 _x42
  have h2 : ¬ p true 1 2 := fun t => c313 h _x26 _x23 t _x29 _x39 _x42
  exact c1487 h h2 _x33 _x35 _x36 h1 _x37 _x40 h0
theorem c9517 (_x36 : ¬ p true 2 6) (_x2 : ¬ p false 0 2) (_x1 : ¬ p false 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c9505 h t _x2 _x1 _x40 _x26 _x29)
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c9465 h t _x2 _x1 _x40 _x26 _x29)
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h3 : p true 0 4 := Classical.byContradiction (fun t => c9458 h t _x1 _x40 _x26 _x29)
  have h4 : p false 2 5 := Classical.byContradiction (fun t => c9374 h t _x1 _x40 _x26 _x29)
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h6 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h7 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h8 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h9 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h8)
  have h10 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h11 : ¬ p false 1 3 := fun t => c784 h t h0 h10 h9 h7 h1
  have h12 : ¬ p false 0 6 := fun t => c9510 h t _x36 _x2 _x1 _x40 _x26 _x29
  have h13 : ¬ p false 0 4 := fun t => c9512 h t _x36 _x2 _x1 _x40 _x26 _x29
  have h14 : ¬ p true 2 3 := fun t => c9514 h t _x36 _x2 _x1 _x40 _x26 _x29
  have h15 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h14)
  have h16 : ¬ p false 1 6 := fun t => c746 h t h0 h15 h1 h7 h9
  have h17 : p true 1 6 := Classical.byContradiction (fun t => c11 h h16 t)
  have h18 : ¬ p true 2 5 := fun t => c9366 h h17 h3 h12 t h5 _x40 _x26 _x29
  have h19 : ¬ p false 3 6 := fun t => c9515 h t h15 h13 h12 h10 h0 h1 _x2 h4 h7 h9
  have h20 : p true 3 6 := Classical.byContradiction (fun t => c18 h h19 t)
  have h21 : ¬ p true 3 4 := fun t => c601 h _x26 h3 t h20 h17 h6
  have h22 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h21)
  have h23 : ¬ p false 1 5 := fun t => c782 h t h0 h10 h9 h22 h1
  have h24 : ¬ p true 5 6 := fun t => c9516 h t h21 h20 h18 h14 _x36 h2 h3 _x40 _x26 _x29
  have h25 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h24)
  have h26 : ¬ p false 1 4 := fun t => c748 h t h0 h15 h1 h25 h9
  have h27 : p false 0 5 := Classical.byContradiction (fun t => c867 h _x2 h13 t h12 h11 h26 h23 h16)
  have h28 : p false 0 3 := Classical.byContradiction (fun t => c877 h _x2 t h13 h12 h11 h26 h23 h16)
  exact c678 h h27 h28 h15 h10 h9 h7
theorem c9518 (_x33 : p true 2 3) (_x6 : p false 0 6) (_x2 : ¬ p false 0 2) (_x1 : ¬ p false 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 5 := Classical.byContradiction (fun t => c9465 h t _x2 _x1 _x40 _x26 _x29)
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c9517 h t _x2 _x1 _x40 _x26 _x29)
  have h4 : ¬ p true 3 6 := fun t => c343 h _x26 h1 h3 t _x29 h2
  have h5 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h4)
  have h6 : ¬ p false 0 4 := fun t => c9491 h _x6 t h5 h0 _x1 _x40 _x26 _x29
  have h7 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h8 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h7)
  have h9 : p false 2 5 := Classical.byContradiction (fun t => c9374 h t _x1 _x40 _x26 _x29)
  have h10 : p false 1 2 := Classical.byContradiction (fun t => c9505 h t _x2 _x1 _x40 _x26 _x29)
  have h11 : ¬ p false 1 4 := fun t => c768 h t h10 h9 h0 h5 h8
  have h12 : p true 1 4 := Classical.byContradiction (fun t => c9 h h11 t)
  have h13 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h14 : ¬ p false 1 3 := fun t => c772 h t h10 h9 h13 h8 h5
  have h15 : p true 0 4 := Classical.byContradiction (fun t => c9458 h t _x1 _x40 _x26 _x29)
  have h16 : ¬ p true 2 4 := fun t => c137 h _x26 h15 t _x33 _x29 h2
  have h17 : ¬ p true 3 4 := fun t => c87 h _x26 h1 _x33 t h12 h2
  have h18 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h16)
  have h19 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h17)
  have h20 : ¬ p false 0 3 := fun t => c690 h _x6 t h0 h9 h18 h8
  have h21 : ¬ p false 1 5 := fun t => c762 h t h10 h18 h8 h5 h0
  have h22 : ¬ p false 1 6 := fun t => c758 h t h10 h18 h13 h0 h5
  have h23 : ¬ p false 0 5 := fun t => c732 h _x6 t h9 h18 h19 h5
  exact c882 h _x2 h20 h6 h23 h14 h11 h21 h22
theorem c9519 (_x6 : p false 0 6) (_x2 : ¬ p false 0 2) (_x1 : ¬ p false 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 5 := Classical.byContradiction (fun t => c9374 h t _x1 _x40 _x26 _x29)
  have h1 : p false 1 2 := Classical.byContradiction (fun t => c9505 h t _x2 _x1 _x40 _x26 _x29)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h3 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h3)
  have h5 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h6 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h7 : p true 2 6 := Classical.byContradiction (fun t => c9517 h t _x2 _x1 _x40 _x26 _x29)
  have h8 : ¬ p true 3 6 := fun t => c343 h _x26 h5 h7 t _x29 h6
  have h9 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h8)
  have h10 : ¬ p false 1 3 := fun t => c772 h t h1 h0 h2 h4 h9
  have h11 : p false 3 5 := Classical.byContradiction (fun t => c9465 h t _x2 _x1 _x40 _x26 _x29)
  have h12 : p true 0 4 := Classical.byContradiction (fun t => c9458 h t _x1 _x40 _x26 _x29)
  have h13 : ¬ p false 0 4 := fun t => c9491 h _x6 t h9 h11 _x1 _x40 _x26 _x29
  have h14 : ¬ p true 2 3 := fun t => c9518 h t _x6 _x2 _x1 _x40 _x26 _x29
  have h15 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h14)
  have h16 : ¬ p false 1 6 := fun t => c746 h t h1 h15 h11 h2 h4
  have h17 : ¬ p false 0 3 := fun t => c674 h _x6 t h15 h0 h2 h4
  have h18 : p false 0 5 := Classical.byContradiction (fun t => c9509 h h9 t h17 h15 h13 h10 h1 h11 _x2 h0 h2 h4)
  have h19 : p true 1 6 := Classical.byContradiction (fun t => c11 h h16 t)
  have h20 : ¬ p false 3 4 := fun t => c730 h _x6 h18 h0 h15 t h4
  have h21 : ¬ p true 3 4 := fun t => c219 h h12 h5 h7 h19 _x29 t
  exact c16 h h20 h21
theorem c9520 (_x4 : p false 0 4) (_x16 : p false 3 4) (_x13 : p false 2 4) (_x12 : p false 2 3) (_x6 : ¬ p false 0 6) (_x21 : p false 5 6) (_x18 : p false 3 6) (_x7 : p false 1 2) (_x14 : p false 2 5) (_x19 : p false 4 5) (_x20 : p false 4 6) : False := by
  have h0 : ¬ p false 0 3 := fun t => c704 h _x4 t _x18 _x21 _x14 _x13
  have h1 : ¬ p false 0 5 := fun t => c728 h t _x4 _x20 _x18 _x12 _x14
  exact c8382 h _x7 _x19 _x16 h1 _x6 _x13 _x21 _x18 h0 _x12 _x4
theorem c9521 (_x2 : ¬ p false 0 2) (_x1 : ¬ p false 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c9458 h t _x1 _x40 _x26 _x29)
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c9374 h t _x1 _x40 _x26 _x29)
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h4 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h4)
  have h6 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h7 : p false 3 5 := Classical.byContradiction (fun t => c9465 h t _x2 _x1 _x40 _x26 _x29)
  have h8 : p false 1 2 := Classical.byContradiction (fun t => c9505 h t _x2 _x1 _x40 _x26 _x29)
  have h9 : p true 2 6 := Classical.byContradiction (fun t => c9517 h t _x2 _x1 _x40 _x26 _x29)
  have h10 : ¬ p true 3 6 := fun t => c343 h _x26 h6 h9 t _x29 h2
  have h11 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h10)
  have h12 : ¬ p false 1 4 := fun t => c768 h t h8 h1 h7 h11 h5
  have h13 : ¬ p false 1 3 := fun t => c772 h t h8 h1 h3 h5 h11
  have h14 : p true 1 4 := Classical.byContradiction (fun t => c9 h h12 t)
  have h15 : ¬ p true 5 6 := fun t => c465 h h0 h6 h9 t h2 h14
  have h16 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h15)
  have h17 : ¬ p false 0 6 := fun t => c9519 h t _x2 _x1 _x40 _x26 _x29
  have h18 : p true 0 6 := Classical.byContradiction (fun t => c6 h h17 t)
  have h19 : ¬ p true 2 3 := fun t => c373 h h18 _x26 h2 _x29 t h9
  have h20 : ¬ p true 2 4 := fun t => c493 h h18 _x26 h2 h14 t h9
  have h21 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h19)
  have h22 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h20)
  have h23 : ¬ p false 1 6 := fun t => c746 h t h8 h21 h7 h3 h5
  have h24 : ¬ p false 1 5 := fun t => c750 h t h8 h21 h11 h5 h3
  have h25 : p true 1 6 := Classical.byContradiction (fun t => c11 h h23 t)
  have h26 : ¬ p true 3 4 := fun t => c219 h h0 h6 h9 h25 _x29 t
  have h27 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h26)
  have h28 : ¬ p false 0 4 := fun t => c9520 h t h27 h22 h21 h17 h16 h11 h8 h1 h3 h5
  have h29 : p false 0 5 := Classical.byContradiction (fun t => c867 h _x2 h28 t h17 h13 h12 h24 h23)
  have h30 : p false 0 3 := Classical.byContradiction (fun t => c877 h _x2 t h28 h17 h13 h12 h24 h23)
  exact c702 h h29 h30 h11 h5 h22 h1
theorem c9524 (_x33 : p true 2 3) (_x6 : p false 0 6) (_x7 : ¬ p false 1 2) (_x1 : ¬ p false 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c9521 h t _x1 _x40 _x26 _x29)
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c9458 h t _x1 _x40 _x26 _x29)
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c9374 h t _x1 _x40 _x26 _x29)
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h5 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h7 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h8 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h7)
  have h9 : ¬ p true 3 4 := fun t => c141 h _x26 h2 t _x33 h0 h5
  have h10 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h9)
  have h11 : ¬ p false 3 5 := fun t => c646 h _x6 h1 h3 t h10 h8
  have h12 : ¬ p false 3 6 := fun t => c650 h _x6 h1 h3 h6 h10 t
  have h13 : p true 3 5 := Classical.byContradiction (fun t => c17 h h11 t)
  have h14 : p false 1 4 := Classical.byContradiction (fun t => c7932 h h0 _x29 t h11)
  have h15 : p true 3 6 := Classical.byContradiction (fun t => c18 h h12 t)
  have h16 : ¬ p false 1 5 := fun t => c450 h _x6 h1 h3 t h14 h8
  have h17 : ¬ p false 1 6 := fun t => c454 h _x6 h1 h3 h6 h14 t
  have h18 : ¬ p true 2 6 := fun t => c271 h _x26 h4 h0 t h15 h13
  have h19 : ¬ p true 5 6 := fun t => c265 h _x26 h4 h0 _x33 h15 t
  have h20 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h18)
  have h21 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h19)
  have h22 : ¬ p false 0 3 := fun t => c686 h _x6 t h10 h6 h3 h20
  have h23 : ¬ p false 2 3 := fun t => c622 h _x6 h1 t h10 h6 h21
  exact c1224 h _x1 _x7 h16 h17 h22 h23 h11 h12
theorem c9525 (_x37 : p true 3 4) (_x32 : p true 1 6) (_x23 : ¬ p true 0 2) (_x38 : p true 3 5) (_x33 : ¬ p true 2 3) (_x28 : p true 1 2) (_x25 : p true 0 4) (_x31 : p true 1 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 2 4 := fun t => c135 h _x26 _x25 t _x28 _x29 _x38
  have h1 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h2 : ¬ p true 2 5 := fun t => c139 h _x26 _x25 _x37 _x29 _x28 t
  have h3 : ¬ p true 3 6 := fun t => c601 h _x26 _x25 _x37 t _x32 _x31
  have h4 : ¬ p true 0 6 := fun t => c599 h t _x25 _x37 _x38 _x31 _x32
  have h5 : ¬ p true 5 6 := fun t => c597 h _x26 _x25 _x37 _x29 _x32 t
  exact c1593 h _x23 _x33 h0 h2 h4 h3 h1 h5
theorem c9526 (_x6 : p false 0 6) (_x7 : ¬ p false 1 2) (_x1 : ¬ p false 0 1) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c9521 h t _x1 _x40 _x26 _x29)
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c9458 h t _x1 _x40 _x26 _x29)
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c9374 h t _x1 _x40 _x26 _x29)
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h5 : p true 1 5 := Classical.byContradiction (fun t => c9167 h t _x40 _x26 _x29)
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h7 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h8 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h7)
  have h9 : ¬ p true 2 3 := fun t => c9524 h t _x6 _x7 _x1 _x40 _x26 _x29
  have h10 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h9)
  have h11 : ¬ p false 3 5 := fun t => c626 h _x6 h1 h10 t h6 h8
  have h12 : p true 3 5 := Classical.byContradiction (fun t => c17 h h11 t)
  have h13 : p false 1 4 := Classical.byContradiction (fun t => c7932 h h0 _x29 t h11)
  have h14 : ¬ p true 0 2 := fun t => c9461 h h0 h12 t _x1 _x40 _x26 _x29
  have h15 : ¬ p false 1 6 := fun t => c454 h _x6 h1 h3 h6 h13 t
  have h16 : p true 1 6 := Classical.byContradiction (fun t => c11 h h15 t)
  have h17 : ¬ p true 3 4 := fun t => c9525 h t h16 h14 h12 h9 h0 h2 h5 _x26 _x29
  have h18 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h17)
  have h19 : ¬ p false 3 6 := fun t => c650 h _x6 h1 h3 h6 h18 t
  have h20 : p true 3 6 := Classical.byContradiction (fun t => c18 h h19 t)
  have h21 : ¬ p true 2 5 := fun t => c9379 h h20 h0 _x6 h16 t h3 h4 h6 h8 _x26
  have h22 : ¬ p true 1 4 := fun t => c593 h _x26 h2 t h16 h20 h12
  have h23 : p true 2 6 := Classical.byContradiction (fun t => c1492 h h14 h9 h21 t h22 h17 _x40 h7)
  exact c271 h _x26 h4 h0 h23 h20 h12
end A5.SevenCert
