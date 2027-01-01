import A5Seven028
namespace A5.SevenCert
variable {p : Coloring} (h : Bad p)
include h
theorem c6413 (_x41 : p true 4 6) (_x25 : p true 0 4) (_x40 : ¬ p true 4 5) (_x31 : p true 1 5) (_x37 : ¬ p true 3 4) (_x35 : ¬ p true 2 5) (_x9 : p false 1 4) (_x33 : ¬ p true 2 3) (_x22 : p true 0 1) (_x12 : p false 2 3) (_x38 : p true 3 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h2 : ¬ p true 5 6 := fun t => c509 h _x25 _x22 _x29 _x38 t _x41
  have h3 : ¬ p true 3 6 := fun t => c529 h _x25 _x22 _x31 _x38 t _x41
  have h4 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h2)
  have h5 : ¬ p false 1 6 := fun t => c834 h t _x9 h0 _x12 h1 h4
  have h6 : p true 1 6 := Classical.byContradiction (fun t => c11 h h5 t)
  have h7 : ¬ p true 0 3 := fun t => c573 h _x25 t _x38 _x31 h6 _x41
  have h8 : ¬ p true 0 5 := fun t => c607 h t _x25 _x41 h6 _x29 _x38
  exact c1693 h h7 _x33 _x37 h3 h8 _x35 _x40 h2
theorem c6414 (_x40 : ¬ p true 4 5) (_x36 : p true 2 6) (_x30 : ¬ p true 1 4) (_x3 : p false 0 3) (_x22 : p true 0 1) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h0)
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h4 : ¬ p true 2 5 := fun t => c279 h h2 _x22 _x29 h3 t _x36
  have h5 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h4)
  have h6 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h7 : ¬ p true 3 4 := fun t => c6409 h t _x36 _x30 _x3 _x22 _x17 _x6 _x29
  have h8 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h7)
  have h9 : ¬ p false 1 5 := fun t => c100 h _x3 h1 h5 t h6 h8
  have h10 : p true 1 5 := Classical.byContradiction (fun t => c10 h h9 t)
  have h11 : ¬ p true 2 3 := fun t => c6404 h t _x3 _x22 _x17 _x6 _x29
  have h12 : p false 2 3 := Classical.byContradiction (fun t => c6384 h t _x17 _x6 _x29)
  have h13 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h14 : ¬ p false 1 3 := fun t => c104 h _x3 h1 h5 h13 h6 t
  have h15 : ¬ p false 0 1 := fun t => c54 h _x3 t h6 h13 h5 h12
  have h16 : p true 0 4 := Classical.byContradiction (fun t => c6412 h t _x40 h7 h4 _x36 _x30 h11 _x3 _x17 _x6 _x29)
  have h17 : ¬ p true 4 6 := fun t => c6413 h t h16 _x40 h10 h7 h4 h6 h11 _x22 h12 h3 _x29
  have h18 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h17)
  have h19 : p true 1 2 := Classical.byContradiction (fun t => c1507 h h0 t h11 h4 _x30 h7 _x40 h17)
  have h20 : ¬ p true 0 5 := fun t => c379 h h2 t h3 _x29 h19 _x36
  have h21 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h20)
  have h22 : ¬ p false 1 2 := fun t => c114 h h21 _x3 h12 t h6 h13
  exact c6410 h h18 h22 h21 h15 h14 h13 h9 h8 h5 _x3 h12 h1 _x6
theorem c6415 (_x5 : p false 0 5) (_x21 : ¬ p false 5 6) (_x13 : p false 2 4) (_x20 : p false 4 6) (_x10 : ¬ p false 1 5) (_x16 : p false 3 4) (_x14 : p false 2 5) (_x9 : p false 1 4) (_x3 : p false 0 3) (_x12 : p false 2 3) (_x6 : ¬ p false 0 6) : False := by
  have h0 : ¬ p false 1 2 := fun t => c122 h _x5 _x3 _x16 _x9 t _x14
  have h1 : ¬ p false 1 3 := fun t => c110 h _x5 _x3 t _x9 _x13 _x14
  have h2 : ¬ p false 0 1 := fun t => c50 h _x5 t _x9 _x16 _x12 _x14
  have h3 : ¬ p false 2 6 := fun t => c688 h _x5 _x3 _x16 _x20 t _x14
  have h4 : ¬ p false 3 6 := fun t => c702 h _x5 _x3 t _x20 _x13 _x14
  exact c1380 h h2 h0 h1 _x10 _x6 h3 h4 _x21
theorem c6416 (_x36 : p true 2 6) (_x30 : ¬ p true 1 4) (_x3 : p false 0 3) (_x22 : p true 0 1) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h1 : ¬ p true 2 3 := fun t => c6404 h t _x3 _x22 _x17 _x6 _x29
  have h2 : p false 2 3 := Classical.byContradiction (fun t => c6384 h t _x17 _x6 _x29)
  have h3 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h4 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h3)
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h6 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h7 : ¬ p true 2 5 := fun t => c279 h h6 _x22 _x29 h5 t _x36
  have h8 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h7)
  have h9 : ¬ p true 3 4 := fun t => c6409 h t _x36 _x30 _x3 _x22 _x17 _x6 _x29
  have h10 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h9)
  have h11 : ¬ p false 1 5 := fun t => c100 h _x3 h4 h8 t h0 h10
  have h12 : p true 1 5 := Classical.byContradiction (fun t => c10 h h11 t)
  have h13 : p true 4 5 := Classical.byContradiction (fun t => c6414 h t _x36 _x30 _x3 _x22 _x17 _x6 _x29)
  have h14 : ¬ p true 4 6 := fun t => c507 h h6 _x22 _x29 h5 h13 t
  have h15 : ¬ p true 2 4 := fun t => c411 h h6 _x22 h12 h13 t _x36
  have h16 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h14)
  have h17 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h15)
  have h18 : ¬ p false 5 6 := fun t => c656 h _x3 h4 h8 t h16 h10
  have h19 : ¬ p false 0 5 := fun t => c6415 h t h18 h17 h16 h11 h10 h8 h0 _x3 h2 _x6
  have h20 : p true 0 5 := Classical.byContradiction (fun t => c5 h h19 t)
  have h21 : ¬ p true 1 2 := fun t => c379 h h6 h20 h5 _x29 t _x36
  have h22 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h21)
  have h23 : p true 0 4 := Classical.byContradiction (fun t => c1510 h h3 h21 h1 h7 t _x30 h9 h14)
  have h24 : ¬ p false 3 6 := fun t => c196 h _x3 h4 h22 h0 h16 t
  have h25 : ¬ p true 3 6 := fun t => c603 h h6 h23 h13 h12 _x29 t
  exact c18 h h24 h25
theorem c6417 (_x41 : ¬ p true 4 6) (_x35 : ¬ p true 2 5) (_x32 : p true 1 6) (_x37 : ¬ p true 3 4) (_x36 : ¬ p true 2 6) (_x30 : ¬ p true 1 4) (_x33 : ¬ p true 2 3) (_x23 : ¬ p true 0 2) (_x38 : p true 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c1492 h _x23 _x33 _x35 _x36 _x30 _x37 t _x41)
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c1495 h _x23 _x33 _x35 _x36 t _x30 _x37 _x41)
  exact c605 h _x27 h1 h0 _x38 _x29 _x32
theorem c6418 (_x35 : ¬ p true 2 5) (_x42 : p true 5 6) (_x32 : p true 1 6) (_x37 : ¬ p true 3 4) (_x36 : ¬ p true 2 6) (_x30 : ¬ p true 1 4) (_x33 : ¬ p true 2 3) (_x22 : p true 0 1) (_x23 : ¬ p true 0 2) (_x38 : p true 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 4 6 := Classical.byContradiction (fun t => c6417 h t _x35 _x32 _x37 _x36 _x30 _x33 _x23 _x38 _x27 _x29)
  have h1 : ¬ p true 4 5 := fun t => c507 h _x27 _x22 _x29 _x38 t h0
  have h2 : ¬ p true 0 4 := fun t => c509 h t _x22 _x29 _x38 _x42 h0
  exact c1496 h _x23 _x33 _x35 _x36 h2 _x30 _x37 h1
theorem c6419 (_x41 : p true 4 6) (_x20 : p false 4 6) (_x14 : p false 2 5) (_x37 : ¬ p true 3 4) (_x36 : ¬ p true 2 6) (_x30 : ¬ p true 1 4) (_x33 : ¬ p true 2 3) (_x3 : p false 0 3) (_x22 : p true 0 1) (_x23 : ¬ p true 0 2) (_x38 : p true 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h4 : ¬ p false 1 6 := fun t => c220 h _x3 h0 h2 t h1 h3
  have h5 : p true 1 6 := Classical.byContradiction (fun t => c11 h h4 t)
  have h6 : ¬ p false 5 6 := fun t => c656 h _x3 h0 _x14 t _x20 h3
  have h7 : p true 5 6 := Classical.byContradiction (fun t => c21 h h6 t)
  have h8 : p true 2 5 := Classical.byContradiction (fun t => c6418 h t h7 h5 _x37 _x36 _x30 _x33 _x22 _x23 _x38 _x27 _x29)
  have h9 : ¬ p true 4 5 := fun t => c507 h _x27 _x22 _x29 _x38 t _x41
  have h10 : ¬ p true 0 4 := fun t => c509 h t _x22 _x29 _x38 h7 _x41
  have h11 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h9)
  have h12 : p true 1 2 := Classical.byContradiction (fun t => c1506 h _x23 t _x33 _x36 h10 _x30 _x37 h9)
  have h13 : ¬ p false 3 6 := fun t => c652 h _x3 h0 _x14 h11 _x20 t
  have h14 : ¬ p true 3 6 := fun t => c267 h _x27 _x22 h12 h8 _x38 t
  exact c18 h h13 h14
theorem c6420 (_x25 : ¬ p true 0 4) (_x41 : ¬ p true 4 6) (_x35 : p true 2 5) (_x1 : ¬ p false 0 1) (_x20 : p false 4 6) (_x14 : p false 2 5) (_x37 : ¬ p true 3 4) (_x36 : ¬ p true 2 6) (_x30 : ¬ p true 1 4) (_x33 : ¬ p true 2 3) (_x3 : p false 0 3) (_x22 : p true 0 1) (_x23 : ¬ p true 0 2) (_x17 : ¬ p false 3 5) (_x27 : p true 0 6) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h2 : ¬ p false 0 5 := fun t => c688 h t _x3 h0 _x20 h1 _x14
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h4 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h5 : ¬ p false 1 3 := fun t => c224 h _x3 h3 h1 _x20 h4 t
  have h6 : ¬ p false 5 6 := fun t => c656 h _x3 h3 _x14 t _x20 h0
  have h7 : ¬ p false 1 6 := fun t => c220 h _x3 h3 h1 t h4 h0
  have h8 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h9 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h10 : p true 1 2 := Classical.byContradiction (fun t => c1505 h _x23 t _x33 _x36 _x25 _x30 _x37 _x41)
  have h11 : ¬ p true 3 6 := fun t => c267 h _x27 _x22 h10 _x35 h8 t
  have h12 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h11)
  have h13 : ¬ p false 1 2 := fun t => c248 h h9 _x3 h12 h1 t h4
  have h14 : ¬ p false 4 5 := fun t => c652 h _x3 h3 _x14 t _x20 h12
  exact c1328 h _x1 h13 h5 h7 h2 _x17 h14 h6
theorem c6421 (_x20 : p false 4 6) (_x14 : p false 2 5) (_x37 : ¬ p true 3 4) (_x36 : ¬ p true 2 6) (_x30 : ¬ p true 1 4) (_x33 : ¬ p true 2 3) (_x3 : p false 0 3) (_x22 : p true 0 1) (_x12 : p false 2 3) (_x23 : ¬ p true 0 2) (_x17 : ¬ p false 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h4 : ¬ p false 1 6 := fun t => c220 h _x3 h0 h2 t h1 h3
  have h5 : p true 1 6 := Classical.byContradiction (fun t => c11 h h4 t)
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h7 : ¬ p false 5 6 := fun t => c656 h _x3 h0 _x14 t _x20 h3
  have h8 : ¬ p false 0 1 := fun t => c174 h _x3 t h1 _x20 h2 _x12
  have h9 : p true 5 6 := Classical.byContradiction (fun t => c21 h h7 t)
  have h10 : p true 2 5 := Classical.byContradiction (fun t => c6418 h t h9 h5 _x37 _x36 _x30 _x33 _x22 _x23 h6 _x27 _x29)
  have h11 : ¬ p true 4 6 := fun t => c6419 h t _x20 _x14 _x37 _x36 _x30 _x33 _x3 _x22 _x23 h6 _x27 _x29
  have h12 : p true 0 4 := Classical.byContradiction (fun t => c6420 h t h11 h10 h8 _x20 _x14 _x37 _x36 _x30 _x33 _x3 _x22 _x23 _x17 _x27)
  have h13 : ¬ p true 4 5 := fun t => c605 h _x27 h12 t h6 _x29 h5
  have h14 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h13)
  have h15 : p true 1 2 := Classical.byContradiction (fun t => c1502 h _x23 t _x33 _x36 _x30 _x37 h13 h11)
  have h16 : ¬ p false 3 6 := fun t => c652 h _x3 h0 _x14 h14 _x20 t
  have h17 : ¬ p true 3 6 := fun t => c267 h _x27 _x22 h15 h10 h6 t
  exact c18 h h16 h17
theorem c6422 (_x14 : p false 2 5) (_x37 : ¬ p true 3 4) (_x36 : ¬ p true 2 6) (_x30 : ¬ p true 1 4) (_x33 : ¬ p true 2 3) (_x3 : p false 0 3) (_x22 : p true 0 1) (_x12 : p false 2 3) (_x23 : ¬ p true 0 2) (_x17 : ¬ p false 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h4 : ¬ p false 1 6 := fun t => c220 h _x3 h0 h2 t h1 h3
  have h5 : p true 1 6 := Classical.byContradiction (fun t => c11 h h4 t)
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h7 : ¬ p false 4 6 := fun t => c6421 h t _x14 _x37 _x36 _x30 _x33 _x3 _x22 _x12 _x23 _x17 _x27 _x29
  have h8 : p true 4 6 := Classical.byContradiction (fun t => c20 h h7 t)
  have h9 : ¬ p true 4 5 := fun t => c507 h _x27 _x22 _x29 h6 t h8
  have h10 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h9)
  have h11 : ¬ p false 5 6 := fun t => c668 h _x3 h0 h2 t h10 h3
  have h12 : p true 5 6 := Classical.byContradiction (fun t => c21 h h11 t)
  have h13 : p true 2 5 := Classical.byContradiction (fun t => c6418 h t h12 h5 _x37 _x36 _x30 _x33 _x22 _x23 h6 _x27 _x29)
  have h14 : ¬ p true 0 4 := fun t => c509 h t _x22 _x29 h6 h12 h8
  have h15 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h14)
  have h16 : p true 1 2 := Classical.byContradiction (fun t => c1506 h _x23 t _x33 _x36 h14 _x30 _x37 h9)
  have h17 : ¬ p false 3 6 := fun t => c700 h h15 _x3 t h2 _x14 h10
  have h18 : ¬ p true 3 6 := fun t => c267 h _x27 _x22 h16 h13 h6 t
  exact c18 h h17 h18
theorem c6423 (_x41 : p true 4 6) (_x14 : ¬ p false 2 5) (_x37 : ¬ p true 3 4) (_x36 : ¬ p true 2 6) (_x30 : ¬ p true 1 4) (_x33 : ¬ p true 2 3) (_x3 : p false 0 3) (_x22 : p true 0 1) (_x23 : ¬ p true 0 2) (_x17 : ¬ p false 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h2 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h4 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h5 : ¬ p false 1 6 := fun t => c220 h _x3 h1 h3 t h2 h4
  have h6 : p true 1 6 := Classical.byContradiction (fun t => c11 h h5 t)
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h8 : ¬ p true 4 5 := fun t => c507 h _x27 _x22 _x29 h7 t _x41
  have h9 : ¬ p true 2 4 := fun t => c811 h h6 _x29 h7 h0 t _x41
  have h10 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h8)
  have h11 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h9)
  have h12 : ¬ p false 5 6 := fun t => c668 h _x3 h1 h3 t h10 h4
  have h13 : p true 5 6 := Classical.byContradiction (fun t => c21 h h12 t)
  have h14 : ¬ p true 0 4 := fun t => c509 h t _x22 _x29 h7 h13 _x41
  have h15 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h14)
  have h16 : p true 1 2 := Classical.byContradiction (fun t => c1506 h _x23 t _x33 _x36 h14 _x30 _x37 h8)
  have h17 : ¬ p false 0 1 := fun t => c4881 h h15 _x3 t h1
  have h18 : ¬ p true 3 6 := fun t => c267 h _x27 _x22 h16 h0 h7 t
  have h19 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h18)
  have h20 : ¬ p false 1 2 := fun t => c248 h h15 _x3 h19 h3 t h2
  have h21 : ¬ p false 1 3 := fun t => c222 h h15 h1 h3 h19 t h2
  have h22 : ¬ p false 0 5 := fun t => c698 h t _x3 h19 h3 h11 h10
  exact c1330 h h17 h20 h21 h5 h22 _x14 _x17 h12
theorem c6424 (_x19 : p false 4 5) (_x7 : ¬ p false 1 2) (_x1 : ¬ p false 0 1) (_x8 : ¬ p false 1 3) (_x20 : p false 4 6) (_x14 : ¬ p false 2 5) (_x11 : ¬ p false 1 6) (_x16 : p false 3 4) (_x15 : p false 2 6) (_x3 : p false 0 3) (_x12 : p false 2 3) (_x2 : p false 0 2) (_x17 : ¬ p false 3 5) : False := by
  have h0 : ¬ p false 5 6 := fun t => c668 h _x3 _x2 _x15 t _x19 _x16
  have h1 : ¬ p false 0 5 := fun t => c678 h t _x3 _x12 _x15 _x20 _x19
  exact c1330 h _x1 _x7 _x8 _x11 h1 _x14 _x17 h0
theorem c6425 (_x25 : ¬ p true 0 4) (_x41 : ¬ p true 4 6) (_x14 : ¬ p false 2 5) (_x37 : ¬ p true 3 4) (_x36 : ¬ p true 2 6) (_x30 : ¬ p true 1 4) (_x33 : ¬ p true 2 3) (_x3 : p false 0 3) (_x22 : p true 0 1) (_x12 : p false 2 3) (_x23 : ¬ p true 0 2) (_x17 : ¬ p false 3 5) (_x27 : p true 0 6) : False := by
  have h0 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h3 : ¬ p false 0 1 := fun t => c174 h _x3 t h1 h2 h0 _x12
  have h4 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h5 : ¬ p false 1 3 := fun t => c224 h _x3 h4 h0 h2 h1 t
  have h6 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h7 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h8 : ¬ p false 1 6 := fun t => c220 h _x3 h4 h0 t h1 h7
  have h9 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h10 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h11 : p true 1 2 := Classical.byContradiction (fun t => c1505 h _x23 t _x33 _x36 _x25 _x30 _x37 _x41)
  have h12 : ¬ p true 3 6 := fun t => c267 h _x27 _x22 h11 h6 h9 t
  have h13 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h12)
  have h14 : ¬ p false 1 2 := fun t => c248 h h10 _x3 h13 h0 t h1
  have h15 : ¬ p false 4 5 := fun t => c6424 h t h14 h3 h5 h2 _x14 h8 h7 h0 _x3 _x12 h4 _x17
  have h16 : p false 0 5 := Classical.byContradiction (fun t => c1331 h h3 h14 h5 h8 t _x14 _x17 h15)
  have h17 : p false 5 6 := Classical.byContradiction (fun t => c5359 h _x14 h5 h15 h3 h8 h10 h0 h2 t h14 _x12)
  exact c716 h h16 h10 h7 _x12 h0 h17
theorem c6426 (_x37 : ¬ p true 3 4) (_x36 : ¬ p true 2 6) (_x30 : ¬ p true 1 4) (_x33 : ¬ p true 2 3) (_x3 : p false 0 3) (_x22 : p true 0 1) (_x12 : p false 2 3) (_x23 : ¬ p true 0 2) (_x17 : ¬ p false 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h4 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h5 : ¬ p false 1 6 := fun t => c220 h _x3 h2 h0 t h1 h4
  have h6 : p true 1 6 := Classical.byContradiction (fun t => c11 h h5 t)
  have h7 : ¬ p false 2 5 := fun t => c6422 h t _x37 _x36 _x30 _x33 _x3 _x22 _x12 _x23 _x17 _x27 _x29
  have h8 : p true 2 5 := Classical.byContradiction (fun t => c14 h h7 t)
  have h9 : ¬ p true 4 6 := fun t => c6423 h t h7 _x37 _x36 _x30 _x33 _x3 _x22 _x23 _x17 _x27 _x29
  have h10 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h9)
  have h11 : ¬ p false 1 3 := fun t => c224 h _x3 h2 h0 h10 h1 t
  have h12 : ¬ p false 0 1 := fun t => c174 h _x3 t h1 h10 h0 _x12
  have h13 : p true 0 4 := Classical.byContradiction (fun t => c6425 h t h9 h7 _x37 _x36 _x30 _x33 _x3 _x22 _x12 _x23 _x17 _x27)
  have h14 : ¬ p true 4 5 := fun t => c605 h _x27 h13 t h3 _x29 h6
  have h15 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h14)
  have h16 : p true 1 2 := Classical.byContradiction (fun t => c1502 h _x23 t _x33 _x36 _x30 _x37 h14 h9)
  have h17 : p false 1 2 := Classical.byContradiction (fun t => c6424 h h15 t h12 h11 h10 h7 h5 h4 h0 _x3 _x12 h2 _x17)
  have h18 : ¬ p true 3 6 := fun t => c267 h _x27 _x22 h16 h8 h3 t
  have h19 : ¬ p false 3 6 := fun t => c196 h _x3 h2 h17 h1 h10 t
  exact c18 h h19 h18
theorem c6427 (_x16 : p false 3 4) (_x26 : p true 0 5) (_x19 : p false 4 5) (_x28 : ¬ p true 1 2) (_x39 : p true 3 6) (_x41 : ¬ p true 4 6) (_x37 : p true 3 4) (_x36 : ¬ p true 2 6) (_x30 : ¬ p true 1 4) (_x33 : ¬ p true 2 3) (_x3 : p false 0 3) (_x22 : p true 0 1) (_x23 : ¬ p true 0 2) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h3 : ¬ p false 1 6 := fun t => c220 h _x3 h2 h0 t h1 _x16
  have h4 : ¬ p false 5 6 := fun t => c668 h _x3 h2 h0 t _x19 _x16
  have h5 : p true 1 6 := Classical.byContradiction (fun t => c11 h h3 t)
  have h6 : p true 5 6 := Classical.byContradiction (fun t => c21 h h4 t)
  have h7 : ¬ p true 0 4 := fun t => c597 h _x26 t _x37 _x29 h5 h6
  have h8 : ¬ p true 4 5 := fun t => c539 h _x26 _x22 h5 _x39 _x37 t
  exact c1504 h _x23 _x28 _x33 _x36 h7 _x30 h8 _x41
theorem c6428 (_x19 : p false 4 5) (_x28 : ¬ p true 1 2) (_x18 : ¬ p false 3 6) (_x41 : ¬ p true 4 6) (_x30 : ¬ p true 1 4) (_x3 : p false 0 3) (_x22 : p true 0 1) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h1 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h2 : ¬ p true 2 6 := fun t => c6416 h t _x30 _x3 _x22 _x17 _x6 _x29
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h2)
  have h4 : p false 2 3 := Classical.byContradiction (fun t => c6384 h t _x17 _x6 _x29)
  have h5 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h7 : ¬ p false 0 1 := fun t => c174 h _x3 t h5 h6 h3 h4
  have h8 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h9 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h8)
  have h10 : ¬ p false 1 3 := fun t => c224 h _x3 h9 h3 h6 h5 t
  have h11 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h12 : ¬ p true 2 3 := fun t => c6404 h t _x3 _x22 _x17 _x6 _x29
  have h13 : p true 3 4 := Classical.byContradiction (fun t => c6426 h t h2 _x30 h12 _x3 _x22 h4 h8 _x17 h11 _x29)
  have h14 : ¬ p false 0 5 := fun t => c678 h t _x3 h4 h3 h6 _x19
  have h15 : p true 0 5 := Classical.byContradiction (fun t => c5 h h14 t)
  have h16 : ¬ p false 3 4 := fun t => c6427 h t h15 _x19 _x28 h1 _x41 h13 h2 _x30 h12 _x3 _x22 h8 _x29
  have h17 : p false 0 4 := Classical.byContradiction (fun t => c968 h h7 t h14 _x6 h10 h16 _x17 _x18)
  have h18 : ¬ p false 1 6 := fun t => c236 h h17 _x3 h4 h0 t h6
  have h19 : ¬ p false 5 6 := fun t => c680 h h17 _x3 h4 h3 t _x19
  have h20 : p true 1 6 := Classical.byContradiction (fun t => c11 h h18 t)
  have h21 : p true 5 6 := Classical.byContradiction (fun t => c21 h h19 t)
  have h22 : ¬ p true 0 4 := fun t => c597 h h15 t h13 _x29 h20 h21
  have h23 : ¬ p true 4 5 := fun t => c539 h h15 _x22 h20 h1 h13 t
  exact c1504 h h8 _x28 h12 h2 h22 _x30 h23 _x41
theorem c6429 (_x18 : ¬ p false 3 6) (_x35 : p true 2 5) (_x41 : ¬ p true 4 6) (_x30 : ¬ p true 1 4) (_x3 : p false 0 3) (_x22 : p true 0 1) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 2 6 := fun t => c6416 h t _x30 _x3 _x22 _x17 _x6 _x29
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h0)
  have h2 : p false 2 3 := Classical.byContradiction (fun t => c6384 h t _x17 _x6 _x29)
  have h3 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h5 : ¬ p false 0 1 := fun t => c174 h _x3 t h3 h4 h1 h2
  have h6 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h7 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h6)
  have h8 : ¬ p false 1 3 := fun t => c224 h _x3 h7 h1 h4 h3 t
  have h9 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h10 : ¬ p true 2 3 := fun t => c6404 h t _x3 _x22 _x17 _x6 _x29
  have h11 : p true 3 4 := Classical.byContradiction (fun t => c6426 h t h0 _x30 h10 _x3 _x22 h2 h6 _x17 h9 _x29)
  have h12 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h13 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h14 : ¬ p true 1 2 := fun t => c267 h h9 _x22 t _x35 h12 h13
  have h15 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h14)
  have h16 : ¬ p false 4 5 := fun t => c6428 h t h14 _x18 _x41 _x30 _x3 _x22 _x17 _x6 _x29
  have h17 : p true 4 5 := Classical.byContradiction (fun t => c19 h h16 t)
  have h18 : ¬ p true 5 6 := fun t => c503 h h9 _x22 _x29 h11 h17 t
  have h19 : ¬ p true 1 5 := fun t => c531 h h9 _x22 t h17 h11 h13
  have h20 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h18)
  have h21 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h19)
  have h22 : ¬ p false 0 4 := fun t => c436 h t h7 h15 h21 h20 h4
  have h23 : ¬ p false 0 5 := fun t => c432 h t h7 h15 h3 h4 h20
  have h24 : ¬ p false 3 4 := fun t => c836 h h21 h3 t h2 h1 h20
  exact c968 h h5 h22 h23 _x6 h8 h24 _x17 _x18
theorem c6430 (_x40 : p true 4 5) (_x24 : ¬ p true 0 3) (_x32 : p true 1 6) (_x39 : ¬ p true 3 6) (_x25 : ¬ p true 0 4) (_x41 : ¬ p true 4 6) (_x37 : p true 3 4) (_x36 : ¬ p true 2 6) (_x22 : p true 0 1) (_x23 : ¬ p true 0 2) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 5 6 := fun t => c503 h _x27 _x22 _x29 _x37 _x40 t
  have h1 : ¬ p true 0 5 := fun t => c621 h _x27 t _x40 _x37 _x29 _x32
  exact c1137 h _x23 _x24 _x25 h1 _x36 _x39 _x41 h0
theorem c6431 (_x14 : ¬ p false 2 5) (_x41 : ¬ p true 4 6) (_x30 : ¬ p true 1 4) (_x3 : p false 0 3) (_x22 : p true 0 1) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 2 6 := fun t => c6416 h t _x30 _x3 _x22 _x17 _x6 _x29
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h0)
  have h2 : p false 2 3 := Classical.byContradiction (fun t => c6384 h t _x17 _x6 _x29)
  have h3 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h5 : ¬ p false 0 1 := fun t => c174 h _x3 t h3 h4 h1 h2
  have h6 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h7 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h6)
  have h8 : ¬ p false 1 3 := fun t => c224 h _x3 h7 h1 h4 h3 t
  have h9 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h10 : ¬ p true 2 3 := fun t => c6404 h t _x3 _x22 _x17 _x6 _x29
  have h11 : p true 3 4 := Classical.byContradiction (fun t => c6426 h t h0 _x30 h10 _x3 _x22 h2 h6 _x17 h9 _x29)
  have h12 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h13 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h14 : p false 3 6 := Classical.byContradiction (fun t => c6429 h t h13 _x41 _x30 _x3 _x22 _x17 _x6 _x29)
  have h15 : ¬ p false 1 2 := fun t => c196 h _x3 h7 t h3 h4 h14
  have h16 : p true 1 2 := Classical.byContradiction (fun t => c7 h h15 t)
  have h17 : ¬ p true 0 4 := fun t => c31 h t _x22 h16 h13 h12 h11
  have h18 : ¬ p true 3 6 := fun t => c267 h h9 _x22 h16 h13 h12 t
  have h19 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h17)
  have h20 : ¬ p false 1 6 := fun t => c240 h h19 _x3 h2 h1 t h3
  have h21 : p true 1 6 := Classical.byContradiction (fun t => c11 h h20 t)
  have h22 : ¬ p true 0 3 := fun t => c365 h h9 t h12 h13 h16 h21
  have h23 : ¬ p true 4 5 := fun t => c6430 h t h22 h21 h18 h17 _x41 h11 h0 _x22 h6 h9 _x29
  have h24 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h23)
  have h25 : ¬ p false 0 5 := fun t => c678 h t _x3 h2 h1 h4 h24
  have h26 : ¬ p false 5 6 := fun t => c632 h h19 h7 h2 h14 t h24
  exact c1330 h h5 h15 h8 h20 h25 _x14 _x17 h26
theorem c6432 (_x32 : p true 1 6) (_x25 : p true 0 4) (_x19 : p false 4 5) (_x14 : p false 2 5) (_x8 : ¬ p false 1 3) (_x20 : p false 4 6) (_x37 : p true 3 4) (_x15 : p false 2 6) (_x3 : p false 0 3) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 3 := Classical.byContradiction (fun t => c6384 h t _x17 _x6 _x29)
  have h1 : ¬ p false 0 5 := fun t => c678 h t _x3 h0 _x15 _x20 _x19
  have h2 : p true 0 5 := Classical.byContradiction (fun t => c5 h h1 t)
  have h3 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h4 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h3)
  have h5 : ¬ p false 3 6 := fun t => c652 h _x3 h4 _x14 _x19 _x20 t
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h7 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h8 : ¬ p true 5 6 := fun t => c597 h h2 _x25 _x37 _x29 _x32 t
  have h9 : ¬ p true 1 5 := fun t => c599 h h7 _x25 _x37 h6 t _x32
  have h10 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h8)
  have h11 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h9)
  have h12 : ¬ p false 0 4 := fun t => c676 h t _x3 h0 _x14 h10 _x20
  have h13 : ¬ p false 3 4 := fun t => c656 h _x3 h4 _x14 h10 _x20 t
  exact c5585 h h12 _x6 _x17 h1 h5 _x8 h11 _x20 h13 _x19 _x15
theorem c6433 (_x25 : p true 0 4) (_x19 : p false 4 5) (_x14 : p false 2 5) (_x20 : p false 4 6) (_x37 : p true 3 4) (_x15 : p false 2 6) (_x9 : p false 1 4) (_x3 : p false 0 3) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h0)
  have h2 : ¬ p false 3 6 := fun t => c652 h _x3 h1 _x14 _x19 _x20 t
  have h3 : p false 2 3 := Classical.byContradiction (fun t => c6384 h t _x17 _x6 _x29)
  have h4 : ¬ p false 0 5 := fun t => c678 h t _x3 h3 _x15 _x20 _x19
  have h5 : ¬ p false 1 3 := fun t => c224 h _x3 h1 _x15 _x20 _x9 t
  have h6 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h7 : ¬ p true 1 6 := fun t => c6432 h t _x25 _x19 _x14 h5 _x20 _x37 _x15 _x3 _x17 _x6 _x29
  have h8 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h7)
  have h9 : ¬ p false 0 4 := fun t => c5857 h t h1 _x20 _x14 _x9 h8 _x25 _x37 h6 _x29
  have h10 : ¬ p false 3 4 := fun t => c220 h _x3 h1 _x15 h8 _x9 t
  exact c2865 h _x17 _x19 h2 h10 h5 h4 _x20 _x6 _x14 h9 h8
theorem c6434 (_x19 : p false 4 5) (_x41 : ¬ p true 4 6) (_x30 : ¬ p true 1 4) (_x3 : p false 0 3) (_x22 : p true 0 1) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 5 := Classical.byContradiction (fun t => c6431 h t _x41 _x30 _x3 _x22 _x17 _x6 _x29)
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h3 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h4 : p false 2 3 := Classical.byContradiction (fun t => c6384 h t _x17 _x6 _x29)
  have h5 : ¬ p true 2 3 := fun t => c6404 h t _x3 _x22 _x17 _x6 _x29
  have h6 : ¬ p true 2 6 := fun t => c6416 h t _x30 _x3 _x22 _x17 _x6 _x29
  have h7 : p true 3 4 := Classical.byContradiction (fun t => c6426 h t h6 _x30 h5 _x3 _x22 h4 h3 _x17 h2 _x29)
  have h8 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h6)
  have h9 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h10 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h3)
  have h11 : ¬ p false 3 6 := fun t => c652 h _x3 h10 h0 _x19 h1 t
  have h12 : p true 3 6 := Classical.byContradiction (fun t => c18 h h11 t)
  have h13 : ¬ p true 2 5 := fun t => c6429 h h11 t _x41 _x30 _x3 _x22 _x17 _x6 _x29
  have h14 : ¬ p true 0 4 := fun t => c6433 h t _x19 h0 h1 h7 h8 h9 _x3 _x17 _x6 _x29
  have h15 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h14)
  have h16 : p true 4 5 := Classical.byContradiction (fun t => c1494 h h3 h5 h13 h6 h14 _x30 t _x41)
  have h17 : ¬ p false 1 5 := fun t => c120 h h15 _x3 h4 h0 t h9
  have h18 : ¬ p true 1 5 := fun t => c531 h h2 _x22 t h16 h7 h12
  exact c10 h h17 h18
theorem c6435 (_x18 : ¬ p false 3 6) (_x11 : p false 1 6) (_x16 : ¬ p false 3 4) (_x4 : ¬ p false 0 4) (_x40 : p true 4 5) (_x1 : ¬ p false 0 1) (_x8 : ¬ p false 1 3) (_x37 : p true 3 4) (_x15 : p false 2 6) (_x3 : p false 0 3) (_x22 : p true 0 1) (_x12 : p false 2 3) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h1 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c968 h _x1 _x4 t _x6 _x8 _x16 _x17 _x18)
  have h3 : ¬ p true 1 5 := fun t => c531 h h0 _x22 t _x40 _x37 h1
  have h4 : ¬ p false 1 5 := fun t => c360 h h2 _x3 _x12 _x15 _x11 t
  exact c10 h h4 h3
theorem c6436 (_x41 : ¬ p true 4 6) (_x30 : ¬ p true 1 4) (_x3 : p false 0 3) (_x22 : p true 0 1) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h1 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h2 : p false 2 3 := Classical.byContradiction (fun t => c6384 h t _x17 _x6 _x29)
  have h3 : ¬ p true 2 3 := fun t => c6404 h t _x3 _x22 _x17 _x6 _x29
  have h4 : ¬ p true 2 6 := fun t => c6416 h t _x30 _x3 _x22 _x17 _x6 _x29
  have h5 : p true 3 4 := Classical.byContradiction (fun t => c6426 h t h4 _x30 h3 _x3 _x22 h2 h1 _x17 h0 _x29)
  have h6 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h4)
  have h7 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h8 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h1)
  have h9 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h10 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h11 : ¬ p false 1 3 := fun t => c224 h _x3 h8 h6 h10 h7 t
  have h12 : ¬ p false 0 1 := fun t => c174 h _x3 t h7 h10 h6 h2
  have h13 : p false 2 5 := Classical.byContradiction (fun t => c6431 h t _x41 _x30 _x3 _x22 _x17 _x6 _x29)
  have h14 : ¬ p false 4 5 := fun t => c6434 h t _x41 _x30 _x3 _x22 _x17 _x6 _x29
  have h15 : p true 4 5 := Classical.byContradiction (fun t => c19 h h14 t)
  have h16 : ¬ p true 5 6 := fun t => c503 h h0 _x22 _x29 h5 h15 t
  have h17 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h16)
  have h18 : ¬ p false 0 4 := fun t => c676 h t _x3 h2 h13 h17 h10
  have h19 : ¬ p false 3 4 := fun t => c656 h _x3 h8 h13 h17 h10 t
  have h20 : p true 0 4 := Classical.byContradiction (fun t => c4 h h18 t)
  have h21 : ¬ p true 1 6 := fun t => c605 h h0 h20 h15 h9 _x29 t
  have h22 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h21)
  have h23 : p false 3 6 := Classical.byContradiction (fun t => c6435 h t h22 h19 h18 h15 h12 h11 h5 h6 _x3 _x22 h2 _x17 _x6)
  have h24 : ¬ p false 1 2 := fun t => c196 h _x3 h8 t h7 h10 h23
  have h25 : ¬ p false 1 5 := fun t => c848 h t h7 h10 h23 h2 h13
  have h26 : ¬ p false 2 4 := fun t => c212 h _x3 h8 t h7 h22 h23
  exact c1286 h h12 h24 h11 h25 h18 h26 h19 h14
theorem c6437 (_x20 : p false 4 6) (_x18 : p false 3 6) (_x41 : p true 4 6) (_x37 : p true 3 4) (_x36 : ¬ p true 2 6) (_x30 : ¬ p true 1 4) (_x3 : p false 0 3) (_x22 : p true 0 1) (_x12 : p false 2 3) (_x2 : p false 0 2) (_x38 : p true 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 4 5 := fun t => c507 h _x27 _x22 _x29 _x38 t _x41
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h0)
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h3 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h4 : ¬ p false 0 5 := fun t => c678 h t _x3 _x12 h2 _x20 h1
  have h5 : ¬ p false 1 2 := fun t => c196 h _x3 _x2 t h3 _x20 _x18
  have h6 : ¬ p false 2 5 := fun t => c652 h _x3 _x2 t h1 _x20 _x18
  have h7 : p true 0 5 := Classical.byContradiction (fun t => c5 h h4 t)
  have h8 : p true 1 2 := Classical.byContradiction (fun t => c7 h h5 t)
  have h9 : p true 2 5 := Classical.byContradiction (fun t => c14 h h6 t)
  have h10 : ¬ p true 1 6 := fun t => c543 h h7 _x22 t _x41 _x37 _x38
  have h11 : ¬ p true 2 4 := fun t => c27 h h7 _x22 h8 t _x37 _x38
  have h12 : ¬ p true 5 6 := fun t => c505 h h7 _x22 _x29 _x37 _x41 t
  have h13 : ¬ p true 3 6 := fun t => c267 h _x27 _x22 h8 h9 _x38 t
  have h14 : ¬ p true 0 4 := fun t => c31 h t _x22 h8 h9 _x38 _x37
  exact c1852 h h14 _x30 h11 h0 h10 _x36 h13 h12
theorem c6438 (_x11 : p false 1 6) (_x35 : p true 2 5) (_x18 : p false 3 6) (_x10 : p false 1 5) (_x19 : p false 4 5) (_x15 : p false 2 6) (_x9 : p false 1 4) (_x3 : p false 0 3) (_x22 : p true 0 1) (_x12 : p false 2 3) (_x38 : p true 3 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 0 4 := fun t => c240 h t _x3 _x12 _x15 _x11 _x9
  have h1 : ¬ p false 2 4 := fun t => c858 h _x11 _x10 _x19 t _x12 _x18
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c4 h h0 t)
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c13 h h1 t)
  exact c43 h h2 _x22 _x29 _x38 _x35 h3
theorem c6439 (_x35 : p true 2 5) (_x18 : p false 3 6) (_x10 : p false 1 5) (_x19 : p false 4 5) (_x41 : p true 4 6) (_x37 : p true 3 4) (_x15 : p false 2 6) (_x9 : p false 1 4) (_x3 : p false 0 3) (_x22 : p true 0 1) (_x12 : p false 2 3) (_x38 : p true 3 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 1 6 := fun t => c6438 h t _x35 _x18 _x10 _x19 _x15 _x9 _x3 _x22 _x12 _x38 _x29
  have h1 : p true 1 6 := Classical.byContradiction (fun t => c11 h h0 t)
  have h2 : ¬ p true 0 5 := fun t => c543 h t _x22 h1 _x41 _x37 _x38
  have h3 : ¬ p true 1 2 := fun t => c767 h h1 t _x35 _x38 _x37 _x41
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h5 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h3)
  exact c368 h h4 _x3 _x18 _x15 h5 _x10
theorem c6440 (_x18 : p false 3 6) (_x41 : p true 4 6) (_x37 : p true 3 4) (_x36 : ¬ p true 2 6) (_x30 : ¬ p true 1 4) (_x3 : p false 0 3) (_x22 : p true 0 1) (_x12 : p false 2 3) (_x2 : p false 0 2) (_x38 : p true 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 1 5 := fun t => c527 h _x27 _x22 t _x38 _x37 _x41
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h0)
  have h2 : ¬ p true 4 5 := fun t => c507 h _x27 _x22 _x29 _x38 t _x41
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h2)
  have h4 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h5 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h6 : ¬ p false 4 6 := fun t => c6437 h t _x18 _x41 _x37 _x36 _x30 _x3 _x22 _x12 _x2 _x38 _x27 _x29
  have h7 : ¬ p true 2 5 := fun t => c6439 h t _x18 h1 h3 _x41 _x37 h4 h5 _x3 _x22 _x12 _x38 _x29
  have h8 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h7)
  have h9 : ¬ p false 1 3 := fun t => c104 h _x3 _x2 h8 h3 h5 t
  have h10 : ¬ p false 0 1 := fun t => c54 h _x3 t h5 h3 h8 _x12
  have h11 : ¬ p false 0 4 := fun t => c120 h t _x3 _x12 h8 h1 h5
  have h12 : ¬ p false 3 4 := fun t => c100 h _x3 _x2 h8 h1 h5 t
  have h13 : ¬ p false 1 6 := fun t => c842 h t h5 h3 h8 _x12 _x18
  have h14 : p true 0 4 := Classical.byContradiction (fun t => c4 h h11 t)
  have h15 : p true 1 6 := Classical.byContradiction (fun t => c11 h h13 t)
  have h16 : ¬ p true 5 6 := fun t => c509 h h14 _x22 _x29 _x38 t _x41
  have h17 : ¬ p false 1 2 := fun t => c5680 h h3 _x41 _x37 h8 h15 h5 _x3 t _x12 _x38
  have h18 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h16)
  have h19 : p false 2 4 := Classical.byContradiction (fun t => c1280 h h10 h17 h9 h13 h11 t h12 h6)
  exact c828 h h1 h5 h19 _x12 _x18 h18
theorem c6441 (_x14 : p false 2 5) (_x18 : ¬ p false 3 6) (_x10 : p false 1 5) (_x19 : p false 4 5) (_x37 : p true 3 4) (_x15 : p false 2 6) (_x9 : p false 1 4) (_x3 : p false 0 3) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 3 := Classical.byContradiction (fun t => c6384 h t _x17 _x6 _x29)
  have h1 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h1)
  have h3 : ¬ p false 1 3 := fun t => c104 h _x3 h2 _x14 _x19 _x9 t
  have h4 : ¬ p false 0 1 := fun t => c54 h _x3 t _x9 _x19 _x14 h0
  have h5 : ¬ p false 0 4 := fun t => c120 h t _x3 h0 _x14 _x10 _x9
  have h6 : ¬ p false 3 4 := fun t => c100 h _x3 h2 _x14 _x10 _x9 t
  have h7 : p true 0 4 := Classical.byContradiction (fun t => c4 h h5 t)
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c968 h h4 h5 t _x6 h3 h6 _x17 _x18)
  have h9 : ¬ p false 4 6 := fun t => c6433 h h7 _x19 _x14 t _x37 _x15 _x9 _x3 _x17 _x6 _x29
  have h10 : ¬ p false 1 6 := fun t => c360 h h8 _x3 h0 _x15 t _x10
  have h11 : ¬ p false 1 2 := fun t => c114 h h8 _x3 h0 t _x9 _x19
  have h12 : ¬ p false 2 4 := fun t => c118 h h8 _x3 h0 t _x9 _x10
  exact c1280 h h4 h11 h3 h10 h5 h12 h6 h9
theorem c6442 (_x30 : ¬ p true 1 4) (_x3 : p false 0 3) (_x22 : p true 0 1) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 2 3 := fun t => c6404 h t _x3 _x22 _x17 _x6 _x29
  have h1 : p false 2 3 := Classical.byContradiction (fun t => c6384 h t _x17 _x6 _x29)
  have h2 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h2)
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h5 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h6 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h7 : ¬ p true 2 6 := fun t => c6416 h t _x30 _x3 _x22 _x17 _x6 _x29
  have h8 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h7)
  have h9 : p true 3 4 := Classical.byContradiction (fun t => c6426 h t h7 _x30 h0 _x3 _x22 h1 h2 _x17 h5 _x29)
  have h10 : p true 4 6 := Classical.byContradiction (fun t => c6436 h t _x30 _x3 _x22 _x17 _x6 _x29)
  have h11 : ¬ p true 4 5 := fun t => c507 h h5 _x22 _x29 h4 t h10
  have h12 : ¬ p true 1 5 := fun t => c527 h h5 _x22 t h4 h9 h10
  have h13 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h11)
  have h14 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h12)
  have h15 : ¬ p false 3 6 := fun t => c6440 h t h10 h9 h7 _x30 _x3 _x22 h1 h3 h4 h5 _x29
  have h16 : p true 3 6 := Classical.byContradiction (fun t => c18 h h15 t)
  have h17 : ¬ p false 2 5 := fun t => c6441 h t h15 h14 h13 h9 h8 h6 _x3 _x17 _x6 _x29
  have h18 : p true 2 5 := Classical.byContradiction (fun t => c14 h h17 t)
  have h19 : ¬ p true 1 2 := fun t => c267 h h5 _x22 t h18 h4 h16
  have h20 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h19)
  have h21 : ¬ p false 0 5 := fun t => c114 h t _x3 h1 h20 h6 h13
  have h22 : ¬ p false 3 4 := fun t => c80 h _x3 h3 h20 h14 h13 t
  have h23 : p true 0 5 := Classical.byContradiction (fun t => c5 h h21 t)
  have h24 : ¬ p true 1 6 := fun t => c543 h h23 _x22 t h10 h9 h4
  have h25 : ¬ p true 2 4 := fun t => c39 h h23 _x22 _x29 h9 t h18
  have h26 : ¬ p true 5 6 := fun t => c505 h h23 _x22 _x29 h9 h10 t
  have h27 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h24)
  have h28 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h25)
  have h29 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h26)
  exact c5572 h h21 h29 h27 h28 h14 _x6 h10 h22 h13 h8 h20 h1 _x29 h4
theorem c6443 (_x10 : p false 1 5) (_x8 : ¬ p false 1 3) (_x20 : p false 4 6) (_x5 : ¬ p false 0 5) (_x7 : p false 1 2) (_x15 : p false 2 6) (_x18 : ¬ p false 3 6) (_x19 : p false 4 5) (_x3 : p false 0 3) (_x12 : p false 2 3) (_x2 : p false 0 2) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) : False := by
  have h0 : ¬ p false 0 4 := fun t => c116 h t _x3 _x12 _x7 _x10 _x19
  have h1 : ¬ p false 3 4 := fun t => c80 h _x3 _x2 _x7 _x10 _x19 t
  exact c5585 h h0 _x6 _x17 _x5 _x18 _x8 _x10 _x20 h1 _x19 _x15
theorem c6444 (_x35 : p true 2 5) (_x9 : p false 1 4) (_x15 : p false 2 6) (_x18 : ¬ p false 3 6) (_x19 : p false 4 5) (_x3 : p false 0 3) (_x22 : p true 0 1) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c6442 h t _x3 _x22 _x17 _x6 _x29)
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h3 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h4 : ¬ p true 4 5 := fun t => c519 h h2 _x22 h1 t h0 h3
  have h5 : ¬ p true 2 3 := fun t => c6404 h t _x3 _x22 _x17 _x6 _x29
  have h6 : p false 2 3 := Classical.byContradiction (fun t => c6384 h t _x17 _x6 _x29)
  have h7 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h8 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h7)
  have h9 : ¬ p true 2 6 := fun t => c279 h h2 _x22 _x29 h0 _x35 t
  have h10 : ¬ p true 1 2 := fun t => c267 h h2 _x22 t _x35 h0 h3
  have h11 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h10)
  have h12 : ¬ p false 0 5 := fun t => c114 h t _x3 h6 h11 _x9 _x19
  have h13 : p true 0 5 := Classical.byContradiction (fun t => c5 h h12 t)
  have h14 : ¬ p true 4 6 := fun t => c615 h h2 h13 h0 _x29 h1 t
  have h15 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h14)
  have h16 : ¬ p false 1 3 := fun t => c224 h _x3 h8 _x15 h15 _x9 t
  have h17 : ¬ p false 1 5 := fun t => c6443 h t h16 h15 h12 h11 _x15 _x18 _x19 _x3 h6 h8 _x17 _x6
  have h18 : p true 1 5 := Classical.byContradiction (fun t => c10 h h17 t)
  have h19 : ¬ p true 0 4 := fun t => c591 h h2 t h1 h18 h0 h3
  have h20 : ¬ p true 3 4 := fun t => c613 h h2 h13 h18 h1 t h3
  exact c1503 h h7 h10 h5 h9 h19 h20 h4 h14
theorem c6445 (_x41 : ¬ p true 4 6) (_x37 : ¬ p true 3 4) (_x25 : ¬ p true 0 4) (_x35 : ¬ p true 2 5) (_x15 : p false 2 6) (_x40 : ¬ p true 4 5) (_x19 : p false 4 5) (_x33 : ¬ p true 2 3) (_x3 : p false 0 3) (_x12 : p false 2 3) (_x23 : ¬ p true 0 2) (_x38 : p true 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c1493 h _x23 _x33 _x35 t _x25 _x37 _x40 _x41)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c1508 h _x23 t _x33 _x35 _x25 _x37 _x40 _x41)
  have h3 : ¬ p false 0 5 := fun t => c678 h t _x3 _x12 _x15 h0 _x19
  have h4 : ¬ p true 0 5 := fun t => c379 h _x27 t _x38 _x29 h2 h1
  exact c5 h h3 h4
theorem c6446 (_x10 : ¬ p false 1 5) (_x35 : ¬ p true 2 5) (_x9 : p false 1 4) (_x15 : p false 2 6) (_x39 : p true 3 6) (_x19 : p false 4 5) (_x3 : p false 0 3) (_x22 : p true 0 1) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 3 := Classical.byContradiction (fun t => c6384 h t _x17 _x6 _x29)
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h2 : ¬ p false 0 1 := fun t => c54 h _x3 t _x9 _x19 h1 h0
  have h3 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h4 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h3)
  have h5 : ¬ p false 1 3 := fun t => c104 h _x3 h4 h1 _x19 _x9 t
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c6442 h t _x3 _x22 _x17 _x6 _x29)
  have h8 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h9 : ¬ p true 4 5 := fun t => c519 h h8 _x22 h7 t h6 _x39
  have h10 : ¬ p true 2 3 := fun t => c6404 h t _x3 _x22 _x17 _x6 _x29
  have h11 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h12 : ¬ p true 0 4 := fun t => c591 h h8 t h7 h11 h6 _x39
  have h13 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h12)
  have h14 : ¬ p false 5 6 := fun t => c680 h h13 _x3 h0 _x15 t _x19
  have h15 : p true 5 6 := Classical.byContradiction (fun t => c21 h h14 t)
  have h16 : ¬ p true 3 4 := fun t => c515 h h8 _x22 h7 t h6 h15
  have h17 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h16)
  have h18 : p true 4 6 := Classical.byContradiction (fun t => c6445 h t h16 h12 _x35 _x15 h9 _x19 h10 _x3 h0 h3 h6 h8 _x29)
  have h19 : ¬ p true 0 5 := fun t => c615 h h8 t h6 _x29 h7 h18
  have h20 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h19)
  have h21 : ¬ p false 1 2 := fun t => c122 h h20 _x3 h17 _x9 t h1
  have h22 : ¬ p false 4 6 := fun t => c688 h h20 _x3 h17 t _x15 h1
  exact c6411 h h14 h22 h21 h20 h13 h2 h5 _x10 h17 h1 _x6
theorem c6447 (_x9 : p false 1 4) (_x15 : p false 2 6) (_x18 : ¬ p false 3 6) (_x19 : p false 4 5) (_x3 : p false 0 3) (_x22 : p true 0 1) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h1 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h1)
  have h3 : ¬ p true 2 5 := fun t => c6444 h t _x9 _x15 _x18 _x19 _x3 _x22 _x17 _x6 _x29
  have h4 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h3)
  have h5 : p false 1 5 := Classical.byContradiction (fun t => c6446 h t h3 _x9 _x15 h0 _x19 _x3 _x22 _x17 _x6 _x29)
  have h6 : ¬ p true 3 4 := fun t => c6441 h h4 _x18 h5 _x19 t _x15 _x9 _x3 _x17 _x6 _x29
  have h7 : ¬ p false 3 4 := fun t => c100 h _x3 h2 h4 h5 _x9 t
  exact c16 h h7 h6
theorem c6448 (_x10 : p false 1 5) (_x20 : ¬ p false 4 6) (_x14 : p false 2 5) (_x4 : p false 0 4) (_x21 : ¬ p false 5 6) (_x16 : p false 3 4) (_x9 : ¬ p false 1 4) (_x18 : ¬ p false 3 6) (_x19 : p false 4 5) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x6 : ¬ p false 0 6) : False := by
  have h0 : ¬ p false 0 1 := fun t => c4881 h _x4 _x3 t _x2
  have h1 : ¬ p false 1 2 := fun t => c80 h _x3 _x2 t _x10 _x19 _x16
  have h2 : ¬ p false 1 3 := fun t => c98 h _x4 _x2 _x14 _x10 t _x16
  exact c1383 h h0 h1 h2 _x9 _x6 _x18 _x20 _x21
theorem c6449 (_x35 : ¬ p true 2 5) (_x37 : ¬ p true 3 4) (_x9 : ¬ p false 1 4) (_x15 : p false 2 6) (_x40 : ¬ p true 4 5) (_x18 : ¬ p false 3 6) (_x19 : p false 4 5) (_x30 : p true 1 4) (_x33 : ¬ p true 2 3) (_x3 : p false 0 3) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h0)
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h4 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h5 : ¬ p false 5 6 := fun t => c668 h _x3 h1 _x15 t _x19 h4
  have h6 : p true 5 6 := Classical.byContradiction (fun t => c21 h h5 t)
  have h7 : ¬ p true 0 4 := fun t => c587 h h2 t _x30 _x29 h3 h6
  have h8 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h7)
  have h9 : ¬ p false 0 1 := fun t => c4881 h h8 _x3 t h1
  have h10 : p false 2 3 := Classical.byContradiction (fun t => c6384 h t _x17 _x6 _x29)
  have h11 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h12 : p true 4 6 := Classical.byContradiction (fun t => c6445 h t _x37 h7 _x35 _x15 _x40 _x19 _x33 _x3 h10 h0 h3 h2 _x29)
  have h13 : ¬ p true 0 5 := fun t => c615 h h2 t h3 _x29 _x30 h12
  have h14 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h13)
  have h15 : ¬ p false 4 6 := fun t => c688 h h14 _x3 h4 t _x15 h11
  have h16 : ¬ p false 1 5 := fun t => c6448 h t h15 h11 h8 h5 h4 _x9 _x18 _x19 _x3 h1 _x6
  have h17 : p false 1 3 := Classical.byContradiction (fun t => c1368 h h9 t _x9 h16 _x6 _x18 h15 h5)
  have h18 : p false 1 2 := Classical.byContradiction (fun t => c1373 h h9 t _x9 h16 _x6 _x18 h15 h5)
  exact c70 h h14 h1 h18 h17 h4 _x19
theorem c6450 (_x37 : ¬ p true 3 4) (_x15 : p false 2 6) (_x18 : ¬ p false 3 6) (_x19 : p false 4 5) (_x3 : p false 0 3) (_x22 : p true 0 1) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 1 4 := fun t => c6447 h t _x15 _x18 _x19 _x3 _x22 _x17 _x6 _x29
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c6442 h t _x3 _x22 _x17 _x6 _x29)
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h4 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h5 : ¬ p true 4 5 := fun t => c519 h h3 _x22 h2 t h1 h4
  have h6 : ¬ p true 2 3 := fun t => c6404 h t _x3 _x22 _x17 _x6 _x29
  have h7 : p false 2 3 := Classical.byContradiction (fun t => c6384 h t _x17 _x6 _x29)
  have h8 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h9 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h8)
  have h10 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h11 : ¬ p false 5 6 := fun t => c668 h _x3 h9 _x15 t _x19 h10
  have h12 : p true 5 6 := Classical.byContradiction (fun t => c21 h h11 t)
  have h13 : ¬ p true 0 4 := fun t => c587 h h3 t h2 _x29 h1 h12
  have h14 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h13)
  have h15 : ¬ p false 0 1 := fun t => c4881 h h14 _x3 t h9
  have h16 : p true 2 5 := Classical.byContradiction (fun t => c6449 h t _x37 h0 _x15 h5 _x18 _x19 h2 h6 _x3 _x17 _x6 _x29)
  have h17 : ¬ p true 2 6 := fun t => c279 h h3 _x22 _x29 h1 h16 t
  have h18 : ¬ p true 1 2 := fun t => c267 h h3 _x22 t h16 h1 h4
  have h19 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h18)
  have h20 : p true 4 6 := Classical.byContradiction (fun t => c1503 h h8 h18 h6 h17 h13 _x37 h5 t)
  have h21 : ¬ p false 1 5 := fun t => c116 h h14 _x3 h7 h19 t _x19
  have h22 : ¬ p true 0 5 := fun t => c615 h h3 t h1 _x29 h2 h20
  have h23 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h22)
  have h24 : ¬ p false 4 6 := fun t => c678 h h23 _x3 h7 _x15 t _x19
  have h25 : ¬ p false 1 3 := fun t => c70 h h23 h9 h19 t h10 _x19
  exact c1368 h h15 h25 h0 h21 _x6 _x18 h24 h11
theorem c6452 (_x28 : ¬ p true 1 2) (_x26 : ¬ p true 0 5) (_x31 : ¬ p true 1 5) (_x25 : p true 0 4) (_x42 : ¬ p true 5 6) (_x40 : ¬ p true 4 5) (_x39 : p true 3 6) (_x33 : ¬ p true 2 3) (_x22 : p true 0 1) (_x23 : ¬ p true 0 2) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c1554 h _x23 _x28 _x33 t _x26 _x31 _x40 _x42)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c1559 h _x23 _x28 _x33 t _x26 _x31 _x40 _x42)
  exact c163 h _x25 _x22 _x29 _x39 h0 h1
theorem c6453 (_x15 : p false 2 6) (_x18 : ¬ p false 3 6) (_x19 : p false 4 5) (_x3 : p false 0 3) (_x22 : p true 0 1) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c6442 h t _x3 _x22 _x17 _x6 _x29)
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h3 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h4 : ¬ p true 4 5 := fun t => c519 h h2 _x22 h1 t h0 h3
  have h5 : ¬ p true 2 3 := fun t => c6404 h t _x3 _x22 _x17 _x6 _x29
  have h6 : p false 2 3 := Classical.byContradiction (fun t => c6384 h t _x17 _x6 _x29)
  have h7 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h8 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h7)
  have h9 : p true 3 4 := Classical.byContradiction (fun t => c6450 h t _x15 _x18 _x19 _x3 _x22 _x17 _x6 _x29)
  have h10 : ¬ p true 5 6 := fun t => c515 h h2 _x22 h1 h9 h0 t
  have h11 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h10)
  have h12 : ¬ p false 3 4 := fun t => c668 h _x3 h8 _x15 h11 _x19 t
  have h13 : ¬ p false 0 4 := fun t => c680 h t _x3 h6 _x15 h11 _x19
  have h14 : p true 0 4 := Classical.byContradiction (fun t => c4 h h13 t)
  have h15 : ¬ p false 0 1 := fun t => c5784 h h2 t _x15 h3 h14 h1 _x3 h6 _x29 h0
  have h16 : ¬ p true 1 5 := fun t => c591 h h2 h14 h1 t h0 h3
  have h17 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h16)
  have h18 : ¬ p false 1 3 := fun t => c344 h _x3 h8 _x15 h11 h17 t
  have h19 : p false 0 5 := Classical.byContradiction (fun t => c968 h h15 h13 t _x6 h18 h12 _x17 _x18)
  have h20 : ¬ p false 4 6 := fun t => c678 h h19 _x3 h6 _x15 t _x19
  have h21 : p true 4 6 := Classical.byContradiction (fun t => c20 h h20 t)
  have h22 : ¬ p true 0 5 := fun t => c615 h h2 t h0 _x29 h1 h21
  have h23 : p true 1 2 := Classical.byContradiction (fun t => c6452 h t h22 h16 h14 h10 h4 h3 h5 _x22 h7 _x29)
  have h24 : ¬ p true 2 6 := fun t => c259 h h2 h14 h9 _x29 h23 t
  have h25 : ¬ p true 2 4 := fun t => c147 h h2 _x22 h23 t h9 h3
  exact c1544 h h7 h5 h25 h24 h22 h16 h4 h10
theorem c6454 (_x25 : p true 0 4) (_x34 : ¬ p true 2 4) (_x42 : ¬ p true 5 6) (_x37 : p true 3 4) (_x36 : p true 2 6) (_x40 : ¬ p true 4 5) (_x18 : ¬ p false 3 6) (_x19 : p false 4 5) (_x30 : p true 1 4) (_x33 : ¬ p true 2 3) (_x3 : p false 0 3) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h2 : p false 2 3 := Classical.byContradiction (fun t => c6384 h t _x17 _x6 _x29)
  have h3 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h4 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h3)
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h6 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h7 : ¬ p true 1 5 := fun t => c591 h h6 _x25 _x30 t h5 h1
  have h8 : ¬ p true 1 2 := fun t => c259 h h6 _x25 _x37 _x29 t _x36
  have h9 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h7)
  have h10 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h8)
  have h11 : p true 0 5 := Classical.byContradiction (fun t => c1559 h h3 h8 _x33 _x34 t h7 _x40 _x42)
  have h12 : ¬ p false 1 3 := fun t => c96 h _x3 h4 h0 _x19 h9 t
  have h13 : ¬ p false 0 1 := fun t => c66 h _x3 t h9 _x19 h0 h2
  have h14 : ¬ p false 0 4 := fun t => c116 h t _x3 h2 h10 h9 _x19
  have h15 : ¬ p false 3 4 := fun t => c80 h _x3 h4 h10 h9 _x19 t
  have h16 : ¬ p true 4 6 := fun t => c615 h h6 h11 h5 _x29 _x30 t
  have h17 : ¬ p true 1 6 := fun t => c617 h h6 h11 h5 _x37 _x30 t
  have h18 : p false 0 5 := Classical.byContradiction (fun t => c968 h h13 h14 t _x6 h12 h15 _x17 _x18)
  have h19 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h16)
  have h20 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h17)
  exact c438 h h18 h4 h10 h20 h19 _x19
theorem c6455 (_x37 : p true 3 4) (_x18 : ¬ p false 3 6) (_x19 : p false 4 5) (_x3 : p false 0 3) (_x22 : p true 0 1) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : ¬ p false 2 6 := fun t => c6453 h t _x18 _x19 _x3 _x22 _x17 _x6 _x29
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c15 h h2 t)
  have h4 : ¬ p true 2 5 := fun t => c279 h h0 _x22 _x29 h1 t h3
  have h5 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h4)
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c6442 h t _x3 _x22 _x17 _x6 _x29)
  have h7 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h8 : ¬ p true 4 5 := fun t => c519 h h0 _x22 h6 t h1 h7
  have h9 : ¬ p true 2 3 := fun t => c6404 h t _x3 _x22 _x17 _x6 _x29
  have h10 : p false 2 3 := Classical.byContradiction (fun t => c6384 h t _x17 _x6 _x29)
  have h11 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h12 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h11)
  have h13 : ¬ p true 5 6 := fun t => c515 h h0 _x22 h6 _x37 h1 t
  have h14 : ¬ p true 2 4 := fun t => c159 h h0 _x22 _x29 _x37 t h3
  have h15 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h13)
  have h16 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h14)
  have h17 : ¬ p true 0 4 := fun t => c6454 h t h14 h13 _x37 h3 h8 _x18 _x19 h6 h9 _x3 _x17 _x6 _x29
  have h18 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h17)
  have h19 : ¬ p false 0 1 := fun t => c4881 h h18 _x3 t h12
  have h20 : ¬ p false 4 6 := fun t => c676 h h18 _x3 h10 h5 h15 t
  have h21 : p true 4 6 := Classical.byContradiction (fun t => c20 h h20 t)
  have h22 : ¬ p true 0 5 := fun t => c615 h h0 t h1 _x29 h6 h21
  have h23 : ¬ p true 1 5 := fun t => c527 h h0 _x22 t h1 _x37 h21
  have h24 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h22)
  have h25 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h23)
  have h26 : ¬ p false 1 3 := fun t => c136 h h24 h18 h16 h10 t h25
  have h27 : ¬ p false 1 4 := fun t => c6401 h t h24 h25 h5 h3 _x3 _x22 h10 h12 h0 _x29
  have h28 : ¬ p false 1 2 := fun t => c116 h h18 _x3 h10 t h25 _x19
  exact c1386 h h19 h28 h26 h27 _x6 h2 _x18 h20
theorem c6456 (_x10 : p false 1 5) (_x20 : ¬ p false 4 6) (_x4 : p false 0 4) (_x16 : p false 3 4) (_x14 : p false 2 5) (_x15 : ¬ p false 2 6) (_x18 : ¬ p false 3 6) (_x19 : p false 4 5) (_x3 : p false 0 3) (_x12 : p false 2 3) (_x2 : p false 0 2) (_x6 : ¬ p false 0 6) : False := by
  have h0 : ¬ p false 0 1 := fun t => c4881 h _x4 _x3 t _x2
  have h1 : ¬ p false 1 4 := fun t => c120 h _x4 _x3 _x12 _x14 _x10 t
  have h2 : ¬ p false 1 2 := fun t => c116 h _x4 _x3 _x12 t _x10 _x19
  have h3 : ¬ p false 1 3 := fun t => c98 h _x4 _x2 _x14 _x10 t _x16
  exact c1386 h h0 h2 h3 h1 _x6 _x15 _x18 _x20
theorem c6457 (_x8 : ¬ p false 1 3) (_x10 : ¬ p false 1 5) (_x20 : ¬ p false 4 6) (_x5 : p false 0 5) (_x1 : ¬ p false 0 1) (_x15 : ¬ p false 2 6) (_x18 : ¬ p false 3 6) (_x19 : p false 4 5) (_x3 : p false 0 3) (_x12 : p false 2 3) (_x6 : ¬ p false 0 6) : False := by
  have h0 : p false 1 4 := Classical.byContradiction (fun t => c1371 h _x1 _x8 t _x10 _x6 _x15 _x18 _x20)
  have h1 : p false 1 2 := Classical.byContradiction (fun t => c1381 h _x1 t _x8 _x10 _x6 _x15 _x18 _x20)
  exact c114 h _x5 _x3 _x12 h1 h0 _x19
theorem c6458 (_x20 : ¬ p false 4 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x16 : p false 3 4) (_x14 : p false 2 5) (_x15 : ¬ p false 2 6) (_x18 : ¬ p false 3 6) (_x19 : p false 4 5) (_x3 : p false 0 3) (_x12 : p false 2 3) (_x2 : p false 0 2) (_x6 : ¬ p false 0 6) : False := by
  have h0 : ¬ p false 0 1 := fun t => c4881 h _x4 _x3 t _x2
  have h1 : ¬ p false 1 5 := fun t => c6456 h t _x20 _x4 _x16 _x14 _x15 _x18 _x19 _x3 _x12 _x2 _x6
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c6457 h t h1 _x20 _x5 h0 _x15 _x18 _x19 _x3 _x12 _x6)
  have h3 : ¬ p false 1 4 := fun t => c132 h _x5 _x4 t h2 _x12 _x14
  have h4 : ¬ p false 1 2 := fun t => c70 h _x5 _x2 t h2 _x16 _x19
  exact c1376 h h0 h4 h3 h1 _x6 _x15 _x18 _x20
theorem c6459 (_x10 : ¬ p false 1 5) (_x13 : p false 2 4) (_x21 : ¬ p false 5 6) (_x20 : p false 4 6) (_x5 : p false 0 5) (_x1 : ¬ p false 0 1) (_x16 : p false 3 4) (_x14 : p false 2 5) (_x15 : ¬ p false 2 6) (_x18 : ¬ p false 3 6) (_x19 : p false 4 5) (_x3 : p false 0 3) (_x12 : p false 2 3) (_x2 : p false 0 2) (_x6 : ¬ p false 0 6) : False := by
  have h0 : ¬ p false 1 4 := fun t => c6415 h _x5 _x21 _x13 _x20 _x10 _x16 _x14 t _x3 _x12 _x6
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c1370 h _x1 t h0 _x10 _x6 _x15 _x18 _x21)
  have h2 : p false 1 2 := Classical.byContradiction (fun t => c1375 h _x1 t h0 _x10 _x6 _x15 _x18 _x21)
  exact c70 h _x5 _x2 h2 h1 _x16 _x19
theorem c6460 (_x5 : p false 0 5) (_x4 : p false 0 4) (_x16 : p false 3 4) (_x14 : p false 2 5) (_x15 : ¬ p false 2 6) (_x18 : ¬ p false 3 6) (_x19 : p false 4 5) (_x30 : p true 1 4) (_x3 : p false 0 3) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h0)
  have h2 : ¬ p false 0 1 := fun t => c4881 h _x4 _x3 t h1
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h4 : p false 2 3 := Classical.byContradiction (fun t => c6384 h t _x17 _x6 _x29)
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c6458 h t _x5 _x4 _x16 _x14 _x15 _x18 _x19 _x3 h4 h1 _x6)
  have h7 : ¬ p false 5 6 := fun t => c676 h _x4 _x3 h4 _x14 t h6
  have h8 : p true 5 6 := Classical.byContradiction (fun t => c21 h h7 t)
  have h9 : ¬ p true 2 4 := fun t => c817 h _x30 _x29 h5 h8 h3 t
  have h10 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h9)
  have h11 : p false 1 5 := Classical.byContradiction (fun t => c6459 h t h10 h7 h6 _x5 h2 _x16 _x14 _x15 _x18 _x19 _x3 h4 h1 _x6)
  have h12 : ¬ p false 1 4 := fun t => c120 h _x4 _x3 h4 _x14 h11 t
  have h13 : ¬ p false 1 2 := fun t => c116 h _x4 _x3 h4 t h11 _x19
  have h14 : ¬ p false 1 3 := fun t => c98 h _x4 h1 _x14 h11 t _x16
  exact c1385 h h2 h13 h14 h12 _x6 _x15 _x18 h7
theorem c6461 (_x25 : ¬ p true 0 4) (_x37 : ¬ p true 3 4) (_x35 : ¬ p true 2 5) (_x15 : ¬ p false 2 6) (_x40 : ¬ p true 4 5) (_x18 : ¬ p false 3 6) (_x19 : p false 4 5) (_x30 : p true 1 4) (_x33 : ¬ p true 2 3) (_x3 : p false 0 3) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h3 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h5 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h6 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h7 : ¬ p false 0 5 := fun t => c6460 h t h6 h0 h1 _x15 _x18 _x19 _x30 _x3 _x17 _x6 _x29
  have h8 : p true 0 5 := Classical.byContradiction (fun t => c5 h h7 t)
  have h9 : ¬ p true 1 2 := fun t => c379 h h5 h8 h4 _x29 t h2
  have h10 : ¬ p true 4 6 := fun t => c615 h h5 h8 h4 _x29 _x30 t
  exact c1508 h h3 h9 _x33 _x35 _x25 _x37 _x40 h10
theorem c6462 (_x18 : ¬ p false 3 6) (_x19 : p false 4 5) (_x3 : p false 0 3) (_x22 : p true 0 1) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c6442 h t _x3 _x22 _x17 _x6 _x29)
  have h1 : ¬ p true 2 3 := fun t => c6404 h t _x3 _x22 _x17 _x6 _x29
  have h2 : p false 2 3 := Classical.byContradiction (fun t => c6384 h t _x17 _x6 _x29)
  have h3 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h4 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h3)
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h6 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h7 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h8 : ¬ p true 4 5 := fun t => c519 h h6 _x22 h0 t h5 h7
  have h9 : ¬ p false 2 6 := fun t => c6453 h t _x18 _x19 _x3 _x22 _x17 _x6 _x29
  have h10 : p true 2 6 := Classical.byContradiction (fun t => c15 h h9 t)
  have h11 : ¬ p true 2 5 := fun t => c279 h h6 _x22 _x29 h5 t h10
  have h12 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h11)
  have h13 : ¬ p true 3 4 := fun t => c6455 h t _x18 _x19 _x3 _x22 _x17 _x6 _x29
  have h14 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h13)
  have h15 : p true 0 4 := Classical.byContradiction (fun t => c6461 h t h13 h11 h9 h8 _x18 _x19 h0 h1 _x3 _x17 _x6 _x29)
  have h16 : ¬ p true 1 5 := fun t => c591 h h6 h15 h0 t h5 h7
  have h17 : ¬ p true 5 6 := fun t => c587 h h6 h15 h0 _x29 h5 t
  have h18 : ¬ p true 2 4 := fun t => c163 h h15 _x22 _x29 h7 h10 t
  have h19 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h16)
  have h20 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h17)
  have h21 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h18)
  have h22 : ¬ p false 0 1 := fun t => c66 h _x3 t h19 _x19 h21 h2
  have h23 : ¬ p false 1 4 := fun t => c100 h _x3 h4 h12 h19 t h14
  have h24 : ¬ p false 1 2 := fun t => c80 h _x3 h4 t h19 _x19 h14
  have h25 : ¬ p false 1 3 := fun t => c96 h _x3 h4 h21 _x19 h19 t
  have h26 : ¬ p false 4 6 := fun t => c656 h _x3 h4 h12 h20 t h14
  exact c1386 h h22 h24 h25 h23 _x6 h9 _x18 h26
theorem c6463 (_x25 : p true 0 4) (_x37 : ¬ p true 3 4) (_x36 : p true 2 6) (_x18 : p false 3 6) (_x19 : p false 4 5) (_x30 : p true 1 4) (_x33 : ¬ p true 2 3) (_x3 : p false 0 3) (_x22 : p true 0 1) (_x2 : p false 0 2) (_x38 : p true 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 2 5 := fun t => c279 h _x27 _x22 _x29 _x38 t _x36
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h0)
  have h2 : ¬ p false 4 6 := fun t => c652 h _x3 _x2 h1 _x19 t _x18
  have h3 : p true 4 6 := Classical.byContradiction (fun t => c20 h h2 t)
  have h4 : ¬ p true 0 5 := fun t => c615 h _x27 t _x38 _x29 _x30 h3
  have h5 : ¬ p true 4 5 := fun t => c507 h _x27 _x22 _x29 _x38 t h3
  have h6 : ¬ p true 5 6 := fun t => c587 h _x27 _x25 _x30 _x29 _x38 t
  have h7 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h6)
  have h8 : ¬ p false 2 4 := fun t => c640 h _x3 _x2 t _x19 h7 _x18
  have h9 : p true 2 4 := Classical.byContradiction (fun t => c13 h h8 t)
  have h10 : ¬ p true 3 6 := fun t => c163 h _x25 _x22 _x29 t _x36 h9
  have h11 : ¬ p true 0 3 := fun t => c231 h _x27 t _x29 _x30 h9 _x36
  exact c1693 h h11 _x33 _x37 h10 h4 h0 h5 h6
theorem c6464 (_x10 : p false 1 5) (_x13 : p false 2 4) (_x21 : ¬ p false 5 6) (_x1 : ¬ p false 0 1) (_x16 : p false 3 4) (_x20 : ¬ p false 4 6) (_x14 : p false 2 5) (_x15 : ¬ p false 2 6) (_x19 : p false 4 5) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x6 : ¬ p false 0 6) : False := by
  have h0 : ¬ p false 1 4 := fun t => c100 h _x3 _x2 _x14 _x10 t _x16
  have h1 : ¬ p false 1 2 := fun t => c80 h _x3 _x2 t _x10 _x19 _x16
  have h2 : ¬ p false 1 3 := fun t => c96 h _x3 _x2 _x13 _x19 _x10 t
  exact c1384 h _x1 h1 h2 h0 _x6 _x15 _x20 _x21
theorem c6465 (_x8 : ¬ p false 1 3) (_x10 : ¬ p false 1 5) (_x21 : ¬ p false 5 6) (_x1 : ¬ p false 0 1) (_x4 : p false 0 4) (_x16 : p false 3 4) (_x5 : p false 0 5) (_x20 : ¬ p false 4 6) (_x14 : p false 2 5) (_x15 : ¬ p false 2 6) (_x3 : p false 0 3) (_x6 : ¬ p false 0 6) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c6411 h _x21 _x20 t _x5 _x4 _x1 _x8 _x10 _x16 _x14 _x6)
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c1369 h _x1 _x8 t _x10 _x6 _x15 _x20 _x21)
  exact c122 h _x5 _x3 _x16 h1 h0 _x14
theorem c6466 (_x4 : p false 0 4) (_x16 : p false 3 4) (_x14 : p false 2 5) (_x15 : ¬ p false 2 6) (_x18 : p false 3 6) (_x19 : p false 4 5) (_x30 : p true 1 4) (_x3 : p false 0 3) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h2 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h2)
  have h4 : ¬ p false 4 6 := fun t => c652 h _x3 h3 _x14 _x19 t _x18
  have h5 : p true 4 6 := Classical.byContradiction (fun t => c20 h h4 t)
  have h6 : ¬ p true 0 5 := fun t => c615 h h1 t h0 _x29 _x30 h5
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h6)
  have h8 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h9 : p false 2 3 := Classical.byContradiction (fun t => c6384 h t _x17 _x6 _x29)
  have h10 : ¬ p false 0 1 := fun t => c4881 h _x4 _x3 t h3
  have h11 : ¬ p false 5 6 := fun t => c654 h _x4 h3 _x14 t _x18 _x16
  have h12 : p true 5 6 := Classical.byContradiction (fun t => c21 h h11 t)
  have h13 : ¬ p true 2 4 := fun t => c817 h _x30 _x29 h0 h12 h8 t
  have h14 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h13)
  have h15 : ¬ p false 1 5 := fun t => c6464 h t h14 h11 h10 _x16 h4 _x14 _x15 _x19 _x3 h3 _x6
  have h16 : p false 1 3 := Classical.byContradiction (fun t => c6465 h t h15 h11 h10 _x4 _x16 h7 h4 _x14 _x15 _x3 _x6)
  have h17 : ¬ p false 1 4 := fun t => c132 h h7 _x4 t h16 h9 _x14
  have h18 : ¬ p false 1 2 := fun t => c70 h h7 h3 t h16 _x16 _x19
  exact c1374 h h10 h18 h17 h15 _x6 _x15 h4 h11
theorem c6467 (_x25 : p true 0 4) (_x36 : p true 2 6) (_x18 : p false 3 6) (_x19 : p false 4 5) (_x30 : p true 1 4) (_x33 : ¬ p true 2 3) (_x3 : p false 0 3) (_x22 : p true 0 1) (_x2 : p false 0 2) (_x38 : p true 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 5 6 := fun t => c587 h _x27 _x25 _x30 _x29 _x38 t
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c6463 h _x25 t _x36 _x18 _x19 _x30 _x33 _x3 _x22 _x2 _x38 _x27 _x29)
  have h2 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h0)
  have h3 : ¬ p true 2 4 := fun t => c159 h _x27 _x22 _x29 h1 t _x36
  have h4 : ¬ p false 2 4 := fun t => c640 h _x3 _x2 t _x19 h2 _x18
  exact c13 h h4 h3
theorem c6468 (_x15 : ¬ p false 2 6) (_x19 : p false 4 5) (_x3 : p false 0 3) (_x22 : p true 0 1) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 6 := Classical.byContradiction (fun t => c6462 h t _x19 _x3 _x22 _x17 _x6 _x29)
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c6442 h t _x3 _x22 _x17 _x6 _x29)
  have h2 : ¬ p true 2 3 := fun t => c6404 h t _x3 _x22 _x17 _x6 _x29
  have h3 : p false 2 3 := Classical.byContradiction (fun t => c6384 h t _x17 _x6 _x29)
  have h4 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h5 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h4)
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h7 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h8 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h9 : ¬ p true 2 5 := fun t => c279 h h7 _x22 _x29 h6 t h8
  have h10 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h9)
  have h11 : ¬ p true 0 4 := fun t => c6467 h t h8 h0 _x19 h1 h2 _x3 _x22 h5 h6 h7 _x29
  have h12 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h11)
  have h13 : ¬ p false 5 6 := fun t => c632 h h12 h5 h3 h0 t _x19
  have h14 : ¬ p false 3 4 := fun t => c6466 h h12 t h10 _x15 h0 _x19 h1 _x3 _x17 _x6 _x29
  have h15 : p true 5 6 := Classical.byContradiction (fun t => c21 h h13 t)
  have h16 : p true 3 4 := Classical.byContradiction (fun t => c16 h h14 t)
  exact c515 h h7 _x22 h1 h16 h6 h15
theorem c6469 (_x8 : p false 1 3) (_x20 : p false 4 6) (_x5 : ¬ p false 0 5) (_x14 : ¬ p false 2 5) (_x1 : ¬ p false 0 1) (_x4 : p false 0 4) (_x21 : ¬ p false 5 6) (_x15 : p false 2 6) (_x18 : p false 3 6) (_x12 : p false 2 3) (_x2 : p false 0 2) (_x17 : ¬ p false 3 5) : False := by
  have h0 : ¬ p false 1 6 := fun t => c204 h _x4 _x2 _x12 _x8 t _x20
  have h1 : ¬ p false 1 4 := fun t => c222 h _x4 _x2 _x15 _x18 _x8 t
  have h2 : ¬ p false 1 2 := fun t => c192 h _x4 _x2 t _x8 _x18 _x20
  exact c1325 h _x1 h2 h1 h0 _x5 _x14 _x17 _x21
theorem c6470 (_x7 : ¬ p false 1 2) (_x8 : ¬ p false 1 3) (_x20 : p false 4 6) (_x5 : ¬ p false 0 5) (_x14 : ¬ p false 2 5) (_x16 : p false 3 4) (_x4 : p false 0 4) (_x21 : ¬ p false 5 6) (_x15 : p false 2 6) (_x19 : p false 4 5) (_x3 : p false 0 3) (_x12 : p false 2 3) (_x2 : p false 0 2) (_x17 : ¬ p false 3 5) : False := by
  have h0 : ¬ p false 0 1 := fun t => c4881 h _x4 _x3 t _x2
  have h1 : p false 1 6 := Classical.byContradiction (fun t => c6424 h _x19 _x7 h0 _x8 _x20 _x14 t _x16 _x15 _x3 _x12 _x2 _x17)
  have h2 : p false 1 4 := Classical.byContradiction (fun t => c1335 h h0 _x7 _x8 t _x5 _x14 _x17 _x21)
  exact c240 h _x4 _x3 _x12 _x15 h1 h2
theorem c6471 (_x21 : ¬ p false 5 6) (_x15 : p false 2 6) (_x18 : p false 3 6) (_x19 : p false 4 5) (_x30 : p true 1 4) (_x3 : p false 0 3) (_x22 : p true 0 1) (_x12 : p false 2 3) (_x2 : p false 0 2) (_x17 : ¬ p false 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h2 : ¬ p true 0 4 := fun t => c587 h _x27 t _x30 _x29 h0 h1
  have h3 : ¬ p true 3 4 := fun t => c515 h _x27 _x22 _x30 t h0 h1
  have h4 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h2)
  have h5 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h3)
  have h6 : ¬ p false 0 1 := fun t => c4881 h h4 _x3 t _x2
  have h7 : ¬ p false 2 5 := fun t => c700 h h4 _x3 _x18 _x15 t _x19
  have h8 : ¬ p false 0 5 := fun t => c658 h t _x2 _x15 _x18 h5 _x19
  have h9 : p true 0 5 := Classical.byContradiction (fun t => c5 h h8 t)
  have h10 : ¬ p true 4 6 := fun t => c615 h _x27 h9 h0 _x29 _x30 t
  have h11 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h10)
  have h12 : ¬ p false 1 3 := fun t => c6469 h t h11 h8 h7 h6 h4 _x21 _x15 _x18 _x12 _x2 _x17
  have h13 : p false 1 2 := Classical.byContradiction (fun t => c6470 h t h12 h11 h8 h7 h5 h4 _x21 _x15 _x19 _x3 _x12 _x2 _x17)
  have h14 : ¬ p false 1 4 := fun t => c196 h _x3 _x2 h13 t h11 _x18
  have h15 : ¬ p false 1 6 := fun t => c200 h _x3 _x2 h13 t h11 h5
  exact c1320 h h6 h12 h14 h15 h8 h7 _x17 _x21
theorem c6472 (_x19 : p false 4 5) (_x3 : p false 0 3) (_x22 : p true 0 1) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c6442 h t _x3 _x22 _x17 _x6 _x29)
  have h1 : p false 2 3 := Classical.byContradiction (fun t => c6384 h t _x17 _x6 _x29)
  have h2 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h2)
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h5 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h6 : p false 3 6 := Classical.byContradiction (fun t => c6462 h t _x19 _x3 _x22 _x17 _x6 _x29)
  have h7 : p false 2 6 := Classical.byContradiction (fun t => c6468 h t _x19 _x3 _x22 _x17 _x6 _x29)
  have h8 : p false 5 6 := Classical.byContradiction (fun t => c6471 h t h7 h6 _x19 h0 _x3 _x22 h1 h3 _x17 h5 _x29)
  have h9 : ¬ p false 3 4 := fun t => c668 h _x3 h3 h7 h8 _x19 t
  have h10 : ¬ p false 0 4 := fun t => c680 h t _x3 h1 h7 h8 _x19
  have h11 : ¬ p false 2 4 := fun t => c640 h _x3 h3 t _x19 h8 h6
  have h12 : p true 3 4 := Classical.byContradiction (fun t => c16 h h9 t)
  have h13 : p true 0 4 := Classical.byContradiction (fun t => c4 h h10 t)
  have h14 : p true 2 4 := Classical.byContradiction (fun t => c13 h h11 t)
  have h15 : ¬ p true 2 5 := fun t => c43 h h13 _x22 _x29 h4 t h14
  have h16 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h15)
  have h17 : ¬ p false 4 6 := fun t => c652 h _x3 h3 h16 _x19 t h6
  have h18 : p true 4 6 := Classical.byContradiction (fun t => c20 h h17 t)
  have h19 : ¬ p true 0 5 := fun t => c615 h h5 t h4 _x29 h0 h18
  have h20 : ¬ p true 1 5 := fun t => c527 h h5 _x22 t h4 h12 h18
  have h21 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h19)
  have h22 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h20)
  have h23 : ¬ p false 1 6 := fun t => c360 h h21 _x3 h1 h7 t h22
  have h24 : ¬ p false 0 1 := fun t => c294 h _x3 t h22 h8 h7 h1
  have h25 : ¬ p false 1 3 := fun t => c344 h _x3 h3 h7 h8 h22 t
  have h26 : ¬ p false 1 2 := fun t => c368 h h21 _x3 h6 h7 t h22
  exact c1280 h h24 h26 h25 h23 h10 h11 h9 h17
theorem c6473 (_x7 : ¬ p false 1 2) (_x14 : p false 2 5) (_x32 : ¬ p true 1 6) (_x42 : ¬ p true 5 6) (_x4 : ¬ p false 0 4) (_x21 : p false 5 6) (_x39 : ¬ p true 3 6) (_x41 : ¬ p true 4 6) (_x19 : ¬ p false 4 5) (_x33 : ¬ p true 2 3) (_x3 : p false 0 3) (_x22 : p true 0 1) (_x12 : p false 2 3) (_x23 : ¬ p true 0 2) (_x38 : p true 3 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h2 : ¬ p false 3 4 := fun t => c656 h _x3 h1 _x14 _x21 h0 t
  have h3 : p true 3 4 := Classical.byContradiction (fun t => c16 h h2 t)
  have h4 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h5 : ¬ p false 0 1 := fun t => c306 h _x3 t h4 _x21 _x14 _x12
  have h6 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h7 : ¬ p false 1 5 := fun t => c332 h _x3 h1 _x14 t h4 h6
  have h8 : ¬ p false 1 3 := fun t => c336 h _x3 h1 _x14 _x21 h4 t
  have h9 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h10 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h11 : p false 2 4 := Classical.byContradiction (fun t => c1286 h h5 _x7 h8 h7 _x4 t h2 _x19)
  have h12 : ¬ p true 2 5 := fun t => c31 h h9 _x22 h10 t _x38 h3
  have h13 : ¬ p false 0 5 := fun t => c672 h t _x3 _x12 h11 h0 _x21
  have h14 : p true 2 4 := Classical.byContradiction (fun t => c1592 h _x23 _x33 t h12 _x32 _x39 _x41 _x42)
  have h15 : p true 0 5 := Classical.byContradiction (fun t => c5 h h13 t)
  exact c135 h h15 h9 h14 h10 _x29 _x38
theorem c6474 (_x35 : ¬ p true 2 5) (_x26 : p true 0 5) (_x37 : p true 3 4) (_x32 : ¬ p true 1 6) (_x42 : ¬ p true 5 6) (_x39 : ¬ p true 3 6) (_x41 : ¬ p true 4 6) (_x33 : ¬ p true 2 3) (_x22 : p true 0 1) (_x23 : ¬ p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c1602 h _x23 t _x33 _x35 _x32 _x39 _x41 _x42)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c1592 h _x23 _x33 t _x35 _x32 _x39 _x41 _x42)
  exact c27 h _x26 _x22 h0 h1 _x37 _x38
theorem c6475 (_x14 : p false 2 5) (_x32 : ¬ p true 1 6) (_x42 : ¬ p true 5 6) (_x4 : ¬ p false 0 4) (_x21 : p false 5 6) (_x39 : ¬ p true 3 6) (_x41 : ¬ p true 4 6) (_x19 : ¬ p false 4 5) (_x33 : ¬ p true 2 3) (_x3 : p false 0 3) (_x22 : p true 0 1) (_x12 : p false 2 3) (_x23 : ¬ p true 0 2) (_x38 : p true 3 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h2 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h4 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h5 : ¬ p false 3 4 := fun t => c656 h _x3 h4 _x14 _x21 h3 t
  have h6 : p true 3 4 := Classical.byContradiction (fun t => c16 h h5 t)
  have h7 : p false 1 2 := Classical.byContradiction (fun t => c6473 h t _x14 _x32 _x42 _x4 _x21 _x39 _x41 _x19 _x33 _x3 _x22 _x12 _x23 _x38 _x29)
  have h8 : ¬ p false 0 5 := fun t => c366 h t _x3 h2 h0 h7 _x14
  have h9 : p true 0 5 := Classical.byContradiction (fun t => c5 h h8 t)
  have h10 : p true 2 5 := Classical.byContradiction (fun t => c6474 h t h9 h6 _x32 _x42 _x39 _x41 _x33 _x22 _x23 _x38)
  have h11 : ¬ p true 1 2 := fun t => c31 h h1 _x22 t h10 _x38 h6
  have h12 : ¬ p true 2 4 := fun t => c43 h h1 _x22 _x29 _x38 h10 t
  exact c1607 h _x23 h11 _x33 h12 _x32 _x39 _x41 _x42
theorem c6476 (_x4 : ¬ p false 0 4) (_x21 : p false 5 6) (_x19 : ¬ p false 4 5) (_x30 : p true 1 4) (_x33 : ¬ p true 2 3) (_x3 : p false 0 3) (_x22 : p true 0 1) (_x12 : p false 2 3) (_x23 : ¬ p true 0 2) (_x17 : ¬ p false 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h2 : ¬ p true 3 6 := fun t => c519 h _x27 _x22 _x30 h1 h0 t
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h2)
  have h4 : ¬ p true 4 6 := fun t => c507 h _x27 _x22 _x29 h0 h1 t
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h4)
  have h6 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h7 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h8 : ¬ p true 5 6 := fun t => c587 h _x27 h7 _x30 _x29 h0 t
  have h9 : ¬ p true 1 6 := fun t => c605 h _x27 h7 h1 h0 _x29 t
  have h10 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h9)
  have h11 : ¬ p false 2 5 := fun t => c6475 h t h9 h8 _x4 _x21 h2 h4 _x19 _x33 _x3 _x22 _x12 _x23 h0 _x29
  have h12 : p true 2 5 := Classical.byContradiction (fun t => c14 h h11 t)
  have h13 : ¬ p true 2 4 := fun t => c43 h h7 _x22 _x29 h0 h12 t
  have h14 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h13)
  have h15 : p true 1 2 := Classical.byContradiction (fun t => c1607 h _x23 t _x33 h13 h9 h2 h4 h8)
  have h16 : ¬ p false 0 5 := fun t => c672 h t _x3 _x12 h14 h5 _x21
  have h17 : ¬ p false 1 4 := fun t => c212 h _x3 h6 h14 t h10 h3
  have h18 : ¬ p false 0 1 := fun t => c186 h _x3 t h10 h5 h14 _x12
  have h19 : ¬ p false 1 3 := fun t => c216 h _x3 h6 h14 h5 h10 t
  have h20 : ¬ p true 3 4 := fun t => c31 h h7 _x22 h15 h12 h0 t
  have h21 : p false 1 2 := Classical.byContradiction (fun t => c1336 h h18 t h19 h17 h16 h11 _x17 _x19)
  have h22 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h20)
  exact c200 h _x3 h6 h21 h10 h5 h22
theorem c6477 (_x25 : p true 0 4) (_x4 : p false 0 4) (_x21 : p false 5 6) (_x15 : p false 2 6) (_x19 : ¬ p false 4 5) (_x3 : p false 0 3) (_x22 : p true 0 1) (_x12 : p false 2 3) (_x2 : p false 0 2) (_x17 : ¬ p false 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h2 : ¬ p true 4 6 := fun t => c507 h _x27 _x22 _x29 h0 h1 t
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h2)
  have h4 : ¬ p false 2 5 := fun t => c676 h _x4 _x3 _x12 t _x21 h3
  have h5 : p true 2 5 := Classical.byContradiction (fun t => c14 h h4 t)
  have h6 : ¬ p false 0 1 := fun t => c4881 h _x4 _x3 t _x2
  have h7 : ¬ p true 1 6 := fun t => c605 h _x27 _x25 h1 h0 _x29 t
  have h8 : ¬ p true 2 4 := fun t => c43 h _x25 _x22 _x29 h0 h5 t
  have h9 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h7)
  have h10 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h8)
  have h11 : ¬ p false 1 4 := fun t => c240 h _x4 _x3 _x12 _x15 h9 t
  have h12 : ¬ p false 1 3 := fun t => c204 h _x4 _x2 _x12 t h9 h3
  have h13 : ¬ p false 1 2 := fun t => c236 h _x4 _x3 _x12 t h9 h3
  have h14 : ¬ p false 0 5 := fun t => c672 h t _x3 _x12 h10 h3 _x21
  exact c1336 h h6 h13 h12 h11 h14 h4 _x17 _x19
theorem c6478 (_x11 : p false 1 6) (_x5 : ¬ p false 0 5) (_x14 : ¬ p false 2 5) (_x4 : p false 0 4) (_x15 : p false 2 6) (_x20 : p false 4 6) (_x19 : ¬ p false 4 5) (_x3 : p false 0 3) (_x12 : p false 2 3) (_x2 : p false 0 2) (_x17 : ¬ p false 3 5) : False := by
  have h0 : ¬ p false 0 1 := fun t => c4881 h _x4 _x3 t _x2
  have h1 : ¬ p false 1 4 := fun t => c240 h _x4 _x3 _x12 _x15 _x11 t
  have h2 : ¬ p false 1 3 := fun t => c204 h _x4 _x2 _x12 t _x11 _x20
  have h3 : ¬ p false 1 2 := fun t => c236 h _x4 _x3 _x12 t _x11 _x20
  exact c1336 h h0 h3 h2 h1 _x5 _x14 _x17 _x19
theorem c6479 (_x7 : ¬ p false 1 2) (_x11 : ¬ p false 1 6) (_x5 : ¬ p false 0 5) (_x14 : ¬ p false 2 5) (_x1 : ¬ p false 0 1) (_x4 : p false 0 4) (_x15 : p false 2 6) (_x18 : p false 3 6) (_x19 : ¬ p false 4 5) (_x2 : p false 0 2) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c1331 h _x1 _x7 t _x11 _x5 _x14 _x17 _x19)
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c1326 h _x1 _x7 t _x11 _x5 _x14 _x17 _x19)
  exact c222 h _x4 _x2 _x15 _x18 h0 h1
theorem c6480 (_x5 : ¬ p false 0 5) (_x14 : ¬ p false 2 5) (_x4 : p false 0 4) (_x15 : p false 2 6) (_x18 : p false 3 6) (_x20 : p false 4 6) (_x19 : ¬ p false 4 5) (_x3 : p false 0 3) (_x12 : p false 2 3) (_x2 : p false 0 2) (_x17 : ¬ p false 3 5) : False := by
  have h0 : ¬ p false 0 1 := fun t => c4881 h _x4 _x3 t _x2
  have h1 : ¬ p false 1 6 := fun t => c6478 h t _x5 _x14 _x4 _x15 _x20 _x19 _x3 _x12 _x2 _x17
  have h2 : p false 1 2 := Classical.byContradiction (fun t => c6479 h t h1 _x5 _x14 h0 _x4 _x15 _x18 _x19 _x2 _x17)
  have h3 : ¬ p false 1 4 := fun t => c196 h _x3 _x2 h2 t _x20 _x18
  have h4 : ¬ p false 1 3 := fun t => c192 h _x4 _x2 h2 t _x18 _x20
  exact c1321 h h0 h4 h3 h1 _x5 _x14 _x17 _x19
theorem c6481 (_x21 : p false 5 6) (_x15 : p false 2 6) (_x19 : ¬ p false 4 5) (_x30 : p true 1 4) (_x33 : ¬ p true 2 3) (_x3 : p false 0 3) (_x22 : p true 0 1) (_x12 : p false 2 3) (_x23 : ¬ p true 0 2) (_x17 : ¬ p false 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h2 : ¬ p true 3 6 := fun t => c519 h _x27 _x22 _x30 h1 h0 t
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h2)
  have h4 : ¬ p true 4 6 := fun t => c507 h _x27 _x22 _x29 h0 h1 t
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h4)
  have h6 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h7 : p false 0 4 := Classical.byContradiction (fun t => c6476 h t _x21 _x19 _x30 _x33 _x3 _x22 _x12 _x23 _x17 _x27 _x29)
  have h8 : ¬ p false 2 5 := fun t => c676 h h7 _x3 _x12 t _x21 h5
  have h9 : p true 2 5 := Classical.byContradiction (fun t => c14 h h8 t)
  have h10 : ¬ p true 2 6 := fun t => c279 h _x27 _x22 _x29 h0 h9 t
  have h11 : ¬ p true 0 4 := fun t => c6477 h t h7 _x21 _x15 _x19 _x3 _x22 _x12 h6 _x17 _x27 _x29
  have h12 : p false 0 5 := Classical.byContradiction (fun t => c6480 h t h8 h7 _x15 h3 h5 _x19 _x3 _x12 h6 _x17)
  have h13 : ¬ p false 3 4 := fun t => c716 h h12 h7 t _x12 _x15 _x21
  have h14 : ¬ p false 2 4 := fun t => c708 h h12 h7 t _x12 h3 _x21
  have h15 : p true 3 4 := Classical.byContradiction (fun t => c16 h h13 t)
  have h16 : p true 2 4 := Classical.byContradiction (fun t => c13 h h14 t)
  have h17 : ¬ p true 5 6 := fun t => c515 h _x27 _x22 _x30 h15 h0 t
  have h18 : ¬ p true 0 3 := fun t => c49 h t _x22 _x30 h16 h9 h0
  have h19 : ¬ p true 0 5 := fun t => c39 h t _x22 _x29 h15 h16 h9
  exact c1137 h _x23 h18 h11 h19 h10 h2 h4 h17
theorem c6482 (_x7 : p false 1 2) (_x14 : ¬ p false 2 5) (_x16 : p false 3 4) (_x4 : p false 0 4) (_x21 : ¬ p false 5 6) (_x18 : p false 3 6) (_x20 : p false 4 6) (_x19 : ¬ p false 4 5) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x17 : ¬ p false 3 5) : False := by
  have h0 : ¬ p false 0 1 := fun t => c4881 h _x4 _x3 t _x2
  have h1 : ¬ p false 1 4 := fun t => c196 h _x3 _x2 _x7 t _x20 _x18
  have h2 : ¬ p false 1 3 := fun t => c192 h _x4 _x2 _x7 t _x18 _x20
  have h3 : ¬ p false 1 6 := fun t => c200 h _x3 _x2 _x7 t _x20 _x16
  exact c1317 h h0 h2 h1 h3 _x14 _x17 _x19 _x21
theorem c6483 (_x11 : ¬ p false 1 6) (_x7 : ¬ p false 1 2) (_x14 : ¬ p false 2 5) (_x1 : ¬ p false 0 1) (_x4 : p false 0 4) (_x21 : ¬ p false 5 6) (_x15 : p false 2 6) (_x18 : p false 3 6) (_x19 : ¬ p false 4 5) (_x2 : p false 0 2) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c1327 h _x1 _x7 t _x11 _x14 _x17 _x19 _x21)
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c1322 h _x1 _x7 t _x11 _x14 _x17 _x19 _x21)
  exact c222 h _x4 _x2 _x15 _x18 h0 h1
theorem c6484 (_x14 : ¬ p false 2 5) (_x16 : p false 3 4) (_x4 : p false 0 4) (_x21 : ¬ p false 5 6) (_x15 : p false 2 6) (_x18 : p false 3 6) (_x20 : p false 4 6) (_x19 : ¬ p false 4 5) (_x3 : p false 0 3) (_x12 : p false 2 3) (_x2 : p false 0 2) (_x17 : ¬ p false 3 5) : False := by
  have h0 : ¬ p false 0 1 := fun t => c4881 h _x4 _x3 t _x2
  have h1 : ¬ p false 1 2 := fun t => c6482 h t _x14 _x16 _x4 _x21 _x18 _x20 _x19 _x3 _x2 _x17
  have h2 : p false 1 6 := Classical.byContradiction (fun t => c6483 h t h1 _x14 h0 _x4 _x21 _x15 _x18 _x19 _x2 _x17)
  have h3 : ¬ p false 1 4 := fun t => c240 h _x4 _x3 _x12 _x15 h2 t
  have h4 : ¬ p false 1 3 := fun t => c204 h _x4 _x2 _x12 t h2 _x20
  exact c1332 h h0 h1 h4 h3 _x14 _x17 _x19 _x21
theorem c6485 (_x11 : p false 1 6) (_x7 : ¬ p false 1 2) (_x5 : ¬ p false 0 5) (_x4 : p false 0 4) (_x21 : ¬ p false 5 6) (_x15 : p false 2 6) (_x20 : p false 4 6) (_x19 : ¬ p false 4 5) (_x3 : p false 0 3) (_x12 : p false 2 3) (_x2 : p false 0 2) (_x17 : ¬ p false 3 5) : False := by
  have h0 : ¬ p false 0 1 := fun t => c4881 h _x4 _x3 t _x2
  have h1 : ¬ p false 1 4 := fun t => c240 h _x4 _x3 _x12 _x15 _x11 t
  have h2 : ¬ p false 1 3 := fun t => c204 h _x4 _x2 _x12 t _x11 _x20
  exact c1333 h h0 _x7 h2 h1 _x5 _x17 _x19 _x21
theorem c6486 (_x7 : ¬ p false 1 2) (_x5 : ¬ p false 0 5) (_x4 : p false 0 4) (_x21 : ¬ p false 5 6) (_x15 : p false 2 6) (_x18 : p false 3 6) (_x20 : p false 4 6) (_x19 : ¬ p false 4 5) (_x3 : p false 0 3) (_x12 : p false 2 3) (_x2 : p false 0 2) (_x17 : ¬ p false 3 5) : False := by
  have h0 : ¬ p false 0 1 := fun t => c4881 h _x4 _x3 t _x2
  have h1 : ¬ p false 1 6 := fun t => c6485 h t _x7 _x5 _x4 _x21 _x15 _x20 _x19 _x3 _x12 _x2 _x17
  have h2 : p false 1 4 := Classical.byContradiction (fun t => c1323 h h0 _x7 t h1 _x5 _x17 _x19 _x21)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c1328 h h0 _x7 t h1 _x5 _x17 _x19 _x21)
  exact c222 h _x4 _x2 _x15 _x18 h3 h2
theorem c6487 (_x15 : p false 2 6) (_x19 : ¬ p false 4 5) (_x30 : p true 1 4) (_x33 : ¬ p true 2 3) (_x3 : p false 0 3) (_x22 : p true 0 1) (_x12 : p false 2 3) (_x23 : ¬ p true 0 2) (_x17 : ¬ p false 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h2 : ¬ p true 3 6 := fun t => c519 h _x27 _x22 _x30 h1 h0 t
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h2)
  have h4 : ¬ p true 4 6 := fun t => c507 h _x27 _x22 _x29 h0 h1 t
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h4)
  have h6 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h7 : ¬ p false 5 6 := fun t => c6481 h t _x15 _x19 _x30 _x33 _x3 _x22 _x12 _x23 _x17 _x27 _x29
  have h8 : p true 5 6 := Classical.byContradiction (fun t => c21 h h7 t)
  have h9 : ¬ p true 0 4 := fun t => c587 h _x27 t _x30 _x29 h0 h8
  have h10 : ¬ p true 3 4 := fun t => c515 h _x27 _x22 _x30 t h0 h8
  have h11 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h9)
  have h12 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h10)
  have h13 : ¬ p false 0 1 := fun t => c4881 h h11 _x3 t h6
  have h14 : p false 2 5 := Classical.byContradiction (fun t => c6484 h t h12 h11 h7 _x15 h3 h5 _x19 _x3 _x12 h6 _x17)
  have h15 : ¬ p false 0 5 := fun t => c728 h t h11 h5 h3 _x12 h14
  have h16 : p false 1 2 := Classical.byContradiction (fun t => c6486 h t h15 h11 h7 _x15 h3 h5 _x19 _x3 _x12 h6 _x17)
  have h17 : ¬ p false 1 4 := fun t => c196 h _x3 h6 h16 t h5 h3
  have h18 : ¬ p false 1 3 := fun t => c192 h h11 h6 h16 t h3 h5
  have h19 : ¬ p false 1 6 := fun t => c200 h _x3 h6 h16 t h5 h12
  exact c1318 h h13 h18 h17 h19 h15 _x17 _x19 h7
theorem c6488 (_x21 : ¬ p false 5 6) (_x7 : p false 1 2) (_x5 : ¬ p false 0 5) (_x18 : p false 3 6) (_x20 : p false 4 6) (_x19 : ¬ p false 4 5) (_x30 : p true 1 4) (_x3 : p false 0 3) (_x12 : p false 2 3) (_x2 : p false 0 2) (_x17 : ¬ p false 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 1 4 := fun t => c196 h _x3 _x2 _x7 t _x20 _x18
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h3 : ¬ p true 0 4 := fun t => c587 h _x27 t _x30 _x29 h1 h2
  have h4 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h3)
  have h5 : ¬ p false 0 1 := fun t => c4881 h h4 _x3 t _x2
  have h6 : ¬ p false 1 3 := fun t => c192 h h4 _x2 _x7 t _x18 _x20
  have h7 : ¬ p false 1 6 := fun t => c236 h h4 _x3 _x12 _x7 t _x20
  exact c1318 h h5 h6 h0 h7 _x5 _x17 _x19 _x21
theorem c6489 (_x21 : p false 5 6) (_x19 : ¬ p false 4 5) (_x30 : p true 1 4) (_x33 : ¬ p true 2 3) (_x3 : p false 0 3) (_x22 : p true 0 1) (_x12 : p false 2 3) (_x23 : ¬ p true 0 2) (_x17 : ¬ p false 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : ¬ p false 2 6 := fun t => c6487 h t _x19 _x30 _x33 _x3 _x22 _x12 _x23 _x17 _x27 _x29
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h h1 t)
  have h3 : ¬ p true 2 5 := fun t => c279 h _x27 _x22 _x29 h0 t h2
  have h4 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h3)
  have h5 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h6 : ¬ p true 4 6 := fun t => c507 h _x27 _x22 _x29 h0 h5 t
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h6)
  have h8 : p false 0 4 := Classical.byContradiction (fun t => c6476 h t _x21 _x19 _x30 _x33 _x3 _x22 _x12 _x23 _x17 _x27 _x29)
  exact c676 h h8 _x3 _x12 h4 _x21 h7
theorem c6490 (_x3 : p false 0 3) (_x22 : p true 0 1) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 3 := Classical.byContradiction (fun t => c6384 h t _x17 _x6 _x29)
  have h1 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h1)
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h5 : ¬ p true 2 3 := fun t => c6404 h t _x3 _x22 _x17 _x6 _x29
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c6442 h t _x3 _x22 _x17 _x6 _x29)
  have h7 : ¬ p false 4 5 := fun t => c6472 h t _x3 _x22 _x17 _x6 _x29
  have h8 : p true 4 5 := Classical.byContradiction (fun t => c19 h h7 t)
  have h9 : ¬ p true 4 6 := fun t => c507 h h4 _x22 _x29 h3 h8 t
  have h10 : ¬ p true 3 6 := fun t => c519 h h4 _x22 h6 h8 h3 t
  have h11 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h9)
  have h12 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h10)
  have h13 : ¬ p false 2 6 := fun t => c6487 h t h7 h6 h5 _x3 _x22 h0 h1 _x17 h4 _x29
  have h14 : p true 2 6 := Classical.byContradiction (fun t => c15 h h13 t)
  have h15 : ¬ p true 2 5 := fun t => c279 h h4 _x22 _x29 h3 t h14
  have h16 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h15)
  have h17 : ¬ p false 5 6 := fun t => c6489 h t h7 h6 h5 _x3 _x22 h0 h1 _x17 h4 _x29
  have h18 : p true 5 6 := Classical.byContradiction (fun t => c21 h h17 t)
  have h19 : ¬ p true 0 4 := fun t => c587 h h4 t h6 _x29 h3 h18
  have h20 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h19)
  have h21 : ¬ p false 0 5 := fun t => c728 h t h20 h11 h12 h0 h16
  have h22 : p true 0 5 := Classical.byContradiction (fun t => c5 h h21 t)
  have h23 : ¬ p false 1 2 := fun t => c6488 h h17 t h21 h12 h11 h7 h6 _x3 h0 h2 _x17 h4 _x29
  have h24 : ¬ p true 1 2 := fun t => c499 h h4 h22 h8 h6 t h14
  exact c7 h h23 h24
theorem c6491 (_x7 : ¬ p false 1 2) (_x4 : p false 0 4) (_x42 : ¬ p true 5 6) (_x32 : ¬ p true 1 6) (_x39 : ¬ p true 3 6) (_x19 : ¬ p false 4 5) (_x41 : ¬ p true 4 6) (_x30 : p true 1 4) (_x5 : ¬ p false 0 5) (_x24 : p true 0 3) (_x22 : p true 0 1) (_x12 : p false 2 3) (_x23 : ¬ p true 0 2) (_x17 : ¬ p false 3 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h3 : ¬ p false 1 3 := fun t => c204 h _x4 h1 _x12 t h0 h2
  have h4 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h5 : ¬ p false 1 4 := fun t => c208 h _x4 h1 _x12 h4 h0 t
  have h6 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h7 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h8 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h9 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h10 : ¬ p true 2 3 := fun t => c115 h h8 _x24 t h9 _x30 h7
  have h11 : ¬ p true 2 4 := fun t => c107 h h8 _x24 _x29 h9 t h7
  have h12 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h11)
  have h13 : p true 2 5 := Classical.byContradiction (fun t => c1592 h _x23 h10 h11 t _x32 _x39 _x41 _x42)
  have h14 : ¬ p false 0 1 := fun t => c182 h _x4 t h0 h4 _x12 h12
  have h15 : ¬ p true 3 4 := fun t => c33 h _x24 _x22 h9 h13 h7 t
  have h16 : p false 2 5 := Classical.byContradiction (fun t => c1336 h h14 _x7 h3 h5 _x5 t _x17 _x19)
  have h17 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h15)
  exact c654 h _x4 h1 h16 h6 h4 h17
theorem c6492 (_x33 : ¬ p true 2 3) (_x37 : p true 3 4) (_x42 : ¬ p true 5 6) (_x32 : ¬ p true 1 6) (_x39 : ¬ p true 3 6) (_x40 : p true 4 5) (_x41 : ¬ p true 4 6) (_x30 : p true 1 4) (_x26 : p true 0 5) (_x24 : p true 0 3) (_x22 : p true 0 1) (_x23 : ¬ p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c6474 h t _x26 _x37 _x32 _x42 _x39 _x41 _x33 _x22 _x23 _x38)
  have h1 : ¬ p true 1 2 := fun t => c33 h _x24 _x22 t h0 _x40 _x37
  have h2 : ¬ p true 2 4 := fun t => c49 h _x24 _x22 _x30 t h0 _x38
  exact c1607 h _x23 h1 _x33 h2 _x32 _x39 _x41 _x42
theorem c6493 (_x33 : p true 2 3) (_x42 : ¬ p true 5 6) (_x32 : ¬ p true 1 6) (_x39 : ¬ p true 3 6) (_x40 : p true 4 5) (_x41 : ¬ p true 4 6) (_x30 : p true 1 4) (_x26 : p true 0 5) (_x24 : p true 0 3) (_x22 : p true 0 1) (_x23 : ¬ p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 2 5 := fun t => c55 h _x24 _x22 _x30 _x40 t _x33
  have h1 : ¬ p true 1 2 := fun t => c115 h _x26 _x24 _x33 t _x30 _x40
  have h2 : ¬ p true 2 4 := fun t => c47 h _x26 _x22 _x30 t _x33 _x38
  exact c1597 h _x23 h1 h2 h0 _x32 _x39 _x41 _x42
theorem c6494 (_x28 : ¬ p true 1 2) (_x33 : ¬ p true 2 3) (_x42 : ¬ p true 5 6) (_x32 : ¬ p true 1 6) (_x39 : ¬ p true 3 6) (_x41 : ¬ p true 4 6) (_x30 : p true 1 4) (_x24 : p true 0 3) (_x22 : p true 0 1) (_x23 : ¬ p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c1602 h _x23 _x28 _x33 t _x32 _x39 _x41 _x42)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c1607 h _x23 _x28 _x33 t _x32 _x39 _x41 _x42)
  exact c49 h _x24 _x22 _x30 h1 h0 _x38
theorem c6495 (_x19 : ¬ p false 4 5) (_x30 : p true 1 4) (_x5 : ¬ p false 0 5) (_x24 : p true 0 3) (_x22 : p true 0 1) (_x12 : p false 2 3) (_x23 : ¬ p true 0 2) (_x17 : ¬ p false 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h2 : ¬ p true 4 6 := fun t => c615 h _x27 h1 h0 _x29 _x30 t
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h4 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h5 : ¬ p true 3 6 := fun t => c519 h _x27 _x22 _x30 h4 h0 t
  have h6 : ¬ p true 1 6 := fun t => c575 h _x27 _x24 h0 h4 _x30 t
  have h7 : ¬ p true 5 6 := fun t => c551 h _x27 _x24 _x29 _x30 h4 t
  have h8 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h5)
  have h9 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h6)
  have h10 : ¬ p true 2 3 := fun t => c6493 h t h7 h6 h5 h4 h2 _x30 h1 _x24 _x22 _x23 h0
  have h11 : ¬ p true 3 4 := fun t => c6492 h h10 t h7 h6 h5 h4 h2 _x30 h1 _x24 _x22 _x23 h0
  have h12 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h11)
  have h13 : p true 1 2 := Classical.byContradiction (fun t => c6494 h t h10 h7 h6 h5 h2 _x30 _x24 _x22 _x23 h0)
  have h14 : ¬ p true 2 4 := fun t => c107 h h1 _x24 _x29 h13 t h4
  have h15 : p true 2 5 := Classical.byContradiction (fun t => c1592 h _x23 h10 h14 t h6 h5 h2 h7)
  have h16 : ¬ p true 0 4 := fun t => c129 h t _x24 h0 h15 h13 _x30
  have h17 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h16)
  have h18 : p false 1 2 := Classical.byContradiction (fun t => c6491 h t h17 h7 h6 h5 _x19 h2 _x30 _x5 _x24 _x22 _x12 _x23 _x17 _x29)
  exact c198 h h17 h3 h18 h9 h8 h12
theorem c6496 (_x28 : p true 1 2) (_x39 : ¬ p true 3 6) (_x42 : ¬ p true 5 6) (_x33 : ¬ p true 2 3) (_x19 : p false 4 5) (_x30 : p true 1 4) (_x5 : ¬ p false 0 5) (_x3 : ¬ p false 0 3) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 3 := Classical.byContradiction (fun t => c6384 h t _x17 _x6 _x29)
  have h1 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h1)
  have h3 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h4 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h5 : ¬ p false 0 4 := fun t => c632 h t h2 h0 h4 h3 _x19
  have h6 : p true 0 4 := Classical.byContradiction (fun t => c4 h h5 t)
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h8 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h9 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h10 : ¬ p true 4 6 := fun t => c615 h h9 h8 h7 _x29 _x30 t
  have h11 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h10)
  have h12 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h13 : ¬ p true 2 6 := fun t => c379 h h9 h8 h7 _x29 _x28 t
  have h14 : ¬ p true 2 4 := fun t => c135 h h8 h6 t _x28 _x29 h7
  have h15 : ¬ p true 2 5 := fun t => c129 h h6 h12 h7 t _x28 _x30
  have h16 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h13)
  have h17 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h14)
  have h18 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h15)
  have h19 : p true 1 6 := Classical.byContradiction (fun t => c1592 h h1 _x33 h14 h15 t _x39 h10 _x42)
  have h20 : ¬ p true 3 4 := fun t => c617 h h9 h8 h7 t _x30 h19
  have h21 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h20)
  have h22 : p false 1 2 := Classical.byContradiction (fun t => c5104 h h16 h11 h0 h4 _x6 _x3 h17 _x5 h18 h21 _x19 h3 t)
  exact c5631 h h4 h3 h11 h18 h5 h21 _x19 h16 h22 h0
theorem c6497 (_x39 : ¬ p true 3 6) (_x42 : ¬ p true 5 6) (_x33 : ¬ p true 2 3) (_x30 : p true 1 4) (_x5 : ¬ p false 0 5) (_x22 : p true 0 1) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h2 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h3 : p false 2 3 := Classical.byContradiction (fun t => c6384 h t _x17 _x6 _x29)
  have h4 : ¬ p false 0 3 := fun t => c6490 h t _x22 _x17 _x6 _x29
  have h5 : p true 0 3 := Classical.byContradiction (fun t => c3 h h4 t)
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c6495 h t _x30 _x5 h5 _x22 h3 h2 _x17 h1 _x29)
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h8 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h9 : ¬ p true 4 6 := fun t => c615 h h1 h8 h7 _x29 _x30 t
  have h10 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h9)
  have h11 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h2)
  have h12 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h13 : ¬ p false 0 4 := fun t => c632 h t h11 h3 h12 h0 h6
  have h14 : ¬ p true 1 2 := fun t => c6496 h t _x39 _x42 _x33 h6 _x30 _x5 h4 _x17 _x6 _x29
  have h15 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h14)
  have h16 : p true 1 6 := Classical.byContradiction (fun t => c6494 h h14 _x33 _x42 t _x39 h9 _x30 h5 _x22 h2 h7)
  have h17 : ¬ p false 1 4 := fun t => c752 h t h15 h3 h12 h0 h6
  have h18 : ¬ p false 1 5 := fun t => c750 h t h15 h3 h12 h10 h6
  have h19 : ¬ p true 3 4 := fun t => c617 h h1 h8 h7 t _x30 h16
  have h20 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h19)
  have h21 : ¬ p false 1 6 := fun t => c742 h t h15 h3 h20 h6 h0
  have h22 : p false 1 3 := Classical.byContradiction (fun t => c862 h h4 h13 _x5 _x6 t h17 h18 h21)
  have h23 : ¬ p false 2 6 := fun t => c788 h h22 h15 t h0 h6 h20
  have h24 : ¬ p false 2 5 := fun t => c776 h h22 h15 t h0 h10 h20
  have h25 : p true 2 6 := Classical.byContradiction (fun t => c15 h h23 t)
  have h26 : p true 2 5 := Classical.byContradiction (fun t => c14 h h24 t)
  exact c279 h h1 _x22 _x29 h7 h26 h25
theorem c6498 (_x32 : p true 1 6) (_x36 : ¬ p true 2 6) (_x28 : ¬ p true 1 2) (_x40 : ¬ p true 4 5) (_x39 : p true 3 6) (_x33 : ¬ p true 2 3) (_x41 : ¬ p true 4 6) (_x30 : p true 1 4) (_x26 : p true 0 5) (_x23 : ¬ p true 0 2) (_x38 : p true 3 5) (_x27 : p true 0 6) : False := by
  have h0 : ¬ p true 0 4 := fun t => c593 h _x26 t _x30 _x32 _x39 _x38
  have h1 : ¬ p true 3 4 := fun t => c617 h _x27 _x26 _x38 t _x30 _x32
  exact c1503 h _x23 _x28 _x33 _x36 h0 h1 _x40 _x41
theorem c6499 (_x35 : p true 2 5) (_x28 : ¬ p true 1 2) (_x42 : ¬ p true 5 6) (_x33 : ¬ p true 2 3) (_x30 : p true 1 4) (_x5 : ¬ p false 0 5) (_x22 : p true 0 1) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h3 : p true 3 6 := Classical.byContradiction (fun t => c6497 h t _x42 _x33 _x30 _x5 _x22 _x17 _x6 _x29)
  have h4 : ¬ p true 4 5 := fun t => c519 h h2 _x22 _x30 t h1 h3
  have h5 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h6 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h7 : p false 2 3 := Classical.byContradiction (fun t => c6384 h t _x17 _x6 _x29)
  have h8 : ¬ p false 0 3 := fun t => c6490 h t _x22 _x17 _x6 _x29
  have h9 : p true 0 3 := Classical.byContradiction (fun t => c3 h h8 t)
  have h10 : p false 4 5 := Classical.byContradiction (fun t => c6495 h t _x30 _x5 h9 _x22 h7 h6 _x17 h2 _x29)
  have h11 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h12 : ¬ p true 4 6 := fun t => c615 h h2 h11 h1 _x29 _x30 t
  have h13 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h12)
  have h14 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h6)
  have h15 : ¬ p true 2 6 := fun t => c279 h h2 _x22 _x29 h1 _x35 t
  have h16 : ¬ p true 2 4 := fun t => c49 h h9 _x22 _x30 t _x35 h1
  have h17 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h16)
  have h18 : ¬ p true 1 6 := fun t => c6498 h t h15 _x28 h4 h3 _x33 h12 _x30 h11 h6 h1 h2
  have h19 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h18)
  have h20 : ¬ p false 3 4 := fun t => c742 h h19 h0 h7 t h10 h5
  have h21 : ¬ p false 0 4 := fun t => c440 h t h14 h0 h19 h5 h10
  have h22 : ¬ p false 1 3 := fun t => c790 h h19 t h7 h17 h10 h5
  have h23 : ¬ p false 0 1 := fun t => c428 h h14 t h19 h5 h10 h17
  have h24 : p true 3 4 := Classical.byContradiction (fun t => c16 h h20 t)
  have h25 : p false 3 6 := Classical.byContradiction (fun t => c968 h h23 h21 _x5 _x6 h22 h20 _x17 t)
  have h26 : ¬ p true 1 5 := fun t => c613 h h2 h11 t _x30 h24 h3
  have h27 : ¬ p false 1 5 := fun t => c750 h t h0 h7 h25 h13 h10
  exact c10 h h27 h26
theorem c6500 (_x11 : p false 1 6) (_x14 : p false 2 5) (_x7 : p false 1 2) (_x39 : p true 3 6) (_x21 : p false 5 6) (_x19 : p false 4 5) (_x20 : p false 4 6) (_x30 : p true 1 4) (_x5 : ¬ p false 0 5) (_x12 : p false 2 3) (_x2 : p false 0 2) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h2 : ¬ p false 3 4 := fun t => c742 h _x11 _x7 _x12 t _x19 _x21
  have h3 : ¬ p false 0 4 := fun t => c440 h t _x2 _x7 _x11 _x21 _x19
  have h4 : ¬ p false 0 1 := fun t => c424 h _x2 t _x11 _x20 _x19 _x14
  have h5 : ¬ p false 1 3 := fun t => c794 h _x11 t _x12 _x14 _x19 _x20
  have h6 : p true 3 4 := Classical.byContradiction (fun t => c16 h h2 t)
  have h7 : p false 3 6 := Classical.byContradiction (fun t => c968 h h4 h3 _x5 _x6 h5 h2 _x17 t)
  have h8 : ¬ p true 1 5 := fun t => c613 h h1 h0 t _x30 h6 _x39
  have h9 : ¬ p false 1 5 := fun t => c750 h t _x7 _x12 h7 _x20 _x19
  exact c10 h h9 h8
theorem c6501 (_x28 : ¬ p true 1 2) (_x42 : ¬ p true 5 6) (_x33 : ¬ p true 2 3) (_x30 : p true 1 4) (_x5 : ¬ p false 0 5) (_x22 : p true 0 1) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h2 : p true 3 6 := Classical.byContradiction (fun t => c6497 h t _x42 _x33 _x30 _x5 _x22 _x17 _x6 _x29)
  have h3 : ¬ p true 4 5 := fun t => c519 h h1 _x22 _x30 t h0 h2
  have h4 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h5 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h6 : p false 2 3 := Classical.byContradiction (fun t => c6384 h t _x17 _x6 _x29)
  have h7 : ¬ p false 0 3 := fun t => c6490 h t _x22 _x17 _x6 _x29
  have h8 : p true 0 3 := Classical.byContradiction (fun t => c3 h h7 t)
  have h9 : p false 4 5 := Classical.byContradiction (fun t => c6495 h t _x30 _x5 h8 _x22 h6 h5 _x17 h1 _x29)
  have h10 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h11 : ¬ p true 4 6 := fun t => c615 h h1 h10 h0 _x29 _x30 t
  have h12 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h11)
  have h13 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h5)
  have h14 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h15 : ¬ p true 2 5 := fun t => c6499 h t _x28 _x42 _x33 _x30 _x5 _x22 _x17 _x6 _x29
  have h16 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h15)
  have h17 : ¬ p false 1 6 := fun t => c6500 h t h16 h14 h2 h4 h9 h12 _x30 _x5 h6 h13 _x17 _x6
  have h18 : p true 1 6 := Classical.byContradiction (fun t => c11 h h17 t)
  have h19 : ¬ p true 0 4 := fun t => c593 h h10 t _x30 h18 h2 h0
  have h20 : ¬ p true 3 4 := fun t => c617 h h1 h10 h0 t _x30 h18
  exact c1508 h h5 _x28 _x33 h15 h19 h20 h3 h11
theorem c6502 (_x32 : p true 1 6) (_x36 : ¬ p true 2 6) (_x35 : ¬ p true 2 5) (_x40 : ¬ p true 4 5) (_x39 : p true 3 6) (_x33 : ¬ p true 2 3) (_x41 : ¬ p true 4 6) (_x30 : p true 1 4) (_x26 : p true 0 5) (_x23 : ¬ p true 0 2) (_x38 : p true 3 5) (_x27 : p true 0 6) : False := by
  have h0 : ¬ p true 0 4 := fun t => c593 h _x26 t _x30 _x32 _x39 _x38
  have h1 : ¬ p true 3 4 := fun t => c617 h _x27 _x26 _x38 t _x30 _x32
  exact c1493 h _x23 _x33 _x35 _x36 h0 h1 _x40 _x41
theorem c6503 (_x37 : ¬ p true 3 4) (_x11 : p false 1 6) (_x36 : ¬ p true 2 6) (_x35 : ¬ p true 2 5) (_x40 : ¬ p true 4 5) (_x39 : p true 3 6) (_x33 : ¬ p true 2 3) (_x19 : p false 4 5) (_x41 : ¬ p true 4 6) (_x30 : p true 1 4) (_x12 : p false 2 3) (_x23 : ¬ p true 0 2) (_x38 : p true 3 5) (_x27 : p true 0 6) : False := by
  have h0 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c1493 h _x23 _x33 _x35 _x36 t _x37 _x40 _x41)
  have h3 : ¬ p false 1 5 := fun t => c860 h _x11 t _x19 h1 _x12 h0
  have h4 : ¬ p true 1 5 := fun t => c591 h _x27 h2 _x30 t _x38 _x39
  exact c10 h h3 h4
theorem c6504 (_x42 : ¬ p true 5 6) (_x33 : ¬ p true 2 3) (_x30 : p true 1 4) (_x5 : ¬ p false 0 5) (_x22 : p true 0 1) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h1 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h2 : p false 2 3 := Classical.byContradiction (fun t => c6384 h t _x17 _x6 _x29)
  have h3 : ¬ p false 0 3 := fun t => c6490 h t _x22 _x17 _x6 _x29
  have h4 : p true 0 3 := Classical.byContradiction (fun t => c3 h h3 t)
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c6495 h t _x30 _x5 h4 _x22 h2 h1 _x17 h0 _x29)
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h7 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h8 : ¬ p true 4 6 := fun t => c615 h h0 h7 h6 _x29 _x30 t
  have h9 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h8)
  have h10 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h1)
  have h11 : p true 3 6 := Classical.byContradiction (fun t => c6497 h t _x42 _x33 _x30 _x5 _x22 _x17 _x6 _x29)
  have h12 : ¬ p true 4 5 := fun t => c519 h h0 _x22 _x30 t h6 h11
  have h13 : p true 1 2 := Classical.byContradiction (fun t => c6501 h t _x42 _x33 _x30 _x5 _x22 _x17 _x6 _x29)
  have h14 : ¬ p true 2 5 := fun t => c267 h h0 _x22 h13 t h6 h11
  have h15 : ¬ p true 2 6 := fun t => c379 h h0 h7 h6 _x29 h13 t
  have h16 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h14)
  have h17 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h15)
  have h18 : ¬ p true 1 6 := fun t => c6502 h t h15 h14 h12 h11 _x33 h8 _x30 h7 h1 h6 h0
  have h19 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h18)
  have h20 : ¬ p false 1 3 := fun t => c794 h h19 t h2 h16 h5 h9
  have h21 : p true 3 4 := Classical.byContradiction (fun t => c6503 h t h19 h15 h14 h12 h11 _x33 h5 h8 _x30 h2 h1 h6 h0)
  have h22 : ¬ p true 2 4 := fun t => c27 h h7 _x22 h13 t h21 h6
  have h23 : ¬ p true 1 5 := fun t => c613 h h0 h7 t _x30 h21 h11
  have h24 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h22)
  have h25 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h23)
  have h26 : ¬ p false 0 4 := fun t => c460 h t h10 h17 h19 h25 h5
  have h27 : ¬ p false 3 4 := fun t => c860 h h19 h25 h5 t h2 h17
  have h28 : ¬ p false 3 6 := fun t => c858 h h19 h25 h5 h24 h2 t
  exact c5585 h h26 _x6 _x17 _x5 h28 h20 h25 h9 h27 h5 h17
theorem c6505 (_x28 : p true 1 2) (_x39 : p true 3 6) (_x40 : ¬ p true 4 5) (_x37 : ¬ p true 3 4) (_x25 : ¬ p true 0 4) (_x42 : p true 5 6) (_x33 : ¬ p true 2 3) (_x41 : ¬ p true 4 6) (_x24 : p true 0 3) (_x22 : p true 0 1) (_x23 : ¬ p true 0 2) (_x38 : p true 3 5) (_x27 : p true 0 6) : False := by
  have h0 : ¬ p true 2 5 := fun t => c267 h _x27 _x22 _x28 t _x38 _x39
  have h1 : ¬ p true 2 6 := fun t => c273 h _x24 _x22 _x28 t _x42 _x38
  exact c1493 h _x23 _x33 h0 h1 _x25 _x37 _x40 _x41
theorem c6506 (_x28 : ¬ p true 1 2) (_x40 : ¬ p true 4 5) (_x37 : ¬ p true 3 4) (_x25 : ¬ p true 0 4) (_x33 : ¬ p true 2 3) (_x41 : ¬ p true 4 6) (_x22 : p true 0 1) (_x23 : ¬ p true 0 2) (_x38 : p true 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c1508 h _x23 _x28 _x33 t _x25 _x37 _x40 _x41)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c1503 h _x23 _x28 _x33 t _x25 _x37 _x40 _x41)
  exact c279 h _x27 _x22 _x29 _x38 h0 h1
theorem c6507 (_x33 : ¬ p true 2 3) (_x30 : p true 1 4) (_x5 : ¬ p false 0 5) (_x22 : p true 0 1) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h3 : ¬ p true 4 6 := fun t => c615 h h2 h1 h0 _x29 _x30 t
  have h4 : ¬ p false 0 3 := fun t => c6490 h t _x22 _x17 _x6 _x29
  have h5 : p true 0 3 := Classical.byContradiction (fun t => c3 h h4 t)
  have h6 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h7 : p true 5 6 := Classical.byContradiction (fun t => c6504 h t _x33 _x30 _x5 _x22 _x17 _x6 _x29)
  have h8 : ¬ p true 0 4 := fun t => c587 h h2 t _x30 _x29 h0 h7
  have h9 : ¬ p true 3 4 := fun t => c515 h h2 _x22 _x30 t h0 h7
  have h10 : ¬ p true 4 5 := fun t => c551 h h2 h5 _x29 _x30 t h7
  have h11 : p true 1 2 := Classical.byContradiction (fun t => c6506 h t h10 h9 h8 _x33 h3 _x22 h6 h0 h2 _x29)
  have h12 : ¬ p true 2 5 := fun t => c347 h h2 h5 _x29 h11 t h7
  have h13 : ¬ p true 2 6 := fun t => c273 h h5 _x22 h11 t h7 h0
  exact c1493 h h6 _x33 h12 h13 h8 h9 h10 h3
theorem c6508 (_x42 : p true 5 6) (_x33 : p true 2 3) (_x30 : p true 1 4) (_x26 : p true 0 5) (_x24 : p true 0 3) (_x22 : p true 0 1) (_x23 : ¬ p true 0 2) (_x38 : p true 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 4 6 := fun t => c615 h _x27 _x26 _x38 _x29 _x30 t
  have h1 : ¬ p true 2 5 := fun t => c275 h _x27 _x22 _x29 _x33 t _x42
  have h2 : ¬ p true 1 2 := fun t => c263 h _x27 _x22 t _x33 _x38 _x42
  have h3 : ¬ p true 2 6 := fun t => c277 h _x26 _x22 _x29 _x33 t _x42
  have h4 : ¬ p true 0 4 := fun t => c587 h _x27 t _x30 _x29 _x38 _x42
  have h5 : ¬ p true 3 4 := fun t => c515 h _x27 _x22 _x30 t _x38 _x42
  have h6 : ¬ p true 4 5 := fun t => c551 h _x27 _x24 _x29 _x30 t _x42
  exact c1498 h _x23 h2 h1 h3 h4 h5 h6 h0
theorem c6509 (_x37 : ¬ p true 3 4) (_x35 : ¬ p true 2 5) (_x28 : ¬ p true 1 2) (_x21 : p false 5 6) (_x33 : p true 2 3) (_x19 : p false 4 5) (_x41 : ¬ p true 4 6) (_x30 : p true 1 4) (_x26 : p true 0 5) (_x24 : p true 0 3) (_x22 : p true 0 1) (_x12 : p false 2 3) (_x23 : ¬ p true 0 2) (_x38 : p true 3 5) (_x27 : p true 0 6) : False := by
  have h0 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h1 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h4 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h5 : ¬ p false 1 6 := fun t => c742 h t h1 _x12 h4 _x19 _x21
  have h6 : ¬ p false 1 5 := fun t => c744 h t h1 _x12 h4 h2 _x21
  have h7 : p true 1 6 := Classical.byContradiction (fun t => c11 h h5 t)
  have h8 : p true 1 5 := Classical.byContradiction (fun t => c10 h h6 t)
  have h9 : ¬ p true 4 5 := fun t => c575 h _x27 _x24 _x38 t _x30 h7
  have h10 : ¬ p true 2 6 := fun t => c299 h _x26 _x22 h7 t _x33 _x38
  have h11 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h10)
  have h12 : p true 0 4 := Classical.byContradiction (fun t => c1498 h _x23 _x28 _x35 h10 t _x37 h9 _x41)
  have h13 : p false 0 4 := Classical.byContradiction (fun t => c5633 h h8 h0 _x30 t h4 _x19 h11 _x24 h1 _x12 _x38)
  have h14 : ¬ p true 3 6 := fun t => c593 h _x26 h12 _x30 h7 t _x38
  have h15 : ¬ p false 3 6 := fun t => c632 h h13 h3 _x12 t _x21 _x19
  exact c18 h h15 h14
theorem c6510 (_x35 : ¬ p true 2 5) (_x28 : ¬ p true 1 2) (_x42 : ¬ p true 5 6) (_x33 : p true 2 3) (_x19 : p false 4 5) (_x41 : ¬ p true 4 6) (_x30 : p true 1 4) (_x5 : ¬ p false 0 5) (_x24 : p true 0 3) (_x22 : p true 0 1) (_x12 : p false 2 3) (_x23 : ¬ p true 0 2) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h4 : ¬ p true 2 4 := fun t => c47 h h3 _x22 _x30 t _x33 h2
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h6 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h7 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h8 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h9 : p true 3 4 := Classical.byContradiction (fun t => c6509 h t _x35 _x28 h1 _x33 _x19 _x41 _x30 h3 _x24 _x22 _x12 _x23 h2 h7)
  have h10 : ¬ p true 1 6 := fun t => c617 h h7 h3 h2 h9 _x30 t
  have h11 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h10)
  have h12 : p true 3 6 := Classical.byContradiction (fun t => c1597 h _x23 _x28 h4 _x35 h10 t _x41 _x42)
  exact c6500 h h11 h8 h0 h12 h1 _x19 h5 _x30 _x5 _x12 h6 _x17 _x6
theorem c6511 (_x35 : p true 2 5) (_x42 : ¬ p true 5 6) (_x33 : p true 2 3) (_x30 : p true 1 4) (_x26 : p true 0 5) (_x24 : p true 0 3) (_x22 : p true 0 1) (_x2 : p false 0 2) (_x38 : p true 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h1 : ¬ p true 2 4 := fun t => c47 h _x26 _x22 _x30 t _x33 _x38
  have h2 : ¬ p true 4 6 := fun t => c615 h _x27 _x26 _x38 _x29 _x30 t
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h2)
  have h4 : ¬ p true 2 6 := fun t => c279 h _x27 _x22 _x29 _x38 _x35 t
  have h5 : ¬ p true 0 4 := fun t => c133 h _x26 t _x30 _x29 _x33 _x35
  have h6 : ¬ p true 3 4 := fun t => c51 h _x26 _x22 _x30 t _x33 _x35
  have h7 : ¬ p true 1 6 := fun t => c377 h _x27 _x26 _x35 _x33 _x29 t
  have h8 : ¬ p true 4 5 := fun t => c55 h _x24 _x22 _x30 t _x35 _x33
  have h9 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h5)
  have h10 : p true 3 6 := Classical.byContradiction (fun t => c1842 h h5 h1 h6 h8 h7 h4 t _x42)
  exact c6296 h h10 h3 h0 _x22 h9 _x35 _x33 _x2 _x38 _x27
theorem c6512 (_x30 : p true 1 4) (_x5 : ¬ p false 0 5) (_x22 : p true 0 1) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h1 : ¬ p false 0 3 := fun t => c6490 h t _x22 _x17 _x6 _x29
  have h2 : p true 0 3 := Classical.byContradiction (fun t => c3 h h1 t)
  have h3 : p false 2 3 := Classical.byContradiction (fun t => c6384 h t _x17 _x6 _x29)
  have h4 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h5 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h4)
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h7 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h8 : ¬ p true 4 6 := fun t => c615 h h7 h0 h6 _x29 _x30 t
  have h9 : p false 4 5 := Classical.byContradiction (fun t => c6495 h t _x30 _x5 h2 _x22 h3 h4 _x17 h7 _x29)
  have h10 : p true 2 3 := Classical.byContradiction (fun t => c6507 h t _x30 _x5 _x22 _x17 _x6 _x29)
  have h11 : ¬ p true 5 6 := fun t => c6508 h t h10 _x30 h0 h2 _x22 h4 h6 h7 _x29
  have h12 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h11)
  have h13 : ¬ p true 2 5 := fun t => c6511 h t h11 h10 _x30 h0 h2 _x22 h5 h6 h7 _x29
  have h14 : p true 1 2 := Classical.byContradiction (fun t => c6510 h h13 t h11 h10 h9 h8 _x30 _x5 h2 _x22 h3 h4 _x17 _x6)
  have h15 : ¬ p true 1 6 := fun t => c381 h h7 h0 h6 h10 h14 t
  have h16 : ¬ p true 2 6 := fun t => c379 h h7 h0 h6 _x29 h14 t
  have h17 : ¬ p true 0 4 := fun t => c131 h h0 t _x30 h14 h10 h6
  have h18 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h15)
  have h19 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h16)
  have h20 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h17)
  have h21 : ¬ p false 1 5 := fun t => c460 h h20 h5 h19 h18 t h9
  have h22 : ¬ p false 3 6 := fun t => c632 h h20 h5 h3 t h12 h9
  have h23 : p true 1 5 := Classical.byContradiction (fun t => c10 h h21 t)
  have h24 : p true 3 6 := Classical.byContradiction (fun t => c18 h h22 t)
  exact c371 h h7 h0 h23 h14 h10 h24
theorem c6513 (_x14 : p false 2 5) (_x28 : p true 1 2) (_x20 : p false 4 6) (_x21 : p false 5 6) (_x33 : p true 2 3) (_x9 : p false 1 4) (_x5 : ¬ p false 0 5) (_x22 : p true 0 1) (_x12 : p false 2 3) (_x2 : p false 0 2) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : ¬ p true 1 6 := fun t => c381 h h0 h1 h2 _x33 _x28 t
  have h4 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h3)
  have h5 : ¬ p false 1 3 := fun t => c796 h _x9 t _x12 _x14 _x21 _x20
  have h6 : ¬ p false 0 1 := fun t => c404 h _x2 t _x9 _x20 _x21 _x14
  have h7 : ¬ p false 0 4 := fun t => c456 h t _x2 _x14 _x21 h4 _x9
  have h8 : ¬ p false 3 4 := fun t => c834 h h4 _x9 t _x12 _x14 _x21
  have h9 : p true 0 4 := Classical.byContradiction (fun t => c4 h h7 t)
  have h10 : p false 3 6 := Classical.byContradiction (fun t => c968 h h6 h7 _x5 _x6 h5 h8 _x17 t)
  have h11 : ¬ p true 4 5 := fun t => c25 h h9 _x22 _x28 _x33 h2 t
  have h12 : ¬ p false 4 5 := fun t => c842 h h4 _x9 t _x14 _x12 h10
  exact c19 h h12 h11
theorem c6514 (_x28 : p true 1 2) (_x20 : p false 4 6) (_x42 : ¬ p true 5 6) (_x33 : p true 2 3) (_x5 : ¬ p false 0 5) (_x22 : p true 0 1) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h1 : ¬ p true 1 4 := fun t => c6512 h t _x5 _x22 _x17 _x6 _x29
  have h2 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h1)
  have h3 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h4 : p false 2 3 := Classical.byContradiction (fun t => c6384 h t _x17 _x6 _x29)
  have h5 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h6 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h5)
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h8 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h9 : ¬ p true 1 6 := fun t => c381 h h8 h3 h7 _x33 _x28 t
  have h10 : ¬ p true 2 6 := fun t => c379 h h8 h3 h7 _x29 _x28 t
  have h11 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h9)
  have h12 : ¬ p false 2 5 := fun t => c6513 h t _x28 _x20 h0 _x33 h2 _x5 _x22 h4 h6 _x17 _x6
  have h13 : p true 2 5 := Classical.byContradiction (fun t => c14 h h12 t)
  have h14 : ¬ p true 3 6 := fun t => c267 h h8 _x22 _x28 h13 h7 t
  have h15 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h14)
  have h16 : ¬ p false 0 4 := fun t => c208 h t h6 h4 h15 h11 h2
  have h17 : p true 0 4 := Classical.byContradiction (fun t => c4 h h16 t)
  have h18 : ¬ p true 4 5 := fun t => c25 h h17 _x22 _x28 _x33 h7 t
  have h19 : ¬ p true 2 4 := fun t => c135 h h3 h17 t _x28 _x29 h7
  have h20 : ¬ p true 3 4 := fun t => c31 h h17 _x22 _x28 h13 h7 t
  exact c1837 h h1 h19 h20 h18 h9 h10 h14 _x42
theorem c6515 (_x19 : p false 4 5) (_x11 : p false 1 6) (_x15 : p false 2 6) (_x7 : p false 1 2) (_x21 : p false 5 6) (_x9 : p false 1 4) (_x5 : ¬ p false 0 5) (_x12 : p false 2 3) (_x2 : p false 0 2) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) : False := by
  have h0 : ¬ p false 1 3 := fun t => c800 h _x9 t _x12 _x15 _x21 _x19
  have h1 : ¬ p false 0 1 := fun t => c400 h _x2 t _x9 _x19 _x21 _x15
  have h2 : ¬ p false 3 6 := fun t => c752 h _x9 _x7 _x12 t _x21 _x19
  have h3 : ¬ p false 0 4 := fun t => c440 h t _x2 _x7 _x11 _x21 _x19
  have h4 : ¬ p false 3 4 := fun t => c742 h _x11 _x7 _x12 t _x19 _x21
  exact c968 h h1 h3 _x5 _x6 h0 h4 _x17 h2
theorem c6516 (_x35 : p true 2 5) (_x7 : p false 1 2) (_x20 : p false 4 6) (_x21 : p false 5 6) (_x33 : p true 2 3) (_x5 : ¬ p false 0 5) (_x22 : p true 0 1) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 1 4 := fun t => c6512 h t _x5 _x22 _x17 _x6 _x29
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h0)
  have h2 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h3 : p false 2 3 := Classical.byContradiction (fun t => c6384 h t _x17 _x6 _x29)
  have h4 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h5 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h4)
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h7 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h8 : ¬ p true 2 6 := fun t => c279 h h7 _x22 _x29 h6 _x35 t
  have h9 : ¬ p true 1 6 := fun t => c377 h h7 h2 _x35 _x33 _x29 t
  have h10 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h8)
  have h11 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h9)
  have h12 : ¬ p false 4 5 := fun t => c6515 h t h11 h10 _x7 _x21 h1 _x5 h3 h5 _x17 _x6
  have h13 : p true 4 5 := Classical.byContradiction (fun t => c19 h h12 t)
  have h14 : ¬ p true 0 4 := fun t => c37 h t _x22 _x29 _x33 _x35 h13
  have h15 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h14)
  have h16 : ¬ p true 3 6 := fun t => c6296 h t _x20 _x21 _x22 h15 _x35 _x33 h5 h6 h7
  have h17 : ¬ p false 3 6 := fun t => c208 h h15 h5 h3 t h11 h1
  exact c18 h h17 h16
theorem c6517 (_x40 : p true 4 5) (_x36 : ¬ p true 2 6) (_x32 : p true 1 6) (_x31 : p true 1 5) (_x35 : ¬ p true 2 5) (_x28 : ¬ p true 1 2) (_x41 : ¬ p true 4 6) (_x30 : ¬ p true 1 4) (_x24 : p true 0 3) (_x23 : ¬ p true 0 2) (_x38 : p true 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 4 := fun t => c605 h _x27 t _x40 _x38 _x29 _x32
  have h1 : ¬ p true 3 4 := fun t => c567 h _x27 _x24 t _x40 _x31 _x32
  exact c1500 h _x23 _x28 _x35 _x36 h0 _x30 h1 _x41
theorem c6518 (_x36 : ¬ p true 2 6) (_x32 : p true 1 6) (_x29 : p true 1 3) (_x31 : p true 1 5) (_x35 : ¬ p true 2 5) (_x28 : ¬ p true 1 2) (_x41 : ¬ p true 4 6) (_x30 : ¬ p true 1 4) (_x24 : p true 0 3) (_x23 : ¬ p true 0 2) (_x38 : p true 3 5) (_x27 : p true 0 6) : False := by
  have h0 : ¬ p true 4 5 := fun t => c6517 h t _x36 _x32 _x31 _x35 _x28 _x41 _x30 _x24 _x23 _x38 _x27 _x29
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c1499 h _x23 _x28 _x35 _x36 t _x30 h0 _x41)
  have h2 : p true 3 4 := Classical.byContradiction (fun t => c1497 h _x23 _x28 _x35 _x36 _x30 t h0 _x41)
  exact c599 h _x27 h1 h2 _x38 _x31 _x32
theorem c6519 (_x4 : p false 0 4) (_x35 : ¬ p true 2 5) (_x28 : ¬ p true 1 2) (_x41 : ¬ p true 4 6) (_x21 : p false 5 6) (_x33 : p true 2 3) (_x30 : ¬ p true 1 4) (_x26 : p true 0 5) (_x24 : p true 0 3) (_x23 : ¬ p true 0 2) (_x38 : p true 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h1 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h3 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h4 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h5 : ¬ p false 1 5 := fun t => c436 h _x4 h4 h1 t _x21 h2
  have h6 : ¬ p false 1 6 := fun t => c456 h _x4 h4 h0 _x21 t h3
  have h7 : p true 1 5 := Classical.byContradiction (fun t => c10 h h5 t)
  have h8 : p true 1 6 := Classical.byContradiction (fun t => c11 h h6 t)
  have h9 : ¬ p true 2 6 := fun t => c373 h _x27 _x26 h7 _x29 _x33 t
  exact c6518 h h9 h8 _x29 h7 _x35 _x28 _x41 _x30 _x24 _x23 _x38 _x27
theorem c6520 (_x32 : p true 1 6) (_x28 : ¬ p true 1 2) (_x41 : ¬ p true 4 6) (_x21 : p false 5 6) (_x33 : p true 2 3) (_x5 : ¬ p false 0 5) (_x22 : p true 0 1) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h3 : ¬ p false 0 3 := fun t => c6490 h t _x22 _x17 _x6 _x29
  have h4 : p true 0 3 := Classical.byContradiction (fun t => c3 h h3 t)
  have h5 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h6 : ¬ p true 1 4 := fun t => c6512 h t _x5 _x22 _x17 _x6 _x29
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h8 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h9 : ¬ p true 2 5 := fun t => c6516 h t h8 h7 _x21 _x33 _x5 _x22 _x17 _x6 _x29
  have h10 : ¬ p false 0 4 := fun t => c6519 h t h9 _x28 _x41 _x21 _x33 h6 h5 h4 h2 h1 h0 _x29
  have h11 : p true 0 4 := Classical.byContradiction (fun t => c4 h h10 t)
  have h12 : p false 2 3 := Classical.byContradiction (fun t => c6384 h t _x17 _x6 _x29)
  have h13 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h6)
  have h14 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h9)
  have h15 : ¬ p false 1 3 := fun t => c796 h h13 t h12 h14 _x21 h7
  have h16 : ¬ p true 2 6 := fun t => c299 h h5 _x22 _x32 t _x33 h1
  have h17 : ¬ p true 2 4 := fun t => c257 h h0 h11 t _x33 _x29 _x32
  have h18 : ¬ p true 4 5 := fun t => c605 h h0 h11 t h1 _x29 _x32
  have h19 : ¬ p true 1 5 := fun t => c6518 h h16 _x32 _x29 t h9 _x28 _x41 h6 h4 h2 h1 h0
  have h20 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h17)
  have h21 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h18)
  have h22 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h19)
  have h23 : ¬ p false 3 6 := fun t => c752 h h13 h8 h12 t _x21 h21
  have h24 : ¬ p false 3 4 := fun t => c744 h h22 h8 h12 t h7 _x21
  exact c5539 h _x5 _x6 h10 h24 h23 h22 h15 _x17 h7 _x21 h20
theorem c6521 (_x41 : ¬ p true 4 6) (_x42 : ¬ p true 5 6) (_x33 : p true 2 3) (_x5 : ¬ p false 0 5) (_x22 : p true 0 1) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h1 : ¬ p true 1 4 := fun t => c6512 h t _x5 _x22 _x17 _x6 _x29
  have h2 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h1)
  have h3 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h4 : ¬ p false 0 3 := fun t => c6490 h t _x22 _x17 _x6 _x29
  have h5 : p true 0 3 := Classical.byContradiction (fun t => c3 h h4 t)
  have h6 : p false 2 3 := Classical.byContradiction (fun t => c6384 h t _x17 _x6 _x29)
  have h7 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h8 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h7)
  have h9 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h10 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h11 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h12 : ¬ p true 1 2 := fun t => c6514 h t h11 _x42 _x33 _x5 _x22 _x17 _x6 _x29
  have h13 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h12)
  have h14 : ¬ p true 2 5 := fun t => c6516 h t h13 h11 h0 _x33 _x5 _x22 _x17 _x6 _x29
  have h15 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h14)
  have h16 : ¬ p false 1 3 := fun t => c796 h h2 t h6 h15 h0 h11
  have h17 : ¬ p false 0 1 := fun t => c404 h h8 t h2 h11 h0 h15
  have h18 : ¬ p false 0 4 := fun t => c6519 h t h14 h12 _x41 h0 _x33 h1 h3 h5 h7 h9 h10 _x29
  have h19 : ¬ p true 1 6 := fun t => c6520 h t h12 _x41 h0 _x33 _x5 _x22 _x17 _x6 _x29
  have h20 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h19)
  have h21 : ¬ p false 3 4 := fun t => c834 h h20 h2 t h6 h15 h0
  have h22 : p true 3 4 := Classical.byContradiction (fun t => c16 h h21 t)
  have h23 : p false 3 6 := Classical.byContradiction (fun t => c968 h h17 h18 _x5 _x6 h16 h21 _x17 t)
  have h24 : ¬ p false 4 5 := fun t => c842 h h20 h2 t h15 h6 h23
  have h25 : ¬ p false 1 5 := fun t => c848 h t h2 h11 h23 h6 h15
  have h26 : p true 4 5 := Classical.byContradiction (fun t => c19 h h24 t)
  have h27 : p true 1 5 := Classical.byContradiction (fun t => c10 h h25 t)
  have h28 : ¬ p true 2 4 := fun t => c35 h h3 _x22 _x29 _x33 t h26
  have h29 : ¬ p true 3 6 := fun t => c531 h h10 _x22 h27 h26 h22 t
  exact c6234 h h29 h2 h28 h14 h19 h12 h26 _x41 h0 _x22 h15 h7 h10 _x29
theorem c6522 (_x11 : p false 1 6) (_x18 : ¬ p false 3 6) (_x7 : p false 1 2) (_x13 : p false 2 4) (_x19 : p false 4 5) (_x21 : p false 5 6) (_x5 : ¬ p false 0 5) (_x12 : p false 2 3) (_x2 : p false 0 2) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) : False := by
  have h0 : ¬ p false 0 4 := fun t => c440 h t _x2 _x7 _x11 _x21 _x19
  have h1 : ¬ p false 3 4 := fun t => c742 h _x11 _x7 _x12 t _x19 _x21
  have h2 : ¬ p false 1 3 := fun t => c790 h _x11 t _x12 _x13 _x19 _x21
  have h3 : ¬ p false 0 1 := fun t => c428 h _x2 t _x11 _x21 _x19 _x13
  exact c968 h h3 h0 _x5 _x6 h2 h1 _x17 _x18
theorem c6523 (_x28 : ¬ p true 1 2) (_x42 : ¬ p true 5 6) (_x33 : p true 2 3) (_x5 : ¬ p false 0 5) (_x22 : p true 0 1) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c6521 h t _x42 _x33 _x5 _x22 _x17 _x6 _x29)
  have h2 : ¬ p true 2 4 := fun t => c155 h h0 _x22 _x29 _x33 t h1
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h2)
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h5 : ¬ p true 4 5 := fun t => c507 h h0 _x22 _x29 h4 t h1
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h5)
  have h7 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h8 : ¬ p true 1 4 := fun t => c6512 h t _x5 _x22 _x17 _x6 _x29
  have h9 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h8)
  have h10 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h11 : p false 2 3 := Classical.byContradiction (fun t => c6384 h t _x17 _x6 _x29)
  have h12 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h13 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h12)
  have h14 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h15 : ¬ p false 3 6 := fun t => c752 h h9 h14 h11 t h7 h6
  have h16 : ¬ p false 1 6 := fun t => c6522 h t h15 h14 h3 h6 h7 _x5 h11 h13 _x17 _x6
  have h17 : p true 1 6 := Classical.byContradiction (fun t => c11 h h16 t)
  have h18 : ¬ p true 2 6 := fun t => c299 h h10 _x22 h17 t _x33 h4
  have h19 : ¬ p true 0 4 := fun t => c607 h h10 t h1 h17 _x29 h4
  have h20 : ¬ p true 3 4 := fun t => c543 h h10 _x22 h17 h1 t h4
  have h21 : ¬ p true 2 5 := fun t => c377 h h0 h10 t _x33 _x29 h17
  exact c1501 h h12 _x28 h21 h18 h19 h8 h20 h5
theorem c6524 (_x42 : ¬ p true 5 6) (_x33 : p true 2 3) (_x5 : ¬ p false 0 5) (_x22 : p true 0 1) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 1 4 := fun t => c6512 h t _x5 _x22 _x17 _x6 _x29
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h0)
  have h2 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h3 : p false 2 3 := Classical.byContradiction (fun t => c6384 h t _x17 _x6 _x29)
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h5 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h6 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h7 : p true 4 6 := Classical.byContradiction (fun t => c6521 h t _x42 _x33 _x5 _x22 _x17 _x6 _x29)
  have h8 : ¬ p true 4 5 := fun t => c507 h h5 _x22 _x29 h4 t h7
  have h9 : ¬ p true 2 4 := fun t => c155 h h5 _x22 _x29 _x33 t h7
  have h10 : p true 1 2 := Classical.byContradiction (fun t => c6523 h t _x42 _x33 _x5 _x22 _x17 _x6 _x29)
  have h11 : ¬ p true 1 6 := fun t => c381 h h5 h2 h4 _x33 h10 t
  have h12 : ¬ p true 3 4 := fun t => c143 h h5 _x22 h10 _x33 t h7
  have h13 : ¬ p true 2 6 := fun t => c379 h h5 h2 h4 _x29 h10 t
  have h14 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h11)
  have h15 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h12)
  have h16 : p true 3 6 := Classical.byContradiction (fun t => c1837 h h0 h9 h12 h8 h11 h13 t _x42)
  have h17 : ¬ p false 2 5 := fun t => c834 h h14 h1 h15 h3 t h6
  have h18 : ¬ p true 2 5 := fun t => c267 h h5 _x22 h10 t h4 h16
  exact c14 h h17 h18
theorem c6525 (_x11 : p false 1 6) (_x21 : p false 5 6) (_x33 : p true 2 3) (_x5 : ¬ p false 0 5) (_x22 : p true 0 1) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h1 : p true 5 6 := Classical.byContradiction (fun t => c6524 h t _x33 _x5 _x22 _x17 _x6 _x29)
  have h2 : ¬ p true 2 6 := fun t => c277 h h0 _x22 _x29 _x33 t h1
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h2)
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h6 : ¬ p true 1 2 := fun t => c263 h h4 _x22 t _x33 h5 h1
  have h7 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h6)
  have h8 : ¬ p true 2 5 := fun t => c275 h h4 _x22 _x29 _x33 t h1
  have h9 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h8)
  have h10 : ¬ p true 1 4 := fun t => c6512 h t _x5 _x22 _x17 _x6 _x29
  have h11 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h10)
  have h12 : p false 2 3 := Classical.byContradiction (fun t => c6384 h t _x17 _x6 _x29)
  have h13 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h14 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h13)
  have h15 : ¬ p false 3 4 := fun t => c834 h _x11 h11 t h12 h9 _x21
  have h16 : ¬ p false 4 5 := fun t => c6515 h t _x11 h3 h7 _x21 h11 _x5 h12 h14 _x17 _x6
  have h17 : p true 3 4 := Classical.byContradiction (fun t => c16 h h15 t)
  have h18 : p true 4 5 := Classical.byContradiction (fun t => c19 h h16 t)
  exact c503 h h4 _x22 _x29 h17 h18 h1
theorem c6526 (_x41 : p true 4 6) (_x36 : ¬ p true 2 6) (_x28 : ¬ p true 1 2) (_x35 : ¬ p true 2 5) (_x42 : p true 5 6) (_x30 : ¬ p true 1 4) (_x26 : p true 0 5) (_x22 : p true 0 1) (_x23 : ¬ p true 0 2) (_x38 : p true 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 4 5 := fun t => c507 h _x27 _x22 _x29 _x38 t _x41
  have h1 : ¬ p true 3 4 := fun t => c505 h _x26 _x22 _x29 t _x41 _x42
  have h2 : ¬ p true 0 4 := fun t => c509 h t _x22 _x29 _x38 _x42 _x41
  exact c1501 h _x23 _x28 _x35 _x36 h2 _x30 h1 h0
theorem c6527 (_x21 : p false 5 6) (_x33 : p true 2 3) (_x5 : ¬ p false 0 5) (_x22 : p true 0 1) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h3 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h4 : ¬ p true 1 4 := fun t => c6512 h t _x5 _x22 _x17 _x6 _x29
  have h5 : p true 5 6 := Classical.byContradiction (fun t => c6524 h t _x33 _x5 _x22 _x17 _x6 _x29)
  have h6 : ¬ p true 2 5 := fun t => c275 h h0 _x22 _x29 _x33 t h5
  have h7 : ¬ p true 1 2 := fun t => c263 h h0 _x22 t _x33 h1 h5
  have h8 : ¬ p true 2 6 := fun t => c277 h h3 _x22 _x29 _x33 t h5
  have h9 : ¬ p true 4 6 := fun t => c6526 h t h8 h7 h6 h5 h4 h3 _x22 h2 h1 h0 _x29
  have h10 : ¬ p false 1 6 := fun t => c6525 h t _x21 _x33 _x5 _x22 _x17 _x6 _x29
  have h11 : ¬ p true 1 6 := fun t => c6520 h t h7 h9 _x21 _x33 _x5 _x22 _x17 _x6 _x29
  exact c11 h h10 h11
theorem c6528 (_x40 : ¬ p true 4 5) (_x11 : p false 1 6) (_x41 : ¬ p true 4 6) (_x36 : ¬ p true 2 6) (_x28 : ¬ p true 1 2) (_x35 : ¬ p true 2 5) (_x42 : p true 5 6) (_x30 : ¬ p true 1 4) (_x5 : ¬ p false 0 5) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h3 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h4 : p false 2 3 := Classical.byContradiction (fun t => c6384 h t _x17 _x6 _x29)
  have h5 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h6 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h5)
  have h7 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h8 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h9 : p true 0 4 := Classical.byContradiction (fun t => c1499 h h5 _x28 _x35 _x36 t _x30 _x40 _x41)
  have h10 : p true 3 4 := Classical.byContradiction (fun t => c1497 h h5 _x28 _x35 _x36 _x30 t _x40 _x41)
  have h11 : ¬ p false 3 6 := fun t => c842 h _x11 h3 h8 h2 h4 t
  have h12 : ¬ p false 1 3 := fun t => c794 h _x11 t h4 h2 h8 h0
  have h13 : ¬ p true 1 5 := fun t => c595 h h7 h9 h10 _x29 t _x42
  have h14 : ¬ p false 0 4 := fun t => c5857 h t h6 h0 h2 h3 _x11 h9 h10 h7 _x29
  have h15 : p false 3 4 := Classical.byContradiction (fun t => c2865 h _x17 h8 h11 t h12 _x5 h0 _x6 h2 h14 _x11)
  have h16 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h13)
  exact c860 h _x11 h16 h8 h15 h4 h1
theorem c6529 (_x11 : p false 1 6) (_x33 : p true 2 3) (_x5 : ¬ p false 0 5) (_x22 : p true 0 1) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 5 6 := fun t => c6527 h t _x33 _x5 _x22 _x17 _x6 _x29
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h4 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h5 : ¬ p true 1 4 := fun t => c6512 h t _x5 _x22 _x17 _x6 _x29
  have h6 : p true 5 6 := Classical.byContradiction (fun t => c6524 h t _x33 _x5 _x22 _x17 _x6 _x29)
  have h7 : ¬ p true 2 5 := fun t => c275 h h1 _x22 _x29 _x33 t h6
  have h8 : ¬ p true 1 2 := fun t => c263 h h1 _x22 t _x33 h2 h6
  have h9 : ¬ p true 2 6 := fun t => c277 h h4 _x22 _x29 _x33 t h6
  have h10 : ¬ p true 4 6 := fun t => c6526 h t h9 h8 h7 h6 h5 h4 _x22 h3 h2 h1 _x29
  have h11 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h10)
  have h12 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h7)
  have h13 : p false 2 3 := Classical.byContradiction (fun t => c6384 h t _x17 _x6 _x29)
  have h14 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h3)
  have h15 : p true 4 5 := Classical.byContradiction (fun t => c6528 h t _x11 h10 h9 h8 h7 h6 h5 _x5 _x17 _x6 _x29)
  have h16 : ¬ p true 3 4 := fun t => c503 h h1 _x22 _x29 t h15 h6
  have h17 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h16)
  have h18 : p true 0 4 := Classical.byContradiction (fun t => c1500 h h3 h8 h7 h9 t h5 h16 h10)
  have h19 : ¬ p false 0 1 := fun t => c188 h h14 t _x11 h11 h17 h13
  have h20 : ¬ p false 1 5 := fun t => c850 h _x11 t h12 h13 h17 h11
  have h21 : ¬ p true 1 5 := fun t => c6270 h t h18 h0 h19 h12 _x33 _x17 _x6 _x29
  exact c10 h h20 h21
theorem c6530 (_x40 : p true 4 5) (_x32 : p true 1 6) (_x41 : ¬ p true 4 6) (_x36 : ¬ p true 2 6) (_x28 : ¬ p true 1 2) (_x35 : ¬ p true 2 5) (_x42 : p true 5 6) (_x30 : ¬ p true 1 4) (_x24 : p true 0 3) (_x22 : p true 0 1) (_x23 : ¬ p true 0 2) (_x38 : p true 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 3 4 := fun t => c549 h _x24 _x22 _x32 _x42 _x40 t
  have h1 : ¬ p true 0 4 := fun t => c605 h _x27 t _x40 _x38 _x29 _x32
  exact c1500 h _x23 _x28 _x35 _x36 h1 _x30 h0 _x41
theorem c6531 (_x33 : p true 2 3) (_x5 : ¬ p false 0 5) (_x22 : p true 0 1) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 1 4 := fun t => c6512 h t _x5 _x22 _x17 _x6 _x29
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h2 : ¬ p false 0 3 := fun t => c6490 h t _x22 _x17 _x6 _x29
  have h3 : p true 0 3 := Classical.byContradiction (fun t => c3 h h2 t)
  have h4 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h6 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h7 : p true 5 6 := Classical.byContradiction (fun t => c6524 h t _x33 _x5 _x22 _x17 _x6 _x29)
  have h8 : ¬ p true 2 5 := fun t => c275 h h6 _x22 _x29 _x33 t h7
  have h9 : ¬ p true 1 2 := fun t => c263 h h6 _x22 t _x33 h5 h7
  have h10 : ¬ p true 2 6 := fun t => c277 h h1 _x22 _x29 _x33 t h7
  have h11 : ¬ p true 4 6 := fun t => c6526 h t h10 h9 h8 h7 h0 h1 _x22 h4 h5 h6 _x29
  have h12 : ¬ p false 1 6 := fun t => c6529 h t _x33 _x5 _x22 _x17 _x6 _x29
  have h13 : p true 1 6 := Classical.byContradiction (fun t => c11 h h12 t)
  have h14 : ¬ p true 4 5 := fun t => c6530 h t h13 h11 h10 h9 h8 h7 h0 h3 _x22 h4 h5 h6 _x29
  have h15 : p true 0 4 := Classical.byContradiction (fun t => c1499 h h4 h9 h8 h10 t h0 h14 h11)
  have h16 : p true 3 4 := Classical.byContradiction (fun t => c1497 h h4 h9 h8 h10 h0 t h14 h11)
  exact c597 h h1 h15 h16 _x29 h13 h7
theorem c6532 (_x25 : ¬ p true 0 4) (_x40 : ¬ p true 4 5) (_x41 : ¬ p true 4 6) (_x28 : ¬ p true 1 2) (_x33 : ¬ p true 2 3) (_x30 : ¬ p true 1 4) (_x22 : p true 0 1) (_x23 : ¬ p true 0 2) (_x38 : p true 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c1504 h _x23 _x28 _x33 t _x25 _x30 _x40 _x41)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c1509 h _x23 _x28 _x33 t _x25 _x30 _x40 _x41)
  exact c279 h _x27 _x22 _x29 _x38 h1 h0
theorem c6533 (_x40 : ¬ p true 4 5) (_x42 : p true 5 6) (_x41 : ¬ p true 4 6) (_x28 : ¬ p true 1 2) (_x32 : p true 1 6) (_x33 : ¬ p true 2 3) (_x30 : ¬ p true 1 4) (_x26 : p true 0 5) (_x22 : p true 0 1) (_x23 : ¬ p true 0 2) (_x38 : p true 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c6532 h t _x40 _x41 _x28 _x33 _x30 _x22 _x23 _x38 _x27 _x29)
  have h1 : ¬ p true 3 4 := fun t => c597 h _x26 h0 t _x29 _x32 _x42
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c1502 h _x23 _x28 _x33 t _x30 h1 _x40 _x41)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c1507 h _x23 _x28 _x33 t _x30 h1 _x40 _x41)
  exact c279 h _x27 _x22 _x29 _x38 h3 h2
theorem c6534 (_x42 : p true 5 6) (_x41 : ¬ p true 4 6) (_x28 : ¬ p true 1 2) (_x32 : p true 1 6) (_x33 : ¬ p true 2 3) (_x30 : ¬ p true 1 4) (_x26 : p true 0 5) (_x24 : p true 0 3) (_x22 : p true 0 1) (_x23 : ¬ p true 0 2) (_x38 : p true 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c6533 h t _x42 _x41 _x28 _x32 _x33 _x30 _x26 _x22 _x23 _x38 _x27 _x29)
  have h1 : ¬ p true 3 4 := fun t => c549 h _x24 _x22 _x32 _x42 h0 t
  have h2 : ¬ p true 0 4 := fun t => c605 h _x27 t h0 _x38 _x29 _x32
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c1510 h _x23 _x28 _x33 t h2 _x30 h1 _x41)
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c1505 h _x23 _x28 _x33 t h2 _x30 h1 _x41)
  exact c279 h _x27 _x22 _x29 _x38 h3 h4
theorem c6535 (_x40 : p true 4 5) (_x41 : ¬ p true 4 6) (_x28 : ¬ p true 1 2) (_x32 : p true 1 6) (_x33 : ¬ p true 2 3) (_x30 : ¬ p true 1 4) (_x26 : p true 0 5) (_x22 : p true 0 1) (_x23 : ¬ p true 0 2) (_x38 : p true 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 4 := fun t => c605 h _x27 t _x40 _x38 _x29 _x32
  have h1 : ¬ p true 3 4 := fun t => c621 h _x27 _x26 _x40 t _x29 _x32
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c1505 h _x23 _x28 _x33 t h0 _x30 h1 _x41)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c1510 h _x23 _x28 _x33 t h0 _x30 h1 _x41)
  exact c279 h _x27 _x22 _x29 _x38 h3 h2
theorem c6536 (_x37 : ¬ p true 3 4) (_x40 : ¬ p true 4 5) (_x41 : ¬ p true 4 6) (_x28 : ¬ p true 1 2) (_x33 : ¬ p true 2 3) (_x30 : ¬ p true 1 4) (_x22 : p true 0 1) (_x23 : ¬ p true 0 2) (_x38 : p true 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c1502 h _x23 _x28 _x33 t _x30 _x37 _x40 _x41)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c1507 h _x23 _x28 _x33 t _x30 _x37 _x40 _x41)
  exact c279 h _x27 _x22 _x29 _x38 h1 h0
theorem c6537 (_x15 : p false 2 6) (_x16 : ¬ p false 3 4) (_x4 : ¬ p false 0 4) (_x19 : p false 4 5) (_x21 : p false 5 6) (_x7 : p false 1 2) (_x9 : p false 1 4) (_x5 : ¬ p false 0 5) (_x12 : p false 2 3) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) : False := by
  have h0 : ¬ p false 3 6 := fun t => c752 h _x9 _x7 _x12 t _x21 _x19
  have h1 : ¬ p false 1 3 := fun t => c800 h _x9 t _x12 _x15 _x21 _x19
  exact c5571 h _x4 _x17 _x9 _x5 h1 _x21 h0 _x6 _x16 _x19 _x15 _x7
theorem c6538 (_x41 : ¬ p true 4 6) (_x28 : ¬ p true 1 2) (_x32 : p true 1 6) (_x5 : ¬ p false 0 5) (_x22 : p true 0 1) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h1 : ¬ p true 2 3 := fun t => c6531 h t _x5 _x22 _x17 _x6 _x29
  have h2 : ¬ p true 1 4 := fun t => c6512 h t _x5 _x22 _x17 _x6 _x29
  have h3 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h2)
  have h4 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h5 : ¬ p false 0 3 := fun t => c6490 h t _x22 _x17 _x6 _x29
  have h6 : p true 0 3 := Classical.byContradiction (fun t => c3 h h5 t)
  have h7 : p false 2 3 := Classical.byContradiction (fun t => c6384 h t _x17 _x6 _x29)
  have h8 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h9 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h8)
  have h10 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h11 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h12 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h13 : ¬ p true 5 6 := fun t => c6534 h t _x41 _x28 _x32 h1 h2 h4 h6 _x22 h8 h10 h11 _x29
  have h14 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h13)
  have h15 : ¬ p true 4 5 := fun t => c6535 h t _x41 _x28 _x32 h1 h2 h4 _x22 h8 h10 h11 _x29
  have h16 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h15)
  have h17 : p true 0 4 := Classical.byContradiction (fun t => c6532 h t h15 _x41 _x28 h1 h2 _x22 h8 h10 h11 _x29)
  have h18 : p true 3 4 := Classical.byContradiction (fun t => c6536 h t h15 _x41 _x28 h1 h2 _x22 h8 h10 h11 _x29)
  have h19 : ¬ p true 1 5 := fun t => c599 h h11 h17 h18 h10 t _x32
  have h20 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h19)
  have h21 : ¬ p false 0 4 := fun t => c436 h t h9 h0 h20 h14 h12
  have h22 : ¬ p false 3 4 := fun t => c744 h h20 h0 h7 t h12 h14
  have h23 : ¬ p false 2 6 := fun t => c6537 h t h22 h21 h16 h14 h0 h3 _x5 h7 _x17 _x6
  have h24 : p true 2 6 := Classical.byContradiction (fun t => c15 h h23 t)
  have h25 : ¬ p true 2 4 := fun t => c159 h h11 _x22 _x29 h18 t h24
  have h26 : p false 0 1 := Classical.byContradiction (fun t => c5515 h _x5 h3 h20 h22 h16 h12 t h14 h24 _x22 h0 h7 _x29)
  have h27 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h25)
  exact c416 h h9 h26 h20 h14 h12 h27
theorem c6539 (_x28 : ¬ p true 1 2) (_x32 : p true 1 6) (_x5 : ¬ p false 0 5) (_x22 : p true 0 1) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 2 3 := fun t => c6531 h t _x5 _x22 _x17 _x6 _x29
  have h1 : ¬ p true 1 4 := fun t => c6512 h t _x5 _x22 _x17 _x6 _x29
  have h2 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h3 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h5 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h6 : p true 4 6 := Classical.byContradiction (fun t => c6538 h t _x28 _x32 _x5 _x22 _x17 _x6 _x29)
  have h7 : ¬ p true 4 5 := fun t => c507 h h5 _x22 _x29 h4 t h6
  have h8 : ¬ p true 0 4 := fun t => c607 h h2 t h6 _x32 _x29 h4
  have h9 : ¬ p true 3 4 := fun t => c543 h h2 _x22 _x32 h6 t h4
  have h10 : p true 2 5 := Classical.byContradiction (fun t => c1511 h h3 _x28 h0 t h8 h1 h9 h7)
  have h11 : p true 2 6 := Classical.byContradiction (fun t => c1506 h h3 _x28 h0 t h8 h1 h9 h7)
  exact c279 h h5 _x22 _x29 h4 h10 h11
theorem c6540 (_x41 : p true 4 6) (_x40 : ¬ p true 4 5) (_x35 : ¬ p true 2 5) (_x36 : ¬ p true 2 6) (_x32 : p true 1 6) (_x33 : ¬ p true 2 3) (_x30 : ¬ p true 1 4) (_x26 : p true 0 5) (_x22 : p true 0 1) (_x23 : ¬ p true 0 2) (_x38 : p true 3 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 4 := fun t => c607 h _x26 t _x41 _x32 _x29 _x38
  have h1 : ¬ p true 3 4 := fun t => c543 h _x26 _x22 _x32 _x41 t _x38
  exact c1496 h _x23 _x33 _x35 _x36 h0 _x30 h1 _x40
theorem c6541 (_x40 : ¬ p true 4 5) (_x32 : p true 1 6) (_x5 : ¬ p false 0 5) (_x22 : p true 0 1) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h2 : ¬ p false 0 3 := fun t => c6490 h t _x22 _x17 _x6 _x29
  have h3 : p true 0 3 := Classical.byContradiction (fun t => c3 h h2 t)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c6539 h t _x32 _x5 _x22 _x17 _x6 _x29)
  have h5 : ¬ p true 2 5 := fun t => c365 h h1 h3 h0 t h4 _x32
  have h6 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h5)
  have h7 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h8 : ¬ p true 2 6 := fun t => c379 h h1 h7 h0 _x29 h4 t
  have h9 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h8)
  have h10 : ¬ p true 2 3 := fun t => c6531 h t _x5 _x22 _x17 _x6 _x29
  have h11 : ¬ p true 1 4 := fun t => c6512 h t _x5 _x22 _x17 _x6 _x29
  have h12 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h11)
  have h13 : p false 2 3 := Classical.byContradiction (fun t => c6384 h t _x17 _x6 _x29)
  have h14 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h15 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h14)
  have h16 : ¬ p true 4 6 := fun t => c6540 h t _x40 h5 h8 _x32 h10 h11 h7 _x22 h14 h0 _x29
  have h17 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h16)
  have h18 : p true 3 4 := Classical.byContradiction (fun t => c6417 h h16 h5 _x32 t h8 h11 h10 h14 h0 h1 _x29)
  have h19 : p true 0 4 := Classical.byContradiction (fun t => c1494 h h14 h10 h5 h8 t h11 _x40 h16)
  have h20 : ¬ p true 2 4 := fun t => c27 h h7 _x22 h4 t h18 h0
  have h21 : ¬ p true 1 5 := fun t => c599 h h1 h19 h18 h0 t _x32
  have h22 : ¬ p true 5 6 := fun t => c597 h h7 h19 h18 _x29 _x32 t
  have h23 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h20)
  have h24 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h21)
  have h25 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h22)
  have h26 : ¬ p false 0 1 := fun t => c416 h h15 t h24 h25 h17 h23
  have h27 : ¬ p false 1 3 := fun t => c792 h h24 t h13 h23 h17 h25
  have h28 : ¬ p false 3 6 := fun t => c848 h h24 h12 h17 t h13 h6
  have h29 : ¬ p false 3 4 := fun t => c836 h h24 h12 t h13 h9 h25
  have h30 : ¬ p false 0 4 := fun t => c464 h t h15 h9 h25 h24 h12
  exact c968 h h26 h30 _x5 _x6 h27 h29 _x17 h28
theorem c6542 (_x32 : p true 1 6) (_x5 : ¬ p false 0 5) (_x22 : p true 0 1) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 2 3 := fun t => c6531 h t _x5 _x22 _x17 _x6 _x29
  have h1 : ¬ p true 1 4 := fun t => c6512 h t _x5 _x22 _x17 _x6 _x29
  have h2 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h3 : ¬ p false 0 3 := fun t => c6490 h t _x22 _x17 _x6 _x29
  have h4 : p true 0 3 := Classical.byContradiction (fun t => c3 h h3 t)
  have h5 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h7 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h8 : p true 1 2 := Classical.byContradiction (fun t => c6539 h t _x32 _x5 _x22 _x17 _x6 _x29)
  have h9 : ¬ p true 2 6 := fun t => c379 h h7 h2 h6 _x29 h8 t
  have h10 : ¬ p true 2 5 := fun t => c365 h h7 h4 h6 t h8 _x32
  have h11 : p true 4 5 := Classical.byContradiction (fun t => c6541 h t _x32 _x5 _x22 _x17 _x6 _x29)
  have h12 : ¬ p true 4 6 := fun t => c507 h h7 _x22 _x29 h6 h11 t
  have h13 : ¬ p true 3 4 := fun t => c621 h h7 h2 h11 t _x29 _x32
  exact c6417 h h12 h10 _x32 h13 h9 h1 h0 h5 h6 h7 _x29
theorem c6543 (_x35 : ¬ p true 2 5) (_x37 : ¬ p true 3 4) (_x40 : p true 4 5) (_x36 : ¬ p true 2 6) (_x5 : ¬ p false 0 5) (_x22 : p true 0 1) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 3 := Classical.byContradiction (fun t => c6384 h t _x17 _x6 _x29)
  have h1 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h1)
  have h3 : ¬ p true 1 6 := fun t => c6542 h t _x5 _x22 _x17 _x6 _x29
  have h4 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h3)
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h6 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h7 : ¬ p true 4 6 := fun t => c507 h h6 _x22 _x29 h5 _x40 t
  have h8 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h7)
  have h9 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h10 : ¬ p false 0 1 := fun t => c188 h h2 t h4 h8 h9 h0
  have h11 : ¬ p true 2 3 := fun t => c6531 h t _x5 _x22 _x17 _x6 _x29
  have h12 : ¬ p true 1 4 := fun t => c6512 h t _x5 _x22 _x17 _x6 _x29
  have h13 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h12)
  have h14 : ¬ p false 0 3 := fun t => c6490 h t _x22 _x17 _x6 _x29
  have h15 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h16 : p true 0 4 := Classical.byContradiction (fun t => c1495 h h1 h11 _x35 _x36 t h12 _x37 h7)
  have h17 : ¬ p false 5 6 := fun t => c834 h h4 h13 h9 h0 h15 t
  have h18 : ¬ p false 1 5 := fun t => c850 h h4 t h15 h0 h9 h8
  have h19 : p true 5 6 := Classical.byContradiction (fun t => c21 h h17 t)
  have h20 : ¬ p true 3 6 := fun t => c513 h h16 _x22 _x29 t h19 _x40
  have h21 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h20)
  have h22 : ¬ p false 4 5 := fun t => c842 h h4 h13 t h15 h0 h21
  have h23 : ¬ p false 0 4 := fun t => c208 h t h2 h0 h21 h4 h13
  exact c1068 h h10 h14 h23 _x6 h18 _x17 h22 h17
theorem c6544 (_x37 : ¬ p true 3 4) (_x40 : p true 4 5) (_x28 : p true 1 2) (_x5 : ¬ p false 0 5) (_x22 : p true 0 1) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h1 : ¬ p false 0 3 := fun t => c6490 h t _x22 _x17 _x6 _x29
  have h2 : p true 0 3 := Classical.byContradiction (fun t => c3 h h1 t)
  have h3 : ¬ p true 2 4 := fun t => c107 h h0 h2 _x29 _x28 t _x40
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h5 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h6 : ¬ p true 2 6 := fun t => c379 h h5 h0 h4 _x29 _x28 t
  have h7 : ¬ p true 1 6 := fun t => c6542 h t _x5 _x22 _x17 _x6 _x29
  have h8 : ¬ p true 1 4 := fun t => c6512 h t _x5 _x22 _x17 _x6 _x29
  have h9 : p true 2 5 := Classical.byContradiction (fun t => c6543 h t _x37 _x40 h6 _x5 _x22 _x17 _x6 _x29)
  have h10 : ¬ p true 3 6 := fun t => c267 h h5 _x22 _x28 h9 h4 t
  have h11 : ¬ p true 5 6 := fun t => c347 h h5 h2 _x29 _x28 h9 t
  have h12 : ¬ p true 0 4 := fun t => c109 h t h2 _x29 _x28 h9 _x40
  exact c1857 h h12 h8 h3 _x37 h7 h6 h10 h11
theorem c6545 (_x40 : p true 4 5) (_x28 : p true 1 2) (_x5 : ¬ p false 0 5) (_x22 : p true 0 1) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 1 6 := fun t => c6542 h t _x5 _x22 _x17 _x6 _x29
  have h1 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h0)
  have h2 : ¬ p true 2 3 := fun t => c6531 h t _x5 _x22 _x17 _x6 _x29
  have h3 : ¬ p true 1 4 := fun t => c6512 h t _x5 _x22 _x17 _x6 _x29
  have h4 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h3)
  have h5 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h6 : ¬ p false 0 3 := fun t => c6490 h t _x22 _x17 _x6 _x29
  have h7 : p true 0 3 := Classical.byContradiction (fun t => c3 h h6 t)
  have h8 : p false 2 3 := Classical.byContradiction (fun t => c6384 h t _x17 _x6 _x29)
  have h9 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h10 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h9)
  have h11 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h12 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h13 : ¬ p true 4 6 := fun t => c507 h h12 _x22 _x29 h11 _x40 t
  have h14 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h13)
  have h15 : p true 3 4 := Classical.byContradiction (fun t => c6544 h t _x40 _x28 _x5 _x22 _x17 _x6 _x29)
  have h16 : ¬ p true 5 6 := fun t => c503 h h12 _x22 _x29 h15 _x40 t
  have h17 : ¬ p true 2 5 := fun t => c33 h h7 _x22 _x28 t _x40 h15
  have h18 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h16)
  have h19 : p true 3 6 := Classical.byContradiction (fun t => c6474 h h17 h5 h15 h0 h16 t h13 h2 _x22 h9 h11)
  have h20 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h17)
  have h21 : ¬ p false 1 3 := fun t => c796 h h4 t h8 h20 h18 h14
  have h22 : ¬ p false 0 1 := fun t => c404 h h10 t h4 h14 h18 h20
  have h23 : ¬ p false 0 4 := fun t => c456 h t h10 h20 h18 h1 h4
  have h24 : ¬ p true 1 5 := fun t => c531 h h12 _x22 t _x40 h15 h19
  have h25 : ¬ p false 3 4 := fun t => c834 h h1 h4 t h8 h20 h18
  have h26 : p false 3 6 := Classical.byContradiction (fun t => c968 h h22 h23 _x5 _x6 h21 h25 _x17 t)
  have h27 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h24)
  exact c848 h h27 h4 h14 h26 h8 h20
theorem c6546 (_x21 : p false 5 6) (_x14 : p false 2 5) (_x19 : p false 4 5) (_x15 : p false 2 6) (_x11 : p false 1 6) (_x9 : p false 1 4) (_x5 : ¬ p false 0 5) (_x12 : p false 2 3) (_x2 : p false 0 2) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) : False := by
  have h0 : ¬ p false 3 6 := fun t => c842 h _x11 _x9 _x19 _x14 _x12 t
  have h1 : ¬ p false 1 3 := fun t => c800 h _x9 t _x12 _x15 _x21 _x19
  have h2 : ¬ p false 0 1 := fun t => c400 h _x2 t _x9 _x19 _x21 _x15
  have h3 : ¬ p false 0 4 := fun t => c456 h t _x2 _x14 _x21 _x11 _x9
  have h4 : ¬ p false 3 4 := fun t => c834 h _x11 _x9 t _x12 _x14 _x21
  exact c968 h h2 h3 _x5 _x6 h1 h4 _x17 h0
theorem c6547 (_x35 : ¬ p true 2 5) (_x37 : p true 3 4) (_x28 : p true 1 2) (_x5 : ¬ p false 0 5) (_x22 : p true 0 1) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 4 5 := fun t => c6545 h t _x28 _x5 _x22 _x17 _x6 _x29
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h0)
  have h2 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h5 : ¬ p true 2 6 := fun t => c379 h h4 h2 h3 _x29 _x28 t
  have h6 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h5)
  have h7 : ¬ p true 1 6 := fun t => c6542 h t _x5 _x22 _x17 _x6 _x29
  have h8 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h7)
  have h9 : ¬ p true 2 3 := fun t => c6531 h t _x5 _x22 _x17 _x6 _x29
  have h10 : ¬ p true 1 4 := fun t => c6512 h t _x5 _x22 _x17 _x6 _x29
  have h11 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h10)
  have h12 : p false 2 3 := Classical.byContradiction (fun t => c6384 h t _x17 _x6 _x29)
  have h13 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h14 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h13)
  have h15 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h16 : ¬ p false 3 6 := fun t => c842 h h8 h11 h1 h15 h12 t
  have h17 : ¬ p false 5 6 := fun t => c6546 h t h15 h1 h6 h8 h11 _x5 h12 h14 _x17 _x6
  have h18 : p true 5 6 := Classical.byContradiction (fun t => c21 h h17 t)
  have h19 : ¬ p true 4 6 := fun t => c505 h h2 _x22 _x29 _x37 t h18
  have h20 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h19)
  have h21 : p true 0 4 := Classical.byContradiction (fun t => c1494 h h13 h9 _x35 h5 t h10 h0 h19)
  have h22 : ¬ p false 0 1 := fun t => c424 h h14 t h8 h20 h1 h15
  have h23 : ¬ p false 1 3 := fun t => c794 h h8 t h12 h15 h1 h20
  have h24 : ¬ p false 0 4 := fun t => c5857 h t h14 h20 h15 h11 h8 h21 _x37 h4 _x29
  have h25 : ¬ p true 1 5 := fun t => c595 h h4 h21 _x37 _x29 t h18
  have h26 : p false 3 4 := Classical.byContradiction (fun t => c968 h h22 h24 _x5 _x6 h23 t _x17 h16)
  have h27 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h25)
  exact c860 h h8 h27 h1 h26 h12 h6
theorem c6548 (_x37 : p true 3 4) (_x28 : p true 1 2) (_x5 : ¬ p false 0 5) (_x22 : p true 0 1) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 4 5 := fun t => c6545 h t _x28 _x5 _x22 _x17 _x6 _x29
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h0)
  have h2 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h5 : ¬ p true 2 6 := fun t => c379 h h4 h2 h3 _x29 _x28 t
  have h6 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h5)
  have h7 : ¬ p true 1 6 := fun t => c6542 h t _x5 _x22 _x17 _x6 _x29
  have h8 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h7)
  have h9 : ¬ p true 1 4 := fun t => c6512 h t _x5 _x22 _x17 _x6 _x29
  have h10 : ¬ p false 0 3 := fun t => c6490 h t _x22 _x17 _x6 _x29
  have h11 : p true 0 3 := Classical.byContradiction (fun t => c3 h h10 t)
  have h12 : ¬ p true 2 4 := fun t => c27 h h2 _x22 _x28 t _x37 h3
  have h13 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h12)
  have h14 : p true 2 5 := Classical.byContradiction (fun t => c6547 h t _x37 _x28 _x5 _x22 _x17 _x6 _x29)
  have h15 : ¬ p true 3 6 := fun t => c267 h h4 _x22 _x28 h14 h3 t
  have h16 : ¬ p true 5 6 := fun t => c347 h h4 h11 _x29 _x28 h14 t
  have h17 : ¬ p true 0 4 := fun t => c5292 h h14 h8 h13 h1 t h6 _x37 _x28 _x29 h3
  exact c1852 h h17 h9 h12 h0 h7 h5 h15 h16
theorem c6549 (_x35 : p true 2 5) (_x31 : p true 1 5) (_x37 : ¬ p true 3 4) (_x40 : ¬ p true 4 5) (_x36 : ¬ p true 2 6) (_x28 : p true 1 2) (_x32 : ¬ p true 1 6) (_x30 : ¬ p true 1 4) (_x24 : p true 0 3) (_x22 : p true 0 1) (_x38 : p true 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 3 6 := fun t => c267 h _x27 _x22 _x28 _x35 _x38 t
  have h1 : ¬ p true 5 6 := fun t => c347 h _x27 _x24 _x29 _x28 _x35 t
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c1837 h _x30 t _x37 _x40 _x32 _x36 h0 h1)
  exact c5194 h h2 _x22 _x36 h0 _x31 _x32 _x24 h1 _x37 _x30 _x28 _x38
theorem c6550 (_x28 : p true 1 2) (_x5 : ¬ p false 0 5) (_x22 : p true 0 1) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 1 6 := fun t => c6542 h t _x5 _x22 _x17 _x6 _x29
  have h1 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h0)
  have h2 : ¬ p true 2 3 := fun t => c6531 h t _x5 _x22 _x17 _x6 _x29
  have h3 : ¬ p true 1 4 := fun t => c6512 h t _x5 _x22 _x17 _x6 _x29
  have h4 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h3)
  have h5 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h6 : ¬ p false 0 3 := fun t => c6490 h t _x22 _x17 _x6 _x29
  have h7 : p true 0 3 := Classical.byContradiction (fun t => c3 h h6 t)
  have h8 : p false 2 3 := Classical.byContradiction (fun t => c6384 h t _x17 _x6 _x29)
  have h9 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h10 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h11 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h12 : ¬ p true 2 6 := fun t => c379 h h11 h5 h10 _x29 _x28 t
  have h13 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h12)
  have h14 : ¬ p true 4 5 := fun t => c6545 h t _x28 _x5 _x22 _x17 _x6 _x29
  have h15 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h14)
  have h16 : ¬ p true 3 4 := fun t => c6548 h t _x28 _x5 _x22 _x17 _x6 _x29
  have h17 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h16)
  have h18 : ¬ p false 1 5 := fun t => c860 h h1 t h15 h17 h8 h13
  have h19 : p true 1 5 := Classical.byContradiction (fun t => c10 h h18 t)
  have h20 : ¬ p true 2 5 := fun t => c6549 h t h19 h16 h14 h12 _x28 h0 h3 h7 _x22 h10 h11 _x29
  have h21 : p true 4 6 := Classical.byContradiction (fun t => c1492 h h9 h2 h20 h12 h3 h16 h14 t)
  have h22 : p true 0 4 := Classical.byContradiction (fun t => c1496 h h9 h2 h20 h12 t h3 h16 h14)
  exact c6413 h h21 h22 h14 h19 h16 h20 h4 h2 _x22 h8 h10 _x29
theorem c6551 (_x36 : ¬ p true 2 6) (_x35 : ¬ p true 2 5) (_x40 : ¬ p true 4 5) (_x5 : ¬ p false 0 5) (_x22 : p true 0 1) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h1 : ¬ p true 1 2 := fun t => c6550 h t _x5 _x22 _x17 _x6 _x29
  have h2 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h1)
  have h3 : ¬ p true 1 6 := fun t => c6542 h t _x5 _x22 _x17 _x6 _x29
  have h4 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h3)
  have h5 : ¬ p true 1 4 := fun t => c6512 h t _x5 _x22 _x17 _x6 _x29
  have h6 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h5)
  have h7 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h8 : p false 2 3 := Classical.byContradiction (fun t => c6384 h t _x17 _x6 _x29)
  have h9 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h10 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h9)
  have h11 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h12 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h13 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h14 : ¬ p false 5 6 := fun t => c6515 h h0 h4 h13 h2 t h6 _x5 h8 h10 _x17 _x6
  have h15 : p true 5 6 := Classical.byContradiction (fun t => c21 h h14 t)
  have h16 : ¬ p true 4 6 := fun t => c6526 h t _x36 h1 _x35 h15 h5 h7 _x22 h9 h11 h12 _x29
  exact c6528 h _x40 h4 h16 _x36 h1 _x35 h15 h5 _x5 _x17 _x6 _x29
theorem c6554 (_x42 : p true 5 6) (_x41 : p true 4 6) (_x35 : ¬ p true 2 5) (_x40 : ¬ p true 4 5) (_x28 : ¬ p true 1 2) (_x33 : ¬ p true 2 3) (_x30 : ¬ p true 1 4) (_x26 : p true 0 5) (_x22 : p true 0 1) (_x23 : ¬ p true 0 2) (_x38 : p true 3 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 3 4 := fun t => c505 h _x26 _x22 _x29 t _x41 _x42
  have h1 : ¬ p true 0 4 := fun t => c509 h t _x22 _x29 _x38 _x42 _x41
  exact c1511 h _x23 _x28 _x33 _x35 h1 _x30 h0 _x40
theorem c6555 (_x21 : p false 5 6) (_x36 : p true 2 6) (_x14 : p false 2 5) (_x19 : p false 4 5) (_x5 : ¬ p false 0 5) (_x22 : p true 0 1) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 1 6 := fun t => c6542 h t _x5 _x22 _x17 _x6 _x29
  have h1 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h0)
  have h2 : ¬ p true 1 4 := fun t => c6512 h t _x5 _x22 _x17 _x6 _x29
  have h3 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h2)
  have h4 : p false 2 3 := Classical.byContradiction (fun t => c6384 h t _x17 _x6 _x29)
  have h5 : ¬ p false 3 6 := fun t => c842 h h1 h3 _x19 _x14 h4 t
  have h6 : p true 3 6 := Classical.byContradiction (fun t => c18 h h5 t)
  have h7 : ¬ p true 1 2 := fun t => c6550 h t _x5 _x22 _x17 _x6 _x29
  have h8 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h7)
  have h9 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h10 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h9)
  have h11 : ¬ p false 0 4 := fun t => c456 h t h10 _x14 _x21 h1 h3
  have h12 : ¬ p false 2 4 := fun t => c6522 h h1 h5 h8 t _x19 _x21 _x5 h4 h10 _x17 _x6
  have h13 : p true 0 4 := Classical.byContradiction (fun t => c4 h h11 t)
  have h14 : p true 2 4 := Classical.byContradiction (fun t => c13 h h12 t)
  exact c163 h h13 _x22 _x29 h6 _x36 h14
theorem c6556 (_x35 : ¬ p true 2 5) (_x40 : ¬ p true 4 5) (_x5 : ¬ p false 0 5) (_x22 : p true 0 1) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h1 : ¬ p true 1 2 := fun t => c6550 h t _x5 _x22 _x17 _x6 _x29
  have h2 : ¬ p true 1 6 := fun t => c6542 h t _x5 _x22 _x17 _x6 _x29
  have h3 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h2)
  have h4 : ¬ p true 2 3 := fun t => c6531 h t _x5 _x22 _x17 _x6 _x29
  have h5 : ¬ p true 1 4 := fun t => c6512 h t _x5 _x22 _x17 _x6 _x29
  have h6 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h5)
  have h7 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h8 : p false 2 3 := Classical.byContradiction (fun t => c6384 h t _x17 _x6 _x29)
  have h9 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h10 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h9)
  have h11 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h12 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h13 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h14 : ¬ p false 3 6 := fun t => c842 h h3 h6 h0 h13 h8 t
  have h15 : p true 2 6 := Classical.byContradiction (fun t => c6551 h t _x35 _x40 _x5 _x22 _x17 _x6 _x29)
  have h16 : ¬ p false 5 6 := fun t => c6555 h t h15 h13 h0 _x5 _x22 _x17 _x6 _x29
  have h17 : p true 5 6 := Classical.byContradiction (fun t => c21 h h16 t)
  have h18 : ¬ p true 4 6 := fun t => c6554 h h17 t _x35 _x40 h1 h4 h5 h7 _x22 h9 h11 _x29
  have h19 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h18)
  have h20 : p true 0 4 := Classical.byContradiction (fun t => c6532 h t _x40 h18 h1 h4 h5 _x22 h9 h11 h12 _x29)
  have h21 : p true 3 4 := Classical.byContradiction (fun t => c6536 h t _x40 h18 h1 h4 h5 _x22 h9 h11 h12 _x29)
  have h22 : ¬ p false 0 1 := fun t => c424 h h10 t h3 h19 h0 h13
  have h23 : ¬ p false 1 3 := fun t => c794 h h3 t h8 h13 h0 h19
  have h24 : ¬ p false 0 4 := fun t => c5857 h t h10 h19 h13 h6 h3 h20 h21 h12 _x29
  have h25 : ¬ p true 1 5 := fun t => c595 h h12 h20 h21 _x29 t h17
  have h26 : p false 3 4 := Classical.byContradiction (fun t => c968 h h22 h24 _x5 _x6 h23 t _x17 h14)
  have h27 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h25)
  exact c850 h h3 h27 h13 h8 h26 h19
theorem c6557 (_x25 : p true 0 4) (_x40 : ¬ p true 4 5) (_x5 : ¬ p false 0 5) (_x22 : p true 0 1) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h0)
  have h2 : p false 2 3 := Classical.byContradiction (fun t => c6384 h t _x17 _x6 _x29)
  have h3 : ¬ p true 1 4 := fun t => c6512 h t _x5 _x22 _x17 _x6 _x29
  have h4 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h3)
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h6 : ¬ p true 1 6 := fun t => c6542 h t _x5 _x22 _x17 _x6 _x29
  have h7 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h6)
  have h8 : ¬ p true 1 2 := fun t => c6550 h t _x5 _x22 _x17 _x6 _x29
  have h9 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h8)
  have h10 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h11 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h12 : p true 2 5 := Classical.byContradiction (fun t => c6556 h t _x40 _x5 _x22 _x17 _x6 _x29)
  have h13 : ¬ p true 2 6 := fun t => c279 h h10 _x22 _x29 h11 h12 t
  have h14 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h13)
  have h15 : ¬ p false 5 6 := fun t => c6515 h h5 h7 h14 h9 t h4 _x5 h2 h1 _x17 _x6
  have h16 : p true 5 6 := Classical.byContradiction (fun t => c21 h h15 t)
  have h17 : ¬ p true 2 3 := fun t => c6531 h t _x5 _x22 _x17 _x6 _x29
  have h18 : ¬ p true 4 6 := fun t => c509 h _x25 _x22 _x29 h11 h16 t
  have h19 : ¬ p true 2 4 := fun t => c43 h _x25 _x22 _x29 h11 h12 t
  have h20 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h18)
  have h21 : p true 3 4 := Classical.byContradiction (fun t => c6536 h t _x40 h18 h8 h17 h3 _x22 h0 h11 h10 _x29)
  have h22 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h19)
  have h23 : ¬ p true 1 5 := fun t => c595 h h10 _x25 h21 _x29 t h16
  have h24 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h23)
  have h25 : ¬ p false 3 6 := fun t => c858 h h7 h24 h5 h22 h2 t
  have h26 : ¬ p false 1 3 := fun t => c798 h h24 t h2 h14 h20 h5
  have h27 : ¬ p false 0 4 := fun t => c460 h t h1 h14 h7 h24 h5
  have h28 : ¬ p false 3 4 := fun t => c860 h h7 h24 h5 t h2 h14
  exact c5585 h h27 _x6 _x17 _x5 h25 h26 h24 h20 h28 h5 h14
theorem c6558 (_x40 : ¬ p true 4 5) (_x5 : ¬ p false 0 5) (_x22 : p true 0 1) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 1 2 := fun t => c6550 h t _x5 _x22 _x17 _x6 _x29
  have h1 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h0)
  have h2 : ¬ p true 1 6 := fun t => c6542 h t _x5 _x22 _x17 _x6 _x29
  have h3 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h2)
  have h4 : ¬ p true 2 3 := fun t => c6531 h t _x5 _x22 _x17 _x6 _x29
  have h5 : ¬ p true 1 4 := fun t => c6512 h t _x5 _x22 _x17 _x6 _x29
  have h6 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h5)
  have h7 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h8 : p false 2 3 := Classical.byContradiction (fun t => c6384 h t _x17 _x6 _x29)
  have h9 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h10 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h9)
  have h11 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h12 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h13 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h14 : p true 2 5 := Classical.byContradiction (fun t => c6556 h t _x40 _x5 _x22 _x17 _x6 _x29)
  have h15 : ¬ p true 2 6 := fun t => c279 h h12 _x22 _x29 h11 h14 t
  have h16 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h15)
  have h17 : ¬ p false 5 6 := fun t => c6515 h h13 h3 h16 h1 t h6 _x5 h8 h10 _x17 _x6
  have h18 : p true 5 6 := Classical.byContradiction (fun t => c21 h h17 t)
  have h19 : ¬ p true 0 4 := fun t => c6557 h t _x40 _x5 _x22 _x17 _x6 _x29
  have h20 : p true 4 6 := Classical.byContradiction (fun t => c1504 h h9 h0 h4 h15 h19 h5 _x40 t)
  have h21 : p true 3 4 := Classical.byContradiction (fun t => c1506 h h9 h0 h4 h15 h19 h5 t _x40)
  exact c505 h h7 _x22 _x29 h21 h20 h18
theorem c6559 (_x19 : p false 4 5) (_x18 : p false 3 6) (_x1 : ¬ p false 0 1) (_x16 : p false 3 4) (_x15 : p false 2 6) (_x7 : p false 1 2) (_x11 : p false 1 6) (_x9 : p false 1 4) (_x5 : ¬ p false 0 5) (_x12 : p false 2 3) (_x2 : p false 0 2) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) : False := by
  have h0 : ¬ p false 0 4 := fun t => c208 h t _x2 _x12 _x18 _x11 _x9
  have h1 : ¬ p false 5 6 := fun t => c6515 h _x19 _x11 _x15 _x7 t _x9 _x5 _x12 _x2 _x17 _x6
  have h2 : ¬ p false 1 5 := fun t => c860 h _x11 t _x19 _x16 _x12 _x15
  have h3 : ¬ p false 2 5 := fun t => c770 h _x11 _x7 t _x19 _x16 _x18
  exact c5641 h _x1 _x6 h3 _x17 h2 _x11 h1 _x9 h0 _x16 _x15
theorem c6560 (_x42 : p true 5 6) (_x35 : p true 2 5) (_x5 : ¬ p false 0 5) (_x22 : p true 0 1) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : ¬ p true 2 6 := fun t => c279 h h0 _x22 _x29 h1 _x35 t
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h2)
  have h4 : p true 4 5 := Classical.byContradiction (fun t => c6558 h t _x5 _x22 _x17 _x6 _x29)
  have h5 : ¬ p true 4 6 := fun t => c507 h h0 _x22 _x29 h1 h4 t
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h5)
  have h7 : ¬ p true 1 2 := fun t => c6550 h t _x5 _x22 _x17 _x6 _x29
  have h8 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h7)
  have h9 : ¬ p true 1 6 := fun t => c6542 h t _x5 _x22 _x17 _x6 _x29
  have h10 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h9)
  have h11 : ¬ p true 2 3 := fun t => c6531 h t _x5 _x22 _x17 _x6 _x29
  have h12 : ¬ p true 1 4 := fun t => c6512 h t _x5 _x22 _x17 _x6 _x29
  have h13 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h12)
  have h14 : p false 2 3 := Classical.byContradiction (fun t => c6384 h t _x17 _x6 _x29)
  have h15 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h16 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h15)
  have h17 : ¬ p true 3 4 := fun t => c503 h h0 _x22 _x29 t h4 _x42
  have h18 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h17)
  have h19 : p true 0 4 := Classical.byContradiction (fun t => c1505 h h15 h7 h11 h2 t h12 h17 h5)
  have h20 : ¬ p false 0 1 := fun t => c188 h h16 t h10 h6 h18 h14
  have h21 : ¬ p true 3 6 := fun t => c513 h h19 _x22 _x29 t _x42 h4
  have h22 : ¬ p true 2 4 := fun t => c43 h h19 _x22 _x29 h1 _x35 t
  have h23 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h21)
  have h24 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h22)
  have h25 : ¬ p false 0 4 := fun t => c208 h t h16 h14 h23 h10 h13
  have h26 : ¬ p false 4 5 := fun t => c6559 h t h23 h20 h18 h3 h8 h10 h13 _x5 h14 h16 _x17 _x6
  have h27 : p false 2 5 := Classical.byContradiction (fun t => c5549 h h6 h10 h14 h18 h13 h23 t h24 h26 h3 h8)
  have h28 : ¬ p false 1 5 := fun t => c850 h h10 t h27 h14 h18 h6
  have h29 : ¬ p false 5 6 := fun t => c834 h h10 h13 h18 h14 h27 t
  exact c5554 h h25 h28 _x17 h29 h10 h13 h6 h18 _x42 h24 h26 h3 _x22 h8 h14 _x29
theorem c6561 (_x37 : ¬ p true 3 4) (_x42 : ¬ p true 5 6) (_x35 : p true 2 5) (_x40 : p true 4 5) (_x28 : ¬ p true 1 2) (_x32 : ¬ p true 1 6) (_x33 : ¬ p true 2 3) (_x30 : ¬ p true 1 4) (_x22 : p true 0 1) (_x12 : p false 2 3) (_x23 : ¬ p true 0 2) (_x38 : p true 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h1 : ¬ p true 2 6 := fun t => c279 h _x27 _x22 _x29 _x38 _x35 t
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h1)
  have h3 : ¬ p true 4 6 := fun t => c507 h _x27 _x22 _x29 _x38 _x40 t
  have h4 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h5 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h6 : p true 0 4 := Classical.byContradiction (fun t => c1505 h _x23 _x28 _x33 h1 t _x30 _x37 h3)
  have h7 : ¬ p false 1 5 := fun t => c836 h t h4 h5 _x12 h2 h0
  have h8 : ¬ p true 2 4 := fun t => c43 h h6 _x22 _x29 _x38 _x35 t
  have h9 : p true 1 5 := Classical.byContradiction (fun t => c10 h h7 t)
  have h10 : p true 3 6 := Classical.byContradiction (fun t => c1607 h _x23 _x28 _x33 h8 _x32 t h3 _x42)
  exact c603 h _x27 h6 _x40 h9 _x29 h10
theorem c6562 (_x35 : p true 2 5) (_x5 : ¬ p false 0 5) (_x22 : p true 0 1) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c6558 h t _x5 _x22 _x17 _x6 _x29)
  have h3 : ¬ p true 4 6 := fun t => c507 h h1 _x22 _x29 h0 h2 t
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h3)
  have h5 : ¬ p true 1 2 := fun t => c6550 h t _x5 _x22 _x17 _x6 _x29
  have h6 : ¬ p true 1 6 := fun t => c6542 h t _x5 _x22 _x17 _x6 _x29
  have h7 : ¬ p true 2 3 := fun t => c6531 h t _x5 _x22 _x17 _x6 _x29
  have h8 : ¬ p true 1 4 := fun t => c6512 h t _x5 _x22 _x17 _x6 _x29
  have h9 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h8)
  have h10 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h11 : p false 2 3 := Classical.byContradiction (fun t => c6384 h t _x17 _x6 _x29)
  have h12 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h13 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h12)
  have h14 : ¬ p true 2 6 := fun t => c279 h h1 _x22 _x29 h0 _x35 t
  have h15 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h14)
  have h16 : ¬ p true 5 6 := fun t => c6560 h t _x35 _x5 _x22 _x17 _x6 _x29
  have h17 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h16)
  have h18 : p true 3 4 := Classical.byContradiction (fun t => c6561 h t h16 _x35 h2 h5 h6 h7 h8 _x22 h11 h12 h0 h1 _x29)
  have h19 : ¬ p true 2 4 := fun t => c39 h h10 _x22 _x29 h18 t _x35
  have h20 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h19)
  have h21 : p true 3 6 := Classical.byContradiction (fun t => c1607 h h12 h5 h7 h19 h6 t h3 h16)
  have h22 : ¬ p true 1 5 := fun t => c531 h h1 _x22 t h2 h18 h21
  have h23 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h22)
  have h24 : ¬ p false 3 6 := fun t => c828 h h23 h9 h20 h11 t h17
  have h25 : ¬ p false 3 4 := fun t => c836 h h23 h9 t h11 h15 h17
  have h26 : ¬ p false 1 3 := fun t => c792 h h23 t h11 h20 h4 h17
  have h27 : ¬ p false 0 4 := fun t => c464 h t h13 h15 h17 h23 h9
  exact c5539 h _x5 _x6 h27 h25 h24 h23 h26 _x17 h4 h17 h20
theorem c6563 (_x37 : p true 3 4) (_x5 : ¬ p false 0 5) (_x22 : p true 0 1) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 2 5 := fun t => c6562 h t _x5 _x22 _x17 _x6 _x29
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h0)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h4 : p true 4 5 := Classical.byContradiction (fun t => c6558 h t _x5 _x22 _x17 _x6 _x29)
  have h5 : ¬ p true 4 6 := fun t => c507 h h3 _x22 _x29 h2 h4 t
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h5)
  have h7 : ¬ p true 1 6 := fun t => c6542 h t _x5 _x22 _x17 _x6 _x29
  have h8 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h7)
  have h9 : ¬ p true 2 3 := fun t => c6531 h t _x5 _x22 _x17 _x6 _x29
  have h10 : ¬ p true 1 4 := fun t => c6512 h t _x5 _x22 _x17 _x6 _x29
  have h11 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h10)
  have h12 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h13 : p false 2 3 := Classical.byContradiction (fun t => c6384 h t _x17 _x6 _x29)
  have h14 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h15 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h14)
  have h16 : ¬ p true 5 6 := fun t => c503 h h3 _x22 _x29 _x37 h4 t
  have h17 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h16)
  have h18 : p true 3 6 := Classical.byContradiction (fun t => c6474 h h0 h12 _x37 h7 h16 t h5 h9 _x22 h14 h2)
  have h19 : ¬ p false 3 4 := fun t => c834 h h8 h11 t h13 h1 h17
  have h20 : ¬ p false 0 4 := fun t => c456 h t h15 h1 h17 h8 h11
  have h21 : ¬ p false 1 3 := fun t => c796 h h11 t h13 h1 h17 h6
  have h22 : ¬ p false 0 1 := fun t => c404 h h15 t h11 h6 h17 h1
  have h23 : ¬ p true 1 5 := fun t => c531 h h3 _x22 t h4 _x37 h18
  have h24 : p false 3 6 := Classical.byContradiction (fun t => c968 h h22 h20 _x5 _x6 h21 h19 _x17 t)
  have h25 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h23)
  exact c848 h h25 h11 h6 h24 h13 h1
theorem c6564 (_x5 : ¬ p false 0 5) (_x22 : p true 0 1) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 0 3 := fun t => c6490 h t _x22 _x17 _x6 _x29
  have h1 : p false 2 3 := Classical.byContradiction (fun t => c6384 h t _x17 _x6 _x29)
  have h2 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h2)
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h5 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h6 : ¬ p true 1 4 := fun t => c6512 h t _x5 _x22 _x17 _x6 _x29
  have h7 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h6)
  have h8 : ¬ p true 2 3 := fun t => c6531 h t _x5 _x22 _x17 _x6 _x29
  have h9 : ¬ p true 1 6 := fun t => c6542 h t _x5 _x22 _x17 _x6 _x29
  have h10 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h9)
  have h11 : ¬ p true 1 2 := fun t => c6550 h t _x5 _x22 _x17 _x6 _x29
  have h12 : p true 4 5 := Classical.byContradiction (fun t => c6558 h t _x5 _x22 _x17 _x6 _x29)
  have h13 : ¬ p true 4 6 := fun t => c507 h h5 _x22 _x29 h4 h12 t
  have h14 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h13)
  have h15 : ¬ p true 2 5 := fun t => c6562 h t _x5 _x22 _x17 _x6 _x29
  have h16 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h15)
  have h17 : ¬ p true 3 4 := fun t => c6563 h t _x5 _x22 _x17 _x6 _x29
  have h18 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h17)
  have h19 : p true 0 4 := Classical.byContradiction (fun t => c1510 h h2 h11 h8 h15 t h6 h17 h13)
  have h20 : ¬ p false 0 1 := fun t => c188 h h3 t h10 h14 h18 h1
  have h21 : ¬ p false 5 6 := fun t => c834 h h10 h7 h18 h1 h16 t
  have h22 : ¬ p false 1 5 := fun t => c850 h h10 t h16 h1 h18 h14
  have h23 : p true 5 6 := Classical.byContradiction (fun t => c21 h h21 t)
  have h24 : ¬ p true 3 6 := fun t => c513 h h19 _x22 _x29 t h23 h12
  have h25 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h24)
  have h26 : ¬ p false 0 4 := fun t => c208 h t h3 h1 h25 h10 h7
  have h27 : ¬ p false 4 5 := fun t => c842 h h10 h7 t h16 h1 h25
  exact c1068 h h20 h0 h26 _x6 h22 _x17 h27 h21
theorem c6565 (_x40 : p true 4 5) (_x18 : p false 3 6) (_x21 : ¬ p false 5 6) (_x9 : p false 1 4) (_x37 : ¬ p true 3 4) (_x22 : p true 0 1) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c6564 h t _x22 _x17 _x6 _x29)
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h3 : p false 2 3 := Classical.byContradiction (fun t => c6384 h t _x17 _x6 _x29)
  have h4 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h5 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h4)
  have h6 : ¬ p false 1 5 := fun t => c86 h h1 h5 h3 h2 _x9 t
  have h7 : ¬ p false 0 3 := fun t => c6490 h t _x22 _x17 _x6 _x29
  have h8 : p true 0 3 := Classical.byContradiction (fun t => c3 h h7 t)
  have h9 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h10 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h11 : ¬ p true 4 6 := fun t => c507 h h10 _x22 _x29 h9 _x40 t
  have h12 : ¬ p true 1 4 := fun t => c551 h h10 h8 _x29 t _x40 h0
  have h13 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h11)
  have h14 : ¬ p false 4 5 := fun t => c630 h h1 h5 h3 _x18 h13 t
  have h15 : ¬ p false 0 1 := fun t => c176 h h5 t _x9 h13 _x18 h3
  have h16 : p false 0 4 := Classical.byContradiction (fun t => c1068 h h15 h7 t _x6 h6 _x17 h14 _x21)
  have h17 : ¬ p false 2 5 := fun t => c728 h h1 h16 h13 _x18 h3 t
  have h18 : ¬ p false 1 6 := fun t => c208 h h16 h5 h3 _x18 t _x9
  have h19 : p true 2 5 := Classical.byContradiction (fun t => c14 h h17 t)
  have h20 : p true 1 6 := Classical.byContradiction (fun t => c11 h h18 t)
  have h21 : ¬ p true 2 6 := fun t => c279 h h10 _x22 _x29 h9 h19 t
  have h22 : ¬ p true 2 3 := fun t => c275 h h10 _x22 _x29 t h19 h0
  have h23 : ¬ p true 1 2 := fun t => c365 h h10 h8 h9 h19 t h20
  have h24 : ¬ p true 0 4 := fun t => c605 h h10 t _x40 h9 _x29 h20
  exact c1505 h h4 h23 h22 h21 h24 h12 _x37 h11
theorem c6566 (_x18 : p false 3 6) (_x21 : ¬ p false 5 6) (_x9 : p false 1 4) (_x37 : ¬ p true 3 4) (_x22 : p true 0 1) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c6564 h t _x22 _x17 _x6 _x29)
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h3 : p false 2 3 := Classical.byContradiction (fun t => c6384 h t _x17 _x6 _x29)
  have h4 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h5 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h4)
  have h6 : ¬ p false 1 5 := fun t => c86 h h1 h5 h3 h2 _x9 t
  have h7 : p true 1 5 := Classical.byContradiction (fun t => c10 h h6 t)
  have h8 : ¬ p false 0 3 := fun t => c6490 h t _x22 _x17 _x6 _x29
  have h9 : p true 0 3 := Classical.byContradiction (fun t => c3 h h8 t)
  have h10 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h11 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h12 : ¬ p true 4 5 := fun t => c6565 h t _x18 _x21 _x9 _x37 _x22 _x17 _x6 _x29
  have h13 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h12)
  have h14 : ¬ p false 2 6 := fun t => c658 h h1 h5 t _x18 h2 h13
  have h15 : ¬ p false 4 6 := fun t => c630 h h1 h5 h3 _x18 t h13
  have h16 : p true 2 6 := Classical.byContradiction (fun t => c15 h h14 t)
  have h17 : p true 4 6 := Classical.byContradiction (fun t => c20 h h15 t)
  have h18 : ¬ p true 2 5 := fun t => c279 h h11 _x22 _x29 h10 t h16
  have h19 : ¬ p true 2 3 := fun t => c291 h h11 _x22 h7 h10 t h16
  have h20 : ¬ p true 1 2 := fun t => c363 h h11 h9 h10 h7 t h16
  have h21 : ¬ p true 1 4 := fun t => c525 h h9 _x22 t h17 h0 h10
  have h22 : ¬ p true 0 4 := fun t => c509 h t _x22 _x29 h10 h0 h17
  exact c1511 h h4 h20 h19 h18 h22 h21 _x37 h12
theorem c6567 (_x33 : ¬ p true 2 3) (_x25 : ¬ p true 0 4) (_x30 : ¬ p true 1 4) (_x35 : ¬ p true 2 5) (_x40 : ¬ p true 4 5) (_x31 : p true 1 5) (_x37 : ¬ p true 3 4) (_x24 : p true 0 3) (_x23 : ¬ p true 0 2) (_x38 : p true 3 5) (_x27 : p true 0 6) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c1511 h _x23 t _x33 _x35 _x25 _x30 _x37 _x40)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c1496 h _x23 _x33 _x35 t _x25 _x30 _x37 _x40)
  exact c363 h _x27 _x24 _x38 _x31 h0 h1
theorem c6568 (_x41 : p true 4 6) (_x35 : ¬ p true 2 5) (_x40 : ¬ p true 4 5) (_x42 : p true 5 6) (_x31 : p true 1 5) (_x37 : ¬ p true 3 4) (_x24 : p true 0 3) (_x22 : p true 0 1) (_x23 : ¬ p true 0 2) (_x38 : p true 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 1 4 := fun t => c525 h _x24 _x22 t _x41 _x42 _x38
  have h1 : ¬ p true 0 4 := fun t => c509 h t _x22 _x29 _x38 _x42 _x41
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c6567 h t h1 h0 _x35 _x40 _x31 _x37 _x24 _x23 _x38 _x27)
  have h3 : ¬ p true 2 6 := fun t => c291 h _x27 _x22 _x31 _x38 h2 t
  have h4 : ¬ p true 1 2 := fun t => c263 h _x27 _x22 t h2 _x38 _x42
  exact c1501 h _x23 h4 _x35 h3 h1 h0 _x37 _x40
theorem c6569 (_x33 : p true 2 3) (_x1 : ¬ p false 0 1) (_x35 : ¬ p true 2 5) (_x40 : ¬ p true 4 5) (_x21 : ¬ p false 5 6) (_x31 : p true 1 5) (_x37 : ¬ p true 3 4) (_x22 : p true 0 1) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h3 : ¬ p false 0 3 := fun t => c6490 h t _x22 _x17 _x6 _x29
  have h4 : p true 0 3 := Classical.byContradiction (fun t => c3 h h3 t)
  have h5 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h6 : ¬ p true 4 6 := fun t => c6568 h t _x35 _x40 h5 _x31 _x37 h4 _x22 h2 h1 h0 _x29
  have h7 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h8 : ¬ p true 0 4 := fun t => c6270 h _x31 t _x21 _x1 h7 _x33 _x17 _x6 _x29
  have h9 : ¬ p true 2 6 := fun t => c291 h h0 _x22 _x31 h1 _x33 t
  have h10 : ¬ p true 1 2 := fun t => c263 h h0 _x22 t _x33 h1 h5
  exact c1498 h h2 h10 _x35 h9 h8 _x37 _x40 h6
theorem c6570 (_x28 : ¬ p true 1 2) (_x33 : ¬ p true 2 3) (_x41 : ¬ p true 4 6) (_x35 : ¬ p true 2 5) (_x40 : ¬ p true 4 5) (_x42 : p true 5 6) (_x37 : ¬ p true 3 4) (_x22 : p true 0 1) (_x23 : ¬ p true 0 2) (_x38 : p true 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c1507 h _x23 _x28 _x33 _x35 t _x37 _x40 _x41)
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c6506 h _x28 _x40 _x37 t _x33 _x41 _x22 _x23 _x38 _x27 _x29)
  exact c587 h _x27 h1 h0 _x29 _x38 _x42
theorem c6571 (_x35 : ¬ p true 2 5) (_x40 : ¬ p true 4 5) (_x21 : ¬ p false 5 6) (_x9 : p false 1 4) (_x37 : ¬ p true 3 4) (_x22 : p true 0 1) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 3 6 := fun t => c6566 h t _x21 _x9 _x37 _x22 _x17 _x6 _x29
  have h1 : p true 3 6 := Classical.byContradiction (fun t => c18 h h0 t)
  have h2 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c6564 h t _x22 _x17 _x6 _x29)
  have h4 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h5 : p false 2 3 := Classical.byContradiction (fun t => c6384 h t _x17 _x6 _x29)
  have h6 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h7 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h6)
  have h8 : ¬ p false 1 5 := fun t => c86 h h3 h7 h5 h4 _x9 t
  have h9 : p true 1 5 := Classical.byContradiction (fun t => c10 h h8 t)
  have h10 : ¬ p false 0 3 := fun t => c6490 h t _x22 _x17 _x6 _x29
  have h11 : p true 0 3 := Classical.byContradiction (fun t => c3 h h10 t)
  have h12 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h13 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h14 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h15 : ¬ p false 0 1 := fun t => c50 h h3 t _x9 h4 h5 h14
  have h16 : ¬ p true 4 6 := fun t => c6568 h t _x35 _x40 h2 h9 _x37 h11 _x22 h6 h12 h13 _x29
  have h17 : ¬ p true 2 3 := fun t => c6569 h t h15 _x35 _x40 _x21 h9 _x37 _x22 _x17 _x6 _x29
  have h18 : p true 1 2 := Classical.byContradiction (fun t => c6570 h t h17 h16 _x35 _x40 h2 _x37 _x22 h6 h12 h13 _x29)
  have h19 : ¬ p true 2 6 := fun t => c363 h h13 h11 h12 h9 h18 t
  have h20 : p true 0 4 := Classical.byContradiction (fun t => c6505 h h18 h1 _x40 _x37 t h2 h17 h16 h11 _x22 h6 h12 h13)
  have h21 : p true 1 4 := Classical.byContradiction (fun t => c1492 h h6 h17 _x35 h19 t _x37 _x40 h16)
  exact c587 h h13 h20 h21 _x29 h12 h2
theorem c6572 (_x41 : ¬ p true 4 6) (_x28 : ¬ p true 1 2) (_x33 : ¬ p true 2 3) (_x36 : ¬ p true 2 6) (_x40 : ¬ p true 4 5) (_x42 : p true 5 6) (_x37 : ¬ p true 3 4) (_x22 : p true 0 1) (_x23 : ¬ p true 0 2) (_x38 : p true 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c1502 h _x23 _x28 _x33 _x36 t _x37 _x40 _x41)
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c6506 h _x28 _x40 _x37 t _x33 _x41 _x22 _x23 _x38 _x27 _x29)
  exact c587 h _x27 h1 h0 _x29 _x38 _x42
theorem c6573 (_x40 : ¬ p true 4 5) (_x21 : ¬ p false 5 6) (_x9 : p false 1 4) (_x37 : ¬ p true 3 4) (_x22 : p true 0 1) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 3 6 := fun t => c6566 h t _x21 _x9 _x37 _x22 _x17 _x6 _x29
  have h1 : p true 3 6 := Classical.byContradiction (fun t => c18 h h0 t)
  have h2 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h3 : ¬ p false 0 3 := fun t => c6490 h t _x22 _x17 _x6 _x29
  have h4 : p true 0 3 := Classical.byContradiction (fun t => c3 h h3 t)
  have h5 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h7 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h8 : p true 2 5 := Classical.byContradiction (fun t => c6571 h t _x40 _x21 _x9 _x37 _x22 _x17 _x6 _x29)
  have h9 : ¬ p true 2 6 := fun t => c279 h h7 _x22 _x29 h6 h8 t
  have h10 : ¬ p true 2 3 := fun t => c275 h h7 _x22 _x29 t h8 h2
  have h11 : ¬ p true 1 2 := fun t => c267 h h7 _x22 t h8 h6 h1
  have h12 : p true 4 6 := Classical.byContradiction (fun t => c6572 h t h11 h10 h9 _x40 h2 _x37 _x22 h5 h6 h7 _x29)
  have h13 : ¬ p true 1 4 := fun t => c525 h h4 _x22 t h12 h2 h6
  have h14 : ¬ p true 0 4 := fun t => c509 h t _x22 _x29 h6 h2 h12
  exact c1506 h h5 h11 h10 h9 h14 h13 _x37 _x40
theorem c6574 (_x35 : p true 2 5) (_x25 : ¬ p true 0 4) (_x30 : ¬ p true 1 4) (_x41 : ¬ p true 4 6) (_x39 : p true 3 6) (_x42 : p true 5 6) (_x37 : ¬ p true 3 4) (_x22 : p true 0 1) (_x23 : ¬ p true 0 2) (_x38 : p true 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 2 6 := fun t => c279 h _x27 _x22 _x29 _x38 _x35 t
  have h1 : ¬ p true 2 3 := fun t => c275 h _x27 _x22 _x29 t _x35 _x42
  have h2 : ¬ p true 1 2 := fun t => c267 h _x27 _x22 t _x35 _x38 _x39
  exact c1505 h _x23 h2 h1 h0 _x25 _x30 _x37 _x41
theorem c6575 (_x33 : ¬ p true 2 3) (_x35 : ¬ p true 2 5) (_x25 : ¬ p true 0 4) (_x30 : ¬ p true 1 4) (_x41 : ¬ p true 4 6) (_x31 : p true 1 5) (_x37 : ¬ p true 3 4) (_x24 : p true 0 3) (_x23 : ¬ p true 0 2) (_x38 : p true 3 5) (_x27 : p true 0 6) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c1510 h _x23 t _x33 _x35 _x25 _x30 _x37 _x41)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c1495 h _x23 _x33 _x35 t _x25 _x30 _x37 _x41)
  exact c363 h _x27 _x24 _x38 _x31 h0 h1
theorem c6576 (_x21 : ¬ p false 5 6) (_x9 : p false 1 4) (_x37 : ¬ p true 3 4) (_x22 : p true 0 1) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 5 := Classical.byContradiction (fun t => c6564 h t _x22 _x17 _x6 _x29)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h2 : p false 2 3 := Classical.byContradiction (fun t => c6384 h t _x17 _x6 _x29)
  have h3 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h4 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h3)
  have h5 : ¬ p false 1 5 := fun t => c86 h h0 h4 h2 h1 _x9 t
  have h6 : p true 1 5 := Classical.byContradiction (fun t => c10 h h5 t)
  have h7 : ¬ p false 0 3 := fun t => c6490 h t _x22 _x17 _x6 _x29
  have h8 : p true 0 3 := Classical.byContradiction (fun t => c3 h h7 t)
  have h9 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h10 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h11 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h12 : ¬ p false 3 6 := fun t => c6566 h t _x21 _x9 _x37 _x22 _x17 _x6 _x29
  have h13 : p true 3 6 := Classical.byContradiction (fun t => c18 h h12 t)
  have h14 : p true 4 5 := Classical.byContradiction (fun t => c6573 h t _x21 _x9 _x37 _x22 _x17 _x6 _x29)
  have h15 : ¬ p true 4 6 := fun t => c507 h h10 _x22 _x29 h9 h14 t
  have h16 : ¬ p true 1 4 := fun t => c519 h h10 _x22 t h14 h9 h13
  have h17 : ¬ p true 0 4 := fun t => c513 h t _x22 _x29 h13 h11 h14
  have h18 : ¬ p true 2 5 := fun t => c6574 h t h17 h16 h15 h13 h11 _x37 _x22 h3 h9 h10 _x29
  have h19 : p true 2 3 := Classical.byContradiction (fun t => c6575 h t h18 h17 h16 h15 h6 _x37 h8 h3 h9 h10)
  have h20 : ¬ p true 2 6 := fun t => c291 h h10 _x22 h6 h9 h19 t
  have h21 : ¬ p true 1 2 := fun t => c263 h h10 _x22 t h19 h9 h11
  exact c6291 h h20 h14 _x37 _x9 h17 h18 h21 h11 _x22 h3 h9 h10 _x29
theorem c6577 (_x35 : ¬ p true 2 5) (_x40 : ¬ p true 4 5) (_x21 : p false 5 6) (_x9 : p false 1 4) (_x37 : ¬ p true 3 4) (_x5 : p false 0 5) (_x24 : p true 0 3) (_x22 : p true 0 1) (_x12 : p false 2 3) (_x23 : ¬ p true 0 2) (_x38 : p true 3 5) (_x27 : p true 0 6) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h2 : ¬ p false 1 5 := fun t => c86 h _x5 h1 _x12 h0 _x9 t
  have h3 : p true 1 5 := Classical.byContradiction (fun t => c10 h h2 t)
  have h4 : ¬ p false 4 6 := fun t => c624 h _x5 h1 _x12 h0 t _x21
  have h5 : p true 4 6 := Classical.byContradiction (fun t => c20 h h4 t)
  have h6 : ¬ p true 1 4 := fun t => c571 h _x27 _x24 _x38 h3 t h5
  have h7 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h8 : ¬ p false 1 6 := fun t => c834 h t _x9 h0 _x12 h7 _x21
  have h9 : p true 1 6 := Classical.byContradiction (fun t => c11 h h8 t)
  have h10 : ¬ p true 0 4 := fun t => c573 h t _x24 _x38 h3 h9 h5
  have h11 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h10)
  have h12 : p true 2 3 := Classical.byContradiction (fun t => c6567 h t h10 h6 _x35 _x40 h3 _x37 _x24 _x23 _x38 _x27)
  have h13 : ¬ p false 2 6 := fun t => c716 h _x5 h11 h0 _x12 t _x21
  have h14 : ¬ p true 2 6 := fun t => c291 h _x27 _x22 h3 _x38 h12 t
  exact c15 h h13 h14
theorem c6578 (_x9 : p false 1 4) (_x37 : ¬ p true 3 4) (_x22 : p true 0 1) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c6564 h t _x22 _x17 _x6 _x29)
  have h2 : ¬ p false 0 3 := fun t => c6490 h t _x22 _x17 _x6 _x29
  have h3 : p true 0 3 := Classical.byContradiction (fun t => c3 h h2 t)
  have h4 : p false 2 3 := Classical.byContradiction (fun t => c6384 h t _x17 _x6 _x29)
  have h5 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h6 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h5)
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h8 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h9 : ¬ p false 1 5 := fun t => c86 h h1 h6 h4 h0 _x9 t
  have h10 : p true 1 5 := Classical.byContradiction (fun t => c10 h h9 t)
  have h11 : p false 5 6 := Classical.byContradiction (fun t => c6576 h t _x9 _x37 _x22 _x17 _x6 _x29)
  have h12 : ¬ p false 4 6 := fun t => c624 h h1 h6 h4 h0 t h11
  have h13 : p true 4 6 := Classical.byContradiction (fun t => c20 h h12 t)
  have h14 : ¬ p true 4 5 := fun t => c507 h h8 _x22 _x29 h7 t h13
  have h15 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h14)
  have h16 : p true 2 5 := Classical.byContradiction (fun t => c6577 h t h14 h11 _x9 _x37 h1 h3 _x22 h4 h5 h7 h8)
  have h17 : ¬ p true 2 6 := fun t => c279 h h8 _x22 _x29 h7 h16 t
  have h18 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h17)
  have h19 : ¬ p false 0 4 := fun t => c716 h h1 t h0 h4 h18 h11
  have h20 : ¬ p false 3 6 := fun t => c658 h h1 h6 h18 t h0 h15
  have h21 : p true 0 4 := Classical.byContradiction (fun t => c4 h h19 t)
  have h22 : p true 3 6 := Classical.byContradiction (fun t => c18 h h20 t)
  exact c529 h h21 _x22 h10 h7 h22 h13
theorem c6579 (_x41 : p true 4 6) (_x28 : ¬ p true 1 2) (_x34 : ¬ p true 2 4) (_x40 : ¬ p true 4 5) (_x30 : p true 1 4) (_x24 : p true 0 3) (_x22 : p true 0 1) (_x23 : ¬ p true 0 2) (_x38 : p true 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 1 5 := fun t => c571 h _x27 _x24 _x38 t _x30 _x41
  have h1 : ¬ p true 0 5 := fun t => c615 h _x27 t _x38 _x29 _x30 _x41
  have h2 : ¬ p true 5 6 := fun t => c525 h _x24 _x22 _x30 _x41 t _x38
  have h3 : ¬ p true 2 3 := fun t => c6211 h _x30 _x24 _x41 _x22 t _x23 _x38 _x27 _x29
  exact c1559 h _x23 _x28 h3 _x34 h1 h0 _x40 h2
theorem c6580 (_x35 : p true 2 5) (_x40 : ¬ p true 4 5) (_x30 : p true 1 4) (_x37 : ¬ p true 3 4) (_x5 : p false 0 5) (_x24 : p true 0 3) (_x22 : p true 0 1) (_x12 : p false 2 3) (_x23 : ¬ p true 0 2) (_x38 : p true 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h3 : ¬ p true 2 6 := fun t => c279 h _x27 _x22 _x29 _x38 _x35 t
  have h4 : ¬ p true 2 4 := fun t => c49 h _x24 _x22 _x30 t _x35 _x38
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h3)
  have h6 : ¬ p false 3 6 := fun t => c658 h _x5 h2 h5 t h1 h0
  have h7 : p true 3 6 := Classical.byContradiction (fun t => c18 h h6 t)
  have h8 : ¬ p true 1 2 := fun t => c267 h _x27 _x22 t _x35 _x38 h7
  have h9 : ¬ p true 4 6 := fun t => c6579 h t h8 h4 _x40 _x30 _x24 _x22 _x23 _x38 _x27 _x29
  have h10 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h9)
  have h11 : ¬ p false 5 6 := fun t => c624 h _x5 h2 _x12 h1 h10 t
  have h12 : p true 5 6 := Classical.byContradiction (fun t => c21 h h11 t)
  have h13 : ¬ p true 2 3 := fun t => c275 h _x27 _x22 _x29 t _x35 h12
  exact c6572 h h9 h8 h13 h3 _x40 h12 _x37 _x22 _x23 _x38 _x27 _x29
theorem c6581 (_x33 : ¬ p true 2 3) (_x25 : ¬ p true 0 4) (_x42 : p true 5 6) (_x39 : p true 3 6) (_x41 : ¬ p true 4 6) (_x40 : ¬ p true 4 5) (_x37 : ¬ p true 3 4) (_x24 : p true 0 3) (_x22 : p true 0 1) (_x23 : ¬ p true 0 2) (_x38 : p true 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c6506 h t _x40 _x37 _x25 _x33 _x41 _x22 _x23 _x38 _x27 _x29)
  exact c6505 h h0 _x39 _x40 _x37 _x25 _x42 _x33 _x41 _x24 _x22 _x23 _x38 _x27
theorem c6582 (_x41 : ¬ p true 4 6) (_x40 : ¬ p true 4 5) (_x30 : p true 1 4) (_x37 : ¬ p true 3 4) (_x5 : p false 0 5) (_x24 : p true 0 3) (_x22 : p true 0 1) (_x12 : p false 2 3) (_x23 : ¬ p true 0 2) (_x38 : p true 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 2 5 := fun t => c6580 h t _x40 _x30 _x37 _x5 _x24 _x22 _x12 _x23 _x38 _x27 _x29
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h5 : ¬ p false 3 6 := fun t => c630 h _x5 h3 _x12 t h4 h1
  have h6 : ¬ p false 5 6 := fun t => c624 h _x5 h3 _x12 h2 h4 t
  have h7 : p true 3 6 := Classical.byContradiction (fun t => c18 h h5 t)
  have h8 : p true 5 6 := Classical.byContradiction (fun t => c21 h h6 t)
  have h9 : ¬ p true 0 4 := fun t => c587 h _x27 t _x30 _x29 _x38 h8
  have h10 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h9)
  have h11 : p true 2 3 := Classical.byContradiction (fun t => c6581 h t h9 h8 h7 _x41 _x40 _x37 _x24 _x22 _x23 _x38 _x27 _x29)
  have h12 : ¬ p true 1 2 := fun t => c263 h _x27 _x22 t h11 _x38 h8
  have h13 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h12)
  have h14 : p true 2 6 := Classical.byContradiction (fun t => c1498 h _x23 h12 h0 t h9 _x37 _x40 _x41)
  have h15 : ¬ p false 1 5 := fun t => c140 h _x5 h10 h2 _x12 h13 t
  have h16 : ¬ p true 1 5 := fun t => c291 h _x27 _x22 t _x38 h11 h14
  exact c10 h h15 h16
theorem c6583 (_x28 : ¬ p true 1 2) (_x41 : p true 4 6) (_x40 : ¬ p true 4 5) (_x30 : p true 1 4) (_x24 : p true 0 3) (_x22 : p true 0 1) (_x23 : ¬ p true 0 2) (_x38 : p true 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 2 3 := fun t => c6211 h _x30 _x24 _x41 _x22 t _x23 _x38 _x27 _x29
  have h1 : ¬ p true 5 6 := fun t => c525 h _x24 _x22 _x30 _x41 t _x38
  have h2 : ¬ p true 0 5 := fun t => c615 h _x27 t _x38 _x29 _x30 _x41
  have h3 : ¬ p true 1 5 := fun t => c571 h _x27 _x24 _x38 t _x30 _x41
  have h4 : p true 2 4 := Classical.byContradiction (fun t => c6579 h _x41 _x28 t _x40 _x30 _x24 _x22 _x23 _x38 _x27 _x29)
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c1554 h _x23 _x28 h0 t h2 h3 _x40 h1)
  exact c231 h _x27 _x24 _x29 _x30 h4 h5
theorem c6584 (_x40 : ¬ p true 4 5) (_x37 : ¬ p true 3 4) (_x22 : p true 0 1) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 1 4 := fun t => c6578 h t _x37 _x22 _x17 _x6 _x29
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c9 h h0 t)
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c6564 h t _x22 _x17 _x6 _x29)
  have h4 : ¬ p false 0 3 := fun t => c6490 h t _x22 _x17 _x6 _x29
  have h5 : p true 0 3 := Classical.byContradiction (fun t => c3 h h4 t)
  have h6 : p false 2 3 := Classical.byContradiction (fun t => c6384 h t _x17 _x6 _x29)
  have h7 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h8 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h7)
  have h9 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h10 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h11 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h12 : p true 4 6 := Classical.byContradiction (fun t => c6582 h t _x40 h1 _x37 h3 h5 _x22 h6 h7 h9 h10 _x29)
  have h13 : ¬ p true 1 5 := fun t => c571 h h10 h5 h9 t h1 h12
  have h14 : ¬ p true 0 5 := fun t => c615 h h10 t h9 _x29 h1 h12
  have h15 : ¬ p true 5 6 := fun t => c525 h h5 _x22 h1 h12 t h9
  have h16 : ¬ p true 2 3 := fun t => c6211 h h1 h5 h12 _x22 t h7 h9 h10 _x29
  have h17 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h13)
  have h18 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h15)
  have h19 : ¬ p false 0 1 := fun t => c68 h h8 t h17 h11 h2 h6
  have h20 : ¬ p false 4 6 := fun t => c624 h h3 h8 h6 h2 t h18
  have h21 : p true 1 2 := Classical.byContradiction (fun t => c6583 h t h12 _x40 h1 h5 _x22 h7 h9 h10 _x29)
  have h22 : ¬ p true 2 4 := fun t => c227 h h10 h5 _x29 h21 t h12
  have h23 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h22)
  have h24 : p true 2 6 := Classical.byContradiction (fun t => c1544 h h7 h16 h22 t h14 h13 _x40 h15)
  have h25 : ¬ p false 3 6 := fun t => c636 h h3 h8 h23 h2 t h18
  have h26 : ¬ p false 1 3 := fun t => c94 h h3 h8 h23 h2 t h17
  have h27 : ¬ p true 0 4 := fun t => c229 h t h5 _x29 h21 h24 h12
  have h28 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h27)
  have h29 : ¬ p false 2 6 := fun t => c716 h h3 h28 h2 h6 t h18
  have h30 : ¬ p false 1 2 := fun t => c140 h h3 h28 h2 h6 t h17
  exact c1386 h h19 h30 h26 h0 _x6 h29 h25 h20
theorem c6585 (_x37 : ¬ p true 3 4) (_x22 : p true 0 1) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 5 := Classical.byContradiction (fun t => c6564 h t _x22 _x17 _x6 _x29)
  have h1 : ¬ p false 0 3 := fun t => c6490 h t _x22 _x17 _x6 _x29
  have h2 : p true 0 3 := Classical.byContradiction (fun t => c3 h h1 t)
  have h3 : p false 2 3 := Classical.byContradiction (fun t => c6384 h t _x17 _x6 _x29)
  have h4 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h5 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h4)
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h7 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h8 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h9 : ¬ p false 1 4 := fun t => c6578 h t _x37 _x22 _x17 _x6 _x29
  have h10 : p true 1 4 := Classical.byContradiction (fun t => c9 h h9 t)
  have h11 : p true 4 5 := Classical.byContradiction (fun t => c6584 h t _x37 _x22 _x17 _x6 _x29)
  have h12 : ¬ p true 4 6 := fun t => c507 h h7 _x22 _x29 h6 h11 t
  have h13 : ¬ p true 5 6 := fun t => c551 h h7 h2 _x29 h10 h11 t
  have h14 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h12)
  have h15 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h13)
  exact c624 h h0 h5 h3 h8 h14 h15
theorem c6586 (_x33 : ¬ p true 2 3) (_x32 : ¬ p true 1 6) (_x39 : ¬ p true 3 6) (_x30 : p true 1 4) (_x42 : ¬ p true 5 6) (_x41 : ¬ p true 4 6) (_x40 : p true 4 5) (_x37 : p true 3 4) (_x24 : p true 0 3) (_x22 : p true 0 1) (_x23 : ¬ p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c6494 h t _x33 _x42 _x32 _x39 _x41 _x30 _x24 _x22 _x23 _x38)
  have h1 : ¬ p true 2 4 := fun t => c29 h _x24 _x22 h0 t _x40 _x38
  have h2 : ¬ p true 2 5 := fun t => c33 h _x24 _x22 h0 t _x40 _x37
  exact c1592 h _x23 _x33 h1 h2 _x32 _x39 _x41 _x42
theorem c6587 (_x30 : p true 1 4) (_x42 : ¬ p true 5 6) (_x41 : ¬ p true 4 6) (_x40 : p true 4 5) (_x37 : p true 3 4) (_x5 : p false 0 5) (_x24 : p true 0 3) (_x22 : p true 0 1) (_x12 : p false 2 3) (_x23 : ¬ p true 0 2) (_x38 : p true 3 5) (_x27 : p true 0 6) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h2 : ¬ p true 3 6 := fun t => c519 h _x27 _x22 _x30 _x40 _x38 t
  have h3 : ¬ p true 1 6 := fun t => c575 h _x27 _x24 _x38 _x40 _x30 t
  have h4 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h2)
  have h5 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h3)
  have h6 : ¬ p false 1 5 := fun t => c328 h _x5 h1 _x12 h4 h5 t
  have h7 : p true 1 5 := Classical.byContradiction (fun t => c10 h h6 t)
  have h8 : p true 2 3 := Classical.byContradiction (fun t => c6586 h t h3 h2 _x30 _x42 _x41 _x40 _x37 _x24 _x22 _x23 _x38)
  have h9 : ¬ p true 2 4 := fun t => c67 h _x24 _x22 h7 _x40 t h8
  have h10 : ¬ p true 2 5 := fun t => c55 h _x24 _x22 _x30 _x40 t h8
  have h11 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h9)
  have h12 : p true 1 2 := Classical.byContradiction (fun t => c1597 h _x23 t h9 h10 h3 h2 _x41 _x42)
  have h13 : ¬ p false 0 4 := fun t => c708 h _x5 t h11 _x12 h4 h0
  have h14 : ¬ p true 0 4 := fun t => c117 h t _x24 h8 h12 h7 _x40
  exact c4 h h13 h14
theorem c6588 (_x40 : p true 4 5) (_x37 : p true 3 4) (_x5 : p false 0 5) (_x24 : p true 0 3) (_x22 : p true 0 1) (_x12 : p false 2 3) (_x23 : ¬ p true 0 2) (_x38 : p true 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h1 : ¬ p true 4 6 := fun t => c507 h _x27 _x22 _x29 _x38 _x40 t
  have h2 : ¬ p true 5 6 := fun t => c503 h _x27 _x22 _x29 _x37 _x40 t
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h1)
  have h4 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h2)
  have h5 : ¬ p true 1 4 := fun t => c6587 h t h2 h1 _x40 _x37 _x5 _x24 _x22 _x12 _x23 _x38 _x27
  have h6 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h5)
  have h7 : ¬ p false 1 2 := fun t => c432 h _x5 h0 t h6 h3 h4
  have h8 : p true 1 2 := Classical.byContradiction (fun t => c7 h h7 t)
  have h9 : ¬ p true 2 4 := fun t => c29 h _x24 _x22 h8 t _x40 _x38
  have h10 : ¬ p true 2 5 := fun t => c33 h _x24 _x22 h8 t _x40 _x37
  have h11 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h9)
  have h12 : ¬ p false 1 6 := fun t => c444 h _x5 h0 h11 h6 t h4
  have h13 : p true 1 6 := Classical.byContradiction (fun t => c11 h h12 t)
  have h14 : ¬ p true 0 4 := fun t => c605 h _x27 t _x40 _x38 _x29 h13
  have h15 : ¬ p true 0 5 := fun t => c621 h _x27 t _x40 _x37 _x29 h13
  have h16 : ¬ p true 1 5 := fun t => c567 h _x27 _x24 _x37 _x40 t h13
  exact c1805 h h14 h5 h9 h1 h15 h16 h10 h2
theorem c6589 (_x42 : ¬ p true 5 6) (_x30 : ¬ p true 1 4) (_x18 : ¬ p false 3 6) (_x41 : ¬ p true 4 6) (_x37 : p true 3 4) (_x5 : p false 0 5) (_x3 : ¬ p false 0 3) (_x22 : p true 0 1) (_x12 : p false 2 3) (_x2 : p false 0 2) (_x17 : ¬ p false 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h1 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h3 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h5 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h6 : ¬ p false 3 4 := fun t => c624 h _x5 _x2 _x12 t h2 h5
  have h7 : ¬ p false 1 2 := fun t => c432 h _x5 _x2 t h0 h2 h5
  have h8 : p true 1 2 := Classical.byContradiction (fun t => c7 h h7 t)
  have h9 : ¬ p true 2 4 := fun t => c147 h _x27 _x22 h8 t _x37 h1
  have h10 : ¬ p true 2 5 := fun t => c267 h _x27 _x22 h8 t h4 h1
  have h11 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h9)
  have h12 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h10)
  have h13 : ¬ p false 1 6 := fun t => c444 h _x5 _x2 h11 h0 t h5
  have h14 : ¬ p false 0 1 := fun t => c404 h _x2 t h0 h2 h5 h12
  have h15 : p false 1 5 := Classical.byContradiction (fun t => c1223 h h14 h7 t h13 _x3 h6 _x17 _x18)
  have h16 : ¬ p false 2 6 := fun t => c462 h _x5 _x2 t h2 h0 h15
  have h17 : p true 2 6 := Classical.byContradiction (fun t => c15 h h16 t)
  have h18 : p true 1 5 := Classical.byContradiction (fun t => c5883 h h8 t _x30 _x41 _x42 h10 h9 h17 _x37 h4 _x27 _x29)
  exact c363 h _x27 h3 h4 h18 h8 h17
theorem c6590 (_x28 : p true 1 2) (_x42 : p true 5 6) (_x30 : ¬ p true 1 4) (_x41 : ¬ p true 4 6) (_x40 : ¬ p true 4 5) (_x37 : p true 3 4) (_x5 : p false 0 5) (_x24 : p true 0 3) (_x22 : p true 0 1) (_x23 : ¬ p true 0 2) (_x38 : p true 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h3 : ¬ p true 2 3 := fun t => c263 h _x27 _x22 _x28 t _x38 _x42
  have h4 : ¬ p true 2 5 := fun t => c347 h _x27 _x24 _x29 _x28 t _x42
  have h5 : ¬ p true 2 6 := fun t => c273 h _x24 _x22 _x28 t _x42 _x38
  have h6 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h5)
  have h7 : p true 0 4 := Classical.byContradiction (fun t => c1494 h _x23 h3 h4 h5 t _x30 _x40 _x41)
  have h8 : ¬ p false 1 6 := fun t => c458 h _x5 h2 h6 t h0 h1
  have h9 : ¬ p true 1 6 := fun t => c547 h h7 _x22 t _x42 _x38 _x37
  exact c11 h h8 h9
theorem c6591 (_x30 : ¬ p true 1 4) (_x41 : ¬ p true 4 6) (_x22 : p true 0 1) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h0)
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c6564 h t _x22 _x17 _x6 _x29)
  have h3 : p false 2 3 := Classical.byContradiction (fun t => c6384 h t _x17 _x6 _x29)
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h6 : ¬ p false 0 3 := fun t => c6490 h t _x22 _x17 _x6 _x29
  have h7 : p true 0 3 := Classical.byContradiction (fun t => c3 h h6 t)
  have h8 : p true 3 4 := Classical.byContradiction (fun t => c6585 h t _x22 _x17 _x6 _x29)
  have h9 : ¬ p true 4 5 := fun t => c6588 h t h8 h2 h7 _x22 h3 h0 h5 h4 _x29
  have h10 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h9)
  have h11 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h12 : ¬ p false 3 6 := fun t => c630 h h2 h1 h3 t h11 h10
  have h13 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h14 : ¬ p false 1 3 := fun t => c82 h h2 h1 h3 t h13 h10
  have h15 : p true 5 6 := Classical.byContradiction (fun t => c6589 h t _x30 h12 _x41 h8 h2 h6 _x22 h3 h1 _x17 h4 _x29)
  have h16 : ¬ p true 1 2 := fun t => c6590 h t h15 _x30 _x41 h9 h8 h2 h7 _x22 h0 h5 h4 _x29
  have h17 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h16)
  have h18 : ¬ p false 1 6 := fun t => c438 h h2 h1 h17 t h11 h10
  have h19 : ¬ p false 5 6 := fun t => c432 h h2 h1 h17 h13 h11 t
  have h20 : p true 1 6 := Classical.byContradiction (fun t => c11 h h18 t)
  have h21 : ¬ p true 0 4 := fun t => c547 h t _x22 h20 h15 h5 h8
  have h22 : p true 2 3 := Classical.byContradiction (fun t => c6532 h h21 h9 _x41 h16 t _x30 _x22 h0 h5 h4 _x29)
  have h23 : ¬ p true 2 5 := fun t => c275 h h4 _x22 _x29 h22 t h15
  have h24 : ¬ p true 1 5 := fun t => c6284 h t h9 _x30 h8 h21 h23 h16 _x22 h22 h0 h5 h4
  have h25 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h24)
  have h26 : ¬ p false 3 4 := fun t => c86 h h2 h1 h3 t h13 h25
  have h27 : ¬ p false 2 6 := fun t => c462 h h2 h1 t h11 h13 h25
  exact c1725 h h6 h14 h26 _x17 _x6 h18 h27 h19
theorem c6592 (_x36 : p true 2 6) (_x28 : ¬ p true 1 2) (_x16 : ¬ p false 3 4) (_x30 : p true 1 4) (_x18 : ¬ p false 3 6) (_x20 : p false 4 6) (_x40 : ¬ p true 4 5) (_x37 : p true 3 4) (_x5 : p false 0 5) (_x3 : ¬ p false 0 3) (_x22 : p true 0 1) (_x23 : ¬ p true 0 2) (_x17 : ¬ p false 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h3 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h4 : ¬ p false 1 6 := fun t => c438 h _x5 h1 h3 t _x20 h2
  have h5 : p true 1 6 := Classical.byContradiction (fun t => c11 h h4 t)
  have h6 : ¬ p true 0 5 := fun t => c617 h _x27 t h0 _x37 _x30 h5
  have h7 : ¬ p true 5 6 := fun t => c515 h _x27 _x22 _x30 _x37 h0 t
  have h8 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h7)
  have h9 : ¬ p false 1 4 := fun t => c432 h _x5 h1 h3 t _x20 h8
  have h10 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h11 : ¬ p true 2 3 := fun t => c171 h _x27 _x22 _x30 _x37 t _x36
  have h12 : ¬ p true 2 4 := fun t => c159 h _x27 _x22 _x29 _x37 t _x36
  have h13 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h12)
  have h14 : p true 1 5 := Classical.byContradiction (fun t => c1559 h _x23 _x28 h11 h12 h6 t _x40 h7)
  have h15 : ¬ p false 0 1 := fun t => c384 h _x5 t h3 h13 _x20 h8
  have h16 : ¬ p true 0 4 := fun t => c591 h _x27 t _x30 h14 h0 h10
  have h17 : p false 1 5 := Classical.byContradiction (fun t => c1218 h h15 h9 t h4 _x3 _x16 _x17 _x18)
  have h18 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h16)
  exact c436 h h18 h1 h3 h17 h8 _x20
theorem c6593 (_x28 : ¬ p true 1 2) (_x16 : ¬ p false 3 4) (_x30 : p true 1 4) (_x18 : ¬ p false 3 6) (_x20 : p false 4 6) (_x40 : ¬ p true 4 5) (_x37 : p true 3 4) (_x5 : p false 0 5) (_x3 : ¬ p false 0 3) (_x22 : p true 0 1) (_x23 : ¬ p true 0 2) (_x17 : ¬ p false 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : ¬ p true 5 6 := fun t => c515 h _x27 _x22 _x30 _x37 h0 t
  have h2 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h1)
  have h3 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h5 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h6 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h7 : ¬ p false 1 6 := fun t => c438 h _x5 h5 h6 t _x20 h4
  have h8 : ¬ p false 1 4 := fun t => c432 h _x5 h5 h6 t _x20 h2
  have h9 : p true 1 6 := Classical.byContradiction (fun t => c11 h h7 t)
  have h10 : ¬ p true 0 5 := fun t => c617 h _x27 t h0 _x37 _x30 h9
  have h11 : ¬ p true 2 6 := fun t => c6592 h t _x28 _x16 _x30 _x18 _x20 _x40 _x37 _x5 _x3 _x22 _x23 _x17 _x27 _x29
  have h12 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h11)
  have h13 : ¬ p false 0 1 := fun t => c390 h _x5 t h6 h12 _x20 h4
  have h14 : p false 1 5 := Classical.byContradiction (fun t => c1218 h h13 h8 t h7 _x3 _x16 _x17 _x18)
  have h15 : ¬ p false 0 4 := fun t => c488 h _x5 t _x20 h12 h6 h14
  have h16 : p true 0 4 := Classical.byContradiction (fun t => c4 h h15 t)
  have h17 : ¬ p true 1 5 := fun t => c591 h _x27 h16 _x30 t h0 h3
  have h18 : p true 2 3 := Classical.byContradiction (fun t => c6452 h _x28 h10 h17 h16 h1 _x40 h3 t _x22 _x23 _x29)
  have h19 : p true 2 4 := Classical.byContradiction (fun t => c1549 h _x23 _x28 t h11 h10 h17 _x40 h1)
  exact c167 h _x27 _x22 _x30 h19 h18 h3
theorem c6594 (_x25 : p true 0 4) (_x26 : ¬ p true 0 5) (_x34 : ¬ p true 2 4) (_x36 : ¬ p true 2 6) (_x28 : p true 1 2) (_x42 : ¬ p true 5 6) (_x30 : p true 1 4) (_x39 : p true 3 6) (_x40 : ¬ p true 4 5) (_x23 : ¬ p true 0 2) (_x38 : p true 3 5) (_x27 : p true 0 6) : False := by
  have h0 : ¬ p true 2 3 := fun t => c251 h _x27 _x25 _x30 _x28 t _x39
  have h1 : ¬ p true 1 5 := fun t => c591 h _x27 _x25 _x30 t _x38 _x39
  exact c1544 h _x23 h0 _x34 _x36 _x26 h1 _x40 _x42
theorem c6595 (_x7 : p false 1 2) (_x9 : ¬ p false 1 4) (_x4 : p false 0 4) (_x11 : ¬ p false 1 6) (_x15 : p false 2 6) (_x16 : ¬ p false 3 4) (_x21 : p false 5 6) (_x18 : ¬ p false 3 6) (_x20 : p false 4 6) (_x19 : p false 4 5) (_x5 : p false 0 5) (_x3 : ¬ p false 0 3) (_x2 : p false 0 2) (_x17 : ¬ p false 3 5) : False := by
  have h0 : ¬ p false 0 1 := fun t => c390 h _x5 t _x7 _x15 _x20 _x19
  have h1 : ¬ p false 1 5 := fun t => c436 h _x4 _x2 _x7 t _x21 _x20
  exact c1218 h h0 _x9 h1 _x11 _x3 _x16 _x17 _x18
theorem c6596 (_x9 : ¬ p false 1 4) (_x4 : p false 0 4) (_x11 : ¬ p false 1 6) (_x14 : p false 2 5) (_x15 : p false 2 6) (_x16 : ¬ p false 3 4) (_x21 : p false 5 6) (_x18 : ¬ p false 3 6) (_x20 : p false 4 6) (_x19 : p false 4 5) (_x5 : p false 0 5) (_x3 : ¬ p false 0 3) (_x2 : p false 0 2) (_x17 : ¬ p false 3 5) : False := by
  have h0 : ¬ p false 1 2 := fun t => c6595 h t _x9 _x4 _x11 _x15 _x16 _x21 _x18 _x20 _x19 _x5 _x3 _x2 _x17
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c1213 h h0 _x9 t _x11 _x3 _x16 _x17 _x18)
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c1228 h t h0 _x9 _x11 _x3 _x16 _x17 _x18)
  exact c408 h _x4 h2 h1 _x14 _x15 _x20
theorem c6597 (_x4 : p false 0 4) (_x11 : ¬ p false 1 6) (_x17 : ¬ p false 3 5) (_x14 : p false 2 5) (_x15 : p false 2 6) (_x16 : ¬ p false 3 4) (_x21 : p false 5 6) (_x18 : ¬ p false 3 6) (_x20 : p false 4 6) (_x19 : p false 4 5) (_x5 : p false 0 5) (_x3 : ¬ p false 0 3) (_x2 : p false 0 2) : False := by
  have h0 : p false 1 4 := Classical.byContradiction (fun t => c6596 h t _x4 _x11 _x14 _x15 _x16 _x21 _x18 _x20 _x19 _x5 _x3 _x2 _x17)
  have h1 : ¬ p false 1 5 := fun t => c464 h _x4 _x2 _x15 _x21 t h0
  have h2 : ¬ p false 1 2 := fun t => c432 h _x5 _x2 t h0 _x20 _x21
  have h3 : ¬ p false 0 1 := fun t => c402 h _x5 t h0 _x20 _x15 _x14
  exact c1223 h h3 h2 h1 _x11 _x3 _x16 _x17 _x18
theorem c6598 (_x11 : ¬ p false 1 6) (_x14 : p false 2 5) (_x34 : ¬ p true 2 4) (_x28 : p true 1 2) (_x16 : ¬ p false 3 4) (_x42 : ¬ p true 5 6) (_x30 : p true 1 4) (_x18 : ¬ p false 3 6) (_x20 : p false 4 6) (_x40 : ¬ p true 4 5) (_x37 : p true 3 4) (_x5 : p false 0 5) (_x3 : ¬ p false 0 3) (_x23 : ¬ p true 0 2) (_x17 : ¬ p false 3 5) (_x27 : p true 0 6) : False := by
  have h0 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h1 : ¬ p true 2 6 := fun t => c243 h _x27 h0 _x37 _x30 _x28 t
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h1)
  have h3 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h4 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h6 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h8 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h9 : ¬ p true 0 5 := fun t => c617 h _x27 t h7 _x37 _x30 h8
  have h10 : ¬ p true 0 4 := fun t => c6594 h t h9 _x34 h1 _x28 _x42 _x30 h4 _x40 _x23 h7 _x27
  have h11 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h10)
  exact c6597 h h11 _x11 _x17 _x14 h2 _x16 h3 _x18 _x20 h5 _x5 _x3 h6
theorem c6599 (_x41 : ¬ p true 4 6) (_x22 : p true 0 1) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h3 : p false 2 3 := Classical.byContradiction (fun t => c6384 h t _x17 _x6 _x29)
  have h4 : ¬ p false 0 3 := fun t => c6490 h t _x22 _x17 _x6 _x29
  have h5 : p true 0 3 := Classical.byContradiction (fun t => c3 h h4 t)
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c6564 h t _x22 _x17 _x6 _x29)
  have h7 : p true 3 4 := Classical.byContradiction (fun t => c6585 h t _x22 _x17 _x6 _x29)
  have h8 : ¬ p true 4 5 := fun t => c6588 h t h7 h6 h5 _x22 h3 h2 h1 h0 _x29
  have h9 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h8)
  have h10 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h2)
  have h11 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h12 : ¬ p false 3 6 := fun t => c630 h h6 h10 h3 t h11 h9
  have h13 : p true 3 6 := Classical.byContradiction (fun t => c18 h h12 t)
  have h14 : p true 1 4 := Classical.byContradiction (fun t => c6591 h t _x41 _x22 _x17 _x6 _x29)
  have h15 : ¬ p true 5 6 := fun t => c515 h h0 _x22 h14 h7 h1 t
  have h16 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h15)
  have h17 : ¬ p false 3 4 := fun t => c624 h h6 h10 h3 t h11 h16
  have h18 : p true 1 2 := Classical.byContradiction (fun t => c6593 h t h17 h14 h12 h11 h8 h7 h6 h4 _x22 h2 _x17 h0 _x29)
  have h19 : ¬ p true 2 6 := fun t => c243 h h0 h5 h7 h14 h18 t
  have h20 : ¬ p true 2 4 := fun t => c147 h h0 _x22 h18 t h7 h13
  have h21 : ¬ p true 2 5 := fun t => c267 h h0 _x22 h18 t h1 h13
  have h22 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h19)
  have h23 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h20)
  have h24 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h21)
  have h25 : p false 1 6 := Classical.byContradiction (fun t => c6598 h t h24 h20 h18 h17 h15 h14 h12 h11 h8 h7 h6 h4 h2 _x17 h0)
  have h26 : ¬ p false 1 2 := fun t => c438 h h6 h10 t h25 h11 h9
  have h27 : ¬ p false 1 5 := fun t => c448 h h6 h10 h23 h11 h25 t
  have h28 : ¬ p false 0 1 := fun t => c418 h h6 t h25 h22 h23 h9
  have h29 : ¬ p false 1 4 := fun t => c458 h h6 h10 h22 h25 t h9
  exact c1233 h h28 h26 h29 h27 h4 h17 _x17 h12
theorem c6600 (_x36 : ¬ p true 2 6) (_x20 : p false 4 6) (_x42 : ¬ p true 5 6) (_x31 : ¬ p true 1 5) (_x41 : p true 4 6) (_x40 : ¬ p true 4 5) (_x5 : p false 0 5) (_x24 : p true 0 3) (_x22 : p true 0 1) (_x23 : ¬ p true 0 2) (_x38 : p true 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h3 : ¬ p false 1 4 := fun t => c462 h _x5 h1 h2 _x20 t h0
  have h4 : p true 1 4 := Classical.byContradiction (fun t => c9 h h3 t)
  have h5 : ¬ p true 0 5 := fun t => c615 h _x27 t _x38 _x29 h4 _x41
  have h6 : ¬ p true 2 3 := fun t => c6211 h h4 _x24 _x41 _x22 t _x23 _x38 _x27 _x29
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c6583 h t _x41 _x40 h4 _x24 _x22 _x23 _x38 _x27 _x29)
  have h8 : p true 2 4 := Classical.byContradiction (fun t => c1544 h _x23 h6 t _x36 h5 _x31 _x40 _x42)
  exact c227 h _x27 _x24 _x29 h7 h8 _x41
theorem c6601 (_x20 : p false 4 6) (_x42 : ¬ p true 5 6) (_x41 : p true 4 6) (_x40 : ¬ p true 4 5) (_x37 : p true 3 4) (_x5 : p false 0 5) (_x24 : p true 0 3) (_x22 : p true 0 1) (_x23 : ¬ p true 0 2) (_x38 : p true 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h1 : ¬ p true 1 5 := fun t => c527 h _x27 _x22 t _x38 _x37 _x41
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c6600 h t _x20 _x42 h1 _x41 _x40 _x5 _x24 _x22 _x23 _x38 _x27 _x29)
  have h4 : ¬ p true 1 2 := fun t => c153 h _x24 _x22 t h3 _x41 _x37
  have h5 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h4)
  have h6 : ¬ p true 1 4 := fun t => c6583 h h4 _x41 _x40 t _x24 _x22 _x23 _x38 _x27 _x29
  have h7 : ¬ p false 1 4 := fun t => c432 h _x5 h2 h5 t _x20 h0
  exact c9 h h7 h6
theorem c6602 (_x36 : p true 2 6) (_x42 : ¬ p true 5 6) (_x22 : p true 0 1) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h3 : ¬ p false 0 3 := fun t => c6490 h t _x22 _x17 _x6 _x29
  have h4 : p true 0 3 := Classical.byContradiction (fun t => c3 h h3 t)
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c6564 h t _x22 _x17 _x6 _x29)
  have h6 : p true 3 4 := Classical.byContradiction (fun t => c6585 h t _x22 _x17 _x6 _x29)
  have h7 : p false 2 3 := Classical.byContradiction (fun t => c6384 h t _x17 _x6 _x29)
  have h8 : ¬ p true 4 5 := fun t => c6588 h t h6 h5 h4 _x22 h7 h2 h1 h0 _x29
  have h9 : p true 4 6 := Classical.byContradiction (fun t => c6599 h t _x22 _x17 _x6 _x29)
  have h10 : ¬ p false 4 6 := fun t => c6601 h t _x42 h9 h8 h6 h5 h4 _x22 h2 h1 h0 _x29
  have h11 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h12 : ¬ p true 1 5 := fun t => c527 h h0 _x22 t h1 h6 h9
  have h13 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h12)
  have h14 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h8)
  have h15 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h2)
  have h16 : ¬ p true 1 2 := fun t => c153 h h4 _x22 t _x36 h9 h6
  have h17 : ¬ p true 2 4 := fun t => c159 h h0 _x22 _x29 h6 t _x36
  have h18 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h16)
  have h19 : ¬ p true 1 4 := fun t => c6583 h h16 h9 h8 t h4 _x22 h2 h1 h0 _x29
  have h20 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h17)
  have h21 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h19)
  have h22 : ¬ p false 1 3 := fun t => c82 h h5 h15 h7 t h21 h14
  have h23 : ¬ p false 1 6 := fun t => c444 h h5 h15 h20 h21 t h11
  have h24 : ¬ p false 3 4 := fun t => c86 h h5 h15 h7 t h21 h13
  have h25 : p false 2 6 := Classical.byContradiction (fun t => c1726 h h3 h22 h24 _x17 _x6 h23 t h10)
  have h26 : p true 1 6 := Classical.byContradiction (fun t => c11 h h23 t)
  have h27 : ¬ p false 0 4 := fun t => c468 h h5 t h21 h18 h25 h11
  have h28 : ¬ p true 0 5 := fun t => c543 h t _x22 h26 h9 h6 h1
  have h29 : p true 0 4 := Classical.byContradiction (fun t => c4 h h27 t)
  have h30 : p true 2 3 := Classical.byContradiction (fun t => c1559 h h2 h16 t h17 h28 h12 h8 _x42)
  exact c157 h h29 _x22 _x29 h30 _x36 h9
theorem c6603 (_x28 : ¬ p true 1 2) (_x26 : ¬ p true 0 5) (_x25 : p true 0 4) (_x39 : p true 3 6) (_x36 : ¬ p true 2 6) (_x42 : ¬ p true 5 6) (_x31 : ¬ p true 1 5) (_x41 : p true 4 6) (_x40 : ¬ p true 4 5) (_x22 : p true 0 1) (_x23 : ¬ p true 0 2) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 3 := Classical.byContradiction (fun t => c6452 h _x28 _x26 _x31 _x25 _x42 _x40 _x39 t _x22 _x23 _x29)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c1549 h _x23 _x28 t _x36 _x26 _x31 _x40 _x42)
  exact c155 h _x27 _x22 _x29 h0 h1 _x41
theorem c6604 (_x9 : p false 1 4) (_x39 : p true 3 6) (_x36 : ¬ p true 2 6) (_x42 : ¬ p true 5 6) (_x41 : p true 4 6) (_x40 : ¬ p true 4 5) (_x37 : p true 3 4) (_x5 : p false 0 5) (_x24 : p true 0 3) (_x22 : p true 0 1) (_x23 : ¬ p true 0 2) (_x38 : p true 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h2 : ¬ p true 1 5 := fun t => c527 h _x27 _x22 t _x38 _x37 _x41
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h2)
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h5 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h6 : ¬ p false 1 6 := fun t => c458 h _x5 h5 h0 t _x9 h4
  have h7 : ¬ p false 0 4 := fun t => c464 h t h5 h0 h1 h3 _x9
  have h8 : p true 1 6 := Classical.byContradiction (fun t => c11 h h6 t)
  have h9 : p true 0 4 := Classical.byContradiction (fun t => c4 h h7 t)
  have h10 : ¬ p true 0 5 := fun t => c543 h t _x22 h8 _x41 _x37 _x38
  have h11 : p true 1 2 := Classical.byContradiction (fun t => c6603 h t h10 h9 _x39 _x36 _x42 h2 _x41 _x40 _x22 _x23 _x27 _x29)
  have h12 : ¬ p true 2 4 := fun t => c227 h _x27 _x24 _x29 h11 t _x41
  have h13 : ¬ p true 2 3 := fun t => c237 h h9 _x24 t h11 h8 _x41
  exact c1544 h _x23 h13 h12 _x36 h10 h2 _x40 _x42
theorem c6605 (_x30 : p true 1 4) (_x36 : ¬ p true 2 6) (_x42 : ¬ p true 5 6) (_x31 : ¬ p true 1 5) (_x41 : p true 4 6) (_x40 : ¬ p true 4 5) (_x24 : p true 0 3) (_x22 : p true 0 1) (_x23 : ¬ p true 0 2) (_x38 : p true 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 5 := fun t => c615 h _x27 t _x38 _x29 _x30 _x41
  have h1 : ¬ p true 2 3 := fun t => c6211 h _x30 _x24 _x41 _x22 t _x23 _x38 _x27 _x29
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c6583 h t _x41 _x40 _x30 _x24 _x22 _x23 _x38 _x27 _x29)
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c1544 h _x23 h1 t _x36 h0 _x31 _x40 _x42)
  exact c227 h _x27 _x24 _x29 h2 h3 _x41
theorem c6606 (_x42 : ¬ p true 5 6) (_x22 : p true 0 1) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c6585 h t _x22 _x17 _x6 _x29)
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h3 : p true 4 6 := Classical.byContradiction (fun t => c6599 h t _x22 _x17 _x6 _x29)
  have h4 : ¬ p true 1 5 := fun t => c527 h h2 _x22 t h0 h1 h3
  have h5 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h4)
  have h6 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h7 : p false 2 3 := Classical.byContradiction (fun t => c6384 h t _x17 _x6 _x29)
  have h8 : ¬ p false 0 3 := fun t => c6490 h t _x22 _x17 _x6 _x29
  have h9 : p true 0 3 := Classical.byContradiction (fun t => c3 h h8 t)
  have h10 : p false 0 5 := Classical.byContradiction (fun t => c6564 h t _x22 _x17 _x6 _x29)
  have h11 : ¬ p true 4 5 := fun t => c6588 h t h1 h10 h9 _x22 h7 h6 h0 h2 _x29
  have h12 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h11)
  have h13 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h6)
  have h14 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h15 : ¬ p false 4 6 := fun t => c6601 h t _x42 h3 h11 h1 h10 h9 _x22 h6 h0 h2 _x29
  have h16 : ¬ p true 2 6 := fun t => c6602 h t _x42 _x22 _x17 _x6 _x29
  have h17 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h16)
  have h18 : ¬ p true 1 4 := fun t => c6605 h t h16 _x42 h4 h3 h11 h9 _x22 h6 h0 h2 _x29
  have h19 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h18)
  have h20 : ¬ p false 1 3 := fun t => c82 h h10 h13 h7 t h19 h12
  have h21 : ¬ p false 3 4 := fun t => c86 h h10 h13 h7 t h19 h5
  have h22 : ¬ p false 1 6 := fun t => c458 h h10 h13 h17 t h19 h12
  have h23 : ¬ p false 0 1 := fun t => c400 h h13 t h19 h12 h14 h17
  have h24 : ¬ p false 0 4 := fun t => c464 h t h13 h17 h14 h5 h19
  have h25 : ¬ p true 3 6 := fun t => c6604 h h19 t h16 _x42 h3 h11 h1 h10 h9 _x22 h6 h0 h2 _x29
  have h26 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h25)
  have h27 : ¬ p false 2 4 := fun t => c828 h h5 h19 t h7 h26 h14
  have h28 : ¬ p false 1 2 := fun t => c752 h h19 t h7 h26 h14 h12
  exact c1280 h h23 h28 h20 h22 h24 h27 h21 h15
theorem c6607 (_x15 : p false 2 6) (_x16 : ¬ p false 3 4) (_x8 : ¬ p false 1 3) (_x4 : p false 0 4) (_x9 : p false 1 4) (_x10 : p false 1 5) (_x19 : p false 4 5) (_x5 : p false 0 5) (_x3 : ¬ p false 0 3) (_x2 : p false 0 2) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) : False := by
  have h0 : ¬ p false 4 6 := fun t => c462 h _x5 _x2 _x15 t _x9 _x10
  have h1 : ¬ p false 1 6 := fun t => c458 h _x5 _x2 _x15 t _x9 _x19
  have h2 : ¬ p false 5 6 := fun t => c464 h _x4 _x2 _x15 t _x10 _x9
  exact c1724 h _x3 _x8 _x16 _x17 _x6 h1 h0 h2
theorem c6608 (_x21 : ¬ p false 5 6) (_x7 : p false 1 2) (_x15 : ¬ p false 2 6) (_x16 : ¬ p false 3 4) (_x8 : ¬ p false 1 3) (_x19 : p false 4 5) (_x5 : p false 0 5) (_x3 : ¬ p false 0 3) (_x2 : p false 0 2) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) : False := by
  have h0 : p false 1 6 := Classical.byContradiction (fun t => c1725 h _x3 _x8 _x16 _x17 _x6 t _x15 _x21)
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c1723 h _x3 _x8 _x16 _x17 _x6 _x15 t _x21)
  exact c438 h _x5 _x2 _x7 h0 h1 _x19
theorem c6609 (_x22 : p true 0 1) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 3 := Classical.byContradiction (fun t => c6384 h t _x17 _x6 _x29)
  have h1 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h1)
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h5 : ¬ p false 0 3 := fun t => c6490 h t _x22 _x17 _x6 _x29
  have h6 : p true 0 3 := Classical.byContradiction (fun t => c3 h h5 t)
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c6564 h t _x22 _x17 _x6 _x29)
  have h8 : p true 3 4 := Classical.byContradiction (fun t => c6585 h t _x22 _x17 _x6 _x29)
  have h9 : ¬ p true 4 5 := fun t => c6588 h t h8 h7 h6 _x22 h0 h1 h3 h4 _x29
  have h10 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h9)
  have h11 : p true 4 6 := Classical.byContradiction (fun t => c6599 h t _x22 _x17 _x6 _x29)
  have h12 : ¬ p true 1 5 := fun t => c527 h h4 _x22 t h3 h8 h11
  have h13 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h12)
  have h14 : p true 5 6 := Classical.byContradiction (fun t => c6606 h t _x22 _x17 _x6 _x29)
  have h15 : ¬ p true 1 4 := fun t => c515 h h4 _x22 t h8 h3 h14
  have h16 : ¬ p true 0 4 := fun t => c509 h t _x22 _x29 h3 h14 h11
  have h17 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h15)
  have h18 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h16)
  have h19 : ¬ p false 1 3 := fun t => c82 h h7 h2 h0 t h17 h10
  have h20 : ¬ p false 3 4 := fun t => c86 h h7 h2 h0 t h17 h13
  have h21 : ¬ p false 2 6 := fun t => c6607 h t h20 h19 h18 h17 h13 h10 h7 h5 h2 _x17 _x6
  have h22 : p true 2 6 := Classical.byContradiction (fun t => c15 h h21 t)
  have h23 : ¬ p true 2 5 := fun t => c279 h h4 _x22 _x29 h3 t h22
  have h24 : ¬ p true 1 2 := fun t => c153 h h6 _x22 t h22 h11 h8
  have h25 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h23)
  have h26 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h24)
  have h27 : p false 5 6 := Classical.byContradiction (fun t => c6608 h t h26 h21 h20 h19 h10 h7 h5 h2 _x17 _x6)
  have h28 : ¬ p false 1 6 := fun t => c456 h h18 h2 h25 h27 t h17
  have h29 : ¬ p false 4 6 := fun t => c432 h h7 h2 h26 h17 t h27
  exact c1726 h h5 h19 h20 _x17 _x6 h28 h21 h29
theorem c6610 (_x20 : p false 4 6) (_x16 : ¬ p false 3 4) (_x10 : p false 1 5) (_x15 : ¬ p false 2 6) (_x18 : ¬ p false 3 6) (_x21 : p false 5 6) (_x8 : ¬ p false 1 3) (_x9 : p false 1 4) (_x5 : p false 0 5) (_x1 : p false 0 1) (_x2 : p false 0 2) (_x17 : ¬ p false 3 5) : False := by
  have h0 : ¬ p false 1 2 := fun t => c432 h _x5 _x2 t _x9 _x20 _x21
  have h1 : ¬ p false 2 5 := fun t => c404 h _x2 _x1 _x9 _x20 _x21 t
  have h2 : ¬ p false 2 4 := fun t => c416 h _x2 _x1 _x10 _x21 _x20 t
  exact c1412 h h0 h2 h1 _x15 _x8 _x16 _x17 _x18
theorem c6611 (_x10 : p false 1 5) (_x21 : p false 5 6) (_x4 : p false 0 4) (_x9 : p false 1 4) (_x19 : p false 4 5) (_x5 : p false 0 5) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 1 := fun t => c6609 h t _x17 _x6 _x29
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h0)
  have h2 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h2)
  have h4 : ¬ p false 2 6 := fun t => c400 h h3 h1 _x9 _x19 _x21 t
  have h5 : p false 2 3 := Classical.byContradiction (fun t => c6384 h t _x17 _x6 _x29)
  have h6 : ¬ p false 3 6 := fun t => c632 h _x4 h3 h5 t _x21 _x19
  have h7 : ¬ p false 0 3 := fun t => c4881 h _x4 t h1 h3
  have h8 : p true 0 3 := Classical.byContradiction (fun t => c3 h h7 t)
  have h9 : ¬ p false 1 3 := fun t => c82 h _x5 h3 h5 t _x9 _x19
  have h10 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h11 : ¬ p false 3 4 := fun t => c68 h h3 h1 _x10 _x19 t h5
  have h12 : ¬ p false 4 6 := fun t => c6610 h t h11 _x10 h4 h6 _x21 h9 _x9 _x5 h1 h3 _x17
  have h13 : p true 4 6 := Classical.byContradiction (fun t => c20 h h12 t)
  have h14 : p false 1 6 := Classical.byContradiction (fun t => c1726 h h7 h9 h11 _x17 _x6 t h4 h12)
  exact c6203 h h14 _x4 h8 h13 _x21 _x19 h1 h3 h10 _x29
theorem c6612 (_x21 : p false 5 6) (_x4 : p false 0 4) (_x9 : p false 1 4) (_x19 : p false 4 5) (_x5 : p false 0 5) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h0)
  have h2 : ¬ p true 0 1 := fun t => c6609 h t _x17 _x6 _x29
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h2)
  have h4 : ¬ p false 0 3 := fun t => c4881 h _x4 t h3 h1
  have h5 : p true 0 3 := Classical.byContradiction (fun t => c3 h h4 t)
  have h6 : p false 2 3 := Classical.byContradiction (fun t => c6384 h t _x17 _x6 _x29)
  have h7 : ¬ p false 1 3 := fun t => c82 h _x5 h1 h6 t _x9 _x19
  have h8 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h9 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h10 : ¬ p false 2 6 := fun t => c400 h h1 h3 _x9 _x19 _x21 t
  have h11 : p true 2 6 := Classical.byContradiction (fun t => c15 h h10 t)
  have h12 : ¬ p false 1 5 := fun t => c6611 h t _x21 _x4 _x9 _x19 _x5 _x17 _x6 _x29
  have h13 : p true 1 5 := Classical.byContradiction (fun t => c10 h h12 t)
  have h14 : ¬ p true 1 2 := fun t => c363 h h9 h5 h8 h13 t h11
  have h15 : ¬ p true 2 5 := fun t => c351 h h9 h5 _x29 h13 t h11
  have h16 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h14)
  have h17 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h15)
  have h18 : ¬ p false 3 4 := fun t => c22 h _x5 h3 h16 h6 t _x19
  have h19 : ¬ p false 4 6 := fun t => c388 h _x4 h3 h16 h17 _x21 t
  have h20 : ¬ p false 1 6 := fun t => c440 h _x4 h1 h16 t _x21 _x19
  exact c1726 h h4 h7 h18 _x17 _x6 h20 h10 h19
theorem c6613 (_x7 : p false 1 2) (_x15 : ¬ p false 2 6) (_x21 : ¬ p false 5 6) (_x3 : ¬ p false 0 3) (_x8 : ¬ p false 1 3) (_x19 : p false 4 5) (_x5 : p false 0 5) (_x1 : p false 0 1) (_x12 : p false 2 3) (_x2 : p false 0 2) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c6608 h _x21 _x7 _x15 t _x8 _x19 _x5 _x3 _x2 _x17 _x6)
  exact c22 h _x5 _x1 _x7 _x12 h0 _x19
theorem c6614 (_x15 : ¬ p false 2 6) (_x4 : p false 0 4) (_x9 : p false 1 4) (_x19 : p false 4 5) (_x5 : p false 0 5) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 5 6 := fun t => c6612 h t _x4 _x9 _x19 _x5 _x17 _x6 _x29
  have h1 : p true 5 6 := Classical.byContradiction (fun t => c21 h h0 t)
  have h2 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h2)
  have h4 : ¬ p true 0 1 := fun t => c6609 h t _x17 _x6 _x29
  have h5 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h4)
  have h6 : ¬ p false 0 3 := fun t => c4881 h _x4 t h5 h3
  have h7 : p true 0 3 := Classical.byContradiction (fun t => c3 h h6 t)
  have h8 : p false 2 3 := Classical.byContradiction (fun t => c6384 h t _x17 _x6 _x29)
  have h9 : ¬ p false 1 3 := fun t => c82 h _x5 h3 h8 t _x9 _x19
  have h10 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h11 : ¬ p false 1 2 := fun t => c6613 h t _x15 h0 h6 h9 _x19 _x5 h5 h8 h3 _x17 _x6
  have h12 : p true 1 2 := Classical.byContradiction (fun t => c7 h h11 t)
  have h13 : ¬ p true 2 5 := fun t => c347 h h10 h7 _x29 h12 t h1
  have h14 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h13)
  have h15 : ¬ p false 3 4 := fun t => c50 h _x5 h5 _x9 t h8 h14
  have h16 : p false 1 6 := Classical.byContradiction (fun t => c2056 h h0 h6 h15 _x17 h9 _x6 t h5 _x5 _x9 h14)
  have h17 : p false 4 6 := Classical.byContradiction (fun t => c1723 h h6 h9 h15 _x17 _x6 _x15 t h0)
  exact c424 h h3 h5 h16 h17 _x19 h14
theorem c6615 (_x16 : ¬ p false 3 4) (_x11 : ¬ p false 1 6) (_x15 : p false 2 6) (_x21 : ¬ p false 5 6) (_x3 : ¬ p false 0 3) (_x8 : ¬ p false 1 3) (_x9 : p false 1 4) (_x19 : p false 4 5) (_x5 : p false 0 5) (_x1 : p false 0 1) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) : False := by
  have h0 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c1724 h _x3 _x8 _x16 _x17 _x6 _x11 t _x21)
  have h5 : ¬ p false 2 5 := fun t => c2056 h _x21 _x3 _x16 _x17 _x8 _x6 _x11 _x1 _x5 _x9 t
  have h6 : ¬ p false 1 2 := fun t => c390 h _x5 _x1 t _x15 h4 _x19
  have h7 : p true 2 5 := Classical.byContradiction (fun t => c14 h h5 t)
  have h8 : p true 1 2 := Classical.byContradiction (fun t => c7 h h6 t)
  exact c365 h h3 h1 h2 h7 h8 h0
end A5.SevenCert
