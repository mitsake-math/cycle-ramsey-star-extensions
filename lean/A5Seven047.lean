import A5Seven046
namespace A5.SevenCert
variable {p : Coloring} (h : Bad p)
include h
theorem c10340 (_x1 : ¬ p false 0 1) (_x2 : ¬ p false 0 2) (_x9 : p false 1 4) (_x42 : p true 5 6) (_x39 : ¬ p true 3 6) (_x28 : p true 1 2) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h1 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h6 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h6)
  have h8 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h9 : ¬ p true 0 3 := fun t => c10308 h t h0 h8 _x42 _x9 _x39 _x28 h2 h3 _x34 _x27 _x29
  have h10 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h9)
  have h11 : ¬ p false 4 5 := fun t => c10338 h t h10 _x1 _x2 _x9 h1 _x12 _x14 h4 h5 _x29
  have h12 : p true 4 5 := Classical.byContradiction (fun t => c19 h h11 t)
  have h13 : ¬ p true 3 4 := fun t => c41 h h0 h8 _x29 t h12 h3
  have h14 : ¬ p true 0 4 := fun t => c37 h t h8 _x29 h2 h3 h12
  have h15 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h13)
  have h16 : ¬ p false 1 5 := fun t => c612 h h5 h7 t _x9 h15 h1
  have h17 : ¬ p true 3 5 := fun t => c10339 h t h14 h13 h12 h8 h0 _x42 _x39 h2 _x34 _x27 _x29
  have h18 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h17)
  have h19 : ¬ p false 1 6 := fun t => c616 h h5 h7 h18 h15 _x9 t
  have h20 : ¬ p false 2 6 := fun t => c736 h h5 h7 h18 h15 h4 t
  have h21 : p true 1 6 := Classical.byContradiction (fun t => c11 h h19 t)
  have h22 : p false 1 3 := Classical.byContradiction (fun t => c1174 h _x1 t h16 h19 _x2 _x12 _x14 h20)
  have h23 : ¬ p true 4 6 := fun t => c795 h h21 _x29 h2 h3 h12 t
  have h24 : ¬ p false 4 6 := fun t => c614 h h5 h7 h18 h22 _x9 t
  exact c20 h h24 h23
theorem c10341 (_x16 : p false 3 4) (_x40 : ¬ p true 4 5) (_x1 : p false 0 1) (_x23 : p true 0 2) (_x9 : p false 1 4) (_x42 : p true 5 6) (_x18 : p false 3 6) (_x28 : p true 1 2) (_x33 : p true 2 3) (_x35 : p true 2 5) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h2 : ¬ p false 3 5 := fun t => c518 h h0 _x1 _x9 h1 t _x18
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h h2 t)
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h5 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h5)
  have h7 : ¬ p false 1 5 := fun t => c612 h h0 h6 t _x9 _x16 _x18
  have h8 : ¬ p false 1 6 := fun t => c538 h h6 _x1 t _x18 _x16 h1
  have h9 : p true 1 5 := Classical.byContradiction (fun t => c10 h h7 t)
  have h10 : p true 1 6 := Classical.byContradiction (fun t => c11 h h8 t)
  have h11 : ¬ p true 0 3 := fun t => c337 h t _x23 _x35 _x42 h10 _x29
  have h12 : ¬ p true 0 1 := fun t => c309 h _x23 t h10 _x42 h3 _x33
  have h13 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h11)
  have h14 : ¬ p false 2 6 := fun t => c168 h h13 _x1 _x9 h4 t _x18
  have h15 : p true 2 6 := Classical.byContradiction (fun t => c15 h h14 t)
  have h16 : p true 4 6 := Classical.byContradiction (fun t => c5373 h _x40 h5 h11 h12 h15 _x34 t _x27 _x42 _x28 h3)
  have h17 : ¬ p true 1 4 := fun t => c847 h h9 t h16 h15 _x33 h3
  exact c3558 h h17 h9 _x33 h10 _x29 _x42 h3 _x34 h15 _x35 _x28
theorem c10342 (_x15 : p false 2 6) (_x19 : p false 4 5) (_x1 : p false 0 1) (_x23 : p true 0 2) (_x9 : p false 1 4) (_x42 : p true 5 6) (_x18 : p false 3 6) (_x35 : p true 2 5) (_x13 : p false 2 4) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h0)
  have h2 : ¬ p false 0 3 := fun t => c168 h t _x1 _x9 _x13 _x15 _x18
  have h3 : ¬ p false 1 6 := fun t => c418 h h1 _x1 t _x15 _x13 _x19
  have h4 : p true 0 3 := Classical.byContradiction (fun t => c3 h h2 t)
  have h5 : p true 1 6 := Classical.byContradiction (fun t => c11 h h3 t)
  exact c337 h h4 _x23 _x35 _x42 h5 _x29
theorem c10343 (_x40 : ¬ p true 4 5) (_x1 : p false 0 1) (_x2 : ¬ p false 0 2) (_x9 : p false 1 4) (_x42 : p true 5 6) (_x18 : p false 3 6) (_x7 : ¬ p false 1 2) (_x33 : p true 2 3) (_x14 : ¬ p false 2 5) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h5 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h5)
  have h7 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h8 : ¬ p false 3 5 := fun t => c518 h h4 _x1 _x9 h7 t _x18
  have h9 : ¬ p false 1 3 := fun t => c618 h h4 h6 h7 _x9 t _x18
  have h10 : p true 3 5 := Classical.byContradiction (fun t => c17 h h8 t)
  have h11 : ¬ p false 3 4 := fun t => c10341 h t _x40 _x1 h0 _x9 _x42 _x18 h1 _x33 h2 _x34 _x27 _x29
  have h12 : p true 3 4 := Classical.byContradiction (fun t => c16 h h11 t)
  have h13 : ¬ p false 2 6 := fun t => c10342 h t h7 _x1 h0 _x9 _x42 _x18 h2 h3 _x29
  have h14 : p true 2 6 := Classical.byContradiction (fun t => c15 h h13 t)
  have h15 : p false 0 3 := Classical.byContradiction (fun t => c1426 h _x2 _x7 _x14 h13 t h9 h11 h8)
  have h16 : ¬ p true 1 6 := fun t => c3555 h h12 _x33 t _x29 _x42 h10 _x34 h14 h2 h1
  have h17 : ¬ p false 1 6 := fun t => c578 h h6 h15 _x18 t _x9 h7
  exact c11 h h17 h16
theorem c10344 (_x24 : p true 0 3) (_x25 : ¬ p true 0 4) (_x31 : p true 1 5) (_x40 : p true 4 5) (_x23 : p true 0 2) (_x42 : p true 5 6) (_x39 : ¬ p true 3 6) (_x28 : p true 1 2) (_x35 : p true 2 5) (_x34 : ¬ p true 2 4) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 1 4 := fun t => c105 h _x24 _x23 _x35 _x40 t _x29
  have h1 : ¬ p true 3 4 := fun t => c81 h _x24 _x23 _x28 _x31 _x40 t
  have h2 : ¬ p true 1 6 := fun t => c337 h _x24 _x23 _x35 _x42 t _x29
  have h3 : ¬ p true 2 6 := fun t => c345 h _x24 _x23 t _x42 _x31 _x29
  exact c9676 h h3 _x24 h2 _x34 _x25 h1 _x28 _x35 h0 _x39 _x29
theorem c10345 (_x31 : p true 1 5) (_x40 : p true 4 5) (_x1 : p false 0 1) (_x23 : p true 0 2) (_x9 : p false 1 4) (_x42 : p true 5 6) (_x39 : ¬ p true 3 6) (_x28 : p true 1 2) (_x33 : p true 2 3) (_x35 : p true 2 5) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : ¬ p true 0 4 := fun t => c85 h t _x23 _x33 _x29 _x31 _x40
  have h5 : ¬ p true 0 3 := fun t => c10344 h t h4 _x31 _x40 _x23 _x42 _x39 _x28 _x35 _x34 _x29
  have h6 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h5)
  have h7 : ¬ p false 2 6 := fun t => c168 h h6 _x1 _x9 h1 t h0
  have h8 : p true 2 6 := Classical.byContradiction (fun t => c15 h h7 t)
  have h9 : ¬ p true 1 4 := fun t => c801 h t _x29 _x33 h8 _x42 _x40
  have h10 : ¬ p true 3 4 := fun t => c789 h _x29 _x28 h8 _x42 _x40 t
  have h11 : ¬ p true 4 6 := fun t => c799 h _x31 _x29 _x33 h8 t _x40
  have h12 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h11)
  have h13 : p true 0 1 := Classical.byContradiction (fun t => c1045 h t h5 h2 _x27 h9 _x34 h10 h11)
  have h14 : ¬ p false 3 5 := fun t => c522 h h3 _x1 _x9 h12 h0 t
  have h15 : ¬ p true 3 5 := fun t => c281 h _x23 h13 _x29 t _x42 h8
  exact c17 h h14 h15
theorem c10346 (_x2 : ¬ p false 0 2) (_x9 : p false 1 4) (_x39 : ¬ p true 3 6) (_x7 : ¬ p false 1 2) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 5 6 := fun t => c10337 h t _x39 _x7 _x12 _x14 _x34 _x27 _x29
  have h1 : p true 5 6 := Classical.byContradiction (fun t => c21 h h0 t)
  have h2 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h5 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h6 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h8 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h8)
  have h10 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h11 : p false 0 1 := Classical.byContradiction (fun t => c10340 h t _x2 _x9 h1 _x39 h3 _x12 _x14 _x34 _x27 _x29)
  have h12 : p true 4 5 := Classical.byContradiction (fun t => c10343 h t h11 _x2 _x9 h1 h2 _x7 h4 _x14 _x34 _x27 _x29)
  have h13 : ¬ p true 1 5 := fun t => c10345 h t h12 h11 h10 _x9 h1 _x39 h3 h4 h5 _x34 _x27 _x29
  have h14 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h13)
  have h15 : ¬ p false 3 4 := fun t => c612 h h7 h9 h14 _x9 t h2
  have h16 : ¬ p false 2 6 := fun t => c492 h h7 h9 h14 _x9 h6 t
  have h17 : p true 3 4 := Classical.byContradiction (fun t => c16 h h15 t)
  have h18 : p true 2 6 := Classical.byContradiction (fun t => c15 h h16 t)
  exact c789 h _x29 h3 h18 h1 h12 h17
theorem c10347 (_x16 : p false 3 4) (_x19 : p false 4 5) (_x22 : p true 0 1) (_x2 : p false 0 2) (_x9 : p false 1 4) (_x42 : p true 5 6) (_x18 : p false 3 6) (_x28 : p true 1 2) (_x12 : ¬ p false 2 3) (_x35 : p true 2 5) (_x34 : ¬ p true 2 4) (_x6 : p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : ¬ p false 3 5 := fun t => c638 h _x6 _x2 h0 _x19 t _x18
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h h1 t)
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h4 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h4)
  have h6 : ¬ p false 2 6 := fun t => c658 h h5 _x2 t _x18 _x16 _x19
  have h7 : ¬ p false 1 5 := fun t => c612 h _x6 h5 t _x9 _x16 _x18
  have h8 : p true 2 6 := Classical.byContradiction (fun t => c15 h h6 t)
  have h9 : p true 1 5 := Classical.byContradiction (fun t => c10 h h7 t)
  have h10 : ¬ p true 0 3 := fun t => c295 h t _x22 h9 _x42 h8 h3
  have h11 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h10)
  have h12 : ¬ p false 1 6 := fun t => c212 h h11 _x2 h0 _x9 t _x18
  have h13 : ¬ p true 1 4 := fun t => c7832 h h8 _x12 _x42 _x18 h11 _x34 _x28 h0 _x29 t h1
  have h14 : p true 1 6 := Classical.byContradiction (fun t => c11 h h12 t)
  exact c3558 h h13 h9 h3 h14 _x29 _x42 h2 _x34 h8 _x35 _x28
theorem c10348 (_x15 : p false 2 6) (_x16 : ¬ p false 3 4) (_x19 : p false 4 5) (_x1 : ¬ p false 0 1) (_x2 : p false 0 2) (_x9 : p false 1 4) (_x18 : p false 3 6) (_x7 : ¬ p false 1 2) (_x12 : ¬ p false 2 3) (_x13 : p false 2 4) (_x6 : p false 0 6) (_x5 : p false 0 5) : False := by
  have h0 : ¬ p false 3 5 := fun t => c638 h _x6 _x2 _x13 _x19 t _x18
  have h1 : ¬ p false 1 5 := fun t => c492 h _x6 _x5 t _x9 _x13 _x15
  have h2 : ¬ p false 1 6 := fun t => c458 h _x5 _x2 _x15 t _x9 _x19
  have h3 : ¬ p false 0 3 := fun t => c698 h _x5 t _x18 _x15 _x13 _x19
  exact c1226 h _x1 _x7 h1 h2 h3 _x12 _x16 h0
theorem c10349 (_x40 : ¬ p true 4 5) (_x1 : ¬ p false 0 1) (_x2 : p false 0 2) (_x9 : p false 1 4) (_x42 : p true 5 6) (_x18 : p false 3 6) (_x7 : ¬ p false 1 2) (_x12 : ¬ p false 2 3) (_x35 : p true 2 5) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h4 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h4)
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h7 : ¬ p false 3 5 := fun t => c638 h h3 _x2 h2 h6 t _x18
  have h8 : p true 3 5 := Classical.byContradiction (fun t => c17 h h7 t)
  have h9 : ¬ p false 3 4 := fun t => c10347 h t h6 h0 _x2 _x9 _x42 _x18 h1 _x12 _x35 _x34 h3 _x29
  have h10 : p true 3 4 := Classical.byContradiction (fun t => c16 h h9 t)
  have h11 : ¬ p true 4 6 := fun t => c777 h _x29 h1 _x35 _x42 t h10
  have h12 : ¬ p false 2 6 := fun t => c10348 h t h9 h6 _x1 _x2 _x9 _x18 _x7 _x12 h2 h3 h5
  have h13 : p true 2 6 := Classical.byContradiction (fun t => c15 h h12 t)
  have h14 : ¬ p true 0 2 := fun t => c281 h t h0 _x29 h8 _x42 h13
  have h15 : ¬ p true 0 3 := fun t => c273 h t h0 h1 h13 _x42 h8
  have h16 : ¬ p true 1 4 := fun t => c787 h t h1 h13 _x42 h8 h10
  exact c1039 h h14 h15 h4 _x27 h16 _x34 _x40 h11
theorem c10350 (_x24 : p true 0 3) (_x31 : p true 1 5) (_x40 : p true 4 5) (_x22 : p true 0 1) (_x42 : p true 5 6) (_x39 : ¬ p true 3 6) (_x28 : p true 1 2) (_x33 : p true 2 3) (_x35 : p true 2 5) (_x34 : ¬ p true 2 4) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 4 := fun t => c37 h t _x22 _x29 _x33 _x35 _x40
  have h1 : ¬ p true 3 4 := fun t => c33 h _x24 _x22 _x28 _x35 _x40 t
  have h2 : ¬ p true 1 6 := fun t => c307 h _x24 _x22 t _x42 _x35 _x33
  have h3 : ¬ p true 2 6 := fun t => c295 h _x24 _x22 _x31 _x42 t _x33
  have h4 : ¬ p true 1 4 := fun t => c55 h _x24 _x22 t _x40 _x35 _x33
  exact c9676 h h3 _x24 h2 _x34 h0 h1 _x28 _x35 h4 _x39 _x29
theorem c10351 (_x16 : p false 3 4) (_x40 : p true 4 5) (_x1 : ¬ p false 0 1) (_x2 : p false 0 2) (_x9 : p false 1 4) (_x21 : ¬ p false 5 6) (_x39 : ¬ p true 3 6) (_x7 : ¬ p false 1 2) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x34 : ¬ p true 2 4) (_x6 : p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h3 : ¬ p false 1 3 := fun t => c210 h _x6 _x2 h2 _x9 t h1
  have h4 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h6 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h7 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h8 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h8)
  have h10 : ¬ p false 1 5 := fun t => c612 h _x6 h9 t _x9 _x16 h1
  have h11 : ¬ p false 4 5 := fun t => c10347 h _x16 t h0 _x2 _x9 h4 h1 h5 _x12 h7 _x34 _x6 _x29
  have h12 : p true 1 5 := Classical.byContradiction (fun t => c10 h h10 t)
  have h13 : ¬ p true 0 3 := fun t => c10350 h t h12 _x40 h0 h4 _x39 h5 h6 h7 _x34 _x29
  have h14 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h13)
  have h15 : ¬ p false 1 6 := fun t => c212 h h14 _x2 h2 _x9 t h1
  have h16 : p true 1 6 := Classical.byContradiction (fun t => c11 h h15 t)
  have h17 : p false 3 5 := Classical.byContradiction (fun t => c1327 h _x1 _x7 h3 h15 _x14 t h11 _x21)
  have h18 : ¬ p true 4 6 := fun t => c795 h h16 _x29 h6 h7 _x40 t
  have h19 : ¬ p false 4 6 := fun t => c642 h h9 _x2 h2 t h1 h17
  exact c20 h h19 h18
theorem c10352 (_x1 : ¬ p false 0 1) (_x9 : p false 1 4) (_x39 : ¬ p true 3 6) (_x7 : ¬ p false 1 2) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 2 := Classical.byContradiction (fun t => c10346 h t _x9 _x39 _x7 _x12 _x14 _x34 _x27 _x29)
  have h1 : ¬ p false 5 6 := fun t => c10337 h t _x39 _x7 _x12 _x14 _x34 _x27 _x29
  have h2 : p true 5 6 := Classical.byContradiction (fun t => c21 h h1 t)
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h6 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h8 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h9 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h10 : p true 4 5 := Classical.byContradiction (fun t => c10349 h t _x1 h0 _x9 h2 h3 _x7 _x12 h6 _x34 _x27 _x29)
  have h11 : ¬ p true 0 4 := fun t => c37 h t h9 _x29 h5 h6 h10
  have h12 : ¬ p false 3 4 := fun t => c10351 h t h10 _x1 h0 _x9 h1 _x39 _x7 _x12 _x14 _x34 h7 _x29
  have h13 : p true 3 4 := Classical.byContradiction (fun t => c16 h h12 t)
  have h14 : ¬ p true 4 6 := fun t => c777 h _x29 h4 h6 h2 t h13
  have h15 : ¬ p true 2 6 := fun t => c789 h _x29 h4 t h2 h10 h13
  have h16 : ¬ p true 0 2 := fun t => c41 h t h9 _x29 h13 h10 h6
  have h17 : ¬ p true 1 6 := fun t => c743 h t h4 h5 h13 h10 h2
  have h18 : ¬ p true 0 3 := fun t => c33 h t h9 h4 h6 h10 h13
  exact c1141 h h16 h18 h11 h8 h17 h15 _x39 h14
theorem c10353 (_x16 : p false 3 4) (_x40 : ¬ p true 4 5) (_x1 : p false 0 1) (_x2 : p false 0 2) (_x9 : p false 1 4) (_x42 : p true 5 6) (_x18 : p false 3 6) (_x28 : p true 1 2) (_x12 : ¬ p false 2 3) (_x35 : p true 2 5) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h2 : ¬ p false 3 5 := fun t => c518 h h0 _x1 _x9 h1 t _x18
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h h2 t)
  have h4 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h5 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h6 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h6)
  have h8 : ¬ p false 1 6 := fun t => c184 h _x2 _x1 t _x18 _x16 h5
  have h9 : ¬ p false 2 6 := fun t => c172 h _x2 _x1 _x9 _x16 _x18 t
  have h10 : ¬ p false 1 5 := fun t => c612 h h0 h7 t _x9 _x16 _x18
  have h11 : ¬ p true 0 2 := fun t => c10341 h _x16 _x40 _x1 t _x9 _x42 _x18 _x28 h4 _x35 _x34 _x27 _x29
  have h12 : ¬ p true 0 1 := fun t => c10347 h _x16 h1 t _x2 _x9 _x42 _x18 _x28 _x12 _x35 _x34 h0 _x29
  have h13 : p true 1 6 := Classical.byContradiction (fun t => c11 h h8 t)
  have h14 : p true 2 6 := Classical.byContradiction (fun t => c15 h h9 t)
  have h15 : p true 1 5 := Classical.byContradiction (fun t => c10 h h10 t)
  have h16 : p true 4 6 := Classical.byContradiction (fun t => c4068 h _x40 h11 h6 h13 h12 h15 h14 _x28 _x34 h3 h4 _x35 t)
  have h17 : p true 1 4 := Classical.byContradiction (fun t => c3558 h t h15 h4 h13 _x29 _x42 h3 _x34 h14 _x35 _x28)
  exact c797 h h17 _x29 h4 _x35 _x42 h16
theorem c10354 (_x15 : p false 2 6) (_x41 : ¬ p true 4 6) (_x37 : p true 3 4) (_x40 : ¬ p true 4 5) (_x1 : p false 0 1) (_x2 : p false 0 2) (_x9 : p false 1 4) (_x42 : p true 5 6) (_x18 : p false 3 6) (_x33 : p true 2 3) (_x35 : p true 2 5) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : ¬ p false 1 6 := fun t => c458 h h3 _x2 _x15 t _x9 h0
  have h5 : ¬ p false 0 3 := fun t => c168 h t _x1 _x9 h1 _x15 _x18
  have h6 : ¬ p true 0 2 := fun t => c10342 h _x15 h0 _x1 t _x9 _x42 _x18 _x35 h1 _x29
  have h7 : p true 1 6 := Classical.byContradiction (fun t => c11 h h4 t)
  have h8 : p true 0 3 := Classical.byContradiction (fun t => c3 h h5 t)
  have h9 : ¬ p true 1 4 := fun t => c835 h h7 t _x37 _x33 _x35 _x42
  have h10 : ¬ p true 0 1 := fun t => c307 h h8 t h7 _x42 _x35 _x33
  exact c1049 h h10 h6 h2 _x27 h9 _x34 _x40 _x41
theorem c10355 (_x40 : ¬ p true 4 5) (_x1 : p false 0 1) (_x2 : p false 0 2) (_x9 : p false 1 4) (_x42 : p true 5 6) (_x18 : p false 3 6) (_x28 : p true 1 2) (_x12 : ¬ p false 2 3) (_x35 : p true 2 5) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h3 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h6 : ¬ p false 3 5 := fun t => c518 h h2 _x1 _x9 h5 t _x18
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c17 h h6 t)
  have h8 : ¬ p false 3 4 := fun t => c10353 h t _x40 _x1 _x2 _x9 _x42 _x18 _x28 _x12 _x35 _x34 _x27 _x29
  have h9 : p true 3 4 := Classical.byContradiction (fun t => c16 h h8 t)
  have h10 : ¬ p true 4 6 := fun t => c777 h _x29 _x28 _x35 _x42 t h9
  have h11 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h10)
  have h12 : ¬ p false 2 6 := fun t => c10354 h t h10 h9 _x40 _x1 _x2 _x9 _x42 _x18 h0 _x35 _x34 _x27 _x29
  have h13 : p true 2 6 := Classical.byContradiction (fun t => c15 h h12 t)
  have h14 : ¬ p true 1 6 := fun t => c3555 h h9 h0 t _x29 _x42 h7 _x34 h13 _x35 _x28
  have h15 : ¬ p true 1 4 := fun t => c787 h t _x28 h13 _x42 h7 h9
  have h16 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h14)
  have h17 : ¬ p false 0 3 := fun t => c212 h t _x2 h1 _x9 h16 _x18
  have h18 : ¬ p false 1 5 := fun t => c448 h h4 _x2 h1 h11 h16 t
  have h19 : p true 0 3 := Classical.byContradiction (fun t => c3 h h17 t)
  have h20 : p true 1 5 := Classical.byContradiction (fun t => c10 h h18 t)
  have h21 : ¬ p true 0 1 := fun t => c295 h h19 t h20 _x42 h13 h0
  have h22 : ¬ p true 0 2 := fun t => c345 h h19 t h13 _x42 h20 _x29
  exact c3538 h h3 h22 h21 h10 _x40 h15 _x29 _x42 _x34 _x35 _x28
theorem c10356 (_x16 : p false 3 4) (_x40 : p true 4 5) (_x1 : p false 0 1) (_x2 : p false 0 2) (_x9 : p false 1 4) (_x42 : p true 5 6) (_x39 : ¬ p true 3 6) (_x28 : p true 1 2) (_x33 : p true 2 3) (_x35 : p true 2 5) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h3 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h5 : ¬ p false 1 6 := fun t => c184 h _x2 _x1 t h0 _x16 h1
  have h6 : ¬ p false 2 6 := fun t => c172 h _x2 _x1 _x9 _x16 h0 t
  have h7 : ¬ p false 1 5 := fun t => c612 h h2 h4 t _x9 _x16 h0
  have h8 : p true 1 6 := Classical.byContradiction (fun t => c11 h h5 t)
  have h9 : p true 2 6 := Classical.byContradiction (fun t => c15 h h6 t)
  have h10 : p true 1 5 := Classical.byContradiction (fun t => c10 h h7 t)
  have h11 : ¬ p true 4 6 := fun t => c795 h h8 _x29 _x33 _x35 _x40 t
  have h12 : ¬ p true 3 4 := fun t => c743 h h8 _x28 _x33 t _x40 _x42
  have h13 : ¬ p true 1 4 := fun t => c801 h t _x29 _x33 h9 _x42 _x40
  have h14 : ¬ p true 0 2 := fun t => c10345 h h10 _x40 _x1 t _x9 _x42 _x39 _x28 _x33 _x35 _x34 _x27 _x29
  have h15 : p true 0 3 := Classical.byContradiction (fun t => c1040 h h14 t h3 _x27 h13 _x34 h12 h11)
  have h16 : p true 0 1 := Classical.byContradiction (fun t => c3480 h h14 t h10 h13 h11 _x33 h12 h8 _x29 _x34 h9 _x35)
  exact c307 h h15 h16 h8 _x42 _x35 _x33
theorem c10357 (_x9 : p false 1 4) (_x39 : ¬ p true 3 6) (_x7 : ¬ p false 1 2) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 5 6 := fun t => c10337 h t _x39 _x7 _x12 _x14 _x34 _x27 _x29
  have h1 : p true 5 6 := Classical.byContradiction (fun t => c21 h h0 t)
  have h2 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h5 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h6 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h8 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h8)
  have h10 : p false 0 2 := Classical.byContradiction (fun t => c10346 h t _x9 _x39 _x7 _x12 _x14 _x34 _x27 _x29)
  have h11 : ¬ p false 1 3 := fun t => c210 h h7 h10 h6 _x9 t h2
  have h12 : p false 0 1 := Classical.byContradiction (fun t => c10352 h t _x9 _x39 _x7 _x12 _x14 _x34 _x27 _x29)
  have h13 : p true 4 5 := Classical.byContradiction (fun t => c10355 h t h12 h10 _x9 h1 h2 h3 _x12 h5 _x34 _x27 _x29)
  have h14 : ¬ p false 3 4 := fun t => c10356 h t h13 h12 h10 _x9 h1 _x39 h3 h4 h5 _x34 _x27 _x29
  have h15 : p true 3 4 := Classical.byContradiction (fun t => c16 h h14 t)
  have h16 : ¬ p true 2 6 := fun t => c789 h _x29 h3 t h1 h13 h15
  have h17 : ¬ p true 1 6 := fun t => c743 h t h3 h4 h15 h13 h1
  have h18 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h16)
  have h19 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h17)
  have h20 : ¬ p false 1 5 := fun t => c492 h h7 h9 t _x9 h6 h18
  have h21 : ¬ p false 0 3 := fun t => c168 h t h12 _x9 h6 h18 h2
  have h22 : ¬ p false 4 5 := fun t => c418 h h9 h12 h19 h18 h6 t
  exact c1682 h h21 h11 _x12 h14 h20 _x14 h22 h0
theorem c10358 (_x24 : p true 0 3) (_x36 : p true 2 6) (_x40 : ¬ p true 4 5) (_x22 : p true 0 1) (_x23 : p true 0 2) (_x41 : ¬ p true 4 6) (_x42 : p true 5 6) (_x39 : ¬ p true 3 6) (_x33 : p true 2 3) (_x35 : p true 2 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 1 6 := fun t => c307 h _x24 _x22 t _x42 _x35 _x33
  exact c10306 h _x36 _x41 _x40 h0 _x24 _x23 _x22 _x42 _x39 _x27 _x29
theorem c10359 (_x10 : p false 1 5) (_x3 : p false 0 3) (_x15 : ¬ p false 2 6) (_x16 : p false 3 4) (_x1 : ¬ p false 0 1) (_x2 : ¬ p false 0 2) (_x20 : p false 4 6) (_x9 : ¬ p false 1 4) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x6 : p false 0 6) (_x5 : p false 0 5) : False := by
  have h0 : ¬ p false 1 6 := fun t => c568 h _x5 _x3 _x16 _x20 t _x10
  have h1 : ¬ p false 1 3 := fun t => c610 h _x6 _x5 _x10 t _x16 _x20
  exact c1179 h _x1 h1 _x9 h0 _x2 _x12 _x14 _x15
theorem c10360 (_x16 : p false 3 4) (_x40 : ¬ p true 4 5) (_x1 : ¬ p false 0 1) (_x17 : p false 3 5) (_x9 : ¬ p false 1 4) (_x42 : p true 5 6) (_x39 : ¬ p true 3 6) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h3 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h5 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h6 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h8 : ¬ p true 4 6 := fun t => c797 h h7 _x29 h5 h6 _x42 t
  have h9 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h8)
  have h10 : ¬ p false 0 2 := fun t => c642 h h4 t _x13 h9 h2 _x17
  have h11 : p true 0 2 := Classical.byContradiction (fun t => c2 h h10 t)
  have h12 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h13 : ¬ p false 2 6 := fun t => c736 h h12 h4 _x17 _x16 _x13 t
  have h14 : p true 2 6 := Classical.byContradiction (fun t => c15 h h13 t)
  have h15 : ¬ p true 0 3 := fun t => c10358 h t h14 _x40 h1 h11 h8 _x42 _x39 h5 h6 _x27 _x29
  have h16 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h15)
  have h17 : ¬ p false 1 5 := fun t => c10359 h t h16 h13 _x16 _x1 h10 h9 _x9 _x12 _x14 h12 h4
  have h18 : p false 1 3 := Classical.byContradiction (fun t => c1184 h _x1 t _x9 h17 h10 _x12 _x14 h13)
  have h19 : p false 1 6 := Classical.byContradiction (fun t => c1169 h _x1 _x9 h17 t h10 _x12 _x14 h13)
  exact c620 h h12 h4 h0 _x16 h18 h19
theorem c10361 (_x40 : ¬ p true 4 5) (_x1 : ¬ p false 0 1) (_x17 : p false 3 5) (_x9 : ¬ p false 1 4) (_x42 : p true 5 6) (_x39 : ¬ p true 3 6) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h5 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h7 : ¬ p true 4 6 := fun t => c797 h h6 _x29 h4 h5 _x42 t
  have h8 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h7)
  have h9 : ¬ p false 0 2 := fun t => c642 h h3 t _x13 h8 h1 _x17
  have h10 : p true 0 2 := Classical.byContradiction (fun t => c2 h h9 t)
  have h11 : ¬ p false 3 4 := fun t => c10360 h t _x40 _x1 _x17 _x9 _x42 _x39 _x12 _x14 _x13 _x27 _x29
  have h12 : p true 3 4 := Classical.byContradiction (fun t => c16 h h11 t)
  have h13 : ¬ p true 1 6 := fun t => c835 h t h6 h12 h4 h5 _x42
  have h14 : ¬ p true 3 5 := fun t => c53 h h10 h0 h6 h12 t h5
  have h15 : ¬ p true 0 4 := fun t => c10321 h t h14 h12 _x40 h10 h0 _x39 h4 h5 _x27 _x29
  have h16 : p true 1 5 := Classical.byContradiction (fun t => c1899 h h2 t h14 _x40 _x27 h13 _x39 h7)
  have h17 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h15)
  have h18 : ¬ p true 2 6 := fun t => c837 h h16 h6 h12 h4 t _x42
  have h19 : ¬ p false 2 6 := fun t => c712 h h3 h17 _x13 t h1 _x17
  exact c15 h h19 h18
theorem c10362 (_x1 : ¬ p false 0 1) (_x17 : p false 3 5) (_x9 : ¬ p false 1 4) (_x42 : p true 5 6) (_x39 : ¬ p true 3 6) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h6 : ¬ p true 4 6 := fun t => c797 h h5 _x29 h3 h4 _x42 t
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h6)
  have h8 : ¬ p false 0 2 := fun t => c642 h h2 t _x13 h7 h0 _x17
  have h9 : p true 0 2 := Classical.byContradiction (fun t => c2 h h8 t)
  have h10 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h11 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h12 : p true 4 5 := Classical.byContradiction (fun t => c10361 h t _x1 _x17 _x9 _x42 _x39 _x12 _x14 _x13 _x27 _x29)
  have h13 : ¬ p true 2 6 := fun t => c801 h h5 _x29 h3 t _x42 h12
  have h14 : ¬ p true 3 4 := fun t => c41 h h9 h11 _x29 t h12 h4
  have h15 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h13)
  have h16 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h14)
  exact c736 h h10 h2 _x17 h16 _x13 h15
theorem c10363 (_x16 : p false 3 4) (_x8 : ¬ p false 1 3) (_x19 : p false 4 5) (_x1 : p false 0 1) (_x2 : ¬ p false 0 2) (_x17 : p false 3 5) (_x9 : ¬ p false 1 4) (_x18 : p false 3 6) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x13 : p false 2 4) (_x6 : p false 0 6) (_x5 : p false 0 5) : False := by
  have h0 : ¬ p false 1 5 := fun t => c530 h _x6 _x1 t _x19 _x16 _x18
  have h1 : ¬ p false 1 6 := fun t => c538 h _x5 _x1 t _x18 _x16 _x19
  have h2 : ¬ p false 2 6 := fun t => c736 h _x6 _x5 _x17 _x16 _x13 t
  exact c1164 h _x8 _x9 h0 h1 _x2 _x12 _x14 h2
theorem c10364 (_x40 : ¬ p true 4 5) (_x9 : ¬ p false 1 4) (_x42 : p true 5 6) (_x39 : ¬ p true 3 6) (_x7 : ¬ p false 1 2) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c7932 h h0 _x29 _x9 t)
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c10362 h t h1 _x9 _x42 _x39 _x12 _x14 _x13 _x27 _x29)
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h4 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h4)
  have h6 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h7 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h8 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h9 : ¬ p true 4 6 := fun t => c797 h h8 _x29 h6 h7 _x42 t
  have h10 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h9)
  have h11 : ¬ p false 0 2 := fun t => c642 h h5 t _x13 h10 h3 h1
  have h12 : p true 0 2 := Classical.byContradiction (fun t => c2 h h11 t)
  have h13 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h14 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h15 : ¬ p false 1 3 := fun t => c510 h h5 h2 t h3 h10 h14
  have h16 : ¬ p false 3 4 := fun t => c10363 h t h15 h14 h2 h11 h1 _x9 h3 _x12 _x14 _x13 h13 h5
  have h17 : p true 3 4 := Classical.byContradiction (fun t => c16 h h16 t)
  have h18 : ¬ p true 1 6 := fun t => c835 h t h8 h17 h6 h7 _x42
  have h19 : ¬ p true 0 3 := fun t => c10329 h t h17 _x40 h12 h2 h1 h8 _x39 h0 h6 h7 _x13 _x27 _x29
  have h20 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h18)
  have h21 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h19)
  exact c10335 h h14 h20 h16 h21 h11 h2 h1 _x9 h3 _x7 _x12 _x14
theorem c10365 (_x39 : ¬ p true 3 6) (_x7 : ¬ p false 1 2) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h5 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h5)
  have h7 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h8 : ¬ p false 5 6 := fun t => c10337 h t _x39 _x7 _x12 _x14 _x34 _x27 _x29
  have h9 : p true 5 6 := Classical.byContradiction (fun t => c21 h h8 t)
  have h10 : ¬ p false 1 4 := fun t => c10357 h t _x39 _x7 _x12 _x14 _x34 _x27 _x29
  have h11 : p true 1 4 := Classical.byContradiction (fun t => c9 h h10 t)
  have h12 : p false 3 5 := Classical.byContradiction (fun t => c7932 h h0 _x29 h10 t)
  have h13 : ¬ p true 4 6 := fun t => c797 h h11 _x29 h1 h2 h9 t
  have h14 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h13)
  have h15 : ¬ p false 0 2 := fun t => c642 h h6 t h3 h14 h7 h12
  have h16 : p true 0 2 := Classical.byContradiction (fun t => c2 h h15 t)
  have h17 : p true 4 5 := Classical.byContradiction (fun t => c10364 h t h10 h9 _x39 _x7 _x12 _x14 h3 _x27 _x29)
  have h18 : ¬ p true 2 6 := fun t => c801 h h11 _x29 h1 t h9 h17
  have h19 : ¬ p true 0 3 := fun t => c105 h t h16 h2 h17 h11 _x29
  have h20 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h18)
  have h21 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h19)
  have h22 : ¬ p false 3 4 := fun t => c736 h h4 h6 h12 t h3 h20
  exact c10334 h h20 h22 h21 h15 h12 h10 h7 _x7 _x12 _x14 h3 h4 h6
theorem c10366 (_x18 : p false 3 6) (_x2 : ¬ p false 0 2) (_x1 : ¬ p false 0 1) (_x16 : p false 3 4) (_x40 : ¬ p true 4 5) (_x9 : p false 1 4) (_x39 : p true 3 6) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h3 : ¬ p true 5 6 := fun t => c285 h h2 h1 _x29 _x39 t h0
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h5 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h6 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h8 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h8)
  have h10 : ¬ p false 0 3 := fun t => c10338 h h4 t _x1 _x2 _x9 _x18 _x12 _x14 h6 h7 _x29
  have h11 : ¬ p false 1 5 := fun t => c612 h h7 h9 t _x9 _x16 _x18
  have h12 : p true 0 3 := Classical.byContradiction (fun t => c3 h h10 t)
  have h13 : p true 1 5 := Classical.byContradiction (fun t => c10 h h11 t)
  have h14 : ¬ p true 2 6 := fun t => c289 h h12 h1 h13 h0 t _x39
  have h15 : ¬ p true 1 6 := fun t => c333 h h12 h2 h0 h13 t _x39
  have h16 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h14)
  have h17 : ¬ p false 3 5 := fun t => c736 h h7 h9 t _x16 h6 h16
  have h18 : p true 3 5 := Classical.byContradiction (fun t => c17 h h17 t)
  have h19 : p true 0 4 := Classical.byContradiction (fun t => c9239 h _x34 t h2 h3 _x27 h14 h15 h18 h0 h1 _x40)
  have h20 : ¬ p true 1 4 := fun t => c121 h h19 h12 h5 h0 h13 t
  have h21 : ¬ p true 3 4 := fun t => c59 h h19 h1 h13 h0 h5 t
  exact c1840 h h20 _x34 h21 _x40 _x27 h15 h14 h3
theorem c10367 (_x15 : p false 2 6) (_x42 : ¬ p true 5 6) (_x23 : p true 0 2) (_x21 : p false 5 6) (_x22 : p true 0 1) (_x16 : p false 3 4) (_x40 : ¬ p true 4 5) (_x9 : p false 1 4) (_x39 : p true 3 6) (_x33 : p true 2 3) (_x35 : p true 2 5) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x5 : p false 0 5) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h2 : ¬ p false 1 5 := fun t => c492 h h1 _x5 t _x9 h0 _x15
  have h3 : ¬ p false 3 5 := fun t => c736 h h1 _x5 t _x16 h0 _x15
  have h4 : ¬ p false 0 3 := fun t => c684 h _x5 t _x16 h0 _x15 _x21
  have h5 : p true 1 5 := Classical.byContradiction (fun t => c10 h h2 t)
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h h3 t)
  have h7 : p true 0 3 := Classical.byContradiction (fun t => c3 h h4 t)
  have h8 : ¬ p true 2 6 := fun t => c289 h h7 _x22 h5 _x35 t _x39
  have h9 : ¬ p true 1 6 := fun t => c333 h h7 _x23 _x35 h5 t _x39
  have h10 : p true 0 4 := Classical.byContradiction (fun t => c9239 h _x34 t _x23 _x42 _x27 h8 h9 h6 _x35 _x22 _x40)
  have h11 : ¬ p true 1 4 := fun t => c121 h h10 h7 _x33 _x35 h5 t
  have h12 : ¬ p true 3 4 := fun t => c59 h h10 _x22 h5 _x35 _x33 t
  exact c1840 h h11 _x34 h12 _x40 _x27 h9 h8 _x42
theorem c10368 (_x17 : ¬ p false 3 5) (_x15 : ¬ p false 2 6) (_x18 : ¬ p false 3 6) (_x2 : ¬ p false 0 2) (_x21 : p false 5 6) (_x22 : p true 0 1) (_x16 : p false 3 4) (_x19 : p false 4 5) (_x9 : p false 1 4) (_x39 : p true 3 6) (_x7 : ¬ p false 1 2) (_x14 : ¬ p false 2 5) (_x6 : p false 0 6) (_x5 : p false 0 5) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : ¬ p true 1 6 := fun t => c305 h h0 _x22 t _x39 h2 h1
  have h4 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h3)
  have h5 : p false 0 3 := Classical.byContradiction (fun t => c7699 h _x18 _x14 _x15 _x2 _x7 h4 _x19 _x5 t _x6 _x17)
  exact c564 h _x5 h5 _x16 _x9 h4 _x21
theorem c10369 (_x30 : p true 1 4) (_x31 : ¬ p true 1 5) (_x24 : p true 0 3) (_x38 : ¬ p true 3 5) (_x32 : p true 1 6) (_x36 : p true 2 6) (_x42 : ¬ p true 5 6) (_x23 : p true 0 2) (_x39 : p true 3 6) (_x28 : p true 1 2) (_x33 : p true 2 3) (_x34 : ¬ p true 2 4) (_x26 : ¬ p true 0 5) : False := by
  have h0 : ¬ p true 4 6 := fun t => c197 h _x24 _x23 _x28 _x30 t _x39
  have h1 : ¬ p true 0 4 := fun t => c209 h t _x23 _x33 _x39 _x32 _x30
  have h2 : ¬ p true 3 4 := fun t => c221 h _x24 _x23 _x36 _x32 _x30 t
  exact c1794 h h1 _x34 h2 h0 _x26 _x31 _x38 _x42
theorem c10370 (_x37 : ¬ p true 3 4) (_x30 : ¬ p true 1 4) (_x31 : ¬ p true 1 5) (_x38 : ¬ p true 3 5) (_x42 : ¬ p true 5 6) (_x23 : p true 0 2) (_x39 : p true 3 6) (_x28 : p true 1 2) (_x34 : ¬ p true 2 4) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c1789 h _x30 _x34 _x37 t h0 _x31 _x38 _x42)
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c1809 h t _x30 _x34 _x37 h0 _x31 _x38 _x42)
  exact c193 h h2 _x23 _x28 _x29 _x39 h1
theorem c10371 (_x24 : p true 0 3) (_x32 : p true 1 6) (_x36 : p true 2 6) (_x23 : p true 0 2) (_x22 : p true 0 1) (_x39 : p true 3 6) (_x28 : p true 1 2) (_x33 : p true 2 3) (_x35 : p true 2 5) (_x34 : ¬ p true 2 4) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 3 5 := fun t => c305 h _x23 _x22 _x32 _x39 t _x35
  have h1 : ¬ p true 5 6 := fun t => c285 h _x23 _x22 _x29 _x39 t _x35
  have h2 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h3 : ¬ p true 1 5 := fun t => c289 h _x24 _x22 t _x35 _x36 _x39
  have h4 : ¬ p true 1 4 := fun t => c10369 h t h3 _x24 h0 _x32 _x36 h1 _x23 _x39 _x28 _x33 _x34 h2
  have h5 : p true 3 4 := Classical.byContradiction (fun t => c10370 h t h4 h3 h0 h1 _x23 _x39 _x28 _x34 _x29)
  have h6 : ¬ p true 0 4 := fun t => c151 h t _x22 _x28 _x36 _x39 h5
  have h7 : ¬ p true 4 6 := fun t => c189 h _x23 _x22 _x32 t h5 _x33
  exact c1804 h h6 h4 _x34 h7 h2 h3 h0 h1
theorem c10372 (_x2 : ¬ p false 0 2) (_x21 : p false 5 6) (_x1 : ¬ p false 0 1) (_x16 : p false 3 4) (_x40 : ¬ p true 4 5) (_x9 : p false 1 4) (_x7 : ¬ p false 1 2) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h2 : p true 3 6 := Classical.byContradiction (fun t => c10365 h t _x7 _x12 _x14 _x34 _x27 _x29)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h5 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h7 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h7)
  have h9 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h10 : ¬ p true 5 6 := fun t => c285 h h9 h0 _x29 h2 t h5
  have h11 : ¬ p false 3 6 := fun t => c10366 h t _x2 _x1 _x16 _x40 _x9 h2 _x12 _x14 _x34 _x27 _x29
  have h12 : ¬ p false 2 6 := fun t => c10367 h t h10 h9 _x21 h0 _x16 _x40 _x9 h2 h4 h5 _x34 _x27 h8
  have h13 : p true 2 6 := Classical.byContradiction (fun t => c15 h h12 t)
  have h14 : p false 3 5 := Classical.byContradiction (fun t => c10368 h t h12 h11 _x2 _x21 h0 _x16 h1 _x9 h2 _x7 _x14 h6 h8)
  have h15 : ¬ p false 1 6 := fun t => c616 h h6 h8 h14 _x16 _x9 t
  have h16 : p true 1 6 := Classical.byContradiction (fun t => c11 h h15 t)
  have h17 : ¬ p true 0 3 := fun t => c10371 h t h16 h13 h9 h0 h2 h3 h4 h5 _x34 _x29
  have h18 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h17)
  have h19 : ¬ p false 1 3 := fun t => c550 h h6 h18 t _x9 h1 _x21
  have h20 : ¬ p false 1 5 := fun t => c562 h h6 h18 _x16 _x9 t _x21
  exact c1174 h _x1 h19 h20 h15 _x2 _x12 _x14 h12
theorem c10373 (_x30 : p true 1 4) (_x36 : p true 2 6) (_x23 : ¬ p true 0 2) (_x38 : p true 3 5) (_x31 : p true 1 5) (_x22 : p true 0 1) (_x39 : p true 3 6) (_x33 : p true 2 3) (_x35 : p true 2 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h1 : ¬ p true 4 6 := fun t => c849 h _x31 _x30 t _x39 _x33 _x35
  exact c7974 h _x35 _x22 _x36 _x31 h1 _x23 h0 _x39 _x29 _x30 _x38
theorem c10374 (_x21 : p false 5 6) (_x1 : ¬ p false 0 1) (_x16 : p false 3 4) (_x40 : ¬ p true 4 5) (_x9 : p false 1 4) (_x7 : ¬ p false 1 2) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p true 3 6 := Classical.byContradiction (fun t => c10365 h t _x7 _x12 _x14 _x34 _x27 _x29)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h5 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h7 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h7)
  have h9 : p false 0 2 := Classical.byContradiction (fun t => c10372 h t _x21 _x1 _x16 _x40 _x9 _x7 _x12 _x14 _x34 _x27 _x29)
  have h10 : ¬ p false 3 6 := fun t => c636 h h8 h9 h5 _x16 t _x21
  have h11 : ¬ p false 1 5 := fun t => c442 h h6 h9 h5 _x9 t _x21
  have h12 : ¬ p false 1 6 := fun t => c444 h h8 h9 h5 _x9 t _x21
  have h13 : ¬ p false 3 5 := fun t => c634 h h6 h9 h5 _x16 t _x21
  have h14 : p true 1 5 := Classical.byContradiction (fun t => c10 h h11 t)
  have h15 : p true 1 6 := Classical.byContradiction (fun t => c11 h h12 t)
  have h16 : p false 0 3 := Classical.byContradiction (fun t => c1224 h _x1 _x7 h11 h12 t _x12 h13 h10)
  have h17 : p true 3 5 := Classical.byContradiction (fun t => c17 h h13 t)
  have h18 : ¬ p false 2 6 := fun t => c684 h h8 h16 _x16 h5 t _x21
  have h19 : ¬ p true 0 2 := fun t => c305 h t h0 h15 h1 h17 h4
  have h20 : p true 2 6 := Classical.byContradiction (fun t => c15 h h18 t)
  have h21 : ¬ p true 0 3 := fun t => c289 h t h0 h14 h4 h20 h1
  have h22 : ¬ p true 1 4 := fun t => c10373 h t h20 h19 h17 h14 h0 h1 h3 h4 _x29
  have h23 : p true 3 4 := Classical.byContradiction (fun t => c1041 h h19 h21 h7 _x27 h22 _x34 t _x40)
  have h24 : p true 4 6 := Classical.byContradiction (fun t => c1039 h h19 h21 h7 _x27 h22 _x34 _x40 t)
  exact c767 h h15 h2 h4 h17 h23 h24
theorem c10375 (_x30 : p true 1 4) (_x31 : p true 1 5) (_x42 : p true 5 6) (_x22 : p true 0 1) (_x40 : ¬ p true 4 5) (_x39 : p true 3 6) (_x28 : p true 1 2) (_x33 : p true 2 3) (_x35 : p true 2 5) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h1 : ¬ p true 4 6 := fun t => c849 h _x31 _x30 t _x39 _x33 _x35
  exact c7927 h _x35 _x27 h0 _x22 h1 _x42 _x40 _x39 _x34 _x28 _x29 _x30
theorem c10376 (_x30 : ¬ p true 1 4) (_x23 : ¬ p true 0 2) (_x24 : ¬ p true 0 3) (_x42 : p true 5 6) (_x40 : ¬ p true 4 5) (_x28 : p true 1 2) (_x35 : p true 2 5) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c1041 h _x23 _x24 h0 _x27 _x30 _x34 t _x40)
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c1039 h _x23 _x24 h0 _x27 _x30 _x34 _x40 t)
  exact c777 h _x29 _x28 _x35 _x42 h2 h1
theorem c10377 (_x1 : ¬ p false 0 1) (_x16 : p false 3 4) (_x40 : ¬ p true 4 5) (_x9 : p false 1 4) (_x7 : ¬ p false 1 2) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 6 := Classical.byContradiction (fun t => c10365 h t _x7 _x12 _x14 _x34 _x27 _x29)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h4 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h6 : ¬ p false 5 6 := fun t => c10374 h t _x1 _x16 _x40 _x9 _x7 _x12 _x14 _x34 _x27 _x29
  have h7 : p true 5 6 := Classical.byContradiction (fun t => c21 h h6 t)
  have h8 : ¬ p true 0 3 := fun t => c269 h t h5 h1 h3 h7 h0
  have h9 : ¬ p true 0 2 := fun t => c285 h t h5 _x29 h0 h7 h3
  have h10 : p true 1 4 := Classical.byContradiction (fun t => c10376 h t h9 h8 h7 _x40 h1 h3 _x34 _x27 _x29)
  have h11 : ¬ p true 4 6 := fun t => c797 h h10 _x29 h2 h3 h7 t
  exact c7927 h h3 _x27 h4 h5 h11 h7 _x40 h0 _x34 h1 _x29 h10
theorem c10378 (_x22 : p true 0 1) (_x23 : p true 0 2) (_x15 : ¬ p false 2 6) (_x18 : ¬ p false 3 6) (_x17 : ¬ p false 3 5) (_x21 : p false 5 6) (_x16 : p false 3 4) (_x19 : p false 4 5) (_x9 : p false 1 4) (_x39 : p true 3 6) (_x7 : ¬ p false 1 2) (_x14 : ¬ p false 2 5) (_x13 : p false 2 4) (_x6 : p false 0 6) (_x5 : p false 0 5) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c10368 h _x17 _x15 _x18 t _x21 _x22 _x16 _x19 _x9 _x39 _x7 _x14 _x6 _x5)
  have h3 : ¬ p true 1 6 := fun t => c305 h _x23 _x22 t _x39 h0 h1
  have h4 : ¬ p false 1 6 := fun t => c444 h _x5 h2 _x13 _x9 t _x21
  exact c11 h h4 h3
theorem c10379 (_x30 : p true 1 4) (_x31 : p true 1 5) (_x32 : p true 1 6) (_x36 : p true 2 6) (_x38 : p true 3 5) (_x40 : ¬ p true 4 5) (_x39 : p true 3 6) (_x33 : p true 2 3) (_x35 : p true 2 5) (_x34 : ¬ p true 2 4) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 4 6 := fun t => c847 h _x31 _x30 t _x36 _x33 _x38
  have h1 : ¬ p true 3 4 := fun t => c839 h _x32 _x30 t _x38 _x35 _x36
  exact c3492 h _x31 h0 _x35 _x40 _x33 _x39 h1 _x32 _x29 _x38 _x34 _x36
theorem c10380 (_x3 : p false 0 3) (_x22 : ¬ p true 0 1) (_x23 : p true 0 2) (_x21 : p false 5 6) (_x1 : p false 0 1) (_x16 : p false 3 4) (_x40 : ¬ p true 4 5) (_x9 : p false 1 4) (_x39 : p true 3 6) (_x33 : p true 2 3) (_x35 : p true 2 5) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h3 : ¬ p false 2 6 := fun t => c396 h h2 _x1 _x9 h0 t _x21
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c15 h h3 t)
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h6 : ¬ p false 3 5 := fun t => c514 h h5 _x1 _x9 _x16 t _x21
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c17 h h6 t)
  have h8 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h9 : ¬ p false 1 6 := fun t => c548 h _x3 _x1 t _x21 h8 _x16
  have h10 : ¬ p false 1 5 := fun t => c562 h h5 _x3 _x16 _x9 t _x21
  have h11 : p true 1 6 := Classical.byContradiction (fun t => c11 h h9 t)
  have h12 : p true 1 5 := Classical.byContradiction (fun t => c10 h h10 t)
  have h13 : ¬ p true 0 3 := fun t => c341 h t _x23 h4 h11 h12 h7
  have h14 : ¬ p true 1 4 := fun t => c10379 h t h12 h11 h4 h7 _x40 _x39 _x33 _x35 _x34 _x29
  have h15 : p true 4 6 := Classical.byContradiction (fun t => c1044 h _x22 h13 h1 _x27 h14 _x34 _x40 t)
  have h16 : p true 3 4 := Classical.byContradiction (fun t => c1046 h _x22 h13 h1 _x27 h14 _x34 t _x40)
  exact c851 h h11 h12 _x35 _x33 h16 h15
theorem c10381 (_x23 : p true 0 2) (_x21 : p false 5 6) (_x1 : p false 0 1) (_x16 : p false 3 4) (_x40 : ¬ p true 4 5) (_x9 : p false 1 4) (_x39 : p true 3 6) (_x7 : ¬ p false 1 2) (_x33 : p true 2 3) (_x14 : ¬ p false 2 5) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h3 : ¬ p false 2 6 := fun t => c396 h h2 _x1 _x9 h0 t _x21
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h6 : ¬ p false 1 3 := fun t => c502 h h5 _x1 t _x16 h4 _x21
  have h7 : ¬ p false 3 6 := fun t => c516 h h2 _x1 _x9 _x16 t _x21
  have h8 : ¬ p false 3 5 := fun t => c514 h h5 _x1 _x9 _x16 t _x21
  have h9 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h10 : ¬ p true 0 1 := fun t => c10378 h t _x23 h3 h7 h8 _x21 _x16 h4 _x9 _x39 _x7 _x14 h0 h5 h2
  have h11 : ¬ p false 0 3 := fun t => c10380 h t h10 _x23 _x21 _x1 _x16 _x40 _x9 _x39 _x33 h9 _x34 _x27 _x29
  have h12 : p true 0 3 := Classical.byContradiction (fun t => c3 h h11 t)
  have h13 : p false 0 2 := Classical.byContradiction (fun t => c1424 h t _x7 _x14 h3 h11 h6 h8 h7)
  have h14 : ¬ p false 1 5 := fun t => c442 h h5 h13 h0 _x9 t _x21
  have h15 : ¬ p false 1 6 := fun t => c444 h h2 h13 h0 _x9 t _x21
  have h16 : p true 1 5 := Classical.byContradiction (fun t => c10 h h14 t)
  have h17 : p true 1 6 := Classical.byContradiction (fun t => c11 h h15 t)
  exact c333 h h12 _x23 h9 h16 h17 _x39
theorem c10382 (_x24 : ¬ p true 0 3) (_x30 : ¬ p true 1 4) (_x32 : p true 1 6) (_x23 : ¬ p true 0 2) (_x38 : p true 3 5) (_x40 : ¬ p true 4 5) (_x28 : p true 1 2) (_x35 : p true 2 5) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x26 : ¬ p true 0 5) : False := by
  have h0 : p true 3 4 := Classical.byContradiction (fun t => c1041 h _x23 _x24 _x26 _x27 _x30 _x34 t _x40)
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c1039 h _x23 _x24 _x26 _x27 _x30 _x34 _x40 t)
  exact c767 h _x32 _x28 _x35 _x38 h0 h1
theorem c10383 (_x21 : p false 5 6) (_x1 : p false 0 1) (_x16 : p false 3 4) (_x40 : ¬ p true 4 5) (_x9 : p false 1 4) (_x39 : p true 3 6) (_x7 : ¬ p false 1 2) (_x33 : p true 2 3) (_x14 : ¬ p false 2 5) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h4 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h4)
  have h6 : ¬ p false 3 5 := fun t => c514 h h3 _x1 _x9 _x16 t _x21
  have h7 : ¬ p false 2 6 := fun t => c396 h h5 _x1 _x9 h2 t _x21
  have h8 : p true 3 5 := Classical.byContradiction (fun t => c17 h h6 t)
  have h9 : p true 2 6 := Classical.byContradiction (fun t => c15 h h7 t)
  have h10 : ¬ p true 0 2 := fun t => c10381 h t _x21 _x1 _x16 _x40 _x9 _x39 _x7 _x33 _x14 _x34 _x27 _x29
  have h11 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h10)
  have h12 : ¬ p false 1 5 := fun t => c442 h h3 h11 h2 _x9 t _x21
  have h13 : ¬ p false 1 6 := fun t => c444 h h5 h11 h2 _x9 t _x21
  have h14 : p true 1 5 := Classical.byContradiction (fun t => c10 h h12 t)
  have h15 : p true 1 6 := Classical.byContradiction (fun t => c11 h h13 t)
  have h16 : ¬ p true 1 4 := fun t => c10379 h t h14 h15 h9 h8 _x40 _x39 _x33 h1 _x34 _x29
  have h17 : p true 0 3 := Classical.byContradiction (fun t => c10382 h t h16 h15 h10 h8 _x40 h0 h1 _x34 _x27 h4)
  have h18 : ¬ p true 0 1 := fun t => c289 h h17 t h14 h1 h9 _x39
  have h19 : p true 4 6 := Classical.byContradiction (fun t => c4068 h _x40 h10 h4 h15 h18 h14 h9 h0 _x34 h8 _x33 h1 t)
  have h20 : p true 3 4 := Classical.byContradiction (fun t => c3484 h h4 h10 h18 h14 h16 _x40 _x33 t h15 _x34 h1)
  exact c851 h h15 h14 h1 _x33 h20 h19
theorem c10384 (_x30 : p true 1 4) (_x22 : ¬ p true 0 1) (_x32 : p true 1 6) (_x38 : p true 3 5) (_x31 : p true 1 5) (_x42 : p true 5 6) (_x40 : ¬ p true 4 5) (_x39 : p true 3 6) (_x28 : p true 1 2) (_x33 : p true 2 3) (_x35 : p true 2 5) (_x34 : ¬ p true 2 4) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 3 4 := fun t => c775 h _x30 _x28 _x35 _x42 _x39 t
  have h1 : ¬ p true 4 6 := fun t => c797 h _x30 _x29 _x33 _x35 _x42 t
  exact c3749 h _x22 _x40 _x31 _x33 _x38 h0 _x34 _x32 _x29 h1 _x42 _x35 _x28
theorem c10385 (_x23 : p true 0 2) (_x32 : p true 1 6) (_x38 : p true 3 5) (_x31 : p true 1 5) (_x42 : p true 5 6) (_x40 : ¬ p true 4 5) (_x39 : p true 3 6) (_x28 : p true 1 2) (_x33 : p true 2 3) (_x35 : p true 2 5) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h1 : ¬ p true 0 1 := fun t => c285 h _x23 t _x29 _x39 _x42 _x35
  have h2 : ¬ p true 0 3 := fun t => c317 h t _x23 _x28 _x31 _x42 _x39
  have h3 : ¬ p true 1 4 := fun t => c10384 h t h1 _x32 _x38 _x31 _x42 _x40 _x39 _x28 _x33 _x35 _x34 _x29
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c3745 h h1 _x38 _x40 _x34 _x31 _x33 h3 _x32 _x29 t _x42 _x35 _x28)
  have h5 : p true 3 4 := Classical.byContradiction (fun t => c1046 h h1 h2 h0 _x27 h3 _x34 t _x40)
  exact c745 h _x31 _x28 _x33 h5 h4 _x42
theorem c10386 (_x22 : p true 0 1) (_x23 : ¬ p true 0 2) (_x31 : p true 1 5) (_x42 : p true 5 6) (_x40 : ¬ p true 4 5) (_x39 : p true 3 6) (_x28 : p true 1 2) (_x33 : p true 2 3) (_x35 : p true 2 5) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 3 := fun t => c269 h t _x22 _x28 _x35 _x42 _x39
  have h1 : ¬ p true 1 4 := fun t => c10375 h t _x31 _x42 _x22 _x40 _x39 _x28 _x33 _x35 _x34 _x27 _x29
  exact c10376 h h1 _x23 h0 _x42 _x40 _x28 _x35 _x34 _x27 _x29
theorem c10387 (_x15 : p false 2 6) (_x42 : p true 5 6) (_x1 : p false 0 1) (_x16 : p false 3 4) (_x40 : ¬ p true 4 5) (_x9 : p false 1 4) (_x39 : p true 3 6) (_x28 : p true 1 2) (_x33 : p true 2 3) (_x35 : p true 2 5) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h3 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h5 : ¬ p false 1 5 := fun t => c492 h h2 h4 t _x9 h1 _x15
  have h6 : ¬ p false 3 5 := fun t => c736 h h2 h4 t _x16 h1 _x15
  have h7 : ¬ p false 1 6 := fun t => c418 h h4 _x1 t _x15 h1 h0
  have h8 : p true 1 5 := Classical.byContradiction (fun t => c10 h h5 t)
  have h9 : p true 3 5 := Classical.byContradiction (fun t => c17 h h6 t)
  have h10 : p true 1 6 := Classical.byContradiction (fun t => c11 h h7 t)
  have h11 : ¬ p true 0 2 := fun t => c10385 h t h10 h9 h8 _x42 _x40 _x39 _x28 _x33 _x35 _x34 _x27 _x29
  have h12 : ¬ p true 0 1 := fun t => c10386 h t h11 h8 _x42 _x40 _x39 _x28 _x33 _x35 _x34 _x27 _x29
  have h13 : ¬ p true 1 4 := fun t => c10384 h t h12 h10 h9 h8 _x42 _x40 _x39 _x28 _x33 _x35 _x34 _x29
  have h14 : p true 4 6 := Classical.byContradiction (fun t => c3745 h h12 h9 _x40 _x34 h8 _x33 h13 h10 _x29 t _x42 _x35 _x28)
  have h15 : p true 3 4 := Classical.byContradiction (fun t => c1051 h h12 h11 h3 _x27 h13 _x34 t _x40)
  exact c745 h h8 _x28 _x33 h15 h14 _x42
theorem c10388 (_x32 : p true 1 6) (_x38 : p true 3 5) (_x22 : ¬ p true 0 1) (_x23 : p true 0 2) (_x36 : p true 2 6) (_x42 : p true 5 6) (_x40 : ¬ p true 4 5) (_x28 : p true 1 2) (_x33 : p true 2 3) (_x35 : p true 2 5) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h1 : ¬ p true 3 4 := fun t => c3555 h t _x33 _x32 _x29 _x42 _x38 _x34 _x36 _x35 _x28
  have h2 : ¬ p true 0 3 := fun t => c337 h t _x23 _x35 _x42 _x32 _x29
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c1046 h _x22 h2 h0 _x27 t _x34 h1 _x40)
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c1042 h _x22 h2 h0 _x27 _x34 h1 _x40 t)
  exact c797 h h3 _x29 _x33 _x35 _x42 h4
theorem c10389 (_x30 : p true 1 4) (_x11 : p false 1 6) (_x17 : ¬ p false 3 5) (_x23 : p true 0 2) (_x36 : p true 2 6) (_x42 : p true 5 6) (_x16 : p false 3 4) (_x40 : ¬ p true 4 5) (_x39 : p true 3 6) (_x28 : p true 1 2) (_x33 : p true 2 3) (_x35 : p true 2 5) (_x34 : ¬ p true 2 4) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h3 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h5 : ¬ p true 3 4 := fun t => c775 h _x30 _x28 _x35 _x42 _x39 t
  have h6 : ¬ p true 0 4 := fun t => c223 h t _x23 _x36 _x39 _x29 _x30
  have h7 : ¬ p true 4 6 := fun t => c797 h _x30 _x29 _x33 _x35 _x42 t
  have h8 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h6)
  have h9 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h7)
  have h10 : ¬ p true 1 5 := fun t => c3946 h _x29 _x36 h7 t _x34 _x28 _x40 h5 _x42 h0 _x39 _x33
  have h11 : p false 0 3 := Classical.byContradiction (fun t => c7694 h _x42 _x23 _x36 h1 h8 h4 t _x28 h2 _x29 _x30 _x17)
  have h12 : ¬ p false 1 5 := fun t => c568 h h4 h11 _x16 h9 _x11 t
  exact c10 h h12 h10
theorem c10390 (_x41 : ¬ p true 4 6) (_x30 : ¬ p true 1 4) (_x11 : p false 1 6) (_x17 : ¬ p false 3 5) (_x18 : ¬ p false 3 6) (_x15 : ¬ p false 2 6) (_x42 : p true 5 6) (_x16 : p false 3 4) (_x40 : ¬ p true 4 5) (_x39 : p true 3 6) (_x7 : ¬ p false 1 2) (_x33 : p true 2 3) (_x14 : ¬ p false 2 5) (_x34 : ¬ p true 2 4) (_x6 : p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h3 : ¬ p false 1 3 := fun t => c620 h _x6 h2 h0 _x16 t _x11
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h6 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h7 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h8 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h9 : ¬ p true 1 5 := fun t => c3521 h t _x39 h5 _x40 _x41 _x30 _x33 _x29 _x42 _x34 h4 h6
  have h10 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h9)
  have h11 : ¬ p false 0 3 := fun t => c566 h _x6 t _x16 h0 h10 _x11
  have h12 : ¬ p false 0 2 := fun t => c448 h h2 t h7 h8 _x11 h10
  exact c1424 h h12 _x7 _x14 _x15 h11 h3 _x17 _x18
theorem c10391 (_x17 : ¬ p false 3 5) (_x18 : ¬ p false 3 6) (_x23 : p true 0 2) (_x15 : ¬ p false 2 6) (_x42 : p true 5 6) (_x16 : p false 3 4) (_x40 : ¬ p true 4 5) (_x39 : p true 3 6) (_x7 : ¬ p false 1 2) (_x33 : p true 2 3) (_x14 : ¬ p false 2 5) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : ¬ p true 0 1 := fun t => c285 h _x23 t _x29 _x39 _x42 h0
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h7 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h7)
  have h9 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h10 : ¬ p true 1 6 := fun t => c10388 h t h9 h1 _x23 h2 _x42 _x40 h4 _x33 h0 _x34 _x27 _x29
  have h11 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h10)
  have h12 : ¬ p false 1 3 := fun t => c620 h h6 h8 h3 _x16 t h11
  have h13 : ¬ p true 1 4 := fun t => c10389 h t h11 _x17 _x23 h2 _x42 _x16 _x40 _x39 h4 _x33 h0 _x34 _x29
  have h14 : p true 4 6 := Classical.byContradiction (fun t => c10390 h t h13 h11 _x17 _x18 _x15 _x42 _x16 _x40 _x39 _x7 _x33 _x14 _x34 h6 _x29)
  have h15 : ¬ p true 3 4 := fun t => c777 h _x29 h4 h0 _x42 h14 t
  have h16 : p true 0 3 := Classical.byContradiction (fun t => c1046 h h1 t h7 _x27 h13 _x34 h15 _x40)
  have h17 : ¬ p true 1 5 := fun t => c317 h h16 _x23 h4 t _x42 _x39
  have h18 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h17)
  have h19 : ¬ p false 0 3 := fun t => c566 h h6 t _x16 h3 h18 h11
  have h20 : ¬ p false 0 2 := fun t => c446 h h6 t h5 h3 h18 h11
  exact c1424 h h20 _x7 _x14 _x15 h19 h12 _x17 _x18
theorem c10392 (_x30 : p true 1 4) (_x24 : ¬ p true 0 3) (_x22 : ¬ p true 0 1) (_x42 : p true 5 6) (_x40 : ¬ p true 4 5) (_x39 : p true 3 6) (_x28 : p true 1 2) (_x33 : p true 2 3) (_x35 : p true 2 5) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h1 : ¬ p true 3 4 := fun t => c775 h _x30 _x28 _x35 _x42 _x39 t
  have h2 : ¬ p true 4 6 := fun t => c797 h _x30 _x29 _x33 _x35 _x42 t
  exact c1042 h _x22 _x24 h0 _x27 _x34 h1 _x40 h2
theorem c10393 (_x23 : p true 0 2) (_x1 : p false 0 1) (_x16 : p false 3 4) (_x40 : ¬ p true 4 5) (_x9 : p false 1 4) (_x39 : p true 3 6) (_x7 : ¬ p false 1 2) (_x33 : p true 2 3) (_x14 : ¬ p false 2 5) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : ¬ p false 5 6 := fun t => c10383 h t _x1 _x16 _x40 _x9 _x39 _x7 _x33 _x14 _x34 _x27 _x29
  have h3 : p true 5 6 := Classical.byContradiction (fun t => c21 h h2 t)
  have h4 : ¬ p false 2 6 := fun t => c10387 h t h3 _x1 _x16 _x40 _x9 _x39 h1 _x33 h0 _x34 _x27 _x29
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h6 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h6)
  have h8 : ¬ p true 0 1 := fun t => c285 h _x23 t _x29 _x39 h3 h0
  have h9 : ¬ p false 3 6 := fun t => c10341 h _x16 _x40 _x1 _x23 _x9 h3 t h1 _x33 h0 _x34 _x27 _x29
  have h10 : p false 3 5 := Classical.byContradiction (fun t => c10391 h t h9 _x23 h4 h3 _x16 _x40 _x39 _x7 _x33 _x14 _x34 _x27 _x29)
  have h11 : ¬ p false 1 6 := fun t => c616 h h5 h7 h10 _x16 _x9 t
  have h12 : p true 1 6 := Classical.byContradiction (fun t => c11 h h11 t)
  have h13 : ¬ p true 0 3 := fun t => c337 h t _x23 h0 h3 h12 _x29
  have h14 : ¬ p true 1 4 := fun t => c10392 h t h13 h8 h3 _x40 _x39 h1 _x33 h0 _x34 _x27 _x29
  have h15 : p true 4 6 := Classical.byContradiction (fun t => c1044 h h8 h13 h6 _x27 h14 _x34 _x40 t)
  have h16 : p true 3 4 := Classical.byContradiction (fun t => c1046 h h8 h13 h6 _x27 h14 _x34 t _x40)
  exact c777 h _x29 h1 h0 h3 h15 h16
theorem c10394 (_x22 : p true 0 1) (_x23 : ¬ p true 0 2) (_x42 : p true 5 6) (_x40 : ¬ p true 4 5) (_x39 : p true 3 6) (_x28 : p true 1 2) (_x33 : p true 2 3) (_x35 : p true 2 5) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h1 : ¬ p true 0 3 := fun t => c269 h t _x22 _x28 _x35 _x42 _x39
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c10376 h t _x23 h1 _x42 _x40 _x28 _x35 _x34 _x27 _x29)
  have h3 : ¬ p true 4 6 := fun t => c797 h h2 _x29 _x33 _x35 _x42 t
  exact c7927 h _x35 _x27 h0 _x22 h3 _x42 _x40 _x39 _x34 _x28 _x29 h2
theorem c10395 (_x30 : p true 1 4) (_x23 : ¬ p true 0 2) (_x42 : p true 5 6) (_x40 : ¬ p true 4 5) (_x39 : p true 3 6) (_x28 : p true 1 2) (_x33 : p true 2 3) (_x35 : p true 2 5) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 1 := fun t => c10394 h t _x23 _x42 _x40 _x39 _x28 _x33 _x35 _x34 _x27 _x29
  have h1 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h2 : ¬ p true 3 4 := fun t => c775 h _x30 _x28 _x35 _x42 _x39 t
  have h3 : ¬ p true 4 6 := fun t => c797 h _x30 _x29 _x33 _x35 _x42 t
  exact c1047 h h0 _x23 h1 _x27 _x34 h2 _x40 h3
theorem c10396 (_x16 : p false 3 4) (_x40 : ¬ p true 4 5) (_x9 : p false 1 4) (_x7 : ¬ p false 1 2) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 6 := Classical.byContradiction (fun t => c10365 h t _x7 _x12 _x14 _x34 _x27 _x29)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h4 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h5 : p false 0 1 := Classical.byContradiction (fun t => c10377 h t _x16 _x40 _x9 _x7 _x12 _x14 _x34 _x27 _x29)
  have h6 : ¬ p false 5 6 := fun t => c10383 h t h5 _x16 _x40 _x9 h0 _x7 h2 _x14 _x34 _x27 _x29
  have h7 : p true 5 6 := Classical.byContradiction (fun t => c21 h h6 t)
  have h8 : ¬ p true 0 2 := fun t => c10393 h t h5 _x16 _x40 _x9 h0 _x7 h2 _x14 _x34 _x27 _x29
  have h9 : ¬ p true 0 1 := fun t => c10394 h t h8 h7 _x40 h0 h1 h2 h3 _x34 _x27 _x29
  have h10 : ¬ p true 1 4 := fun t => c10395 h t h8 h7 _x40 h0 h1 h2 h3 _x34 _x27 _x29
  have h11 : p true 4 6 := Classical.byContradiction (fun t => c3538 h h4 h8 h9 t _x40 h10 _x29 h7 _x34 h3 h1)
  have h12 : p true 3 4 := Classical.byContradiction (fun t => c1051 h h9 h8 h4 _x27 h10 _x34 t _x40)
  exact c777 h _x29 h1 h3 h7 h11 h12
theorem c10397 (_x30 : p true 1 4) (_x23 : p true 0 2) (_x22 : p true 0 1) (_x37 : p true 3 4) (_x19 : p false 4 5) (_x9 : p false 1 4) (_x39 : p true 3 6) (_x35 : p true 2 5) (_x13 : p false 2 4) (_x6 : p false 0 6) (_x5 : p false 0 5) : False := by
  have h0 : ¬ p true 3 5 := fun t => c53 h _x23 _x22 _x30 _x37 t _x35
  have h1 : ¬ p true 2 6 := fun t => c173 h _x23 _x22 _x30 _x37 _x39 t
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h0)
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h1)
  have h4 : ¬ p false 1 5 := fun t => c492 h _x6 _x5 t _x9 _x13 h3
  have h5 : ¬ p false 0 3 := fun t => c694 h _x6 t h2 _x19 _x13 h3
  have h6 : p true 1 5 := Classical.byContradiction (fun t => c10 h h4 t)
  have h7 : p true 0 3 := Classical.byContradiction (fun t => c3 h h5 t)
  exact c101 h h7 _x23 _x35 h6 _x30 _x37
theorem c10398 (_x38 : p true 3 5) (_x25 : ¬ p true 0 4) (_x31 : p true 1 5) (_x30 : ¬ p true 1 4) (_x42 : ¬ p true 5 6) (_x23 : p true 0 2) (_x22 : p true 0 1) (_x40 : ¬ p true 4 5) (_x39 : p true 3 6) (_x35 : p true 2 5) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) : False := by
  have h0 : ¬ p true 2 6 := fun t => c293 h _x23 _x22 _x31 _x38 _x39 t
  have h1 : ¬ p true 1 6 := fun t => c305 h _x23 _x22 t _x39 _x38 _x35
  exact c1855 h _x25 _x30 _x34 _x40 _x27 h1 h0 _x42
theorem c10399 (_x15 : p false 2 6) (_x42 : ¬ p true 5 6) (_x23 : p true 0 2) (_x22 : p true 0 1) (_x37 : p true 3 4) (_x40 : ¬ p true 4 5) (_x9 : p false 1 4) (_x39 : p true 3 6) (_x33 : p true 2 3) (_x35 : p true 2 5) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x5 : p false 0 5) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h3 : ¬ p true 1 4 := fun t => c10397 h t _x23 _x22 _x37 h2 _x9 _x39 _x35 h1 h0 _x5
  have h4 : ¬ p false 1 5 := fun t => c492 h h0 _x5 t _x9 h1 _x15
  have h5 : p true 1 5 := Classical.byContradiction (fun t => c10 h h4 t)
  have h6 : ¬ p true 0 4 := fun t => c59 h t _x22 h5 _x35 _x33 _x37
  have h7 : ¬ p true 3 5 := fun t => c10398 h t h6 h5 h3 _x42 _x23 _x22 _x40 _x39 _x35 _x34 _x27
  have h8 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h7)
  have h9 : ¬ p false 0 3 := fun t => c694 h h0 t h8 h2 h1 _x15
  have h10 : p true 0 3 := Classical.byContradiction (fun t => c3 h h9 t)
  have h11 : ¬ p true 2 6 := fun t => c289 h h10 _x22 h5 _x35 t _x39
  have h12 : ¬ p true 1 6 := fun t => c333 h h10 _x23 _x35 h5 t _x39
  exact c1855 h h6 h3 _x34 _x40 _x27 h12 h11 _x42
theorem c10400 (_x3 : ¬ p false 0 3) (_x2 : ¬ p false 0 2) (_x17 : ¬ p false 3 5) (_x15 : ¬ p false 2 6) (_x16 : ¬ p false 3 4) (_x19 : p false 4 5) (_x9 : p false 1 4) (_x7 : ¬ p false 1 2) (_x14 : ¬ p false 2 5) (_x6 : p false 0 6) (_x5 : p false 0 5) : False := by
  have h0 : p false 3 6 := Classical.byContradiction (fun t => c1423 h _x2 _x7 _x14 _x15 _x3 _x16 _x17 t)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c1426 h _x2 _x7 _x14 _x15 _x3 t _x16 _x17)
  exact c618 h _x6 _x5 _x19 _x9 h1 h0
theorem c10401 (_x17 : ¬ p false 3 5) (_x15 : ¬ p false 2 6) (_x23 : p true 0 2) (_x21 : p false 5 6) (_x1 : ¬ p false 0 1) (_x16 : ¬ p false 3 4) (_x19 : p false 4 5) (_x9 : p false 1 4) (_x39 : p true 3 6) (_x7 : ¬ p false 1 2) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x13 : p false 2 4) (_x6 : p false 0 6) (_x5 : p false 0 5) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : ¬ p true 1 5 := fun t => c293 h _x23 h1 t h2 _x39 h0
  have h4 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h3)
  have h5 : ¬ p false 0 2 := fun t => c442 h _x6 t _x13 _x9 h4 _x21
  have h6 : p false 0 3 := Classical.byContradiction (fun t => c10400 h t h5 _x17 _x15 _x16 _x19 _x9 _x7 _x14 _x6 _x5)
  have h7 : ¬ p false 3 6 := fun t => c10309 h _x19 h6 h5 _x1 _x9 _x21 t _x12 _x14 _x13 _x6 _x5
  have h8 : ¬ p false 1 3 := fun t => c550 h _x6 h6 t _x9 _x19 _x21
  exact c1422 h h5 _x7 _x14 _x15 h8 _x16 _x17 h7
theorem c10402 (_x10 : p false 1 5) (_x17 : p false 3 5) (_x20 : p false 4 6) (_x4 : p false 0 4) (_x15 : ¬ p false 2 6) (_x21 : p false 5 6) (_x16 : ¬ p false 3 4) (_x9 : p false 1 4) (_x7 : ¬ p false 1 2) (_x14 : ¬ p false 2 5) (_x13 : p false 2 4) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p false 1 3 := fun t => c586 h _x6 _x4 _x9 t _x17 _x21
  have h1 : ¬ p false 0 2 := fun t => c442 h _x6 t _x13 _x9 _x10 _x21
  have h2 : ¬ p false 3 6 := fun t => c590 h _x6 _x4 _x9 _x10 _x17 t
  have h3 : ¬ p false 0 3 := fun t => c570 h _x6 t _x17 _x10 _x9 _x20
  exact c1425 h h1 _x7 _x14 _x15 h3 h0 _x16 h2
theorem c10403 (_x23 : p true 0 2) (_x21 : p false 5 6) (_x1 : ¬ p false 0 1) (_x40 : ¬ p true 4 5) (_x9 : p false 1 4) (_x7 : ¬ p false 1 2) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : ¬ p false 3 4 := fun t => c10396 h t _x40 _x9 _x7 _x12 _x14 _x34 _x27 _x29
  have h2 : p true 3 4 := Classical.byContradiction (fun t => c16 h h1 t)
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h4 : p true 3 6 := Classical.byContradiction (fun t => c10365 h t _x7 _x12 _x14 _x34 _x27 _x29)
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h6 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h7 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h8 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h9 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h10 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h11 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h10)
  have h12 : ¬ p true 5 6 := fun t => c285 h _x23 h0 _x29 h4 t h7
  have h13 : ¬ p false 2 6 := fun t => c10399 h t h12 _x23 h0 h2 _x40 _x9 h4 h6 h7 _x34 _x27 h11
  have h14 : p true 2 6 := Classical.byContradiction (fun t => c15 h h13 t)
  have h15 : ¬ p true 0 4 := fun t => c151 h t h0 h5 h14 h4 h2
  have h16 : ¬ p true 4 6 := fun t => c161 h _x23 h0 _x29 h2 t h14
  have h17 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h15)
  have h18 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h16)
  have h19 : p false 3 5 := Classical.byContradiction (fun t => c10401 h t h13 _x23 _x21 _x1 h1 h3 _x9 h4 _x7 _x12 _x14 h8 h9 h11)
  have h20 : ¬ p false 1 3 := fun t => c586 h h9 h17 _x9 t h19 _x21
  have h21 : ¬ p false 1 5 := fun t => c10402 h t h19 h18 h17 h13 _x21 h1 _x9 _x7 _x14 h8 h9
  have h22 : p true 1 5 := Classical.byContradiction (fun t => c10 h h21 t)
  have h23 : ¬ p true 0 3 := fun t => c289 h t h0 h22 h7 h14 h4
  have h24 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h23)
  have h25 : ¬ p false 0 2 := fun t => c644 h h24 t h8 h18 _x21 h19
  have h26 : ¬ p false 1 6 := fun t => c574 h h9 h24 h19 h3 _x9 t
  exact c1174 h _x1 h20 h21 h26 h25 _x12 _x14 h13
theorem c10404 (_x15 : p false 2 6) (_x11 : ¬ p false 1 6) (_x10 : ¬ p false 1 5) (_x2 : p false 0 2) (_x1 : ¬ p false 0 1) (_x16 : ¬ p false 3 4) (_x19 : p false 4 5) (_x9 : p false 1 4) (_x7 : ¬ p false 1 2) (_x12 : ¬ p false 2 3) (_x13 : p false 2 4) (_x6 : p false 0 6) (_x5 : p false 0 5) : False := by
  have h0 : ¬ p false 3 6 := fun t => c10348 h _x15 _x16 _x19 _x1 _x2 _x9 t _x7 _x12 _x13 _x6 _x5
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c1222 h _x1 _x7 _x10 _x11 _x12 _x16 t h0)
  have h2 : p false 0 3 := Classical.byContradiction (fun t => c1225 h _x1 _x7 _x10 _x11 t _x12 _x16 h0)
  exact c694 h _x6 h2 h1 _x19 _x13 _x15
theorem c10405 (_x21 : p false 5 6) (_x1 : ¬ p false 0 1) (_x40 : ¬ p true 4 5) (_x9 : p false 1 4) (_x7 : ¬ p false 1 2) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : ¬ p false 3 4 := fun t => c10396 h t _x40 _x9 _x7 _x12 _x14 _x34 _x27 _x29
  have h2 : p true 3 4 := Classical.byContradiction (fun t => c16 h h1 t)
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h4 : p true 3 6 := Classical.byContradiction (fun t => c10365 h t _x7 _x12 _x14 _x34 _x27 _x29)
  have h5 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h6 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h7 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h9 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h10 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h9)
  have h11 : ¬ p true 0 2 := fun t => c10403 h t _x21 _x1 _x40 _x9 _x7 _x12 _x14 _x34 _x27 _x29
  have h12 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h11)
  have h13 : ¬ p false 1 5 := fun t => c442 h h8 h12 h7 _x9 t _x21
  have h14 : ¬ p false 1 6 := fun t => c444 h h10 h12 h7 _x9 t _x21
  have h15 : p true 1 5 := Classical.byContradiction (fun t => c10 h h13 t)
  have h16 : p true 1 6 := Classical.byContradiction (fun t => c11 h h14 t)
  have h17 : ¬ p true 4 6 := fun t => c851 h h16 h15 h6 h5 h2 t
  have h18 : ¬ p false 2 6 := fun t => c10404 h t h14 h13 h12 _x1 h1 h3 _x9 _x7 _x12 h7 h8 h10
  have h19 : p true 2 6 := Classical.byContradiction (fun t => c15 h h18 t)
  have h20 : ¬ p true 1 4 := fun t => c841 h h15 t h2 h4 h19 h6
  have h21 : ¬ p true 0 3 := fun t => c289 h t h0 h15 h6 h19 h4
  exact c1039 h h11 h21 h9 _x27 h20 _x34 _x40 h17
theorem c10406 (_x1 : ¬ p false 0 1) (_x40 : ¬ p true 4 5) (_x9 : p false 1 4) (_x7 : ¬ p false 1 2) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 6 := Classical.byContradiction (fun t => c10365 h t _x7 _x12 _x14 _x34 _x27 _x29)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h5 : ¬ p false 5 6 := fun t => c10405 h t _x1 _x40 _x9 _x7 _x12 _x14 _x34 _x27 _x29
  have h6 : p true 5 6 := Classical.byContradiction (fun t => c21 h h5 t)
  have h7 : ¬ p true 0 2 := fun t => c285 h t h4 _x29 h0 h6 h3
  exact c10394 h h4 h7 h6 _x40 h0 h1 h2 h3 _x34 _x27 _x29
theorem c10407 (_x17 : ¬ p false 3 5) (_x20 : p false 4 6) (_x15 : ¬ p false 2 6) (_x21 : p false 5 6) (_x22 : p true 0 1) (_x23 : p true 0 2) (_x1 : p false 0 1) (_x16 : ¬ p false 3 4) (_x19 : p false 4 5) (_x9 : p false 1 4) (_x39 : p true 3 6) (_x7 : ¬ p false 1 2) (_x14 : ¬ p false 2 5) (_x13 : p false 2 4) (_x6 : p false 0 6) (_x5 : p false 0 5) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h3 : ¬ p true 0 4 := fun t => c151 h t _x22 h0 h2 _x39 h1
  have h4 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h3)
  have h5 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h7 : ¬ p true 1 5 := fun t => c293 h _x23 _x22 t h6 _x39 h2
  have h8 : ¬ p true 1 6 := fun t => c305 h _x23 _x22 t _x39 h6 h5
  have h9 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h7)
  have h10 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h8)
  have h11 : ¬ p false 0 2 := fun t => c442 h _x6 t _x13 _x9 h9 _x21
  have h12 : p false 3 6 := Classical.byContradiction (fun t => c5965 h h4 h9 _x17 _x9 t _x7 _x1 _x19 _x5 _x20 _x21 h10 _x16)
  have h13 : p false 0 3 := Classical.byContradiction (fun t => c10400 h t h11 _x17 _x15 _x16 _x19 _x9 _x7 _x14 _x6 _x5)
  exact c578 h _x5 h13 h12 h10 _x9 _x19
theorem c10408 (_x22 : p true 0 1) (_x23 : p true 0 2) (_x1 : p false 0 1) (_x16 : ¬ p false 3 4) (_x40 : ¬ p true 4 5) (_x9 : p false 1 4) (_x39 : p true 3 6) (_x7 : ¬ p false 1 2) (_x33 : p true 2 3) (_x14 : ¬ p false 2 5) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h6 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h6)
  have h8 : ¬ p true 5 6 := fun t => c285 h _x23 _x22 _x29 _x39 t h3
  have h9 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h8)
  have h10 : ¬ p false 2 6 := fun t => c10399 h t h8 _x23 _x22 h0 _x40 _x9 _x39 _x33 h3 _x34 _x27 h7
  have h11 : p true 2 6 := Classical.byContradiction (fun t => c15 h h10 t)
  have h12 : ¬ p true 0 4 := fun t => c151 h t _x22 h2 h11 _x39 h0
  have h13 : ¬ p true 4 6 := fun t => c161 h _x23 _x22 _x29 h0 t h11
  have h14 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h12)
  have h15 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h13)
  have h16 : p false 3 5 := Classical.byContradiction (fun t => c10407 h t h15 h10 h9 _x22 _x23 _x1 _x16 h1 _x9 _x39 _x7 _x14 h4 h5 h7)
  have h17 : ¬ p false 1 5 := fun t => c10402 h t h16 h15 h14 h10 h9 _x16 _x9 _x7 _x14 h4 h5
  have h18 : ¬ p false 0 3 := fun t => c524 h t _x1 _x9 h15 h9 h16
  have h19 : p true 1 5 := Classical.byContradiction (fun t => c10 h h17 t)
  have h20 : p true 0 3 := Classical.byContradiction (fun t => c3 h h18 t)
  exact c289 h h20 _x22 h19 h3 h11 _x39
theorem c10409 (_x2 : ¬ p false 0 2) (_x17 : ¬ p false 3 5) (_x15 : ¬ p false 2 6) (_x21 : p false 5 6) (_x1 : p false 0 1) (_x16 : ¬ p false 3 4) (_x19 : p false 4 5) (_x9 : p false 1 4) (_x7 : ¬ p false 1 2) (_x14 : ¬ p false 2 5) (_x6 : p false 0 6) (_x5 : p false 0 5) : False := by
  have h0 : p false 0 3 := Classical.byContradiction (fun t => c10400 h t _x2 _x17 _x15 _x16 _x19 _x9 _x7 _x14 _x6 _x5)
  have h1 : ¬ p false 3 6 := fun t => c520 h h0 _x1 _x9 _x19 _x21 t
  have h2 : ¬ p false 1 3 := fun t => c550 h _x6 h0 t _x9 _x19 _x21
  exact c1422 h _x2 _x7 _x14 _x15 h2 _x16 _x17 h1
theorem c10410 (_x2 : p false 0 2) (_x36 : p true 2 6) (_x21 : p false 5 6) (_x22 : ¬ p true 0 1) (_x23 : p true 0 2) (_x37 : p true 3 4) (_x40 : ¬ p true 4 5) (_x9 : p false 1 4) (_x39 : p true 3 6) (_x35 : p true 2 5) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : ¬ p false 1 5 := fun t => c442 h h1 _x2 h0 _x9 t _x21
  have h5 : ¬ p false 1 6 := fun t => c444 h h3 _x2 h0 _x9 t _x21
  have h6 : p true 1 5 := Classical.byContradiction (fun t => c10 h h4 t)
  have h7 : p true 1 6 := Classical.byContradiction (fun t => c11 h h5 t)
  have h8 : ¬ p true 1 4 := fun t => c841 h h6 t _x37 _x39 _x36 _x35
  have h9 : ¬ p true 4 6 := fun t => c809 h h6 _x29 _x37 t _x36 _x35
  have h10 : ¬ p true 0 3 := fun t => c333 h t _x23 _x35 h6 h7 _x39
  exact c1044 h _x22 h10 h2 _x27 h8 _x34 _x40 h9
theorem c10411 (_x20 : p false 4 6) (_x18 : ¬ p false 3 6) (_x17 : p false 3 5) (_x2 : ¬ p false 0 2) (_x15 : ¬ p false 2 6) (_x21 : p false 5 6) (_x1 : p false 0 1) (_x16 : ¬ p false 3 4) (_x9 : p false 1 4) (_x7 : ¬ p false 1 2) (_x14 : ¬ p false 2 5) (_x6 : p false 0 6) (_x5 : p false 0 5) : False := by
  have h0 : ¬ p false 1 3 := fun t => c614 h _x6 _x5 _x17 t _x9 _x20
  have h1 : ¬ p false 0 3 := fun t => c524 h t _x1 _x9 _x20 _x21 _x17
  exact c1425 h _x2 _x7 _x14 _x15 h1 h0 _x16 _x18
theorem c10412 (_x21 : p false 5 6) (_x22 : ¬ p true 0 1) (_x23 : p true 0 2) (_x1 : p false 0 1) (_x16 : ¬ p false 3 4) (_x40 : ¬ p true 4 5) (_x9 : p false 1 4) (_x39 : p true 3 6) (_x7 : ¬ p false 1 2) (_x14 : ¬ p false 2 5) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h6 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h6)
  have h8 : ¬ p false 2 6 := fun t => c396 h h7 _x1 _x9 h4 t _x21
  have h9 : p true 2 6 := Classical.byContradiction (fun t => c15 h h8 t)
  have h10 : ¬ p false 0 2 := fun t => c10410 h t h9 _x21 _x22 _x23 h0 _x40 _x9 _x39 h3 _x34 _x27 _x29
  have h11 : p false 3 5 := Classical.byContradiction (fun t => c10409 h h10 t h8 _x21 _x1 _x16 h1 _x9 _x7 _x14 h5 h7)
  have h12 : ¬ p false 3 6 := fun t => c518 h h5 _x1 _x9 h1 h11 t
  have h13 : ¬ p false 4 6 := fun t => c10411 h t h12 h11 h10 h8 _x21 _x1 _x16 _x9 _x7 _x14 h5 h7
  have h14 : p true 4 6 := Classical.byContradiction (fun t => c20 h h13 t)
  have h15 : ¬ p true 0 4 := fun t => c193 h t _x23 h2 _x29 _x39 h14
  have h16 : ¬ p true 1 5 := fun t => c809 h t _x29 h0 h14 h9 h3
  have h17 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h15)
  have h18 : ¬ p false 1 3 := fun t => c586 h h5 h17 _x9 t h11 _x21
  have h19 : p false 0 3 := Classical.byContradiction (fun t => c1425 h h10 _x7 _x14 h8 t h18 _x16 h12)
  have h20 : ¬ p false 1 6 := fun t => c574 h h5 h19 h11 h1 _x9 t
  have h21 : p true 1 6 := Classical.byContradiction (fun t => c11 h h20 t)
  have h22 : ¬ p true 3 5 := fun t => c767 h h21 h2 h3 t h0 h14
  have h23 : ¬ p true 0 3 := fun t => c201 h t _x23 h2 h21 h14 h0
  have h24 : p true 5 6 := Classical.byContradiction (fun t => c1093 h _x22 h23 h15 _x27 h16 h22 _x40 t)
  exact c777 h _x29 h2 h3 h24 h14 h0
theorem c10413 (_x17 : ¬ p false 3 5) (_x18 : ¬ p false 3 6) (_x2 : ¬ p false 0 2) (_x15 : ¬ p false 2 6) (_x10 : p false 1 5) (_x20 : p false 4 6) (_x16 : ¬ p false 3 4) (_x19 : p false 4 5) (_x9 : p false 1 4) (_x7 : ¬ p false 1 2) (_x14 : ¬ p false 2 5) (_x6 : p false 0 6) (_x5 : p false 0 5) : False := by
  have h0 : p false 0 3 := Classical.byContradiction (fun t => c10400 h t _x2 _x17 _x15 _x16 _x19 _x9 _x7 _x14 _x6 _x5)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c1422 h _x2 _x7 _x14 _x15 t _x16 _x17 _x18)
  exact c554 h _x6 h0 h1 _x10 _x19 _x20
theorem c10414 (_x23 : p true 0 2) (_x1 : p false 0 1) (_x16 : ¬ p false 3 4) (_x40 : ¬ p true 4 5) (_x9 : p false 1 4) (_x39 : p true 3 6) (_x7 : ¬ p false 1 2) (_x33 : p true 2 3) (_x14 : ¬ p false 2 5) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h6 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h6)
  have h8 : ¬ p true 0 1 := fun t => c10408 h t _x23 _x1 _x16 _x40 _x9 _x39 _x7 _x33 _x14 _x34 _x27 _x29
  have h9 : ¬ p false 5 6 := fun t => c10412 h t h8 _x23 _x1 _x16 _x40 _x9 _x39 _x7 _x14 _x34 _x27 _x29
  have h10 : p true 5 6 := Classical.byContradiction (fun t => c21 h h9 t)
  have h11 : ¬ p true 1 4 := fun t => c775 h t h2 h3 h10 _x39 h0
  have h12 : ¬ p true 4 6 := fun t => c777 h _x29 h2 h3 h10 t h0
  have h13 : p true 0 3 := Classical.byContradiction (fun t => c1044 h h8 t h6 _x27 h11 _x34 _x40 h12)
  have h14 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h12)
  have h15 : ¬ p true 1 6 := fun t => c337 h h13 _x23 h3 h10 t _x29
  have h16 : ¬ p true 1 5 := fun t => c317 h h13 _x23 h2 t h10 _x39
  have h17 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h15)
  have h18 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h16)
  have h19 : ¬ p false 2 6 := fun t => c418 h h7 _x1 h17 t h4 h1
  have h20 : ¬ p false 0 2 := fun t => c446 h h5 t h4 h1 h18 h17
  have h21 : ¬ p false 3 6 := fun t => c10343 h _x40 _x1 h20 _x9 h10 t _x7 _x33 _x14 _x34 _x27 _x29
  have h22 : p false 3 5 := Classical.byContradiction (fun t => c10413 h t h21 h20 h19 h18 h14 _x16 h1 _x9 _x7 _x14 h5 h7)
  have h23 : ¬ p false 1 3 := fun t => c614 h h5 h7 h22 t _x9 h14
  have h24 : ¬ p false 0 3 := fun t => c574 h h5 t h22 h1 _x9 h17
  exact c1425 h h20 _x7 _x14 h19 h24 h23 _x16 h21
theorem c10415 (_x21 : p false 5 6) (_x23 : ¬ p true 0 2) (_x1 : p false 0 1) (_x37 : p true 3 4) (_x40 : ¬ p true 4 5) (_x9 : p false 1 4) (_x39 : p true 3 6) (_x35 : p true 2 5) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h3 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h5 : ¬ p false 2 6 := fun t => c396 h h4 _x1 _x9 h1 t _x21
  have h6 : ¬ p false 1 5 := fun t => c442 h h2 h0 h1 _x9 t _x21
  have h7 : p true 2 6 := Classical.byContradiction (fun t => c15 h h5 t)
  have h8 : p true 1 5 := Classical.byContradiction (fun t => c10 h h6 t)
  have h9 : ¬ p true 1 4 := fun t => c841 h h8 t _x37 _x39 h7 _x35
  have h10 : ¬ p true 4 6 := fun t => c809 h h8 _x29 _x37 t h7 _x35
  have h11 : p true 0 1 := Classical.byContradiction (fun t => c1049 h t _x23 h3 _x27 h9 _x34 _x40 h10)
  have h12 : p true 0 3 := Classical.byContradiction (fun t => c1039 h _x23 t h3 _x27 h9 _x34 _x40 h10)
  exact c289 h h12 h11 h8 _x35 h7 _x39
theorem c10416 (_x40 : ¬ p true 4 5) (_x9 : p false 1 4) (_x7 : ¬ p false 1 2) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 6 := Classical.byContradiction (fun t => c10365 h t _x7 _x12 _x14 _x34 _x27 _x29)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h4 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h5 : ¬ p false 3 4 := fun t => c10396 h t _x40 _x9 _x7 _x12 _x14 _x34 _x27 _x29
  have h6 : p true 3 4 := Classical.byContradiction (fun t => c16 h h5 t)
  have h7 : p false 0 1 := Classical.byContradiction (fun t => c10406 h t _x40 _x9 _x7 _x12 _x14 _x34 _x27 _x29)
  have h8 : ¬ p true 0 2 := fun t => c10414 h t h7 h5 _x40 _x9 h0 _x7 h2 _x14 _x34 _x27 _x29
  have h9 : ¬ p false 5 6 := fun t => c10415 h t h8 h7 h6 _x40 _x9 h0 h3 _x34 _x27 _x29
  have h10 : p true 5 6 := Classical.byContradiction (fun t => c21 h h9 t)
  have h11 : ¬ p true 1 4 := fun t => c775 h t h1 h3 h10 h0 h6
  have h12 : ¬ p true 4 6 := fun t => c777 h _x29 h1 h3 h10 t h6
  have h13 : ¬ p true 0 1 := fun t => c10394 h t h8 h10 _x40 h0 h1 h2 h3 _x34 _x27 _x29
  exact c1049 h h13 h8 h4 _x27 h11 _x34 _x40 h12
theorem c10417 (_x15 : p false 2 6) (_x42 : ¬ p true 5 6) (_x37 : ¬ p true 3 4) (_x23 : p true 0 2) (_x16 : p false 3 4) (_x25 : ¬ p true 0 4) (_x22 : p true 0 1) (_x40 : p true 4 5) (_x9 : p false 1 4) (_x39 : p true 3 6) (_x33 : p true 2 3) (_x35 : p true 2 5) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x5 : p false 0 5) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h2 : ¬ p false 1 5 := fun t => c492 h h1 _x5 t _x9 h0 _x15
  have h3 : ¬ p false 3 5 := fun t => c736 h h1 _x5 t _x16 h0 _x15
  have h4 : p true 1 5 := Classical.byContradiction (fun t => c10 h h2 t)
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17 h h3 t)
  have h6 : ¬ p true 1 4 := fun t => c57 h _x23 _x22 t _x40 h5 _x33
  have h7 : ¬ p true 2 6 := fun t => c293 h _x23 _x22 h4 h5 _x39 t
  have h8 : ¬ p true 1 6 := fun t => c305 h _x23 _x22 t _x39 h5 _x35
  exact c1860 h _x25 h6 _x34 _x37 _x27 h8 h7 _x42
theorem c10418 (_x17 : ¬ p false 3 5) (_x15 : ¬ p false 2 6) (_x21 : p false 5 6) (_x23 : p true 0 2) (_x16 : p false 3 4) (_x4 : p false 0 4) (_x22 : p true 0 1) (_x9 : p false 1 4) (_x39 : p true 3 6) (_x7 : ¬ p false 1 2) (_x14 : ¬ p false 2 5) (_x13 : p false 2 4) (_x6 : p false 0 6) (_x5 : p false 0 5) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : ¬ p true 1 5 := fun t => c293 h _x23 _x22 t h1 _x39 h0
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h2)
  have h4 : ¬ p false 0 2 := fun t => c442 h _x6 t _x13 _x9 h3 _x21
  have h5 : ¬ p false 0 3 := fun t => c562 h _x6 t _x16 _x9 h3 _x21
  have h6 : ¬ p false 3 6 := fun t => c612 h _x6 _x5 h3 _x9 _x16 t
  have h7 : ¬ p false 1 3 := fun t => c594 h _x6 _x4 _x16 t h3 _x21
  exact c1424 h h4 _x7 _x14 _x15 h5 h7 _x17 h6
theorem c10419 (_x23 : p true 0 2) (_x16 : p false 3 4) (_x1 : ¬ p false 0 1) (_x9 : p false 1 4) (_x7 : ¬ p false 1 2) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c10416 h t _x9 _x7 _x12 _x14 _x34 _x27 _x29)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h4 : ¬ p true 0 4 := fun t => c37 h t h3 _x29 h0 h1 h2
  have h5 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h4)
  have h6 : p true 3 6 := Classical.byContradiction (fun t => c10365 h t _x7 _x12 _x14 _x34 _x27 _x29)
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h8 : ¬ p true 4 6 := fun t => c773 h _x29 h7 h1 h2 t h6
  have h9 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h8)
  have h10 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h11 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h12 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h13 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h12)
  have h14 : ¬ p true 3 4 := fun t => c41 h _x23 h3 _x29 t h2 h1
  have h15 : ¬ p true 5 6 := fun t => c285 h _x23 h3 _x29 h6 t h1
  have h16 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h15)
  have h17 : ¬ p false 2 6 := fun t => c10417 h t h15 h14 _x23 _x16 h4 h3 h2 _x9 h6 h0 h1 _x34 _x27 h13
  have h18 : p true 2 6 := Classical.byContradiction (fun t => c15 h h17 t)
  have h19 : p false 3 5 := Classical.byContradiction (fun t => c10418 h t h17 h16 _x23 _x16 h5 h3 _x9 h6 _x7 _x14 h10 h11 h13)
  have h20 : ¬ p false 0 2 := fun t => c634 h h11 t h10 _x16 h19 h16
  have h21 : ¬ p false 1 6 := fun t => c616 h h11 h13 h19 _x16 _x9 t
  have h22 : ¬ p false 1 3 := fun t => c614 h h11 h13 h19 t _x9 h9
  have h23 : p true 1 6 := Classical.byContradiction (fun t => c11 h h21 t)
  have h24 : p false 1 5 := Classical.byContradiction (fun t => c1174 h _x1 h22 t h21 h20 _x12 _x14 h17)
  have h25 : ¬ p true 0 3 := fun t => c10371 h t h23 h18 _x23 h3 h6 h7 h0 h1 _x34 _x29
  have h26 : ¬ p false 0 3 := fun t => c562 h h11 t _x16 _x9 h24 h16
  exact c3 h h26 h25
theorem c10420 (_x21 : p false 5 6) (_x23 : ¬ p true 0 2) (_x16 : p false 3 4) (_x1 : ¬ p false 0 1) (_x41 : ¬ p true 4 6) (_x40 : p true 4 5) (_x9 : p false 1 4) (_x39 : p true 3 6) (_x7 : ¬ p false 1 2) (_x12 : ¬ p false 2 3) (_x35 : p true 2 5) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x26 : ¬ p true 0 5) : False := by
  have h0 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h7 : ¬ p false 3 6 := fun t => c636 h h6 h0 h4 _x16 t _x21
  have h8 : ¬ p false 3 5 := fun t => c634 h h5 h0 h4 _x16 t _x21
  have h9 : ¬ p false 1 5 := fun t => c442 h h5 h0 h4 _x9 t _x21
  have h10 : ¬ p false 1 6 := fun t => c444 h h6 h0 h4 _x9 t _x21
  have h11 : p false 0 3 := Classical.byContradiction (fun t => c1224 h _x1 _x7 h9 h10 t _x12 h8 h7)
  have h12 : p true 3 5 := Classical.byContradiction (fun t => c17 h h8 t)
  have h13 : p true 1 6 := Classical.byContradiction (fun t => c11 h h10 t)
  have h14 : ¬ p false 2 6 := fun t => c684 h h6 h11 _x16 h4 t _x21
  have h15 : ¬ p true 3 4 := fun t => c771 h h13 h2 _x35 _x40 t _x39
  have h16 : ¬ p true 1 4 := fun t => c843 h h13 t _x40 _x35 h3 _x39
  have h17 : p true 2 6 := Classical.byContradiction (fun t => c15 h h14 t)
  have h18 : p true 0 3 := Classical.byContradiction (fun t => c1040 h _x23 t _x26 _x27 h16 _x34 h15 _x41)
  exact c301 h h18 h1 h13 h17 _x35 h12
theorem c10421 (_x16 : p false 3 4) (_x1 : ¬ p false 0 1) (_x9 : p false 1 4) (_x7 : ¬ p false 1 2) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p true 3 6 := Classical.byContradiction (fun t => c10365 h t _x7 _x12 _x14 _x34 _x27 _x29)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h4 : p true 4 5 := Classical.byContradiction (fun t => c10416 h t _x9 _x7 _x12 _x14 _x34 _x27 _x29)
  have h5 : ¬ p true 4 6 := fun t => c773 h _x29 h2 h3 h4 t h1
  have h6 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h7 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h8 : ¬ p true 0 2 := fun t => c10419 h t _x16 _x1 _x9 _x7 _x12 _x14 _x34 _x27 _x29
  have h9 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h8)
  have h10 : ¬ p false 5 6 := fun t => c10420 h t h8 _x16 _x1 h5 h4 _x9 h1 _x7 _x12 h3 _x34 _x27 h7
  have h11 : p true 5 6 := Classical.byContradiction (fun t => c21 h h10 t)
  have h12 : ¬ p true 1 4 := fun t => c753 h t h2 h6 h1 h11 h4
  have h13 : ¬ p true 0 3 := fun t => c269 h t h0 h2 h3 h11 h1
  have h14 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h13)
  have h15 : p true 3 4 := Classical.byContradiction (fun t => c1040 h h8 h13 h7 _x27 h12 _x34 t h5)
  have h16 : ¬ p true 1 6 := fun t => c771 h t h2 h3 h4 h15 h1
  have h17 : ¬ p true 2 6 := fun t => c789 h _x29 h2 t h11 h4 h15
  have h18 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h16)
  have h19 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h17)
  exact c220 h h14 h9 h19 h18 _x9 _x16
theorem c10422 (_x1 : ¬ p false 0 1) (_x9 : p false 1 4) (_x7 : ¬ p false 1 2) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 6 := Classical.byContradiction (fun t => c10365 h t _x7 _x12 _x14 _x34 _x27 _x29)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c10416 h t _x9 _x7 _x12 _x14 _x34 _x27 _x29)
  have h4 : ¬ p true 4 6 := fun t => c773 h _x29 h1 h2 h3 t h0
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h4)
  have h6 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h7 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h7)
  have h9 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h10 : ¬ p false 3 4 := fun t => c10421 h t _x1 _x9 _x7 _x12 _x14 _x34 _x27 _x29
  have h11 : p true 3 4 := Classical.byContradiction (fun t => c16 h h10 t)
  have h12 : ¬ p true 1 6 := fun t => c771 h t h1 h2 h3 h11 h0
  have h13 : ¬ p true 0 2 := fun t => c41 h t h9 _x29 h11 h3 h2
  have h14 : ¬ p true 0 3 := fun t => c33 h t h9 h1 h2 h3 h11
  have h15 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h12)
  have h16 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h13)
  have h17 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h14)
  have h18 : ¬ p false 5 6 := fun t => c444 h h8 h16 h6 _x9 h15 t
  have h19 : ¬ p false 1 3 := fun t => c216 h h17 h16 h6 h5 h15 t
  have h20 : ¬ p false 1 5 := fun t => c448 h h8 h16 h6 h5 h15 t
  have h21 : ¬ p false 3 6 := fun t => c212 h h17 h16 h6 _x9 h15 t
  have h22 : p true 5 6 := Classical.byContradiction (fun t => c21 h h18 t)
  have h23 : p false 4 5 := Classical.byContradiction (fun t => c1662 h h19 _x12 h10 h21 h20 _x14 t h18)
  have h24 : ¬ p true 2 6 := fun t => c789 h _x29 h1 t h22 h3 h11
  have h25 : ¬ p false 2 6 := fun t => c458 h h8 h16 t h15 _x9 h23
  exact c15 h h25 h24
theorem c10423 (_x22 : p true 0 1) (_x23 : p true 0 2) (_x16 : p false 3 4) (_x1 : p false 0 1) (_x40 : p true 4 5) (_x9 : p false 1 4) (_x39 : p true 3 6) (_x7 : ¬ p false 1 2) (_x33 : p true 2 3) (_x14 : ¬ p false 2 5) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h3 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h5 : ¬ p true 0 4 := fun t => c37 h t _x22 _x29 _x33 h0 _x40
  have h6 : ¬ p true 3 4 := fun t => c41 h _x23 _x22 _x29 t _x40 h0
  have h7 : ¬ p true 5 6 := fun t => c285 h _x23 _x22 _x29 _x39 t h0
  have h8 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h5)
  have h9 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h7)
  have h10 : ¬ p false 2 6 := fun t => c10417 h t h7 h6 _x23 _x16 h5 _x22 _x40 _x9 _x39 _x33 h0 _x34 _x27 h4
  have h11 : ¬ p false 3 5 := fun t => c514 h h2 _x1 _x9 _x16 t h9
  exact c10418 h h11 h10 h9 _x23 _x16 h8 _x22 _x9 _x39 _x7 _x14 h1 h2 h4
theorem c10424 (_x10 : p false 1 5) (_x8 : ¬ p false 1 3) (_x15 : ¬ p false 2 6) (_x18 : ¬ p false 3 6) (_x17 : ¬ p false 3 5) (_x21 : p false 5 6) (_x16 : p false 3 4) (_x9 : p false 1 4) (_x7 : ¬ p false 1 2) (_x14 : ¬ p false 2 5) (_x13 : p false 2 4) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p false 0 2 := fun t => c442 h _x6 t _x13 _x9 _x10 _x21
  have h1 : ¬ p false 0 3 := fun t => c562 h _x6 t _x16 _x9 _x10 _x21
  exact c1424 h h0 _x7 _x14 _x15 h1 _x8 _x17 _x18
theorem c10425 (_x11 : p false 1 6) (_x8 : ¬ p false 1 3) (_x15 : ¬ p false 2 6) (_x18 : ¬ p false 3 6) (_x17 : ¬ p false 3 5) (_x21 : p false 5 6) (_x16 : p false 3 4) (_x9 : p false 1 4) (_x7 : ¬ p false 1 2) (_x14 : ¬ p false 2 5) (_x13 : p false 2 4) (_x5 : p false 0 5) : False := by
  have h0 : ¬ p false 0 2 := fun t => c444 h _x5 t _x13 _x9 _x11 _x21
  have h1 : ¬ p false 0 3 := fun t => c564 h _x5 t _x16 _x9 _x11 _x21
  exact c1424 h h0 _x7 _x14 _x15 h1 _x8 _x17 _x18
theorem c10426 (_x21 : p false 5 6) (_x22 : ¬ p true 0 1) (_x23 : p true 0 2) (_x16 : p false 3 4) (_x1 : p false 0 1) (_x40 : p true 4 5) (_x9 : p false 1 4) (_x39 : p true 3 6) (_x7 : ¬ p false 1 2) (_x14 : ¬ p false 2 5) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : ¬ p true 4 6 := fun t => c773 h _x29 h0 h1 _x40 t _x39
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h2)
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h6 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h6)
  have h8 : ¬ p false 3 5 := fun t => c514 h h5 _x1 _x9 _x16 t _x21
  have h9 : ¬ p false 3 6 := fun t => c516 h h7 _x1 _x9 _x16 t _x21
  have h10 : ¬ p false 2 6 := fun t => c396 h h7 _x1 _x9 h4 t _x21
  have h11 : ¬ p false 1 3 := fun t => c504 h h7 _x1 t _x16 h3 _x21
  have h12 : p true 3 5 := Classical.byContradiction (fun t => c17 h h8 t)
  have h13 : p true 2 6 := Classical.byContradiction (fun t => c15 h h10 t)
  have h14 : ¬ p true 1 4 := fun t => c821 h t _x29 _x39 h13 h1 _x40
  have h15 : ¬ p false 1 5 := fun t => c10424 h t h11 h10 h9 h8 _x21 _x16 _x9 _x7 _x14 h4 h5
  have h16 : p true 1 5 := Classical.byContradiction (fun t => c10 h h15 t)
  have h17 : ¬ p false 1 6 := fun t => c10425 h t h11 h10 h9 h8 _x21 _x16 _x9 _x7 _x14 h4 h7
  have h18 : ¬ p true 3 4 := fun t => c779 h h16 h0 h13 _x39 t _x40
  have h19 : p true 1 6 := Classical.byContradiction (fun t => c11 h h17 t)
  have h20 : p true 0 3 := Classical.byContradiction (fun t => c1045 h _x22 t h6 _x27 h14 _x34 h18 h2)
  exact c341 h h20 _x23 h13 h19 h16 h12
theorem c10427 (_x15 : p false 2 6) (_x30 : ¬ p true 1 4) (_x42 : p true 5 6) (_x22 : ¬ p true 0 1) (_x23 : p true 0 2) (_x16 : p false 3 4) (_x1 : p false 0 1) (_x41 : ¬ p true 4 6) (_x40 : p true 4 5) (_x9 : p false 1 4) (_x39 : p true 3 6) (_x28 : p true 1 2) (_x35 : p true 2 5) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x26 : ¬ p true 0 5) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h3 : ¬ p false 1 5 := fun t => c492 h h1 h2 t _x9 h0 _x15
  have h4 : p true 1 5 := Classical.byContradiction (fun t => c10 h h3 t)
  have h5 : ¬ p true 0 3 := fun t => c317 h t _x23 _x28 h4 _x42 _x39
  have h6 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h5)
  have h7 : p true 3 4 := Classical.byContradiction (fun t => c1045 h _x22 h5 _x26 _x27 _x30 _x34 t _x41)
  have h8 : ¬ p false 1 6 := fun t => c180 h h6 _x1 t _x15 h0 _x16
  have h9 : ¬ p true 1 6 := fun t => c771 h t _x28 _x35 _x40 h7 _x39
  exact c11 h h8 h9
theorem c10428 (_x23 : p true 0 2) (_x16 : p false 3 4) (_x1 : p false 0 1) (_x40 : p true 4 5) (_x9 : p false 1 4) (_x39 : p true 3 6) (_x7 : ¬ p false 1 2) (_x33 : p true 2 3) (_x14 : ¬ p false 2 5) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : ¬ p true 4 6 := fun t => c773 h _x29 h0 h1 _x40 t _x39
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h2)
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h6 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h6)
  have h8 : ¬ p true 0 1 := fun t => c10423 h t _x23 _x16 _x1 _x40 _x9 _x39 _x7 _x33 _x14 _x34 _x27 _x29
  have h9 : ¬ p false 5 6 := fun t => c10426 h t h8 _x23 _x16 _x1 _x40 _x9 _x39 _x7 _x14 _x34 _x27 _x29
  have h10 : p true 5 6 := Classical.byContradiction (fun t => c21 h h9 t)
  have h11 : ¬ p true 1 4 := fun t => c753 h t h0 _x33 _x39 h10 _x40
  have h12 : ¬ p false 2 6 := fun t => c10427 h t h11 h10 h8 _x23 _x16 _x1 h2 _x40 _x9 _x39 h0 h1 _x34 _x27 h6
  have h13 : p true 2 6 := Classical.byContradiction (fun t => c15 h h12 t)
  have h14 : ¬ p true 3 4 := fun t => c789 h _x29 h0 h13 h10 _x40 t
  have h15 : p true 0 3 := Classical.byContradiction (fun t => c1045 h h8 t h6 _x27 h11 _x34 h14 h2)
  have h16 : ¬ p true 1 5 := fun t => c317 h h15 _x23 h0 t h10 _x39
  have h17 : ¬ p true 1 6 := fun t => c337 h h15 _x23 h1 h10 t _x29
  have h18 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h16)
  have h19 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h17)
  have h20 : ¬ p false 3 6 := fun t => c612 h h5 h7 h18 _x9 _x16 t
  have h21 : ¬ p false 3 5 := fun t => c526 h h5 _x1 h18 t _x16 h3
  have h22 : ¬ p false 1 3 := fun t => c610 h h5 h7 h18 t _x16 h3
  have h23 : ¬ p false 0 2 := fun t => c448 h h7 t h4 h3 h19 h18
  have h24 : ¬ p false 0 3 := fun t => c568 h h7 t _x16 h3 h19 h18
  exact c1424 h h23 _x7 _x14 h12 h24 h22 h21 h20
theorem c10429 (_x21 : p false 5 6) (_x23 : ¬ p true 0 2) (_x1 : p false 0 1) (_x40 : p true 4 5) (_x9 : p false 1 4) (_x39 : p true 3 6) (_x28 : p true 1 2) (_x33 : p true 2 3) (_x35 : p true 2 5) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h1 : ¬ p true 4 6 := fun t => c773 h _x29 _x28 _x35 _x40 t _x39
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h4 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h4)
  have h6 : ¬ p false 2 6 := fun t => c396 h h5 _x1 _x9 h2 t _x21
  have h7 : ¬ p false 1 5 := fun t => c442 h h3 h0 h2 _x9 t _x21
  have h8 : ¬ p false 1 6 := fun t => c444 h h5 h0 h2 _x9 t _x21
  have h9 : p true 2 6 := Classical.byContradiction (fun t => c15 h h6 t)
  have h10 : p true 1 5 := Classical.byContradiction (fun t => c10 h h7 t)
  have h11 : p true 1 6 := Classical.byContradiction (fun t => c11 h h8 t)
  have h12 : ¬ p true 1 4 := fun t => c821 h t _x29 _x39 h9 _x35 _x40
  have h13 : ¬ p true 3 4 := fun t => c779 h h10 _x28 h9 _x39 t _x40
  have h14 : p true 0 1 := Classical.byContradiction (fun t => c3480 h _x23 t h10 h12 h1 _x33 h13 h11 _x29 _x34 h9 _x35)
  have h15 : p true 0 3 := Classical.byContradiction (fun t => c1040 h _x23 t h4 _x27 h12 _x34 h13 h1)
  exact c289 h h15 h14 h10 _x35 h9 _x39
theorem c10430 (_x22 : p true 0 1) (_x42 : p true 5 6) (_x2 : p false 0 2) (_x1 : p false 0 1) (_x40 : p true 4 5) (_x39 : p true 3 6) (_x28 : p true 1 2) (_x33 : p true 2 3) (_x35 : p true 2 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 4 := fun t => c37 h t _x22 _x29 _x33 _x35 _x40
  have h1 : ¬ p true 0 3 := fun t => c269 h t _x22 _x28 _x35 _x42 _x39
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h0)
  have h3 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h1)
  exact c4881 h h2 h3 _x1 _x2
theorem c10431 (_x15 : p false 2 6) (_x11 : p false 1 6) (_x21 : ¬ p false 5 6) (_x2 : p false 0 2) (_x16 : p false 3 4) (_x1 : p false 0 1) (_x9 : p false 1 4) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x13 : p false 2 4) (_x6 : p false 0 6) (_x5 : p false 0 5) : False := by
  have h0 : ¬ p false 1 5 := fun t => c492 h _x6 _x5 t _x9 _x13 _x15
  have h1 : ¬ p false 1 3 := fun t => c158 h _x6 _x1 t _x16 _x13 _x15
  have h2 : ¬ p false 3 6 := fun t => c172 h _x2 _x1 _x9 _x16 t _x15
  have h3 : ¬ p false 4 5 := fun t => c418 h _x5 _x1 _x11 _x15 _x13 t
  have h4 : ¬ p false 0 3 := fun t => c220 h t _x2 _x15 _x11 _x9 _x16
  exact c1677 h h4 h1 _x12 h2 h0 _x14 h3 _x21
theorem c10432 (_x16 : p false 3 4) (_x9 : p false 1 4) (_x7 : ¬ p false 1 2) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c10422 h t _x9 _x7 _x12 _x14 _x34 _x27 _x29)
  have h1 : p true 3 6 := Classical.byContradiction (fun t => c10365 h t _x7 _x12 _x14 _x34 _x27 _x29)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h4 : p true 4 5 := Classical.byContradiction (fun t => c10416 h t _x9 _x7 _x12 _x14 _x34 _x27 _x29)
  have h5 : ¬ p true 4 6 := fun t => c773 h _x29 h2 h3 h4 t h1
  have h6 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h7 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h9 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h10 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h9)
  have h11 : ¬ p true 0 2 := fun t => c10428 h t _x16 h0 h4 _x9 h1 _x7 h6 _x14 _x34 _x27 _x29
  have h12 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h11)
  have h13 : ¬ p false 5 6 := fun t => c10429 h t h11 h0 h4 _x9 h1 h2 h6 h3 _x34 _x27 _x29
  have h14 : p true 5 6 := Classical.byContradiction (fun t => c21 h h13 t)
  have h15 : ¬ p true 1 4 := fun t => c753 h t h2 h6 h1 h14 h4
  have h16 : ¬ p true 0 1 := fun t => c10430 h t h14 h12 h0 h4 h1 h2 h6 h3 _x29
  have h17 : p true 3 4 := Classical.byContradiction (fun t => c1050 h h16 h11 h9 _x27 h15 _x34 t h5)
  have h18 : ¬ p true 1 6 := fun t => c771 h t h2 h3 h4 h17 h1
  have h19 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h18)
  have h20 : ¬ p false 2 6 := fun t => c10431 h t h19 h13 h12 _x16 h0 _x9 _x12 _x14 h7 h8 h10
  have h21 : ¬ p true 2 6 := fun t => c789 h _x29 h2 t h14 h4 h17
  exact c15 h h20 h21
theorem c10433 (_x3 : ¬ p false 0 3) (_x2 : ¬ p false 0 2) (_x15 : ¬ p false 2 6) (_x21 : p false 5 6) (_x16 : ¬ p false 3 4) (_x1 : p false 0 1) (_x20 : p false 4 6) (_x9 : p false 1 4) (_x7 : ¬ p false 1 2) (_x14 : ¬ p false 2 5) (_x6 : p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h0)
  have h2 : ¬ p false 3 6 := fun t => c10299 h _x3 _x2 _x15 _x1 _x9 _x21 t _x7 _x14 _x6 _x29
  have h3 : ¬ p false 3 5 := fun t => c10411 h _x20 h2 t _x2 _x15 _x21 _x1 _x16 _x9 _x7 _x14 _x6 h1
  exact c1423 h _x2 _x7 _x14 _x15 _x3 _x16 h3 h2
theorem c10434 (_x21 : p false 5 6) (_x16 : ¬ p false 3 4) (_x1 : p false 0 1) (_x40 : p true 4 5) (_x9 : p false 1 4) (_x39 : p true 3 6) (_x7 : ¬ p false 1 2) (_x14 : ¬ p false 2 5) (_x13 : p false 2 4) (_x6 : p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h3 : ¬ p true 1 6 := fun t => c771 h t h1 h0 _x40 h2 _x39
  have h4 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h3)
  have h5 : ¬ p true 4 6 := fun t => c773 h _x29 h1 h0 _x40 t _x39
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h5)
  have h7 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h7)
  have h9 : ¬ p false 2 6 := fun t => c396 h h8 _x1 _x9 _x13 t _x21
  have h10 : ¬ p false 0 2 := fun t => c444 h h8 t _x13 _x9 h4 _x21
  have h11 : p true 2 6 := Classical.byContradiction (fun t => c15 h h9 t)
  have h12 : ¬ p true 1 5 := fun t => c779 h t h1 h11 _x39 h2 _x40
  have h13 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h12)
  have h14 : p false 0 3 := Classical.byContradiction (fun t => c10433 h t h10 h9 _x21 _x16 _x1 h6 _x9 _x7 _x14 _x6 _x29)
  have h15 : ¬ p false 3 5 := fun t => c524 h h14 _x1 _x9 h6 _x21 t
  have h16 : ¬ p false 1 3 := fun t => c552 h h8 h14 t _x9 h6 _x21
  have h17 : ¬ p false 3 6 := fun t => c582 h h8 h14 t h6 _x9 h13
  exact c1422 h h10 _x7 _x14 h9 h16 _x16 h15 h17
theorem c10435 (_x23 : p true 0 2) (_x19 : ¬ p false 4 5) (_x10 : ¬ p false 1 5) (_x15 : p false 2 6) (_x21 : ¬ p false 5 6) (_x16 : ¬ p false 3 4) (_x1 : p false 0 1) (_x40 : p true 4 5) (_x9 : p false 1 4) (_x39 : p true 3 6) (_x28 : p true 1 2) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x13 : p false 2 4) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h1 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h4 : ¬ p true 1 6 := fun t => c771 h t _x28 h2 _x40 h3 _x39
  have h5 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h4)
  have h6 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h7 : ¬ p true 0 4 := fun t => c633 h t _x23 h6 _x39 h1 _x40
  have h8 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h7)
  have h9 : ¬ p true 0 3 := fun t => c317 h t _x23 _x28 h0 h1 _x39
  have h10 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h9)
  have h11 : ¬ p false 3 6 := fun t => c168 h h10 _x1 _x9 _x13 _x15 t
  have h12 : ¬ p false 1 3 := fun t => c232 h h8 h10 t h5 _x15 _x13
  exact c1662 h h12 _x12 _x16 h11 _x10 _x14 _x19 _x21
theorem c10436 (_x3 : ¬ p false 0 3) (_x2 : p false 0 2) (_x19 : ¬ p false 4 5) (_x10 : ¬ p false 1 5) (_x21 : ¬ p false 5 6) (_x16 : ¬ p false 3 4) (_x9 : p false 1 4) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x13 : p false 2 4) (_x6 : p false 0 6) : False := by
  have h0 : p false 3 6 := Classical.byContradiction (fun t => c1667 h _x3 _x12 _x16 t _x10 _x14 _x19 _x21)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c1682 h _x3 t _x12 _x16 _x10 _x14 _x19 _x21)
  exact c210 h _x6 _x2 _x13 _x9 h1 h0
theorem c10437 (_x9 : p false 1 4) (_x7 : ¬ p false 1 2) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 6 := Classical.byContradiction (fun t => c10365 h t _x7 _x12 _x14 _x34 _x27 _x29)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h5 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h5)
  have h7 : p true 4 5 := Classical.byContradiction (fun t => c10416 h t _x9 _x7 _x12 _x14 _x34 _x27 _x29)
  have h8 : ¬ p true 4 6 := fun t => c773 h _x29 h1 h2 h7 t h0
  have h9 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h8)
  have h10 : p false 0 1 := Classical.byContradiction (fun t => c10422 h t _x9 _x7 _x12 _x14 _x34 _x27 _x29)
  have h11 : ¬ p false 3 4 := fun t => c10432 h t _x9 _x7 _x12 _x14 _x34 _x27 _x29
  have h12 : p true 3 4 := Classical.byContradiction (fun t => c16 h h11 t)
  have h13 : ¬ p true 1 6 := fun t => c771 h t h1 h2 h7 h12 h0
  have h14 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h13)
  have h15 : ¬ p false 5 6 := fun t => c10434 h t h11 h10 h7 _x9 h0 _x7 _x14 h3 h4 _x29
  have h16 : p true 5 6 := Classical.byContradiction (fun t => c21 h h15 t)
  have h17 : ¬ p true 2 6 := fun t => c789 h _x29 h1 t h16 h7 h12
  have h18 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h17)
  have h19 : ¬ p false 1 5 := fun t => c492 h h4 h6 t _x9 h3 h18
  have h20 : ¬ p false 4 5 := fun t => c418 h h6 h10 h14 h18 h3 t
  have h21 : ¬ p true 0 2 := fun t => c10435 h t h20 h19 h18 h15 h11 h10 h7 _x9 h0 h1 _x12 _x14 h3
  have h22 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h21)
  have h23 : p false 0 3 := Classical.byContradiction (fun t => c10436 h t h22 h20 h19 h15 h11 _x9 _x12 _x14 h3 h4)
  have h24 : ¬ p false 3 6 := fun t => c168 h h23 h10 _x9 h3 h18 t
  have h25 : ¬ p false 1 3 := fun t => c216 h h23 h22 h3 h9 h14 t
  exact c1662 h h25 _x12 h11 h24 h19 _x14 h20 h15
theorem c10438 (_x21 : p false 5 6) (_x16 : p false 3 4) (_x1 : ¬ p false 0 1) (_x9 : ¬ p false 1 4) (_x39 : p true 3 6) (_x28 : p true 1 2) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x34 : ¬ p true 2 4) (_x6 : p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h3 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h5 : p false 3 5 := Classical.byContradiction (fun t => c7932 h _x28 _x29 _x9 t)
  have h6 : ¬ p false 2 6 := fun t => c736 h _x6 h4 h5 _x16 h2 t
  have h7 : p true 2 6 := Classical.byContradiction (fun t => c15 h h6 t)
  have h8 : ¬ p true 4 5 := fun t => c821 h h0 _x29 _x39 h7 h1 t
  have h9 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h8)
  have h10 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h11 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h12 : ¬ p false 0 2 := fun t => c634 h _x6 t h2 _x16 h5 _x21
  have h13 : ¬ p false 0 3 := fun t => c10320 h _x16 h6 h9 t h12 _x1 _x9 _x21 _x12 _x14 _x6 _x29
  have h14 : p true 0 2 := Classical.byContradiction (fun t => c2 h h12 t)
  have h15 : p true 0 3 := Classical.byContradiction (fun t => c3 h h13 t)
  have h16 : ¬ p true 0 4 := fun t => c223 h t h14 h7 _x39 _x29 h0
  have h17 : ¬ p true 1 5 := fun t => c289 h h15 h10 t h1 h7 _x39
  have h18 : ¬ p true 1 6 := fun t => c10371 h h15 t h7 h14 h10 _x39 _x28 h11 h1 _x34 _x29
  have h19 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h16)
  have h20 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h17)
  have h21 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h18)
  exact c598 h _x6 h19 _x16 h5 h20 h21
theorem c10439 (_x16 : p false 3 4) (_x1 : ¬ p false 0 1) (_x7 : ¬ p false 1 2) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : ¬ p false 1 4 := fun t => c10437 h t _x7 _x12 _x14 _x34 _x27 _x29
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c7932 h h1 _x29 h2 t)
  have h4 : p true 1 4 := Classical.byContradiction (fun t => c9 h h2 t)
  have h5 : p true 3 6 := Classical.byContradiction (fun t => c10365 h t _x7 _x12 _x14 _x34 _x27 _x29)
  have h6 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h7 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h8 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h9 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h10 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h11 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h10)
  have h12 : ¬ p false 2 6 := fun t => c736 h h9 h11 h3 _x16 h8 t
  have h13 : p true 2 6 := Classical.byContradiction (fun t => c15 h h12 t)
  have h14 : ¬ p true 4 5 := fun t => c821 h h4 _x29 h5 h13 h7 t
  have h15 : ¬ p false 5 6 := fun t => c10438 h t _x16 _x1 h2 h5 h1 _x12 _x14 _x34 h9 _x29
  have h16 : p true 5 6 := Classical.byContradiction (fun t => c21 h h15 t)
  have h17 : ¬ p true 0 2 := fun t => c285 h t h0 _x29 h5 h16 h7
  exact c10394 h h0 h17 h16 h14 h5 h1 h6 h7 _x34 _x27 _x29
theorem c10440 (_x23 : p true 0 2) (_x40 : ¬ p true 4 5) (_x15 : p false 2 6) (_x16 : ¬ p false 3 4) (_x1 : ¬ p false 0 1) (_x17 : p false 3 5) (_x9 : ¬ p false 1 4) (_x39 : p true 3 6) (_x7 : ¬ p false 1 2) (_x12 : ¬ p false 2 3) (_x35 : p true 2 5) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x26 : ¬ p true 0 5) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h2 : ¬ p false 0 3 := fun t => c694 h h0 t _x17 h1 _x13 _x15
  have h3 : p true 0 3 := Classical.byContradiction (fun t => c3 h h2 t)
  have h4 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h7 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h9 : ¬ p true 4 6 := fun t => c177 h _x23 h5 h6 t _x39 h7
  have h10 : ¬ p true 2 6 := fun t => c173 h _x23 h5 h6 h4 _x39 t
  have h11 : ¬ p true 3 5 := fun t => c53 h _x23 h5 h6 h4 t _x35
  have h12 : ¬ p true 1 5 := fun t => c101 h h3 _x23 _x35 t h6 h4
  have h13 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h12)
  have h14 : p true 1 6 := Classical.byContradiction (fun t => c1900 h _x26 h12 h11 _x40 _x27 t h10 h9)
  have h15 : ¬ p true 0 4 := fun t => c209 h t _x23 h7 _x39 h14 h6
  have h16 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h15)
  have h17 : ¬ p false 3 6 := fun t => c712 h h8 h16 _x13 _x15 t _x17
  have h18 : ¬ p false 1 6 := fun t => c480 h h8 h16 _x13 _x15 t h13
  exact c1230 h _x1 _x7 _x9 h18 h2 _x12 _x16 h17
theorem c10441 (_x40 : ¬ p true 4 5) (_x15 : p false 2 6) (_x16 : ¬ p false 3 4) (_x1 : ¬ p false 0 1) (_x17 : p false 3 5) (_x9 : ¬ p false 1 4) (_x39 : p true 3 6) (_x7 : ¬ p false 1 2) (_x12 : ¬ p false 2 3) (_x35 : p true 2 5) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x26 : ¬ p true 0 5) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h2 : ¬ p false 0 3 := fun t => c694 h h0 t _x17 h1 _x13 _x15
  have h3 : ¬ p true 0 2 := fun t => c10440 h t _x40 _x15 _x16 _x1 _x17 _x9 _x39 _x7 _x12 _x35 _x13 _x27 _x26
  have h4 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h3)
  have h5 : ¬ p false 3 6 := fun t => c638 h h0 h4 _x13 h1 _x17 t
  have h6 : p false 1 5 := Classical.byContradiction (fun t => c1235 h _x1 _x7 _x9 t h2 _x12 _x16 h5)
  have h7 : p false 1 6 := Classical.byContradiction (fun t => c1230 h _x1 _x7 _x9 t h2 _x12 _x16 h5)
  exact c446 h h0 h4 _x13 h1 h6 h7
theorem c10442 (_x40 : p true 4 5) (_x37 : p true 3 4) (_x22 : p true 0 1) (_x30 : p true 1 4) (_x39 : p true 3 6) (_x28 : p true 1 2) (_x33 : p true 2 3) (_x35 : p true 2 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 5 6 := fun t => c775 h _x30 _x28 _x35 t _x39 _x37
  have h1 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h2 : ¬ p true 4 6 := fun t => c773 h _x29 _x28 _x35 _x40 t _x39
  have h3 : ¬ p true 2 6 := fun t => c821 h _x30 _x29 _x39 t _x35 _x40
  have h4 : ¬ p true 1 6 := fun t => c843 h t _x30 _x40 _x35 _x33 _x39
  have h5 : ¬ p true 0 4 := fun t => c37 h t _x22 _x29 _x33 _x35 _x40
  have h6 : ¬ p true 0 3 := fun t => c55 h t _x22 _x30 _x40 _x35 _x33
  have h7 : ¬ p true 0 2 := fun t => c41 h t _x22 _x29 _x37 _x40 _x35
  exact c1139 h h7 h6 h5 h1 h4 h3 h2 h0
theorem c10443 (_x1 : ¬ p false 0 1) (_x7 : ¬ p false 1 2) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : ¬ p false 1 4 := fun t => c10437 h t _x7 _x12 _x14 _x34 _x27 _x29
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c7932 h h0 _x29 h1 t)
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c9 h h1 t)
  have h4 : p true 3 6 := Classical.byContradiction (fun t => c10365 h t _x7 _x12 _x14 _x34 _x27 _x29)
  have h5 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h6 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h7 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h9 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h10 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h11 : ¬ p false 3 4 := fun t => c10439 h t _x1 _x7 _x12 _x14 _x34 _x27 _x29
  have h12 : p true 3 4 := Classical.byContradiction (fun t => c16 h h11 t)
  have h13 : ¬ p true 5 6 := fun t => c775 h h3 h0 h6 t h4 h12
  have h14 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h13)
  have h15 : ¬ p true 4 5 := fun t => c10442 h t h12 h10 h3 h4 h0 h5 h6 _x29
  have h16 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h15)
  have h17 : ¬ p false 2 6 := fun t => c10441 h h15 t h11 _x1 h2 h1 h4 _x7 _x12 h6 h7 _x27 h9
  have h18 : p true 2 6 := Classical.byContradiction (fun t => c15 h h17 t)
  have h19 : ¬ p true 0 2 := fun t => c173 h t h10 h3 h12 h4 h18
  have h20 : ¬ p true 1 5 := fun t => c841 h t h3 h12 h4 h18 h6
  have h21 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h19)
  have h22 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h20)
  have h23 : ¬ p false 3 6 := fun t => c638 h h8 h21 h7 h16 h2 t
  have h24 : ¬ p false 1 6 := fun t => c446 h h8 h21 h7 h16 h22 t
  have h25 : p true 1 6 := Classical.byContradiction (fun t => c11 h h24 t)
  have h26 : p false 0 3 := Classical.byContradiction (fun t => c1230 h _x1 _x7 h1 h24 t _x12 h11 h23)
  have h27 : ¬ p true 3 5 := fun t => c839 h h25 h3 h12 t h6 h18
  have h28 : ¬ p false 4 6 := fun t => c644 h h26 h21 h7 t h14 h2
  have h29 : ¬ p true 4 6 := fun t => c4035 h h5 h3 _x29 h12 h4 h27 h0 h18 h25 t h13
  exact c20 h h28 h29
theorem c10444 (_x21 : p false 5 6) (_x4 : p false 0 4) (_x23 : p true 0 2) (_x19 : p false 4 5) (_x16 : p false 3 4) (_x1 : p false 0 1) (_x9 : ¬ p false 1 4) (_x7 : ¬ p false 1 2) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x13 : p false 2 4) (_x6 : p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h0)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c7932 h h2 _x29 _x9 t)
  have h4 : ¬ p false 2 6 := fun t => c736 h _x6 h1 h3 _x16 _x13 t
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c15 h h4 t)
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h7 : ¬ p false 0 2 := fun t => c634 h _x6 t _x13 _x16 h3 _x21
  have h8 : ¬ p false 1 3 := fun t => c502 h _x6 _x1 t _x16 _x19 _x21
  have h9 : ¬ p false 3 6 := fun t => c10328 h _x16 _x19 h7 _x1 h3 _x9 _x21 t _x12 _x14 _x13 _x6 h1
  have h10 : ¬ p false 1 6 := fun t => c546 h _x4 _x1 t _x21 h3 _x16
  have h11 : p false 1 5 := Classical.byContradiction (fun t => c1164 h h8 _x9 t h10 h7 _x12 _x14 h4)
  have h12 : ¬ p false 4 6 := fun t => c526 h _x6 _x1 h11 h3 _x16 t
  have h13 : p true 4 6 := Classical.byContradiction (fun t => c20 h h12 t)
  have h14 : p true 0 3 := Classical.byContradiction (fun t => c7057 h _x12 _x9 _x7 h9 _x6 t h11 _x16 h12 _x1)
  exact c225 h h14 _x23 h5 h13 h6 _x29
theorem c10445 (_x23 : p true 0 2) (_x16 : p false 3 4) (_x7 : ¬ p false 1 2) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 6 := Classical.byContradiction (fun t => c10365 h t _x7 _x12 _x14 _x34 _x27 _x29)
  have h1 : ¬ p false 1 4 := fun t => c10437 h t _x7 _x12 _x14 _x34 _x27 _x29
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c9 h h1 t)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h5 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h5)
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h8 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h9 : p false 3 5 := Classical.byContradiction (fun t => c7932 h h8 _x29 h1 t)
  have h10 : ¬ p false 2 6 := fun t => c736 h h7 h6 h9 _x16 h4 t
  have h11 : p true 2 6 := Classical.byContradiction (fun t => c15 h h10 t)
  have h12 : ¬ p true 4 5 := fun t => c821 h h2 _x29 h0 h11 h3 t
  have h13 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h12)
  have h14 : p false 0 1 := Classical.byContradiction (fun t => c10443 h t _x7 _x12 _x14 _x34 _x27 _x29)
  have h15 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h16 : ¬ p true 0 4 := fun t => c223 h t _x23 h11 h0 _x29 h2
  have h17 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h16)
  have h18 : ¬ p false 5 6 := fun t => c10444 h t h17 _x23 h13 _x16 h14 h1 _x7 _x12 _x14 h4 h7 _x29
  have h19 : p true 5 6 := Classical.byContradiction (fun t => c21 h h18 t)
  have h20 : ¬ p true 3 4 := fun t => c775 h h2 h8 h3 h19 h0 t
  have h21 : ¬ p true 0 1 := fun t => c285 h _x23 t _x29 h0 h19 h3
  have h22 : ¬ p true 4 6 := fun t => c797 h h2 _x29 h15 h3 h19 t
  have h23 : p true 0 3 := Classical.byContradiction (fun t => c1042 h h21 t h5 _x27 _x34 h20 h12 h22)
  have h24 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h22)
  have h25 : ¬ p true 1 6 := fun t => c337 h h23 _x23 h3 h19 t _x29
  have h26 : ¬ p false 1 6 := fun t => c542 h h6 h14 t h24 _x16 h9
  exact c11 h h26 h25
theorem c10446 (_x16 : p false 3 4) (_x7 : ¬ p false 1 2) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : ¬ p false 1 4 := fun t => c10437 h t _x7 _x12 _x14 _x34 _x27 _x29
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c7932 h h0 _x29 h1 t)
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c9 h h1 t)
  have h4 : p true 3 6 := Classical.byContradiction (fun t => c10365 h t _x7 _x12 _x14 _x34 _x27 _x29)
  have h5 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h6 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h7 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h9 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h10 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h9)
  have h11 : ¬ p false 2 6 := fun t => c736 h h8 h10 h2 _x16 h7 t
  have h12 : p true 2 6 := Classical.byContradiction (fun t => c15 h h11 t)
  have h13 : ¬ p true 4 5 := fun t => c821 h h3 _x29 h4 h12 h6 t
  have h14 : ¬ p true 0 2 := fun t => c10445 h t _x16 _x7 _x12 _x14 _x34 _x27 _x29
  have h15 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h14)
  have h16 : ¬ p true 5 6 := fun t => c10395 h h3 h14 t h13 h4 h0 h5 h6 _x34 _x27 _x29
  have h17 : ¬ p false 5 6 := fun t => c634 h h8 h15 h7 _x16 h2 t
  exact c21 h h17 h16
theorem c10447 (_x15 : p false 2 6) (_x23 : p true 0 2) (_x19 : p false 4 5) (_x37 : p true 3 4) (_x1 : p false 0 1) (_x17 : p false 3 5) (_x30 : p true 1 4) (_x35 : p true 2 5) (_x13 : p false 2 4) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p false 0 3 := fun t => c694 h _x6 t _x17 _x19 _x13 _x15
  have h1 : ¬ p false 1 5 := fun t => c410 h _x6 _x1 t _x19 _x13 _x15
  have h2 : p true 0 3 := Classical.byContradiction (fun t => c3 h h0 t)
  have h3 : p true 1 5 := Classical.byContradiction (fun t => c10 h h1 t)
  exact c101 h h2 _x23 _x35 h3 _x30 _x37
theorem c10448 (_x32 : p true 1 6) (_x22 : ¬ p true 0 1) (_x25 : ¬ p true 0 4) (_x31 : ¬ p true 1 5) (_x36 : p true 2 6) (_x23 : p true 0 2) (_x40 : ¬ p true 4 5) (_x42 : ¬ p true 5 6) (_x37 : p true 3 4) (_x30 : p true 1 4) (_x35 : p true 2 5) (_x27 : ¬ p true 0 6) : False := by
  have h0 : ¬ p true 0 3 := fun t => c221 h t _x23 _x36 _x32 _x30 _x37
  have h1 : ¬ p true 3 5 := fun t => c839 h _x32 _x30 _x37 t _x35 _x36
  exact c1093 h _x22 h0 _x25 _x27 _x31 h1 _x40 _x42
theorem c10449 (_x23 : p true 0 2) (_x40 : ¬ p true 4 5) (_x16 : ¬ p false 3 4) (_x1 : p false 0 1) (_x9 : ¬ p false 1 4) (_x39 : p true 3 6) (_x7 : ¬ p false 1 2) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h5 : ¬ p true 5 6 := fun t => c775 h h2 h3 h1 t _x39 h4
  have h6 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h5)
  have h7 : p false 3 5 := Classical.byContradiction (fun t => c7932 h h3 _x29 _x9 t)
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h9 : ¬ p false 2 6 := fun t => c10447 h t _x23 h0 h4 _x1 h7 h2 h1 _x13 h8
  have h10 : p true 2 6 := Classical.byContradiction (fun t => c15 h h9 t)
  have h11 : ¬ p true 1 5 := fun t => c841 h t h2 h4 _x39 h10 h1
  have h12 : ¬ p true 0 4 := fun t => c223 h t _x23 h10 _x39 _x29 h2
  have h13 : ¬ p true 0 1 := fun t => c173 h _x23 t h2 h4 _x39 h10
  have h14 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h11)
  have h15 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h12)
  have h16 : ¬ p true 1 6 := fun t => c10448 h t h13 h12 h11 h10 _x23 _x40 h5 h4 h2 h1 _x27
  have h17 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h16)
  have h18 : ¬ p false 1 3 := fun t => c604 h h8 h15 h0 h7 t h17
  have h19 : p false 0 3 := Classical.byContradiction (fun t => c9112 h _x13 h6 h18 t h15 _x16 _x1 h8 _x14 h9 h17 h14 h0)
  have h20 : ¬ p false 4 6 := fun t => c572 h h15 h19 h7 h14 h17 t
  have h21 : p true 4 6 := Classical.byContradiction (fun t => c20 h h20 t)
  have h22 : ¬ p true 3 5 := fun t => c7894 h h9 _x7 _x1 h0 _x16 h20 _x12 _x39 h3 _x13 _x29 _x9 t
  have h23 : ¬ p true 0 3 := fun t => c225 h t _x23 h10 h21 h2 _x29
  exact c1093 h h13 h23 h12 _x27 h11 h22 _x40 h5
theorem c10450 (_x15 : p false 2 6) (_x11 : ¬ p false 1 6) (_x18 : ¬ p false 3 6) (_x19 : p false 4 5) (_x16 : ¬ p false 3 4) (_x1 : p false 0 1) (_x17 : p false 3 5) (_x9 : ¬ p false 1 4) (_x7 : ¬ p false 1 2) (_x12 : ¬ p false 2 3) (_x13 : p false 2 4) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p false 0 3 := fun t => c694 h _x6 t _x17 _x19 _x13 _x15
  have h1 : ¬ p false 1 5 := fun t => c410 h _x6 _x1 t _x19 _x13 _x15
  exact c1215 h _x7 _x9 h1 _x11 h0 _x12 _x16 _x18
theorem c10451 (_x40 : ¬ p true 4 5) (_x16 : ¬ p false 3 4) (_x1 : p false 0 1) (_x9 : ¬ p false 1 4) (_x39 : p true 3 6) (_x7 : ¬ p false 1 2) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h4 : ¬ p true 5 6 := fun t => c775 h h1 h2 h0 t _x39 h3
  have h5 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h4)
  have h6 : p false 3 5 := Classical.byContradiction (fun t => c7932 h h2 _x29 _x9 t)
  have h7 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h9 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h10 : ¬ p true 0 2 := fun t => c10449 h t _x40 _x16 _x1 _x9 _x39 _x7 _x12 _x14 _x13 _x27 _x29
  have h11 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h10)
  have h12 : ¬ p false 3 6 := fun t => c638 h h8 h11 _x13 h9 h6 t
  have h13 : ¬ p false 1 6 := fun t => c428 h h11 _x1 t h5 h9 _x13
  have h14 : p true 1 6 := Classical.byContradiction (fun t => c11 h h13 t)
  have h15 : ¬ p false 2 6 := fun t => c10450 h t h13 h12 h9 _x16 _x1 h6 _x9 _x7 _x12 _x13 h8
  have h16 : p true 2 6 := Classical.byContradiction (fun t => c15 h h15 t)
  have h17 : ¬ p true 1 5 := fun t => c841 h t h1 h3 _x39 h16 h0
  have h18 : ¬ p true 3 5 := fun t => c839 h h14 h1 h3 t h0 h16
  have h19 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h17)
  have h20 : ¬ p true 4 6 := fun t => c4035 h h7 h1 _x29 h3 _x39 h18 h2 h16 h14 t h4
  have h21 : ¬ p false 4 6 := fun t => c416 h h11 _x1 h19 h5 t _x13
  exact c20 h h21 h20
theorem c10452 (_x3 : p false 0 3) (_x19 : ¬ p false 4 5) (_x15 : p false 2 6) (_x20 : p false 4 6) (_x21 : p false 5 6) (_x16 : ¬ p false 3 4) (_x17 : p false 3 5) (_x9 : ¬ p false 1 4) (_x7 : ¬ p false 1 2) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x13 : p false 2 4) : False := by
  have h0 : ¬ p false 0 2 := fun t => c644 h _x3 t _x13 _x20 _x21 _x17
  have h1 : ¬ p false 0 4 := fun t => c696 h t _x3 _x17 _x21 _x15 _x13
  exact c1486 h h0 _x7 _x12 _x14 h1 _x9 _x16 _x19
theorem c10453 (_x7 : ¬ p false 1 2) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h3 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h6 : p true 3 6 := Classical.byContradiction (fun t => c10365 h t _x7 _x12 _x14 _x34 _x27 _x29)
  have h7 : ¬ p false 1 4 := fun t => c10437 h t _x7 _x12 _x14 _x34 _x27 _x29
  have h8 : p true 1 4 := Classical.byContradiction (fun t => c9 h h7 t)
  have h9 : p false 3 5 := Classical.byContradiction (fun t => c7932 h h5 _x29 h7 t)
  have h10 : p false 0 1 := Classical.byContradiction (fun t => c10443 h t _x7 _x12 _x14 _x34 _x27 _x29)
  have h11 : ¬ p false 3 4 := fun t => c10446 h t _x7 _x12 _x14 _x34 _x27 _x29
  have h12 : p true 3 4 := Classical.byContradiction (fun t => c16 h h11 t)
  have h13 : ¬ p true 5 6 := fun t => c775 h h8 h5 h1 t h6 h12
  have h14 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h13)
  have h15 : p true 4 5 := Classical.byContradiction (fun t => c10451 h t h11 h10 h7 h6 _x7 _x12 _x14 h2 _x27 _x29)
  have h16 : ¬ p true 4 6 := fun t => c773 h _x29 h5 h1 h15 t h6
  have h17 : ¬ p true 2 6 := fun t => c821 h h8 _x29 h6 t h1 h15
  have h18 : ¬ p true 1 6 := fun t => c843 h t h8 h15 h1 h0 h6
  have h19 : ¬ p true 0 1 := fun t => c10442 h h15 h12 t h8 h6 h5 h0 h1 _x29
  have h20 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h16)
  have h21 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h17)
  have h22 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h18)
  have h23 : ¬ p false 4 5 := fun t => c418 h h4 h10 h22 h21 h2 t
  have h24 : ¬ p false 0 3 := fun t => c10452 h t h23 h21 h20 h14 h11 h9 h7 _x7 _x12 _x14 h2
  have h25 : p true 0 3 := Classical.byContradiction (fun t => c3 h h24 t)
  have h26 : ¬ p true 0 4 := fun t => c109 h t h25 _x29 h5 h1 h15
  have h27 : ¬ p true 0 2 := fun t => c105 h h25 t h1 h15 h8 _x29
  exact c1149 h h19 h27 h26 h3 h18 h17 h16 h13
theorem c10454 (_x18 : p false 3 6) (_x11 : ¬ p false 1 6) (_x19 : p false 4 5) (_x1 : ¬ p false 0 1) (_x9 : p false 1 4) (_x16 : p false 3 4) (_x7 : p false 1 2) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x6 : p false 0 6) (_x5 : p false 0 5) : False := by
  have h0 : ¬ p false 2 6 := fun t => c498 h _x6 _x5 _x19 _x9 _x7 t
  have h1 : ¬ p false 1 3 := fun t => c618 h _x6 _x5 _x19 _x9 t _x18
  have h2 : ¬ p false 1 5 := fun t => c612 h _x6 _x5 t _x9 _x16 _x18
  have h3 : ¬ p false 0 2 := fun t => c194 h _x6 t _x7 _x9 _x16 _x18
  exact c1174 h _x1 h1 h2 _x11 h3 _x12 _x14 h0
theorem c10455 (_x3 : p false 0 3) (_x2 : ¬ p false 0 2) (_x21 : p false 5 6) (_x19 : p false 4 5) (_x1 : ¬ p false 0 1) (_x9 : p false 1 4) (_x16 : p false 3 4) (_x7 : p false 1 2) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x13 : p false 2 4) (_x6 : p false 0 6) (_x5 : p false 0 5) : False := by
  have h0 : ¬ p false 2 6 := fun t => c498 h _x6 _x5 _x19 _x9 _x7 t
  have h1 : ¬ p false 1 6 := fun t => c500 h _x6 _x5 _x19 _x13 _x7 t
  have h2 : ¬ p false 1 5 := fun t => c124 h _x5 _x3 _x16 _x13 _x7 t
  have h3 : ¬ p false 1 3 := fun t => c550 h _x6 _x3 t _x9 _x19 _x21
  exact c1174 h _x1 h3 h2 h1 _x2 _x12 _x14 h0
theorem c10456 (_x23 : p true 0 2) (_x19 : p false 4 5) (_x1 : ¬ p false 0 1) (_x9 : p false 1 4) (_x16 : p false 3 4) (_x7 : p false 1 2) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x13 : p false 2 4) (_x6 : p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h0)
  have h2 : ¬ p false 1 6 := fun t => c500 h _x6 h1 _x19 _x13 _x7 t
  have h3 : ¬ p false 3 6 := fun t => c10454 h t h2 _x19 _x1 _x9 _x16 _x7 _x12 _x14 _x6 h1
  have h4 : p true 3 6 := Classical.byContradiction (fun t => c18 h h3 t)
  have h5 : p true 1 6 := Classical.byContradiction (fun t => c11 h h2 t)
  have h6 : ¬ p false 2 6 := fun t => c498 h _x6 h1 _x19 _x9 _x7 t
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h8 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h9 : ¬ p true 3 5 := fun t => c305 h _x23 h7 h5 h4 t h8
  have h10 : ¬ p true 5 6 := fun t => c285 h _x23 h7 _x29 h4 t h8
  have h11 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h9)
  have h12 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h10)
  have h13 : ¬ p false 0 2 := fun t => c74 h h1 t _x7 _x9 _x16 h11
  have h14 : ¬ p false 0 3 := fun t => c10455 h t h13 h12 _x19 _x1 _x9 _x16 _x7 _x12 _x14 _x13 _x6 h1
  have h15 : p true 0 3 := Classical.byContradiction (fun t => c3 h h14 t)
  have h16 : ¬ p true 1 5 := fun t => c333 h h15 _x23 h8 t h5 h4
  have h17 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h16)
  have h18 : ¬ p false 0 4 := fun t => c474 h _x6 t _x13 _x7 h17 h12
  have h19 : ¬ p false 4 6 := fun t => c490 h _x6 h1 h17 _x7 _x13 t
  exact c1136 h _x1 h13 h14 h18 h2 h6 h3 h19
theorem c10457 (_x40 : ¬ p true 4 5) (_x1 : ¬ p false 0 1) (_x9 : p false 1 4) (_x16 : p false 3 4) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p false 1 2 := Classical.byContradiction (fun t => c10453 h t _x12 _x14 _x34 _x27 _x29)
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h6 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h6)
  have h8 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h9 : ¬ p false 1 6 := fun t => c500 h h5 h7 h8 h4 h1 t
  have h10 : ¬ p false 2 6 := fun t => c498 h h5 h7 h8 _x9 h1 t
  have h11 : p true 1 6 := Classical.byContradiction (fun t => c11 h h9 t)
  have h12 : p true 2 6 := Classical.byContradiction (fun t => c15 h h10 t)
  have h13 : ¬ p false 3 6 := fun t => c10454 h t h9 h8 _x1 _x9 _x16 h1 _x12 _x14 h5 h7
  have h14 : p true 3 6 := Classical.byContradiction (fun t => c18 h h13 t)
  have h15 : ¬ p true 0 2 := fun t => c10456 h t h8 _x1 _x9 _x16 h1 _x12 _x14 h4 h5 _x29
  have h16 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h15)
  have h17 : ¬ p false 5 6 := fun t => c430 h h5 h16 h1 _x9 h8 t
  have h18 : ¬ p false 3 5 := fun t => c74 h h7 h16 h1 _x9 _x16 t
  have h19 : p true 5 6 := Classical.byContradiction (fun t => c21 h h17 t)
  have h20 : p true 3 5 := Classical.byContradiction (fun t => c17 h h18 t)
  have h21 : ¬ p true 0 3 := fun t => c307 h t h0 h11 h19 h3 h2
  have h22 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h21)
  have h23 : ¬ p false 1 5 := fun t => c124 h h7 h22 _x16 h4 h1 t
  have h24 : p true 1 5 := Classical.byContradiction (fun t => c10 h h23 t)
  have h25 : ¬ p true 1 4 := fun t => c10379 h t h24 h11 h12 h20 _x40 h14 h2 h3 _x34 _x29
  have h26 : p true 4 6 := Classical.byContradiction (fun t => c3142 h h25 h2 h11 _x40 h19 h24 h14 h12 t h3 _x29)
  have h27 : p true 3 4 := Classical.byContradiction (fun t => c1041 h h15 h21 h6 _x27 h25 _x34 t _x40)
  exact c851 h h11 h24 h3 h2 h27 h26
theorem c10458 (_x15 : p false 2 6) (_x40 : p true 4 5) (_x22 : p true 0 1) (_x9 : p false 1 4) (_x16 : p false 3 4) (_x7 : p false 1 2) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : ¬ p true 0 4 := fun t => c37 h t _x22 _x29 h0 h1 _x40
  have h3 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h2)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h5 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h5)
  have h7 : ¬ p false 0 3 := fun t => c242 h h4 t _x16 _x9 _x7 _x15
  have h8 : ¬ p false 5 6 := fun t => c468 h h6 h3 _x9 _x7 _x15 t
  have h9 : ¬ p false 1 5 := fun t => c492 h h4 h6 t _x9 _x13 _x15
  have h10 : ¬ p false 4 5 := fun t => c498 h h4 h6 t _x9 _x7 _x15
  have h11 : ¬ p false 1 3 := fun t => c258 h h4 h3 _x16 t _x7 _x15
  have h12 : p true 0 3 := Classical.byContradiction (fun t => c3 h h7 t)
  have h13 : p true 5 6 := Classical.byContradiction (fun t => c21 h h8 t)
  have h14 : p true 1 5 := Classical.byContradiction (fun t => c10 h h9 t)
  have h15 : p false 3 6 := Classical.byContradiction (fun t => c1677 h h7 h11 _x12 t h9 _x14 h10 h8)
  have h16 : ¬ p true 1 4 := fun t => c55 h h12 _x22 t _x40 h1 h0
  have h17 : ¬ p true 1 6 := fun t => c307 h h12 _x22 t h13 h1 h0
  have h18 : ¬ p true 2 6 := fun t => c295 h h12 _x22 h14 h13 t h0
  have h19 : ¬ p false 0 2 := fun t => c194 h h4 t _x7 _x9 _x16 h15
  have h20 : p true 0 2 := Classical.byContradiction (fun t => c2 h h19 t)
  have h21 : ¬ p true 3 4 := fun t => c41 h h20 _x22 _x29 t _x40 h1
  have h22 : ¬ p true 3 6 := fun t => c285 h h20 _x22 _x29 t h13 h1
  exact c5202 h h22 h2 h17 h12 h18 h14 _x27 h21 h16 _x29 h20
theorem c10459 (_x18 : p false 3 6) (_x15 : ¬ p false 2 6) (_x4 : p false 0 4) (_x1 : ¬ p false 0 1) (_x9 : p false 1 4) (_x16 : p false 3 4) (_x7 : p false 1 2) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x13 : p false 2 4) (_x6 : p false 0 6) (_x5 : p false 0 5) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h3 : ¬ p false 1 5 := fun t => c612 h _x6 _x5 t _x9 _x16 _x18
  have h4 : ¬ p false 0 2 := fun t => c194 h _x6 t _x7 _x9 _x16 _x18
  have h5 : ¬ p false 1 3 := fun t => c254 h _x6 _x4 _x13 _x7 t _x18
  have h6 : p true 1 5 := Classical.byContradiction (fun t => c10 h h3 t)
  have h7 : p false 1 6 := Classical.byContradiction (fun t => c1174 h _x1 h5 h3 t h4 _x12 _x14 _x15)
  have h8 : ¬ p false 0 3 := fun t => c246 h _x4 t _x18 h7 _x7 _x13
  have h9 : ¬ p false 5 6 := fun t => c476 h _x5 _x4 _x13 _x7 h7 t
  have h10 : p true 0 3 := Classical.byContradiction (fun t => c3 h h8 t)
  have h11 : p true 5 6 := Classical.byContradiction (fun t => c21 h h9 t)
  exact c295 h h10 h1 h6 h11 h0 h2
theorem c10460 (_x23 : p true 0 2) (_x39 : p true 3 6) (_x15 : ¬ p false 2 6) (_x40 : p true 4 5) (_x1 : ¬ p false 0 1) (_x9 : p false 1 4) (_x7 : p false 1 2) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x13 : p false 2 4) (_x6 : p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : ¬ p true 0 4 := fun t => c37 h t h2 _x29 h0 h1 _x40
  have h4 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h3)
  have h5 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h5)
  have h7 : ¬ p true 5 6 := fun t => c285 h _x23 h2 _x29 _x39 t h1
  have h8 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h7)
  have h9 : ¬ p false 1 6 := fun t => c476 h h6 h4 _x13 _x7 t h8
  have h10 : ¬ p false 1 5 := fun t => c474 h _x6 h4 _x13 _x7 t h8
  have h11 : p true 1 6 := Classical.byContradiction (fun t => c11 h h9 t)
  have h12 : ¬ p true 4 6 := fun t => c795 h h11 _x29 h0 h1 _x40 t
  have h13 : ¬ p true 3 5 := fun t => c305 h _x23 h2 h11 _x39 t h1
  have h14 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h12)
  have h15 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h13)
  have h16 : ¬ p false 0 2 := fun t => c432 h h6 t _x7 _x9 h14 h8
  have h17 : ¬ p false 1 3 := fun t => c764 h t _x7 _x13 h14 h8 h15
  exact c1174 h _x1 h17 h10 h9 h16 _x12 _x14 _x15
theorem c10461 (_x21 : p false 5 6) (_x17 : ¬ p false 3 5) (_x2 : p false 0 2) (_x18 : ¬ p false 3 6) (_x15 : ¬ p false 2 6) (_x4 : p false 0 4) (_x9 : p false 1 4) (_x7 : p false 1 2) (_x14 : ¬ p false 2 5) (_x13 : p false 2 4) (_x6 : p false 0 6) (_x5 : p false 0 5) : False := by
  have h0 : ¬ p false 4 5 := fun t => c430 h _x6 _x2 _x7 _x9 t _x21
  have h1 : ¬ p false 1 6 := fun t => c476 h _x5 _x4 _x13 _x7 t _x21
  have h2 : ¬ p false 1 5 := fun t => c474 h _x6 _x4 _x13 _x7 t _x21
  have h3 : ¬ p false 4 6 := fun t => c432 h _x5 _x2 _x7 _x9 t _x21
  exact c1862 h h2 _x14 _x17 h0 h1 _x15 _x18 h3
theorem c10462 (_x32 : p true 1 6) (_x42 : p true 5 6) (_x23 : ¬ p true 0 2) (_x30 : ¬ p true 1 4) (_x36 : p true 2 6) (_x40 : p true 4 5) (_x22 : p true 0 1) (_x33 : p true 2 3) (_x35 : p true 2 5) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h1 : ¬ p true 4 6 := fun t => c795 h _x32 _x29 _x33 _x35 _x40 t
  have h2 : ¬ p true 3 4 := fun t => c807 h _x32 _x29 t _x40 _x35 _x36
  have h3 : ¬ p true 0 3 := fun t => c307 h t _x22 _x32 _x42 _x35 _x33
  exact c1040 h _x23 h3 h0 _x27 _x30 _x34 h2 h1
theorem c10463 (_x1 : ¬ p false 0 1) (_x9 : p false 1 4) (_x16 : p false 3 4) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c10453 h t _x12 _x14 _x34 _x27 _x29)
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h5 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h5)
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h8 : p true 4 5 := Classical.byContradiction (fun t => c10457 h t _x1 _x9 _x16 _x12 _x14 _x34 _x27 _x29)
  have h9 : ¬ p true 0 4 := fun t => c37 h t h7 _x29 h1 h2 h8
  have h10 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h9)
  have h11 : ¬ p false 2 6 := fun t => c10458 h t h8 h7 _x9 _x16 h0 _x12 _x14 h3 _x27 _x29
  have h12 : p true 2 6 := Classical.byContradiction (fun t => c15 h h11 t)
  have h13 : ¬ p false 3 6 := fun t => c10459 h t h11 h10 _x1 _x9 _x16 h0 _x12 _x14 h3 h4 h6
  have h14 : p true 3 6 := Classical.byContradiction (fun t => c18 h h13 t)
  have h15 : ¬ p true 1 4 := fun t => c821 h t _x29 h14 h12 h2 h8
  have h16 : ¬ p true 0 2 := fun t => c10460 h t h14 h11 h8 _x1 _x9 h0 _x12 _x14 h3 h4 _x29
  have h17 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h16)
  have h18 : ¬ p false 3 5 := fun t => c74 h h6 h17 h0 _x9 _x16 t
  have h19 : p true 3 5 := Classical.byContradiction (fun t => c17 h h18 t)
  have h20 : ¬ p false 5 6 := fun t => c10461 h t h18 h17 h13 h11 h10 _x9 h0 _x14 h3 h4 h6
  have h21 : p true 5 6 := Classical.byContradiction (fun t => c21 h h20 t)
  have h22 : ¬ p true 1 6 := fun t => c10462 h t h21 h16 h15 h12 h8 h7 h1 h2 _x34 _x27 _x29
  have h23 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h22)
  have h24 : ¬ p false 0 3 := fun t => c244 h h4 t _x16 h3 h0 h23
  have h25 : p true 0 3 := Classical.byContradiction (fun t => c3 h h24 t)
  have h26 : ¬ p true 1 5 := fun t => c289 h h25 h7 t h2 h12 h14
  have h27 : ¬ p true 1 2 := fun t => c273 h h25 h7 t h12 h21 h19
  exact c893 h h16 h9 h5 _x27 h27 h15 h26 h22
theorem c10464 (_x23 : p true 0 2) (_x36 : p true 2 6) (_x40 : ¬ p true 4 5) (_x1 : p false 0 1) (_x16 : p false 3 4) (_x7 : p false 1 2) (_x33 : p true 2 3) (_x35 : p true 2 5) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h0)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h5 : ¬ p false 1 6 := fun t => c500 h h2 h1 h4 h3 _x7 t
  have h6 : p true 1 6 := Classical.byContradiction (fun t => c11 h h5 t)
  have h7 : ¬ p false 5 6 := fun t => c382 h h2 _x1 _x7 h3 h4 t
  have h8 : p true 5 6 := Classical.byContradiction (fun t => c21 h h7 t)
  have h9 : ¬ p false 3 5 := fun t => c26 h h1 _x1 _x7 h3 _x16 t
  have h10 : p true 3 5 := Classical.byContradiction (fun t => c17 h h9 t)
  have h11 : ¬ p false 3 6 := fun t => c146 h h2 _x1 _x7 h3 _x16 t
  have h12 : p true 3 6 := Classical.byContradiction (fun t => c18 h h11 t)
  have h13 : ¬ p true 0 1 := fun t => c285 h _x23 t _x29 h12 h8 _x35
  have h14 : ¬ p true 0 3 := fun t => c337 h t _x23 _x35 h8 h6 _x29
  have h15 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h14)
  have h16 : ¬ p false 1 5 := fun t => c124 h h1 h15 _x16 h3 _x7 t
  have h17 : p true 1 5 := Classical.byContradiction (fun t => c10 h h16 t)
  have h18 : ¬ p true 1 4 := fun t => c10379 h t h17 h6 _x36 h10 _x40 h12 _x33 _x35 _x34 _x29
  have h19 : p true 4 6 := Classical.byContradiction (fun t => c3146 h _x33 h10 h6 _x40 h8 h17 h12 _x36 t _x35 _x29)
  have h20 : p true 3 4 := Classical.byContradiction (fun t => c1046 h h13 h14 h0 _x27 h18 _x34 t _x40)
  exact c851 h h6 h17 _x35 _x33 h20 h19
theorem c10465 (_x22 : p true 0 1) (_x2 : p false 0 2) (_x36 : p true 2 6) (_x32 : p true 1 6) (_x42 : p true 5 6) (_x40 : ¬ p true 4 5) (_x39 : p true 3 6) (_x1 : p false 0 1) (_x16 : p false 3 4) (_x7 : p false 1 2) (_x33 : p true 2 3) (_x35 : p true 2 5) (_x13 : p false 2 4) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h0)
  have h2 : ¬ p false 3 5 := fun t => c26 h h1 _x1 _x7 _x13 _x16 t
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h h2 t)
  have h4 : ¬ p true 0 3 := fun t => c307 h t _x22 _x32 _x42 _x35 _x33
  have h5 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h4)
  have h6 : ¬ p false 1 5 := fun t => c124 h h1 h5 _x16 _x13 _x7 t
  have h7 : ¬ p false 0 4 := fun t => c4881 h t h5 _x1 _x2
  have h8 : p true 1 5 := Classical.byContradiction (fun t => c10 h h6 t)
  have h9 : p true 0 4 := Classical.byContradiction (fun t => c4 h h7 t)
  have h10 : p true 4 6 := Classical.byContradiction (fun t => c3146 h _x33 h3 _x32 _x40 _x42 h8 _x39 _x36 t _x35 _x29)
  exact c509 h h9 _x22 _x29 h3 _x42 h10
theorem c10466 (_x10 : p false 1 5) (_x8 : ¬ p false 1 3) (_x2 : p false 0 2) (_x15 : ¬ p false 2 6) (_x11 : ¬ p false 1 6) (_x21 : ¬ p false 5 6) (_x19 : p false 4 5) (_x17 : ¬ p false 3 5) (_x16 : p false 3 4) (_x7 : p false 1 2) (_x12 : ¬ p false 2 3) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p false 4 6 := fun t => c434 h _x6 _x2 _x7 _x10 _x19 t
  have h1 : ¬ p false 0 3 := fun t => c80 h t _x2 _x7 _x10 _x19 _x16
  exact c1727 h h1 _x8 _x12 _x17 _x11 _x15 h0 _x21
theorem c10467 (_x40 : ¬ p true 4 5) (_x1 : p false 0 1) (_x9 : p false 1 4) (_x16 : p false 3 4) (_x7 : p false 1 2) (_x12 : ¬ p false 2 3) (_x35 : p true 2 5) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h3 : ¬ p false 3 5 := fun t => c26 h h2 _x1 _x7 h0 _x16 t
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h h3 t)
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h6 : ¬ p false 3 6 := fun t => c146 h h5 _x1 _x7 h0 _x16 t
  have h7 : p true 3 6 := Classical.byContradiction (fun t => c18 h h6 t)
  have h8 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h9 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h10 : ¬ p false 5 6 := fun t => c382 h h5 _x1 _x7 h0 h9 t
  have h11 : ¬ p false 1 6 := fun t => c500 h h5 h2 h9 h0 _x7 t
  have h12 : ¬ p false 2 6 := fun t => c498 h h5 h2 h9 _x9 _x7 t
  have h13 : p true 5 6 := Classical.byContradiction (fun t => c21 h h10 t)
  have h14 : p true 1 6 := Classical.byContradiction (fun t => c11 h h11 t)
  have h15 : p true 2 6 := Classical.byContradiction (fun t => c15 h h12 t)
  have h16 : ¬ p true 0 2 := fun t => c10464 h t h15 _x40 _x1 _x16 _x7 h8 _x35 _x34 _x27 _x29
  have h17 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h16)
  have h18 : ¬ p false 1 3 := fun t => c70 h h2 h17 _x7 t _x16 h9
  have h19 : ¬ p true 0 1 := fun t => c10465 h t h17 h15 h14 h13 _x40 h7 _x1 _x16 _x7 h8 _x35 h0 _x29
  have h20 : ¬ p false 1 5 := fun t => c10466 h t h18 h17 h12 h11 h10 h9 h3 _x16 _x7 _x12 h5
  have h21 : p true 1 5 := Classical.byContradiction (fun t => c10 h h20 t)
  have h22 : ¬ p true 1 4 := fun t => c10379 h t h21 h14 h15 h4 _x40 h7 h8 _x35 _x34 _x29
  have h23 : p true 4 6 := Classical.byContradiction (fun t => c3146 h h8 h4 h14 _x40 h13 h21 h7 h15 t _x35 _x29)
  have h24 : p true 3 4 := Classical.byContradiction (fun t => c1051 h h19 h16 h1 _x27 h22 _x34 t _x40)
  exact c851 h h14 h21 _x35 h8 h24 h23
theorem c10468 (_x15 : p false 2 6) (_x1 : p false 0 1) (_x9 : p false 1 4) (_x16 : p false 3 4) (_x7 : p false 1 2) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x13 : p false 2 4) (_x6 : p false 0 6) (_x5 : p false 0 5) : False := by
  have h0 : ¬ p false 3 6 := fun t => c146 h _x6 _x1 _x7 _x13 _x16 t
  have h1 : ¬ p false 0 3 := fun t => c242 h _x6 t _x16 _x9 _x7 _x15
  have h2 : ¬ p false 1 5 := fun t => c492 h _x6 _x5 t _x9 _x13 _x15
  have h3 : ¬ p false 4 5 := fun t => c498 h _x6 _x5 t _x9 _x7 _x15
  have h4 : ¬ p false 5 6 := fun t => c396 h _x5 _x1 _x9 _x13 _x15 t
  have h5 : ¬ p false 1 3 := fun t => c158 h _x6 _x1 t _x16 _x13 _x15
  exact c1677 h h1 h5 _x12 h0 h2 _x14 h3 h4
theorem c10469 (_x21 : p false 5 6) (_x4 : p false 0 4) (_x15 : ¬ p false 2 6) (_x17 : ¬ p false 3 5) (_x18 : ¬ p false 3 6) (_x1 : p false 0 1) (_x7 : p false 1 2) (_x14 : ¬ p false 2 5) (_x13 : p false 2 4) (_x6 : p false 0 6) (_x5 : p false 0 5) : False := by
  have h0 : ¬ p false 4 6 := fun t => c384 h _x5 _x1 _x7 _x13 t _x21
  have h1 : ¬ p false 1 6 := fun t => c476 h _x5 _x4 _x13 _x7 t _x21
  have h2 : ¬ p false 1 5 := fun t => c474 h _x6 _x4 _x13 _x7 t _x21
  have h3 : ¬ p false 4 5 := fun t => c382 h _x6 _x1 _x7 _x13 t _x21
  exact c1862 h h2 _x14 _x17 h3 h1 _x15 _x18 h0
theorem c10470 (_x32 : p true 1 6) (_x22 : ¬ p true 0 1) (_x42 : p true 5 6) (_x23 : p true 0 2) (_x30 : ¬ p true 1 4) (_x36 : p true 2 6) (_x40 : p true 4 5) (_x33 : p true 2 3) (_x35 : p true 2 5) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h1 : ¬ p true 4 6 := fun t => c795 h _x32 _x29 _x33 _x35 _x40 t
  have h2 : ¬ p true 3 4 := fun t => c807 h _x32 _x29 t _x40 _x35 _x36
  have h3 : ¬ p true 0 3 := fun t => c337 h t _x23 _x35 _x42 _x32 _x29
  exact c1045 h _x22 h3 h0 _x27 _x30 _x34 h2 h1
theorem c10471 (_x23 : p true 0 2) (_x9 : p false 1 4) (_x16 : p false 3 4) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c10453 h t _x12 _x14 _x34 _x27 _x29)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c10463 h t _x9 _x16 _x12 _x14 _x34 _x27 _x29)
  have h4 : ¬ p false 3 6 := fun t => c146 h h1 h3 h0 h2 _x16 t
  have h5 : p true 3 6 := Classical.byContradiction (fun t => c18 h h4 t)
  have h6 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h7 : p true 4 5 := Classical.byContradiction (fun t => c10467 h t h3 _x9 _x16 h0 _x12 h6 _x34 _x27 _x29)
  have h8 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h8)
  have h10 : ¬ p false 2 6 := fun t => c10468 h t h3 _x9 _x16 h0 _x12 _x14 h2 h1 h9
  have h11 : p true 2 6 := Classical.byContradiction (fun t => c15 h h10 t)
  have h12 : ¬ p true 1 4 := fun t => c821 h t _x29 h5 h11 h6 h7
  have h13 : ¬ p false 3 5 := fun t => c26 h h9 h3 h0 h2 _x16 t
  have h14 : p true 3 5 := Classical.byContradiction (fun t => c17 h h13 t)
  have h15 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h16 : ¬ p true 0 4 := fun t => c661 h t _x23 h11 h5 h14 h7
  have h17 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h16)
  have h18 : ¬ p false 5 6 := fun t => c10469 h t h17 h10 h13 h4 h3 h0 _x14 h2 h1 h9
  have h19 : p true 5 6 := Classical.byContradiction (fun t => c21 h h18 t)
  have h20 : ¬ p true 0 1 := fun t => c285 h _x23 t _x29 h5 h19 h6
  have h21 : ¬ p true 1 6 := fun t => c10470 h t h20 h19 _x23 h12 h11 h7 h15 h6 _x34 _x27 _x29
  have h22 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h21)
  have h23 : ¬ p false 0 3 := fun t => c244 h h1 t _x16 h2 h0 h22
  have h24 : p true 0 3 := Classical.byContradiction (fun t => c3 h h23 t)
  have h25 : ¬ p true 1 5 := fun t => c345 h h24 _x23 h11 h19 t _x29
  have h26 : ¬ p true 4 6 := fun t => c653 h h24 _x23 h6 h7 t h5
  have h27 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h25)
  have h28 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h26)
  exact c490 h h1 h9 h27 h0 h2 h28
theorem c10472 (_x21 : p false 5 6) (_x2 : p false 0 2) (_x15 : ¬ p false 2 6) (_x17 : ¬ p false 3 5) (_x18 : ¬ p false 3 6) (_x1 : p false 0 1) (_x9 : p false 1 4) (_x7 : p false 1 2) (_x14 : ¬ p false 2 5) (_x13 : p false 2 4) (_x6 : p false 0 6) (_x5 : p false 0 5) : False := by
  have h0 : ¬ p false 4 6 := fun t => c384 h _x5 _x1 _x7 _x13 t _x21
  have h1 : ¬ p false 1 6 := fun t => c444 h _x5 _x2 _x13 _x9 t _x21
  have h2 : ¬ p false 1 5 := fun t => c442 h _x6 _x2 _x13 _x9 t _x21
  have h3 : ¬ p false 4 5 := fun t => c382 h _x6 _x1 _x7 _x13 t _x21
  exact c1862 h h2 _x14 _x17 h3 h1 _x15 _x18 h0
theorem c10473 (_x32 : p true 1 6) (_x42 : p true 5 6) (_x23 : ¬ p true 0 2) (_x30 : ¬ p true 1 4) (_x36 : p true 2 6) (_x40 : p true 4 5) (_x33 : p true 2 3) (_x35 : p true 2 5) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h1 : ¬ p true 4 6 := fun t => c795 h _x32 _x29 _x33 _x35 _x40 t
  have h2 : ¬ p true 3 4 := fun t => c807 h _x32 _x29 t _x40 _x35 _x36
  have h3 : ¬ p true 0 1 := fun t => c10462 h _x32 _x42 _x23 _x30 _x36 _x40 t _x33 _x35 _x34 _x27 _x29
  exact c1050 h h3 _x23 h0 _x27 _x30 _x34 h2 h1
theorem c10474 (_x9 : p false 1 4) (_x16 : p false 3 4) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c10453 h t _x12 _x14 _x34 _x27 _x29)
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h5 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h5)
  have h7 : p false 0 1 := Classical.byContradiction (fun t => c10463 h t _x9 _x16 _x12 _x14 _x34 _x27 _x29)
  have h8 : ¬ p false 3 6 := fun t => c146 h h4 h7 h0 h3 _x16 t
  have h9 : ¬ p false 3 5 := fun t => c26 h h6 h7 h0 h3 _x16 t
  have h10 : p true 3 6 := Classical.byContradiction (fun t => c18 h h8 t)
  have h11 : p true 4 5 := Classical.byContradiction (fun t => c10467 h t h7 _x9 _x16 h0 _x12 h2 _x34 _x27 _x29)
  have h12 : ¬ p false 2 6 := fun t => c10468 h t h7 _x9 _x16 h0 _x12 _x14 h3 h4 h6
  have h13 : p true 2 6 := Classical.byContradiction (fun t => c15 h h12 t)
  have h14 : ¬ p true 1 4 := fun t => c821 h t _x29 h10 h13 h2 h11
  have h15 : ¬ p true 0 2 := fun t => c10471 h t _x9 _x16 _x12 _x14 _x34 _x27 _x29
  have h16 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h15)
  have h17 : ¬ p false 5 6 := fun t => c10472 h t h16 h12 h9 h8 h7 _x9 h0 _x14 h3 h4 h6
  have h18 : p true 5 6 := Classical.byContradiction (fun t => c21 h h17 t)
  have h19 : ¬ p true 1 6 := fun t => c10473 h t h18 h15 h14 h13 h11 h1 h2 _x34 _x27 _x29
  have h20 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h19)
  have h21 : ¬ p false 4 5 := fun t => c500 h h4 h6 t h3 h0 h20
  have h22 : ¬ p false 0 3 := fun t => c244 h h4 t _x16 h3 h0 h20
  have h23 : ¬ p false 1 3 := fun t => c214 h h4 h16 h3 _x16 t h20
  have h24 : p true 0 3 := Classical.byContradiction (fun t => c3 h h22 t)
  have h25 : p false 1 5 := Classical.byContradiction (fun t => c1677 h h22 h23 _x12 h8 t _x14 h21 h17)
  have h26 : ¬ p true 0 4 := fun t => c681 h t h24 h1 h13 h18 h11
  have h27 : ¬ p false 4 6 := fun t => c490 h h4 h6 h25 h0 h3 t
  have h28 : p true 4 6 := Classical.byContradiction (fun t => c20 h h27 t)
  have h29 : ¬ p true 1 2 := fun t => c773 h _x29 t h2 h11 h28 h10
  have h30 : ¬ p true 1 5 := fun t => c799 h t _x29 h1 h13 h28 h11
  exact c893 h h15 h26 h5 _x27 h29 h14 h30 h19
theorem c10475 (_x23 : p true 0 2) (_x39 : ¬ p true 3 6) (_x38 : p true 3 5) (_x15 : p false 2 6) (_x22 : p true 0 1) (_x30 : p true 1 4) (_x7 : p false 1 2) (_x33 : p true 2 3) (_x35 : p true 2 5) (_x34 : ¬ p true 2 4) (_x6 : p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : ¬ p true 4 5 := fun t => c57 h _x23 _x22 _x30 t _x38 _x33
  have h5 : ¬ p true 3 4 := fun t => c53 h _x23 _x22 _x30 t _x38 _x35
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h4)
  have h7 : ¬ p false 1 6 := fun t => c500 h _x6 h3 h6 h1 _x7 t
  have h8 : ¬ p false 0 3 := fun t => c698 h h3 t h0 _x15 h1 h6
  have h9 : p true 1 6 := Classical.byContradiction (fun t => c11 h h7 t)
  have h10 : p true 0 3 := Classical.byContradiction (fun t => c3 h h8 t)
  have h11 : ¬ p true 5 6 := fun t => c309 h _x23 _x22 h9 t _x38 _x33
  have h12 : ¬ p true 2 6 := fun t => c301 h h10 _x22 h9 t _x35 _x38
  exact c8958 h h5 _x38 _x35 h11 _x34 h12 _x39 h9 _x23 h4 _x29
theorem c10476 (_x15 : p false 2 6) (_x1 : ¬ p false 0 1) (_x9 : ¬ p false 1 4) (_x16 : p false 3 4) (_x7 : p false 1 2) (_x33 : p true 2 3) (_x14 : ¬ p false 2 5) (_x34 : ¬ p true 2 4) (_x6 : p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h4 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h4)
  have h6 : ¬ p false 3 5 := fun t => c736 h _x6 h5 t _x16 h3 _x15
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c17 h h6 t)
  have h8 : ¬ p true 3 6 := fun t => c8000 h _x1 h4 t _x29 _x9 h6
  have h9 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h8)
  have h10 : ¬ p true 0 2 := fun t => c10475 h t h8 h7 _x15 h0 h1 _x7 _x33 h2 _x34 _x6 _x29
  have h11 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h10)
  have h12 : ¬ p false 4 5 := fun t => c658 h h5 h11 _x15 h9 _x16 t
  have h13 : ¬ p false 5 6 := fun t => c636 h h5 h11 h3 _x16 h9 t
  have h14 : p true 4 5 := Classical.byContradiction (fun t => c19 h h12 t)
  have h15 : p true 5 6 := Classical.byContradiction (fun t => c21 h h13 t)
  have h16 : ¬ p true 0 3 := fun t => c55 h t h0 h1 h14 h2 _x33
  have h17 : ¬ p true 0 4 := fun t => c37 h t h0 _x29 _x33 h2 h14
  have h18 : ¬ p true 4 6 := fun t => c797 h h1 _x29 _x33 h2 h15 t
  have h19 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h16)
  have h20 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h17)
  have h21 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h18)
  exact c6482 h _x7 _x14 _x16 h20 h13 h9 h21 h12 h19 h11 h6
theorem c10477 (_x21 : p false 5 6) (_x18 : p false 3 6) (_x11 : ¬ p false 1 6) (_x19 : p false 4 5) (_x15 : ¬ p false 2 6) (_x9 : ¬ p false 1 4) (_x16 : p false 3 4) (_x7 : p false 1 2) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x13 : p false 2 4) (_x5 : p false 0 5) : False := by
  have h0 : ¬ p false 0 2 := fun t => c636 h _x5 t _x13 _x16 _x18 _x21
  have h1 : ¬ p false 1 5 := fun t => c756 h t _x7 _x13 _x16 _x18 _x21
  have h2 : ¬ p false 1 3 := fun t => c760 h t _x7 _x13 _x19 _x21 _x18
  exact c1164 h h2 _x9 h1 _x11 h0 _x12 _x14 _x15
theorem c10478 (_x39 : ¬ p true 3 6) (_x19 : p false 4 5) (_x23 : p true 0 2) (_x15 : ¬ p false 2 6) (_x1 : ¬ p false 0 1) (_x9 : ¬ p false 1 4) (_x16 : p false 3 4) (_x7 : p false 1 2) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h0)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h3 : ¬ p false 1 6 := fun t => c500 h h2 h1 _x19 _x13 _x7 t
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h6 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h7 : ¬ p false 5 6 := fun t => c10477 h t h6 h3 _x19 _x15 _x9 _x16 _x7 _x12 _x14 _x13 h1
  have h8 : p true 5 6 := Classical.byContradiction (fun t => c21 h h7 t)
  have h9 : ¬ p false 3 5 := fun t => c10362 h _x1 t _x9 h8 _x39 _x12 _x14 _x13 _x27 _x29
  have h10 : ¬ p true 3 5 := fun t => c281 h _x23 h5 _x29 t h8 h4
  exact c17 h h9 h10
theorem c10479 (_x19 : p false 4 5) (_x23 : p true 0 2) (_x15 : ¬ p false 2 6) (_x1 : ¬ p false 0 1) (_x9 : ¬ p false 1 4) (_x16 : p false 3 4) (_x7 : p false 1 2) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h5 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h5)
  have h7 : ¬ p false 1 6 := fun t => c500 h h4 h6 _x19 _x13 _x7 t
  have h8 : p true 3 6 := Classical.byContradiction (fun t => c10478 h t _x19 _x23 _x15 _x1 _x9 _x16 _x7 _x12 _x14 _x13 _x27 _x29)
  have h9 : ¬ p true 0 4 := fun t => c223 h t _x23 h0 h8 _x29 h2
  have h10 : p false 3 5 := Classical.byContradiction (fun t => c8000 h _x1 h5 h8 _x29 _x9 t)
  have h11 : ¬ p true 5 6 := fun t => c285 h _x23 h1 _x29 h8 t h3
  have h12 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h9)
  have h13 : ¬ p false 1 3 := fun t => c134 h h6 h12 _x13 _x7 t h10
  have h14 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h11)
  have h15 : p false 0 2 := Classical.byContradiction (fun t => c1179 h _x1 h13 _x9 h7 t _x12 _x14 _x15)
  exact c634 h h4 h15 _x13 _x16 h10 h14
theorem c10480 (_x23 : p true 0 2) (_x15 : ¬ p false 2 6) (_x1 : ¬ p false 0 1) (_x9 : ¬ p false 1 4) (_x16 : p false 3 4) (_x7 : p false 1 2) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h6 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h6)
  have h8 : ¬ p false 4 5 := fun t => c10479 h t _x23 _x15 _x1 _x9 _x16 _x7 _x12 _x14 _x13 _x27 _x29
  have h9 : p true 4 5 := Classical.byContradiction (fun t => c19 h h8 t)
  have h10 : ¬ p true 3 6 := fun t => c821 h h2 _x29 t h0 h4 h9
  have h11 : ¬ p true 0 4 := fun t => c37 h t h1 _x29 h3 h4 h9
  have h12 : ¬ p true 5 6 := fun t => c401 h _x23 h1 h2 h9 t h0
  have h13 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h10)
  have h14 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h11)
  have h15 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h12)
  have h16 : p false 0 2 := Classical.byContradiction (fun t => c10325 h _x15 h14 h7 _x16 t _x1 _x9 h15 h13 _x12 _x14 h5)
  exact c636 h h7 h16 _x13 _x16 h13 h15
theorem c10481 (_x38 : p true 3 5) (_x32 : p true 1 6) (_x40 : ¬ p true 4 5) (_x23 : ¬ p true 0 2) (_x36 : p true 2 6) (_x22 : p true 0 1) (_x30 : p true 1 4) (_x35 : p true 2 5) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h1 : ¬ p true 4 6 := fun t => c813 h _x30 _x29 _x38 _x35 _x36 t
  have h2 : ¬ p true 3 4 := fun t => c839 h _x32 _x30 t _x38 _x35 _x36
  have h3 : ¬ p true 0 3 := fun t => c301 h t _x22 _x32 _x36 _x35 _x38
  exact c1037 h _x23 h3 h0 _x27 _x34 h2 _x40 h1
theorem c10482 (_x40 : ¬ p true 4 5) (_x23 : ¬ p true 0 2) (_x36 : p true 2 6) (_x22 : p true 0 1) (_x30 : p true 1 4) (_x16 : p false 3 4) (_x7 : p false 1 2) (_x33 : p true 2 3) (_x35 : p true 2 5) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h3 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h6 : ¬ p false 1 6 := fun t => c500 h h2 h4 h5 h1 _x7 t
  have h7 : p true 1 6 := Classical.byContradiction (fun t => c11 h h6 t)
  have h8 : ¬ p true 3 5 := fun t => c10481 h t h7 _x40 _x23 _x36 _x22 _x30 _x35 _x34 _x27 _x29
  have h9 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h8)
  have h10 : ¬ p false 5 6 := fun t => c634 h h2 h0 h1 _x16 h9 t
  have h11 : p true 5 6 := Classical.byContradiction (fun t => c21 h h10 t)
  have h12 : ¬ p true 4 6 := fun t => c797 h _x30 _x29 _x33 _x35 h11 t
  have h13 : ¬ p true 0 3 := fun t => c307 h t _x22 h7 h11 _x35 _x33
  have h14 : ¬ p true 3 4 := fun t => c835 h h7 _x30 t _x33 _x35 h11
  exact c1037 h _x23 h13 h3 _x27 _x34 h14 _x40 h12
theorem c10483 (_x1 : ¬ p false 0 1) (_x16 : p false 3 4) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 1 4 := fun t => c10474 h t _x16 _x12 _x14 _x34 _x27 _x29
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c9 h h0 t)
  have h2 : p false 1 2 := Classical.byContradiction (fun t => c10453 h t _x12 _x14 _x34 _x27 _x29)
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h5 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h7 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h7)
  have h9 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h10 : ¬ p false 2 6 := fun t => c10476 h t _x1 h0 _x16 h2 h3 _x14 _x34 h6 _x29
  have h11 : p true 2 6 := Classical.byContradiction (fun t => c15 h h10 t)
  have h12 : ¬ p true 0 2 := fun t => c10480 h t h10 _x1 h0 _x16 h2 _x12 _x14 h5 _x27 _x29
  have h13 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h12)
  have h14 : p true 4 5 := Classical.byContradiction (fun t => c10482 h t h12 h11 h9 h1 _x16 h2 h3 h4 _x34 _x27 _x29)
  have h15 : ¬ p true 3 6 := fun t => c821 h h1 _x29 t h11 h4 h14
  have h16 : ¬ p true 5 6 := fun t => c801 h h1 _x29 h3 h11 t h14
  have h17 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h15)
  have h18 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h16)
  exact c636 h h8 h13 h5 _x16 h17 h18
theorem c10484 (_x16 : p false 3 4) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c10453 h t _x12 _x14 _x34 _x27 _x29)
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h5 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h5)
  have h7 : ¬ p false 1 4 := fun t => c10474 h t _x16 _x12 _x14 _x34 _x27 _x29
  have h8 : p true 1 4 := Classical.byContradiction (fun t => c9 h h7 t)
  have h9 : p false 0 1 := Classical.byContradiction (fun t => c10483 h t _x16 _x12 _x14 _x34 _x27 _x29)
  have h10 : ¬ p false 3 6 := fun t => c146 h h4 h9 h0 h3 _x16 t
  have h11 : ¬ p false 3 5 := fun t => c26 h h6 h9 h0 h3 _x16 t
  have h12 : p true 3 6 := Classical.byContradiction (fun t => c18 h h10 t)
  have h13 : p true 3 5 := Classical.byContradiction (fun t => c17 h h11 t)
  have h14 : p true 4 6 := Classical.byContradiction (fun t => c7978 h t h5 h12 _x29 h7 h11)
  have h15 : ¬ p true 5 6 := fun t => c797 h h8 _x29 h1 h2 t h14
  have h16 : ¬ p true 1 5 := fun t => c849 h t h8 h14 h12 h1 h2
  have h17 : ¬ p true 2 6 := fun t => c813 h h8 _x29 h13 h2 t h14
  have h18 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h15)
  have h19 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h16)
  have h20 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h17)
  have h21 : ¬ p false 4 6 := fun t => c384 h h6 h9 h0 h3 t h18
  have h22 : ¬ p false 4 5 := fun t => c382 h h4 h9 h0 h3 t h18
  have h23 : ¬ p false 0 3 := fun t => c684 h h6 t _x16 h3 h20 h18
  have h24 : ¬ p false 0 4 := fun t => c474 h h4 t h3 h0 h19 h18
  exact c1619 h h23 _x12 h11 h10 h24 h7 h22 h21
theorem c10485 (_x15 : p false 2 6) (_x22 : p true 0 1) (_x9 : p false 1 4) (_x16 : ¬ p false 3 4) (_x7 : p false 1 2) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x13 : p false 2 4) (_x6 : p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h5 : ¬ p false 1 5 := fun t => c492 h _x6 h4 t _x9 _x13 _x15
  have h6 : ¬ p false 4 5 := fun t => c498 h _x6 h4 t _x9 _x7 _x15
  have h7 : p true 1 5 := Classical.byContradiction (fun t => c10 h h5 t)
  have h8 : p true 4 5 := Classical.byContradiction (fun t => c19 h h6 t)
  have h9 : ¬ p true 0 4 := fun t => c59 h t _x22 h7 h2 h1 h0
  have h10 : ¬ p true 0 2 := fun t => c41 h t _x22 _x29 h0 h8 h2
  have h11 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h9)
  have h12 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h10)
  have h13 : ¬ p false 5 6 := fun t => c468 h h4 h11 _x9 _x7 _x15 t
  have h14 : p false 0 3 := Classical.byContradiction (fun t => c10436 h t h12 h6 h5 h13 _x16 _x9 _x12 _x14 _x13 _x6)
  have h15 : ¬ p false 3 6 := fun t => c248 h h11 h14 t _x15 _x7 _x9
  have h16 : ¬ p false 1 3 := fun t => c230 h _x6 h14 t _x9 _x13 _x15
  exact c1662 h h16 _x12 _x16 h15 h5 _x14 h6 h13
theorem c10486 (_x21 : p false 5 6) (_x4 : p false 0 4) (_x11 : ¬ p false 1 6) (_x19 : p false 4 5) (_x15 : ¬ p false 2 6) (_x1 : ¬ p false 0 1) (_x9 : p false 1 4) (_x7 : p false 1 2) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x13 : p false 2 4) (_x6 : p false 0 6) : False := by
  have h0 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : ¬ p false 0 2 := fun t => c430 h _x6 t _x7 _x9 _x19 _x21
  have h4 : ¬ p false 1 5 := fun t => c474 h _x6 _x4 _x13 _x7 t _x21
  have h5 : p true 0 2 := Classical.byContradiction (fun t => c2 h h3 t)
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c1174 h _x1 t h4 _x11 h3 _x12 _x14 _x15)
  have h7 : ¬ p false 3 5 := fun t => c586 h _x6 _x4 _x9 h6 t _x21
  have h8 : ¬ p false 3 6 := fun t => c760 h h6 _x7 _x13 _x19 _x21 t
  have h9 : p true 3 5 := Classical.byContradiction (fun t => c17 h h7 t)
  have h10 : p true 3 6 := Classical.byContradiction (fun t => c18 h h8 t)
  exact c305 h h5 h1 h0 h10 h9 h2
theorem c10487 (_x23 : p true 0 2) (_x42 : p true 5 6) (_x19 : p false 4 5) (_x36 : p true 2 6) (_x1 : ¬ p false 0 1) (_x9 : p false 1 4) (_x37 : p true 3 4) (_x7 : p false 1 2) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x13 : p false 2 4) (_x6 : p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h0)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h5 : ¬ p false 1 6 := fun t => c500 h _x6 h1 _x19 _x13 _x7 t
  have h6 : p true 1 6 := Classical.byContradiction (fun t => c11 h h5 t)
  have h7 : ¬ p true 0 3 := fun t => c307 h t h2 h6 _x42 h4 h3
  have h8 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h7)
  have h9 : ¬ p false 1 3 := fun t => c106 h h1 h8 t _x7 _x13 _x19
  have h10 : ¬ p true 4 6 := fun t => c189 h _x23 h2 h6 t _x37 h3
  have h11 : ¬ p true 3 6 := fun t => c285 h _x23 h2 _x29 t _x42 h4
  have h12 : ¬ p true 3 5 := fun t => c281 h _x23 h2 _x29 t _x42 _x36
  have h13 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h10)
  have h14 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h11)
  have h15 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h12)
  have h16 : ¬ p false 1 5 := fun t => c490 h _x6 h1 t _x7 _x13 h13
  have h17 : ¬ p false 0 2 := fun t => c642 h h1 t _x13 h13 h14 h15
  exact c10292 h _x19 h16 h9 h8 h17 _x1 _x9 h14 _x12 _x14 _x13 h1
theorem c10488 (_x40 : ¬ p true 4 5) (_x1 : ¬ p false 0 1) (_x9 : p false 1 4) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h2 : p false 1 2 := Classical.byContradiction (fun t => c10453 h t _x12 _x14 _x34 _x27 _x29)
  have h3 : ¬ p false 3 4 := fun t => c10484 h t _x12 _x14 _x34 _x27 _x29
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h5 : ¬ p false 2 6 := fun t => c10485 h t h4 _x9 h3 h2 _x12 _x14 h1 h0 _x29
  have h6 : p true 2 6 := Classical.byContradiction (fun t => c15 h h5 t)
  have h7 : p true 3 4 := Classical.byContradiction (fun t => c16 h h3 t)
  have h8 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h9 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h10 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h11 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h10)
  have h12 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h13 : ¬ p false 1 6 := fun t => c500 h h0 h11 h12 h1 h2 t
  have h14 : p true 1 6 := Classical.byContradiction (fun t => c11 h h13 t)
  have h15 : ¬ p true 0 4 := fun t => c179 h t h4 h14 h6 h8 h7
  have h16 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h15)
  have h17 : ¬ p false 5 6 := fun t => c10486 h t h16 h13 h12 h5 _x1 _x9 h2 _x12 _x14 h1 h0
  have h18 : p true 5 6 := Classical.byContradiction (fun t => c21 h h17 t)
  have h19 : ¬ p true 1 4 := fun t => c835 h h14 t h7 h8 h9 h18
  have h20 : ¬ p true 0 3 := fun t => c307 h t h4 h14 h18 h9 h8
  have h21 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h20)
  have h22 : ¬ p false 1 3 := fun t => c106 h h11 h21 t h2 h1 h12
  have h23 : ¬ p true 0 2 := fun t => c10487 h t h18 h12 h6 _x1 _x9 h7 h2 _x12 _x14 h1 h0 _x29
  have h24 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h23)
  have h25 : p true 4 6 := Classical.byContradiction (fun t => c1039 h h23 h20 h10 _x27 h19 _x34 _x40 t)
  have h26 : ¬ p false 3 5 := fun t => c76 h h21 h24 h2 _x9 h12 t
  have h27 : ¬ p true 1 5 := fun t => c851 h h14 t h9 h8 h7 h25
  have h28 : p false 4 6 := Classical.byContradiction (fun t => c1712 h h22 _x12 h3 h26 h13 h5 t h17)
  have h29 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h27)
  exact c490 h h0 h11 h29 h2 h1 h28
theorem c10489 (_x1 : ¬ p false 0 1) (_x9 : p false 1 4) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 3 4 := fun t => c10484 h t _x12 _x14 _x34 _x27 _x29
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c16 h h0 t)
  have h2 : p false 1 2 := Classical.byContradiction (fun t => c10453 h t _x12 _x14 _x34 _x27 _x29)
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h5 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h7 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h7)
  have h9 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h10 : ¬ p false 2 6 := fun t => c10485 h t h9 _x9 h0 h2 _x12 _x14 h5 h6 _x29
  have h11 : p true 2 6 := Classical.byContradiction (fun t => c15 h h10 t)
  have h12 : p true 4 5 := Classical.byContradiction (fun t => c10488 h t _x1 _x9 _x12 _x14 _x34 _x27 _x29)
  have h13 : ¬ p true 0 2 := fun t => c41 h t h9 _x29 h1 h12 h4
  have h14 : ¬ p true 0 4 := fun t => c37 h t h9 _x29 h3 h4 h12
  have h15 : ¬ p true 1 6 := fun t => c807 h t _x29 h1 h12 h4 h11
  have h16 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h13)
  have h17 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h14)
  have h18 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h15)
  have h19 : ¬ p false 4 5 := fun t => c500 h h6 h8 t h5 h2 h18
  have h20 : ¬ p false 5 6 := fun t => c476 h h8 h17 h5 h2 h18 t
  have h21 : p true 5 6 := Classical.byContradiction (fun t => c21 h h20 t)
  have h22 : ¬ p true 1 4 := fun t => c801 h t _x29 h3 h11 h21 h12
  have h23 : ¬ p true 1 2 := fun t => c789 h _x29 t h11 h21 h12 h1
  have h24 : p true 1 5 := Classical.byContradiction (fun t => c893 h h13 h14 h7 _x27 h23 h22 t h15)
  have h25 : ¬ p true 4 6 := fun t => c809 h h24 _x29 h1 t h11 h4
  have h26 : ¬ p true 0 3 := fun t => c295 h t h9 h24 h21 h11 h3
  have h27 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h25)
  have h28 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h26)
  have h29 : ¬ p false 1 5 := fun t => c490 h h6 h8 t h2 h5 h27
  have h30 : ¬ p false 1 3 := fun t => c226 h h6 h28 t h2 h5 h27
  have h31 : ¬ p false 3 6 := fun t => c196 h h28 h16 h2 _x9 h27 t
  exact c1662 h h30 _x12 h0 h31 h29 _x14 h19 h20
theorem c10490 (_x18 : p false 3 6) (_x4 : p false 0 4) (_x21 : ¬ p false 5 6) (_x19 : ¬ p false 4 5) (_x10 : ¬ p false 1 5) (_x15 : p false 2 6) (_x1 : p false 0 1) (_x9 : p false 1 4) (_x16 : ¬ p false 3 4) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x13 : p false 2 4) : False := by
  have h0 : ¬ p false 0 3 := fun t => c168 h t _x1 _x9 _x13 _x15 _x18
  have h1 : ¬ p false 1 3 := fun t => c162 h _x4 _x1 t _x18 _x15 _x13
  exact c1682 h h0 h1 _x12 _x16 _x10 _x14 _x19 _x21
theorem c10491 (_x18 : ¬ p false 3 6) (_x21 : ¬ p false 5 6) (_x19 : ¬ p false 4 5) (_x10 : ¬ p false 1 5) (_x15 : p false 2 6) (_x9 : p false 1 4) (_x16 : ¬ p false 3 4) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x13 : p false 2 4) (_x6 : p false 0 6) : False := by
  have h0 : p false 0 3 := Classical.byContradiction (fun t => c1667 h t _x12 _x16 _x18 _x10 _x14 _x19 _x21)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c1662 h t _x12 _x16 _x18 _x10 _x14 _x19 _x21)
  exact c230 h _x6 h0 h1 _x9 _x13 _x15
theorem c10492 (_x15 : p false 2 6) (_x1 : p false 0 1) (_x9 : p false 1 4) (_x16 : ¬ p false 3 4) (_x7 : p false 1 2) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x13 : p false 2 4) (_x6 : p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h3 : ¬ p false 1 5 := fun t => c492 h _x6 h2 t _x9 _x13 _x15
  have h4 : ¬ p false 4 5 := fun t => c498 h _x6 h2 t _x9 _x7 _x15
  have h5 : ¬ p false 5 6 := fun t => c396 h h2 _x1 _x9 _x13 _x15 t
  have h6 : p true 1 5 := Classical.byContradiction (fun t => c10 h h3 t)
  have h7 : p true 4 5 := Classical.byContradiction (fun t => c19 h h4 t)
  have h8 : p false 3 6 := Classical.byContradiction (fun t => c10491 h t h5 h4 h3 _x15 _x9 _x16 _x12 _x14 _x13 _x6)
  have h9 : ¬ p false 0 3 := fun t => c168 h t _x1 _x9 _x13 _x15 h8
  have h10 : ¬ p false 0 4 := fun t => c10490 h h8 t h5 h4 h3 _x15 _x1 _x9 _x16 _x12 _x14 _x13
  have h11 : ¬ p false 0 2 := fun t => c10436 h h9 t h4 h3 h5 _x16 _x9 _x12 _x14 _x13 _x6
  have h12 : p true 0 4 := Classical.byContradiction (fun t => c4 h h10 t)
  have h13 : p true 0 2 := Classical.byContradiction (fun t => c2 h h11 t)
  exact c85 h h12 h13 h0 _x29 h6 h7
theorem c10493 (_x21 : p false 5 6) (_x1 : p false 0 1) (_x9 : p false 1 4) (_x16 : ¬ p false 3 4) (_x7 : p false 1 2) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x13 : p false 2 4) (_x6 : p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 2 6 := fun t => c10492 h t _x1 _x9 _x16 _x7 _x12 _x14 _x13 _x6 _x29
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c15 h h0 t)
  have h2 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h4 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h4)
  have h6 : ¬ p false 4 6 := fun t => c384 h h5 _x1 _x7 _x13 t _x21
  have h7 : ¬ p false 4 5 := fun t => c382 h _x6 _x1 _x7 _x13 t _x21
  have h8 : p true 4 6 := Classical.byContradiction (fun t => c20 h h6 t)
  have h9 : ¬ p true 1 5 := fun t => c809 h t _x29 h2 h8 h1 h3
  have h10 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h9)
  have h11 : ¬ p false 0 2 := fun t => c442 h _x6 t _x13 _x9 h10 _x21
  have h12 : ¬ p false 0 4 := fun t => c474 h _x6 t _x13 _x7 h10 _x21
  exact c1468 h h11 _x12 _x14 h0 h12 _x16 h7 h6
theorem c10494 (_x23 : p true 0 2) (_x40 : ¬ p true 4 5) (_x21 : ¬ p false 5 6) (_x15 : ¬ p false 2 6) (_x1 : p false 0 1) (_x16 : ¬ p false 3 4) (_x7 : p false 1 2) (_x12 : ¬ p false 2 3) (_x35 : p true 2 5) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h1 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h3 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h6 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h7 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h8 : ¬ p false 1 6 := fun t => c500 h h5 h4 h7 h6 _x7 t
  have h9 : p true 1 6 := Classical.byContradiction (fun t => c11 h h8 t)
  have h10 : ¬ p true 1 4 := fun t => c835 h h9 t h0 h2 _x35 h1
  have h11 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h12 : ¬ p true 0 3 := fun t => c337 h t _x23 _x35 h1 h9 _x29
  have h13 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h12)
  have h14 : ¬ p false 1 3 := fun t => c106 h h4 h13 t _x7 h6 h7
  have h15 : ¬ p false 3 5 := fun t => c28 h h13 _x1 _x7 h6 h7 t
  have h16 : p true 3 5 := Classical.byContradiction (fun t => c17 h h15 t)
  have h17 : p false 4 6 := Classical.byContradiction (fun t => c1712 h h14 _x12 _x16 h15 h8 _x15 t _x21)
  have h18 : ¬ p true 0 1 := fun t => c281 h _x23 t _x29 h16 h1 h11
  have h19 : ¬ p false 1 5 := fun t => c490 h h5 h4 t _x7 h6 h17
  have h20 : p true 4 6 := Classical.byContradiction (fun t => c1044 h h18 h12 h3 _x27 h10 _x34 _x40 t)
  have h21 : p true 1 5 := Classical.byContradiction (fun t => c10 h h19 t)
  exact c809 h h21 _x29 h0 h20 h11 _x35
theorem c10495 (_x18 : p false 3 6) (_x20 : ¬ p false 4 6) (_x11 : ¬ p false 1 6) (_x19 : p false 4 5) (_x21 : ¬ p false 5 6) (_x15 : ¬ p false 2 6) (_x1 : p false 0 1) (_x9 : p false 1 4) (_x16 : ¬ p false 3 4) (_x12 : ¬ p false 2 3) (_x6 : p false 0 6) (_x5 : p false 0 5) : False := by
  have h0 : ¬ p false 3 5 := fun t => c518 h _x6 _x1 _x9 _x19 t _x18
  have h1 : ¬ p false 1 3 := fun t => c618 h _x6 _x5 _x19 _x9 t _x18
  exact c1712 h h1 _x12 _x16 h0 _x11 _x15 _x20 _x21
theorem c10496 (_x20 : ¬ p false 4 6) (_x2 : p false 0 2) (_x11 : ¬ p false 1 6) (_x19 : p false 4 5) (_x21 : ¬ p false 5 6) (_x15 : ¬ p false 2 6) (_x1 : p false 0 1) (_x9 : p false 1 4) (_x16 : ¬ p false 3 4) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x13 : p false 2 4) (_x6 : p false 0 6) (_x5 : p false 0 5) : False := by
  have h0 : ¬ p false 3 6 := fun t => c10495 h t _x20 _x11 _x19 _x21 _x15 _x1 _x9 _x16 _x12 _x6 _x5
  have h1 : ¬ p false 0 3 := fun t => c5002 h h0 _x20 _x14 _x15 t _x2 _x1
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c1717 h h1 _x12 _x16 t _x11 _x15 _x20 _x21)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c1732 h h1 t _x12 _x16 _x11 _x15 _x20 _x21)
  exact c90 h _x5 _x2 _x13 _x9 h3 h2
theorem c10497 (_x40 : ¬ p true 4 5) (_x9 : p false 1 4) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h2 : p false 1 2 := Classical.byContradiction (fun t => c10453 h t _x12 _x14 _x34 _x27 _x29)
  have h3 : ¬ p false 3 4 := fun t => c10484 h t _x12 _x14 _x34 _x27 _x29
  have h4 : p false 0 1 := Classical.byContradiction (fun t => c10489 h t _x9 _x12 _x14 _x34 _x27 _x29)
  have h5 : ¬ p false 5 6 := fun t => c10493 h t h4 _x9 h3 h2 _x12 _x14 h1 h0 _x29
  have h6 : p true 5 6 := Classical.byContradiction (fun t => c21 h h5 t)
  have h7 : ¬ p false 2 6 := fun t => c10492 h t h4 _x9 h3 h2 _x12 _x14 h1 h0 _x29
  have h8 : p true 2 6 := Classical.byContradiction (fun t => c15 h h7 t)
  have h9 : p true 3 4 := Classical.byContradiction (fun t => c16 h h3 t)
  have h10 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h11 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h12 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h13 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h12)
  have h14 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h15 : ¬ p false 1 6 := fun t => c500 h h0 h13 h14 h1 h2 t
  have h16 : p true 1 6 := Classical.byContradiction (fun t => c11 h h15 t)
  have h17 : ¬ p true 1 4 := fun t => c835 h h16 t h9 h10 h11 h6
  have h18 : ¬ p true 0 2 := fun t => c10494 h t _x40 h5 h7 h4 h3 h2 _x12 h11 _x34 _x27 _x29
  have h19 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h18)
  have h20 : p false 4 6 := Classical.byContradiction (fun t => c10496 h t h19 h15 h14 h5 h7 h4 _x9 h3 _x12 _x14 h1 h0 h13)
  have h21 : ¬ p false 1 5 := fun t => c490 h h0 h13 t h2 h1 h20
  have h22 : p true 1 5 := Classical.byContradiction (fun t => c10 h h21 t)
  have h23 : ¬ p true 4 6 := fun t => c809 h h22 _x29 h9 t h8 h11
  have h24 : p true 0 1 := Classical.byContradiction (fun t => c3941 h _x27 h18 t h8 h17 h10 _x40 h22 h16 _x34 h23)
  have h25 : p true 0 3 := Classical.byContradiction (fun t => c1039 h h18 t h12 _x27 h17 _x34 _x40 h23)
  exact c307 h h25 h24 h16 h6 h11 h10
theorem c10498 (_x10 : p false 1 5) (_x24 : ¬ p true 0 3) (_x23 : p true 0 2) (_x28 : ¬ p true 1 2) (_x30 : ¬ p true 1 4) (_x32 : ¬ p true 1 6) (_x42 : p true 5 6) (_x15 : ¬ p false 2 6) (_x9 : p false 1 4) (_x16 : ¬ p false 3 4) (_x7 : p false 1 2) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h4 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h5 : ¬ p false 4 5 := fun t => c500 h h3 h2 t _x13 _x7 h4
  have h6 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h7 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h8 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h9 : ¬ p false 4 6 := fun t => c490 h h3 h2 _x10 _x7 _x13 t
  have h10 : p true 4 6 := Classical.byContradiction (fun t => c20 h h9 t)
  have h11 : ¬ p true 1 5 := fun t => c809 h t _x29 h7 h10 h6 h8
  have h12 : p true 0 4 := Classical.byContradiction (fun t => c888 h _x24 t h1 _x27 _x28 _x30 h11 _x32)
  have h13 : ¬ p true 3 6 := fun t => c655 h h12 _x23 h8 _x42 t h7
  have h14 : ¬ p true 3 5 := fun t => c667 h h12 _x23 h6 _x42 t h7
  have h15 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h13)
  have h16 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h14)
  have h17 : ¬ p false 0 4 := fun t => c590 h h3 t _x9 _x10 h16 h15
  have h18 : ¬ p false 0 2 := fun t => c212 h h0 t _x13 _x9 h4 h15
  exact c1468 h h18 _x12 _x14 _x15 h17 _x16 h5 h9
theorem c10499 (_x23 : p true 0 2) (_x40 : p true 4 5) (_x1 : p false 0 1) (_x9 : p false 1 4) (_x16 : ¬ p false 3 4) (_x7 : p false 1 2) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h0)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h3 : ¬ p false 2 6 := fun t => c10492 h t _x1 _x9 _x16 _x7 _x12 _x14 _x13 h2 _x29
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c15 h h3 t)
  have h5 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h6 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h7 : ¬ p true 1 6 := fun t => c807 h t _x29 h6 _x40 h5 h4
  have h8 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h7)
  have h9 : ¬ p false 4 5 := fun t => c500 h h2 h1 t _x13 _x7 h8
  have h10 : ¬ p false 5 6 := fun t => c10493 h t _x1 _x9 _x16 _x7 _x12 _x14 _x13 h2 _x29
  have h11 : p true 5 6 := Classical.byContradiction (fun t => c21 h h10 t)
  have h12 : ¬ p true 1 2 := fun t => c789 h _x29 t h4 h11 _x40 h6
  have h13 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h14 : ¬ p true 1 4 := fun t => c801 h t _x29 h13 h4 h11 _x40
  have h15 : ¬ p true 0 3 := fun t => c669 h t _x23 h4 h11 _x40 h6
  have h16 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h15)
  have h17 : ¬ p false 1 5 := fun t => c10498 h t h15 _x23 h12 h14 h7 h11 h3 _x9 _x16 _x7 _x12 _x14 _x13 _x27 _x29
  have h18 : p true 1 5 := Classical.byContradiction (fun t => c10 h h17 t)
  have h19 : ¬ p true 4 6 := fun t => c809 h h18 _x29 h6 t h4 h5
  have h20 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h19)
  have h21 : ¬ p false 3 6 := fun t => c148 h h16 _x1 _x7 _x13 h20 t
  have h22 : ¬ p false 1 3 := fun t => c226 h h2 h16 t _x7 _x13 h20
  exact c1662 h h22 _x12 _x16 h21 h17 _x14 h9 h10
theorem c10500 (_x31 : ¬ p true 1 5) (_x23 : ¬ p true 0 2) (_x28 : ¬ p true 1 2) (_x30 : ¬ p true 1 4) (_x32 : ¬ p true 1 6) (_x40 : p true 4 5) (_x42 : p true 5 6) (_x36 : p true 2 6) (_x33 : p true 2 3) (_x27 : ¬ p true 0 6) (_x26 : ¬ p true 0 5) : False := by
  have h0 : p true 0 3 := Classical.byContradiction (fun t => c898 h _x23 t _x26 _x27 _x28 _x30 _x31 _x32)
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c893 h _x23 t _x26 _x27 _x28 _x30 _x31 _x32)
  exact c681 h h1 h0 _x33 _x36 _x42 _x40
theorem c10501 (_x9 : p false 1 4) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 3 4 := fun t => c10484 h t _x12 _x14 _x34 _x27 _x29
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c16 h h0 t)
  have h2 : p false 1 2 := Classical.byContradiction (fun t => c10453 h t _x12 _x14 _x34 _x27 _x29)
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h5 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h7 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h7)
  have h9 : p false 0 1 := Classical.byContradiction (fun t => c10489 h t _x9 _x12 _x14 _x34 _x27 _x29)
  have h10 : ¬ p false 2 6 := fun t => c10492 h t h9 _x9 h0 h2 _x12 _x14 h5 h6 _x29
  have h11 : p true 2 6 := Classical.byContradiction (fun t => c15 h h10 t)
  have h12 : ¬ p false 5 6 := fun t => c10493 h t h9 _x9 h0 h2 _x12 _x14 h5 h6 _x29
  have h13 : p true 5 6 := Classical.byContradiction (fun t => c21 h h12 t)
  have h14 : p true 4 5 := Classical.byContradiction (fun t => c10497 h t _x9 _x12 _x14 _x34 _x27 _x29)
  have h15 : ¬ p true 1 6 := fun t => c807 h t _x29 h1 h14 h4 h11
  have h16 : ¬ p true 1 4 := fun t => c801 h t _x29 h3 h11 h13 h14
  have h17 : ¬ p true 1 2 := fun t => c789 h _x29 t h11 h13 h14 h1
  have h18 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h15)
  have h19 : ¬ p false 4 5 := fun t => c500 h h6 h8 t h5 h2 h18
  have h20 : ¬ p true 0 2 := fun t => c10499 h t h14 h9 _x9 h0 h2 _x12 _x14 h5 _x27 _x29
  have h21 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h20)
  have h22 : p true 1 5 := Classical.byContradiction (fun t => c10500 h t h20 h17 h16 h15 h14 h13 h11 h3 _x27 h7)
  have h23 : ¬ p true 4 6 := fun t => c809 h h22 _x29 h1 t h11 h4
  have h24 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h23)
  have h25 : ¬ p false 1 5 := fun t => c490 h h6 h8 t h2 h5 h24
  have h26 : p false 0 3 := Classical.byContradiction (fun t => c10436 h t h21 h19 h25 h12 h0 _x9 _x12 _x14 h5 h6)
  have h27 : ¬ p false 3 6 := fun t => c212 h h26 h21 h5 _x9 h18 t
  have h28 : ¬ p false 1 3 := fun t => c216 h h26 h21 h5 h24 h18 t
  exact c1662 h h28 _x12 h0 h27 h25 _x14 h19 h12
theorem c10502 (_x23 : p true 0 2) (_x19 : p false 4 5) (_x15 : p false 2 6) (_x22 : p true 0 1) (_x30 : p true 1 4) (_x37 : p true 3 4) (_x7 : p false 1 2) (_x33 : p true 2 3) (_x35 : p true 2 5) (_x13 : p false 2 4) (_x6 : p false 0 6) (_x5 : p false 0 5) : False := by
  have h0 : ¬ p false 1 6 := fun t => c500 h _x6 _x5 _x19 _x13 _x7 t
  have h1 : p true 1 6 := Classical.byContradiction (fun t => c11 h h0 t)
  have h2 : ¬ p true 3 5 := fun t => c53 h _x23 _x22 _x30 _x37 t _x35
  have h3 : ¬ p true 4 6 := fun t => c189 h _x23 _x22 h1 t _x37 _x33
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h2)
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h3)
  have h6 : ¬ p false 0 3 := fun t => c694 h _x6 t h4 _x19 _x13 _x15
  have h7 : ¬ p false 1 5 := fun t => c490 h _x6 _x5 t _x7 _x13 h5
  have h8 : p true 0 3 := Classical.byContradiction (fun t => c3 h h6 t)
  have h9 : p true 1 5 := Classical.byContradiction (fun t => c10 h h7 t)
  exact c101 h h8 _x23 _x35 h9 _x30 _x37
theorem c10503 (_x10 : p false 1 5) (_x23 : ¬ p true 0 2) (_x40 : ¬ p true 4 5) (_x21 : p false 5 6) (_x22 : p true 0 1) (_x9 : ¬ p false 1 4) (_x37 : p true 3 4) (_x7 : p false 1 2) (_x33 : p true 2 3) (_x35 : p true 2 5) (_x34 : ¬ p true 2 4) (_x6 : p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h6 : ¬ p false 1 6 := fun t => c500 h _x6 h3 h5 h4 _x7 t
  have h7 : p true 1 6 := Classical.byContradiction (fun t => c11 h h6 t)
  have h8 : ¬ p true 5 6 := fun t => c835 h h7 h1 _x37 _x33 _x35 t
  have h9 : ¬ p false 4 6 := fun t => c434 h _x6 h0 _x7 _x10 h5 t
  have h10 : ¬ p false 0 4 := fun t => c474 h _x6 t h4 _x7 _x10 _x21
  have h11 : p true 4 6 := Classical.byContradiction (fun t => c20 h h9 t)
  have h12 : p true 0 4 := Classical.byContradiction (fun t => c4 h h10 t)
  have h13 : ¬ p true 1 5 := fun t => c851 h h7 t _x35 _x33 _x37 h11
  have h14 : ¬ p true 2 6 := fun t => c157 h h12 _x22 _x29 _x33 t h11
  have h15 : p true 1 2 := Classical.byContradiction (fun t => c1549 h _x23 t _x34 h14 h2 h13 _x40 h8)
  have h16 : p false 3 5 := Classical.byContradiction (fun t => c7932 h h15 _x29 _x9 t)
  have h17 : ¬ p true 3 6 := fun t => c145 h h12 _x22 h15 _x33 t h11
  have h18 : ¬ p false 3 6 := fun t => c638 h _x6 h0 h4 h5 h16 t
  exact c18 h h18 h17
theorem c10504 (_x18 : p false 3 6) (_x4 : p false 0 4) (_x10 : ¬ p false 1 5) (_x11 : ¬ p false 1 6) (_x19 : p false 4 5) (_x15 : p false 2 6) (_x1 : ¬ p false 0 1) (_x9 : ¬ p false 1 4) (_x16 : ¬ p false 3 4) (_x12 : ¬ p false 2 3) (_x13 : p false 2 4) (_x5 : p false 0 5) : False := by
  have h0 : ¬ p false 3 5 := fun t => c712 h _x5 _x4 _x13 _x15 _x18 t
  have h1 : ¬ p false 0 3 := fun t => c698 h _x5 t _x18 _x15 _x13 _x19
  exact c1221 h _x1 _x9 _x10 _x11 h1 _x12 _x16 h0
theorem c10505 (_x40 : ¬ p true 4 5) (_x21 : p false 5 6) (_x15 : p false 2 6) (_x1 : ¬ p false 0 1) (_x9 : ¬ p false 1 4) (_x16 : ¬ p false 3 4) (_x7 : p false 1 2) (_x12 : ¬ p false 2 3) (_x35 : p true 2 5) (_x34 : ¬ p true 2 4) (_x6 : p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h2 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h5 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h5)
  have h7 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h8 : ¬ p false 1 6 := fun t => c500 h _x6 h6 h7 h4 _x7 t
  have h9 : ¬ p true 0 2 := fun t => c10502 h t h7 _x15 h0 h1 h2 _x7 h3 _x35 h4 _x6 h6
  have h10 : ¬ p false 1 5 := fun t => c10503 h t h9 _x40 _x21 h0 _x9 h2 _x7 h3 _x35 _x34 _x6 _x29
  have h11 : p true 1 5 := Classical.byContradiction (fun t => c10 h h10 t)
  have h12 : ¬ p true 0 4 := fun t => c59 h t h0 h11 _x35 h3 h2
  have h13 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h12)
  have h14 : ¬ p false 3 6 := fun t => c10504 h t h13 h10 h8 h7 _x15 _x1 _x9 _x16 _x12 h4 h6
  have h15 : p false 3 5 := Classical.byContradiction (fun t => c7913 h _x16 h14 h13 h8 _x1 _x21 _x12 _x29 _x9 t)
  have h16 : p false 0 3 := Classical.byContradiction (fun t => c1220 h _x1 _x9 h10 h8 t _x12 _x16 h14)
  exact c694 h _x6 h16 h15 h7 h4 _x15
theorem c10506 (_x21 : p false 5 6) (_x15 : p false 2 6) (_x1 : ¬ p false 0 1) (_x9 : ¬ p false 1 4) (_x16 : ¬ p false 3 4) (_x7 : p false 1 2) (_x12 : ¬ p false 2 3) (_x35 : p true 2 5) (_x34 : ¬ p true 2 4) (_x6 : p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h2 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h5 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h5)
  have h7 : p true 4 5 := Classical.byContradiction (fun t => c10505 h t _x21 _x15 _x1 _x9 _x16 _x7 _x12 _x35 _x34 _x6 _x29)
  have h8 : ¬ p true 0 2 := fun t => c41 h t h0 _x29 h2 h7 _x35
  have h9 : ¬ p true 0 4 := fun t => c37 h t h0 _x29 h3 _x35 h7
  have h10 : ¬ p true 0 3 := fun t => c55 h t h0 h1 h7 _x35 h3
  have h11 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h9)
  have h12 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h10)
  have h13 : ¬ p false 1 5 := fun t => c474 h _x6 h11 h4 _x7 t _x21
  have h14 : ¬ p false 1 6 := fun t => c476 h h6 h11 h4 _x7 t _x21
  have h15 : ¬ p false 3 5 := fun t => c696 h h11 h12 t _x21 _x15 h4
  have h16 : p true 1 5 := Classical.byContradiction (fun t => c10 h h13 t)
  have h17 : p true 1 6 := Classical.byContradiction (fun t => c11 h h14 t)
  have h18 : ¬ p true 3 6 := fun t => c8000 h _x1 h5 t _x29 _x9 h15
  have h19 : ¬ p true 4 6 := fun t => c851 h h17 h16 _x35 h3 h2 t
  have h20 : ¬ p true 2 6 := fun t => c807 h h17 _x29 h2 h7 _x35 t
  have h21 : ¬ p true 5 6 := fun t => c835 h h17 h1 h2 h3 _x35 t
  exact c1137 h h8 h10 h9 h5 h20 h18 h19 h21
theorem c10507 (_x15 : p false 2 6) (_x1 : ¬ p false 0 1) (_x9 : ¬ p false 1 4) (_x16 : ¬ p false 3 4) (_x7 : p false 1 2) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x34 : ¬ p true 2 4) (_x6 : p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h2 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h5 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h6 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h6)
  have h8 : ¬ p false 5 6 := fun t => c10506 h t _x15 _x1 _x9 _x16 _x7 _x12 h4 _x34 _x6 _x29
  have h9 : p true 5 6 := Classical.byContradiction (fun t => c21 h h8 t)
  have h10 : ¬ p true 4 6 := fun t => c797 h h1 _x29 h3 h4 h9 t
  have h11 : ¬ p true 1 6 := fun t => c835 h t h1 h2 h3 h4 h9
  have h12 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h10)
  have h13 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h11)
  have h14 : ¬ p false 1 5 := fun t => c490 h _x6 h7 t _x7 h5 h12
  have h15 : ¬ p false 4 5 := fun t => c500 h _x6 h7 t h5 _x7 h13
  have h16 : p true 1 5 := Classical.byContradiction (fun t => c10 h h14 t)
  have h17 : p true 4 5 := Classical.byContradiction (fun t => c19 h h15 t)
  have h18 : ¬ p true 0 4 := fun t => c59 h t h0 h16 h4 h3 h2
  have h19 : ¬ p true 0 2 := fun t => c41 h t h0 _x29 h2 h17 h4
  have h20 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h18)
  have h21 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h19)
  exact c7945 h _x12 _x14 h15 h13 h8 h20 _x15 h14 h12 h21 _x7 h5 _x6
theorem c10508 (_x19 : p false 4 5) (_x15 : ¬ p false 2 6) (_x1 : ¬ p false 0 1) (_x9 : ¬ p false 1 4) (_x37 : p true 3 4) (_x7 : p false 1 2) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x13 : p false 2 4) (_x6 : p false 0 6) (_x5 : p false 0 5) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h5 : ¬ p false 1 6 := fun t => c500 h _x6 _x5 _x19 _x13 _x7 t
  have h6 : p true 1 6 := Classical.byContradiction (fun t => c11 h h5 t)
  have h7 : ¬ p true 5 6 := fun t => c835 h h6 h2 _x37 h3 h4 t
  have h8 : ¬ p true 3 5 := fun t => c839 h h6 h2 _x37 t h4 h0
  have h9 : ¬ p true 0 4 := fun t => c179 h t h1 h6 h0 h3 _x37
  have h10 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h7)
  have h11 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h8)
  have h12 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h9)
  have h13 : ¬ p false 1 3 := fun t => c134 h _x5 h12 _x13 _x7 t h11
  have h14 : ¬ p false 1 5 := fun t => c474 h _x6 h12 _x13 _x7 t h10
  have h15 : p false 0 2 := Classical.byContradiction (fun t => c1179 h _x1 h13 _x9 h5 t _x12 _x14 _x15)
  have h16 : p true 1 5 := Classical.byContradiction (fun t => c10 h h14 t)
  have h17 : ¬ p false 3 6 := fun t => c638 h _x6 h15 _x13 _x19 h11 t
  have h18 : ¬ p true 3 6 := fun t => c841 h h16 h2 _x37 t h0 h4
  exact c18 h h17 h18
theorem c10509 (_x1 : ¬ p false 0 1) (_x9 : ¬ p false 1 4) (_x16 : ¬ p false 3 4) (_x7 : p false 1 2) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x34 : ¬ p true 2 4) (_x6 : p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h5 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h5)
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h8 : ¬ p false 2 6 := fun t => c10507 h t _x1 _x9 _x16 _x7 _x12 _x14 _x34 _x6 _x29
  have h9 : p true 2 6 := Classical.byContradiction (fun t => c15 h h8 t)
  have h10 : ¬ p false 4 5 := fun t => c10508 h t h8 _x1 _x9 h1 _x7 _x12 _x14 h4 _x6 h6
  have h11 : p true 4 5 := Classical.byContradiction (fun t => c19 h h10 t)
  have h12 : ¬ p true 0 4 := fun t => c37 h t h7 _x29 h2 h3 h11
  have h13 : ¬ p true 5 6 := fun t => c801 h h0 _x29 h2 h9 t h11
  have h14 : ¬ p true 1 6 := fun t => c807 h t _x29 h1 h11 h3 h9
  have h15 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h12)
  have h16 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h13)
  have h17 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h14)
  exact c476 h h6 h15 h4 _x7 h17 h16
theorem c10510 (_x19 : p false 4 5) (_x15 : p false 2 6) (_x1 : p false 0 1) (_x30 : p true 1 4) (_x7 : p false 1 2) (_x33 : p true 2 3) (_x35 : p true 2 5) (_x13 : p false 2 4) (_x6 : p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h0)
  have h2 : ¬ p false 5 6 := fun t => c382 h _x6 _x1 _x7 _x13 _x19 t
  have h3 : ¬ p false 4 6 := fun t => c390 h h1 _x1 _x7 _x15 t _x19
  have h4 : p true 5 6 := Classical.byContradiction (fun t => c21 h h2 t)
  have h5 : p true 4 6 := Classical.byContradiction (fun t => c20 h h3 t)
  exact c797 h _x30 _x29 _x33 _x35 h4 h5
theorem c10511 (_x23 : p true 0 2) (_x25 : p true 0 4) (_x21 : p false 5 6) (_x40 : p true 4 5) (_x15 : p false 2 6) (_x1 : p false 0 1) (_x30 : p true 1 4) (_x7 : p false 1 2) (_x35 : p true 2 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 3 := fun t => c105 h t _x23 _x35 _x40 _x30 _x29
  have h1 : ¬ p true 3 5 := fun t => c103 h _x25 _x23 _x35 t _x29 _x30
  have h2 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h0)
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h1)
  exact c272 h h2 _x1 _x7 _x15 _x21 h3
theorem c10512 (_x18 : p false 3 6) (_x17 : ¬ p false 3 5) (_x10 : p false 1 5) (_x2 : p false 0 2) (_x4 : ¬ p false 0 4) (_x20 : ¬ p false 4 6) (_x21 : p false 5 6) (_x19 : ¬ p false 4 5) (_x15 : p false 2 6) (_x9 : ¬ p false 1 4) (_x7 : p false 1 2) (_x12 : ¬ p false 2 3) (_x5 : p false 0 5) : False := by
  have h0 : ¬ p false 1 3 := fun t => c312 h _x5 _x2 _x7 t _x18 _x21
  have h1 : ¬ p false 0 3 := fun t => c368 h _x5 t _x18 _x15 _x7 _x10
  exact c1634 h h1 h0 _x12 _x17 _x4 _x9 _x19 _x20
theorem c10513 (_x17 : ¬ p false 3 5) (_x10 : p false 1 5) (_x5 : p false 0 5) (_x2 : p false 0 2) (_x4 : ¬ p false 0 4) (_x20 : ¬ p false 4 6) (_x21 : p false 5 6) (_x19 : ¬ p false 4 5) (_x15 : p false 2 6) (_x9 : ¬ p false 1 4) (_x7 : p false 1 2) (_x12 : ¬ p false 2 3) : False := by
  have h0 : ¬ p false 3 6 := fun t => c10512 h t _x17 _x10 _x2 _x4 _x20 _x21 _x19 _x15 _x9 _x7 _x12 _x5
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c1614 h t _x12 _x17 h0 _x4 _x9 _x19 _x20)
  have h2 : p false 0 3 := Classical.byContradiction (fun t => c1619 h t _x12 _x17 h0 _x4 _x9 _x19 _x20)
  exact c344 h h2 _x2 _x15 _x21 _x10 h1
theorem c10514 (_x17 : p false 3 5) (_x2 : p false 0 2) (_x4 : ¬ p false 0 4) (_x11 : p false 1 6) (_x20 : ¬ p false 4 6) (_x21 : p false 5 6) (_x19 : ¬ p false 4 5) (_x15 : p false 2 6) (_x1 : p false 0 1) (_x9 : ¬ p false 1 4) (_x7 : p false 1 2) (_x12 : ¬ p false 2 3) (_x6 : p false 0 6) (_x5 : p false 0 5) : False := by
  have h0 : ¬ p false 1 3 := fun t => c378 h _x6 _x5 _x17 t _x7 _x15
  have h1 : ¬ p false 3 6 := fun t => c270 h _x5 _x1 _x7 _x15 t _x17
  have h2 : ¬ p false 0 3 := fun t => c320 h t _x2 _x7 _x11 _x21 _x17
  exact c1629 h h2 h0 _x12 h1 _x4 _x9 _x19 _x20
theorem c10515 (_x21 : p false 5 6) (_x15 : p false 2 6) (_x1 : p false 0 1) (_x9 : ¬ p false 1 4) (_x7 : p false 1 2) (_x12 : ¬ p false 2 3) (_x35 : p true 2 5) (_x13 : p false 2 4) (_x6 : p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h2 : ¬ p false 4 5 := fun t => c10510 h t _x15 _x1 h1 _x7 h0 _x35 _x13 _x6 _x29
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c19 h h2 t)
  have h4 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h4)
  have h6 : ¬ p false 4 6 := fun t => c384 h h5 _x1 _x7 _x13 t _x21
  have h7 : p true 4 6 := Classical.byContradiction (fun t => c20 h h6 t)
  have h8 : ¬ p true 1 6 := fun t => c795 h t _x29 h0 _x35 h3 h7
  have h9 : ¬ p true 5 6 := fun t => c797 h h1 _x29 h0 _x35 t h7
  have h10 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h8)
  have h11 : ¬ p false 0 4 := fun t => c476 h h5 t _x13 _x7 h10 _x21
  have h12 : p true 0 4 := Classical.byContradiction (fun t => c4 h h11 t)
  have h13 : ¬ p true 0 1 := fun t => c37 h h12 t _x29 h0 _x35 h3
  have h14 : ¬ p true 0 2 := fun t => c10511 h t h12 _x21 h3 _x15 _x1 h1 _x7 _x35 _x29
  have h15 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h14)
  have h16 : ¬ p false 3 5 := fun t => c10514 h t h15 h11 h10 h6 _x21 h2 _x15 _x1 _x9 _x7 _x12 _x6 h5
  have h17 : p true 3 5 := Classical.byContradiction (fun t => c17 h h16 t)
  have h18 : ¬ p false 1 5 := fun t => c10513 h h16 t h5 h15 h11 h6 _x21 h2 _x15 _x9 _x7 _x12
  have h19 : ¬ p true 2 6 := fun t => c813 h h1 _x29 h17 _x35 t h7
  have h20 : p true 1 5 := Classical.byContradiction (fun t => c10 h h18 t)
  have h21 : p true 3 6 := Classical.byContradiction (fun t => c3610 h h4 h14 h13 h1 t h8 h20 h0 h9 h19 _x35)
  exact c849 h h20 h1 h7 h21 h0 _x35
theorem c10516 (_x23 : p true 0 2) (_x11 : p false 1 6) (_x21 : ¬ p false 5 6) (_x19 : ¬ p false 4 5) (_x15 : p false 2 6) (_x30 : p true 1 4) (_x7 : p false 1 2) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x13 : p false 2 4) (_x6 : p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h0)
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h4 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h5 : ¬ p true 4 6 := fun t => c797 h _x30 _x29 h2 h3 h4 t
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h5)
  have h7 : ¬ p false 1 5 := fun t => c490 h _x6 h1 t _x7 _x13 h6
  have h8 : p true 1 5 := Classical.byContradiction (fun t => c10 h h7 t)
  have h9 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h10 : ¬ p true 0 3 := fun t => c105 h t _x23 h3 h9 _x30 _x29
  have h11 : ¬ p true 0 4 := fun t => c85 h t _x23 h2 _x29 h8 h9
  have h12 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h10)
  have h13 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h11)
  exact c7944 h h12 _x12 _x14 _x19 _x11 _x21 h13 _x15 h7 h6 _x7 _x13 _x6
theorem c10517 (_x15 : p false 2 6) (_x1 : p false 0 1) (_x9 : ¬ p false 1 4) (_x16 : ¬ p false 3 4) (_x7 : p false 1 2) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x13 : p false 2 4) (_x6 : p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h4 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h4)
  have h6 : ¬ p false 4 5 := fun t => c10510 h t _x15 _x1 h0 _x7 h2 h3 _x13 _x6 _x29
  have h7 : ¬ p false 5 6 := fun t => c10515 h t _x15 _x1 _x9 _x7 _x12 h3 _x13 _x6 _x29
  have h8 : p true 5 6 := Classical.byContradiction (fun t => c21 h h7 t)
  have h9 : ¬ p true 4 6 := fun t => c797 h h0 _x29 h2 h3 h8 t
  have h10 : ¬ p true 1 6 := fun t => c835 h t h0 h1 h2 h3 h8
  have h11 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h9)
  have h12 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h10)
  have h13 : ¬ p false 1 5 := fun t => c490 h _x6 h5 t _x7 _x13 h11
  have h14 : p true 1 5 := Classical.byContradiction (fun t => c10 h h13 t)
  have h15 : ¬ p true 0 2 := fun t => c10516 h t h12 h7 h6 _x15 h0 _x7 _x12 _x14 _x13 _x6 _x29
  have h16 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h15)
  have h17 : ¬ p false 0 4 := fun t => c7945 h _x12 _x14 h6 h12 h7 t _x15 h13 h11 h16 _x7 _x13 _x6
  have h18 : p true 0 4 := Classical.byContradiction (fun t => c4 h h17 t)
  have h19 : ¬ p true 0 3 := fun t => c121 h h18 t h2 h3 h14 h0
  have h20 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h19)
  have h21 : ¬ p false 1 3 := fun t => c216 h h20 h16 _x13 h11 h12 t
  have h22 : ¬ p false 3 6 := fun t => c148 h h20 _x1 _x7 _x13 h11 t
  exact c1662 h h21 _x12 _x16 h22 h13 _x14 h6 h7
theorem c10518 (_x21 : p false 5 6) (_x1 : p false 0 1) (_x9 : ¬ p false 1 4) (_x16 : ¬ p false 3 4) (_x7 : p false 1 2) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x13 : p false 2 4) (_x6 : p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 2 6 := fun t => c10517 h t _x1 _x9 _x16 _x7 _x12 _x14 _x13 _x6 _x29
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c15 h h0 t)
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h5 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h5)
  have h7 : ¬ p false 4 6 := fun t => c384 h h6 _x1 _x7 _x13 t _x21
  have h8 : ¬ p false 4 5 := fun t => c382 h _x6 _x1 _x7 _x13 t _x21
  have h9 : p true 4 6 := Classical.byContradiction (fun t => c20 h h7 t)
  have h10 : p false 0 2 := Classical.byContradiction (fun t => c1467 h t _x12 _x14 h0 _x9 _x16 h8 h7)
  have h11 : p true 4 5 := Classical.byContradiction (fun t => c19 h h8 t)
  have h12 : ¬ p true 1 6 := fun t => c795 h t _x29 h3 h4 h11 h9
  have h13 : ¬ p true 3 5 := fun t => c813 h h2 _x29 t h4 h1 h9
  have h14 : ¬ p true 3 6 := fun t => c821 h h2 _x29 t h1 h4 h11
  have h15 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h12)
  have h16 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h13)
  have h17 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h14)
  exact c318 h h6 h10 _x7 h15 h17 h16
theorem c10519 (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h3 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h5 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h6 : p false 1 2 := Classical.byContradiction (fun t => c10453 h t _x12 _x14 _x34 _x27 _x29)
  have h7 : ¬ p false 3 4 := fun t => c10484 h t _x12 _x14 _x34 _x27 _x29
  have h8 : p true 3 4 := Classical.byContradiction (fun t => c16 h h7 t)
  have h9 : ¬ p false 1 4 := fun t => c10501 h t _x12 _x14 _x34 _x27 _x29
  have h10 : p true 1 4 := Classical.byContradiction (fun t => c9 h h9 t)
  have h11 : p false 0 1 := Classical.byContradiction (fun t => c10509 h t h9 h7 h6 _x12 _x14 _x34 h2 _x29)
  have h12 : ¬ p false 2 6 := fun t => c10517 h t h11 h9 h7 h6 _x12 _x14 h1 h2 _x29
  have h13 : p true 2 6 := Classical.byContradiction (fun t => c15 h h12 t)
  have h14 : ¬ p false 5 6 := fun t => c10518 h t h11 h9 h7 h6 _x12 _x14 h1 h2 _x29
  have h15 : p true 5 6 := Classical.byContradiction (fun t => c21 h h14 t)
  have h16 : ¬ p true 4 6 := fun t => c797 h h10 _x29 h5 h0 h15 t
  have h17 : ¬ p true 1 5 := fun t => c837 h t h10 h8 h5 h13 h15
  have h18 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h16)
  have h19 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h17)
  exact c490 h h2 h4 h19 h6 h1 h18
theorem c10520 (_x16 : p false 3 4) (_x21 : p false 5 6) (_x15 : p false 2 6) (_x28 : p true 1 2) (_x12 : p false 2 3) (_x35 : p true 2 5) (_x13 : p false 2 4) (_x6 : p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h0)
  have h2 : ¬ p false 4 5 := fun t => c740 h _x6 h1 t _x16 _x12 _x15
  have h3 : ¬ p false 0 4 := fun t => c716 h h1 t _x16 _x12 _x15 _x21
  have h4 : ¬ p false 0 3 := fun t => c684 h h1 t _x16 _x13 _x15 _x21
  have h5 : p true 4 5 := Classical.byContradiction (fun t => c19 h h2 t)
  have h6 : p true 0 4 := Classical.byContradiction (fun t => c4 h h3 t)
  have h7 : p true 0 3 := Classical.byContradiction (fun t => c3 h h4 t)
  exact c109 h h6 h7 _x29 _x28 _x35 h5
theorem c10521 (_x33 : p true 2 3) (_x19 : p false 4 5) (_x16 : ¬ p false 3 4) (_x21 : p false 5 6) (_x15 : p false 2 6) (_x1 : ¬ p false 0 1) (_x9 : p false 1 4) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) (_x35 : p true 2 5) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x5 : p false 0 5) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h5 : ¬ p false 0 3 := fun t => c670 h h3 t _x12 h4 _x19 _x21
  have h6 : p true 0 3 := Classical.byContradiction (fun t => c3 h h5 t)
  have h7 : ¬ p true 4 5 := fun t => c33 h h6 h0 h2 _x35 t h1
  have h8 : ¬ p false 3 6 := fun t => c738 h h3 _x5 _x19 h4 _x12 t
  have h9 : p true 3 6 := Classical.byContradiction (fun t => c18 h h8 t)
  have h10 : ¬ p true 5 6 := fun t => c269 h h6 h0 h2 _x35 t h9
  have h11 : ¬ p false 1 5 := fun t => c492 h h3 _x5 t _x9 h4 _x15
  have h12 : p true 1 5 := Classical.byContradiction (fun t => c10 h h11 t)
  have h13 : ¬ p true 0 4 := fun t => c59 h t h0 h12 _x35 _x33 h1
  have h14 : ¬ p true 0 2 := fun t => c10399 h _x15 h10 t h0 h1 h7 _x9 h9 _x33 _x35 _x34 _x27 _x5
  have h15 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h13)
  have h16 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h14)
  have h17 : ¬ p false 3 5 := fun t => c706 h h3 h15 h4 _x12 t _x21
  have h18 : ¬ p false 1 6 := fun t => c444 h _x5 h16 h4 _x9 t _x21
  exact c1223 h _x1 _x7 h11 h18 h5 _x16 h17 h8
theorem c10522 (_x23 : ¬ p true 0 2) (_x33 : ¬ p true 2 3) (_x19 : p false 4 5) (_x16 : ¬ p false 3 4) (_x21 : p false 5 6) (_x15 : p false 2 6) (_x1 : ¬ p false 0 1) (_x9 : p false 1 4) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) (_x35 : p true 2 5) (_x34 : ¬ p true 2 4) (_x6 : p false 0 6) (_x26 : ¬ p true 0 5) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h2 : ¬ p false 1 5 := fun t => c492 h _x6 h1 t _x9 h0 _x15
  have h3 : p true 1 5 := Classical.byContradiction (fun t => c10 h h2 t)
  have h4 : ¬ p false 0 3 := fun t => c670 h _x6 t _x12 h0 _x19 _x21
  have h5 : p true 0 3 := Classical.byContradiction (fun t => c3 h h4 t)
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h7 : ¬ p false 3 6 := fun t => c738 h _x6 h1 _x19 h0 _x12 t
  have h8 : p true 3 6 := Classical.byContradiction (fun t => c18 h h7 t)
  have h9 : ¬ p true 2 6 := fun t => c289 h h5 h6 h3 _x35 t h8
  have h10 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h11 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h12 : ¬ p true 4 5 := fun t => c33 h h5 h6 h11 _x35 t h10
  have h13 : ¬ p true 5 6 := fun t => c269 h h5 h6 h11 _x35 t h8
  have h14 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h15 : p true 3 5 := Classical.byContradiction (fun t => c1543 h _x23 _x33 _x34 h9 _x26 t h12 h13)
  have h16 : ¬ p false 1 6 := fun t => c444 h h1 h14 h0 _x9 t _x21
  have h17 : ¬ p true 0 4 := fun t => c31 h t h6 h11 _x35 h15 h10
  have h18 : p false 3 5 := Classical.byContradiction (fun t => c1223 h _x1 _x7 h2 h16 h4 _x16 t h7)
  have h19 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h17)
  exact c724 h _x6 h19 _x19 h18 _x12 _x15
theorem c10523 (_x19 : p false 4 5) (_x21 : p false 5 6) (_x15 : p false 2 6) (_x1 : ¬ p false 0 1) (_x9 : p false 1 4) (_x7 : ¬ p false 1 2) (_x14 : ¬ p false 2 5) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : p false 2 3 := Classical.byContradiction (fun t => c10519 h t _x14 _x34 _x27 _x29)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : ¬ p false 3 4 := fun t => c10520 h t _x21 _x15 h4 h3 h2 h1 h0 _x29
  have h6 : p true 3 4 := Classical.byContradiction (fun t => c16 h h5 t)
  have h7 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h7)
  have h9 : ¬ p false 1 5 := fun t => c492 h h0 h8 t _x9 h1 _x15
  have h10 : p true 1 5 := Classical.byContradiction (fun t => c10 h h9 t)
  have h11 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h12 : ¬ p false 0 3 := fun t => c670 h h0 t h3 h1 _x19 _x21
  have h13 : ¬ p false 3 6 := fun t => c738 h h0 h8 _x19 h1 h3 t
  have h14 : p true 0 3 := Classical.byContradiction (fun t => c3 h h12 t)
  have h15 : p true 3 6 := Classical.byContradiction (fun t => c18 h h13 t)
  have h16 : ¬ p true 5 6 := fun t => c269 h h14 h11 h4 h2 t h15
  have h17 : ¬ p true 4 5 := fun t => c33 h h14 h11 h4 h2 t h6
  have h18 : ¬ p true 2 6 := fun t => c289 h h14 h11 h10 h2 t h15
  have h19 : ¬ p true 2 3 := fun t => c10521 h t _x19 h5 _x21 _x15 _x1 _x9 _x7 h3 h2 _x34 _x27 h8
  have h20 : p true 0 2 := Classical.byContradiction (fun t => c10522 h t h19 _x19 h5 _x21 _x15 _x1 _x9 _x7 h3 h2 _x34 h0 h7)
  have h21 : ¬ p true 1 4 := fun t => c10397 h t h20 h11 h6 _x19 _x9 h15 h2 h1 h0 h8
  have h22 : ¬ p true 0 4 := fun t => c99 h t h20 h2 h10 _x29 h6
  have h23 : ¬ p true 1 6 := fun t => c333 h h14 h20 h2 h10 t h15
  exact c1855 h h22 h21 _x34 h17 _x27 h23 h18 h16
theorem c10524 (_x21 : p false 5 6) (_x15 : p false 2 6) (_x1 : ¬ p false 0 1) (_x9 : p false 1 4) (_x7 : ¬ p false 1 2) (_x14 : ¬ p false 2 5) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h4 : ¬ p false 1 5 := fun t => c492 h h3 h2 t _x9 h0 _x15
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h7 : p false 2 3 := Classical.byContradiction (fun t => c10519 h t _x14 _x34 _x27 _x29)
  have h8 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h9 : ¬ p false 3 4 := fun t => c10520 h t _x21 _x15 h6 h7 h8 h0 h3 _x29
  have h10 : p true 3 4 := Classical.byContradiction (fun t => c16 h h9 t)
  have h11 : ¬ p false 4 5 := fun t => c10523 h t _x21 _x15 _x1 _x9 _x7 _x14 _x34 _x27 _x29
  have h12 : p true 4 5 := Classical.byContradiction (fun t => c19 h h11 t)
  have h13 : ¬ p true 0 2 := fun t => c41 h t h5 _x29 h10 h12 h8
  have h14 : ¬ p true 0 3 := fun t => c33 h t h5 h6 h8 h12 h10
  have h15 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h13)
  have h16 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h14)
  have h17 : ¬ p false 1 6 := fun t => c444 h h2 h15 h0 _x9 t _x21
  have h18 : ¬ p false 4 6 := fun t => c672 h h2 h16 h7 h0 t _x21
  have h19 : ¬ p false 1 3 := fun t => c230 h h3 h16 t _x9 h0 _x15
  have h20 : p true 1 6 := Classical.byContradiction (fun t => c11 h h17 t)
  have h21 : p false 0 4 := Classical.byContradiction (fun t => c1268 h _x1 h19 h4 h17 t h9 h11 h18)
  have h22 : ¬ p true 3 6 := fun t => c771 h h20 h6 h8 h12 h10 t
  have h23 : ¬ p false 3 6 := fun t => c708 h h2 h21 h0 h7 t _x21
  exact c18 h h23 h22
theorem c10525 (_x16 : p false 3 4) (_x21 : ¬ p false 5 6) (_x15 : p false 2 6) (_x1 : ¬ p false 0 1) (_x9 : p false 1 4) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) (_x14 : ¬ p false 2 5) (_x13 : p false 2 4) (_x6 : p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h4 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h4)
  have h6 : ¬ p false 4 5 := fun t => c740 h _x6 h5 t _x16 _x12 _x15
  have h7 : ¬ p false 3 5 := fun t => c736 h _x6 h5 t _x16 _x13 _x15
  have h8 : p true 3 5 := Classical.byContradiction (fun t => c17 h h7 t)
  have h9 : ¬ p true 0 2 := fun t => c5792 h _x12 _x29 h8 t
  have h10 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h9)
  have h11 : ¬ p false 1 6 := fun t => c206 h _x6 h10 _x12 _x16 _x9 t
  have h12 : p false 1 3 := Classical.byContradiction (fun t => c1327 h _x1 _x7 t h11 _x14 h7 h6 _x21)
  have h13 : ¬ p false 0 3 := fun t => c230 h _x6 t h12 _x9 _x13 _x15
  have h14 : ¬ p false 3 6 := fun t => c210 h _x6 h10 _x13 _x9 h12 t
  have h15 : p true 0 3 := Classical.byContradiction (fun t => c3 h h13 t)
  have h16 : p true 3 6 := Classical.byContradiction (fun t => c18 h h14 t)
  exact c269 h h15 h1 h2 h3 h0 h16
theorem c10526 (_x19 : p false 4 5) (_x2 : p false 0 2) (_x20 : p false 4 6) (_x16 : ¬ p false 3 4) (_x15 : p false 2 6) (_x1 : ¬ p false 0 1) (_x9 : p false 1 4) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) (_x13 : p false 2 4) (_x6 : p false 0 6) (_x5 : p false 0 5) : False := by
  have h0 : ¬ p false 3 5 := fun t => c734 h _x6 _x5 t _x12 _x13 _x20
  have h1 : ¬ p false 1 5 := fun t => c492 h _x6 _x5 t _x9 _x13 _x15
  have h2 : ¬ p false 3 6 := fun t => c738 h _x6 _x5 _x19 _x13 _x12 t
  have h3 : ¬ p false 0 3 := fun t => c678 h _x5 t _x12 _x15 _x20 _x19
  have h4 : ¬ p false 1 6 := fun t => c458 h _x5 _x2 _x15 t _x9 _x19
  exact c1223 h _x1 _x7 h1 h4 h3 _x16 h0 h2
theorem c10527 (_x15 : p false 2 6) (_x1 : ¬ p false 0 1) (_x9 : p false 1 4) (_x7 : ¬ p false 1 2) (_x14 : ¬ p false 2 5) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : p false 2 3 := Classical.byContradiction (fun t => c10519 h t _x14 _x34 _x27 _x29)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h6 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h6)
  have h8 : ¬ p false 5 6 := fun t => c10524 h t _x15 _x1 _x9 _x7 _x14 _x34 _x27 _x29
  have h9 : p true 5 6 := Classical.byContradiction (fun t => c21 h h8 t)
  have h10 : ¬ p false 3 4 := fun t => c10525 h t h8 _x15 _x1 _x9 _x7 h2 _x14 h4 h5 _x29
  have h11 : p true 3 4 := Classical.byContradiction (fun t => c16 h h10 t)
  have h12 : ¬ p true 4 6 := fun t => c777 h _x29 h1 h3 h9 t h11
  have h13 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h12)
  have h14 : ¬ p false 3 5 := fun t => c734 h h5 h7 t h2 h4 h13
  have h15 : p true 3 5 := Classical.byContradiction (fun t => c17 h h14 t)
  have h16 : ¬ p true 0 2 := fun t => c5792 h h2 _x29 h15 t
  have h17 : ¬ p true 0 4 := fun t => c31 h t h0 h1 h3 h15 h11
  have h18 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h16)
  have h19 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h17)
  have h20 : ¬ p false 1 3 := fun t => c202 h h5 h18 h2 t _x9 h13
  have h21 : ¬ p false 4 5 := fun t => c10526 h t h18 h13 h10 _x15 _x1 _x9 _x7 h2 h4 h5 h7
  have h22 : p true 4 5 := Classical.byContradiction (fun t => c19 h h21 t)
  have h23 : p false 1 6 := Classical.byContradiction (fun t => c5359 h _x14 h20 h21 _x1 t h19 _x15 h13 h8 _x7 h2)
  have h24 : ¬ p true 0 3 := fun t => c33 h t h0 h1 h3 h22 h11
  have h25 : ¬ p false 0 3 := fun t => c238 h h5 t h2 h4 _x9 h23
  exact c3 h h25 h24
theorem c10528 (_x19 : p false 4 5) (_x16 : p false 3 4) (_x21 : p false 5 6) (_x15 : ¬ p false 2 6) (_x1 : ¬ p false 0 1) (_x9 : p false 1 4) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) (_x14 : ¬ p false 2 5) (_x13 : p false 2 4) (_x6 : p false 0 6) (_x5 : p false 0 5) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : ¬ p false 0 3 := fun t => c670 h _x6 t _x12 _x13 _x19 _x21
  have h2 : ¬ p false 3 6 := fun t => c738 h _x6 _x5 _x19 _x13 _x12 t
  have h3 : ¬ p false 0 2 := fun t => c622 h _x6 t _x12 _x16 _x19 _x21
  have h4 : p true 3 6 := Classical.byContradiction (fun t => c18 h h2 t)
  have h5 : p false 3 5 := Classical.byContradiction (fun t => c10368 h t _x15 h2 h3 _x21 h0 _x16 _x19 _x9 h4 _x7 _x14 _x6 _x5)
  have h6 : ¬ p false 4 6 := fun t => c734 h _x6 _x5 h5 _x12 _x13 t
  have h7 : ¬ p false 0 4 := fun t => c706 h _x6 t _x13 _x12 h5 _x21
  have h8 : ¬ p false 1 6 := fun t => c826 h t _x9 _x13 _x12 h5 _x21
  exact c1136 h _x1 h3 h1 h7 h8 _x15 h2 h6
theorem c10529 (_x23 : p true 0 2) (_x40 : p true 4 5) (_x21 : p false 5 6) (_x22 : p true 0 1) (_x9 : p false 1 4) (_x12 : p false 2 3) (_x35 : p true 2 5) (_x13 : p false 2 4) (_x6 : p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h0)
  have h2 : ¬ p true 3 5 := fun t => c5792 h _x12 _x29 t _x23
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h2)
  have h4 : ¬ p false 4 6 := fun t => c734 h _x6 h1 h3 _x12 _x13 t
  have h5 : ¬ p false 1 6 := fun t => c826 h t _x9 _x13 _x12 h3 _x21
  have h6 : p true 4 6 := Classical.byContradiction (fun t => c20 h h4 t)
  have h7 : p true 1 6 := Classical.byContradiction (fun t => c11 h h5 t)
  exact c425 h _x23 _x22 h7 h6 _x40 _x35
theorem c10530 (_x16 : p false 3 4) (_x21 : p false 5 6) (_x15 : ¬ p false 2 6) (_x1 : ¬ p false 0 1) (_x9 : p false 1 4) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) (_x14 : ¬ p false 2 5) (_x13 : p false 2 4) (_x6 : p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : ¬ p false 4 5 := fun t => c10528 h t _x16 _x21 _x15 _x1 _x9 _x7 _x12 _x14 _x13 _x6 h3
  have h5 : p true 4 5 := Classical.byContradiction (fun t => c19 h h4 t)
  have h6 : ¬ p true 0 2 := fun t => c10529 h t h5 _x21 h0 _x9 _x12 h1 _x13 _x6 _x29
  have h7 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h6)
  have h8 : ¬ p false 1 6 := fun t => c444 h h3 h7 _x13 _x9 t _x21
  have h9 : ¬ p false 3 6 := fun t => c636 h h3 h7 _x13 _x16 t _x21
  have h10 : ¬ p false 3 5 := fun t => c634 h _x6 h7 _x13 _x16 t _x21
  have h11 : ¬ p false 1 5 := fun t => c442 h _x6 h7 _x13 _x9 t _x21
  have h12 : ¬ p false 4 6 := fun t => c624 h h3 h7 _x12 _x16 t _x21
  exact c1862 h h11 _x14 h10 h4 h8 _x15 h9 h12
theorem c10531 (_x19 : p false 4 5) (_x16 : ¬ p false 3 4) (_x21 : p false 5 6) (_x15 : ¬ p false 2 6) (_x22 : p true 0 1) (_x9 : p false 1 4) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) (_x14 : ¬ p false 2 5) (_x13 : p false 2 4) (_x6 : p false 0 6) (_x5 : p false 0 5) : False := by
  have h0 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h4 : ¬ p false 0 3 := fun t => c670 h _x6 t _x12 _x13 _x19 _x21
  have h5 : ¬ p false 3 6 := fun t => c738 h _x6 _x5 _x19 _x13 _x12 t
  have h6 : p true 0 3 := Classical.byContradiction (fun t => c3 h h4 t)
  have h7 : p true 3 6 := Classical.byContradiction (fun t => c18 h h5 t)
  have h8 : ¬ p true 4 6 := fun t => c153 h h6 _x22 h2 h1 t h0
  have h9 : ¬ p true 1 5 := fun t => c289 h h6 _x22 t h3 h1 h7
  have h10 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h8)
  have h11 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h9)
  have h12 : ¬ p false 3 5 := fun t => c734 h _x6 _x5 t _x12 _x13 h10
  have h13 : ¬ p false 0 2 := fun t => c442 h _x6 t _x13 _x9 h11 _x21
  exact c10413 h h12 h5 h13 _x15 h11 h10 _x16 _x19 _x9 _x7 _x14 _x6 _x5
theorem c10532 (_x21 : p false 5 6) (_x15 : ¬ p false 2 6) (_x1 : ¬ p false 0 1) (_x9 : p false 1 4) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) (_x14 : ¬ p false 2 5) (_x13 : p false 2 4) (_x6 : p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h5 : ¬ p false 3 4 := fun t => c10530 h t _x21 _x15 _x1 _x9 _x7 _x12 _x14 _x13 _x6 _x29
  have h6 : p true 3 4 := Classical.byContradiction (fun t => c16 h h5 t)
  have h7 : ¬ p false 4 5 := fun t => c10531 h t h5 _x21 _x15 h1 _x9 _x7 _x12 _x14 _x13 _x6 h4
  have h8 : p true 4 5 := Classical.byContradiction (fun t => c19 h h7 t)
  have h9 : ¬ p true 0 2 := fun t => c10529 h t h8 _x21 h1 _x9 _x12 h2 _x13 _x6 _x29
  have h10 : ¬ p true 1 6 := fun t => c807 h t _x29 h6 h8 h2 h0
  have h11 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h9)
  have h12 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h10)
  exact c444 h h4 h11 _x13 _x9 h12 _x21
theorem c10533 (_x40 : ¬ p true 4 5) (_x38 : p true 3 5) (_x32 : p true 1 6) (_x23 : ¬ p true 0 2) (_x24 : ¬ p true 0 3) (_x42 : p true 5 6) (_x36 : p true 2 6) (_x22 : p true 0 1) (_x28 : p true 1 2) (_x35 : p true 2 5) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c10376 h t _x23 _x24 _x42 _x40 _x28 _x35 _x34 _x27 _x29)
  exact c10481 h _x38 _x32 _x40 _x23 _x36 _x22 h0 _x35 _x34 _x27 _x29
theorem c10534 (_x19 : p false 4 5) (_x1 : ¬ p false 0 1) (_x9 : p false 1 4) (_x7 : ¬ p false 1 2) (_x14 : ¬ p false 2 5) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h2 : p false 2 3 := Classical.byContradiction (fun t => c10519 h t _x14 _x34 _x27 _x29)
  have h3 : ¬ p false 2 6 := fun t => c10527 h t _x1 _x9 _x7 _x14 _x34 _x27 _x29
  have h4 : ¬ p false 5 6 := fun t => c10532 h t h3 _x1 _x9 _x7 h2 _x14 h1 h0 _x29
  have h5 : p true 5 6 := Classical.byContradiction (fun t => c21 h h4 t)
  have h6 : p true 2 6 := Classical.byContradiction (fun t => c15 h h3 t)
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h8 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h9 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h10 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h11 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h10)
  have h12 : ¬ p false 3 6 := fun t => c738 h h0 h11 _x19 h1 h2 t
  have h13 : p true 3 6 := Classical.byContradiction (fun t => c18 h h12 t)
  have h14 : ¬ p true 0 3 := fun t => c269 h t h7 h8 h9 h5 h13
  have h15 : ¬ p true 0 2 := fun t => c285 h t h7 _x29 h13 h5 h9
  have h16 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h14)
  have h17 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h15)
  have h18 : ¬ p false 1 6 := fun t => c238 h h0 h16 h2 h1 _x9 t
  have h19 : ¬ p false 1 5 := fun t => c118 h h11 h16 h2 h1 _x9 t
  have h20 : ¬ p false 1 3 := fun t => c82 h h11 h17 h2 t _x9 _x19
  have h21 : p true 1 6 := Classical.byContradiction (fun t => c11 h h18 t)
  have h22 : p false 4 6 := Classical.byContradiction (fun t => c1377 h _x1 _x7 h20 h19 h3 h12 t h4)
  have h23 : ¬ p false 3 5 := fun t => c734 h h0 h11 t h2 h1 h22
  have h24 : p true 3 5 := Classical.byContradiction (fun t => c17 h h23 t)
  have h25 : p true 4 5 := Classical.byContradiction (fun t => c10533 h t h24 h21 h15 h14 h5 h6 h7 h8 h9 _x34 _x27 _x29)
  have h26 : ¬ p true 3 4 := fun t => c807 h h21 _x29 t h25 h9 h6
  have h27 : ¬ p true 1 4 := fun t => c821 h t _x29 h13 h6 h9 h25
  have h28 : ¬ p true 4 6 := fun t => c773 h _x29 h8 h9 h25 t h13
  exact c1040 h h15 h14 h10 _x27 h27 _x34 h26 h28
theorem c10535 (_x23 : p true 0 2) (_x16 : p false 3 4) (_x40 : p true 4 5) (_x22 : p true 0 1) (_x9 : p false 1 4) (_x12 : p false 2 3) (_x35 : p true 2 5) (_x13 : p false 2 4) (_x6 : p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h0)
  have h2 : ¬ p true 3 5 := fun t => c5792 h _x12 _x29 t _x23
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h2)
  have h4 : ¬ p false 4 6 := fun t => c734 h _x6 h1 h3 _x12 _x13 t
  have h5 : ¬ p false 1 6 := fun t => c616 h _x6 h1 h3 _x16 _x9 t
  have h6 : p true 4 6 := Classical.byContradiction (fun t => c20 h h4 t)
  have h7 : p true 1 6 := Classical.byContradiction (fun t => c11 h h5 t)
  exact c425 h _x23 _x22 h7 h6 _x40 _x35
theorem c10536 (_x17 : ¬ p false 3 5) (_x11 : ¬ p false 1 6) (_x2 : p false 0 2) (_x19 : ¬ p false 4 5) (_x21 : ¬ p false 5 6) (_x36 : p true 2 6) (_x1 : ¬ p false 0 1) (_x9 : p false 1 4) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) (_x14 : ¬ p false 2 5) (_x6 : p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c1327 h _x1 _x7 t _x11 _x14 _x17 _x19 _x21)
  have h4 : ¬ p true 4 6 := fun t => c785 h _x29 h1 _x36 t h0 h2
  have h5 : ¬ p false 4 6 := fun t => c202 h _x6 _x2 _x12 h3 _x9 t
  exact c20 h h5 h4
theorem c10537 (_x16 : p false 3 4) (_x19 : ¬ p false 4 5) (_x21 : ¬ p false 5 6) (_x36 : p true 2 6) (_x1 : ¬ p false 0 1) (_x9 : p false 1 4) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) (_x14 : ¬ p false 2 5) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h4 : ¬ p true 0 4 := fun t => c393 h t h1 h2 _x36 h0 h3
  have h5 : ¬ p true 3 4 := fun t => c789 h _x29 h2 _x36 h0 h3 t
  have h6 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h8 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h8)
  have h10 : ¬ p true 0 2 := fun t => c10535 h t _x16 h3 h1 _x9 _x12 h6 _x13 h7 _x29
  have h11 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h10)
  have h12 : ¬ p false 1 6 := fun t => c206 h h7 h11 _x12 _x16 _x9 t
  have h13 : p true 1 6 := Classical.byContradiction (fun t => c11 h h12 t)
  have h14 : p false 3 5 := Classical.byContradiction (fun t => c10536 h t h12 h11 _x19 _x21 _x36 _x1 _x9 _x7 _x12 _x14 h7 _x29)
  have h15 : ¬ p false 4 6 := fun t => c734 h h7 h9 h14 _x12 _x13 t
  have h16 : p true 4 6 := Classical.byContradiction (fun t => c20 h h15 t)
  have h17 : ¬ p true 2 3 := fun t => c795 h h13 _x29 t h6 h3 h16
  have h18 : ¬ p true 3 5 := fun t => c785 h _x29 h2 _x36 h16 h3 t
  have h19 : ¬ p true 3 6 := fun t => c773 h _x29 h2 h6 h3 h16 t
  exact c987 h h10 h4 h8 _x27 h17 h5 h18 h19
theorem c10538 (_x1 : ¬ p false 0 1) (_x9 : p false 1 4) (_x7 : ¬ p false 1 2) (_x14 : ¬ p false 2 5) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p false 2 3 := Classical.byContradiction (fun t => c10519 h t _x14 _x34 _x27 _x29)
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h4 : ¬ p false 2 6 := fun t => c10527 h t _x1 _x9 _x7 _x14 _x34 _x27 _x29
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c15 h h4 t)
  have h6 : ¬ p false 5 6 := fun t => c10532 h t h4 _x1 _x9 _x7 h1 _x14 h2 h3 _x29
  have h7 : p true 5 6 := Classical.byContradiction (fun t => c21 h h6 t)
  have h8 : ¬ p false 4 5 := fun t => c10534 h t _x1 _x9 _x7 _x14 _x34 _x27 _x29
  have h9 : p true 4 5 := Classical.byContradiction (fun t => c19 h h8 t)
  have h10 : ¬ p true 3 4 := fun t => c789 h _x29 h0 h5 h7 h9 t
  have h11 : ¬ p false 3 4 := fun t => c10537 h t h8 h6 h5 _x1 _x9 _x7 h1 _x14 h2 _x27 _x29
  exact c16 h h11 h10
theorem c10539 (_x15 : p false 2 6) (_x1 : p false 0 1) (_x9 : p false 1 4) (_x28 : p true 1 2) (_x14 : ¬ p false 2 5) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 3 := Classical.byContradiction (fun t => c10519 h t _x14 _x34 _x27 _x29)
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : ¬ p false 3 5 := fun t => c46 h h3 _x1 _x9 h1 h0 t
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17 h h4 t)
  have h6 : ¬ p true 0 2 := fun t => c5792 h h0 _x29 h5 t
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h8 : ¬ p false 3 6 := fun t => c166 h h7 _x1 _x9 h1 h0 t
  have h9 : p true 3 6 := Classical.byContradiction (fun t => c18 h h8 t)
  have h10 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h11 : ¬ p false 1 5 := fun t => c492 h h7 h3 t _x9 h1 _x15
  have h12 : ¬ p false 3 4 := fun t => c170 h h7 _x1 _x9 t h0 _x15
  have h13 : ¬ p false 5 6 := fun t => c396 h h3 _x1 _x9 h1 _x15 t
  have h14 : p true 3 4 := Classical.byContradiction (fun t => c16 h h12 t)
  have h15 : p true 5 6 := Classical.byContradiction (fun t => c21 h h13 t)
  have h16 : ¬ p true 4 6 := fun t => c777 h _x29 _x28 h10 h15 t h14
  have h17 : ¬ p true 1 4 := fun t => c775 h t _x28 h10 h15 h9 h14
  have h18 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h16)
  have h19 : ¬ p false 1 3 := fun t => c154 h h7 _x1 t h0 h1 h18
  have h20 : ¬ p false 0 3 := fun t => c174 h t _x1 _x9 h18 _x15 h0
  have h21 : p true 0 3 := Classical.byContradiction (fun t => c3 h h20 t)
  have h22 : p false 4 5 := Classical.byContradiction (fun t => c1672 h h20 h19 h12 h8 h11 _x14 t h13)
  have h23 : ¬ p true 0 1 := fun t => c269 h h21 t _x28 h10 h15 h9
  have h24 : ¬ p false 1 6 := fun t => c418 h h3 _x1 t _x15 h1 h22
  have h25 : p true 4 5 := Classical.byContradiction (fun t => c1049 h h23 h6 h2 _x27 h17 _x34 t h16)
  have h26 : p true 1 6 := Classical.byContradiction (fun t => c11 h h24 t)
  exact c771 h h26 _x28 h10 h25 h14 h9
end A5.SevenCert
