import A5Seven036
namespace A5.SevenCert
variable {p : Coloring} (h : Bad p)
include h
theorem c8310 (_x18 : p false 3 6) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x40 : p true 4 5) (_x2 : p false 0 2) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h1 : ¬ p true 2 5 := fun t => c8291 h t _x31 _x41 _x26 _x29
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h1)
  have h3 : ¬ p true 0 4 := fun t => c8161 h t _x31 _x29 _x26 _x41
  have h4 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h3)
  have h5 : ¬ p true 2 6 := fun t => c8300 h t _x27 _x40 _x2 _x31 _x41 _x26 _x29
  have h6 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h5)
  have h7 : ¬ p true 3 4 := fun t => c8308 h t _x27 _x40 _x2 _x31 _x41 _x26 _x29
  have h8 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h7)
  have h9 : ¬ p false 3 5 := fun t => c718 h h0 h4 h8 t h2 h6
  have h10 : ¬ p false 5 6 := fun t => c654 h h4 _x2 h2 t _x18 h8
  have h11 : ¬ p false 0 5 := fun t => c720 h t h4 h8 _x18 h6 h2
  have h12 : ¬ p false 4 5 := fun t => c650 h h0 _x2 h2 t h8 _x18
  have h13 : ¬ p true 1 2 := fun t => c8309 h t h12 h11 h10 _x18 _x13 h9 h8 h5 _x27 _x40 _x2 h3 _x41 _x26 _x29
  have h14 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h13)
  have h15 : ¬ p false 1 4 := fun t => c194 h h0 _x2 h14 t h8 _x18
  have h16 : ¬ p false 1 6 := fun t => c198 h h4 _x2 h14 t _x18 h8
  have h17 : ¬ p false 0 1 := fun t => c146 h h0 t h14 _x13 h8 _x18
  exact c5733 h h4 h15 h6 h10 h11 h17 h16 h0 h2 h12 h8 h14
theorem c8311 (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x40 : p true 4 5) (_x2 : p false 0 2) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 3 4 := fun t => c8308 h t _x27 _x40 _x2 _x31 _x41 _x26 _x29
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h0)
  have h2 : ¬ p true 2 6 := fun t => c8300 h t _x27 _x40 _x2 _x31 _x41 _x26 _x29
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h2)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h5 : ¬ p true 2 5 := fun t => c8291 h t _x31 _x41 _x26 _x29
  have h6 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h5)
  have h7 : ¬ p true 0 4 := fun t => c8161 h t _x31 _x29 _x26 _x41
  have h8 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h7)
  have h9 : ¬ p false 3 6 := fun t => c8310 h t _x13 _x27 _x40 _x2 _x31 _x41 _x26 _x29
  have h10 : p true 3 6 := Classical.byContradiction (fun t => c18 h h9 t)
  have h11 : ¬ p true 0 1 := fun t => c511 h _x26 t _x29 h10 _x41 _x40
  have h12 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h11)
  have h13 : ¬ p false 0 3 := fun t => c4881 h h8 t h12 _x2
  have h14 : ¬ p false 1 3 := fun t => c158 h h4 h12 t h1 _x13 h3
  have h15 : p true 0 3 := Classical.byContradiction (fun t => c3 h h13 t)
  have h16 : ¬ p true 1 6 := fun t => c559 h _x26 h15 _x29 t _x41 _x40
  have h17 : ¬ p true 1 4 := fun t => c583 h _x26 h15 h10 _x41 t _x31
  have h18 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h16)
  have h19 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h17)
  have h20 : ¬ p false 4 5 := fun t => c420 h h8 h12 h18 h3 h6 t
  have h21 : ¬ p false 5 6 := fun t => c426 h h8 h12 h18 t h6 _x13
  have h22 : ¬ p false 1 5 := fun t => c478 h h4 h8 _x13 h6 t h18
  have h23 : ¬ p false 0 5 := fun t => c496 h h4 t h6 _x13 h19 h18
  have h24 : ¬ p false 2 3 := fun t => c178 h h8 h12 h18 h3 t h1
  exact c1679 h h13 h14 h24 h9 h23 h22 h20 h21
theorem c8312 (_x39 : p true 3 6) (_x9 : p false 1 4) (_x34 : p true 2 4) (_x16 : p false 3 4) (_x15 : p false 2 6) (_x6 : p false 0 6) (_x40 : p true 4 5) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 2 5 := fun t => c8291 h t _x31 _x41 _x26 _x29
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h0)
  have h2 : ¬ p true 0 4 := fun t => c8161 h t _x31 _x29 _x26 _x41
  have h3 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h2)
  have h4 : ¬ p false 3 5 := fun t => c718 h _x6 h3 _x16 t h1 _x15
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17 h h4 t)
  have h6 : ¬ p true 0 1 := fun t => c511 h _x26 t _x29 _x39 _x41 _x40
  have h7 : ¬ p true 1 2 := fun t => c763 h _x31 t _x34 _x41 _x39 h5
  have h8 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h6)
  have h9 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h7)
  have h10 : ¬ p false 2 3 := fun t => c170 h _x6 h8 _x9 _x16 t _x15
  have h11 : ¬ p false 5 6 := fun t => c466 h _x6 h3 _x9 h9 h1 t
  have h12 : p true 2 3 := Classical.byContradiction (fun t => c12 h h10 t)
  have h13 : p true 5 6 := Classical.byContradiction (fun t => c21 h h11 t)
  exact c793 h _x31 _x29 h12 _x34 _x41 h13
theorem c8313 (_x27 : ¬ p true 0 6) (_x40 : p true 4 5) (_x2 : p false 0 2) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 2 5 := fun t => c8291 h t _x31 _x41 _x26 _x29
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h0)
  have h2 : ¬ p true 0 4 := fun t => c8161 h t _x31 _x29 _x26 _x41
  have h3 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h2)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h5 : ¬ p true 2 6 := fun t => c8300 h t _x27 _x40 _x2 _x31 _x41 _x26 _x29
  have h6 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h5)
  have h7 : ¬ p true 3 4 := fun t => c8308 h t _x27 _x40 _x2 _x31 _x41 _x26 _x29
  have h8 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h7)
  have h9 : ¬ p false 3 5 := fun t => c718 h h4 h3 h8 t h1 h6
  have h10 : ¬ p false 2 4 := fun t => c8311 h t _x27 _x40 _x2 _x31 _x41 _x26 _x29
  have h11 : p true 2 4 := Classical.byContradiction (fun t => c13 h h10 t)
  have h12 : p false 1 4 := Classical.byContradiction (fun t => c7543 h h10 _x29 t h9)
  have h13 : ¬ p true 3 6 := fun t => c8312 h t h12 h11 h8 h6 h4 _x40 _x31 _x41 _x26 _x29
  have h14 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h13)
  have h15 : ¬ p false 5 6 := fun t => c654 h h3 _x2 h1 t h14 h8
  have h16 : ¬ p false 0 1 := fun t => c172 h _x2 t h12 h8 h14 h6
  have h17 : ¬ p false 1 2 := fun t => c194 h h4 _x2 t h12 h8 h14
  have h18 : p true 5 6 := Classical.byContradiction (fun t => c21 h h15 t)
  have h19 : p true 0 1 := Classical.byContradiction (fun t => c1 h h16 t)
  have h20 : p true 1 2 := Classical.byContradiction (fun t => c7 h h17 t)
  exact c385 h _x26 h19 h20 h11 _x41 h18
theorem c8314 (_x34 : p true 2 4) (_x42 : p true 5 6) (_x38 : ¬ p true 3 5) (_x39 : ¬ p true 3 6) (_x22 : p true 0 1) (_x24 : ¬ p true 0 3) (_x37 : ¬ p true 3 4) (_x27 : p true 0 6) (_x40 : p true 4 5) (_x35 : ¬ p true 2 5) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) : False := by
  have h0 : ¬ p true 1 2 := fun t => c491 h _x27 _x26 _x31 t _x34 _x41
  have h1 : ¬ p true 2 6 := fun t => c411 h _x27 _x22 _x31 _x40 _x34 t
  have h2 : ¬ p true 0 2 := fun t => c417 h t _x22 _x31 _x42 _x41 _x34
  exact c1448 h h2 h0 _x35 h1 _x24 _x37 _x38 _x39
theorem c8315 (_x42 : p true 5 6) (_x38 : ¬ p true 3 5) (_x26 : p true 0 5) (_x39 : ¬ p true 3 6) (_x22 : p true 0 1) (_x24 : ¬ p true 0 3) (_x37 : ¬ p true 3 4) (_x27 : p true 0 6) (_x40 : p true 4 5) (_x35 : ¬ p true 2 5) (_x31 : p true 1 5) (_x41 : p true 4 6) : False := by
  have h0 : ¬ p true 2 4 := fun t => c8314 h t _x42 _x38 _x39 _x22 _x24 _x37 _x27 _x40 _x35 _x31 _x41 _x26
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c8040 h h0 _x40 t _x35 _x24 _x37 _x22 _x38 _x39 _x41 _x26)
  have h2 : ¬ p true 1 2 := fun t => c435 h _x27 h1 t _x31 _x40 _x41
  have h3 : ¬ p true 2 6 := fun t => c413 h h1 _x22 _x31 _x40 _x41 t
  exact c1438 h h2 h0 _x35 h3 _x24 _x37 _x38 _x39
theorem c8316 (_x40 : p true 4 5) (_x2 : p false 0 2) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 2 5 := fun t => c8291 h t _x31 _x41 _x26 _x29
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h0)
  have h2 : ¬ p true 0 4 := fun t => c8161 h t _x31 _x29 _x26 _x41
  have h3 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h2)
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c8313 h t _x40 _x2 _x31 _x41 _x26 _x29)
  have h5 : ¬ p true 3 4 := fun t => c611 h h4 _x26 _x31 _x29 t _x41
  have h6 : ¬ p true 0 3 := fun t => c555 h h4 t _x29 _x31 _x40 _x41
  have h7 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h5)
  have h8 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h6)
  have h9 : ¬ p false 0 1 := fun t => c4881 h h3 h8 t _x2
  have h10 : p true 0 1 := Classical.byContradiction (fun t => c1 h h9 t)
  have h11 : ¬ p true 3 6 := fun t => c511 h _x26 h10 _x29 t _x41 _x40
  have h12 : ¬ p true 3 5 := fun t => c507 h h4 h10 _x29 t _x40 _x41
  have h13 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h11)
  have h14 : ¬ p false 5 6 := fun t => c654 h h3 _x2 h1 t h13 h7
  have h15 : p true 5 6 := Classical.byContradiction (fun t => c21 h h14 t)
  exact c8315 h h15 h12 _x26 h11 h10 h6 h5 h4 _x40 h0 _x31 _x41
theorem c8317 (_x7 : p false 1 2) (_x3 : p false 0 3) (_x15 : ¬ p false 2 6) (_x20 : ¬ p false 4 6) (_x17 : p false 3 5) (_x6 : ¬ p false 0 6) (_x21 : ¬ p false 5 6) (_x16 : p false 3 4) (_x19 : p false 4 5) (_x2 : p false 0 2) (_x14 : p false 2 5) (_x4 : p false 0 4) : False := by
  have h0 : ¬ p false 0 1 := fun t => c4881 h _x4 _x3 t _x2
  have h1 : ¬ p false 1 5 := fun t => c78 h _x4 _x2 _x7 t _x17 _x16
  have h2 : ¬ p false 1 4 := fun t => c128 h _x4 _x3 _x17 _x14 _x7 t
  have h3 : ¬ p false 1 3 := fun t => c72 h _x4 _x2 _x7 t _x17 _x19
  exact c1369 h h0 h3 h2 h1 _x6 _x15 _x20 _x21
theorem c8318 (_x3 : p false 0 3) (_x15 : ¬ p false 2 6) (_x20 : ¬ p false 4 6) (_x17 : p false 3 5) (_x6 : ¬ p false 0 6) (_x21 : ¬ p false 5 6) (_x16 : p false 3 4) (_x27 : p true 0 6) (_x19 : p false 4 5) (_x2 : p false 0 2) (_x14 : p false 2 5) (_x4 : p false 0 4) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) : False := by
  have h0 : ¬ p false 0 1 := fun t => c4881 h _x4 _x3 t _x2
  have h1 : ¬ p false 1 2 := fun t => c8317 h t _x3 _x15 _x20 _x17 _x6 _x21 _x16 _x19 _x2 _x14 _x4
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h h1 t)
  have h3 : ¬ p true 2 4 := fun t => c491 h _x27 _x26 _x31 h2 t _x41
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h3)
  have h5 : ¬ p false 1 5 := fun t => c6464 h t h4 _x21 h0 _x16 _x20 _x14 _x15 _x19 _x3 _x2 _x6
  have h6 : p false 1 4 := Classical.byContradiction (fun t => c1374 h h0 h1 t h5 _x6 _x15 _x20 _x21)
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c1379 h h0 h1 t h5 _x6 _x15 _x20 _x21)
  exact c102 h _x4 _x2 _x14 _x17 h7 h6
theorem c8319 (_x18 : p false 3 6) (_x27 : p true 0 6) (_x2 : p false 0 2) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 3 4 := fun t => c611 h _x27 _x26 _x31 _x29 t _x41
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h0)
  have h2 : ¬ p true 4 5 := fun t => c8316 h t _x2 _x31 _x41 _x26 _x29
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h2)
  have h4 : ¬ p true 2 5 := fun t => c8291 h t _x31 _x41 _x26 _x29
  have h5 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h4)
  have h6 : ¬ p true 0 4 := fun t => c8161 h t _x31 _x29 _x26 _x41
  have h7 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h6)
  have h8 : ¬ p false 5 6 := fun t => c654 h h7 _x2 h5 t _x18 h1
  have h9 : ¬ p false 0 6 := fun t => c650 h t _x2 h5 h3 h1 _x18
  have h10 : p true 5 6 := Classical.byContradiction (fun t => c21 h h8 t)
  have h11 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t h9 _x29)
  have h12 : ¬ p false 4 6 := fun t => c648 h h7 _x2 h5 h11 _x18 t
  have h13 : ¬ p false 2 6 := fun t => c660 h h7 _x2 t _x18 h11 h3
  have h14 : p true 2 6 := Classical.byContradiction (fun t => c15 h h13 t)
  have h15 : ¬ p true 2 3 := fun t => c373 h _x27 _x26 _x31 _x29 t h14
  have h16 : ¬ p false 0 3 := fun t => c8318 h t h13 h12 h11 h9 h8 h1 _x27 h3 _x2 h5 h7 _x31 _x41 _x26
  have h17 : p true 0 3 := Classical.byContradiction (fun t => c3 h h16 t)
  have h18 : ¬ p true 1 4 := fun t => c553 h _x26 h17 _x29 t _x41 h10
  have h19 : ¬ p true 1 2 := fun t => c349 h _x26 h17 _x29 t h14 h10
  have h20 : ¬ p true 0 2 := fun t => c345 h h17 t h14 h10 _x31 _x29
  exact c1511 h h20 h19 h15 h4 h6 h18 h0 h2
theorem c8320 (_x36 : p true 2 6) (_x28 : ¬ p true 1 2) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : ¬ p true 3 4) (_x27 : p true 0 6) (_x40 : ¬ p true 4 5) (_x35 : ¬ p true 2 5) (_x25 : ¬ p true 0 4) (_x31 : p true 1 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 2 3 := fun t => c373 h _x27 _x26 _x31 _x29 t _x36
  have h1 : ¬ p true 0 2 := fun t => c343 h _x26 t _x36 _x39 _x29 _x31
  exact c1511 h h1 _x28 h0 _x35 _x25 _x30 _x37 _x40
theorem c8321 (_x28 : ¬ p true 1 2) (_x42 : p true 5 6) (_x30 : ¬ p true 1 4) (_x22 : p true 0 1) (_x39 : p true 3 6) (_x37 : ¬ p true 3 4) (_x27 : p true 0 6) (_x40 : ¬ p true 4 5) (_x35 : ¬ p true 2 5) (_x25 : ¬ p true 0 4) (_x31 : p true 1 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 2 6 := fun t => c8320 h t _x28 _x30 _x39 _x37 _x27 _x40 _x35 _x25 _x31 _x26 _x29
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c6153 h _x30 _x40 _x25 h0 _x26 _x35 _x28 _x31 t _x27 _x29)
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c1491 h _x28 t _x35 h0 _x25 _x30 _x37 _x40)
  exact c297 h h1 _x22 _x31 _x42 _x39 h2
theorem c8322 (_x42 : p true 5 6) (_x30 : ¬ p true 1 4) (_x24 : p true 0 3) (_x22 : p true 0 1) (_x39 : p true 3 6) (_x37 : ¬ p true 3 4) (_x27 : p true 0 6) (_x40 : ¬ p true 4 5) (_x35 : ¬ p true 2 5) (_x25 : ¬ p true 0 4) (_x31 : p true 1 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c8321 h t _x42 _x30 _x22 _x39 _x37 _x27 _x40 _x35 _x25 _x31 _x26 _x29)
  have h1 : ¬ p true 2 6 := fun t => c349 h _x26 _x24 _x29 h0 t _x42
  have h2 : ¬ p true 0 2 := fun t => c317 h _x24 t h0 _x31 _x42 _x39
  have h3 : ¬ p true 2 3 := fun t => c355 h _x27 _x24 t h0 _x31 _x42
  exact c1496 h h2 h3 _x35 h1 _x25 _x30 _x37 _x40
theorem c8323 (_x28 : p true 1 2) (_x24 : p true 0 3) (_x22 : p true 0 1) (_x27 : p true 0 6) (_x2 : p false 0 2) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 4 := fun t => c8161 h t _x31 _x29 _x26 _x41
  have h1 : ¬ p true 2 5 := fun t => c8291 h t _x31 _x41 _x26 _x29
  have h2 : ¬ p true 4 5 := fun t => c8316 h t _x2 _x31 _x41 _x26 _x29
  have h3 : ¬ p true 3 4 := fun t => c611 h _x27 _x26 _x31 _x29 t _x41
  have h4 : ¬ p false 3 6 := fun t => c8319 h t _x27 _x2 _x31 _x41 _x26 _x29
  have h5 : p true 3 6 := Classical.byContradiction (fun t => c18 h h4 t)
  have h6 : ¬ p true 1 4 := fun t => c583 h _x26 _x24 h5 _x41 t _x31
  have h7 : ¬ p true 5 6 := fun t => c8322 h t h6 _x24 _x22 h5 h3 _x27 h2 h1 h0 _x31 _x26 _x29
  have h8 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h7)
  have h9 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h3)
  have h10 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h0)
  have h11 : ¬ p true 2 4 := fun t => c149 h _x24 _x22 _x28 t _x41 h5
  have h12 : ¬ p true 2 6 := fun t => c369 h _x26 _x24 h5 t _x28 _x31
  have h13 : ¬ p true 2 3 := fun t => c371 h _x27 _x26 _x31 _x28 t h5
  have h14 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h12)
  have h15 : p true 0 2 := Classical.byContradiction (fun t => c1496 h t h13 h1 h12 h0 h6 h3 h2)
  have h16 : ¬ p false 3 5 := fun t => c666 h h10 _x2 h14 h8 t h9
  have h17 : ¬ p true 3 5 := fun t => c6045 h _x31 h6 h11 h2 _x28 _x26 h15 t _x27 _x29
  exact c17 h h16 h17
theorem c8324 (_x24 : p true 0 3) (_x22 : p true 0 1) (_x27 : p true 0 6) (_x2 : p false 0 2) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 3 6 := fun t => c8319 h t _x27 _x2 _x31 _x41 _x26 _x29
  have h1 : p true 3 6 := Classical.byContradiction (fun t => c18 h h0 t)
  have h2 : ¬ p true 3 4 := fun t => c611 h _x27 _x26 _x31 _x29 t _x41
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h2)
  have h4 : ¬ p true 4 5 := fun t => c8316 h t _x2 _x31 _x41 _x26 _x29
  have h5 : ¬ p true 2 5 := fun t => c8291 h t _x31 _x41 _x26 _x29
  have h6 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h5)
  have h7 : ¬ p true 0 4 := fun t => c8161 h t _x31 _x29 _x26 _x41
  have h8 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h7)
  have h9 : ¬ p true 1 4 := fun t => c583 h _x26 _x24 h1 _x41 t _x31
  have h10 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h9)
  have h11 : ¬ p true 5 6 := fun t => c8322 h t h9 _x24 _x22 h1 h2 _x27 h4 h5 h7 _x31 _x26 _x29
  have h12 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h11)
  have h13 : ¬ p true 1 2 := fun t => c8323 h t _x24 _x22 _x27 _x2 _x31 _x41 _x26 _x29
  have h14 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h13)
  have h15 : ¬ p true 2 6 := fun t => c8320 h t h13 h9 h1 h2 _x27 h4 h5 h7 _x31 _x26 _x29
  have h16 : ¬ p false 0 6 := fun t => c466 h t h8 h10 h14 h6 h12
  have h17 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h15)
  have h18 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t h16 _x29)
  exact c666 h h8 _x2 h17 h12 h18 h3
theorem c8325 (_x15 : p false 2 6) (_x7 : p false 1 2) (_x3 : p false 0 3) (_x18 : ¬ p false 3 6) (_x16 : p false 3 4) (_x19 : p false 4 5) (_x2 : p false 0 2) (_x14 : p false 2 5) (_x4 : p false 0 4) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 1 3 := fun t => c108 h _x4 _x3 t _x7 _x14 _x19
  have h1 : ¬ p false 1 5 := fun t => c80 h _x3 _x2 _x7 t _x19 _x16
  have h2 : ¬ p false 0 1 := fun t => c4881 h _x4 _x3 t _x2
  have h3 : ¬ p false 5 6 := fun t => c668 h _x3 _x2 _x15 t _x19 _x16
  have h4 : ¬ p false 0 6 := fun t => c686 h t _x3 _x16 _x19 _x14 _x15
  have h5 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t h4 _x29)
  have h6 : ¬ p false 4 6 := fun t => c692 h _x4 _x3 h5 _x14 _x15 t
  have h7 : ¬ p false 1 4 := fun t => c128 h _x4 _x3 h5 _x14 _x7 t
  exact c1368 h h2 h0 h7 h1 h4 _x18 h6 h3
theorem c8326 (_x21 : ¬ p false 5 6) (_x9 : ¬ p false 1 4) (_x17 : p false 3 5) (_x15 : ¬ p false 2 6) (_x8 : ¬ p false 1 3) (_x10 : ¬ p false 1 5) (_x1 : ¬ p false 0 1) (_x18 : ¬ p false 3 6) (_x16 : p false 3 4) (_x2 : p false 0 2) (_x14 : p false 2 5) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c1370 h _x1 _x8 _x9 _x10 t _x15 _x18 _x21)
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c1367 h _x1 _x8 _x9 _x10 _x15 _x18 t _x21)
  exact c646 h h0 _x2 _x14 _x17 _x16 h1
theorem c8327 (_x28 : ¬ p true 1 2) (_x3 : p false 0 3) (_x27 : p true 0 6) (_x2 : p false 0 2) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 4 := fun t => c8161 h t _x31 _x29 _x26 _x41
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h0)
  have h2 : ¬ p false 0 1 := fun t => c4881 h h1 _x3 t _x2
  have h3 : ¬ p false 3 6 := fun t => c8319 h t _x27 _x2 _x31 _x41 _x26 _x29
  have h4 : p true 3 6 := Classical.byContradiction (fun t => c18 h h3 t)
  have h5 : ¬ p true 3 4 := fun t => c611 h _x27 _x26 _x31 _x29 t _x41
  have h6 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h5)
  have h7 : ¬ p true 4 5 := fun t => c8316 h t _x2 _x31 _x41 _x26 _x29
  have h8 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h7)
  have h9 : ¬ p true 2 5 := fun t => c8291 h t _x31 _x41 _x26 _x29
  have h10 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h9)
  have h11 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h12 : ¬ p false 1 5 := fun t => c80 h _x3 _x2 h11 t h8 h6
  have h13 : ¬ p false 1 3 := fun t => c108 h h1 _x3 t h11 h10 h8
  have h14 : ¬ p false 2 6 := fun t => c8325 h t h11 _x3 h3 h6 h8 _x2 h10 h1 _x29
  have h15 : p true 2 6 := Classical.byContradiction (fun t => c15 h h14 t)
  have h16 : ¬ p true 2 3 := fun t => c373 h _x27 _x26 _x31 _x29 t h15
  have h17 : p true 1 4 := Classical.byContradiction (fun t => c8320 h h15 _x28 t h4 h5 _x27 h7 h9 h0 _x31 _x26 _x29)
  have h18 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h16)
  have h19 : ¬ p true 3 5 := fun t => c615 h _x27 _x26 t _x29 h17 _x41
  have h20 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h19)
  have h21 : ¬ p false 1 4 := fun t => c128 h h1 _x3 h20 h10 h11 t
  have h22 : p false 5 6 := Classical.byContradiction (fun t => c8326 h t h21 h20 h14 h13 h12 h2 h3 h6 _x2 h10)
  have h23 : ¬ p false 4 6 := fun t => c656 h _x3 _x2 h10 h22 t h6
  have h24 : ¬ p false 0 6 := fun t => c714 h t h1 h6 h18 h10 h22
  exact c1371 h h2 h13 h21 h12 h24 h14 h3 h23
theorem c8328 (_x7 : p false 1 2) (_x9 : ¬ p false 1 4) (_x6 : ¬ p false 0 6) (_x20 : ¬ p false 4 6) (_x15 : ¬ p false 2 6) (_x3 : p false 0 3) (_x18 : ¬ p false 3 6) (_x16 : p false 3 4) (_x19 : p false 4 5) (_x2 : p false 0 2) (_x14 : p false 2 5) (_x4 : p false 0 4) : False := by
  have h0 : ¬ p false 0 1 := fun t => c4881 h _x4 _x3 t _x2
  have h1 : ¬ p false 1 5 := fun t => c80 h _x3 _x2 _x7 t _x19 _x16
  have h2 : ¬ p false 1 3 := fun t => c108 h _x4 _x3 t _x7 _x14 _x19
  exact c1371 h h0 h2 _x9 h1 _x6 _x15 _x18 _x20
theorem c8329 (_x9 : ¬ p false 1 4) (_x6 : ¬ p false 0 6) (_x20 : ¬ p false 4 6) (_x15 : ¬ p false 2 6) (_x13 : p false 2 4) (_x3 : p false 0 3) (_x18 : ¬ p false 3 6) (_x16 : p false 3 4) (_x19 : p false 4 5) (_x2 : p false 0 2) (_x14 : p false 2 5) (_x4 : p false 0 4) : False := by
  have h0 : ¬ p false 0 1 := fun t => c4881 h _x4 _x3 t _x2
  have h1 : ¬ p false 1 2 := fun t => c8328 h t _x9 _x6 _x20 _x15 _x3 _x18 _x16 _x19 _x2 _x14 _x4
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c1376 h h0 h1 _x9 t _x6 _x15 _x18 _x20)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c1386 h h0 h1 t _x9 _x6 _x15 _x18 _x20)
  exact c96 h _x3 _x2 _x13 _x19 h2 h3
theorem c8330 (_x21 : p false 5 6) (_x12 : p false 2 3) (_x13 : p false 2 4) (_x3 : p false 0 3) (_x18 : ¬ p false 3 6) (_x16 : p false 3 4) (_x19 : p false 4 5) (_x2 : p false 0 2) (_x14 : p false 2 5) (_x4 : p false 0 4) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 0 1 := fun t => c4881 h _x4 _x3 t _x2
  have h1 : ¬ p false 2 6 := fun t => c680 h _x4 _x3 _x12 t _x21 _x19
  have h2 : ¬ p false 4 6 := fun t => c656 h _x3 _x2 _x14 _x21 t _x16
  have h3 : ¬ p false 0 6 := fun t => c714 h t _x4 _x16 _x12 _x14 _x21
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t h3 _x29)
  have h5 : p false 1 4 := Classical.byContradiction (fun t => c8329 h t h3 h2 h1 _x13 _x3 _x18 _x16 _x19 _x2 _x14 _x4)
  have h6 : ¬ p false 1 5 := fun t => c100 h _x3 _x2 _x14 t h5 _x16
  have h7 : ¬ p false 1 3 := fun t => c104 h _x3 _x2 _x14 _x19 h5 t
  have h8 : ¬ p false 1 2 := fun t => c76 h _x3 _x2 t h5 _x19 h4
  exact c1381 h h0 h8 h7 h6 h3 h1 _x18 h2
theorem c8331 (_x9 : p false 1 4) (_x6 : ¬ p false 0 6) (_x17 : p false 3 5) (_x15 : ¬ p false 2 6) (_x21 : ¬ p false 5 6) (_x1 : ¬ p false 0 1) (_x3 : p false 0 3) (_x18 : ¬ p false 3 6) (_x16 : p false 3 4) (_x19 : p false 4 5) (_x2 : p false 0 2) (_x14 : p false 2 5) : False := by
  have h0 : ¬ p false 1 5 := fun t => c100 h _x3 _x2 _x14 t _x9 _x16
  have h1 : ¬ p false 1 3 := fun t => c104 h _x3 _x2 _x14 _x19 _x9 t
  have h2 : ¬ p false 1 2 := fun t => c76 h _x3 _x2 t _x9 _x19 _x17
  exact c1380 h _x1 h2 h1 h0 _x6 _x15 _x18 _x21
theorem c8332 (_x7 : ¬ p false 1 2) (_x9 : ¬ p false 1 4) (_x6 : ¬ p false 0 6) (_x15 : ¬ p false 2 6) (_x21 : ¬ p false 5 6) (_x12 : p false 2 3) (_x1 : ¬ p false 0 1) (_x18 : ¬ p false 3 6) (_x19 : p false 4 5) (_x2 : p false 0 2) (_x4 : p false 0 4) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c1385 h _x1 _x7 t _x9 _x6 _x15 _x18 _x21)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c1375 h _x1 _x7 _x9 t _x6 _x15 _x18 _x21)
  exact c84 h _x4 _x2 _x12 h0 h1 _x19
theorem c8333 (_x6 : ¬ p false 0 6) (_x17 : p false 3 5) (_x15 : ¬ p false 2 6) (_x21 : ¬ p false 5 6) (_x12 : p false 2 3) (_x3 : p false 0 3) (_x18 : ¬ p false 3 6) (_x16 : p false 3 4) (_x19 : p false 4 5) (_x2 : p false 0 2) (_x14 : p false 2 5) (_x4 : p false 0 4) : False := by
  have h0 : ¬ p false 0 1 := fun t => c4881 h _x4 _x3 t _x2
  have h1 : ¬ p false 1 4 := fun t => c8331 h t _x6 _x17 _x15 _x21 h0 _x3 _x18 _x16 _x19 _x2 _x14
  have h2 : p false 1 2 := Classical.byContradiction (fun t => c8332 h t h1 _x6 _x15 _x21 _x12 h0 _x18 _x19 _x2 _x4)
  have h3 : ¬ p false 1 5 := fun t => c80 h _x3 _x2 h2 t _x19 _x16
  have h4 : ¬ p false 1 3 := fun t => c108 h _x4 _x3 t h2 _x14 _x19
  exact c1370 h h0 h4 h1 h3 _x6 _x15 _x18 _x21
theorem c8334 (_x7 : p false 1 2) (_x9 : ¬ p false 1 4) (_x17 : p false 3 5) (_x15 : ¬ p false 2 6) (_x21 : ¬ p false 5 6) (_x3 : p false 0 3) (_x18 : ¬ p false 3 6) (_x16 : p false 3 4) (_x19 : p false 4 5) (_x2 : p false 0 2) (_x14 : p false 2 5) (_x4 : p false 0 4) : False := by
  have h0 : ¬ p false 0 1 := fun t => c4881 h _x4 _x3 t _x2
  have h1 : ¬ p false 1 5 := fun t => c80 h _x3 _x2 _x7 t _x19 _x16
  have h2 : ¬ p false 1 3 := fun t => c108 h _x4 _x3 t _x7 _x14 _x19
  exact c8326 h _x21 _x9 _x17 _x15 h2 h1 h0 _x18 _x16 _x2 _x14
theorem c8335 (_x9 : ¬ p false 1 4) (_x17 : p false 3 5) (_x15 : ¬ p false 2 6) (_x21 : ¬ p false 5 6) (_x12 : p false 2 3) (_x3 : p false 0 3) (_x18 : ¬ p false 3 6) (_x16 : p false 3 4) (_x19 : p false 4 5) (_x2 : p false 0 2) (_x14 : p false 2 5) (_x4 : p false 0 4) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c8333 h t _x17 _x15 _x21 _x12 _x3 _x18 _x16 _x19 _x2 _x14 _x4)
  have h1 : ¬ p false 4 6 := fun t => c646 h h0 _x2 _x14 _x17 _x16 t
  have h2 : ¬ p false 0 1 := fun t => c4881 h _x4 _x3 t _x2
  have h3 : ¬ p false 1 2 := fun t => c8334 h t _x9 _x17 _x15 _x21 _x3 _x18 _x16 _x19 _x2 _x14 _x4
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c1382 h h2 h3 t _x9 _x15 _x18 h1 _x21)
  have h5 : p false 1 5 := Classical.byContradiction (fun t => c7073 h h0 _x16 _x12 h2 _x9 t h3 _x19 _x4 _x3 _x14 _x18)
  exact c84 h _x4 _x2 _x12 h4 h5 _x19
theorem c8336 (_x15 : ¬ p false 2 6) (_x21 : ¬ p false 5 6) (_x12 : p false 2 3) (_x28 : p true 1 2) (_x3 : p false 0 3) (_x18 : ¬ p false 3 6) (_x16 : p false 3 4) (_x27 : p true 0 6) (_x19 : p false 4 5) (_x2 : p false 0 2) (_x14 : p false 2 5) (_x4 : p false 0 4) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 0 1 := fun t => c4881 h _x4 _x3 t _x2
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h2 : ¬ p true 3 5 := fun t => c379 h _x27 _x26 t _x29 _x28 h1
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h2)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c8333 h t h3 _x15 _x21 _x12 _x3 _x18 _x16 _x19 _x2 _x14 _x4)
  have h5 : ¬ p false 4 6 := fun t => c646 h h4 _x2 _x14 h3 _x16 t
  have h6 : p false 1 4 := Classical.byContradiction (fun t => c8335 h t h3 _x15 _x21 _x12 _x3 _x18 _x16 _x19 _x2 _x14 _x4)
  have h7 : ¬ p false 1 5 := fun t => c100 h _x3 _x2 _x14 t h6 _x16
  have h8 : ¬ p false 1 3 := fun t => c104 h _x3 _x2 _x14 _x19 h6 t
  have h9 : ¬ p false 1 2 := fun t => c76 h _x3 _x2 t h6 _x19 h3
  exact c1377 h h0 h9 h8 h7 _x15 _x18 h5 _x21
theorem c8337 (_x9 : p false 1 4) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x6 : ¬ p false 0 6) (_x21 : ¬ p false 5 6) (_x1 : ¬ p false 0 1) (_x3 : p false 0 3) (_x18 : ¬ p false 3 6) (_x16 : p false 3 4) (_x19 : p false 4 5) (_x2 : p false 0 2) (_x14 : p false 2 5) : False := by
  have h0 : ¬ p false 1 5 := fun t => c100 h _x3 _x2 _x14 t _x9 _x16
  have h1 : ¬ p false 1 3 := fun t => c104 h _x3 _x2 _x14 _x19 _x9 t
  exact c1378 h _x1 _x7 h1 h0 _x6 _x18 _x20 _x21
theorem c8338 (_x3 : p false 0 3) (_x27 : p true 0 6) (_x2 : p false 0 2) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 3 6 := fun t => c8319 h t _x27 _x2 _x31 _x41 _x26 _x29
  have h1 : p true 3 6 := Classical.byContradiction (fun t => c18 h h0 t)
  have h2 : ¬ p true 3 4 := fun t => c611 h _x27 _x26 _x31 _x29 t _x41
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h2)
  have h4 : ¬ p true 4 5 := fun t => c8316 h t _x2 _x31 _x41 _x26 _x29
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h4)
  have h6 : ¬ p true 2 5 := fun t => c8291 h t _x31 _x41 _x26 _x29
  have h7 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h6)
  have h8 : ¬ p true 0 4 := fun t => c8161 h t _x31 _x29 _x26 _x41
  have h9 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h8)
  have h10 : ¬ p false 0 1 := fun t => c4881 h h9 _x3 t _x2
  have h11 : p true 1 2 := Classical.byContradiction (fun t => c8327 h t _x3 _x27 _x2 _x31 _x41 _x26 _x29)
  have h12 : ¬ p true 2 4 := fun t => c491 h _x27 _x26 _x31 h11 t _x41
  have h13 : ¬ p true 2 3 := fun t => c371 h _x27 _x26 _x31 h11 t h1
  have h14 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h12)
  have h15 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h13)
  have h16 : ¬ p false 5 6 := fun t => c8330 h t h15 h14 _x3 h0 h3 h5 _x2 h7 h9 _x29
  have h17 : p false 2 6 := Classical.byContradiction (fun t => c8336 h t h16 h15 h11 _x3 h0 h3 _x27 h5 _x2 h7 h9 _x26 _x29)
  have h18 : ¬ p false 0 6 := fun t => c686 h t _x3 h3 h5 h7 h17
  have h19 : ¬ p false 1 2 := fun t => c8325 h h17 t _x3 h0 h3 h5 _x2 h7 h9 _x29
  have h20 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t h18 _x29)
  have h21 : ¬ p false 4 6 := fun t => c692 h h9 _x3 h20 h7 h17 t
  have h22 : ¬ p false 1 4 := fun t => c8337 h t h21 h19 h18 h16 h10 _x3 h0 h3 h5 _x2 h7
  have h23 : p false 1 5 := Classical.byContradiction (fun t => c1373 h h10 h19 h22 t h18 h0 h21 h16)
  have h24 : p false 1 3 := Classical.byContradiction (fun t => c1383 h h10 h19 t h22 h18 h0 h21 h16)
  exact c96 h _x3 _x2 h14 h5 h23 h24
theorem c8339 (_x27 : p true 0 6) (_x2 : p false 0 2) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 4 5 := fun t => c8316 h t _x2 _x31 _x41 _x26 _x29
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h0)
  have h2 : ¬ p true 2 5 := fun t => c8291 h t _x31 _x41 _x26 _x29
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h2)
  have h4 : ¬ p true 0 4 := fun t => c8161 h t _x31 _x29 _x26 _x41
  have h5 : ¬ p true 3 4 := fun t => c611 h _x27 _x26 _x31 _x29 t _x41
  have h6 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h5)
  have h7 : ¬ p false 3 6 := fun t => c8319 h t _x27 _x2 _x31 _x41 _x26 _x29
  have h8 : p true 3 6 := Classical.byContradiction (fun t => c18 h h7 t)
  have h9 : ¬ p false 0 3 := fun t => c8338 h t _x27 _x2 _x31 _x41 _x26 _x29
  have h10 : p true 0 3 := Classical.byContradiction (fun t => c3 h h9 t)
  have h11 : ¬ p true 1 4 := fun t => c583 h _x26 h10 h8 _x41 t _x31
  have h12 : ¬ p true 0 1 := fun t => c8324 h h10 t _x27 _x2 _x31 _x41 _x26 _x29
  have h13 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h11)
  have h14 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h12)
  have h15 : ¬ p false 3 5 := fun t => c52 h _x2 h14 h13 h6 t h3
  have h16 : p true 3 5 := Classical.byContradiction (fun t => c17 h h15 t)
  have h17 : p false 0 6 := Classical.byContradiction (fun t => c6727 h h15 t _x29)
  have h18 : ¬ p false 2 6 := fun t => c398 h h17 h14 h13 h1 h3 t
  have h19 : p true 2 6 := Classical.byContradiction (fun t => c15 h h18 t)
  have h20 : ¬ p true 1 2 := fun t => c363 h _x27 h10 h16 _x31 t h19
  exact c8320 h h19 h20 h11 h8 h5 _x27 h0 h2 h4 _x31 _x26 _x29
theorem c8340 (_x24 : p true 0 3) (_x32 : p true 1 6) (_x23 : ¬ p true 0 2) (_x39 : p true 3 6) (_x36 : p true 2 6) (_x40 : ¬ p true 4 5) (_x35 : ¬ p true 2 5) (_x25 : ¬ p true 0 4) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) : False := by
  have h0 : ¬ p true 3 4 := fun t => c569 h _x26 _x24 t _x41 _x32 _x31
  have h1 : ¬ p true 1 4 := fun t => c583 h _x26 _x24 _x39 _x41 t _x31
  have h2 : ¬ p true 1 2 := fun t => c369 h _x26 _x24 _x39 _x36 t _x31
  have h3 : ¬ p true 2 3 := fun t => c361 h _x26 _x24 t _x36 _x32 _x31
  exact c1511 h _x23 h2 h3 _x35 _x25 h1 h0 _x40
theorem c8341 (_x28 : ¬ p true 1 2) (_x3 : p false 0 3) (_x32 : p true 1 6) (_x9 : p false 1 4) (_x39 : p true 3 6) (_x16 : p false 3 4) (_x40 : ¬ p true 4 5) (_x2 : p false 0 2) (_x14 : p false 2 5) (_x25 : ¬ p true 0 4) (_x41 : p true 4 6) (_x26 : p true 0 5) : False := by
  have h0 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h1 : ¬ p false 0 1 := fun t => c4881 h h0 _x3 t _x2
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h h1 t)
  have h3 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h4 : ¬ p false 3 5 := fun t => c128 h h0 _x3 t _x14 h3 _x9
  have h5 : ¬ p false 0 5 := fun t => c122 h t _x3 _x16 _x9 h3 _x14
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h h4 t)
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c7105 h _x32 _x25 h0 _x28 h5 h6 _x2 t _x41 _x40 _x3)
  exact c523 h _x26 h2 h7 _x41 _x39 h6
theorem c8342 (_x9 : p false 1 4) (_x23 : ¬ p true 0 2) (_x16 : p false 3 4) (_x15 : ¬ p false 2 6) (_x27 : ¬ p true 0 6) (_x40 : ¬ p true 4 5) (_x2 : p false 0 2) (_x35 : ¬ p true 2 5) (_x25 : ¬ p true 0 4) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h3 : ¬ p false 3 6 := fun t => c650 h h2 _x2 h1 h0 _x16 t
  have h4 : p true 3 6 := Classical.byContradiction (fun t => c18 h h3 t)
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h6 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h7 : ¬ p false 1 6 := fun t => c454 h h2 _x2 h1 h0 _x9 t
  have h8 : p true 1 6 := Classical.byContradiction (fun t => c11 h h7 t)
  have h9 : ¬ p true 0 3 := fun t => c8340 h t h8 _x23 h4 h5 _x40 _x35 _x25 _x31 _x41 _x26
  have h10 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h9)
  have h11 : ¬ p false 0 1 := fun t => c4881 h h6 h10 t _x2
  have h12 : ¬ p false 1 5 := fun t => c100 h h10 _x2 h1 t _x9 _x16
  have h13 : ¬ p false 1 3 := fun t => c104 h h10 _x2 h1 h0 _x9 t
  have h14 : p true 0 1 := Classical.byContradiction (fun t => c1 h h11 t)
  have h15 : p true 1 2 := Classical.byContradiction (fun t => c8341 h t h10 h8 _x9 h4 _x16 _x40 _x2 h1 _x25 _x41 _x26)
  have h16 : ¬ p true 3 5 := fun t => c271 h _x26 h14 h15 h5 h4 t
  have h17 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h16)
  have h18 : ¬ p true 2 4 := fun t => c7094 h _x25 _x27 t h15 h8 h16 _x23 _x2 _x41 _x40 _x26 h9
  have h19 : ¬ p false 1 2 := fun t => c76 h h10 _x2 t _x9 h0 h17
  have h20 : ¬ p false 4 6 := fun t => c646 h h2 _x2 h1 h17 _x16 t
  have h21 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h18)
  have h22 : p false 5 6 := Classical.byContradiction (fun t => c1377 h h11 h19 h13 h12 _x15 h3 h20 t)
  exact c682 h h2 h10 _x16 h21 h1 h22
theorem c8343 (_x16 : p false 3 4) (_x15 : ¬ p false 2 6) (_x2 : p false 0 2) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h1 : ¬ p true 0 6 := fun t => c8339 h t _x2 _x31 _x41 _x26 _x29
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h1)
  have h3 : ¬ p true 4 5 := fun t => c8316 h t _x2 _x31 _x41 _x26 _x29
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h3)
  have h5 : ¬ p true 2 5 := fun t => c8291 h t _x31 _x41 _x26 _x29
  have h6 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h5)
  have h7 : ¬ p true 0 4 := fun t => c8161 h t _x31 _x29 _x26 _x41
  have h8 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h7)
  have h9 : ¬ p false 3 6 := fun t => c650 h h2 _x2 h6 h4 _x16 t
  have h10 : p true 3 6 := Classical.byContradiction (fun t => c18 h h9 t)
  have h11 : ¬ p true 0 2 := fun t => c343 h _x26 t h0 h10 _x29 _x31
  have h12 : ¬ p false 1 4 := fun t => c8342 h t h11 _x16 _x15 h1 h3 _x2 h5 h7 _x31 _x41 _x26
  have h13 : p true 1 4 := Classical.byContradiction (fun t => c9 h h12 t)
  have h14 : ¬ p true 0 3 := fun t => c583 h _x26 t h10 _x41 h13 _x31
  have h15 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h14)
  have h16 : ¬ p false 0 1 := fun t => c4881 h h8 h15 t _x2
  have h17 : p true 0 1 := Classical.byContradiction (fun t => c1 h h16 t)
  have h18 : ¬ p true 3 5 := fun t => c523 h _x26 h17 h13 _x41 h10 t
  have h19 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h18)
  have h20 : p true 5 6 := Classical.byContradiction (fun t => c1087 h h11 h14 h7 h1 h5 h18 h3 t)
  have h21 : ¬ p true 2 3 := fun t => c277 h _x26 h17 _x29 t h0 h20
  have h22 : ¬ p true 2 4 := fun t => c397 h _x26 h17 h13 t h0 h20
  have h23 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h21)
  have h24 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h22)
  have h25 : ¬ p false 5 6 := fun t => c8330 h t h23 h24 h15 h9 _x16 h4 _x2 h6 h8 _x29
  exact c8335 h h12 h19 _x15 h25 h23 h15 h9 _x16 h4 _x2 h6 h8
theorem c8344 (_x38 : p true 3 5) (_x22 : p true 0 1) (_x39 : p true 3 6) (_x37 : p true 3 4) (_x36 : p true 2 6) (_x6 : p false 0 6) (_x2 : p false 0 2) (_x14 : p false 2 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 1 4 := fun t => c7138 h _x22 _x14 _x6 _x29 t _x41 _x37 _x36 _x38 _x26 _x2
  have h1 : ¬ p true 1 4 := fun t => c523 h _x26 _x22 t _x41 _x39 _x38
  exact c9 h h0 h1
theorem c8345 (_x3 : p false 0 3) (_x39 : p true 3 6) (_x15 : ¬ p false 2 6) (_x2 : p false 0 2) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h1 : ¬ p true 0 2 := fun t => c343 h _x26 t h0 _x39 _x29 _x31
  have h2 : ¬ p false 3 4 := fun t => c8343 h t _x15 _x2 _x31 _x41 _x26 _x29
  have h3 : p true 3 4 := Classical.byContradiction (fun t => c16 h h2 t)
  have h4 : ¬ p true 0 6 := fun t => c8339 h t _x2 _x31 _x41 _x26 _x29
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h4)
  have h6 : ¬ p true 4 5 := fun t => c8316 h t _x2 _x31 _x41 _x26 _x29
  have h7 : ¬ p true 2 5 := fun t => c8291 h t _x31 _x41 _x26 _x29
  have h8 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h7)
  have h9 : ¬ p true 0 4 := fun t => c8161 h t _x31 _x29 _x26 _x41
  have h10 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h9)
  have h11 : ¬ p false 0 1 := fun t => c4881 h h10 _x3 t _x2
  have h12 : p true 0 1 := Classical.byContradiction (fun t => c1 h h11 t)
  have h13 : ¬ p true 5 6 := fun t => c505 h _x26 h12 _x29 h3 _x41 t
  have h14 : ¬ p true 3 5 := fun t => c8344 h t h12 _x39 h3 h0 h5 _x2 h8 _x41 _x26 _x29
  have h15 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h14)
  have h16 : p true 0 3 := Classical.byContradiction (fun t => c1087 h h1 t h9 h4 h7 h14 h6 h13)
  have h17 : ¬ p true 1 6 := fun t => c569 h _x26 h16 h3 _x41 t _x31
  have h18 : ¬ p true 1 2 := fun t => c369 h _x26 h16 _x39 h0 t _x31
  have h19 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h17)
  have h20 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h18)
  exact c364 h h5 _x3 h15 h8 h20 h19
theorem c8346 (_x39 : p true 3 6) (_x15 : ¬ p false 2 6) (_x2 : p false 0 2) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 3 4 := fun t => c8343 h t _x15 _x2 _x31 _x41 _x26 _x29
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c16 h h0 t)
  have h2 : ¬ p true 0 6 := fun t => c8339 h t _x2 _x31 _x41 _x26 _x29
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h2)
  have h4 : ¬ p true 4 5 := fun t => c8316 h t _x2 _x31 _x41 _x26 _x29
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h4)
  have h6 : ¬ p true 2 5 := fun t => c8291 h t _x31 _x41 _x26 _x29
  have h7 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h6)
  have h8 : ¬ p false 0 3 := fun t => c8345 h t _x39 _x15 _x2 _x31 _x41 _x26 _x29
  have h9 : p true 0 3 := Classical.byContradiction (fun t => c3 h h8 t)
  have h10 : ¬ p true 1 6 := fun t => c569 h _x26 h9 h1 _x41 t _x31
  have h11 : ¬ p true 1 4 := fun t => c583 h _x26 h9 _x39 _x41 t _x31
  have h12 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h10)
  have h13 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h11)
  exact c454 h h3 _x2 h7 h5 h13 h12
theorem c8347 (_x24 : p true 0 3) (_x33 : p true 2 3) (_x37 : p true 3 4) (_x36 : p true 2 6) (_x27 : ¬ p true 0 6) (_x40 : ¬ p true 4 5) (_x2 : p false 0 2) (_x35 : ¬ p true 2 5) (_x25 : ¬ p true 0 4) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h3 : ¬ p true 1 6 := fun t => c569 h _x26 _x24 _x37 _x41 t _x31
  have h4 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h3)
  have h5 : ¬ p false 1 4 := fun t => c454 h h0 _x2 h2 h1 t h4
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c9 h h5 t)
  have h7 : ¬ p true 0 2 := fun t => c463 h _x26 t _x36 _x41 h6 _x31
  have h8 : ¬ p true 5 6 := fun t => c837 h _x31 h6 _x37 _x33 _x36 t
  have h9 : ¬ p true 3 5 := fun t => c847 h _x31 h6 _x41 _x36 _x33 t
  have h10 : ¬ p true 0 1 := fun t => c175 h _x24 t h6 _x41 _x36 _x33
  exact c1097 h h10 h7 _x25 _x27 _x35 h9 _x40 h8
theorem c8348 (_x15 : ¬ p false 2 6) (_x2 : p false 0 2) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 6 := fun t => c8339 h t _x2 _x31 _x41 _x26 _x29
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h0)
  have h2 : ¬ p true 4 5 := fun t => c8316 h t _x2 _x31 _x41 _x26 _x29
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h2)
  have h4 : ¬ p true 2 5 := fun t => c8291 h t _x31 _x41 _x26 _x29
  have h5 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h4)
  have h6 : ¬ p true 0 4 := fun t => c8161 h t _x31 _x29 _x26 _x41
  have h7 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h6)
  have h8 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h9 : ¬ p false 3 4 := fun t => c8343 h t _x15 _x2 _x31 _x41 _x26 _x29
  have h10 : p true 3 4 := Classical.byContradiction (fun t => c16 h h9 t)
  have h11 : ¬ p true 3 6 := fun t => c8346 h t _x15 _x2 _x31 _x41 _x26 _x29
  have h12 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h11)
  have h13 : ¬ p false 2 3 := fun t => c722 h h1 h7 h3 h5 t h12
  have h14 : p true 2 3 := Classical.byContradiction (fun t => c12 h h13 t)
  have h15 : ¬ p true 0 3 := fun t => c8347 h t h14 h10 h8 h0 h2 _x2 h4 h6 _x31 _x41 _x26
  have h16 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h15)
  have h17 : ¬ p false 0 1 := fun t => c4881 h h7 h16 t _x2
  have h18 : p true 0 1 := Classical.byContradiction (fun t => c1 h h17 t)
  have h19 : ¬ p true 0 2 := fun t => c161 h t h18 _x29 h10 _x41 h8
  have h20 : ¬ p true 5 6 := fun t => c505 h _x26 h18 _x29 h10 _x41 t
  have h21 : p true 3 5 := Classical.byContradiction (fun t => c1087 h h19 h15 h6 h0 h4 t h2 h20)
  have h22 : ¬ p false 1 4 := fun t => c7138 h h18 h5 h1 _x29 t _x41 h10 h8 h21 _x26 _x2
  have h23 : ¬ p true 1 4 := fun t => c847 h _x31 t _x41 h8 h14 h21
  exact c9 h h22 h23
theorem c8349 (_x30 : p true 1 4) (_x33 : p true 2 3) (_x42 : ¬ p true 5 6) (_x39 : p true 3 6) (_x22 : p true 0 1) (_x24 : ¬ p true 0 3) (_x27 : ¬ p true 0 6) (_x40 : ¬ p true 4 5) (_x35 : ¬ p true 2 5) (_x25 : ¬ p true 0 4) (_x41 : p true 4 6) (_x26 : p true 0 5) : False := by
  have h0 : ¬ p true 0 2 := fun t => c177 h t _x22 _x30 _x41 _x39 _x33
  have h1 : ¬ p true 3 5 := fun t => c523 h _x26 _x22 _x30 _x41 _x39 t
  exact c1087 h h0 _x24 _x25 _x27 _x35 h1 _x40 _x42
theorem c8350 (_x24 : ¬ p true 0 3) (_x2 : p false 0 2) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 6 := Classical.byContradiction (fun t => c8348 h t _x2 _x31 _x41 _x26 _x29)
  have h1 : ¬ p true 0 6 := fun t => c8339 h t _x2 _x31 _x41 _x26 _x29
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h1)
  have h3 : ¬ p true 4 5 := fun t => c8316 h t _x2 _x31 _x41 _x26 _x29
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h3)
  have h5 : ¬ p true 2 5 := fun t => c8291 h t _x31 _x41 _x26 _x29
  have h6 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h5)
  have h7 : ¬ p true 0 4 := fun t => c8161 h t _x31 _x29 _x26 _x41
  have h8 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h7)
  have h9 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h10 : ¬ p false 0 1 := fun t => c4881 h h8 h9 t _x2
  have h11 : ¬ p false 3 6 := fun t => c700 h h8 h9 t h0 h6 h4
  have h12 : ¬ p false 3 4 := fun t => c686 h h2 h9 t h4 h6 h0
  have h13 : p true 0 1 := Classical.byContradiction (fun t => c1 h h10 t)
  have h14 : p true 3 6 := Classical.byContradiction (fun t => c18 h h11 t)
  have h15 : p true 3 4 := Classical.byContradiction (fun t => c16 h h12 t)
  have h16 : ¬ p true 5 6 := fun t => c505 h _x26 h13 _x29 h15 _x41 t
  have h17 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h16)
  have h18 : ¬ p false 2 3 := fun t => c680 h h8 h9 t h0 h17 h4
  have h19 : p true 2 3 := Classical.byContradiction (fun t => c12 h h18 t)
  have h20 : ¬ p true 1 4 := fun t => c8349 h t h19 h16 h14 h13 _x24 h1 h3 h5 h7 _x41 _x26
  have h21 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h20)
  have h22 : ¬ p false 1 6 := fun t => c454 h h2 _x2 h6 h4 h21 t
  have h23 : p true 1 6 := Classical.byContradiction (fun t => c11 h h22 t)
  have h24 : ¬ p true 0 2 := fun t => c189 h t h13 h23 _x41 h15 h19
  have h25 : ¬ p true 3 5 := fun t => c543 h _x26 h13 h23 _x41 h15 t
  exact c1087 h h24 _x24 h7 h1 h5 h25 h3 h16
theorem c8351 (_x11 : p false 1 6) (_x2 : p false 0 2) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 3 := Classical.byContradiction (fun t => c8350 h t _x2 _x31 _x41 _x26 _x29)
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c8348 h t _x2 _x31 _x41 _x26 _x29)
  have h2 : ¬ p true 0 6 := fun t => c8339 h t _x2 _x31 _x41 _x26 _x29
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h2)
  have h4 : ¬ p true 4 5 := fun t => c8316 h t _x2 _x31 _x41 _x26 _x29
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h4)
  have h6 : ¬ p true 2 5 := fun t => c8291 h t _x31 _x41 _x26 _x29
  have h7 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h6)
  have h8 : ¬ p true 0 4 := fun t => c8161 h t _x31 _x29 _x26 _x41
  have h9 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h8)
  have h10 : ¬ p false 0 1 := fun t => c420 h h9 t _x11 h1 h7 h5
  have h11 : ¬ p false 1 4 := fun t => c454 h h3 _x2 h7 h5 t _x11
  have h12 : ¬ p false 1 2 := fun t => c484 h h3 h9 h5 h7 t _x11
  have h13 : p true 0 1 := Classical.byContradiction (fun t => c1 h h10 t)
  have h14 : p true 1 4 := Classical.byContradiction (fun t => c9 h h11 t)
  have h15 : p true 1 2 := Classical.byContradiction (fun t => c7 h h12 t)
  have h16 : ¬ p true 3 6 := fun t => c583 h _x26 h0 t _x41 h14 _x31
  have h17 : p false 3 5 := Classical.byContradiction (fun t => c7893 h h13 h4 _x41 h15 _x29 h11 t)
  have h18 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h16)
  exact c660 h h9 _x2 h1 h18 h17 h5
theorem c8352 (_x21 : p false 5 6) (_x10 : ¬ p false 1 5) (_x1 : ¬ p false 0 1) (_x9 : p false 1 4) (_x17 : ¬ p false 3 5) (_x3 : ¬ p false 0 3) (_x18 : ¬ p false 3 6) (_x16 : p false 3 4) (_x11 : ¬ p false 1 6) (_x6 : p false 0 6) (_x14 : p false 2 5) (_x4 : p false 0 4) : False := by
  have h0 : ¬ p false 2 3 := fun t => c714 h _x6 _x4 _x16 t _x14 _x21
  have h1 : ¬ p false 1 2 := fun t => c466 h _x6 _x4 _x9 t _x14 _x21
  exact c1224 h _x1 h1 _x10 _x11 _x3 h0 _x17 _x18
theorem c8353 (_x28 : p true 1 2) (_x2 : p false 0 2) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 4 := fun t => c8161 h t _x31 _x29 _x26 _x41
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h0)
  have h2 : ¬ p true 2 5 := fun t => c8291 h t _x31 _x41 _x26 _x29
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h2)
  have h4 : ¬ p true 0 6 := fun t => c8339 h t _x2 _x31 _x41 _x26 _x29
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h4)
  have h6 : ¬ p false 1 6 := fun t => c8351 h t _x2 _x31 _x41 _x26 _x29
  have h7 : p true 0 3 := Classical.byContradiction (fun t => c8350 h t _x2 _x31 _x41 _x26 _x29)
  have h8 : p true 1 6 := Classical.byContradiction (fun t => c11 h h6 t)
  have h9 : ¬ p true 3 4 := fun t => c569 h _x26 h7 t _x41 h8 _x31
  have h10 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h9)
  have h11 : ¬ p true 4 5 := fun t => c8316 h t _x2 _x31 _x41 _x26 _x29
  have h12 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h11)
  have h13 : ¬ p false 3 6 := fun t => c650 h h5 _x2 h3 h12 h10 t
  have h14 : p false 2 6 := Classical.byContradiction (fun t => c8348 h t _x2 _x31 _x41 _x26 _x29)
  have h15 : ¬ p false 0 3 := fun t => c686 h h5 t h10 h12 h3 h14
  have h16 : ¬ p false 3 5 := fun t => c718 h h5 h1 h10 t h3 h14
  have h17 : p true 3 6 := Classical.byContradiction (fun t => c18 h h13 t)
  have h18 : ¬ p true 1 4 := fun t => c583 h _x26 h7 h17 _x41 t _x31
  have h19 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h18)
  have h20 : ¬ p false 0 1 := fun t => c398 h h5 t h19 h12 h3 h14
  have h21 : ¬ p false 1 5 := fun t => c470 h h5 h1 h19 t h3 h14
  have h22 : ¬ p false 5 6 := fun t => c8352 h t h21 h20 h19 h16 h15 h13 h10 h6 h5 h3 h1
  have h23 : p true 5 6 := Classical.byContradiction (fun t => c21 h h22 t)
  have h24 : p true 0 1 := Classical.byContradiction (fun t => c1 h h20 t)
  have h25 : p true 3 5 := Classical.byContradiction (fun t => c17 h h16 t)
  have h26 : ¬ p true 2 6 := fun t => c369 h _x26 h7 h17 t _x28 _x31
  have h27 : ¬ p true 0 2 := fun t => c319 h _x26 t _x28 h8 h17 h25
  have h28 : ¬ p true 2 3 := fun t => c357 h _x26 h7 t _x28 h8 h23
  exact c6540 h _x41 h11 h2 h26 h8 h28 h18 _x26 h24 h27 h25 _x29
theorem c8354 (_x23 : ¬ p true 0 2) (_x28 : ¬ p true 1 2) (_x39 : p true 3 6) (_x32 : p true 1 6) (_x24 : p true 0 3) (_x40 : ¬ p true 4 5) (_x35 : ¬ p true 2 5) (_x25 : ¬ p true 0 4) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) : False := by
  have h0 : ¬ p true 1 4 := fun t => c583 h _x26 _x24 _x39 _x41 t _x31
  have h1 : ¬ p true 3 4 := fun t => c569 h _x26 _x24 t _x41 _x32 _x31
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c1501 h _x23 _x28 _x35 t _x25 h0 h1 _x40)
  exact c8340 h _x24 _x32 _x23 _x39 h2 _x40 _x35 _x25 _x31 _x41 _x26
theorem c8355 (_x2 : p false 0 2) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 2 5 := fun t => c8291 h t _x31 _x41 _x26 _x29
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h0)
  have h2 : ¬ p true 0 4 := fun t => c8161 h t _x31 _x29 _x26 _x41
  have h3 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h2)
  have h4 : ¬ p true 4 5 := fun t => c8316 h t _x2 _x31 _x41 _x26 _x29
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h4)
  have h6 : ¬ p true 0 6 := fun t => c8339 h t _x2 _x31 _x41 _x26 _x29
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h6)
  have h8 : p false 2 6 := Classical.byContradiction (fun t => c8348 h t _x2 _x31 _x41 _x26 _x29)
  have h9 : p true 0 3 := Classical.byContradiction (fun t => c8350 h t _x2 _x31 _x41 _x26 _x29)
  have h10 : ¬ p false 1 6 := fun t => c8351 h t _x2 _x31 _x41 _x26 _x29
  have h11 : p true 1 6 := Classical.byContradiction (fun t => c11 h h10 t)
  have h12 : ¬ p true 3 4 := fun t => c569 h _x26 h9 t _x41 h11 _x31
  have h13 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h12)
  have h14 : ¬ p false 3 6 := fun t => c650 h h7 _x2 h1 h5 h13 t
  have h15 : ¬ p false 0 3 := fun t => c686 h h7 t h13 h5 h1 h8
  have h16 : ¬ p false 3 5 := fun t => c718 h h7 h3 h13 t h1 h8
  have h17 : p true 3 6 := Classical.byContradiction (fun t => c18 h h14 t)
  have h18 : ¬ p true 1 4 := fun t => c583 h _x26 h9 h17 _x41 t _x31
  have h19 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h18)
  have h20 : ¬ p false 0 1 := fun t => c398 h h7 t h19 h5 h1 h8
  have h21 : ¬ p false 1 5 := fun t => c470 h h7 h3 h19 t h1 h8
  have h22 : p true 0 1 := Classical.byContradiction (fun t => c1 h h20 t)
  have h23 : ¬ p false 5 6 := fun t => c8352 h t h21 h20 h19 h16 h15 h14 h13 h10 h7 h1 h3
  have h24 : p true 5 6 := Classical.byContradiction (fun t => c21 h h23 t)
  have h25 : ¬ p true 1 2 := fun t => c8353 h t _x2 _x31 _x41 _x26 _x29
  have h26 : p true 0 2 := Classical.byContradiction (fun t => c8354 h t h25 h17 h11 h9 h4 h0 h2 _x31 _x41 _x26)
  have h27 : ¬ p true 2 6 := fun t => c343 h _x26 h26 t h17 _x29 _x31
  have h28 : ¬ p true 2 3 := fun t => c297 h h26 h22 _x31 h24 h17 t
  exact c1491 h h25 h28 h0 h27 h2 h18 h12 h4
theorem c8356 (_x32 : p true 1 6) (_x39 : p true 3 6) (_x40 : ¬ p true 4 5) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 0 2 := fun t => c8355 h t _x31 _x41 _x26 _x29
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c2 h h0 t)
  have h2 : ¬ p true 2 6 := fun t => c343 h _x26 h1 t _x39 _x29 _x31
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h2)
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h5 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h6 : ¬ p true 2 5 := fun t => c8291 h t _x31 _x41 _x26 _x29
  have h7 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h6)
  have h8 : ¬ p true 0 4 := fun t => c8161 h t _x31 _x29 _x26 _x41
  have h9 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h8)
  have h10 : ¬ p true 3 4 := fun t => c569 h _x26 _x24 t _x41 _x32 _x31
  have h11 : ¬ p true 2 3 := fun t => c329 h _x26 h1 t _x39 _x32 _x31
  have h12 : ¬ p true 2 4 := fun t => c449 h _x26 h1 t _x41 _x32 _x31
  have h13 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h10)
  have h14 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h11)
  have h15 : p true 1 2 := Classical.byContradiction (fun t => c1491 h t h11 h6 h2 h8 _x30 h10 _x40)
  have h16 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h12)
  have h17 : ¬ p true 3 5 := fun t => c5786 h _x39 h14 _x29 h1 t
  have h18 : ¬ p true 5 6 := fun t => c317 h _x24 h1 h15 _x31 t _x39
  have h19 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h17)
  have h20 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h18)
  have h21 : ¬ p false 1 2 := fun t => c786 h h5 t h3 h20 h19 h13
  have h22 : ¬ p false 0 6 := fun t => c718 h t h9 h13 h19 h7 h3
  have h23 : ¬ p false 1 3 := fun t => c816 h h5 t h19 h20 h3 h16
  have h24 : ¬ p false 1 6 := fun t => c844 h t h5 h4 h19 h14 h3
  have h25 : ¬ p false 0 3 := fun t => c680 h h9 t h14 h3 h20 h4
  have h26 : ¬ p false 1 5 := fun t => c836 h t h5 h13 h14 h3 h20
  have h27 : ¬ p false 0 5 := fun t => c716 h t h9 h13 h14 h3 h20
  exact c874 h h0 h25 h27 h22 h21 h23 h26 h24
theorem c8357 (_x28 : p true 1 2) (_x34 : ¬ p true 2 4) (_x32 : ¬ p true 1 6) (_x39 : p true 3 6) (_x40 : ¬ p true 4 5) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x23 : p true 0 2) (_x25 : ¬ p true 0 4) (_x31 : p true 1 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h1 : ¬ p true 2 6 := fun t => c343 h _x26 _x23 t _x39 _x29 _x31
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h1)
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h4 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h5 : ¬ p true 3 5 := fun t => c5299 h _x32 _x34 _x40 _x31 _x24 _x25 h1 _x30 _x28 _x29 _x23 t
  have h6 : ¬ p true 5 6 := fun t => c317 h _x24 _x23 _x28 _x31 t _x39
  have h7 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h5)
  have h8 : p true 0 6 := Classical.byContradiction (fun t => c1855 h _x25 _x30 _x34 _x40 t _x32 h1 h6)
  have h9 : ¬ p false 2 3 := fun t => c844 h h0 h4 h3 h7 t h2
  have h10 : ¬ p true 2 3 := fun t => c371 h h8 _x26 _x31 _x28 t _x39
  exact c12 h h9 h10
theorem c8358 (_x39 : p true 3 6) (_x40 : ¬ p true 4 5) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h2 : ¬ p false 0 2 := fun t => c8355 h t _x31 _x41 _x26 _x29
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c2 h h2 t)
  have h4 : ¬ p true 2 5 := fun t => c8291 h t _x31 _x41 _x26 _x29
  have h5 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h4)
  have h6 : ¬ p true 0 4 := fun t => c8161 h t _x31 _x29 _x26 _x41
  have h7 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h6)
  have h8 : ¬ p true 2 6 := fun t => c343 h _x26 h3 t _x39 _x29 _x31
  have h9 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h8)
  have h10 : ¬ p true 1 6 := fun t => c8356 h t _x39 _x40 _x24 _x30 _x31 _x41 _x26 _x29
  have h11 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h10)
  have h12 : ¬ p false 0 1 := fun t => c420 h h7 t h11 h9 h5 h0
  have h13 : p true 0 1 := Classical.byContradiction (fun t => c1 h h12 t)
  have h14 : ¬ p true 2 4 := fun t => c165 h h3 h13 _x29 _x39 _x41 t
  have h15 : ¬ p true 1 2 := fun t => c8357 h t h14 h10 _x39 _x40 _x24 _x30 h3 h6 _x31 _x26 _x29
  have h16 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h15)
  have h17 : ¬ p false 0 6 := fun t => c484 h t h7 h0 h5 h16 h11
  have h18 : p true 0 6 := Classical.byContradiction (fun t => c6 h h17 t)
  have h19 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t h17 _x29)
  have h20 : ¬ p true 3 4 := fun t => c611 h h18 _x26 _x31 _x29 t _x41
  have h21 : ¬ p false 3 4 := fun t => c838 h h11 h1 t h19 h5 h9
  exact c16 h h21 h20
theorem c8359 (_x7 : p false 1 2) (_x11 : p false 1 6) (_x18 : p false 3 6) (_x19 : p false 4 5) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 2 5 := fun t => c8291 h t _x31 _x41 _x26 _x29
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h0)
  have h2 : ¬ p true 0 4 := fun t => c8161 h t _x31 _x29 _x26 _x41
  have h3 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h2)
  have h4 : ¬ p false 0 6 := fun t => c484 h t h3 _x19 h1 _x7 _x11
  have h5 : ¬ p false 3 4 := fun t => c770 h _x11 _x7 h1 _x19 t _x18
  have h6 : p true 0 6 := Classical.byContradiction (fun t => c6 h h4 t)
  have h7 : p true 3 4 := Classical.byContradiction (fun t => c16 h h5 t)
  exact c611 h h6 _x26 _x31 _x29 h7 _x41
theorem c8360 (_x27 : p true 0 6) (_x32 : ¬ p true 1 6) (_x40 : ¬ p true 4 5) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h1 : ¬ p true 3 6 := fun t => c8358 h t _x40 _x24 _x30 _x31 _x41 _x26 _x29
  have h2 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h1)
  have h3 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h4 : ¬ p false 1 2 := fun t => c8359 h t h3 h2 h0 _x31 _x41 _x26 _x29
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h h4 t)
  have h6 : ¬ p true 2 5 := fun t => c8291 h t _x31 _x41 _x26 _x29
  have h7 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h6)
  have h8 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h9 : ¬ p false 2 3 := fun t => c842 h h3 h8 h0 h7 t h2
  have h10 : p true 2 3 := Classical.byContradiction (fun t => c12 h h9 t)
  have h11 : ¬ p true 3 4 := fun t => c611 h _x27 _x26 _x31 _x29 t _x41
  have h12 : ¬ p true 5 6 := fun t => c355 h _x27 _x24 h10 h5 _x31 t
  have h13 : ¬ p true 2 6 := fun t => c373 h _x27 _x26 _x31 _x29 h10 t
  have h14 : ¬ p true 2 4 := fun t => c491 h _x27 _x26 _x31 h5 t _x41
  exact c1837 h _x30 h14 h11 _x40 _x32 h13 h1 h12
theorem c8361 (_x37 : ¬ p true 3 4) (_x27 : ¬ p true 0 6) (_x32 : ¬ p true 1 6) (_x39 : ¬ p true 3 6) (_x40 : ¬ p true 4 5) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x23 : p true 0 2) (_x25 : ¬ p true 0 4) (_x31 : p true 1 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 5 6 := Classical.byContradiction (fun t => c1849 h _x25 _x30 _x37 _x40 _x27 _x32 _x39 t)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c5202 h _x39 _x25 _x32 _x24 t _x31 _x27 _x37 _x30 _x29 _x23)
  exact c345 h _x24 _x23 h1 h0 _x31 _x29
theorem c8362 (_x32 : ¬ p true 1 6) (_x40 : ¬ p true 4 5) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 3 6 := fun t => c8358 h t _x40 _x24 _x30 _x31 _x41 _x26 _x29
  have h1 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h0)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h3 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h4 : ¬ p false 0 2 := fun t => c8355 h t _x31 _x41 _x26 _x29
  have h5 : p true 0 2 := Classical.byContradiction (fun t => c2 h h4 t)
  have h6 : ¬ p true 2 5 := fun t => c8291 h t _x31 _x41 _x26 _x29
  have h7 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h6)
  have h8 : ¬ p true 0 4 := fun t => c8161 h t _x31 _x29 _x26 _x41
  have h9 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h10 : ¬ p false 2 3 := fun t => c842 h h9 h3 h2 h7 t h1
  have h11 : p true 2 3 := Classical.byContradiction (fun t => c12 h h10 t)
  have h12 : ¬ p true 0 6 := fun t => c8360 h t _x32 _x40 _x24 _x30 _x31 _x41 _x26 _x29
  have h13 : p true 3 4 := Classical.byContradiction (fun t => c8361 h t h12 _x32 h0 _x40 _x24 _x30 h5 h8 _x31 _x29)
  have h14 : ¬ p true 2 4 := fun t => c95 h _x26 h5 t h13 _x29 _x31
  have h15 : ¬ p true 5 6 := fun t => c625 h _x26 h5 h11 h13 _x41 t
  exact c1854 h h8 _x30 h14 _x40 h12 _x32 h0 h15
theorem c8363 (_x27 : ¬ p true 0 6) (_x34 : ¬ p true 2 4) (_x37 : ¬ p true 3 4) (_x32 : p true 1 6) (_x39 : ¬ p true 3 6) (_x40 : ¬ p true 4 5) (_x24 : p true 0 3) (_x23 : p true 0 2) (_x14 : p false 2 5) (_x25 : ¬ p true 0 4) (_x31 : p true 1 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h4 : ¬ p false 2 3 := fun t => c722 h h3 h2 h1 _x14 t h0
  have h5 : p true 2 3 := Classical.byContradiction (fun t => c12 h h4 t)
  have h6 : ¬ p true 2 6 := fun t => c361 h _x26 _x24 h5 t _x32 _x31
  have h7 : ¬ p true 5 6 := fun t => c325 h _x26 _x23 h5 _x29 _x32 t
  exact c1843 h _x25 _x34 _x37 _x40 _x27 h6 _x39 h7
theorem c8364 (_x42 : ¬ p true 5 6) (_x27 : p true 0 6) (_x34 : ¬ p true 2 4) (_x37 : ¬ p true 3 4) (_x18 : p false 3 6) (_x40 : ¬ p true 4 5) (_x30 : ¬ p true 1 4) (_x2 : ¬ p false 0 2) (_x35 : ¬ p true 2 5) (_x25 : ¬ p true 0 4) (_x31 : p true 1 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h3 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h4 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h5 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h6 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h7 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h8 : ¬ p false 1 2 := fun t => c774 h h3 t h5 h7 _x18 h1
  have h9 : ¬ p false 1 3 := fun t => c824 h h3 t _x18 h7 h5 h0
  have h10 : p true 1 2 := Classical.byContradiction (fun t => c7 h h8 t)
  have h11 : ¬ p true 3 5 := fun t => c6045 h _x31 _x30 _x34 _x40 h10 _x26 h4 t _x27 _x29
  have h12 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h11)
  have h13 : ¬ p true 2 6 := fun t => c6828 h _x34 _x37 _x26 _x35 _x25 t h11 _x30 h4 _x42 _x27 _x29
  have h14 : ¬ p false 1 6 := fun t => c830 h t h3 h0 h5 h12 _x18
  have h15 : ¬ p false 0 6 := fun t => c710 h t h6 h0 h5 h12 _x18
  have h16 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h13)
  have h17 : p false 1 5 := Classical.byContradiction (fun t => c8138 h h15 h0 _x2 h9 t h2 h5 h8 h12 h14 h16 _x18)
  exact c840 h h17 h3 h1 _x18 h16 h5
theorem c8365 (_x40 : ¬ p true 4 5) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h1 : ¬ p false 0 2 := fun t => c8355 h t _x31 _x41 _x26 _x29
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h h1 t)
  have h3 : ¬ p true 2 5 := fun t => c8291 h t _x31 _x41 _x26 _x29
  have h4 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h3)
  have h5 : ¬ p true 0 4 := fun t => c8161 h t _x31 _x29 _x26 _x41
  have h6 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h5)
  have h7 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h8 : ¬ p true 3 6 := fun t => c8358 h t _x40 _x24 _x30 _x31 _x41 _x26 _x29
  have h9 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h8)
  have h10 : p true 1 6 := Classical.byContradiction (fun t => c8362 h t _x40 _x24 _x30 _x31 _x41 _x26 _x29)
  have h11 : ¬ p true 3 4 := fun t => c569 h _x26 _x24 t _x41 h10 _x31
  have h12 : ¬ p true 2 4 := fun t => c449 h _x26 h2 t _x41 h10 _x31
  have h13 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h11)
  have h14 : p true 0 6 := Classical.byContradiction (fun t => c8363 h t h12 h11 h10 h8 _x40 _x24 h2 h4 h5 _x31 _x26 _x29)
  have h15 : p true 5 6 := Classical.byContradiction (fun t => c8364 h t h14 h12 h11 h9 _x40 _x30 h1 h3 h5 _x31 _x26 _x29)
  have h16 : ¬ p true 2 6 := fun t => c345 h _x24 h2 t h15 _x31 _x29
  have h17 : ¬ p true 2 3 := fun t => c323 h h14 h2 t _x29 _x31 h15
  have h18 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h16)
  have h19 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h17)
  have h20 : ¬ p false 0 5 := fun t => c720 h t h6 h13 h9 h18 h4
  have h21 : ¬ p false 0 3 := fun t => c700 h h6 t h9 h18 h4 h7
  have h22 : ¬ p false 1 3 := fun t => c820 h h0 t h9 h18 h4 h7
  have h23 : ¬ p false 1 5 := fun t => c840 h t h0 h13 h9 h18 h4
  have h24 : ¬ p true 3 5 := fun t => c5792 h h19 _x29 t h2
  have h25 : ¬ p false 1 6 := fun t => c842 h t h0 h7 h4 h19 h9
  have h26 : ¬ p false 0 6 := fun t => c722 h t h6 h7 h4 h19 h9
  have h27 : p false 1 2 := Classical.byContradiction (fun t => c874 h h1 h21 h20 h26 t h22 h23 h25)
  have h28 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h24)
  exact c780 h h0 h27 h18 h9 h28 h7
theorem c8366 (_x39 : ¬ p true 3 6) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c8365 h t _x24 _x30 _x31 _x41 _x26 _x29)
  have h1 : ¬ p true 0 6 := fun t => c555 h t _x24 _x29 _x31 h0 _x41
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h1)
  have h3 : ¬ p true 1 6 := fun t => c559 h _x26 _x24 _x29 t _x41 h0
  have h4 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h3)
  have h5 : ¬ p false 0 2 := fun t => c8355 h t _x31 _x41 _x26 _x29
  have h6 : p true 0 2 := Classical.byContradiction (fun t => c2 h h5 t)
  have h7 : ¬ p true 2 4 := fun t => c97 h _x24 h6 t h0 _x31 _x29
  have h8 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h7)
  have h9 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h10 : ¬ p true 2 5 := fun t => c8291 h t _x31 _x41 _x26 _x29
  have h11 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h10)
  have h12 : ¬ p true 0 4 := fun t => c8161 h t _x31 _x29 _x26 _x41
  have h13 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h12)
  have h14 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h15 : ¬ p false 3 5 := fun t => c830 h h4 h9 h8 h11 t h14
  have h16 : p true 3 5 := Classical.byContradiction (fun t => c17 h h15 t)
  have h17 : ¬ p true 2 6 := fun t => c665 h _x24 h6 t _x41 h0 h16
  have h18 : ¬ p true 1 2 := fun t => c8256 h h6 _x30 _x24 h16 h3 h7 _x39 h17 t h12 _x31 _x41 _x29
  have h19 : ¬ p false 2 3 := fun t => c5673 h h14 _x30 t _x29 h6 h16
  have h20 : p true 3 4 := Classical.byContradiction (fun t => c5202 h _x39 h12 h3 _x24 h17 _x31 h1 t _x30 _x29 h6)
  have h21 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h18)
  have h22 : p true 2 3 := Classical.byContradiction (fun t => c12 h h19 t)
  have h23 : ¬ p true 5 6 := fun t => c625 h _x26 h6 h22 h20 _x41 t
  have h24 : ¬ p false 5 6 := fun t => c466 h h2 h13 h9 h21 h11 t
  exact c21 h h24 h23
theorem c8367 (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h1 : ¬ p false 0 2 := fun t => c8355 h t _x31 _x41 _x26 _x29
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h h1 t)
  have h3 : ¬ p true 2 5 := fun t => c8291 h t _x31 _x41 _x26 _x29
  have h4 : ¬ p true 0 4 := fun t => c8161 h t _x31 _x29 _x26 _x41
  have h5 : p true 4 5 := Classical.byContradiction (fun t => c8365 h t _x24 _x30 _x31 _x41 _x26 _x29)
  have h6 : ¬ p true 2 4 := fun t => c97 h _x24 h2 t h5 _x31 _x29
  have h7 : ¬ p true 0 6 := fun t => c555 h t _x24 _x29 _x31 h5 _x41
  have h8 : p true 3 6 := Classical.byContradiction (fun t => c8366 h t _x24 _x30 _x31 _x41 _x26 _x29)
  have h9 : ¬ p true 0 1 := fun t => c511 h _x26 t _x29 h8 _x41 h5
  have h10 : ¬ p true 2 6 := fun t => c343 h _x26 h2 t h8 _x29 _x31
  have h11 : ¬ p true 2 3 := fun t => c631 h _x26 h2 t h8 _x41 h5
  exact c2224 h h3 h11 h9 h4 h6 h7 _x29 h0 h10 h5 _x41
theorem c8368 (_x39 : p true 3 6) (_x40 : p true 4 5) (_x30 : ¬ p true 1 4) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 3 := fun t => c8367 h t _x30 _x31 _x41 _x26 _x29
  have h1 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h0)
  have h2 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h3 : ¬ p false 0 2 := fun t => c8355 h t _x31 _x41 _x26 _x29
  have h4 : p true 0 2 := Classical.byContradiction (fun t => c2 h h3 t)
  have h5 : ¬ p true 2 5 := fun t => c8291 h t _x31 _x41 _x26 _x29
  have h6 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h5)
  have h7 : ¬ p true 0 4 := fun t => c8161 h t _x31 _x29 _x26 _x41
  have h8 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h7)
  have h9 : ¬ p true 2 3 := fun t => c631 h _x26 h4 t _x39 _x41 _x40
  have h10 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h9)
  have h11 : ¬ p true 3 5 := fun t => c5786 h _x39 h10 _x29 h4 t
  have h12 : ¬ p false 1 6 := fun t => c5702 h _x31 _x41 _x26 t _x39 h2 h1 h10 _x29 h4
  have h13 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h11)
  have h14 : p true 1 6 := Classical.byContradiction (fun t => c11 h h12 t)
  have h15 : ¬ p false 1 2 := fun t => c128 h h8 h1 h13 h6 t h2
  have h16 : ¬ p true 1 2 := fun t => c439 h _x26 h4 t h14 _x41 _x40
  exact c7 h h15 h16
theorem c8369 (_x12 : p false 2 3) (_x40 : p true 4 5) (_x30 : ¬ p true 1 4) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 3 6 := fun t => c8368 h t _x40 _x30 _x31 _x41 _x26 _x29
  have h1 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h0)
  have h2 : ¬ p true 0 3 := fun t => c8367 h t _x30 _x31 _x41 _x26 _x29
  have h3 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h2)
  have h4 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h5 : ¬ p false 0 2 := fun t => c8355 h t _x31 _x41 _x26 _x29
  have h6 : p true 0 2 := Classical.byContradiction (fun t => c2 h h5 t)
  have h7 : ¬ p true 2 5 := fun t => c8291 h t _x31 _x41 _x26 _x29
  have h8 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h7)
  have h9 : ¬ p true 0 4 := fun t => c8161 h t _x31 _x29 _x26 _x41
  have h10 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h9)
  have h11 : ¬ p true 3 5 := fun t => c5792 h _x12 _x29 t h6
  have h12 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h11)
  have h13 : ¬ p false 1 2 := fun t => c128 h h10 h3 h12 h8 t h4
  have h14 : p true 1 2 := Classical.byContradiction (fun t => c7 h h13 t)
  have h15 : ¬ p true 3 4 := fun t => c71 h _x26 h6 h14 _x29 t _x40
  have h16 : ¬ p true 0 6 := fun t => c435 h t h6 h14 _x31 _x40 _x41
  have h17 : ¬ p true 1 6 := fun t => c439 h _x26 h6 h14 t _x41 _x40
  have h18 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h15)
  have h19 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h16)
  have h20 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h17)
  have h21 : ¬ p false 4 5 := fun t => c574 h h19 h3 h12 t h4 h20
  have h22 : ¬ p false 2 6 := fun t => c718 h h19 h10 h18 h12 h8 t
  exact c8290 h h5 h12 _x12 h18 h22 h1 h21 h14 h10 _x31 _x41 _x26
theorem c8370 (_x40 : p true 4 5) (_x30 : ¬ p true 1 4) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 3 := fun t => c8367 h t _x30 _x31 _x41 _x26 _x29
  have h1 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h0)
  have h2 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h3 : ¬ p false 0 2 := fun t => c8355 h t _x31 _x41 _x26 _x29
  have h4 : p true 0 2 := Classical.byContradiction (fun t => c2 h h3 t)
  have h5 : ¬ p true 2 5 := fun t => c8291 h t _x31 _x41 _x26 _x29
  have h6 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h5)
  have h7 : ¬ p true 0 4 := fun t => c8161 h t _x31 _x29 _x26 _x41
  have h8 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h7)
  have h9 : ¬ p true 3 6 := fun t => c8368 h t _x40 _x30 _x31 _x41 _x26 _x29
  have h10 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h9)
  have h11 : ¬ p false 2 3 := fun t => c8369 h t _x40 _x30 _x31 _x41 _x26 _x29
  have h12 : p true 2 3 := Classical.byContradiction (fun t => c12 h h11 t)
  have h13 : ¬ p true 2 6 := fun t => c799 h _x31 _x29 h12 t _x41 _x40
  have h14 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h13)
  have h15 : ¬ p false 1 2 := fun t => c248 h h8 h1 h10 h14 t h2
  have h16 : p true 1 2 := Classical.byContradiction (fun t => c7 h h15 t)
  have h17 : ¬ p true 3 4 := fun t => c71 h _x26 h4 h16 _x29 t _x40
  have h18 : ¬ p true 0 6 := fun t => c435 h t h4 h16 _x31 _x40 _x41
  have h19 : ¬ p true 1 6 := fun t => c439 h _x26 h4 h16 t _x41 _x40
  have h20 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h17)
  have h21 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h18)
  have h22 : p true 2 4 := Classical.byContradiction (fun t => c1861 h h7 _x30 t h17 h18 h19 h13 h9)
  have h23 : ¬ p false 0 5 := fun t => c720 h t h8 h20 h10 h14 h6
  have h24 : ¬ p false 1 5 := fun t => c840 h t h2 h20 h10 h14 h6
  have h25 : ¬ p false 3 5 := fun t => c718 h h21 h8 h20 t h6 h14
  have h26 : ¬ p true 5 6 := fun t => c793 h _x31 _x29 h12 h22 _x41 t
  exact c6050 h _x40 h9 h24 h13 h19 h26 h15 h7 h10 h23 h20 h4 h25 _x29
theorem c8371 (_x37 : ¬ p true 3 4) (_x27 : ¬ p true 0 6) (_x17 : ¬ p false 3 5) (_x7 : ¬ p false 1 2) (_x32 : ¬ p true 1 6) (_x33 : p true 2 3) (_x30 : ¬ p true 1 4) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 0 2 := fun t => c8355 h t _x31 _x41 _x26 _x29
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c2 h h0 t)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : ¬ p false 2 3 := fun t => c5707 h _x30 t _x29 h1 h2
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h5 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h6 : ¬ p true 4 5 := fun t => c8370 h t _x30 _x31 _x41 _x26 _x29
  have h7 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h6)
  have h8 : ¬ p true 0 3 := fun t => c8367 h t _x30 _x31 _x41 _x26 _x29
  have h9 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h8)
  have h10 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h11 : ¬ p true 2 5 := fun t => c8291 h t _x31 _x41 _x26 _x29
  have h12 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h11)
  have h13 : ¬ p true 0 4 := fun t => c8161 h t _x31 _x29 _x26 _x41
  have h14 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h13)
  have h15 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h16 : ¬ p false 2 6 := fun t => c686 h h4 h9 h15 h7 h12 t
  have h17 : ¬ p false 1 5 := fun t => c566 h h4 h9 h15 h7 t h5
  have h18 : p true 2 6 := Classical.byContradiction (fun t => c15 h h16 t)
  have h19 : ¬ p true 3 6 := fun t => c343 h _x26 h1 h18 t _x29 _x31
  have h20 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h19)
  have h21 : p true 5 6 := Classical.byContradiction (fun t => c1849 h h13 _x30 _x37 h6 _x27 _x32 h19 t)
  have h22 : ¬ p false 0 5 := fun t => c578 h t h9 h20 h5 h10 h7
  have h23 : ¬ p true 2 4 := fun t => c793 h _x31 _x29 _x33 t _x41 h21
  have h24 : p false 5 6 := Classical.byContradiction (fun t => c1530 h h0 _x7 h3 h16 h22 h17 _x17 t)
  have h25 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h23)
  exact c704 h h14 h9 h20 h24 h12 h25
theorem c8372 (_x27 : ¬ p true 0 6) (_x17 : ¬ p false 3 5) (_x7 : ¬ p false 1 2) (_x32 : ¬ p true 1 6) (_x33 : p true 2 3) (_x30 : ¬ p true 1 4) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : ¬ p true 4 5 := fun t => c8370 h t _x30 _x31 _x41 _x26 _x29
  have h2 : ¬ p false 0 2 := fun t => c8355 h t _x31 _x41 _x26 _x29
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c2 h h2 t)
  have h4 : ¬ p true 0 4 := fun t => c8161 h t _x31 _x29 _x26 _x41
  have h5 : p true 3 4 := Classical.byContradiction (fun t => c8371 h t _x27 _x17 _x7 _x32 _x33 _x30 _x31 _x41 _x26 _x29)
  have h6 : ¬ p true 2 4 := fun t => c95 h _x26 h3 t h5 _x29 _x31
  have h7 : ¬ p true 5 6 := fun t => c625 h _x26 h3 _x33 h5 _x41 t
  have h8 : ¬ p true 2 6 := fun t => c663 h _x26 h3 t _x41 h5 h0
  exact c1855 h h4 _x30 h6 h1 _x27 _x32 h8 h7
theorem c8373 (_x17 : ¬ p false 3 5) (_x7 : ¬ p false 1 2) (_x32 : ¬ p true 1 6) (_x33 : p true 2 3) (_x30 : ¬ p true 1 4) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : ¬ p true 4 5 := fun t => c8370 h t _x30 _x31 _x41 _x26 _x29
  have h2 : ¬ p false 0 2 := fun t => c8355 h t _x31 _x41 _x26 _x29
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c2 h h2 t)
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h5 : p true 0 6 := Classical.byContradiction (fun t => c8372 h t _x17 _x7 _x32 _x33 _x30 _x31 _x41 _x26 _x29)
  have h6 : ¬ p true 2 4 := fun t => c491 h h5 _x26 _x31 h0 t _x41
  exact c6045 h _x31 _x30 h6 h1 h0 _x26 h3 h4 h5 _x29
theorem c8374 (_x17 : p false 3 5) (_x11 : p false 1 6) (_x33 : p true 2 3) (_x19 : p false 4 5) (_x3 : p false 0 3) (_x9 : p false 1 4) (_x23 : p true 0 2) (_x4 : p false 0 4) (_x31 : p true 1 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 0 6 := fun t => c574 h t _x3 _x17 _x19 _x9 _x11
  have h1 : ¬ p false 5 6 := fun t => c576 h _x4 _x3 _x17 t _x11 _x9
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c6 h h0 t)
  have h3 : p true 5 6 := Classical.byContradiction (fun t => c21 h h1 t)
  exact c323 h h2 _x23 _x33 _x29 _x31 h3
theorem c8375 (_x32 : ¬ p true 1 6) (_x33 : p true 2 3) (_x30 : ¬ p true 1 4) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 4 5 := fun t => c8370 h t _x30 _x31 _x41 _x26 _x29
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h0)
  have h2 : ¬ p true 0 3 := fun t => c8367 h t _x30 _x31 _x41 _x26 _x29
  have h3 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h2)
  have h4 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h5 : ¬ p false 0 2 := fun t => c8355 h t _x31 _x41 _x26 _x29
  have h6 : p true 0 2 := Classical.byContradiction (fun t => c2 h h5 t)
  have h7 : ¬ p true 2 5 := fun t => c8291 h t _x31 _x41 _x26 _x29
  have h8 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h7)
  have h9 : ¬ p true 0 4 := fun t => c8161 h t _x31 _x29 _x26 _x41
  have h10 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h9)
  have h11 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h12 : ¬ p false 3 5 := fun t => c8374 h t h11 _x33 h1 h3 h4 h6 h10 _x31 _x29
  have h13 : p false 0 6 := Classical.byContradiction (fun t => c6727 h h12 t _x29)
  have h14 : p false 1 2 := Classical.byContradiction (fun t => c8373 h h12 t _x32 _x33 _x30 _x31 _x41 _x26 _x29)
  exact c484 h h13 h10 h1 h8 h14 h11
theorem c8376 (_x33 : p true 2 3) (_x30 : ¬ p true 1 4) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 3 := fun t => c8367 h t _x30 _x31 _x41 _x26 _x29
  have h1 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h0)
  have h2 : ¬ p false 0 2 := fun t => c8355 h t _x31 _x41 _x26 _x29
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c2 h h2 t)
  have h4 : ¬ p true 2 5 := fun t => c8291 h t _x31 _x41 _x26 _x29
  have h5 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h4)
  have h6 : ¬ p true 0 4 := fun t => c8161 h t _x31 _x29 _x26 _x41
  have h7 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h6)
  have h8 : p true 1 6 := Classical.byContradiction (fun t => c8375 h t _x33 _x30 _x31 _x41 _x26 _x29)
  have h9 : ¬ p true 3 6 := fun t => c329 h _x26 h3 _x33 t h8 _x31
  have h10 : ¬ p true 2 4 := fun t => c449 h _x26 h3 t _x41 h8 _x31
  have h11 : ¬ p true 5 6 := fun t => c325 h _x26 h3 _x33 _x29 h8 t
  have h12 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h9)
  have h13 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h10)
  have h14 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h11)
  exact c704 h h7 h1 h12 h14 h5 h13
theorem c8377 (_x39 : p true 3 6) (_x28 : p true 1 2) (_x12 : p false 2 3) (_x19 : p false 4 5) (_x3 : p false 0 3) (_x23 : p true 0 2) (_x4 : p false 0 4) (_x31 : p true 1 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 2 6 := fun t => c343 h _x26 _x23 t _x39 _x29 _x31
  have h1 : ¬ p true 5 6 := fun t => c313 h _x26 _x23 _x28 _x29 _x39 t
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h0)
  have h3 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h1)
  exact c680 h _x4 _x3 _x12 h2 h3 _x19
theorem c8378 (_x30 : ¬ p true 1 4) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 0 2 := fun t => c8355 h t _x31 _x41 _x26 _x29
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c2 h h0 t)
  have h2 : ¬ p true 2 5 := fun t => c8291 h t _x31 _x41 _x26 _x29
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h2)
  have h4 : ¬ p true 0 4 := fun t => c8161 h t _x31 _x29 _x26 _x41
  have h5 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h4)
  have h6 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h7 : ¬ p true 0 3 := fun t => c8367 h t _x30 _x31 _x41 _x26 _x29
  have h8 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h7)
  have h9 : ¬ p true 4 5 := fun t => c8370 h t _x30 _x31 _x41 _x26 _x29
  have h10 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h9)
  have h11 : ¬ p true 2 3 := fun t => c8376 h t _x30 _x31 _x41 _x26 _x29
  have h12 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h11)
  have h13 : ¬ p true 3 5 := fun t => c5792 h h12 _x29 t h1
  have h14 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h13)
  have h15 : ¬ p false 1 2 := fun t => c128 h h5 h8 h14 h3 t h6
  have h16 : p true 1 2 := Classical.byContradiction (fun t => c7 h h15 t)
  have h17 : ¬ p true 3 6 := fun t => c8377 h t h16 h12 h10 h8 h1 h5 _x31 _x26 _x29
  have h18 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h17)
  have h19 : p true 2 4 := Classical.byContradiction (fun t => c1646 h h7 h11 h13 h17 h4 _x30 t h9)
  have h20 : ¬ p false 1 6 := fun t => c842 h t h6 h10 h3 h12 h18
  have h21 : ¬ p true 1 6 := fun t => c449 h _x26 h1 h19 _x41 t _x31
  exact c11 h h20 h21
theorem c8379 (_x34 : p true 2 4) (_x3 : p false 0 3) (_x12 : p false 2 3) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 0 2 := fun t => c8355 h t _x31 _x41 _x26 _x29
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c2 h h0 t)
  have h2 : ¬ p true 3 5 := fun t => c5792 h _x12 _x29 t h1
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h2)
  have h4 : p true 1 4 := Classical.byContradiction (fun t => c8378 h t _x31 _x41 _x26 _x29)
  have h5 : ¬ p true 2 6 := fun t => c463 h _x26 h1 t _x41 h4 _x31
  have h6 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h5)
  have h7 : ¬ p true 2 5 := fun t => c8291 h t _x31 _x41 _x26 _x29
  have h8 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h7)
  have h9 : ¬ p true 0 4 := fun t => c8161 h t _x31 _x29 _x26 _x41
  have h10 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h9)
  have h11 : ¬ p true 3 4 := fun t => c95 h _x26 h1 _x34 t _x29 _x31
  have h12 : ¬ p true 1 6 := fun t => c449 h _x26 h1 _x34 _x41 t _x31
  have h13 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h11)
  have h14 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h12)
  have h15 : ¬ p false 0 6 := fun t => c718 h t h10 h13 h3 h8 h6
  have h16 : ¬ p false 1 4 := fun t => c240 h h10 _x3 _x12 h6 h14 t
  have h17 : p true 0 6 := Classical.byContradiction (fun t => c6 h h15 t)
  have h18 : ¬ p true 1 2 := fun t => c491 h h17 _x26 _x31 t _x34 _x41
  have h19 : ¬ p true 3 6 := fun t => c211 h h17 h1 _x34 h4 _x29 t
  have h20 : ¬ p true 5 6 := fun t => c443 h h17 h1 _x34 h4 _x31 t
  have h21 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h18)
  have h22 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h19)
  have h23 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h20)
  have h24 : ¬ p false 4 5 := fun t => c770 h h14 h21 h8 t h13 h22
  exact c8081 h h23 h21 h1 h8 h24 h6 h14 h13 h22 _x31 h16 _x29 h3
theorem c8380 (_x37 : p true 3 4) (_x42 : p true 5 6) (_x33 : ¬ p true 2 3) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c8378 h t _x31 _x41 _x26 _x29)
  have h1 : ¬ p false 0 2 := fun t => c8355 h t _x31 _x41 _x26 _x29
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h h1 t)
  have h3 : ¬ p true 1 2 := fun t => c433 h _x26 h2 t h0 _x41 _x42
  have h4 : ¬ p true 0 3 := fun t => c553 h _x26 t _x29 h0 _x41 _x42
  have h5 : ¬ p true 2 6 := fun t => c463 h _x26 h2 t _x41 h0 _x31
  have h6 : ¬ p true 2 5 := fun t => c8291 h t _x31 _x41 _x26 _x29
  have h7 : ¬ p true 0 4 := fun t => c8161 h t _x31 _x29 _x26 _x41
  have h8 : p true 0 1 := Classical.byContradiction (fun t => c3226 h t h7 h4 _x33 h3 _x31 _x37 h5 _x41 h6 _x29)
  exact c505 h _x26 h8 _x29 _x37 _x41 _x42
theorem c8381 (_x3 : p false 0 3) (_x33 : ¬ p true 2 3) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 0 2 := fun t => c8355 h t _x31 _x41 _x26 _x29
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c2 h h0 t)
  have h2 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h3 : ¬ p true 3 5 := fun t => c5792 h h2 _x29 t h1
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h3)
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c8378 h t _x31 _x41 _x26 _x29)
  have h6 : ¬ p true 2 6 := fun t => c463 h _x26 h1 t _x41 h5 _x31
  have h7 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h6)
  have h8 : ¬ p true 2 5 := fun t => c8291 h t _x31 _x41 _x26 _x29
  have h9 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h8)
  have h10 : ¬ p true 0 4 := fun t => c8161 h t _x31 _x29 _x26 _x41
  have h11 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h10)
  have h12 : ¬ p false 4 6 := fun t => c692 h h11 _x3 h4 h9 h7 t
  have h13 : ¬ p true 2 4 := fun t => c8379 h t _x3 h2 _x31 _x41 _x26 _x29
  have h14 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h13)
  have h15 : ¬ p false 5 6 := fun t => c696 h h11 _x3 h4 t h7 h14
  have h16 : p true 5 6 := Classical.byContradiction (fun t => c21 h h15 t)
  have h17 : ¬ p true 0 3 := fun t => c553 h _x26 t _x29 h5 _x41 h16
  have h18 : ¬ p true 1 2 := fun t => c433 h _x26 h1 t h5 _x41 h16
  have h19 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h18)
  have h20 : ¬ p false 1 4 := fun t => c128 h h11 _x3 h4 h9 h19 t
  have h21 : ¬ p false 1 5 := fun t => c126 h h11 _x3 h4 t h19 h14
  have h22 : ¬ p true 3 4 := fun t => c8380 h t h16 _x33 _x31 _x41 _x26 _x29
  have h23 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h22)
  have h24 : p true 3 6 := Classical.byContradiction (fun t => c1438 h h18 h13 h8 h6 h17 h22 h3 t)
  have h25 : ¬ p false 0 6 := fun t => c718 h t h11 h23 h4 h9 h7
  have h26 : ¬ p false 0 1 := fun t => c30 h h11 t h19 h9 h4 h23
  have h27 : p true 0 6 := Classical.byContradiction (fun t => c6 h h25 t)
  have h28 : ¬ p true 4 5 := fun t => c619 h h27 _x26 t h5 _x29 h24
  have h29 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h28)
  have h30 : ¬ p false 3 6 := fun t => c700 h h11 _x3 t h7 h9 h29
  have h31 : ¬ p false 1 3 := fun t => c108 h h11 _x3 t h19 h9 h29
  exact c1368 h h26 h31 h20 h21 h25 h30 h12 h15
theorem c8382 (_x7 : p false 1 2) (_x19 : p false 4 5) (_x16 : p false 3 4) (_x5 : ¬ p false 0 5) (_x6 : ¬ p false 0 6) (_x13 : p false 2 4) (_x21 : p false 5 6) (_x18 : p false 3 6) (_x3 : ¬ p false 0 3) (_x12 : p false 2 3) (_x4 : p false 0 4) : False := by
  have h0 : ¬ p false 1 6 := fun t => c742 h t _x7 _x12 _x16 _x19 _x21
  have h1 : ¬ p false 1 3 := fun t => c760 h t _x7 _x13 _x19 _x21 _x18
  have h2 : ¬ p false 1 5 := fun t => c756 h t _x7 _x13 _x16 _x18 _x21
  exact c5612 h _x18 _x3 h0 _x5 h1 _x21 _x6 h2 _x4 _x19 _x7 _x12
theorem c8383 (_x8 : ¬ p false 1 3) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) (_x19 : p false 4 5) (_x16 : p false 3 4) (_x5 : ¬ p false 0 5) (_x6 : ¬ p false 0 6) (_x13 : p false 2 4) (_x21 : p false 5 6) (_x18 : p false 3 6) (_x3 : ¬ p false 0 3) (_x17 : p false 3 5) (_x12 : p false 2 3) (_x15 : p false 2 6) (_x2 : ¬ p false 0 2) (_x14 : p false 2 5) : False := by
  have h0 : p false 1 6 := Classical.byContradiction (fun t => c8138 h _x6 _x13 _x2 _x8 _x10 _x19 _x14 _x7 _x17 t _x15 _x18)
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c5085 h _x8 t _x6 _x2 _x5 _x18 _x3 _x13 _x19 _x7 _x12)
  exact c834 h h0 h1 _x16 _x12 _x14 _x21
theorem c8384 (_x8 : p false 1 3) (_x19 : p false 4 5) (_x16 : p false 3 4) (_x6 : ¬ p false 0 6) (_x13 : p false 2 4) (_x21 : p false 5 6) (_x18 : p false 3 6) (_x3 : ¬ p false 0 3) (_x17 : p false 3 5) (_x12 : p false 2 3) (_x15 : p false 2 6) (_x2 : ¬ p false 0 2) (_x14 : p false 2 5) : False := by
  have h0 : ¬ p false 1 6 := fun t => c802 h t _x8 _x16 _x13 _x14 _x21
  have h1 : ¬ p false 1 4 := fun t => c816 h t _x8 _x17 _x21 _x15 _x13
  exact c8062 h _x13 _x2 _x17 _x6 _x15 _x19 _x21 _x3 _x12 h0 _x16 _x18 h1
theorem c8385 (_x13 : p false 2 4) (_x33 : ¬ p true 2 3) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c8378 h t _x31 _x41 _x26 _x29)
  have h1 : ¬ p false 0 3 := fun t => c8381 h t _x33 _x31 _x41 _x26 _x29
  have h2 : p true 0 3 := Classical.byContradiction (fun t => c3 h h1 t)
  have h3 : ¬ p true 5 6 := fun t => c553 h _x26 h2 _x29 h0 _x41 t
  have h4 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h3)
  have h5 : ¬ p true 3 6 := fun t => c583 h _x26 h2 t _x41 h0 _x31
  have h6 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h5)
  have h7 : ¬ p false 0 2 := fun t => c8355 h t _x31 _x41 _x26 _x29
  have h8 : p true 0 2 := Classical.byContradiction (fun t => c2 h h7 t)
  have h9 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h10 : ¬ p true 3 5 := fun t => c5792 h h9 _x29 t h8
  have h11 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h10)
  have h12 : ¬ p true 2 6 := fun t => c463 h _x26 h8 t _x41 h0 _x31
  have h13 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h12)
  have h14 : ¬ p true 2 5 := fun t => c8291 h t _x31 _x41 _x26 _x29
  have h15 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h14)
  have h16 : ¬ p true 0 4 := fun t => c8161 h t _x31 _x29 _x26 _x41
  have h17 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h16)
  have h18 : ¬ p false 0 6 := fun t => c710 h t h17 _x13 h15 h11 h6
  have h19 : ¬ p false 0 5 := fun t => c712 h t h17 _x13 h13 h6 h11
  have h20 : p true 0 6 := Classical.byContradiction (fun t => c6 h h18 t)
  have h21 : ¬ p true 3 4 := fun t => c611 h h20 _x26 _x31 _x29 t _x41
  have h22 : ¬ p true 4 5 := fun t => c555 h h20 h2 _x29 _x31 t _x41
  have h23 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h21)
  have h24 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h22)
  have h25 : ¬ p false 1 2 := fun t => c8382 h t h24 h23 h19 h18 _x13 h4 h6 h1 h9 h17
  have h26 : ¬ p false 1 3 := fun t => c8384 h t h24 h23 h18 _x13 h4 h6 h1 h11 h9 h13 h7 h15
  have h27 : p false 1 4 := Classical.byContradiction (fun t => c5085 h h26 t h18 h7 h19 h6 h1 _x13 h24 h25 h9)
  have h28 : p false 1 5 := Classical.byContradiction (fun t => c8383 h h26 t h25 h24 h23 h19 h18 _x13 h4 h6 h1 h11 h9 h13 h7 h15)
  exact c840 h h28 h27 h23 h6 h13 h15
theorem c8386 (_x33 : ¬ p true 2 3) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 0 2 := fun t => c8355 h t _x31 _x41 _x26 _x29
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c2 h h0 t)
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c8378 h t _x31 _x41 _x26 _x29)
  have h3 : ¬ p true 2 6 := fun t => c463 h _x26 h1 t _x41 h2 _x31
  have h4 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h3)
  have h5 : ¬ p true 2 5 := fun t => c8291 h t _x31 _x41 _x26 _x29
  have h6 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h5)
  have h7 : ¬ p true 0 4 := fun t => c8161 h t _x31 _x29 _x26 _x41
  have h8 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h7)
  have h9 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h10 : ¬ p true 3 5 := fun t => c5792 h h9 _x29 t h1
  have h11 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h10)
  have h12 : ¬ p false 0 3 := fun t => c8381 h t _x33 _x31 _x41 _x26 _x29
  have h13 : p true 0 3 := Classical.byContradiction (fun t => c3 h h12 t)
  have h14 : ¬ p true 3 6 := fun t => c583 h _x26 h13 t _x41 h2 _x31
  have h15 : ¬ p true 5 6 := fun t => c553 h _x26 h13 _x29 h2 _x41 t
  have h16 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h14)
  have h17 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h15)
  have h18 : ¬ p false 2 4 := fun t => c8385 h t _x33 _x31 _x41 _x26 _x29
  have h19 : p true 2 4 := Classical.byContradiction (fun t => c13 h h18 t)
  have h20 : ¬ p true 3 4 := fun t => c95 h _x26 h1 h19 t _x29 _x31
  have h21 : ¬ p true 1 6 := fun t => c449 h _x26 h1 h19 _x41 t _x31
  have h22 : ¬ p true 4 5 := fun t => c97 h h13 h1 h19 t _x31 _x29
  have h23 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h20)
  have h24 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h21)
  have h25 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h22)
  have h26 : ¬ p false 0 6 := fun t => c718 h t h8 h23 h11 h6 h4
  have h27 : ¬ p false 0 5 := fun t => c720 h t h8 h23 h16 h4 h6
  have h28 : ¬ p false 1 4 := fun t => c834 h h24 t h23 h9 h6 h17
  have h29 : ¬ p false 1 2 := fun t => c8359 h t h24 h16 h25 _x31 _x41 _x26 _x29
  have h30 : ¬ p false 1 3 := fun t => c806 h h24 t h23 h25 h6 h4
  have h31 : ¬ p false 1 5 := fun t => c860 h h24 t h25 h23 h9 h4
  exact c876 h h0 h12 h27 h26 h29 h30 h28 h31
theorem c8387 (_x31 : p true 1 5) (_x41 : p true 4 6) (_x29 : p true 1 3) (_x26 : p true 0 5) : False := by
  have h0 : ¬ p true 0 4 := fun t => c8161 h t _x31 _x29 _x26 _x41
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h0)
  have h2 : ¬ p true 2 5 := fun t => c8291 h t _x31 _x41 _x26 _x29
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h2)
  have h4 : ¬ p false 0 2 := fun t => c8355 h t _x31 _x41 _x26 _x29
  have h5 : p true 0 2 := Classical.byContradiction (fun t => c2 h h4 t)
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c8378 h t _x31 _x41 _x26 _x29)
  have h7 : ¬ p true 2 6 := fun t => c463 h _x26 h5 t _x41 h6 _x31
  have h8 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h7)
  have h9 : p true 2 3 := Classical.byContradiction (fun t => c8386 h t _x31 _x41 _x26 _x29)
  have h10 : ¬ p true 3 4 := fun t => c87 h _x26 h5 h9 t h6 _x31
  have h11 : ¬ p true 0 6 := fun t => c203 h t h5 h9 _x29 h6 _x41
  have h12 : ¬ p true 4 5 := fun t => c83 h _x26 h5 h9 _x29 h6 t
  have h13 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h10)
  have h14 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h11)
  have h15 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h12)
  have h16 : ¬ p false 3 5 := fun t => c718 h h14 h1 h13 t h3 h8
  have h17 : ¬ p false 0 3 := fun t => c686 h h14 t h13 h15 h3 h8
  have h18 : p true 3 5 := Classical.byContradiction (fun t => c17 h h16 t)
  have h19 : p true 0 3 := Classical.byContradiction (fun t => c3 h h17 t)
  have h20 : ¬ p true 2 4 := fun t => c93 h h19 h5 t h6 _x31 h18
  have h21 : ¬ p true 3 6 := fun t => c583 h _x26 h19 t _x41 h6 _x31
  have h22 : ¬ p true 5 6 := fun t => c553 h _x26 h19 _x29 h6 _x41 t
  exact c1843 h h0 h20 h10 h12 h11 h7 h21 h22
theorem c8388 (_x15 : p false 2 6) (_x17 : ¬ p false 3 5) (_x14 : p false 2 5) (_x19 : p false 4 5) (_x4 : p false 0 4) (_x10 : p false 1 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h1 : ¬ p false 1 4 := fun t => c470 h h0 _x4 t _x10 _x14 _x15
  have h2 : ¬ p false 1 2 := fun t => c482 h h0 _x4 _x19 _x10 t _x15
  have h3 : ¬ p true 1 2 := fun t => c7932 h t _x29 h1 _x17
  exact c7 h h2 h3
theorem c8389 (_x17 : ¬ p false 3 5) (_x14 : p false 2 5) (_x19 : p false 4 5) (_x3 : ¬ p false 0 3) (_x4 : p false 0 4) (_x16 : p false 3 4) (_x13 : p false 2 4) (_x33 : p true 2 3) (_x10 : p false 1 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h2 : ¬ p false 1 6 := fun t => c478 h h1 _x4 _x13 _x14 _x10 t
  have h3 : p true 1 6 := Classical.byContradiction (fun t => c11 h h2 t)
  have h4 : ¬ p false 2 6 := fun t => c8388 h t _x17 _x14 _x19 _x4 _x10 _x29
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c15 h h4 t)
  have h6 : ¬ p true 0 2 := fun t => c339 h _x26 t h5 h3 _x29 h0
  have h7 : ¬ p true 0 1 := fun t => c299 h _x26 t h3 h5 _x33 h0
  have h8 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h6)
  have h9 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h7)
  have h10 : ¬ p false 1 3 := fun t => c98 h _x4 h8 _x14 _x10 t _x16
  have h11 : ¬ p false 2 3 := fun t => c58 h _x4 h9 _x10 _x14 t _x16
  have h12 : ¬ p false 4 6 := fun t => c406 h h1 h9 _x10 _x14 _x13 t
  have h13 : p false 5 6 := Classical.byContradiction (fun t => c1727 h _x3 h10 h11 _x17 h2 h4 h12 t)
  have h14 : ¬ p false 1 4 := fun t => c442 h h1 h8 _x13 t _x10 h13
  have h15 : ¬ p false 1 2 := fun t => c474 h h1 _x4 _x13 t _x10 h13
  have h16 : ¬ p true 1 2 := fun t => c7932 h t _x29 h14 _x17
  exact c7 h h15 h16
theorem c8390 (_x28 : p true 1 2) (_x32 : p true 1 6) (_x39 : p true 3 6) (_x36 : p true 2 6) (_x24 : p true 0 3) (_x37 : ¬ p true 3 4) (_x34 : ¬ p true 2 4) (_x33 : p true 2 3) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 2 5 := fun t => c353 h _x26 _x24 _x29 _x32 _x36 t
  have h1 : ¬ p true 4 5 := fun t => c679 h _x26 _x24 _x33 _x36 _x41 t
  have h2 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h3 : ¬ p true 5 6 := fun t => c357 h _x26 _x24 _x33 _x28 _x32 t
  have h4 : ¬ p true 1 4 := fun t => c3821 h _x24 h2 _x36 h1 _x33 t _x29 _x32 _x41 h3 h0 _x28
  have h5 : ¬ p true 0 4 := fun t => c229 h t _x24 _x29 _x28 _x36 _x41
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c1807 h h5 h4 _x34 _x37 h2 h0 t h3)
  have h7 : ¬ p true 0 2 := fun t => c339 h _x26 t _x36 _x32 _x29 h6
  have h8 : ¬ p true 0 6 := fun t => c381 h t _x26 h6 _x33 _x28 _x32
  exact c7675 h _x39 h7 h0 h8 h3 _x36 _x26 h1 h5 _x24 _x28 h6
theorem c8391 (_x6 : p false 0 6) (_x36 : p true 2 6) (_x17 : p false 3 5) (_x14 : p false 2 5) (_x24 : p true 0 3) (_x4 : p false 0 4) (_x37 : ¬ p true 3 4) (_x34 : ¬ p true 2 4) (_x33 : p true 2 3) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h2 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h2)
  have h4 : ¬ p false 3 6 := fun t => c710 h _x6 _x4 h1 _x14 _x17 t
  have h5 : ¬ p false 1 6 := fun t => c598 h _x6 _x4 h0 _x17 h3 t
  have h6 : p true 3 6 := Classical.byContradiction (fun t => c18 h h4 t)
  have h7 : p true 1 6 := Classical.byContradiction (fun t => c11 h h5 t)
  have h8 : ¬ p true 1 2 := fun t => c8390 h t h7 h6 _x36 _x24 _x37 _x34 _x33 _x41 _x26 _x29
  have h9 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h8)
  have h10 : ¬ p false 0 1 := fun t => c30 h _x4 t h9 _x14 _x17 h0
  have h11 : ¬ p false 5 6 := fun t => c474 h _x6 _x4 h1 h9 h3 t
  have h12 : p true 0 1 := Classical.byContradiction (fun t => c1 h h10 t)
  have h13 : p true 5 6 := Classical.byContradiction (fun t => c21 h h11 t)
  exact c277 h _x26 h12 _x29 _x33 _x36 h13
theorem c8392 (_x7 : p false 1 2) (_x27 : p true 0 6) (_x36 : p true 2 6) (_x17 : p false 3 5) (_x14 : p false 2 5) (_x24 : p true 0 3) (_x4 : p false 0 4) (_x16 : p false 3 4) (_x13 : p false 2 4) (_x33 : p true 2 3) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h0)
  have h2 : ¬ p false 0 1 := fun t => c30 h _x4 t _x7 _x14 _x17 _x16
  have h3 : ¬ p false 0 2 := fun t => c78 h _x4 t _x7 h1 _x17 _x16
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h h2 t)
  have h5 : p true 0 2 := Classical.byContradiction (fun t => c2 h h3 t)
  have h6 : ¬ p true 1 4 := fun t => c175 h _x24 h4 t _x41 _x36 _x33
  have h7 : ¬ p true 0 4 := fun t => c157 h t h4 _x29 _x33 _x36 _x41
  have h8 : ¬ p true 5 6 := fun t => c277 h _x26 h4 _x29 _x33 _x36 t
  have h9 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h8)
  have h10 : ¬ p false 3 6 := fun t => c756 h h1 _x7 _x13 _x16 t h9
  have h11 : ¬ p false 1 6 := fun t => c754 h t _x7 _x13 _x16 _x17 h9
  have h12 : p true 3 6 := Classical.byContradiction (fun t => c18 h h10 t)
  have h13 : p true 1 6 := Classical.byContradiction (fun t => c11 h h11 t)
  have h14 : ¬ p true 2 5 := fun t => c283 h _x26 h4 _x29 h12 _x36 t
  have h15 : ¬ p true 3 5 := fun t => c299 h _x26 h4 h13 _x36 _x33 t
  exact c6830 h h14 h7 _x36 h15 h4 h6 h5 h8 _x27 _x29
theorem c8393 (_x36 : p true 2 6) (_x17 : p false 3 5) (_x14 : p false 2 5) (_x24 : p true 0 3) (_x4 : p false 0 4) (_x37 : ¬ p true 3 4) (_x34 : ¬ p true 2 4) (_x33 : p true 2 3) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h2 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h3 : ¬ p false 0 6 := fun t => c8391 h t _x36 _x17 _x14 _x24 _x4 _x37 _x34 _x33 _x41 _x26 _x29
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c6 h h3 t)
  have h5 : ¬ p false 1 2 := fun t => c8392 h t h4 _x36 _x17 _x14 _x24 _x4 h0 h1 _x33 _x41 _x26 _x29
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h h5 t)
  have h7 : ¬ p true 5 6 := fun t => c349 h _x26 _x24 _x29 h6 _x36 t
  have h8 : ¬ p true 0 4 := fun t => c229 h t _x24 _x29 h6 _x36 _x41
  have h9 : ¬ p true 3 5 := fun t => c379 h h4 _x26 t _x29 h6 _x36
  have h10 : ¬ p true 1 4 := fun t => c235 h h4 _x24 _x33 h6 t _x41
  have h11 : p true 2 5 := Classical.byContradiction (fun t => c1807 h h8 h10 _x34 _x37 h2 t h9 h7)
  have h12 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h10)
  have h13 : ¬ p true 1 6 := fun t => c377 h h4 _x26 h11 _x33 _x29 t
  have h14 : ¬ p true 3 6 := fun t => c375 h h4 _x26 h11 h6 _x29 t
  have h15 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h13)
  have h16 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h14)
  exact c830 h h15 h12 h1 _x14 _x17 h16
theorem c8394 (_x28 : p true 1 2) (_x35 : ¬ p true 2 5) (_x27 : p true 0 6) (_x32 : p true 1 6) (_x24 : p true 0 3) (_x37 : ¬ p true 3 4) (_x34 : ¬ p true 2 4) (_x33 : p true 2 3) (_x31 : ¬ p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) : False := by
  have h0 : ¬ p true 0 4 := fun t => c237 h t _x24 _x33 _x28 _x32 _x41
  have h1 : ¬ p true 1 4 := fun t => c235 h _x27 _x24 _x33 _x28 t _x41
  have h2 : ¬ p true 3 5 := fun t => c381 h _x27 _x26 t _x33 _x28 _x32
  have h3 : ¬ p true 5 6 := fun t => c357 h _x26 _x24 _x33 _x28 _x32 t
  exact c1807 h h0 h1 _x34 _x37 _x31 _x35 h2 h3
theorem c8395 (_x14 : p false 2 5) (_x19 : p false 4 5) (_x3 : ¬ p false 0 3) (_x4 : p false 0 4) (_x37 : ¬ p true 3 4) (_x34 : ¬ p true 2 4) (_x33 : p true 2 3) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h3 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h4 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h3)
  have h5 : p false 3 5 := Classical.byContradiction (fun t => c8389 h t _x14 _x19 _x3 _x4 h1 h2 _x33 h4 _x26 _x29)
  have h6 : ¬ p true 2 6 := fun t => c8393 h t h5 _x14 h0 _x4 _x37 _x34 _x33 _x41 _x26 _x29
  have h7 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h6)
  have h8 : ¬ p false 1 6 := fun t => c856 h t h4 h5 h1 h2 h7
  have h9 : ¬ p false 0 6 := fun t => c718 h t _x4 h1 h5 _x14 h7
  have h10 : p true 1 6 := Classical.byContradiction (fun t => c11 h h8 t)
  have h11 : p true 0 6 := Classical.byContradiction (fun t => c6 h h9 t)
  have h12 : ¬ p true 2 5 := fun t => c377 h h11 _x26 t _x33 _x29 h10
  have h13 : ¬ p true 1 2 := fun t => c8394 h t h12 h11 h10 h0 _x37 _x34 _x33 h3 _x41 _x26
  have h14 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h13)
  have h15 : ¬ p false 0 1 := fun t => c30 h _x4 t h14 _x14 h5 h1
  have h16 : ¬ p false 3 6 := fun t => c778 h h4 h14 h7 t h1 _x19
  have h17 : ¬ p false 0 2 := fun t => c78 h _x4 t h14 h4 h5 h1
  have h18 : p true 0 1 := Classical.byContradiction (fun t => c1 h h15 t)
  have h19 : p true 3 6 := Classical.byContradiction (fun t => c18 h h16 t)
  have h20 : p true 0 2 := Classical.byContradiction (fun t => c2 h h17 t)
  have h21 : ¬ p true 5 6 := fun t => c325 h _x26 h20 _x33 _x29 h10 t
  have h22 : ¬ p true 1 4 := fun t => c177 h h20 h18 t _x41 h19 _x33
  have h23 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h21)
  have h24 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h22)
  exact c786 h h24 h14 h7 h23 h5 h1
theorem c8396 (_x32 : p true 1 6) (_x7 : p false 1 2) (_x35 : p true 2 5) (_x19 : p false 4 5) (_x24 : p true 0 3) (_x4 : p false 0 4) (_x33 : p true 2 3) (_x10 : p false 1 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 2 6 := fun t => c353 h _x26 _x24 _x29 _x32 t _x35
  have h1 : ¬ p true 0 6 := fun t => c377 h t _x26 _x35 _x33 _x29 _x32
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h0)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h1)
  exact c482 h h3 _x4 _x19 _x10 _x7 h2
theorem c8397 (_x6 : p false 0 6) (_x7 : p false 1 2) (_x35 : p true 2 5) (_x19 : p false 4 5) (_x24 : p true 0 3) (_x4 : p false 0 4) (_x16 : p false 3 4) (_x34 : ¬ p true 2 4) (_x33 : p true 2 3) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h0)
  have h2 : ¬ p true 1 6 := fun t => c8396 h t _x7 _x35 _x19 _x24 _x4 _x33 h1 _x26 _x29
  have h3 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h2)
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h5 : ¬ p false 3 5 := fun t => c598 h _x6 _x4 _x16 t h1 h3
  have h6 : ¬ p false 0 2 := fun t => c446 h _x6 t h4 _x19 h1 h3
  have h7 : ¬ p false 2 6 := fun t => c482 h _x6 _x4 _x19 h1 _x7 t
  have h8 : ¬ p false 5 6 := fun t => c474 h _x6 _x4 h4 _x7 h1 t
  have h9 : p true 3 5 := Classical.byContradiction (fun t => c17 h h5 t)
  have h10 : p true 0 2 := Classical.byContradiction (fun t => c2 h h6 t)
  have h11 : p true 2 6 := Classical.byContradiction (fun t => c15 h h7 t)
  have h12 : p true 5 6 := Classical.byContradiction (fun t => c21 h h8 t)
  have h13 : ¬ p true 0 4 := fun t => c693 h t _x24 h9 _x35 h11 _x41
  have h14 : ¬ p true 4 5 := fun t => c679 h _x26 _x24 _x33 h11 _x41 t
  have h15 : ¬ p true 0 1 := fun t => c277 h _x26 t _x29 _x33 h11 h12
  have h16 : ¬ p true 1 2 := fun t => c349 h _x26 _x24 _x29 t h11 h12
  exact c5414 h _x26 h13 _x34 _x41 h0 h11 h16 h14 h15 _x29 h10 h9
theorem c8398 (_x7 : p false 1 2) (_x35 : p true 2 5) (_x19 : p false 4 5) (_x24 : p true 0 3) (_x4 : p false 0 4) (_x37 : ¬ p true 3 4) (_x34 : ¬ p true 2 4) (_x33 : p true 2 3) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h2 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h2)
  have h4 : ¬ p true 1 6 := fun t => c8396 h t _x7 _x35 _x19 _x24 _x4 _x33 h3 _x26 _x29
  have h5 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h4)
  have h6 : ¬ p false 0 6 := fun t => c8397 h t _x7 _x35 _x19 _x24 _x4 h0 _x34 _x33 _x41 _x26 _x29
  have h7 : p true 0 6 := Classical.byContradiction (fun t => c6 h h6 t)
  have h8 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t h6 _x29)
  have h9 : ¬ p true 4 5 := fun t => c675 h h7 _x24 _x33 _x35 t _x41
  have h10 : ¬ p false 2 6 := fun t => c856 h h5 h3 h8 h0 h1 t
  have h11 : ¬ p false 3 6 := fun t => c758 h h5 _x7 h1 _x19 h8 t
  have h12 : p true 2 6 := Classical.byContradiction (fun t => c15 h h10 t)
  have h13 : p true 3 6 := Classical.byContradiction (fun t => c18 h h11 t)
  have h14 : ¬ p true 0 1 := fun t => c283 h _x26 t _x29 h13 h12 _x35
  have h15 : ¬ p true 1 2 := fun t => c375 h h7 _x26 _x35 t _x29 h13
  have h16 : ¬ p true 0 4 := fun t => c729 h _x26 t _x41 h13 _x33 _x35
  exact c1301 h h14 h15 h2 h4 h16 _x34 _x37 h9
theorem c8399 (_x6 : ¬ p false 0 6) (_x11 : p false 1 6) (_x7 : ¬ p false 1 2) (_x14 : ¬ p false 2 5) (_x3 : ¬ p false 0 3) (_x4 : p false 0 4) (_x16 : p false 3 4) (_x13 : p false 2 4) (_x33 : p true 2 3) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h3 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h4 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h3)
  have h5 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h6 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t _x6 _x29)
  have h7 : ¬ p true 1 4 := fun t => c235 h h5 h2 _x33 h0 t _x41
  have h8 : ¬ p true 5 6 := fun t => c347 h h5 h2 _x29 h0 h1 t
  have h9 : ¬ p true 3 6 := fun t => c375 h h5 _x26 h1 h0 _x29 t
  have h10 : ¬ p false 2 6 := fun t => c856 h _x11 h4 h6 _x16 _x13 t
  have h11 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h7)
  have h12 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h8)
  have h13 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h9)
  have h14 : ¬ p false 2 3 := fun t => c826 h _x11 h11 _x13 t h6 h12
  have h15 : ¬ p false 0 1 := fun t => c546 h _x4 t _x11 h12 h6 _x16
  have h16 : ¬ p false 0 5 := fun t => c592 h t _x4 h11 _x11 h13 h6
  exact c924 h h15 _x3 h16 _x6 _x7 h14 _x14 h10
theorem c8400 (_x15 : ¬ p false 2 6) (_x11 : p false 1 6) (_x19 : p false 4 5) (_x3 : ¬ p false 0 3) (_x4 : p false 0 4) (_x37 : ¬ p true 3 4) (_x34 : ¬ p true 2 4) (_x33 : p true 2 3) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h0)
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h4 : ¬ p false 2 5 := fun t => c8395 h t _x19 _x3 _x4 _x37 _x34 _x33 _x41 _x26 _x29
  have h5 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h6 : p true 2 5 := Classical.byContradiction (fun t => c14 h h4 t)
  have h7 : ¬ p false 1 2 := fun t => c8398 h t h6 _x19 h5 _x4 _x37 _x34 _x33 _x41 _x26 _x29
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c8399 h t _x11 h7 h4 _x3 _x4 h2 h3 _x33 _x41 _x26 _x29)
  have h9 : ¬ p false 3 5 := fun t => c598 h h8 _x4 h2 t h1 _x11
  have h10 : p true 3 5 := Classical.byContradiction (fun t => c17 h h9 t)
  have h11 : ¬ p false 0 2 := fun t => c446 h h8 t h3 _x19 h1 _x11
  have h12 : p true 1 2 := Classical.byContradiction (fun t => c7 h h7 t)
  have h13 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h14 : ¬ p true 4 5 := fun t => c679 h _x26 h5 _x33 h13 _x41 t
  have h15 : ¬ p true 5 6 := fun t => c349 h _x26 h5 _x29 h12 h13 t
  have h16 : ¬ p true 0 4 := fun t => c229 h t h5 _x29 h12 h13 _x41
  have h17 : ¬ p true 0 1 := fun t => c7790 h t h14 h10 _x33 _x37 h16 h6 _x26 h5 _x34 h12 _x29
  have h18 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h15)
  have h19 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h17)
  have h20 : ¬ p false 1 3 := fun t => c594 h h8 _x4 h2 t h1 h18
  have h21 : ¬ p false 3 6 := fun t => c534 h _x4 h19 h1 h18 t h2
  exact c1424 h h11 h7 h4 _x15 _x3 h20 h9 h21
theorem c8401 (_x39 : p true 3 6) (_x22 : p true 0 1) (_x23 : p true 0 2) (_x28 : p true 1 2) (_x35 : p true 2 5) (_x37 : ¬ p true 3 4) (_x34 : ¬ p true 2 4) (_x33 : p true 2 3) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 4 5 := fun t => c631 h _x26 _x23 _x33 _x39 _x41 t
  have h1 : ¬ p true 2 6 := fun t => c283 h _x26 _x22 _x29 _x39 t _x35
  have h2 : ¬ p true 1 6 := fun t => c303 h _x26 _x22 t _x39 _x33 _x35
  have h3 : ¬ p true 0 6 := fun t => c375 h t _x26 _x35 _x28 _x29 _x39
  have h4 : ¬ p true 5 6 := fun t => c313 h _x26 _x23 _x28 _x29 _x39 t
  have h5 : ¬ p true 0 4 := fun t => c145 h t _x22 _x28 _x33 _x39 _x41
  exact c1845 h h5 _x34 _x37 h0 h3 h2 h1 h4
theorem c8402 (_x25 : ¬ p true 0 4) (_x36 : ¬ p true 2 6) (_x42 : ¬ p true 5 6) (_x39 : ¬ p true 3 6) (_x22 : p true 0 1) (_x30 : ¬ p true 1 4) (_x38 : p true 3 5) (_x28 : p true 1 2) (_x35 : p true 2 5) (_x24 : p true 0 3) (_x37 : ¬ p true 3 4) (_x34 : ¬ p true 2 4) (_x33 : p true 2 3) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 6 := Classical.byContradiction (fun t => c1857 h _x25 _x30 _x34 _x37 t _x36 _x39 _x42)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c7790 h _x22 t _x38 _x33 _x37 _x25 _x35 _x26 _x24 _x34 _x28 _x29)
  exact c559 h _x26 _x24 _x29 h0 _x41 h1
theorem c8403 (_x36 : ¬ p true 2 6) (_x42 : ¬ p true 5 6) (_x22 : p true 0 1) (_x30 : ¬ p true 1 4) (_x23 : p true 0 2) (_x38 : p true 3 5) (_x28 : p true 1 2) (_x35 : p true 2 5) (_x24 : p true 0 3) (_x37 : ¬ p true 3 4) (_x34 : ¬ p true 2 4) (_x33 : p true 2 3) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 3 6 := fun t => c8401 h t _x22 _x23 _x28 _x35 _x37 _x34 _x33 _x41 _x26 _x29
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c8402 h t _x36 _x42 h0 _x22 _x30 _x38 _x28 _x35 _x24 _x37 _x34 _x33 _x41 _x26 _x29)
  have h2 : ¬ p true 1 6 := fun t => c205 h h1 _x23 _x33 _x29 t _x41
  have h3 : ¬ p true 4 5 := fun t => c25 h h1 _x22 _x28 _x33 _x38 t
  exact c1837 h _x30 _x34 _x37 h3 h2 _x36 h0 _x42
theorem c8404 (_x36 : p true 2 6) (_x18 : p false 3 6) (_x1 : ¬ p false 0 1) (_x38 : p true 3 5) (_x7 : ¬ p false 1 2) (_x35 : p true 2 5) (_x19 : p false 4 5) (_x24 : p true 0 3) (_x37 : ¬ p true 3 4) (_x34 : ¬ p true 2 4) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : ¬ p true 0 4 := fun t => c229 h t _x24 _x29 h1 _x36 _x41
  have h3 : ¬ p true 0 6 := fun t => c379 h t _x26 _x38 _x29 h1 _x36
  exact c8227 h _x34 _x1 h3 h0 _x37 _x36 _x18 _x7 _x19 h1 _x35 h2 _x41 _x26 _x29
theorem c8405 (_x11 : p false 1 6) (_x19 : p false 4 5) (_x3 : ¬ p false 0 3) (_x4 : p false 0 4) (_x37 : ¬ p true 3 4) (_x34 : ¬ p true 2 4) (_x33 : p true 2 3) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h1 : ¬ p false 2 5 := fun t => c8395 h t _x19 _x3 _x4 _x37 _x34 _x33 _x41 _x26 _x29
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h h1 t)
  have h3 : ¬ p false 1 2 := fun t => c8398 h t h2 _x19 h0 _x4 _x37 _x34 _x33 _x41 _x26 _x29
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h h3 t)
  have h5 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h6 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h7 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h8 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h7)
  have h9 : p false 0 6 := Classical.byContradiction (fun t => c8399 h t _x11 h3 h1 _x3 _x4 h5 h6 _x33 _x41 _x26 _x29)
  have h10 : ¬ p false 3 5 := fun t => c598 h h9 _x4 h5 t h8 _x11
  have h11 : ¬ p false 0 2 := fun t => c446 h h9 t h6 _x19 h8 _x11
  have h12 : p true 3 5 := Classical.byContradiction (fun t => c17 h h10 t)
  have h13 : p true 0 2 := Classical.byContradiction (fun t => c2 h h11 t)
  have h14 : ¬ p false 2 3 := fun t => c5354 h _x41 h3 t _x29 h13 h12
  have h15 : p false 2 6 := Classical.byContradiction (fun t => c8400 h t _x11 _x19 _x3 _x4 _x37 _x34 _x33 _x41 _x26 _x29)
  have h16 : ¬ p false 0 5 := fun t => c480 h t _x4 h6 h15 _x11 h8
  have h17 : ¬ p false 0 1 := fun t => c410 h h9 t h8 _x19 h6 h15
  have h18 : ¬ p true 1 4 := fun t => c7793 h _x11 h14 h2 h16 _x3 _x34 h4 h6 _x29 t h10
  have h19 : p true 0 1 := Classical.byContradiction (fun t => c1 h h17 t)
  have h20 : ¬ p true 3 6 := fun t => c8401 h t h19 h13 h4 h2 _x37 _x34 _x33 _x41 _x26 _x29
  have h21 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h20)
  have h22 : ¬ p true 2 6 := fun t => c8404 h t h21 h17 h12 h3 h2 _x19 h0 _x37 _x34 _x41 _x26 _x29
  have h23 : p true 5 6 := Classical.byContradiction (fun t => c8403 h h22 t h19 h18 h13 h12 h4 h2 h0 _x37 _x34 _x33 _x41 _x26 _x29)
  have h24 : ¬ p true 0 4 := fun t => c509 h t h19 _x29 h12 h23 _x41
  have h25 : ¬ p true 1 6 := fun t => c325 h _x26 h13 _x33 _x29 t h23
  have h26 : ¬ p true 0 6 := fun t => c311 h t h13 h4 _x29 h12 h23
  exact c1861 h h24 h18 _x34 _x37 h26 h25 h22 h20
theorem c8406 (_x19 : p false 4 5) (_x3 : ¬ p false 0 3) (_x4 : p false 0 4) (_x37 : ¬ p true 3 4) (_x34 : ¬ p true 2 4) (_x33 : p true 2 3) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h1 : ¬ p false 2 5 := fun t => c8395 h t _x19 _x3 _x4 _x37 _x34 _x33 _x41 _x26 _x29
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h h1 t)
  have h3 : ¬ p false 1 2 := fun t => c8398 h t h2 _x19 h0 _x4 _x37 _x34 _x33 _x41 _x26 _x29
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h h3 t)
  have h5 : ¬ p false 1 6 := fun t => c8405 h t _x19 _x3 _x4 _x37 _x34 _x33 _x41 _x26 _x29
  have h6 : p true 1 6 := Classical.byContradiction (fun t => c11 h h5 t)
  have h7 : ¬ p true 4 5 := fun t => c559 h _x26 h0 _x29 h6 _x41 t
  have h8 : ¬ p true 2 6 := fun t => c353 h _x26 h0 _x29 h6 t h2
  have h9 : ¬ p true 0 6 := fun t => c377 h t _x26 h2 _x33 _x29 h6
  have h10 : ¬ p true 0 4 := fun t => c237 h t h0 _x33 h4 h6 _x41
  have h11 : ¬ p true 5 6 := fun t => c357 h _x26 h0 _x33 h4 h6 t
  have h12 : ¬ p true 3 6 := fun t => c367 h _x26 h0 t h6 h4 h2
  exact c1843 h h10 _x34 _x37 h7 h9 h8 h12 h11
theorem c8407 (_x28 : p true 1 2) (_x35 : p true 2 5) (_x40 : p true 4 5) (_x24 : p true 0 3) (_x37 : ¬ p true 3 4) (_x34 : ¬ p true 2 4) (_x33 : p true 2 3) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 6 := fun t => c675 h t _x24 _x33 _x35 _x40 _x41
  have h1 : ¬ p true 2 6 := fun t => c679 h _x26 _x24 _x33 t _x41 _x40
  have h2 : ¬ p true 1 6 := fun t => c559 h _x26 _x24 _x29 t _x41 _x40
  have h3 : ¬ p true 1 4 := fun t => c115 h _x26 _x24 _x33 _x28 t _x40
  have h4 : ¬ p true 0 4 := fun t => c109 h t _x24 _x29 _x28 _x35 _x40
  have h5 : ¬ p true 3 6 := fun t => c773 h _x29 _x28 _x35 _x40 _x41 t
  exact c1861 h h4 h3 _x34 _x37 h0 h2 h1 h5
theorem c8408 (_x3 : ¬ p false 0 3) (_x4 : p false 0 4) (_x37 : ¬ p true 3 4) (_x34 : ¬ p true 2 4) (_x33 : p true 2 3) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h2 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h2)
  have h4 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h5 : ¬ p false 4 5 := fun t => c8406 h t _x3 _x4 _x37 _x34 _x33 _x41 _x26 _x29
  have h6 : p true 4 5 := Classical.byContradiction (fun t => c19 h h5 t)
  have h7 : ¬ p true 1 6 := fun t => c559 h _x26 h4 _x29 t _x41 h6
  have h8 : ¬ p true 2 6 := fun t => c679 h _x26 h4 _x33 t _x41 h6
  have h9 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h7)
  have h10 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h8)
  have h11 : ¬ p false 3 5 := fun t => c856 h h9 h3 t h0 h1 h10
  have h12 : ¬ p false 0 5 := fun t => c480 h t _x4 h1 h10 h9 h3
  have h13 : p false 0 6 := Classical.byContradiction (fun t => c6727 h h11 t _x29)
  have h14 : ¬ p false 2 5 := fun t => c478 h h13 _x4 h1 t h3 h9
  have h15 : p true 2 5 := Classical.byContradiction (fun t => c14 h h14 t)
  have h16 : ¬ p true 0 6 := fun t => c675 h t h4 _x33 h15 h6 _x41
  have h17 : ¬ p true 1 2 := fun t => c8407 h t h15 h6 h4 _x37 _x34 _x33 _x41 _x26 _x29
  have h18 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h17)
  have h19 : ¬ p false 1 3 := fun t => c258 h h13 _x4 h0 t h18 h10
  have h20 : ¬ p false 2 3 := fun t => c260 h h13 _x4 h0 t h18 h9
  have h21 : ¬ p false 5 6 := fun t => c474 h h13 _x4 h1 h18 h3 t
  have h22 : p false 3 6 := Classical.byContradiction (fun t => c1678 h _x3 h19 h20 t h12 h14 h5 h21)
  have h23 : p true 5 6 := Classical.byContradiction (fun t => c21 h h21 t)
  have h24 : ¬ p false 0 2 := fun t => c198 h _x4 t h18 h9 h22 h0
  have h25 : ¬ p true 0 4 := fun t => c677 h t h4 _x33 h15 h23 _x41
  have h26 : ¬ p true 1 4 := fun t => c553 h _x26 h4 _x29 t _x41 h23
  have h27 : p true 0 2 := Classical.byContradiction (fun t => c2 h h24 t)
  have h28 : p true 3 6 := Classical.byContradiction (fun t => c1861 h h25 h26 _x34 _x37 h16 h7 h8 t)
  exact c631 h _x26 h27 _x33 h28 _x41 h6
theorem c8409 (_x7 : p false 1 2) (_x3 : p false 0 3) (_x4 : p false 0 4) (_x16 : p false 3 4) (_x13 : p false 2 4) (_x33 : p true 2 3) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h0)
  have h2 : ¬ p false 3 5 := fun t => c126 h _x4 _x3 t h1 _x7 _x13
  have h3 : ¬ p false 0 5 := fun t => c124 h t _x3 _x16 _x13 _x7 h1
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h h2 t)
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6727 h h2 t _x29)
  have h6 : ¬ p false 1 6 := fun t => c244 h h5 _x3 _x16 _x13 _x7 t
  have h7 : ¬ p false 5 6 := fun t => c474 h h5 _x4 _x13 _x7 h1 t
  have h8 : p true 1 6 := Classical.byContradiction (fun t => c11 h h6 t)
  have h9 : p true 5 6 := Classical.byContradiction (fun t => c21 h h7 t)
  have h10 : ¬ p true 0 2 := fun t => c325 h _x26 t _x33 _x29 h8 h9
  have h11 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h10)
  have h12 : ¬ p false 4 5 := fun t => c80 h _x3 h11 _x7 h1 t _x16
  have h13 : ¬ p false 0 1 := fun t => c4881 h _x4 _x3 t h11
  have h14 : p true 4 5 := Classical.byContradiction (fun t => c19 h h12 t)
  have h15 : p true 0 1 := Classical.byContradiction (fun t => c1 h h13 t)
  have h16 : ¬ p true 2 5 := fun t => c795 h h8 _x29 _x33 t h14 _x41
  have h17 : ¬ p true 2 6 := fun t => c299 h _x26 h15 h8 t _x33 h4
  have h18 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h16)
  have h19 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h17)
  have h20 : ¬ p false 1 4 := fun t => c470 h h5 _x4 t h1 h18 h19
  exact c7750 h h13 h6 h12 h7 _x16 _x4 h19 h18 h3 h5 h20 h2
theorem c8410 (_x40 : p true 4 5) (_x15 : p false 2 6) (_x35 : ¬ p true 2 5) (_x4 : p false 0 4) (_x37 : ¬ p true 3 4) (_x34 : ¬ p true 2 4) (_x33 : p true 2 3) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 3 := Classical.byContradiction (fun t => c8408 h t _x4 _x37 _x34 _x33 _x41 _x26 _x29)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h3 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h4 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h3)
  have h5 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h6 : ¬ p false 0 1 := fun t => c60 h h0 t h4 h5 h2 h1
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c1 h h6 t)
  have h8 : ¬ p false 1 2 := fun t => c8409 h t h0 _x4 h1 h2 _x33 _x41 _x26 _x29
  have h9 : p true 1 2 := Classical.byContradiction (fun t => c7 h h8 t)
  have h10 : ¬ p true 3 6 := fun t => c511 h _x26 h7 _x29 t _x41 _x40
  have h11 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h10)
  have h12 : ¬ p false 1 4 := fun t => c840 h h4 t h1 h11 _x15 h5
  have h13 : ¬ p false 1 6 := fun t => c852 h t h4 h5 h2 h1 h11
  have h14 : ¬ p false 5 6 := fun t => c704 h _x4 h0 h11 t h5 h2
  have h15 : p true 1 4 := Classical.byContradiction (fun t => c9 h h12 t)
  have h16 : p true 1 6 := Classical.byContradiction (fun t => c11 h h13 t)
  have h17 : p true 5 6 := Classical.byContradiction (fun t => c21 h h14 t)
  have h18 : ¬ p true 0 2 := fun t => c83 h _x26 t _x33 _x29 h15 _x40
  have h19 : ¬ p true 0 3 := fun t => c553 h _x26 t _x29 h15 _x41 h17
  have h20 : ¬ p true 3 5 := fun t => c747 h h16 h9 _x33 t _x40 _x41
  exact c8040 h _x34 _x40 h18 _x35 h19 _x37 h7 h20 h10 _x41 _x26
theorem c8411 (_x15 : p false 2 6) (_x35 : ¬ p true 2 5) (_x4 : p false 0 4) (_x37 : ¬ p true 3 4) (_x34 : ¬ p true 2 4) (_x33 : p true 2 3) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 3 := Classical.byContradiction (fun t => c8408 h t _x4 _x37 _x34 _x33 _x41 _x26 _x29)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h3 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h4 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h3)
  have h5 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h6 : ¬ p false 0 1 := fun t => c60 h h0 t h4 h5 h2 h1
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c1 h h6 t)
  have h8 : ¬ p false 1 2 := fun t => c8409 h t h0 _x4 h1 h2 _x33 _x41 _x26 _x29
  have h9 : p true 1 2 := Classical.byContradiction (fun t => c7 h h8 t)
  have h10 : ¬ p true 4 5 := fun t => c8410 h t _x15 _x35 _x4 _x37 _x34 _x33 _x41 _x26 _x29
  have h11 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h10)
  have h12 : ¬ p false 3 6 := fun t => c700 h _x4 h0 t _x15 h5 h11
  have h13 : p false 3 5 := Classical.byContradiction (fun t => c8388 h _x15 t h5 h11 _x4 h4 _x29)
  have h14 : p true 3 6 := Classical.byContradiction (fun t => c18 h h12 t)
  have h15 : ¬ p false 5 6 := fun t => c696 h _x4 h0 h13 t _x15 h2
  have h16 : ¬ p true 5 6 := fun t => c265 h _x26 h7 h9 _x33 h14 t
  exact c21 h h15 h16
theorem c8412 (_x35 : ¬ p true 2 5) (_x4 : p false 0 4) (_x37 : ¬ p true 3 4) (_x34 : ¬ p true 2 4) (_x33 : p true 2 3) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h2 : p false 0 3 := Classical.byContradiction (fun t => c8408 h t _x4 _x37 _x34 _x33 _x41 _x26 _x29)
  have h3 : ¬ p false 1 2 := fun t => c8409 h t h2 _x4 h1 h0 _x33 _x41 _x26 _x29
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h h3 t)
  have h5 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h6 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h5)
  have h7 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h8 : ¬ p false 0 1 := fun t => c60 h h2 t h6 h7 h0 h1
  have h9 : p true 0 1 := Classical.byContradiction (fun t => c1 h h8 t)
  have h10 : ¬ p false 2 6 := fun t => c8411 h t _x35 _x4 _x37 _x34 _x33 _x41 _x26 _x29
  have h11 : p true 2 6 := Classical.byContradiction (fun t => c15 h h10 t)
  have h12 : ¬ p true 4 5 := fun t => c391 h _x26 h9 h4 h11 _x41 t
  have h13 : ¬ p true 0 4 := fun t => c157 h t h9 _x29 _x33 h11 _x41
  have h14 : ¬ p true 5 6 := fun t => c277 h _x26 h9 _x29 _x33 h11 t
  have h15 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h12)
  have h16 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h14)
  have h17 : ¬ p false 3 6 := fun t => c704 h _x4 h2 t h16 h7 h0
  have h18 : ¬ p false 0 6 := fun t => c682 h t h2 h1 h0 h7 h16
  have h19 : p true 3 6 := Classical.byContradiction (fun t => c18 h h17 t)
  have h20 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t h18 _x29)
  have h21 : ¬ p true 3 5 := fun t => c271 h _x26 h9 h4 h11 h19 t
  have h22 : p true 1 4 := Classical.byContradiction (fun t => c1807 h h13 t _x34 _x37 h5 _x35 h21 h14)
  have h23 : ¬ p true 0 2 := fun t => c177 h t h9 h22 _x41 h19 _x33
  have h24 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h23)
  have h25 : ¬ p false 1 4 := fun t => c92 h h2 h24 h0 t h6 h20
  have h26 : ¬ p false 4 6 := fun t => c644 h h2 h24 h0 t h16 h20
  exact c8329 h h25 h18 h26 h10 h0 h2 h17 h1 h15 h24 h7 _x4
theorem c8413 (_x36 : p true 2 6) (_x22 : p true 0 1) (_x14 : p false 2 5) (_x35 : p true 2 5) (_x3 : p false 0 3) (_x4 : p false 0 4) (_x13 : p false 2 4) (_x33 : p true 2 3) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 5 6 := fun t => c277 h _x26 _x22 _x29 _x33 _x36 t
  have h1 : ¬ p true 3 6 := fun t => c283 h _x26 _x22 _x29 t _x36 _x35
  have h2 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h0)
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h1)
  exact c704 h _x4 _x3 h3 h2 _x14 _x13
theorem c8414 (_x21 : p false 5 6) (_x15 : p false 2 6) (_x14 : p false 2 5) (_x3 : p false 0 3) (_x4 : p false 0 4) (_x16 : p false 3 4) (_x13 : p false 2 4) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 0 6 := fun t => c682 h t _x3 _x16 _x13 _x14 _x21
  have h1 : ¬ p false 3 5 := fun t => c696 h _x4 _x3 t _x21 _x15 _x13
  exact c6727 h h1 h0 _x29
theorem c8415 (_x14 : p false 2 5) (_x35 : p true 2 5) (_x3 : p false 0 3) (_x4 : p false 0 4) (_x16 : p false 3 4) (_x13 : p false 2 4) (_x33 : p true 2 3) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 1 2 := fun t => c8409 h t _x3 _x4 _x16 _x13 _x33 _x41 _x26 _x29
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h h0 t)
  have h2 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h2)
  have h4 : ¬ p false 0 1 := fun t => c60 h _x3 t h3 _x14 _x13 _x16
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h h4 t)
  have h6 : ¬ p true 2 6 := fun t => c8413 h t h5 _x14 _x35 _x3 _x4 _x13 _x33 _x26 _x29
  have h7 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h6)
  have h8 : ¬ p false 5 6 := fun t => c8414 h t h7 _x14 _x3 _x4 _x16 _x13 _x29
  have h9 : p true 5 6 := Classical.byContradiction (fun t => c21 h h8 t)
  have h10 : ¬ p true 3 6 := fun t => c265 h _x26 h5 h1 _x33 t h9
  have h11 : ¬ p true 1 4 := fun t => c797 h t _x29 _x33 _x35 h9 _x41
  have h12 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h10)
  have h13 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h11)
  exact c840 h h3 h13 _x16 h12 h7 _x14
theorem c8416 (_x42 : p true 5 6) (_x36 : ¬ p true 2 6) (_x4 : p false 0 4) (_x37 : ¬ p true 3 4) (_x34 : ¬ p true 2 4) (_x33 : p true 2 3) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h3 : p false 0 3 := Classical.byContradiction (fun t => c8408 h t _x4 _x37 _x34 _x33 _x41 _x26 _x29)
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c8412 h t _x4 _x37 _x34 _x33 _x41 _x26 _x29)
  have h5 : ¬ p false 2 5 := fun t => c8415 h t h4 h3 _x4 h2 h1 _x33 _x41 _x26 _x29
  have h6 : ¬ p false 1 2 := fun t => c8409 h t h3 _x4 h2 h1 _x33 _x41 _x26 _x29
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c7 h h6 t)
  have h8 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h9 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h8)
  have h10 : ¬ p true 1 4 := fun t => c797 h t _x29 _x33 h4 _x42 _x41
  have h11 : ¬ p false 0 1 := fun t => c7833 h t h2 _x4 _x26 h0 _x33 _x42 h3 h1 _x29
  have h12 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h10)
  have h13 : p true 0 1 := Classical.byContradiction (fun t => c1 h h11 t)
  have h14 : ¬ p true 0 4 := fun t => c389 h t h13 h7 h4 _x42 _x41
  have h15 : ¬ p true 3 6 := fun t => c265 h _x26 h13 h7 _x33 t _x42
  have h16 : ¬ p true 0 6 := fun t => c275 h t h13 _x29 _x33 h4 _x42
  have h17 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h15)
  have h18 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h16)
  have h19 : p true 1 6 := Classical.byContradiction (fun t => c1861 h h14 h10 _x34 _x37 h16 t _x36 h15)
  have h20 : ¬ p false 0 5 := fun t => c612 h h18 t h9 h12 h2 h17
  have h21 : ¬ p false 3 5 := fun t => c590 h h18 _x4 h12 h9 t h17
  have h22 : ¬ p false 5 6 := fun t => c584 h _x4 h3 h17 t h9 h12
  have h23 : ¬ p false 1 3 := fun t => c230 h h18 h3 t h12 h1 h0
  have h24 : ¬ p true 0 2 := fun t => c325 h _x26 t _x33 _x29 h19 _x42
  have h25 : p false 1 6 := Classical.byContradiction (fun t => c1330 h h11 h6 h23 t h20 h5 h21 h22)
  have h26 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h24)
  exact c220 h h3 h26 h0 h25 h12 h2
theorem c8417 (_x36 : ¬ p true 2 6) (_x4 : p false 0 4) (_x37 : ¬ p true 3 4) (_x34 : ¬ p true 2 4) (_x33 : p true 2 3) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h2 : p false 0 3 := Classical.byContradiction (fun t => c8408 h t _x4 _x37 _x34 _x33 _x41 _x26 _x29)
  have h3 : ¬ p false 1 2 := fun t => c8409 h t h2 _x4 h1 h0 _x33 _x41 _x26 _x29
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h h3 t)
  have h5 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h6 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h5)
  have h7 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h8 : ¬ p true 5 6 := fun t => c8416 h t _x36 _x4 _x37 _x34 _x33 _x41 _x26 _x29
  have h9 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h8)
  have h10 : ¬ p false 3 5 := fun t => c696 h _x4 h2 t h9 h7 h0
  have h11 : p false 0 6 := Classical.byContradiction (fun t => c6727 h h10 t _x29)
  have h12 : p false 1 4 := Classical.byContradiction (fun t => c7932 h h4 _x29 t h10)
  exact c562 h h11 h2 h1 h12 h6 h9
theorem c8418 (_x17 : ¬ p false 3 5) (_x21 : p false 5 6) (_x28 : p true 1 2) (_x3 : p false 0 3) (_x16 : p false 3 4) (_x10 : p false 1 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c7932 h _x28 _x29 t _x17)
  exact c562 h h0 _x3 _x16 h1 _x10 _x21
theorem c8419 (_x9 : p false 1 4) (_x17 : p false 3 5) (_x21 : p false 5 6) (_x35 : p true 2 5) (_x3 : p false 0 3) (_x4 : p false 0 4) (_x16 : p false 3 4) (_x33 : p true 2 3) (_x10 : p false 1 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 0 6 := fun t => c562 h t _x3 _x16 _x9 _x10 _x21
  have h1 : ¬ p false 1 6 := fun t => c576 h _x4 _x3 _x17 _x21 t _x9
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c6 h h0 t)
  have h3 : p true 1 6 := Classical.byContradiction (fun t => c11 h h1 t)
  exact c377 h h2 _x26 _x35 _x33 _x29 h3
theorem c8420 (_x21 : p false 5 6) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x3 : p false 0 3) (_x4 : p false 0 4) (_x16 : p false 3 4) (_x13 : p false 2 4) (_x33 : p true 2 3) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 1 2 := fun t => c8409 h t _x3 _x4 _x16 _x13 _x33 _x41 _x26 _x29
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h h0 t)
  have h2 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h2)
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c8418 h t _x21 h1 _x3 _x16 h3 _x29)
  have h5 : ¬ p false 1 4 := fun t => c8419 h t h4 _x21 _x35 _x3 _x4 _x16 _x33 h3 _x26 _x29
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c9 h h5 t)
  have h7 : ¬ p true 0 6 := fun t => c495 h t _x26 _x35 h1 h6 _x41
  have h8 : ¬ p true 0 1 := fun t => c403 h _x26 t h6 _x41 _x36 _x35
  have h9 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h7)
  have h10 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h8)
  have h11 : ¬ p false 1 6 := fun t => c598 h h9 _x4 _x16 h4 h3 t
  have h12 : ¬ p false 2 3 := fun t => c706 h h9 _x4 _x13 t h4 _x21
  have h13 : ¬ p false 3 6 := fun t => c534 h _x4 h10 h3 _x21 t _x16
  have h14 : ¬ p false 4 6 := fun t => c526 h h9 h10 h3 h4 _x16 t
  have h15 : p true 1 6 := Classical.byContradiction (fun t => c11 h h11 t)
  have h16 : p true 0 3 := Classical.byContradiction (fun t => c7057 h h12 h5 h0 h13 h9 t h3 _x16 h14 h10)
  have h17 : p true 3 6 := Classical.byContradiction (fun t => c18 h h13 t)
  exact c367 h _x26 h16 h17 h15 h1 _x35
theorem c8421 (_x4 : p false 0 4) (_x37 : ¬ p true 3 4) (_x34 : ¬ p true 2 4) (_x33 : p true 2 3) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h2 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h2)
  have h4 : p false 0 3 := Classical.byContradiction (fun t => c8408 h t _x4 _x37 _x34 _x33 _x41 _x26 _x29)
  have h5 : ¬ p false 1 2 := fun t => c8409 h t h4 _x4 h0 h1 _x33 _x41 _x26 _x29
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h h5 t)
  have h7 : p true 2 5 := Classical.byContradiction (fun t => c8412 h t _x4 _x37 _x34 _x33 _x41 _x26 _x29)
  have h8 : p true 2 6 := Classical.byContradiction (fun t => c8417 h t _x4 _x37 _x34 _x33 _x41 _x26 _x29)
  have h9 : ¬ p false 5 6 := fun t => c8420 h t h8 h7 h4 _x4 h0 h1 _x33 _x41 _x26 _x29
  have h10 : p true 5 6 := Classical.byContradiction (fun t => c21 h h9 t)
  have h11 : ¬ p true 0 3 := fun t => c349 h _x26 t _x29 h6 h8 h10
  have h12 : ¬ p true 0 1 := fun t => c277 h _x26 t _x29 _x33 h8 h10
  have h13 : ¬ p true 1 4 := fun t => c797 h t _x29 _x33 h7 h10 _x41
  have h14 : ¬ p true 3 6 := fun t => c4854 h h6 h10 h13 t _x41 h7 h8 _x34 _x29 _x37 _x26
  have h15 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h12)
  have h16 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h14)
  have h17 : ¬ p false 0 2 := fun t => c4881 h _x4 h4 h15 t
  have h18 : p true 0 2 := Classical.byContradiction (fun t => c2 h h17 t)
  have h19 : ¬ p true 1 6 := fun t => c325 h _x26 h18 _x33 _x29 t h10
  have h20 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h19)
  have h21 : p true 3 5 := Classical.byContradiction (fun t => c1243 h h12 h13 h2 h19 h11 _x37 t h14)
  have h22 : ¬ p false 4 5 := fun t => c580 h _x4 h4 h16 h20 h3 t
  have h23 : ¬ p true 4 5 := fun t => c785 h _x29 h6 h8 _x41 t h21
  exact c19 h h22 h23
theorem c8422 (_x35 : p true 2 5) (_x28 : p true 1 2) (_x42 : p true 5 6) (_x3 : p false 0 3) (_x25 : p true 0 4) (_x37 : ¬ p true 3 4) (_x13 : p false 2 4) (_x33 : p true 2 3) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h1 : ¬ p true 3 6 := fun t => c729 h _x26 _x25 _x41 t _x33 _x35
  have h2 : ¬ p true 1 4 := fun t => c133 h _x26 _x25 t _x29 _x33 _x35
  have h3 : ¬ p true 1 6 := fun t => c487 h _x26 _x25 _x41 t _x28 _x35
  have h4 : ¬ p true 0 3 := fun t => c677 h _x25 t _x33 _x35 _x42 _x41
  have h5 : ¬ p true 0 1 := fun t => c389 h _x25 t _x28 _x35 _x42 _x41
  have h6 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h1)
  have h7 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h2)
  have h8 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h3)
  have h9 : p true 3 5 := Classical.byContradiction (fun t => c1243 h h5 h2 h0 h3 h4 _x37 t h1)
  have h10 : ¬ p false 0 2 := fun t => c212 h _x3 t _x13 h7 h8 h6
  have h11 : ¬ p true 0 2 := fun t => c629 h _x25 t _x33 h9 _x42 _x41
  exact c2 h h10 h11
theorem c8423 (_x28 : p true 1 2) (_x42 : p true 5 6) (_x3 : p false 0 3) (_x37 : ¬ p true 3 4) (_x34 : ¬ p true 2 4) (_x33 : p true 2 3) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 0 4 := fun t => c8421 h t _x37 _x34 _x33 _x41 _x26 _x29
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c4 h h0 t)
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h4 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h5 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h4)
  have h6 : ¬ p true 2 5 := fun t => c8422 h t _x28 _x42 _x3 h1 _x37 h3 _x33 _x41 _x26 _x29
  have h7 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h6)
  have h8 : ¬ p false 0 1 := fun t => c60 h _x3 t h5 h7 h3 h2
  have h9 : p true 0 1 := Classical.byContradiction (fun t => c1 h h8 t)
  have h10 : ¬ p true 3 6 := fun t => c265 h _x26 h9 _x28 _x33 t _x42
  have h11 : ¬ p true 3 5 := fun t => c509 h h1 h9 _x29 t _x42 _x41
  have h12 : ¬ p true 2 6 := fun t => c157 h h1 h9 _x29 _x33 t _x41
  have h13 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h10)
  have h14 : ¬ p false 1 6 := fun t => c852 h t h5 h7 h3 h2 h13
  have h15 : p true 1 6 := Classical.byContradiction (fun t => c11 h h14 t)
  have h16 : ¬ p true 0 2 := fun t => c205 h h1 t _x33 _x29 h15 _x41
  have h17 : ¬ p true 0 3 := fun t => c237 h h1 t _x33 _x28 h15 _x41
  exact c1443 h h16 _x34 h6 h12 h17 _x37 h11 h10
theorem c8424 (_x35 : ¬ p true 2 5) (_x7 : p false 1 2) (_x42 : p true 5 6) (_x3 : p false 0 3) (_x25 : p true 0 4) (_x37 : ¬ p true 3 4) (_x13 : p false 2 4) (_x33 : p true 2 3) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h1 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h1)
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h4 : ¬ p false 0 1 := fun t => c60 h _x3 t h2 h3 _x13 h0
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h h4 t)
  have h6 : ¬ p true 3 5 := fun t => c509 h _x25 h5 _x29 t _x42 _x41
  have h7 : ¬ p true 2 6 := fun t => c157 h _x25 h5 _x29 _x33 t _x41
  have h8 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h6)
  have h9 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h7)
  have h10 : ¬ p false 1 6 := fun t => c856 h t h2 h8 h0 _x13 h9
  have h11 : p true 1 6 := Classical.byContradiction (fun t => c11 h h10 t)
  have h12 : ¬ p true 0 2 := fun t => c205 h _x25 t _x33 _x29 h11 _x41
  have h13 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h12)
  have h14 : ¬ p false 1 4 := fun t => c92 h _x3 h13 _x13 t h2 h8
  have h15 : ¬ p false 4 5 := fun t => c80 h _x3 h13 _x7 h2 t h0
  have h16 : p true 1 4 := Classical.byContradiction (fun t => c9 h h14 t)
  have h17 : p true 4 5 := Classical.byContradiction (fun t => c19 h h15 t)
  have h18 : ¬ p true 3 6 := fun t => c589 h _x26 _x25 h16 _x29 t _x42
  exact c8076 h _x42 _x37 h5 h12 _x35 h17 h7 h18 _x25 _x41 _x26 h16 _x29
theorem c8425 (_x32 : p true 1 6) (_x9 : p false 1 4) (_x3 : p false 0 3) (_x25 : p true 0 4) (_x13 : p false 2 4) (_x33 : p true 2 3) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h0)
  have h2 : ¬ p true 0 2 := fun t => c205 h _x25 t _x33 _x29 _x32 _x41
  have h3 : ¬ p true 3 5 := fun t => c607 h _x26 _x25 _x41 _x32 _x29 t
  have h4 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h2)
  have h5 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h3)
  exact c92 h _x3 h4 _x13 _x9 h1 h5
theorem c8426 (_x42 : p true 5 6) (_x3 : p false 0 3) (_x37 : ¬ p true 3 4) (_x34 : ¬ p true 2 4) (_x33 : p true 2 3) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 0 4 := fun t => c8421 h t _x37 _x34 _x33 _x41 _x26 _x29
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c4 h h0 t)
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h3 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h4 : ¬ p true 1 2 := fun t => c8423 h t _x42 _x3 _x37 _x34 _x33 _x41 _x26 _x29
  have h5 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h4)
  have h6 : p true 2 5 := Classical.byContradiction (fun t => c8424 h t h5 _x42 _x3 h1 _x37 h2 _x33 _x41 _x26 _x29)
  have h7 : ¬ p true 3 6 := fun t => c729 h _x26 h1 _x41 t _x33 h6
  have h8 : ¬ p true 1 4 := fun t => c133 h _x26 h1 t _x29 _x33 h6
  have h9 : ¬ p true 0 3 := fun t => c677 h h1 t _x33 h6 _x42 _x41
  have h10 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h7)
  have h11 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h8)
  have h12 : ¬ p true 1 6 := fun t => c8425 h t h11 _x3 h1 h2 _x33 _x41 _x26 _x29
  have h13 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h12)
  have h14 : p true 3 5 := Classical.byContradiction (fun t => c1238 h h4 h8 h3 h12 h9 _x37 t h7)
  have h15 : ¬ p false 0 2 := fun t => c212 h _x3 t h2 h11 h13 h10
  have h16 : ¬ p true 0 2 := fun t => c629 h h1 t _x33 h14 _x42 _x41
  exact c2 h h15 h16
theorem c8427 (_x15 : p false 2 6) (_x2 : p false 0 2) (_x11 : p false 1 6) (_x21 : p false 5 6) (_x3 : p false 0 3) (_x16 : p false 3 4) (_x13 : p false 2 4) (_x10 : p false 1 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 1 3 := fun t => c804 h _x10 t _x16 _x13 _x15 _x21
  have h1 : ¬ p false 3 5 := fun t => c856 h _x11 _x10 t _x16 _x13 _x15
  have h2 : ¬ p false 1 4 := fun t => c220 h _x3 _x2 _x15 _x11 t _x16
  have h3 : ¬ p false 0 1 := fun t => c180 h _x3 t _x11 _x15 _x13 _x16
  have h4 : ¬ p false 4 5 := fun t => c668 h _x3 _x2 _x15 _x21 t _x16
  exact c7584 h _x16 h0 _x15 h4 h3 _x3 _x21 _x11 _x29 h2 h1
theorem c8428 (_x2 : p false 0 2) (_x11 : p false 1 6) (_x21 : p false 5 6) (_x3 : p false 0 3) (_x25 : p true 0 4) (_x16 : p false 3 4) (_x13 : p false 2 4) (_x33 : p true 2 3) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h0)
  have h2 : ¬ p false 2 6 := fun t => c8427 h t _x2 _x11 _x21 _x3 _x16 _x13 h1 _x29
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c15 h h2 t)
  have h4 : ¬ p true 3 5 := fun t => c727 h _x26 _x25 _x41 h3 _x33 t
  have h5 : ¬ p true 0 1 := fun t => c157 h _x25 t _x29 _x33 h3 _x41
  have h6 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h4)
  have h7 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h5)
  exact c64 h _x2 h7 h1 h6 _x16 _x13
theorem c8429 (_x17 : p false 3 5) (_x23 : p true 0 2) (_x32 : ¬ p true 1 6) (_x21 : p false 5 6) (_x25 : p true 0 4) (_x37 : ¬ p true 3 4) (_x13 : p false 2 4) (_x33 : p true 2 3) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h2 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h2)
  have h4 : ¬ p false 1 2 := fun t => c754 h h0 t _x13 h1 _x17 _x21
  have h5 : ¬ p false 2 6 := fun t => c856 h h0 h3 _x17 h1 _x13 t
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h h4 t)
  have h7 : p true 2 6 := Classical.byContradiction (fun t => c15 h h5 t)
  have h8 : ¬ p true 0 3 := fun t => c229 h _x25 t _x29 h6 h7 _x41
  have h9 : ¬ p true 3 6 := fun t => c193 h _x25 _x23 h6 _x29 t _x41
  have h10 : ¬ p true 3 5 := fun t => c727 h _x26 _x25 _x41 h7 _x33 t
  have h11 : ¬ p true 0 1 := fun t => c157 h _x25 t _x29 _x33 h7 _x41
  have h12 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h9)
  have h13 : p true 1 4 := Classical.byContradiction (fun t => c1243 h h11 t h2 _x32 h8 _x37 h10 h9)
  have h14 : ¬ p false 2 5 := fun t => c852 h h0 h3 t _x13 h1 h12
  have h15 : ¬ p true 2 5 := fun t => c133 h _x26 _x25 h13 _x29 _x33 t
  exact c14 h h14 h15
theorem c8430 (_x32 : ¬ p true 1 6) (_x21 : p false 5 6) (_x3 : p false 0 3) (_x25 : p true 0 4) (_x37 : ¬ p true 3 4) (_x13 : p false 2 4) (_x33 : p true 2 3) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h1 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h1)
  have h3 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h4 : ¬ p false 0 2 := fun t => c8428 h t h3 _x21 _x3 _x25 h0 _x13 _x33 _x41 _x26 _x29
  have h5 : p true 0 2 := Classical.byContradiction (fun t => c2 h h4 t)
  have h6 : ¬ p false 3 5 := fun t => c8429 h t h5 _x32 _x21 _x25 _x37 _x13 _x33 _x41 _x26 _x29
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6727 h h6 t _x29)
  have h8 : ¬ p true 1 2 := fun t => c8418 h h6 _x21 t _x3 h0 h2 _x29
  have h9 : ¬ p false 1 2 := fun t => c244 h h7 _x3 h0 _x13 t h3
  exact c7 h h9 h8
theorem c8431 (_x3 : p false 0 3) (_x37 : ¬ p true 3 4) (_x34 : ¬ p true 2 4) (_x33 : p true 2 3) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 0 4 := fun t => c8421 h t _x37 _x34 _x33 _x41 _x26 _x29
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c4 h h0 t)
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h4 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h5 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h4)
  have h6 : ¬ p true 5 6 := fun t => c8426 h t _x3 _x37 _x34 _x33 _x41 _x26 _x29
  have h7 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h6)
  have h8 : p true 1 6 := Classical.byContradiction (fun t => c8430 h t h7 _x3 h1 _x37 h3 _x33 _x41 _x26 _x29)
  have h9 : ¬ p true 0 2 := fun t => c205 h h1 t _x33 _x29 h8 _x41
  have h10 : ¬ p true 3 5 := fun t => c607 h _x26 h1 _x41 h8 _x29 t
  have h11 : ¬ p false 1 4 := fun t => c8425 h h8 t _x3 h1 h3 _x33 _x41 _x26 _x29
  have h12 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h9)
  have h13 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h10)
  have h14 : p true 1 4 := Classical.byContradiction (fun t => c9 h h11 t)
  have h15 : ¬ p false 0 6 := fun t => c634 h t h12 h3 h2 h13 h7
  have h16 : ¬ p false 0 1 := fun t => c64 h h12 t h5 h13 h2 h3
  have h17 : ¬ p true 2 5 := fun t => c133 h _x26 h1 h14 _x29 _x33 t
  have h18 : p true 0 6 := Classical.byContradiction (fun t => c6 h h15 t)
  have h19 : p true 0 1 := Classical.byContradiction (fun t => c1 h h16 t)
  have h20 : ¬ p true 2 6 := fun t => c253 h h18 h1 h14 _x29 _x33 t
  have h21 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h20)
  have h22 : ¬ p false 4 5 := fun t => c668 h _x3 h12 h21 h7 t h2
  have h23 : p true 4 5 := Classical.byContradiction (fun t => c19 h h22 t)
  have h24 : ¬ p true 3 6 := fun t => c511 h _x26 h19 _x29 t _x41 h23
  have h25 : ¬ p true 0 3 := fun t => c559 h _x26 t _x29 h8 _x41 h23
  exact c8040 h _x34 h23 h9 h17 h25 _x37 h19 h10 h24 _x41 _x26
theorem c8432 (_x32 : p true 1 6) (_x37 : ¬ p true 3 4) (_x34 : ¬ p true 2 4) (_x33 : p true 2 3) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 0 3 := fun t => c8431 h t _x37 _x34 _x33 _x41 _x26 _x29
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c3 h h0 t)
  have h2 : ¬ p false 0 4 := fun t => c8421 h t _x37 _x34 _x33 _x41 _x26 _x29
  have h3 : p true 0 4 := Classical.byContradiction (fun t => c4 h h2 t)
  have h4 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h5 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h6 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h7 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h6)
  have h8 : ¬ p true 0 2 := fun t => c205 h h3 t _x33 _x29 _x32 _x41
  have h9 : ¬ p true 3 5 := fun t => c607 h _x26 h3 _x41 _x32 _x29 t
  have h10 : ¬ p true 4 5 := fun t => c559 h _x26 h1 _x29 _x32 _x41 t
  have h11 : ¬ p true 1 2 := fun t => c237 h h3 h1 _x33 t _x32 _x41
  have h12 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h8)
  have h13 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h9)
  have h14 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h10)
  have h15 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h11)
  have h16 : ¬ p false 0 1 := fun t => c64 h h12 t h7 h13 h4 h5
  have h17 : p true 0 1 := Classical.byContradiction (fun t => c1 h h16 t)
  have h18 : ¬ p true 2 6 := fun t => c157 h h3 h17 _x29 _x33 t _x41
  have h19 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h18)
  have h20 : p true 5 6 := Classical.byContradiction (fun t => c1547 h h8 h11 _x34 h18 h6 h9 h10 t)
  have h21 : ¬ p false 1 6 := fun t => c856 h t h7 h13 h4 h5 h19
  have h22 : ¬ p false 3 6 := fun t => c778 h h7 h15 h19 t h4 h14
  have h23 : ¬ p false 4 6 := fun t => c782 h h7 h15 h19 t h4 h13
  have h24 : ¬ p true 1 4 := fun t => c553 h _x26 h1 _x29 t _x41 h20
  have h25 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h24)
  have h26 : ¬ p false 0 5 := fun t => c74 h t h12 h15 h25 h4 h13
  have h27 : ¬ p false 5 6 := fun t => c786 h h25 h15 h19 t h13 h4
  exact c1118 h h16 h0 h2 h26 h21 h22 h23 h27
theorem c8433 (_x17 : p false 3 5) (_x2 : p false 0 2) (_x11 : p false 1 6) (_x25 : p true 0 4) (_x16 : p false 3 4) (_x13 : p false 2 4) (_x33 : p true 2 3) (_x10 : p false 1 5) (_x41 : p true 4 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 0 1 := fun t => c64 h _x2 t _x10 _x17 _x16 _x13
  have h1 : ¬ p false 2 6 := fun t => c856 h _x11 _x10 _x17 _x16 _x13 t
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h h0 t)
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c15 h h1 t)
  exact c157 h _x25 h2 _x29 _x33 h3 _x41
theorem c8434 (_x42 : p true 5 6) (_x23 : ¬ p true 0 2) (_x37 : ¬ p true 3 4) (_x34 : ¬ p true 2 4) (_x33 : p true 2 3) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 0 4 := fun t => c8421 h t _x37 _x34 _x33 _x41 _x26 _x29
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c4 h h0 t)
  have h2 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h2)
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h5 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h6 : ¬ p true 1 6 := fun t => c8432 h t _x37 _x34 _x33 _x41 _x26 _x29
  have h7 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h6)
  have h8 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h9 : ¬ p false 3 5 := fun t => c8433 h t h8 h7 h1 h5 h4 _x33 h3 _x41 _x29
  have h10 : p true 3 5 := Classical.byContradiction (fun t => c17 h h9 t)
  have h11 : ¬ p true 2 6 := fun t => c727 h _x26 h1 _x41 t _x33 h10
  have h12 : ¬ p false 0 3 := fun t => c8431 h t _x37 _x34 _x33 _x41 _x26 _x29
  have h13 : p true 0 3 := Classical.byContradiction (fun t => c3 h h12 t)
  have h14 : ¬ p true 1 4 := fun t => c553 h _x26 h13 _x29 t _x41 _x42
  have h15 : ¬ p true 2 5 := fun t => c677 h h1 h13 _x33 t _x42 _x41
  have h16 : ¬ p true 0 1 := fun t => c509 h h1 t _x29 h10 _x42 _x41
  exact c1193 h h16 h14 h2 h6 _x23 _x34 h15 h11
theorem c8435 (_x23 : ¬ p true 0 2) (_x37 : ¬ p true 3 4) (_x34 : ¬ p true 2 4) (_x33 : p true 2 3) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 1 6 := fun t => c8432 h t _x37 _x34 _x33 _x41 _x26 _x29
  have h1 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h0)
  have h2 : ¬ p false 0 3 := fun t => c8431 h t _x37 _x34 _x33 _x41 _x26 _x29
  have h3 : ¬ p false 0 4 := fun t => c8421 h t _x37 _x34 _x33 _x41 _x26 _x29
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c4 h h3 t)
  have h5 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h6 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h7 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h8 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h7)
  have h9 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h10 : ¬ p false 3 5 := fun t => c8433 h t h9 h1 h4 h5 h6 _x33 h8 _x41 _x29
  have h11 : p true 3 5 := Classical.byContradiction (fun t => c17 h h10 t)
  have h12 : p false 0 6 := Classical.byContradiction (fun t => c6727 h h10 t _x29)
  have h13 : ¬ p false 4 5 := fun t => c446 h h12 h9 h6 t h8 h1
  have h14 : ¬ p false 1 3 := fun t => c214 h h12 h9 h6 h5 t h1
  have h15 : ¬ p true 5 6 := fun t => c8434 h t _x23 _x37 _x34 _x33 _x41 _x26 _x29
  have h16 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h15)
  have h17 : ¬ p false 1 4 := fun t => c442 h h12 h9 h6 t h8 h16
  have h18 : p true 1 4 := Classical.byContradiction (fun t => c9 h h17 t)
  have h19 : ¬ p true 1 2 := fun t => c7932 h t _x29 h17 h10
  have h20 : ¬ p true 2 5 := fun t => c133 h _x26 h4 h18 _x29 _x33 t
  have h21 : ¬ p true 0 6 := fun t => c615 h t _x26 h11 _x29 h18 _x41
  have h22 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h19)
  have h23 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h20)
  have h24 : p true 3 6 := Classical.byContradiction (fun t => c1600 h _x23 h19 _x34 h20 h21 h0 t h15)
  have h25 : ¬ p false 3 6 := fun t => c756 h h8 h22 h6 h5 t h16
  have h26 : ¬ p true 0 1 := fun t => c523 h _x26 t h18 _x41 h24 h11
  have h27 : p false 4 6 := Classical.byContradiction (fun t => c1624 h h2 h14 h10 h25 h3 h17 h13 t)
  have h28 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h26)
  exact c406 h h12 h28 h8 h23 h6 h27
theorem c8436 (_x42 : ¬ p true 5 6) (_x22 : ¬ p true 0 1) (_x23 : p true 0 2) (_x32 : ¬ p true 1 6) (_x25 : p true 0 4) (_x37 : ¬ p true 3 4) (_x13 : p false 2 4) (_x33 : p true 2 3) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h1 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h1)
  have h3 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h4 : ¬ p false 3 5 := fun t => c8429 h t _x23 _x32 h3 _x25 _x37 _x13 _x33 _x41 _x26 _x29
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17 h h4 t)
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6727 h h4 t _x29)
  have h7 : ¬ p true 2 6 := fun t => c727 h _x26 _x25 _x41 t _x33 h5
  have h8 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h7)
  have h9 : ¬ p false 4 5 := fun t => c410 h h6 h0 h2 t _x13 h8
  have h10 : p true 4 5 := Classical.byContradiction (fun t => c19 h h9 t)
  have h11 : ¬ p true 1 4 := fun t => c83 h _x26 _x23 _x33 _x29 t h10
  have h12 : ¬ p true 1 2 := fun t => c73 h _x25 _x23 t _x29 h5 h10
  have h13 : ¬ p true 3 6 := fun t => c631 h _x26 _x23 _x33 t _x41 h10
  have h14 : ¬ p true 0 6 := fun t => c627 h t _x23 _x33 h5 h10 _x41
  exact c1400 h _x22 h12 h11 h1 h14 h7 h13 _x42
theorem c8437 (_x22 : ¬ p true 0 1) (_x23 : p true 0 2) (_x32 : ¬ p true 1 6) (_x3 : ¬ p false 0 3) (_x4 : ¬ p false 0 4) (_x37 : ¬ p true 3 4) (_x13 : p false 2 4) (_x33 : p true 2 3) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h4 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h5 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h4)
  have h6 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h7 : p true 5 6 := Classical.byContradiction (fun t => c8436 h t _x22 _x23 _x32 h2 _x37 _x13 _x33 _x41 _x26 _x29)
  have h8 : ¬ p true 2 5 := fun t => c677 h h2 h1 _x33 t h7 _x41
  have h9 : ¬ p true 3 5 := fun t => c629 h h2 _x23 _x33 t h7 _x41
  have h10 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h8)
  have h11 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h9)
  have h12 : ¬ p false 3 6 := fun t => c852 h h0 h5 h10 _x13 h3 t
  have h13 : ¬ p false 0 2 := fun t => c64 h t h6 h5 h11 h3 _x13
  have h14 : ¬ p false 5 6 := fun t => c8429 h h11 _x23 _x32 t h2 _x37 _x13 _x33 _x41 _x26 _x29
  have h15 : ¬ p false 2 6 := fun t => c856 h h0 h5 h11 h3 _x13 t
  have h16 : p true 3 6 := Classical.byContradiction (fun t => c18 h h12 t)
  have h17 : ¬ p true 1 2 := fun t => c193 h h2 _x23 t _x29 h16 _x41
  have h18 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h17)
  have h19 : ¬ p false 4 6 := fun t => c766 h h0 h18 h10 h11 h3 t
  have h20 : ¬ p false 0 5 := fun t => c26 h t h6 h18 _x13 h3 h11
  exact c1112 h h13 _x3 _x4 h20 h15 h12 h19 h14
theorem c8438 (_x1 : p false 0 1) (_x21 : p false 5 6) (_x6 : p false 0 6) (_x15 : p false 2 6) (_x22 : p true 0 1) (_x23 : p true 0 2) (_x25 : p true 0 4) (_x13 : p false 2 4) (_x33 : p true 2 3) (_x10 : p false 1 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 4 5 := fun t => c410 h _x6 _x1 _x10 t _x13 _x15
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c19 h h0 t)
  have h2 : ¬ p true 1 4 := fun t => c83 h _x26 _x23 _x33 _x29 t h1
  have h3 : ¬ p true 2 5 := fun t => c37 h _x25 _x22 _x29 _x33 t h1
  have h4 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h2)
  have h5 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h3)
  exact c394 h _x6 _x1 h4 _x13 h5 _x21
theorem c8439 (_x18 : ¬ p false 3 6) (_x8 : ¬ p false 1 3) (_x17 : ¬ p false 3 5) (_x22 : p true 0 1) (_x23 : p true 0 2) (_x11 : p false 1 6) (_x4 : ¬ p false 0 4) (_x13 : p false 2 4) (_x33 : p true 2 3) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h0)
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h3 : ¬ p true 2 6 := fun t => c157 h h2 _x22 _x29 _x33 t _x41
  have h4 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h3)
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h7 : ¬ p true 5 6 := fun t => c629 h h2 _x23 _x33 h6 t _x41
  have h8 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h7)
  have h9 : ¬ p false 0 1 := fun t => c8438 h t h8 h5 h4 _x22 _x23 h2 _x13 _x33 h1 _x26 _x29
  have h10 : ¬ p false 2 3 := fun t => c5792 h t _x29 h6 _x23
  have h11 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h12 : ¬ p true 4 5 := fun t => c631 h _x26 _x23 _x33 h11 _x41 t
  have h13 : ¬ p true 1 2 := fun t => c193 h h2 _x23 t _x29 h11 _x41
  have h14 : ¬ p true 1 4 := fun t => c523 h _x26 _x22 t _x41 h11 h6
  have h15 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h12)
  have h16 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h13)
  have h17 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h14)
  have h18 : ¬ p false 0 2 := fun t => c446 h h5 t _x13 h15 h1 _x11
  have h19 : ¬ p false 0 5 := fun t => c498 h h5 t h15 h17 h16 h4
  exact c984 h h9 h18 _x4 h19 _x8 h10 _x17 _x18
theorem c8440 (_x37 : ¬ p true 3 4) (_x34 : ¬ p true 2 4) (_x33 : p true 2 3) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h1)
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h4 : ¬ p false 0 4 := fun t => c8421 h t _x37 _x34 _x33 _x41 _x26 _x29
  have h5 : p true 0 4 := Classical.byContradiction (fun t => c4 h h4 t)
  have h6 : ¬ p false 0 3 := fun t => c8431 h t _x37 _x34 _x33 _x41 _x26 _x29
  have h7 : p true 0 3 := Classical.byContradiction (fun t => c3 h h6 t)
  have h8 : ¬ p true 1 6 := fun t => c8432 h t _x37 _x34 _x33 _x41 _x26 _x29
  have h9 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h8)
  have h10 : p true 0 2 := Classical.byContradiction (fun t => c8435 h t _x37 _x34 _x33 _x41 _x26 _x29)
  have h11 : p true 0 1 := Classical.byContradiction (fun t => c8437 h t h10 h8 h6 h4 _x37 h0 _x33 _x41 _x26 _x29)
  have h12 : ¬ p true 2 6 := fun t => c157 h h5 h11 _x29 _x33 t _x41
  have h13 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h12)
  have h14 : ¬ p false 3 5 := fun t => c856 h h9 h2 t h3 h0 h13
  have h15 : p true 3 5 := Classical.byContradiction (fun t => c17 h h14 t)
  have h16 : ¬ p true 5 6 := fun t => c629 h h5 h10 _x33 h15 t _x41
  have h17 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h16)
  have h18 : ¬ p false 1 3 := fun t => c804 h h2 t h3 h0 h13 h17
  have h19 : p false 3 6 := Classical.byContradiction (fun t => c8439 h t h18 h14 h11 h10 h9 h4 h0 _x33 _x41 _x26 _x29)
  have h20 : ¬ p false 1 2 := fun t => c756 h h2 t h0 h3 h19 h17
  have h21 : ¬ p false 2 5 := fun t => c852 h h9 h2 t h0 h3 h19
  have h22 : p true 1 2 := Classical.byContradiction (fun t => c7 h h20 t)
  have h23 : ¬ p true 1 4 := fun t => c8100 h h15 h10 h20 t h5 _x41 _x26 _x29
  have h24 : p true 2 5 := Classical.byContradiction (fun t => c14 h h21 t)
  exact c8403 h h12 h16 h11 h23 h10 h15 h22 h24 h7 _x37 _x34 _x33 _x41 _x26 _x29
theorem c8441 (_x35 : p true 2 5) (_x4 : ¬ p false 0 4) (_x1 : ¬ p false 0 1) (_x12 : ¬ p false 2 3) (_x6 : p false 0 6) (_x22 : p true 0 1) (_x25 : p true 0 4) (_x21 : p false 5 6) (_x11 : p false 1 6) (_x34 : ¬ p true 2 4) (_x33 : p true 2 3) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 2 6 := fun t => c157 h _x25 _x22 _x29 _x33 t _x41
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h0)
  have h2 : p true 3 4 := Classical.byContradiction (fun t => c8440 h t _x34 _x33 _x41 _x26 _x29)
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h4 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h5 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h4)
  have h6 : ¬ p true 1 4 := fun t => c51 h _x26 _x22 t h2 _x33 _x35
  have h7 : ¬ p true 3 6 := fun t => c729 h _x26 _x25 _x41 t _x33 _x35
  have h8 : ¬ p true 4 5 := fun t => c37 h _x25 _x22 _x29 _x33 _x35 t
  have h9 : ¬ p true 1 2 := fun t => c139 h _x26 _x25 h2 _x29 t _x35
  have h10 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h6)
  have h11 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h7)
  have h12 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h8)
  have h13 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h9)
  have h14 : ¬ p false 0 5 := fun t => c492 h _x6 t h5 h10 h3 h1
  have h15 : ¬ p false 0 2 := fun t => c442 h _x6 t h3 h10 h5 _x21
  have h16 : ¬ p false 1 3 := fun t => c818 h h5 t h11 h1 h3 h12
  have h17 : ¬ p false 3 4 := fun t => c778 h h5 h13 h1 h11 t h12
  exact c5845 h h16 h13 h17 h15 h12 _x4 h14 _x1 h3 _x11 _x12
theorem c8442 (_x16 : ¬ p false 3 4) (_x2 : ¬ p false 0 2) (_x5 : ¬ p false 0 5) (_x9 : p false 1 4) (_x14 : p false 2 5) (_x4 : ¬ p false 0 4) (_x1 : ¬ p false 0 1) (_x12 : ¬ p false 2 3) (_x17 : ¬ p false 3 5) (_x21 : p false 5 6) (_x13 : p false 2 4) : False := by
  have h0 : p false 3 6 := Classical.byContradiction (fun t => c982 h _x1 _x2 _x4 _x5 _x12 _x16 _x17 t)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c986 h _x1 _x2 _x4 _x5 t _x12 _x16 _x17)
  exact c824 h _x9 h1 h0 _x21 _x14 _x13
theorem c8443 (_x16 : p false 3 4) (_x14 : p false 2 5) (_x4 : ¬ p false 0 4) (_x17 : ¬ p false 3 5) (_x15 : p false 2 6) (_x22 : p true 0 1) (_x21 : p false 5 6) (_x23 : p true 0 2) (_x11 : p false 1 6) (_x13 : p false 2 4) (_x33 : p true 2 3) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h0)
  have h2 : ¬ p false 1 3 := fun t => c804 h h1 t _x16 _x13 _x15 _x21
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c8439 h t h2 _x17 _x22 _x23 _x11 _x4 _x13 _x33 _x41 _x26 _x29)
  exact c852 h _x11 h1 _x14 _x13 _x16 h3
theorem c8444 (_x9 : p false 1 4) (_x8 : ¬ p false 1 3) (_x16 : ¬ p false 3 4) (_x4 : ¬ p false 0 4) (_x1 : ¬ p false 0 1) (_x12 : ¬ p false 2 3) (_x6 : p false 0 6) (_x17 : ¬ p false 3 5) (_x15 : p false 2 6) (_x21 : p false 5 6) (_x13 : p false 2 4) (_x10 : p false 1 5) : False := by
  have h0 : ¬ p false 0 5 := fun t => c492 h _x6 t _x10 _x9 _x13 _x15
  have h1 : ¬ p false 0 2 := fun t => c442 h _x6 t _x13 _x9 _x10 _x21
  exact c986 h _x1 h1 _x4 h0 _x8 _x12 _x16 _x17
theorem c8445 (_x8 : ¬ p false 1 3) (_x16 : ¬ p false 3 4) (_x4 : ¬ p false 0 4) (_x1 : ¬ p false 0 1) (_x17 : ¬ p false 3 5) (_x15 : p false 2 6) (_x25 : p true 0 4) (_x21 : p false 5 6) (_x23 : p true 0 2) (_x11 : p false 1 6) (_x13 : p false 2 4) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : ¬ p false 2 3 := fun t => c5792 h t _x29 h0 _x23
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h3 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h4 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h3)
  have h5 : ¬ p false 1 4 := fun t => c8444 h t _x8 _x16 _x4 _x1 h1 h2 _x17 _x15 _x21 _x13 h4
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c9 h h5 t)
  have h7 : ¬ p true 4 5 := fun t => c7804 h _x23 t _x26 _x29 h6 h0
  have h8 : p false 1 2 := Classical.byContradiction (fun t => c8100 h h0 _x23 t h6 _x25 _x41 _x26 _x29)
  have h9 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h7)
  have h10 : ¬ p false 0 5 := fun t => c500 h h2 t h9 _x13 h8 _x11
  have h11 : ¬ p false 0 2 := fun t => c446 h h2 t _x13 h9 h4 _x11
  exact c5845 h _x8 h8 _x16 h11 h9 _x4 h10 _x1 _x13 _x11 h1
theorem c8446 (_x30 : p true 1 4) (_x8 : p false 1 3) (_x38 : p true 3 5) (_x15 : p false 2 6) (_x22 : p true 0 1) (_x23 : p true 0 2) (_x13 : p false 2 4) (_x33 : p true 2 3) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h0)
  have h2 : ¬ p true 4 5 := fun t => c7804 h _x23 t _x26 _x29 _x30 _x38
  have h3 : ¬ p true 3 6 := fun t => c177 h _x23 _x22 _x30 _x41 t _x33
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h2)
  have h5 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h3)
  exact c818 h h1 _x8 h5 _x15 _x13 h4
theorem c8447 (_x4 : ¬ p false 0 4) (_x17 : ¬ p false 3 5) (_x22 : p true 0 1) (_x25 : p true 0 4) (_x23 : p true 0 2) (_x11 : p false 1 6) (_x34 : ¬ p true 2 4) (_x33 : p true 2 3) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h0)
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h3 : ¬ p true 2 6 := fun t => c157 h _x25 _x22 _x29 _x33 t _x41
  have h4 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h3)
  have h5 : p true 3 4 := Classical.byContradiction (fun t => c8440 h t _x34 _x33 _x41 _x26 _x29)
  have h6 : ¬ p true 5 6 := fun t => c625 h _x26 _x23 _x33 h5 _x41 t
  have h7 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h6)
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h9 : ¬ p false 0 1 := fun t => c8438 h t h7 h8 h4 _x22 _x23 _x25 h2 _x33 h1 _x26 _x29
  have h10 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h11 : ¬ p false 2 3 := fun t => c5792 h t _x29 h10 _x23
  have h12 : ¬ p true 2 5 := fun t => c8441 h t _x4 h9 h11 h8 _x22 _x25 h7 _x11 _x34 _x33 _x41 _x26 _x29
  have h13 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h12)
  have h14 : ¬ p false 3 4 := fun t => c8443 h t h13 _x4 _x17 h4 _x22 h7 _x23 _x11 h2 _x33 _x41 _x26 _x29
  have h15 : p false 1 3 := Classical.byContradiction (fun t => c8445 h t h14 _x4 h9 _x17 h4 _x25 h7 _x23 _x11 h2 _x41 _x26 _x29)
  have h16 : ¬ p true 1 4 := fun t => c8446 h t h15 h10 h4 _x22 _x23 h2 _x33 _x41 _x26 _x29
  have h17 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h16)
  have h18 : ¬ p false 0 5 := fun t => c492 h h8 t h1 h17 h2 h4
  have h19 : ¬ p false 0 2 := fun t => c442 h h8 t h2 h17 h1 h7
  have h20 : ¬ p false 3 6 := fun t => c824 h h17 h15 t h7 h13 h2
  exact c982 h h9 h19 _x4 h18 h11 h14 _x17 h20
theorem c8448 (_x17 : ¬ p false 3 5) (_x22 : p true 0 1) (_x25 : p true 0 4) (_x23 : p true 0 2) (_x11 : p false 1 6) (_x34 : ¬ p true 2 4) (_x33 : p true 2 3) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 4 := Classical.byContradiction (fun t => c8440 h t _x34 _x33 _x41 _x26 _x29)
  have h1 : ¬ p true 5 6 := fun t => c625 h _x26 _x23 _x33 h0 _x41 t
  have h2 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h1)
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h4 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h5 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h4)
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h8 : p false 0 4 := Classical.byContradiction (fun t => c8447 h t _x17 _x22 _x25 _x23 _x11 _x34 _x33 _x41 _x26 _x29)
  have h9 : ¬ p false 1 2 := fun t => c474 h h7 h8 h3 t h5 h2
  have h10 : ¬ p false 2 5 := fun t => c5827 h h8 h7 t h3 _x11 _x25 h0 _x29 _x23 h6
  have h11 : p true 1 2 := Classical.byContradiction (fun t => c7 h h9 t)
  have h12 : p true 2 5 := Classical.byContradiction (fun t => c14 h h10 t)
  exact c139 h _x26 _x25 h0 _x29 h11 h12
theorem c8449 (_x35 : p true 2 5) (_x17 : p false 3 5) (_x22 : p true 0 1) (_x25 : p true 0 4) (_x37 : p true 3 4) (_x33 : p true 2 3) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 2 6 := fun t => c157 h _x25 _x22 _x29 _x33 t _x41
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h0)
  have h2 : ¬ p true 1 4 := fun t => c51 h _x26 _x22 t _x37 _x33 _x35
  have h3 : ¬ p true 3 6 := fun t => c729 h _x26 _x25 _x41 t _x33 _x35
  have h4 : ¬ p true 4 5 := fun t => c37 h _x25 _x22 _x29 _x33 _x35 t
  have h5 : ¬ p true 1 2 := fun t => c139 h _x26 _x25 _x37 _x29 t _x35
  have h6 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h2)
  have h7 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h3)
  have h8 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h4)
  have h9 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h5)
  exact c780 h h6 h9 h1 h7 _x17 h8
theorem c8451 (_x4 : p false 0 4) (_x14 : p false 2 5) (_x17 : p false 3 5) (_x15 : p false 2 6) (_x21 : p false 5 6) (_x23 : p true 0 2) (_x11 : p false 1 6) (_x13 : p false 2 4) (_x33 : p true 2 3) (_x10 : p false 1 5) (_x41 : p true 4 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 3 4 := fun t => c856 h _x11 _x10 _x17 t _x13 _x15
  have h1 : ¬ p false 0 1 := fun t => c414 h _x4 t _x10 _x21 _x15 _x13
  have h2 : ¬ p false 0 5 := fun t => c480 h t _x4 _x13 _x15 _x11 _x10
  have h3 : ¬ p false 0 6 := fun t => c478 h t _x4 _x13 _x14 _x10 _x11
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c6 h h3 t)
  have h5 : ¬ p false 0 2 := fun t => c6088 h _x4 t _x14 _x10 _x11 _x21 _x33 _x23 h4 _x29
  have h6 : ¬ p true 1 4 := fun t => c203 h h4 _x23 _x33 _x29 t _x41
  have h7 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h6)
  have h8 : ¬ p false 3 6 := fun t => c832 h _x10 h7 _x13 _x15 t _x17
  have h9 : ¬ p false 1 3 := fun t => c816 h h7 t _x17 _x21 _x15 _x13
  have h10 : ¬ p false 2 3 := fun t => c826 h _x11 h7 _x13 t _x17 _x21
  exact c975 h h1 h5 h2 h3 h9 h10 h0 h8
theorem c8452 (_x1 : ¬ p false 0 1) (_x6 : ¬ p false 0 6) (_x12 : ¬ p false 2 3) (_x8 : ¬ p false 1 3) (_x9 : p false 1 4) (_x19 : p false 4 5) (_x18 : ¬ p false 3 6) (_x4 : ¬ p false 0 4) (_x16 : ¬ p false 3 4) (_x15 : p false 2 6) (_x11 : p false 1 6) : False := by
  have h0 : p false 0 2 := Classical.byContradiction (fun t => c980 h _x1 t _x4 _x6 _x8 _x12 _x16 _x18)
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c970 h _x1 _x4 t _x6 _x8 _x12 _x16 _x18)
  exact c458 h h1 h0 _x15 _x11 _x9 _x19
theorem c8453 (_x6 : ¬ p false 0 6) (_x12 : ¬ p false 2 3) (_x8 : ¬ p false 1 3) (_x9 : p false 1 4) (_x19 : p false 4 5) (_x18 : ¬ p false 3 6) (_x4 : ¬ p false 0 4) (_x16 : ¬ p false 3 4) (_x15 : p false 2 6) (_x21 : p false 5 6) (_x11 : p false 1 6) (_x13 : p false 2 4) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c8452 h t _x6 _x12 _x8 _x9 _x19 _x18 _x4 _x16 _x15 _x11)
  have h1 : ¬ p false 0 2 := fun t => c428 h t h0 _x11 _x21 _x19 _x13
  have h2 : ¬ p false 0 5 := fun t => c418 h t h0 _x11 _x15 _x13 _x19
  exact c965 h h1 _x4 h2 _x6 _x8 _x12 _x16 _x18
theorem c8454 (_x18 : ¬ p false 3 6) (_x4 : ¬ p false 0 4) (_x17 : p false 3 5) (_x22 : p true 0 1) (_x25 : p true 0 4) (_x21 : p false 5 6) (_x23 : p true 0 2) (_x11 : p false 1 6) (_x13 : p false 2 4) (_x33 : p true 2 3) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h0)
  have h2 : ¬ p true 2 6 := fun t => c157 h _x25 _x22 _x29 _x33 t _x41
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h2)
  have h4 : ¬ p false 3 4 := fun t => c856 h _x11 h1 _x17 t _x13 h3
  have h5 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h6 : ¬ p true 4 5 := fun t => c631 h _x26 _x23 _x33 h5 _x41 t
  have h7 : ¬ p true 1 2 := fun t => c193 h _x25 _x23 t _x29 h5 _x41
  have h8 : ¬ p true 1 4 := fun t => c177 h _x23 _x22 t _x41 h5 _x33
  have h9 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h6)
  have h10 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h7)
  have h11 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h8)
  have h12 : ¬ p false 1 3 := fun t => c814 h _x11 t _x17 h9 _x13 h3
  have h13 : ¬ p false 2 3 := fun t => c844 h _x11 h11 h9 _x17 t h3
  have h14 : p false 0 6 := Classical.byContradiction (fun t => c8453 h t h13 h12 h11 h9 _x18 _x4 h4 h3 _x21 _x11 _x13)
  have h15 : ¬ p false 0 1 := fun t => c8438 h t _x21 h14 h3 _x22 _x23 _x25 _x13 _x33 h1 _x26 _x29
  have h16 : ¬ p false 0 2 := fun t => c446 h h14 t _x13 h9 h1 _x11
  have h17 : ¬ p false 0 5 := fun t => c498 h h14 t h9 h11 h10 h3
  exact c5845 h h12 h10 h4 h16 h9 _x4 h17 h15 _x13 _x11 h13
theorem c8455 (_x22 : p true 0 1) (_x25 : p true 0 4) (_x23 : p true 0 2) (_x32 : ¬ p true 1 6) (_x34 : ¬ p true 2 4) (_x33 : p true 2 3) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 4 := Classical.byContradiction (fun t => c8440 h t _x34 _x33 _x41 _x26 _x29)
  have h1 : ¬ p true 5 6 := fun t => c625 h _x26 _x23 _x33 h0 _x41 t
  have h2 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h1)
  have h3 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h5 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h6 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h5)
  have h7 : ¬ p true 2 6 := fun t => c157 h _x25 _x22 _x29 _x33 t _x41
  have h8 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h7)
  have h9 : p false 3 5 := Classical.byContradiction (fun t => c8448 h t _x22 _x25 _x23 h3 _x34 _x33 _x41 _x26 _x29)
  have h10 : ¬ p true 2 5 := fun t => c8449 h t h9 _x22 _x25 h0 _x33 _x41 _x26 _x29
  have h11 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h10)
  have h12 : ¬ p false 0 4 := fun t => c8451 h t h11 h9 h8 h2 _x23 h3 h4 _x33 h6 _x41 _x29
  have h13 : p false 3 6 := Classical.byContradiction (fun t => c8454 h t h12 h9 _x22 _x25 h2 _x23 h3 h4 _x33 _x41 _x26 _x29)
  have h14 : ¬ p false 1 4 := fun t => c832 h h6 t h4 h8 h13 h9
  have h15 : p true 1 4 := Classical.byContradiction (fun t => c9 h h14 t)
  have h16 : ¬ p true 3 6 := fun t => c177 h _x23 _x22 h15 _x41 t _x33
  have h17 : ¬ p true 0 6 := fun t => c203 h t _x23 _x33 _x29 h15 _x41
  have h18 : ¬ p true 4 5 := fun t => c83 h _x26 _x23 _x33 _x29 h15 t
  have h19 : p true 3 5 := Classical.byContradiction (fun t => c1891 h h5 h10 t h18 h17 _x32 h7 h16)
  have h20 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h18)
  have h21 : p false 1 2 := Classical.byContradiction (fun t => c8100 h h19 _x23 t h15 _x25 _x41 _x26 _x29)
  exact c758 h h3 h21 h4 h20 h9 h13
theorem c8456 (_x30 : p true 1 4) (_x15 : p false 2 6) (_x1 : p false 0 1) (_x23 : p true 0 2) (_x13 : p false 2 4) (_x33 : p true 2 3) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h0)
  have h2 : ¬ p true 0 6 := fun t => c203 h t _x23 _x33 _x29 _x30 _x41
  have h3 : ¬ p true 4 5 := fun t => c83 h _x26 _x23 _x33 _x29 _x30 t
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h2)
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h3)
  exact c410 h h4 _x1 h1 h5 _x13 _x15
theorem c8457 (_x15 : p false 2 6) (_x14 : p false 2 5) (_x17 : p false 3 5) (_x1 : p false 0 1) (_x21 : p false 5 6) (_x23 : p true 0 2) (_x11 : p false 1 6) (_x13 : p false 2 4) (_x33 : p true 2 3) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 0 4 := fun t => c426 h t _x1 _x11 _x21 _x14 _x13
  have h1 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h1)
  have h3 : ¬ p false 3 4 := fun t => c856 h _x11 h2 _x17 t _x13 _x15
  have h4 : ¬ p true 1 4 := fun t => c8456 h t _x15 _x1 _x23 _x13 _x33 _x41 _x26 _x29
  have h5 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h4)
  have h6 : ¬ p false 3 6 := fun t => c832 h h2 h5 _x13 _x15 t _x17
  have h7 : ¬ p false 1 3 := fun t => c816 h h5 t _x17 _x21 _x15 _x13
  have h8 : ¬ p false 2 3 := fun t => c826 h _x11 h5 _x13 t _x17 _x21
  have h9 : ¬ p false 0 6 := fun t => c394 h t _x1 h5 _x13 _x14 _x21
  have h10 : p true 3 6 := Classical.byContradiction (fun t => c18 h h6 t)
  have h11 : ¬ p false 4 5 := fun t => c8453 h h9 h8 h7 h5 t h6 h0 h3 _x15 _x21 _x11 _x13
  have h12 : ¬ p true 4 5 := fun t => c631 h _x26 _x23 _x33 h10 _x41 t
  exact c19 h h11 h12
theorem c8458 (_x39 : p true 3 6) (_x38 : ¬ p true 3 5) (_x36 : p true 2 6) (_x22 : ¬ p true 0 1) (_x25 : p true 0 4) (_x42 : ¬ p true 5 6) (_x23 : p true 0 2) (_x32 : ¬ p true 1 6) (_x33 : p true 2 3) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 4 5 := fun t => c631 h _x26 _x23 _x33 _x39 _x41 t
  have h1 : ¬ p true 2 5 := fun t => c729 h _x26 _x25 _x41 _x39 _x33 t
  have h2 : ¬ p true 1 2 := fun t => c193 h _x25 _x23 t _x29 _x39 _x41
  have h3 : ¬ p true 1 4 := fun t => c223 h _x25 _x23 _x36 _x39 _x29 t
  exact c1347 h _x22 h2 h3 _x32 h1 _x38 h0 _x42
theorem c8459 (_x14 : p false 2 5) (_x17 : p false 3 5) (_x25 : p true 0 4) (_x23 : p true 0 2) (_x32 : ¬ p true 1 6) (_x34 : ¬ p true 2 4) (_x33 : p true 2 3) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 1 := fun t => c8455 h t _x25 _x23 _x32 _x34 _x33 _x41 _x26 _x29
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h0)
  have h2 : p true 3 4 := Classical.byContradiction (fun t => c8440 h t _x34 _x33 _x41 _x26 _x29)
  have h3 : ¬ p true 5 6 := fun t => c625 h _x26 _x23 _x33 h2 _x41 t
  have h4 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h3)
  have h5 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h6 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h7 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h8 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h7)
  have h9 : ¬ p false 0 4 := fun t => c426 h t h1 h5 h4 _x14 h6
  have h10 : ¬ p false 2 6 := fun t => c8457 h t _x14 _x17 h1 h4 _x23 h5 h6 _x33 _x41 _x26 _x29
  have h11 : p true 2 6 := Classical.byContradiction (fun t => c15 h h10 t)
  have h12 : ¬ p true 3 5 := fun t => c663 h _x26 _x23 h11 _x41 h2 t
  have h13 : ¬ p true 3 6 := fun t => c8458 h t h12 h11 h0 _x25 h3 _x23 _x32 _x33 _x41 _x26 _x29
  have h14 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h13)
  have h15 : ¬ p false 3 4 := fun t => c852 h h5 h8 _x14 h6 t h14
  have h16 : ¬ p false 1 4 := fun t => c830 h h5 t h6 _x14 _x17 h14
  have h17 : ¬ p false 0 2 := fun t => c304 h t h1 h5 h14 _x17 _x14
  have h18 : p true 1 4 := Classical.byContradiction (fun t => c9 h h16 t)
  have h19 : ¬ p true 0 6 := fun t => c203 h t _x23 _x33 _x29 h18 _x41
  have h20 : ¬ p true 4 5 := fun t => c83 h _x26 _x23 _x33 _x29 h18 t
  have h21 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h19)
  have h22 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h20)
  have h23 : ¬ p false 1 2 := fun t => c382 h h21 h1 t h6 h22 h4
  have h24 : ¬ p false 2 3 := fun t => c286 h h21 h1 h8 _x14 t h14
  have h25 : ¬ p false 4 6 := fun t => c406 h h21 h1 h8 _x14 h6 t
  exact c1480 h h17 h23 h24 h10 h9 h16 h15 h25
theorem c8460 (_x17 : p false 3 5) (_x25 : p true 0 4) (_x23 : p true 0 2) (_x32 : ¬ p true 1 6) (_x34 : ¬ p true 2 4) (_x33 : p true 2 3) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 1 := fun t => c8455 h t _x25 _x23 _x32 _x34 _x33 _x41 _x26 _x29
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h0)
  have h2 : p true 3 4 := Classical.byContradiction (fun t => c8440 h t _x34 _x33 _x41 _x26 _x29)
  have h3 : ¬ p true 5 6 := fun t => c625 h _x26 _x23 _x33 h2 _x41 t
  have h4 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h3)
  have h5 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h6 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h7 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h6)
  have h8 : ¬ p false 2 5 := fun t => c8459 h t _x17 _x25 _x23 _x32 _x34 _x33 _x41 _x26 _x29
  have h9 : p true 2 5 := Classical.byContradiction (fun t => c14 h h8 t)
  have h10 : ¬ p true 3 6 := fun t => c729 h _x26 _x25 _x41 t _x33 h9
  have h11 : ¬ p true 1 4 := fun t => c133 h _x26 _x25 t _x29 _x33 h9
  have h12 : ¬ p true 0 6 := fun t => c731 h t _x26 h9 _x33 h2 _x41
  have h13 : ¬ p true 1 2 := fun t => c139 h _x26 _x25 h2 _x29 t h9
  have h14 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h10)
  have h15 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h11)
  have h16 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h12)
  have h17 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h13)
  have h18 : ¬ p false 2 3 := fun t => c828 h h7 h15 h5 t h14 h4
  have h19 : ¬ p false 2 6 := fun t => c832 h h7 h15 h5 t h14 _x17
  have h20 : ¬ p false 0 4 := fun t => c590 h h16 t h15 h7 _x17 h14
  have h21 : ¬ p false 4 5 := fun t => c518 h h16 h1 h15 t _x17 h14
  have h22 : ¬ p false 0 2 := fun t => c442 h h16 t h5 h15 h7 h4
  have h23 : ¬ p false 3 4 := fun t => c514 h h16 h1 h15 t _x17 h4
  have h24 : ¬ p false 4 6 := fun t => c762 h h7 h17 h5 t h14 _x17
  exact c1468 h h22 h18 h8 h19 h20 h23 h21 h24
theorem c8461 (_x25 : p true 0 4) (_x23 : p true 0 2) (_x32 : ¬ p true 1 6) (_x34 : ¬ p true 2 4) (_x33 : p true 2 3) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 4 := Classical.byContradiction (fun t => c8440 h t _x34 _x33 _x41 _x26 _x29)
  have h1 : ¬ p true 5 6 := fun t => c625 h _x26 _x23 _x33 h0 _x41 t
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h3 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h4 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h3)
  have h5 : ¬ p true 0 1 := fun t => c8455 h t _x25 _x23 _x32 _x34 _x33 _x41 _x26 _x29
  have h6 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h5)
  have h7 : ¬ p false 3 5 := fun t => c8460 h t _x25 _x23 _x32 _x34 _x33 _x41 _x26 _x29
  have h8 : p true 3 5 := Classical.byContradiction (fun t => c17 h h7 t)
  have h9 : p false 0 6 := Classical.byContradiction (fun t => c6727 h h7 t _x29)
  have h10 : ¬ p true 2 6 := fun t => c727 h _x26 _x25 _x41 t _x33 h8
  have h11 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h10)
  have h12 : ¬ p true 1 4 := fun t => c8456 h t h11 h6 _x23 h2 _x33 _x41 _x26 _x29
  have h13 : ¬ p false 4 5 := fun t => c410 h h9 h6 h4 t h2 h11
  have h14 : p true 4 5 := Classical.byContradiction (fun t => c19 h h13 t)
  have h15 : ¬ p true 1 2 := fun t => c73 h _x25 _x23 t _x29 h8 h14
  have h16 : ¬ p true 3 6 := fun t => c631 h _x26 _x23 _x33 t _x41 h14
  have h17 : ¬ p true 0 6 := fun t => c627 h t _x23 _x33 h8 h14 _x41
  exact c1400 h h5 h15 h12 h3 h17 h10 h16 h1
theorem c8462 (_x39 : ¬ p true 3 6) (_x30 : ¬ p true 1 4) (_x36 : ¬ p true 2 6) (_x15 : p false 2 6) (_x25 : ¬ p true 0 4) (_x42 : ¬ p true 5 6) (_x23 : p true 0 2) (_x32 : ¬ p true 1 6) (_x37 : p true 3 4) (_x34 : ¬ p true 2 4) (_x10 : p false 1 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h2 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h4 : ¬ p false 0 1 := fun t => c414 h h1 t _x10 h2 _x15 h3
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h h4 t)
  have h6 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h7 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h8 : p true 4 5 := Classical.byContradiction (fun t => c1852 h _x25 _x30 _x34 t _x32 _x36 _x39 _x42)
  have h9 : ¬ p false 3 5 := fun t => c832 h _x10 h0 h3 _x15 h7 t
  have h10 : ¬ p true 2 5 := fun t => c41 h _x23 h5 _x29 _x37 h8 t
  have h11 : p false 0 6 := Classical.byContradiction (fun t => c6727 h h9 t _x29)
  have h12 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h10)
  exact c478 h h11 h1 h3 h12 _x10 h6
theorem c8463 (_x30 : ¬ p true 1 4) (_x15 : p false 2 6) (_x23 : p true 0 2) (_x32 : ¬ p true 1 6) (_x34 : ¬ p true 2 4) (_x33 : p true 2 3) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 4 := Classical.byContradiction (fun t => c8440 h t _x34 _x33 _x41 _x26 _x29)
  have h1 : ¬ p true 0 4 := fun t => c8461 h t _x23 _x32 _x34 _x33 _x41 _x26 _x29
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h1)
  have h3 : ¬ p true 5 6 := fun t => c625 h _x26 _x23 _x33 h0 _x41 t
  have h4 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h3)
  have h5 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h6 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h5)
  have h7 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h8 : ¬ p false 0 1 := fun t => c414 h h2 t h6 h4 _x15 h7
  have h9 : p true 0 1 := Classical.byContradiction (fun t => c1 h h8 t)
  have h10 : ¬ p true 2 6 := fun t => c161 h _x23 h9 _x29 h0 _x41 t
  have h11 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h12 : p true 3 6 := Classical.byContradiction (fun t => c8462 h t _x30 h10 _x15 h1 h3 _x23 _x32 h0 _x34 h6 _x29)
  have h13 : ¬ p true 4 5 := fun t => c631 h _x26 _x23 _x33 h12 _x41 t
  have h14 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h13)
  have h15 : p true 0 6 := Classical.byContradiction (fun t => c1855 h h1 _x30 _x34 h13 t _x32 h10 h3)
  have h16 : ¬ p true 2 5 := fun t => c731 h h15 _x26 t _x33 h0 _x41
  have h17 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h16)
  have h18 : p false 3 5 := Classical.byContradiction (fun t => c8388 h _x15 t h17 h14 h2 h6 _x29)
  exact c8451 h h2 h17 h18 _x15 h4 _x23 h11 h7 _x33 h6 _x41 _x29
theorem c8464 (_x15 : p false 2 6) (_x23 : p true 0 2) (_x32 : ¬ p true 1 6) (_x34 : ¬ p true 2 4) (_x33 : p true 2 3) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 4 := fun t => c8461 h t _x23 _x32 _x34 _x33 _x41 _x26 _x29
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h0)
  have h2 : p true 3 4 := Classical.byContradiction (fun t => c8440 h t _x34 _x33 _x41 _x26 _x29)
  have h3 : ¬ p true 5 6 := fun t => c625 h _x26 _x23 _x33 h2 _x41 t
  have h4 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h3)
  have h5 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h6 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h7 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h8 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h7)
  have h9 : ¬ p false 0 1 := fun t => c414 h h1 t h8 h4 _x15 h6
  have h10 : p true 0 1 := Classical.byContradiction (fun t => c1 h h9 t)
  have h11 : p true 1 4 := Classical.byContradiction (fun t => c8463 h t _x15 _x23 _x32 _x34 _x33 _x41 _x26 _x29)
  have h12 : ¬ p true 2 5 := fun t => c51 h _x26 h10 h11 h2 _x33 t
  have h13 : ¬ p true 4 5 := fun t => c83 h _x26 _x23 _x33 _x29 h11 t
  have h14 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h12)
  have h15 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h13)
  have h16 : p false 3 5 := Classical.byContradiction (fun t => c8388 h _x15 t h14 h15 h1 h8 _x29)
  exact c8451 h h1 h14 h16 _x15 h4 _x23 h5 h6 _x33 h8 _x41 _x29
theorem c8465 (_x23 : p true 0 2) (_x32 : ¬ p true 1 6) (_x34 : ¬ p true 2 4) (_x33 : p true 2 3) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c8440 h t _x34 _x33 _x41 _x26 _x29)
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h3 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h4 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h3)
  have h5 : ¬ p true 5 6 := fun t => c625 h _x26 _x23 _x33 h1 _x41 t
  have h6 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h5)
  have h7 : ¬ p true 0 4 := fun t => c8461 h t _x23 _x32 _x34 _x33 _x41 _x26 _x29
  have h8 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h7)
  have h9 : ¬ p false 2 6 := fun t => c8464 h t _x23 _x32 _x34 _x33 _x41 _x26 _x29
  have h10 : p true 2 6 := Classical.byContradiction (fun t => c15 h h9 t)
  have h11 : ¬ p true 0 1 := fun t => c161 h _x23 t _x29 h1 _x41 h10
  have h12 : ¬ p true 3 5 := fun t => c663 h _x26 _x23 h10 _x41 h1 t
  have h13 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h11)
  have h14 : ¬ p false 2 5 := fun t => c426 h h8 h13 h0 h6 t h2
  have h15 : p true 2 5 := Classical.byContradiction (fun t => c14 h h14 t)
  have h16 : ¬ p true 0 6 := fun t => c731 h t _x26 h15 _x33 h1 _x41
  have h17 : ¬ p true 0 3 := fun t => c689 h _x26 t h1 _x41 h10 h15
  have h18 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h16)
  have h19 : p true 4 5 := Classical.byContradiction (fun t => c1093 h h11 h17 h7 h16 h3 h12 t h5)
  have h20 : ¬ p false 1 2 := fun t => c474 h h18 h8 h2 t h4 h6
  have h21 : ¬ p true 1 2 := fun t => c71 h _x26 _x23 t _x29 h1 h19
  exact c7 h h20 h21
theorem c8466 (_x22 : p true 0 1) (_x35 : p true 2 5) (_x27 : ¬ p true 0 6) (_x40 : p true 4 5) (_x36 : p true 2 6) (_x23 : ¬ p true 0 2) (_x32 : ¬ p true 1 6) (_x33 : p true 2 3) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 3 := fun t => c679 h _x26 t _x33 _x36 _x41 _x40
  have h1 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h2 : ¬ p true 0 4 := fun t => c157 h t _x22 _x29 _x33 _x36 _x41
  have h3 : ¬ p true 1 2 := fun t => c391 h _x26 _x22 t _x36 _x41 _x40
  have h4 : ¬ p true 1 4 := fun t => c403 h _x26 _x22 t _x41 _x36 _x35
  exact c903 h _x23 h0 h2 _x27 h3 h4 h1 _x32
theorem c8467 (_x35 : p true 2 5) (_x40 : p true 4 5) (_x36 : p true 2 6) (_x32 : ¬ p true 1 6) (_x34 : ¬ p true 2 4) (_x33 : p true 2 3) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 3 := fun t => c679 h _x26 t _x33 _x36 _x41 _x40
  have h1 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h0)
  have h2 : p true 3 4 := Classical.byContradiction (fun t => c8440 h t _x34 _x33 _x41 _x26 _x29)
  have h3 : ¬ p true 0 6 := fun t => c741 h t _x26 _x40 h2 _x33 _x36
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h3)
  have h5 : ¬ p true 0 2 := fun t => c8465 h t _x32 _x34 _x33 _x41 _x26 _x29
  have h6 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h5)
  have h7 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h8 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h9 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h8)
  have h10 : ¬ p true 0 1 := fun t => c8466 h t _x35 h3 _x40 _x36 h5 _x32 _x33 _x41 _x26 _x29
  have h11 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h10)
  have h12 : ¬ p false 0 4 := fun t => c4881 h t h1 h11 h6
  have h13 : p true 0 4 := Classical.byContradiction (fun t => c4 h h12 t)
  have h14 : ¬ p true 5 6 := fun t => c717 h _x26 h13 h2 _x33 _x36 t
  have h15 : ¬ p true 1 4 := fun t => c133 h _x26 h13 t _x29 _x33 _x35
  have h16 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h14)
  have h17 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h15)
  exact c442 h h4 h6 h7 h17 h9 h16
theorem c8468 (_x40 : p true 4 5) (_x36 : p true 2 6) (_x32 : ¬ p true 1 6) (_x34 : ¬ p true 2 4) (_x33 : p true 2 3) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 2 := fun t => c8465 h t _x32 _x34 _x33 _x41 _x26 _x29
  have h1 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h2 : p true 3 4 := Classical.byContradiction (fun t => c8440 h t _x34 _x33 _x41 _x26 _x29)
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h4 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h5 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h4)
  have h6 : ¬ p true 0 6 := fun t => c741 h t _x26 _x40 h2 _x33 _x36
  have h7 : ¬ p true 0 3 := fun t => c679 h _x26 t _x33 _x36 _x41 _x40
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h6)
  have h9 : ¬ p true 2 5 := fun t => c8467 h t _x40 _x36 _x32 _x34 _x33 _x41 _x26 _x29
  have h10 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h9)
  have h11 : ¬ p false 0 4 := fun t => c478 h h8 t h3 h10 h5 h1
  have h12 : p true 0 4 := Classical.byContradiction (fun t => c4 h h11 t)
  have h13 : ¬ p true 5 6 := fun t => c717 h _x26 h12 h2 _x33 _x36 t
  have h14 : ¬ p true 3 5 := fun t => c727 h _x26 h12 _x41 _x36 _x33 t
  have h15 : ¬ p true 0 1 := fun t => c157 h h12 t _x29 _x33 _x36 _x41
  exact c1105 h h15 h0 h7 h6 h4 h9 h14 h13
theorem c8469 (_x1 : p false 0 1) (_x14 : p false 2 5) (_x40 : ¬ p true 4 5) (_x15 : ¬ p false 2 6) (_x23 : ¬ p true 0 2) (_x11 : p false 1 6) (_x37 : p true 3 4) (_x13 : p false 2 4) (_x33 : p true 2 3) (_x31 : ¬ p true 1 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h3 : ¬ p false 0 6 := fun t => c446 h t h1 _x13 h2 h0 _x11
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t h3 _x29)
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h6 : ¬ p false 5 6 := fun t => c428 h h1 _x1 _x11 t h2 _x13
  have h7 : ¬ p false 1 3 := fun t => c44 h h1 _x1 t h4 h2 _x13
  have h8 : ¬ p false 4 6 := fun t => c424 h h1 _x1 _x11 t h2 _x14
  have h9 : ¬ p false 3 4 := fun t => c64 h h1 _x1 h0 h4 t _x13
  have h10 : p true 5 6 := Classical.byContradiction (fun t => c21 h h6 t)
  have h11 : ¬ p true 1 4 := fun t => c6794 h _x40 _x23 _x31 h2 h9 _x37 t h3 _x29
  have h12 : ¬ p true 0 4 := fun t => c717 h _x26 t _x37 _x33 h5 h10
  have h13 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h11)
  have h14 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h12)
  have h15 : ¬ p false 0 3 := fun t => c92 h t h1 _x13 h13 h0 h4
  have h16 : ¬ p false 2 3 := fun t => c88 h h14 h1 t h4 h0 h13
  exact c1733 h h15 h7 h16 h9 h3 _x15 h8 h6
theorem c8470 (_x15 : ¬ p false 2 6) (_x32 : ¬ p true 1 6) (_x34 : ¬ p true 2 4) (_x33 : p true 2 3) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 2 := fun t => c8465 h t _x32 _x34 _x33 _x41 _x26 _x29
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h0)
  have h2 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h3 : p true 3 4 := Classical.byContradiction (fun t => c8440 h t _x34 _x33 _x41 _x26 _x29)
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h5 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h6 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h5)
  have h7 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h8 : ¬ p true 4 5 := fun t => c8468 h t h7 _x32 _x34 _x33 _x41 _x26 _x29
  have h9 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h8)
  have h10 : ¬ p false 0 6 := fun t => c446 h t h1 h4 h9 h6 h2
  have h11 : p true 0 6 := Classical.byContradiction (fun t => c6 h h10 t)
  have h12 : ¬ p true 2 5 := fun t => c731 h h11 _x26 t _x33 h3 _x41
  have h13 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h12)
  have h14 : ¬ p false 0 1 := fun t => c8469 h t h13 h8 _x15 h0 h2 h3 h4 _x33 h5 _x26 _x29
  have h15 : p true 0 1 := Classical.byContradiction (fun t => c1 h h14 t)
  have h16 : ¬ p true 5 6 := fun t => c505 h _x26 h15 _x29 h3 _x41 t
  have h17 : ¬ p true 0 4 := fun t => c157 h t h15 _x29 _x33 h7 _x41
  have h18 : ¬ p true 1 2 := fun t => c143 h h11 h15 t _x33 h3 _x41
  have h19 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h16)
  have h20 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h17)
  have h21 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h18)
  exact c440 h h20 h1 h21 h2 h19 h9
theorem c8471 (_x40 : ¬ p true 4 5) (_x32 : ¬ p true 1 6) (_x34 : ¬ p true 2 4) (_x33 : p true 2 3) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 6 := Classical.byContradiction (fun t => c8470 h t _x32 _x34 _x33 _x41 _x26 _x29)
  have h1 : ¬ p true 0 2 := fun t => c8465 h t _x32 _x34 _x33 _x41 _x26 _x29
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h1)
  have h3 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h4 : p true 3 4 := Classical.byContradiction (fun t => c8440 h t _x34 _x33 _x41 _x26 _x29)
  have h5 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h6 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h7 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h6)
  have h8 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h9 : ¬ p false 0 4 := fun t => c460 h t h2 h0 h3 h7 h8
  have h10 : ¬ p false 0 6 := fun t => c446 h t h2 h5 h8 h7 h3
  have h11 : p true 0 4 := Classical.byContradiction (fun t => c4 h h9 t)
  have h12 : p true 0 6 := Classical.byContradiction (fun t => c6 h h10 t)
  have h13 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t h10 _x29)
  have h14 : ¬ p false 3 4 := fun t => c8433 h h13 h2 h3 h11 t h5 _x33 h7 _x41 _x29
  have h15 : ¬ p true 2 5 := fun t => c731 h h12 _x26 t _x33 h4 _x41
  have h16 : ¬ p false 1 3 := fun t => c814 h h3 t h13 h8 h5 h0
  have h17 : ¬ p true 1 4 := fun t => c6794 h _x40 h1 h6 h8 h14 h4 t h10 _x29
  have h18 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h17)
  have h19 : ¬ p false 3 6 := fun t => c832 h h7 h18 h5 h0 t h13
  have h20 : ¬ p false 2 3 := fun t => c844 h h3 h18 h8 h13 t h0
  have h21 : ¬ p false 5 6 := fun t => c8453 h h10 h20 h16 h18 h8 h19 h9 h14 h0 t h3 h5
  have h22 : p true 5 6 := Classical.byContradiction (fun t => c21 h h21 t)
  have h23 : ¬ p true 2 6 := fun t => c717 h _x26 h11 h4 _x33 t h22
  have h24 : ¬ p true 0 1 := fun t => c505 h _x26 t _x29 h4 _x41 h22
  exact c1193 h h24 h17 h6 _x32 h1 _x34 h15 h23
theorem c8472 (_x42 : p true 5 6) (_x25 : p true 0 4) (_x30 : p true 1 4) (_x1 : p false 0 1) (_x14 : p false 2 5) (_x15 : p false 2 6) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h0)
  have h2 : ¬ p true 0 3 := fun t => c553 h _x26 t _x29 _x30 _x41 _x42
  have h3 : ¬ p true 3 6 := fun t => c589 h _x26 _x25 _x30 _x29 t _x42
  have h4 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h2)
  have h5 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h3)
  exact c288 h h4 _x1 h1 _x14 _x15 h5
theorem c8473 (_x18 : p false 3 6) (_x4 : ¬ p false 0 4) (_x21 : p false 5 6) (_x1 : p false 0 1) (_x14 : p false 2 5) (_x15 : p false 2 6) (_x2 : p false 0 2) (_x11 : p false 1 6) (_x13 : p false 2 4) (_x10 : p false 1 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 4 5 := fun t => c428 h _x2 _x1 _x11 _x21 t _x13
  have h1 : ¬ p false 4 6 := fun t => c416 h _x2 _x1 _x10 _x21 t _x13
  have h2 : ¬ p false 3 5 := fun t => c304 h _x2 _x1 _x11 _x18 t _x14
  have h3 : ¬ p false 2 3 := fun t => c296 h _x2 _x1 _x10 _x21 _x18 t
  have h4 : ¬ p false 0 3 := fun t => c288 h t _x1 _x10 _x14 _x15 _x18
  have h5 : ¬ p false 1 3 := fun t => c284 h _x2 _x1 t _x18 _x21 _x14
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6727 h h2 t _x29)
  have h7 : p false 1 4 := Classical.byContradiction (fun t => c1634 h h4 h5 h3 h2 _x4 t h0 h1)
  exact c442 h h6 _x2 _x13 h7 _x10 _x21
theorem c8474 (_x17 : ¬ p false 3 5) (_x3 : ¬ p false 0 3) (_x9 : ¬ p false 1 4) (_x6 : p false 0 6) (_x18 : ¬ p false 3 6) (_x4 : ¬ p false 0 4) (_x19 : ¬ p false 4 5) (_x20 : ¬ p false 4 6) (_x21 : p false 5 6) (_x1 : p false 0 1) (_x14 : p false 2 5) (_x13 : p false 2 4) : False := by
  have h0 : p false 2 3 := Classical.byContradiction (fun t => c1619 h _x3 t _x17 _x18 _x4 _x9 _x19 _x20)
  exact c5454 h _x21 _x3 _x20 _x4 _x13 _x17 _x18 _x19 _x6 _x14 _x1 h0
theorem c8475 (_x3 : ¬ p false 0 3) (_x18 : ¬ p false 3 6) (_x4 : ¬ p false 0 4) (_x21 : p false 5 6) (_x30 : p true 1 4) (_x1 : p false 0 1) (_x35 : ¬ p true 2 5) (_x40 : p true 4 5) (_x2 : p false 0 2) (_x32 : ¬ p true 1 6) (_x13 : p false 2 4) (_x33 : p true 2 3) (_x10 : p false 1 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h1 : ¬ p true 0 6 := fun t => c619 h t _x26 _x40 _x30 _x29 h0
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h1)
  have h3 : ¬ p false 1 4 := fun t => c442 h h2 _x2 _x13 t _x10 _x21
  have h4 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h5 : ¬ p false 4 5 := fun t => c428 h _x2 _x1 h4 _x21 t _x13
  have h6 : ¬ p false 4 6 := fun t => c416 h _x2 _x1 _x10 _x21 t _x13
  have h7 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h8 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h9 : ¬ p true 1 2 := fun t => c115 h _x26 h8 _x33 t _x30 _x40
  have h10 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h9)
  have h11 : p false 3 5 := Classical.byContradiction (fun t => c8474 h t _x3 h3 h2 _x18 _x4 h5 h6 _x21 _x1 h7 _x13)
  have h12 : ¬ p false 1 3 := fun t => c310 h h2 _x2 h10 t h11 _x21
  have h13 : ¬ p false 2 3 := fun t => c326 h h2 _x2 t h11 _x10 h4
  exact c6931 h h12 h3 _x4 h6 h13 _x3 _x29 h5 _x35 _x32
theorem c8476 (_x4 : ¬ p false 0 4) (_x21 : p false 5 6) (_x30 : p true 1 4) (_x1 : p false 0 1) (_x35 : ¬ p true 2 5) (_x40 : p true 4 5) (_x15 : p false 2 6) (_x2 : p false 0 2) (_x32 : ¬ p true 1 6) (_x13 : p false 2 4) (_x33 : p true 2 3) (_x10 : p false 1 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h1 : ¬ p false 4 5 := fun t => c428 h _x2 _x1 h0 _x21 t _x13
  have h2 : ¬ p false 4 6 := fun t => c416 h _x2 _x1 _x10 _x21 t _x13
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h4 : ¬ p false 3 6 := fun t => c8473 h t _x4 _x21 _x1 h3 _x15 _x2 h0 _x13 _x10 _x29
  have h5 : p true 3 6 := Classical.byContradiction (fun t => c18 h h4 t)
  have h6 : ¬ p true 0 6 := fun t => c619 h t _x26 _x40 _x30 _x29 h5
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h6)
  have h8 : ¬ p false 1 4 := fun t => c442 h h7 _x2 _x13 t _x10 _x21
  have h9 : p false 0 3 := Classical.byContradiction (fun t => c8475 h t h4 _x4 _x21 _x30 _x1 _x35 _x40 _x2 _x32 _x13 _x33 _x10 _x26 _x29)
  have h10 : ¬ p false 3 5 := fun t => c340 h h9 _x2 _x15 h0 _x10 t
  have h11 : ¬ p false 2 3 := fun t => c294 h h9 _x1 _x10 _x21 _x15 t
  have h12 : ¬ p false 1 3 := fun t => c336 h h9 _x2 h3 _x21 h0 t
  exact c1614 h h12 h11 h10 h4 _x4 h8 h1 h2
theorem c8477 (_x21 : p false 5 6) (_x30 : p true 1 4) (_x1 : p false 0 1) (_x35 : ¬ p true 2 5) (_x40 : p true 4 5) (_x15 : p false 2 6) (_x2 : p false 0 2) (_x32 : ¬ p true 1 6) (_x13 : p false 2 4) (_x33 : p true 2 3) (_x10 : p false 1 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h1 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c8476 h t _x21 _x30 _x1 _x35 _x40 _x15 _x2 _x32 _x13 _x33 _x10 _x26 _x29)
  exact c426 h h2 _x1 h1 _x21 h0 _x13
theorem c8478 (_x22 : ¬ p true 0 1) (_x35 : ¬ p true 2 5) (_x32 : ¬ p true 1 6) (_x34 : ¬ p true 2 4) (_x33 : p true 2 3) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c8471 h t _x32 _x34 _x33 _x41 _x26 _x29)
  have h2 : ¬ p true 2 6 := fun t => c8468 h h1 t _x32 _x34 _x33 _x41 _x26 _x29
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c8470 h t _x32 _x34 _x33 _x41 _x26 _x29)
  have h4 : ¬ p true 0 2 := fun t => c8465 h t _x32 _x34 _x33 _x41 _x26 _x29
  have h5 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h4)
  have h6 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h7 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h8 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h7)
  have h9 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h10 : p true 1 4 := Classical.byContradiction (fun t => c1193 h _x22 t h7 _x32 h4 _x34 _x35 h2)
  have h11 : ¬ p false 5 6 := fun t => c8477 h t h10 h9 _x35 h1 h3 h5 _x32 h6 _x33 h8 _x26 _x29
  have h12 : p true 5 6 := Classical.byContradiction (fun t => c21 h h11 t)
  have h13 : ¬ p true 0 3 := fun t => c553 h _x26 t _x29 h10 _x41 h12
  have h14 : ¬ p true 0 4 := fun t => c8472 h h12 t h10 h9 h0 h3 _x41 _x26 _x29
  have h15 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h13)
  have h16 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h14)
  exact c4881 h h16 h15 h9 h5
theorem c8479 (_x35 : ¬ p true 2 5) (_x32 : ¬ p true 1 6) (_x34 : ¬ p true 2 4) (_x33 : p true 2 3) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c8471 h t _x32 _x34 _x33 _x41 _x26 _x29)
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c8470 h t _x32 _x34 _x33 _x41 _x26 _x29)
  have h2 : ¬ p true 0 2 := fun t => c8465 h t _x32 _x34 _x33 _x41 _x26 _x29
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h2)
  have h4 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h5 : p true 3 4 := Classical.byContradiction (fun t => c8440 h t _x34 _x33 _x41 _x26 _x29)
  have h6 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h7 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h8 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h7)
  have h9 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h10 : p true 0 1 := Classical.byContradiction (fun t => c8478 h t _x35 _x32 _x34 _x33 _x41 _x26 _x29)
  have h11 : ¬ p true 5 6 := fun t => c505 h _x26 h10 _x29 h5 _x41 t
  have h12 : ¬ p true 1 2 := fun t => c23 h _x26 h10 t _x33 h5 h0
  have h13 : ¬ p true 3 6 := fun t => c511 h _x26 h10 _x29 t _x41 h0
  have h14 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h12)
  have h15 : p true 0 6 := Classical.byContradiction (fun t => c1600 h h2 h12 _x34 _x35 t _x32 h13 h11)
  have h16 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h13)
  have h17 : ¬ p true 3 5 := fun t => c507 h h15 h10 _x29 t h0 _x41
  have h18 : ¬ p false 0 3 := fun t => c332 h t h3 h9 h8 h4 h16
  have h19 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h17)
  have h20 : ¬ p false 0 5 := fun t => c318 h t h3 h14 h4 h16 h19
  have h21 : ¬ p false 4 6 := fun t => c762 h h8 h14 h6 t h16 h19
  have h22 : ¬ p false 1 4 := fun t => c832 h h8 t h6 h1 h16 h19
  have h23 : ¬ p false 4 5 := fun t => c758 h h4 h14 h6 t h19 h16
  exact c6928 h h20 h3 h19 h16 h22 h21 _x33 h18 _x29 h23 _x35 _x32
theorem c8480 (_x22 : p true 0 1) (_x32 : ¬ p true 1 6) (_x34 : ¬ p true 2 4) (_x33 : p true 2 3) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 4 := Classical.byContradiction (fun t => c8440 h t _x34 _x33 _x41 _x26 _x29)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c8479 h t _x32 _x34 _x33 _x41 _x26 _x29)
  have h2 : ¬ p true 0 6 := fun t => c731 h t _x26 h1 _x33 h0 _x41
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h2)
  have h4 : ¬ p true 0 2 := fun t => c8465 h t _x32 _x34 _x33 _x41 _x26 _x29
  have h5 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h4)
  have h6 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h7 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h8 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h7)
  have h9 : ¬ p true 5 6 := fun t => c505 h _x26 _x22 _x29 h0 _x41 t
  have h10 : ¬ p true 1 4 := fun t => c51 h _x26 _x22 t h0 _x33 h1
  have h11 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h9)
  have h12 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h10)
  exact c442 h h3 h5 h6 h12 h8 h11
theorem c8481 (_x21 : p false 5 6) (_x1 : p false 0 1) (_x6 : p false 0 6) (_x35 : p true 2 5) (_x15 : p false 2 6) (_x2 : p false 0 2) (_x13 : p false 2 4) (_x33 : p true 2 3) (_x10 : p false 1 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 1 4 := fun t => c442 h _x6 _x2 _x13 t _x10 _x21
  have h1 : ¬ p false 0 4 := fun t => c414 h t _x1 _x10 _x21 _x15 _x13
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c9 h h0 t)
  have h3 : p true 0 4 := Classical.byContradiction (fun t => c4 h h1 t)
  exact c133 h _x26 h3 h2 _x29 _x33 _x35
theorem c8482 (_x25 : p true 0 4) (_x9 : p false 1 4) (_x42 : p true 5 6) (_x35 : p true 2 5) (_x2 : p false 0 2) (_x11 : p false 1 6) (_x13 : p false 2 4) (_x33 : p true 2 3) (_x41 : p true 4 6) (_x26 : p true 0 5) : False := by
  have h0 : ¬ p true 3 6 := fun t => c729 h _x26 _x25 _x41 t _x33 _x35
  have h1 : ¬ p true 0 3 := fun t => c677 h _x25 t _x33 _x35 _x42 _x41
  have h2 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h0)
  have h3 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h1)
  exact c212 h h3 _x2 _x13 _x9 _x11 h2
theorem c8483 (_x32 : ¬ p true 1 6) (_x34 : ¬ p true 2 4) (_x33 : p true 2 3) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 4 := Classical.byContradiction (fun t => c8440 h t _x34 _x33 _x41 _x26 _x29)
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h2 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h2)
  have h4 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h5 : ¬ p true 0 2 := fun t => c8465 h t _x32 _x34 _x33 _x41 _x26 _x29
  have h6 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h5)
  have h7 : p false 2 6 := Classical.byContradiction (fun t => c8470 h t _x32 _x34 _x33 _x41 _x26 _x29)
  have h8 : p true 2 5 := Classical.byContradiction (fun t => c8479 h t _x32 _x34 _x33 _x41 _x26 _x29)
  have h9 : ¬ p true 0 6 := fun t => c731 h t _x26 h8 _x33 h0 _x41
  have h10 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h9)
  have h11 : ¬ p false 4 5 := fun t => c446 h h10 h6 h1 t h3 h4
  have h12 : ¬ p true 0 1 := fun t => c8480 h t _x32 _x34 _x33 _x41 _x26 _x29
  have h13 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h12)
  have h14 : ¬ p false 5 6 := fun t => c8481 h t h13 h10 h8 h7 h6 h1 _x33 h3 _x26 _x29
  have h15 : p true 5 6 := Classical.byContradiction (fun t => c21 h h14 t)
  have h16 : ¬ p true 1 2 := fun t => c777 h _x29 t h8 h15 _x41 h0
  have h17 : ¬ p true 1 4 := fun t => c797 h t _x29 _x33 h8 h15 _x41
  have h18 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h16)
  have h19 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h17)
  have h20 : ¬ p false 0 5 := fun t => c492 h h10 t h3 h19 h1 h7
  have h21 : ¬ p true 0 4 := fun t => c8482 h t h19 h15 h8 h6 h4 h1 _x33 _x41 _x26
  have h22 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h21)
  have h23 : ¬ p false 2 5 := fun t => c478 h h10 h22 h1 t h3 h4
  have h24 : p false 3 6 := Classical.byContradiction (fun t => c8211 h h4 h10 h22 h19 h13 h11 h6 h7 t h1 h18)
  have h25 : ¬ p false 0 3 := fun t => c4639 h h0 h22 t h6 h13
  have h26 : ¬ p false 2 3 := fun t => c250 h h10 h22 h19 h18 t h24
  have h27 : ¬ p false 1 3 := fun t => c162 h h22 h13 t h24 h7 h1
  exact c2177 h h27 h26 h25 h11 h18 h20 h23 h14 h10 h6 h19
theorem c8484 (_x42 : p true 5 6) (_x35 : p true 2 5) (_x34 : ¬ p true 2 4) (_x33 : p true 2 3) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 6 := Classical.byContradiction (fun t => c8483 h t _x34 _x33 _x41 _x26 _x29)
  have h1 : ¬ p true 0 6 := fun t => c377 h t _x26 _x35 _x33 _x29 h0
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h1)
  have h3 : ¬ p true 4 5 := fun t => c795 h h0 _x29 _x33 _x35 t _x41
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h3)
  have h5 : p true 3 4 := Classical.byContradiction (fun t => c8440 h t _x34 _x33 _x41 _x26 _x29)
  have h6 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h7 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h8 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h7)
  have h9 : ¬ p true 1 2 := fun t => c777 h _x29 t _x35 _x42 _x41 h5
  have h10 : ¬ p true 0 2 := fun t => c625 h _x26 t _x33 h5 _x41 _x42
  have h11 : ¬ p true 0 1 := fun t => c505 h _x26 t _x29 h5 _x41 _x42
  have h12 : ¬ p true 0 4 := fun t => c597 h _x26 t h5 _x29 h0 _x42
  have h13 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h9)
  have h14 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h10)
  have h15 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h11)
  have h16 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h12)
  have h17 : ¬ p false 2 6 := fun t => c410 h h2 h15 h8 h4 h6 t
  have h18 : ¬ p false 0 3 := fun t => c4875 h h17 h16 t h14 h15
  have h19 : ¬ p true 0 3 := fun t => c8396 h h0 h13 _x35 h4 t h16 _x33 h8 _x26 _x29
  exact c3 h h18 h19
theorem c8485 (_x2 : p false 0 2) (_x35 : p true 2 5) (_x34 : ¬ p true 2 4) (_x33 : p true 2 3) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 5 6 := fun t => c8484 h t _x35 _x34 _x33 _x41 _x26 _x29
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h0)
  have h2 : p true 1 6 := Classical.byContradiction (fun t => c8483 h t _x34 _x33 _x41 _x26 _x29)
  have h3 : ¬ p true 0 6 := fun t => c377 h t _x26 _x35 _x33 _x29 h2
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h3)
  have h5 : ¬ p true 4 5 := fun t => c795 h h2 _x29 _x33 _x35 t _x41
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h5)
  have h7 : p true 3 4 := Classical.byContradiction (fun t => c8440 h t _x34 _x33 _x41 _x26 _x29)
  have h8 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h9 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h10 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h9)
  have h11 : ¬ p false 1 4 := fun t => c442 h h4 _x2 h8 t h10 h1
  have h12 : p true 1 4 := Classical.byContradiction (fun t => c9 h h11 t)
  have h13 : ¬ p true 0 4 := fun t => c133 h _x26 t h12 _x29 _x33 _x35
  have h14 : ¬ p true 0 1 := fun t => c51 h _x26 t h12 h7 _x33 _x35
  have h15 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h13)
  have h16 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h14)
  have h17 : ¬ p false 0 3 := fun t => c4639 h h7 h15 t _x2 h16
  have h18 : ¬ p false 2 6 := fun t => c410 h h4 h16 h10 h6 h8 t
  have h19 : p true 0 3 := Classical.byContradiction (fun t => c3 h h17 t)
  have h20 : p true 2 6 := Classical.byContradiction (fun t => c15 h h18 t)
  exact c689 h _x26 h19 h7 _x41 h20 _x35
theorem c8486 (_x35 : p true 2 5) (_x34 : ¬ p true 2 4) (_x33 : p true 2 3) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 6 := Classical.byContradiction (fun t => c8483 h t _x34 _x33 _x41 _x26 _x29)
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c8440 h t _x34 _x33 _x41 _x26 _x29)
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h3 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h4 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h3)
  have h5 : ¬ p true 4 5 := fun t => c795 h h0 _x29 _x33 _x35 t _x41
  have h6 : ¬ p true 0 6 := fun t => c377 h t _x26 _x35 _x33 _x29 h0
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h6)
  have h8 : ¬ p true 5 6 := fun t => c8484 h t _x35 _x34 _x33 _x41 _x26 _x29
  have h9 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h8)
  have h10 : ¬ p false 0 2 := fun t => c8485 h t _x35 _x34 _x33 _x41 _x26 _x29
  have h11 : p true 0 2 := Classical.byContradiction (fun t => c2 h h10 t)
  have h12 : ¬ p true 0 4 := fun t => c205 h t h11 _x33 _x29 h0 _x41
  have h13 : ¬ p true 0 1 := fun t => c189 h h11 t h0 _x41 h1 _x33
  have h14 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h12)
  have h15 : ¬ p false 1 2 := fun t => c474 h h7 h14 h2 t h4 h9
  have h16 : p true 1 2 := Classical.byContradiction (fun t => c7 h h15 t)
  have h17 : ¬ p true 3 5 := fun t => c767 h h0 h16 _x35 t h1 _x41
  have h18 : ¬ p true 0 3 := fun t => c201 h t h11 h16 h0 _x41 h1
  exact c1093 h h13 h18 h12 h6 h3 h17 h5 h8
theorem c8487 (_x6 : p false 0 6) (_x23 : p true 0 2) (_x34 : ¬ p true 2 4) (_x33 : p true 2 3) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 4 := Classical.byContradiction (fun t => c8440 h t _x34 _x33 _x41 _x26 _x29)
  have h1 : p true 1 6 := Classical.byContradiction (fun t => c8483 h t _x34 _x33 _x41 _x26 _x29)
  have h2 : ¬ p true 0 4 := fun t => c205 h t _x23 _x33 _x29 h1 _x41
  have h3 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h2)
  have h4 : ¬ p true 5 6 := fun t => c325 h _x26 _x23 _x33 _x29 h1 t
  have h5 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h4)
  have h6 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h7 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h6)
  have h8 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h9 : ¬ p true 0 1 := fun t => c189 h _x23 t h1 _x41 h0 _x33
  have h10 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h9)
  have h11 : ¬ p false 2 6 := fun t => c414 h h3 h10 h7 h5 t h8
  have h12 : p true 2 6 := Classical.byContradiction (fun t => c15 h h11 t)
  have h13 : ¬ p true 3 5 := fun t => c663 h _x26 _x23 h12 _x41 h0 t
  have h14 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h13)
  have h15 : ¬ p true 2 5 := fun t => c8486 h t _x34 _x33 _x41 _x26 _x29
  have h16 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h15)
  have h17 : ¬ p false 1 4 := fun t => c394 h _x6 h10 t h8 h16 h5
  have h18 : ¬ p false 1 2 := fun t => c474 h _x6 h3 h8 t h7 h5
  have h19 : ¬ p false 3 6 := fun t => c710 h _x6 h3 h8 h16 h14 t
  have h20 : p true 1 4 := Classical.byContradiction (fun t => c9 h h17 t)
  have h21 : p true 1 2 := Classical.byContradiction (fun t => c7 h h18 t)
  have h22 : p true 3 6 := Classical.byContradiction (fun t => c18 h h19 t)
  have h23 : ¬ p true 4 5 := fun t => c83 h _x26 _x23 _x33 _x29 h20 t
  exact c3584 h h22 h23 h21 h1 h20 h6 _x29 _x33 _x41 h0 h4 h13 h12
theorem c8488 (_x23 : p true 0 2) (_x34 : ¬ p true 2 4) (_x33 : p true 2 3) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 2 5 := fun t => c8486 h t _x34 _x33 _x41 _x26 _x29
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h0)
  have h2 : p true 1 6 := Classical.byContradiction (fun t => c8483 h t _x34 _x33 _x41 _x26 _x29)
  have h3 : p true 3 4 := Classical.byContradiction (fun t => c8440 h t _x34 _x33 _x41 _x26 _x29)
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h5 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h6 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h5)
  have h7 : ¬ p true 5 6 := fun t => c325 h _x26 _x23 _x33 _x29 h2 t
  have h8 : ¬ p true 0 4 := fun t => c205 h t _x23 _x33 _x29 h2 _x41
  have h9 : ¬ p true 0 1 := fun t => c189 h _x23 t h2 _x41 h3 _x33
  have h10 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h7)
  have h11 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h8)
  have h12 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h9)
  have h13 : ¬ p false 1 6 := fun t => c426 h h11 h12 t h10 h1 h4
  have h14 : ¬ p false 2 6 := fun t => c414 h h11 h12 h6 h10 t h4
  have h15 : p true 2 6 := Classical.byContradiction (fun t => c15 h h14 t)
  have h16 : ¬ p true 3 5 := fun t => c663 h _x26 _x23 h15 _x41 h3 t
  have h17 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h16)
  have h18 : ¬ p false 2 3 := fun t => c62 h h11 h12 h6 h17 t h4
  have h19 : ¬ p false 1 3 := fun t => c42 h h11 h12 t h17 h1 h4
  have h20 : ¬ p false 0 6 := fun t => c8487 h t _x23 _x34 _x33 _x41 _x26 _x29
  have h21 : p true 0 6 := Classical.byContradiction (fun t => c6 h h20 t)
  have h22 : ¬ p true 1 4 := fun t => c207 h h21 _x23 _x33 h3 t h2
  have h23 : ¬ p true 1 2 := fun t => c191 h h21 _x23 t _x29 h3 _x41
  have h24 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h22)
  have h25 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h23)
  have h26 : ¬ p false 0 3 := fun t => c48 h t h12 h24 h4 h1 h17
  have h27 : ¬ p false 4 6 := fun t => c388 h h11 h12 h25 h1 h10 t
  have h28 : ¬ p false 3 4 := fun t => c30 h h11 h12 h25 h1 h17 t
  exact c1736 h h26 h19 h18 h28 h20 h13 h14 h27
theorem c8489 (_x7 : p false 1 2) (_x21 : p false 5 6) (_x40 : ¬ p true 4 5) (_x6 : ¬ p false 0 6) (_x4 : p false 0 4) (_x23 : ¬ p true 0 2) (_x37 : p true 3 4) (_x13 : p false 2 4) (_x31 : ¬ p true 1 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t _x6 _x29)
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h4 : ¬ p false 0 3 := fun t => c126 h _x4 t h1 h3 _x7 _x13
  have h5 : ¬ p false 1 6 := fun t => c440 h _x4 h2 _x7 t _x21 h0
  have h6 : ¬ p false 4 6 := fun t => c436 h _x4 h2 _x7 h3 _x21 t
  have h7 : ¬ p false 1 3 := fun t => c72 h _x4 h2 _x7 t h1 h0
  have h8 : ¬ p false 3 4 := fun t => c78 h _x4 h2 _x7 h3 h1 t
  have h9 : ¬ p true 1 4 := fun t => c6794 h _x40 _x23 _x31 h0 h8 _x37 t _x6 _x29
  have h10 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h9)
  have h11 : ¬ p false 2 6 := fun t => c464 h _x4 h2 t _x21 h3 h10
  have h12 : ¬ p false 2 3 := fun t => c88 h _x4 h2 t h1 h3 h10
  exact c1736 h h4 h7 h12 h8 _x6 h5 h11 h6
theorem c8490 (_x21 : p false 5 6) (_x40 : ¬ p true 4 5) (_x6 : ¬ p false 0 6) (_x4 : p false 0 4) (_x23 : ¬ p true 0 2) (_x14 : p false 2 5) (_x37 : p true 3 4) (_x13 : p false 2 4) (_x33 : p true 2 3) (_x31 : ¬ p true 1 5) (_x41 : p true 4 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t _x6 _x29)
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h4 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h5 : ¬ p false 1 2 := fun t => c8489 h t _x21 _x40 _x6 _x4 _x23 _x37 _x13 _x31 _x29
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h h5 t)
  have h7 : ¬ p true 0 1 := fun t => c143 h h2 t h6 _x33 _x37 _x41
  have h8 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h7)
  have h9 : ¬ p false 2 6 := fun t => c414 h _x4 h8 h4 _x21 t _x13
  have h10 : ¬ p false 0 3 := fun t => c4639 h _x37 _x4 t h3 h8
  have h11 : ¬ p false 3 4 := fun t => c64 h h3 h8 h4 h1 t _x13
  have h12 : ¬ p false 2 3 := fun t => c62 h _x4 h8 h4 h1 t _x13
  have h13 : ¬ p false 1 3 := fun t => c42 h _x4 h8 t h1 _x14 _x13
  have h14 : p false 1 6 := Classical.byContradiction (fun t => c6756 h t h12 h10 h13 _x13 h9 h8 h3 h4 h11 _x6)
  exact c428 h h3 h8 h14 _x21 h0 _x13
theorem c8491 (_x15 : ¬ p false 2 6) (_x8 : ¬ p false 1 3) (_x12 : ¬ p false 2 3) (_x3 : ¬ p false 0 3) (_x1 : p false 0 1) (_x40 : ¬ p true 4 5) (_x6 : ¬ p false 0 6) (_x23 : ¬ p true 0 2) (_x14 : p false 2 5) (_x37 : p true 3 4) (_x13 : p false 2 4) (_x33 : p true 2 3) (_x31 : ¬ p true 1 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t _x6 _x29)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h3 : ¬ p false 3 4 := fun t => c64 h h2 _x1 h1 h0 t _x13
  have h4 : ¬ p false 1 6 := fun t => c8469 h _x1 _x14 _x40 _x15 _x23 t _x37 _x13 _x33 _x31 _x26 _x29
  exact c6756 h h4 _x12 _x3 _x8 _x13 _x15 _x1 h2 h1 h3 _x6
theorem c8492 (_x6 : ¬ p false 0 6) (_x4 : p false 0 4) (_x34 : ¬ p true 2 4) (_x33 : p true 2 3) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 2 := fun t => c8488 h t _x34 _x33 _x41 _x26 _x29
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h0)
  have h2 : ¬ p true 2 5 := fun t => c8486 h t _x34 _x33 _x41 _x26 _x29
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h2)
  have h4 : p true 1 6 := Classical.byContradiction (fun t => c8483 h t _x34 _x33 _x41 _x26 _x29)
  have h5 : p true 3 4 := Classical.byContradiction (fun t => c8440 h t _x34 _x33 _x41 _x26 _x29)
  have h6 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h7 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h8 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h7)
  have h9 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h10 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t _x6 _x29)
  have h11 : ¬ p true 4 5 := fun t => c621 h h9 _x26 t h5 _x29 h4
  have h12 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h11)
  have h13 : ¬ p false 5 6 := fun t => c8490 h t h11 _x6 _x4 h0 h3 h5 h6 _x33 h7 _x41 _x29
  have h14 : p true 5 6 := Classical.byContradiction (fun t => c21 h h13 t)
  have h15 : ¬ p true 0 1 := fun t => c505 h _x26 t _x29 h5 _x41 h14
  have h16 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h15)
  have h17 : ¬ p false 0 3 := fun t => c4639 h h5 _x4 t h1 h16
  have h18 : ¬ p false 3 4 := fun t => c64 h h1 h16 h8 h10 t h6
  have h19 : ¬ p false 2 3 := fun t => c62 h _x4 h16 h8 h10 t h6
  have h20 : ¬ p false 1 3 := fun t => c42 h _x4 h16 t h10 h3 h6
  have h21 : p false 2 6 := Classical.byContradiction (fun t => c8491 h t h20 h19 h17 h16 h11 _x6 h0 h3 h5 h6 _x33 h7 _x26 _x29)
  have h22 : ¬ p false 1 6 := fun t => c460 h _x4 h1 h21 t h8 h12
  have h23 : ¬ p false 4 6 := fun t => c408 h _x4 h16 h8 h3 h21 t
  exact c1734 h h17 h20 h19 h18 _x6 h22 h23 h13
theorem c8493 (_x15 : p false 2 6) (_x3 : ¬ p false 0 3) (_x19 : p false 4 5) (_x17 : p false 3 5) (_x6 : p false 0 6) (_x4 : p false 0 4) (_x14 : p false 2 5) (_x13 : p false 2 4) (_x10 : p false 1 5) : False := by
  have h0 : ¬ p false 3 6 := fun t => c710 h _x6 _x4 _x13 _x14 _x17 t
  have h1 : ¬ p false 1 6 := fun t => c478 h _x6 _x4 _x13 _x14 _x10 t
  have h2 : ¬ p false 0 1 := fun t => c410 h _x6 t _x10 _x19 _x13 _x15
  have h3 : ¬ p false 1 2 := fun t => c482 h _x6 _x4 _x19 _x10 t _x15
  have h4 : ¬ p false 1 4 := fun t => c470 h _x6 _x4 t _x10 _x14 _x15
  have h5 : ¬ p false 3 4 := fun t => c718 h _x6 _x4 t _x17 _x14 _x15
  have h6 : ¬ p false 2 3 := fun t => c724 h _x6 _x4 _x19 _x17 t _x15
  exact c1230 h h2 h3 h4 h1 _x3 h6 h5 h0
theorem c8495 (_x16 : ¬ p false 3 4) (_x12 : ¬ p false 2 3) (_x8 : ¬ p false 1 3) (_x1 : p false 0 1) (_x15 : ¬ p false 2 6) (_x3 : ¬ p false 0 3) (_x40 : ¬ p true 4 5) (_x39 : p true 3 6) (_x4 : p false 0 4) (_x34 : ¬ p true 2 4) (_x33 : p true 2 3) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : ¬ p true 2 5 := fun t => c8486 h t _x34 _x33 _x41 _x26 _x29
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h1)
  have h3 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h4 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h3)
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c8492 h t _x4 _x34 _x33 _x41 _x26 _x29)
  have h6 : ¬ p false 4 6 := fun t => c406 h h5 _x1 h4 h2 h0 t
  have h7 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h8 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h9 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h10 : ¬ p false 1 6 := fun t => c478 h h5 _x4 h0 h2 h4 t
  have h11 : ¬ p true 0 2 := fun t => c8488 h t _x34 _x33 _x41 _x26 _x29
  have h12 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h11)
  have h13 : p true 1 6 := Classical.byContradiction (fun t => c8483 h t _x34 _x33 _x41 _x26 _x29)
  have h14 : p true 3 4 := Classical.byContradiction (fun t => c8440 h t _x34 _x33 _x41 _x26 _x29)
  have h15 : p false 5 6 := Classical.byContradiction (fun t => c1732 h _x3 _x8 _x12 _x16 h10 _x15 h6 t)
  have h16 : ¬ p false 1 4 := fun t => c442 h h5 h12 h0 t h4 h15
  have h17 : ¬ p false 1 2 := fun t => c474 h h5 _x4 h0 t h4 h15
  have h18 : p true 1 4 := Classical.byContradiction (fun t => c9 h h16 t)
  have h19 : p true 1 2 := Classical.byContradiction (fun t => c7 h h17 t)
  have h20 : ¬ p true 3 5 := fun t => c7894 h _x15 h17 _x1 h9 _x16 h6 _x12 _x39 h19 h0 _x29 h16 t
  have h21 : ¬ p true 5 6 := fun t => c553 h _x26 h8 _x29 h18 _x41 t
  exact c3584 h _x39 _x40 h19 h13 h18 h3 _x29 _x33 _x41 h14 h21 h20 h7
theorem c8498 (_x3 : p false 0 3) (_x17 : p false 3 5) (_x4 : p false 0 4) (_x34 : ¬ p true 2 4) (_x33 : p true 2 3) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c8492 h t _x4 _x34 _x33 _x41 _x26 _x29)
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h2 : ¬ p true 2 5 := fun t => c8486 h t _x34 _x33 _x41 _x26 _x29
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h2)
  have h4 : ¬ p false 3 6 := fun t => c710 h h0 _x4 h1 h3 _x17 t
  have h5 : p true 3 6 := Classical.byContradiction (fun t => c18 h h4 t)
  have h6 : ¬ p true 0 2 := fun t => c8488 h t _x34 _x33 _x41 _x26 _x29
  have h7 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h6)
  have h8 : p true 1 6 := Classical.byContradiction (fun t => c8483 h t _x34 _x33 _x41 _x26 _x29)
  have h9 : p true 3 4 := Classical.byContradiction (fun t => c8440 h t _x34 _x33 _x41 _x26 _x29)
  have h10 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h11 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h10)
  have h12 : ¬ p false 1 4 := fun t => c92 h _x3 h7 h1 t h11 _x17
  have h13 : ¬ p false 0 1 := fun t => c4881 h _x4 _x3 t h7
  have h14 : ¬ p false 1 2 := fun t => c126 h _x4 _x3 _x17 h11 t h1
  have h15 : p true 1 4 := Classical.byContradiction (fun t => c9 h h12 t)
  have h16 : p true 0 1 := Classical.byContradiction (fun t => c1 h h13 t)
  have h17 : p true 1 2 := Classical.byContradiction (fun t => c7 h h14 t)
  have h18 : ¬ p true 4 5 := fun t => c539 h _x26 h16 h8 h5 h9 t
  have h19 : ¬ p true 5 6 := fun t => c505 h _x26 h16 _x29 h9 _x41 t
  have h20 : ¬ p true 3 5 := fun t => c543 h _x26 h16 h8 _x41 h9 t
  have h21 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h18)
  have h22 : ¬ p true 2 6 := fun t => c3584 h h5 h18 h17 h8 h15 h10 _x29 _x33 _x41 h9 h19 h20 t
  have h23 : ¬ p false 2 6 := fun t => c694 h h0 _x3 _x17 h21 h1 t
  exact c15 h h23 h22
theorem c8499 (_x22 : p true 0 1) (_x36 : p true 2 6) (_x24 : p true 0 3) (_x6 : p false 0 6) (_x34 : ¬ p true 2 4) (_x33 : p true 2 3) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 2 := fun t => c8488 h t _x34 _x33 _x41 _x26 _x29
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h0)
  have h2 : p true 3 4 := Classical.byContradiction (fun t => c8440 h t _x34 _x33 _x41 _x26 _x29)
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h4 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h5 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h4)
  have h6 : ¬ p true 5 6 := fun t => c505 h _x26 _x22 _x29 h2 _x41 t
  have h7 : ¬ p true 1 4 := fun t => c175 h _x24 _x22 t _x41 _x36 _x33
  have h8 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h6)
  have h9 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h7)
  exact c442 h _x6 h1 h3 h9 h5 h8
theorem c8500 (_x17 : p false 3 5) (_x4 : p false 0 4) (_x34 : ¬ p true 2 4) (_x33 : p true 2 3) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c8492 h t _x4 _x34 _x33 _x41 _x26 _x29)
  have h1 : ¬ p true 0 2 := fun t => c8488 h t _x34 _x33 _x41 _x26 _x29
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h1)
  have h3 : ¬ p true 2 5 := fun t => c8486 h t _x34 _x33 _x41 _x26 _x29
  have h4 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h3)
  have h5 : p true 1 6 := Classical.byContradiction (fun t => c8483 h t _x34 _x33 _x41 _x26 _x29)
  have h6 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h7 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h8 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h7)
  have h9 : ¬ p false 3 6 := fun t => c710 h h0 _x4 h6 h4 _x17 t
  have h10 : p true 3 6 := Classical.byContradiction (fun t => c18 h h9 t)
  have h11 : ¬ p false 0 3 := fun t => c8498 h t _x17 _x4 _x34 _x33 _x41 _x26 _x29
  have h12 : p true 0 3 := Classical.byContradiction (fun t => c3 h h11 t)
  have h13 : ¬ p true 4 5 := fun t => c559 h _x26 h12 _x29 h5 _x41 t
  have h14 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h13)
  have h15 : ¬ p false 2 6 := fun t => c8493 h t h11 h14 _x17 h0 _x4 h4 h6 h8
  have h16 : p true 2 6 := Classical.byContradiction (fun t => c15 h h15 t)
  have h17 : ¬ p true 0 1 := fun t => c8499 h t h16 h12 h0 _x34 _x33 _x41 _x26 _x29
  have h18 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h17)
  have h19 : ¬ p false 3 4 := fun t => c64 h h2 h18 h8 _x17 t h6
  have h20 : ¬ p false 2 3 := fun t => c62 h _x4 h18 h8 _x17 t h6
  have h21 : ¬ p false 1 3 := fun t => c42 h _x4 h18 t _x17 h4 h6
  exact c8495 h h19 h20 h21 h18 h15 h11 h13 h10 _x4 _x34 _x33 _x41 _x26 _x29
theorem c8501 (_x21 : p false 5 6) (_x17 : ¬ p false 3 5) (_x6 : p false 0 6) (_x4 : p false 0 4) (_x2 : p false 0 2) (_x13 : p false 2 4) (_x10 : p false 1 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 1 4 := fun t => c442 h _x6 _x2 _x13 t _x10 _x21
  have h1 : ¬ p false 1 2 := fun t => c474 h _x6 _x4 _x13 t _x10 _x21
  have h2 : ¬ p true 1 2 := fun t => c7932 h t _x29 h0 _x17
  exact c7 h h1 h2
theorem c8502 (_x4 : p false 0 4) (_x34 : ¬ p true 2 4) (_x33 : p true 2 3) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 2 := fun t => c8488 h t _x34 _x33 _x41 _x26 _x29
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h0)
  have h2 : ¬ p true 2 5 := fun t => c8486 h t _x34 _x33 _x41 _x26 _x29
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h2)
  have h4 : p true 1 6 := Classical.byContradiction (fun t => c8483 h t _x34 _x33 _x41 _x26 _x29)
  have h5 : p true 3 4 := Classical.byContradiction (fun t => c8440 h t _x34 _x33 _x41 _x26 _x29)
  have h6 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h7 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h8 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h7)
  have h9 : p false 0 6 := Classical.byContradiction (fun t => c8492 h t _x4 _x34 _x33 _x41 _x26 _x29)
  have h10 : ¬ p false 1 6 := fun t => c478 h h9 _x4 h6 h3 h8 t
  have h11 : ¬ p false 3 5 := fun t => c8500 h t _x4 _x34 _x33 _x41 _x26 _x29
  have h12 : p true 3 5 := Classical.byContradiction (fun t => c17 h h11 t)
  have h13 : ¬ p true 0 1 := fun t => c543 h _x26 t h4 _x41 h5 h12
  have h14 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h13)
  have h15 : ¬ p false 0 3 := fun t => c4639 h h5 _x4 t h1 h14
  have h16 : ¬ p false 4 6 := fun t => c406 h h9 h14 h8 h3 h6 t
  have h17 : p true 0 3 := Classical.byContradiction (fun t => c3 h h15 t)
  have h18 : ¬ p true 4 5 := fun t => c559 h _x26 h17 _x29 h4 _x41 t
  have h19 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h18)
  have h20 : ¬ p false 2 6 := fun t => c8388 h t h11 h3 h19 _x4 h8 _x29
  have h21 : ¬ p false 3 4 := fun t => c8389 h h11 h3 h19 h15 _x4 t h6 _x33 h8 _x26 _x29
  have h22 : ¬ p false 5 6 := fun t => c8501 h t h11 h9 _x4 h1 h6 h8 _x29
  have h23 : p false 2 3 := Classical.byContradiction (fun t => c1717 h h15 t h21 h11 h10 h20 h16 h22)
  have h24 : p false 1 3 := Classical.byContradiction (fun t => c1722 h h15 t h21 h11 h10 h20 h16 h22)
  exact c84 h _x4 h1 h23 h24 h8 h19
theorem c8503 (_x24 : p true 0 3) (_x30 : p true 1 4) (_x34 : ¬ p true 2 4) (_x33 : p true 2 3) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 6 := Classical.byContradiction (fun t => c8483 h t _x34 _x33 _x41 _x26 _x29)
  have h1 : ¬ p false 0 4 := fun t => c8502 h t _x34 _x33 _x41 _x26 _x29
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c4 h h1 t)
  have h3 : ¬ p true 3 5 := fun t => c607 h _x26 h2 _x41 h0 _x29 t
  have h4 : p true 3 4 := Classical.byContradiction (fun t => c8440 h t _x34 _x33 _x41 _x26 _x29)
  have h5 : ¬ p true 5 6 := fun t => c597 h _x26 h2 h4 _x29 h0 t
  have h6 : ¬ p true 0 2 := fun t => c8488 h t _x34 _x33 _x41 _x26 _x29
  have h7 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h8 : ¬ p true 4 5 := fun t => c559 h _x26 _x24 _x29 h0 _x41 t
  have h9 : ¬ p true 1 2 := fun t => c237 h h2 _x24 _x33 t h0 _x41
  have h10 : ¬ p true 2 6 := fun t => c241 h h2 _x24 _x33 t h0 _x30
  exact c1547 h h6 h9 _x34 h10 h7 h3 h8 h5
theorem c8504 (_x40 : ¬ p true 4 5) (_x3 : p false 0 3) (_x6 : p false 0 6) (_x38 : ¬ p true 3 5) (_x42 : ¬ p true 5 6) (_x25 : p true 0 4) (_x23 : ¬ p true 0 2) (_x32 : p true 1 6) (_x37 : p true 3 4) (_x13 : p false 2 4) (_x33 : p true 2 3) (_x31 : ¬ p true 1 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h2 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h3 : ¬ p false 1 4 := fun t => c442 h _x6 h0 _x13 t h1 h2
  have h4 : p true 1 4 := Classical.byContradiction (fun t => c9 h h3 t)
  have h5 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h7 : ¬ p false 2 6 := fun t => c694 h _x6 _x3 h5 h6 _x13 t
  have h8 : p true 2 6 := Classical.byContradiction (fun t => c15 h h7 t)
  have h9 : ¬ p true 0 1 := fun t => c179 h _x25 t _x32 h8 _x33 _x37
  have h10 : ¬ p true 0 6 := fun t => c253 h t _x25 h4 _x29 _x33 h8
  exact c3581 h h10 _x23 h9 _x40 _x32 h4 _x31 _x33 _x42 _x38 h8
theorem c8505 (_x6 : p false 0 6) (_x34 : ¬ p true 2 4) (_x33 : p true 2 3) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 4 := Classical.byContradiction (fun t => c8440 h t _x34 _x33 _x41 _x26 _x29)
  have h1 : p true 1 6 := Classical.byContradiction (fun t => c8483 h t _x34 _x33 _x41 _x26 _x29)
  have h2 : ¬ p false 0 4 := fun t => c8502 h t _x34 _x33 _x41 _x26 _x29
  have h3 : p true 0 4 := Classical.byContradiction (fun t => c4 h h2 t)
  have h4 : ¬ p true 5 6 := fun t => c597 h _x26 h3 h0 _x29 h1 t
  have h5 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h4)
  have h6 : ¬ p true 3 5 := fun t => c607 h _x26 h3 _x41 h1 _x29 t
  have h7 : ¬ p true 0 2 := fun t => c8488 h t _x34 _x33 _x41 _x26 _x29
  have h8 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h7)
  have h9 : ¬ p true 2 5 := fun t => c8486 h t _x34 _x33 _x41 _x26 _x29
  have h10 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h11 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h12 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h11)
  have h13 : ¬ p false 1 4 := fun t => c442 h _x6 h8 h10 t h12 h5
  have h14 : p true 1 4 := Classical.byContradiction (fun t => c9 h h13 t)
  have h15 : ¬ p true 0 3 := fun t => c8503 h t h14 _x34 _x33 _x41 _x26 _x29
  have h16 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h15)
  have h17 : p true 4 5 := Classical.byContradiction (fun t => c8504 h t h16 _x6 h6 h4 h3 h7 h1 h0 h10 _x33 h11 _x29)
  have h18 : ¬ p true 0 6 := fun t => c621 h t _x26 h17 h0 _x29 h1
  have h19 : p true 0 1 := Classical.byContradiction (fun t => c1105 h t h7 h15 h18 h11 h9 h6 h4)
  have h20 : ¬ p true 3 6 := fun t => c539 h _x26 h19 h1 t h0 h17
  have h21 : ¬ p true 1 2 := fun t => c23 h _x26 h19 t _x33 h0 h17
  have h22 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h20)
  have h23 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h21)
  exact c316 h h16 h8 h23 h12 h5 h22
theorem c8506 (_x34 : ¬ p true 2 4) (_x33 : p true 2 3) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h0)
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h3 : p true 3 4 := Classical.byContradiction (fun t => c8440 h t _x34 _x33 _x41 _x26 _x29)
  have h4 : p true 1 6 := Classical.byContradiction (fun t => c8483 h t _x34 _x33 _x41 _x26 _x29)
  have h5 : ¬ p true 0 2 := fun t => c8488 h t _x34 _x33 _x41 _x26 _x29
  have h6 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h5)
  have h7 : ¬ p false 0 4 := fun t => c8502 h t _x34 _x33 _x41 _x26 _x29
  have h8 : p true 0 4 := Classical.byContradiction (fun t => c4 h h7 t)
  have h9 : ¬ p true 5 6 := fun t => c597 h _x26 h8 h3 _x29 h4 t
  have h10 : ¬ p true 3 5 := fun t => c607 h _x26 h8 _x41 h4 _x29 t
  have h11 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h9)
  have h12 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h10)
  have h13 : ¬ p false 0 6 := fun t => c8505 h t _x34 _x33 _x41 _x26 _x29
  have h14 : p true 0 6 := Classical.byContradiction (fun t => c6 h h13 t)
  have h15 : ¬ p true 4 5 := fun t => c621 h h14 _x26 t h3 _x29 h4
  have h16 : ¬ p true 1 2 := fun t => c261 h h14 h8 h3 _x33 t h4
  have h17 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h15)
  have h18 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h16)
  have h19 : p true 2 6 := Classical.byContradiction (fun t => c1547 h h5 h16 _x34 t h0 h10 h15 h9)
  have h20 : ¬ p true 0 1 := fun t => c179 h h8 t h4 h19 _x33 h3
  have h21 : ¬ p true 1 4 := fun t => c253 h h14 h8 t _x29 _x33 h19
  have h22 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h20)
  have h23 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h21)
  have h24 : ¬ p false 1 6 := fun t => c428 h h6 h22 t h11 h17 h2
  have h25 : ¬ p false 3 4 := fun t => c64 h h6 h22 h1 h12 t h2
  have h26 : ¬ p false 4 6 := fun t => c416 h h6 h22 h1 h11 t h2
  have h27 : ¬ p false 0 3 := fun t => c28 h t h22 h18 h2 h17 h12
  have h28 : ¬ p false 1 3 := fun t => c44 h h6 h22 t h12 h17 h2
  have h29 : ¬ p false 2 6 := fun t => c400 h h6 h22 h23 h17 h11 t
  have h30 : ¬ p false 2 3 := fun t => c56 h h6 h22 h23 h17 h12 t
  exact c1736 h h27 h28 h30 h25 h13 h24 h29 h26
theorem c8507 (_x9 : p false 1 4) (_x38 : ¬ p true 3 5) (_x22 : ¬ p true 0 1) (_x32 : p true 1 6) (_x40 : ¬ p true 4 5) (_x42 : ¬ p true 5 6) (_x3 : ¬ p false 0 3) (_x34 : p true 2 4) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h2 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h3 : ¬ p true 0 2 := fun t => c217 h h2 t _x34 _x41 _x32 _x29
  have h4 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h3)
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h6 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h7 : ¬ p false 2 6 := fun t => c400 h h4 h1 _x9 h5 h6 t
  have h8 : ¬ p false 2 3 := fun t => c56 h h4 h1 _x9 h5 h0 t
  have h9 : p true 2 6 := Classical.byContradiction (fun t => c15 h h7 t)
  have h10 : ¬ p true 2 5 := fun t => c353 h _x26 h2 _x29 _x32 h9 t
  have h11 : ¬ p true 0 4 := fun t => c233 h t h2 _x29 _x32 h9 _x34
  have h12 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h10)
  have h13 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h11)
  have h14 : p true 0 6 := Classical.byContradiction (fun t => c1097 h _x22 h3 h11 t h10 _x38 _x40 _x42)
  have h15 : ¬ p false 3 4 := fun t => c52 h h4 h1 _x9 t h0 h12
  have h16 : ¬ p false 4 6 := fun t => c404 h h4 h1 _x9 t h6 h12
  have h17 : ¬ p false 1 6 := fun t => c6203 h t h13 h2 _x41 h6 h5 h1 h4 h14 _x29
  have h18 : ¬ p false 1 3 := fun t => c102 h h13 h4 h12 h0 t _x9
  have h19 : ¬ p true 1 2 := fun t => c227 h h14 h2 _x29 t _x34 _x41
  have h20 : p false 0 6 := Classical.byContradiction (fun t => c1736 h _x3 h18 h8 h15 t h17 h7 h16)
  have h21 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h19)
  exact c430 h h20 h4 h21 _x9 h5 h6
theorem c8508 (_x38 : ¬ p true 3 5) (_x32 : p true 1 6) (_x40 : ¬ p true 4 5) (_x3 : ¬ p false 0 3) (_x33 : p true 2 3) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c8506 h t _x33 _x41 _x26 _x29)
  have h2 : ¬ p true 0 1 := fun t => c187 h h0 t _x32 _x41 h1 _x33
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h2)
  have h4 : ¬ p true 0 2 := fun t => c217 h h0 t h1 _x41 _x32 _x29
  have h5 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h4)
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h7 : ¬ p true 5 6 := fun t => c673 h _x26 h0 _x33 h1 _x41 t
  have h8 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h7)
  have h9 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h10 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h9)
  have h11 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h12 : ¬ p false 1 4 := fun t => c8507 h t _x38 h2 _x32 _x40 h7 _x3 h1 _x41 _x26 _x29
  have h13 : p true 1 4 := Classical.byContradiction (fun t => c9 h h12 t)
  have h14 : ¬ p true 0 6 := fun t => c239 h t h0 _x33 h1 h13 _x32
  have h15 : p true 0 4 := Classical.byContradiction (fun t => c3358 h t h4 h2 _x33 _x40 h9 h13 _x38 h7 _x32 h1)
  have h16 : ¬ p true 2 6 := fun t => c241 h h15 h0 _x33 t _x32 h13
  have h17 : ¬ p true 2 5 := fun t => c111 h _x26 h0 _x29 h13 h1 t
  have h18 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h14)
  have h19 : ¬ p true 1 2 := fun t => c237 h h15 h0 _x33 t _x32 _x41
  have h20 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h16)
  have h21 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h17)
  have h22 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h19)
  have h23 : ¬ p false 2 4 := fun t => c410 h h18 h3 h10 h6 t h20
  have h24 : ¬ p false 0 4 := fun t => c392 h t h3 h22 h20 h8 h6
  have h25 : ¬ p false 4 6 := fun t => c412 h h5 h3 h10 h6 t h20
  have h26 : ¬ p false 3 6 := fun t => c292 h h5 h3 h10 h11 t h20
  have h27 : ¬ p false 2 3 := fun t => c290 h h18 h3 h10 h11 t h20
  have h28 : ¬ p false 1 3 := fun t => c278 h h18 h3 t h11 h21 h20
  exact c1630 h _x3 h28 h27 h26 h24 h12 h23 h25
theorem c8509 (_x32 : p true 1 6) (_x40 : ¬ p true 4 5) (_x3 : ¬ p false 0 3) (_x33 : p true 2 3) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 4 := Classical.byContradiction (fun t => c8506 h t _x33 _x41 _x26 _x29)
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h2 : ¬ p true 5 6 := fun t => c673 h _x26 h1 _x33 h0 _x41 t
  have h3 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h4 : ¬ p true 0 2 := fun t => c217 h h1 t h0 _x41 _x32 _x29
  have h5 : ¬ p true 0 1 := fun t => c187 h h1 t _x32 _x41 h0 _x33
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c8508 h t _x32 _x40 _x3 _x33 _x41 _x26 _x29)
  have h7 : ¬ p true 0 4 := fun t => c607 h _x26 t _x41 _x32 _x29 h6
  have h8 : ¬ p true 0 6 := fun t => c735 h t _x26 h6 _x33 h0 _x41
  have h9 : ¬ p true 2 5 := fun t => c811 h _x32 _x29 h6 t h0 _x41
  exact c1099 h h5 h4 h7 h8 h3 h9 _x40 h2
theorem c8510 (_x35 : p true 2 5) (_x36 : p true 2 6) (_x25 : ¬ p true 0 4) (_x27 : ¬ p true 0 6) (_x32 : ¬ p true 1 6) (_x40 : ¬ p true 4 5) (_x42 : ¬ p true 5 6) (_x24 : p true 0 3) (_x34 : p true 2 4) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 3 6 := fun t => c703 h _x26 _x24 t _x41 _x34 _x35
  have h1 : ¬ p true 1 4 := fun t => c111 h _x26 _x24 _x29 t _x34 _x35
  have h2 : ¬ p true 3 4 := fun t => c689 h _x26 _x24 t _x41 _x36 _x35
  exact c1849 h _x25 h1 h2 _x40 _x27 _x32 h0 _x42
theorem c8511 (_x25 : ¬ p true 0 4) (_x23 : ¬ p true 0 2) (_x38 : p true 3 5) (_x32 : ¬ p true 1 6) (_x40 : ¬ p true 4 5) (_x24 : p true 0 3) (_x33 : p true 2 3) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c8506 h t _x33 _x41 _x26 _x29)
  have h2 : ¬ p true 0 6 := fun t => c735 h t _x26 _x38 _x33 h1 _x41
  have h3 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h5 : ¬ p true 5 6 := fun t => c673 h _x26 _x24 _x33 h1 _x41 t
  have h6 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h5)
  have h7 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h8 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h7)
  have h9 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h10 : ¬ p false 2 6 := fun t => c460 h h9 h0 t h3 h8 h4
  have h11 : ¬ p false 1 2 := fun t => c440 h h9 h0 t h3 h6 h4
  have h12 : p true 2 6 := Classical.byContradiction (fun t => c15 h h10 t)
  have h13 : p true 1 2 := Classical.byContradiction (fun t => c7 h h11 t)
  have h14 : ¬ p true 2 5 := fun t => c8510 h t h12 _x25 h2 _x32 _x40 h5 _x24 h1 _x41 _x26 _x29
  have h15 : p true 0 1 := Classical.byContradiction (fun t => c1099 h t _x23 _x25 h2 h7 h14 _x40 h5)
  have h16 : ¬ p true 3 6 := fun t => c7675 h t _x23 h14 h2 h5 h12 _x26 _x40 _x25 _x24 h13 _x38
  have h17 : ¬ p true 1 4 := fun t => c47 h _x26 h15 t h1 _x33 _x38
  have h18 : ¬ p true 3 4 := fun t => c153 h _x24 h15 h13 h12 _x41 t
  exact c1849 h _x25 h17 h18 _x40 h2 _x32 h16 h5
theorem c8512 (_x23 : ¬ p true 0 2) (_x38 : p true 3 5) (_x40 : ¬ p true 4 5) (_x3 : ¬ p false 0 3) (_x33 : p true 2 3) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 4 := Classical.byContradiction (fun t => c8506 h t _x33 _x41 _x26 _x29)
  have h1 : ¬ p true 0 6 := fun t => c735 h t _x26 _x38 _x33 h0 _x41
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h1)
  have h3 : ¬ p true 1 6 := fun t => c8509 h t _x40 _x3 _x33 _x41 _x26 _x29
  have h4 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h3)
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h6 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h7 : ¬ p true 5 6 := fun t => c673 h _x26 h6 _x33 h0 _x41 t
  have h8 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h7)
  have h9 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h10 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h9)
  have h11 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h12 : ¬ p false 2 4 := fun t => c446 h h2 h11 t h5 h10 h4
  have h13 : p true 0 4 := Classical.byContradiction (fun t => c8511 h t _x23 _x38 h3 _x40 h6 _x33 _x41 _x26 _x29)
  have h14 : ¬ p true 2 6 := fun t => c727 h _x26 h13 _x41 t _x33 _x38
  have h15 : ¬ p true 1 2 := fun t => c135 h _x26 h13 h0 t _x29 _x38
  have h16 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h14)
  have h17 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h15)
  have h18 : ¬ p false 0 4 := fun t => c460 h t h11 h16 h4 h10 h5
  have h19 : ¬ p false 4 6 := fun t => c434 h h2 h11 h17 h10 h5 t
  have h20 : ¬ p false 1 4 := fun t => c430 h h2 h11 h17 t h5 h8
  have h21 : p false 3 5 := Classical.byContradiction (fun t => c7455 h _x40 h7 h12 _x29 h20 t)
  have h22 : ¬ p false 2 3 := fun t => c326 h h2 h11 t h21 h10 h4
  have h23 : ¬ p false 3 6 := fun t => c314 h h2 h11 h17 h10 h21 t
  have h24 : ¬ p false 1 3 := fun t => c310 h h2 h11 h17 t h21 h8
  exact c1630 h _x3 h24 h22 h23 h18 h20 h12 h19
theorem c8513 (_x25 : p true 0 4) (_x39 : ¬ p true 3 6) (_x12 : ¬ p false 2 3) (_x30 : ¬ p true 1 4) (_x38 : p true 3 5) (_x19 : p false 4 5) (_x42 : ¬ p true 5 6) (_x33 : p true 2 3) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c8506 h t _x33 _x41 _x26 _x29)
  have h3 : ¬ p true 0 6 := fun t => c735 h t _x26 _x38 _x33 h2 _x41
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h3)
  have h5 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h6 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h7 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h6)
  have h8 : ¬ p true 2 6 := fun t => c727 h _x26 _x25 _x41 t _x33 _x38
  have h9 : ¬ p true 1 2 := fun t => c135 h _x26 _x25 h2 t _x29 _x38
  have h10 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h8)
  have h11 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h9)
  have h12 : p true 0 1 := Classical.byContradiction (fun t => c1400 h t h9 _x30 h6 h3 h8 _x39 _x42)
  have h13 : ¬ p false 0 5 := fun t => c498 h h4 t _x19 h1 h11 h10
  have h14 : ¬ p false 0 2 := fun t => c430 h h4 t h11 h1 _x19 h5
  have h15 : ¬ p false 0 4 := fun t => c482 h h4 t _x19 h7 h11 h10
  have h16 : ¬ p false 3 5 := fun t => c780 h h1 h11 h10 h0 t _x19
  have h17 : ¬ p false 3 4 := fun t => c778 h h7 h11 h10 h0 t _x19
  have h18 : ¬ p true 2 5 := fun t => c43 h _x25 h12 _x29 _x38 t h2
  have h19 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h18)
  have h20 : ¬ p false 1 3 := fun t => c820 h h1 t h0 h10 h19 _x19
  have h21 : ¬ p false 0 1 := fun t => c398 h h4 t h1 _x19 h19 h10
  exact c986 h h21 h14 h15 h13 h20 _x12 h17 h16
end A5.SevenCert
