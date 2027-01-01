import A5Seven023
namespace A5.SevenCert
variable {p : Coloring} (h : Bad p)
include h
theorem c5386 (_x34 : ¬ p true 2 4) (_x28 : ¬ p true 1 2) (_x27 : p true 0 6) (_x32 : ¬ p true 1 6) (_x36 : p true 2 6) (_x26 : p true 0 5) (_x18 : p false 3 6) (_x19 : p false 4 5) (_x24 : p true 0 3) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) : False := by
  have h0 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h2 : ¬ p false 1 5 := fun t => c858 h h0 t _x19 h1 _x12 _x18
  have h3 : p true 1 5 := Classical.byContradiction (fun t => c10 h h2 t)
  have h4 : ¬ p true 2 5 := fun t => c351 h _x27 _x24 _x29 h3 t _x36
  have h5 : ¬ p true 5 6 := fun t => c345 h _x24 _x23 _x36 t h3 _x29
  have h6 : ¬ p true 3 6 := fun t => c343 h _x26 _x23 _x36 t _x29 h3
  have h7 : ¬ p true 2 3 := fun t => c373 h _x27 _x26 h3 _x29 t _x36
  have h8 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h4)
  have h9 : p true 4 6 := Classical.byContradiction (fun t => c1587 h _x28 h7 _x34 h4 _x32 h6 t h5)
  have h10 : ¬ p false 1 4 := fun t => c842 h h0 t _x19 h8 _x12 _x18
  have h11 : ¬ p true 1 4 := fun t => c463 h _x26 _x23 _x36 h9 t h3
  exact c9 h h10 h11
theorem c5387 (_x27 : p true 0 6) (_x36 : p true 2 6) (_x18 : p false 3 6) (_x40 : ¬ p true 4 5) (_x22 : ¬ p true 0 1) (_x24 : p true 0 3) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h2 : ¬ p false 0 5 := fun t => c5385 h t _x18 h1 h0 _x24 _x12 _x29 _x23 _x38
  have h3 : p true 0 5 := Classical.byContradiction (fun t => c5 h h2 t)
  have h4 : ¬ p true 1 6 := fun t => c339 h h3 _x23 _x36 t _x29 _x38
  have h5 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h4)
  have h6 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h7 : ¬ p true 1 2 := fun t => c379 h _x27 h3 _x38 _x29 t _x36
  have h8 : p true 2 4 := Classical.byContradiction (fun t => c5386 h t h7 _x27 h4 _x36 h3 _x18 h1 _x24 _x12 _x29 _x23)
  have h9 : ¬ p true 3 4 := fun t => c737 h _x27 h3 _x38 t h8 _x36
  have h10 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h9)
  have h11 : ¬ p false 5 6 := fun t => c742 h h5 h6 _x12 h10 h1 t
  have h12 : p true 5 6 := Classical.byContradiction (fun t => c21 h h11 t)
  have h13 : ¬ p true 1 5 := fun t => c345 h _x24 _x23 _x36 h12 t _x29
  have h14 : ¬ p true 4 6 := fun t => c645 h _x24 _x23 h8 t h12 _x38
  have h15 : ¬ p true 0 4 := fun t => c697 h t _x24 _x38 h12 _x36 h8
  exact c1298 h _x22 h7 h13 h4 h15 h9 _x40 h14
theorem c5388 (_x34 : p true 2 4) (_x6 : p false 0 6) (_x36 : p true 2 6) (_x26 : p true 0 5) (_x18 : p false 3 6) (_x19 : p false 4 5) (_x24 : p true 0 3) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h1 : ¬ p true 1 4 := fun t => c91 h _x26 _x23 _x34 t _x29 _x38
  have h2 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h1)
  have h3 : ¬ p false 5 6 := fun t => c752 h h2 h0 _x12 _x18 t _x19
  have h4 : ¬ p false 0 4 := fun t => c250 h _x6 t h2 h0 _x12 _x18
  have h5 : p true 5 6 := Classical.byContradiction (fun t => c21 h h3 t)
  have h6 : p true 0 4 := Classical.byContradiction (fun t => c4 h h4 t)
  exact c697 h h6 _x24 _x38 h5 _x36 _x34
theorem c5389 (_x36 : p true 2 6) (_x18 : p false 3 6) (_x40 : ¬ p true 4 5) (_x22 : ¬ p true 0 1) (_x24 : p true 0 3) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h2 : ¬ p false 0 5 := fun t => c5385 h t _x18 h1 h0 _x24 _x12 _x29 _x23 _x38
  have h3 : p true 0 5 := Classical.byContradiction (fun t => c5 h h2 t)
  have h4 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h5 : ¬ p true 1 6 := fun t => c339 h h3 _x23 _x36 t _x29 _x38
  have h6 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h5)
  have h7 : ¬ p true 0 6 := fun t => c5387 h t _x36 _x18 _x40 _x22 _x24 _x12 _x29 _x23 _x38
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h7)
  have h9 : ¬ p true 2 4 := fun t => c5388 h t h8 _x36 h3 _x18 h1 _x24 _x12 _x29 _x23 _x38
  have h10 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h9)
  have h11 : ¬ p false 5 6 := fun t => c382 h h8 h0 h4 h10 h1 t
  have h12 : ¬ p false 1 5 := fun t => c858 h h6 t h1 h10 _x12 _x18
  have h13 : p true 5 6 := Classical.byContradiction (fun t => c21 h h11 t)
  have h14 : p true 1 5 := Classical.byContradiction (fun t => c10 h h12 t)
  exact c345 h _x24 _x23 _x36 h13 h14 _x29
theorem c5390 (_x13 : p false 2 4) (_x6 : p false 0 6) (_x15 : p false 2 6) (_x26 : p true 0 5) (_x18 : p false 3 6) (_x19 : p false 4 5) (_x1 : p false 0 1) (_x24 : p true 0 3) (_x7 : p false 1 2) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) : False := by
  have h0 : ¬ p false 5 6 := fun t => c382 h _x6 _x1 _x7 _x13 _x19 t
  have h1 : ¬ p false 1 4 := fun t => c166 h _x6 _x1 t _x13 _x12 _x18
  have h2 : ¬ p false 1 5 := fun t => c410 h _x6 _x1 t _x19 _x13 _x15
  have h3 : ¬ p false 3 4 := fun t => c146 h _x6 _x1 _x7 _x13 t _x18
  have h4 : p true 5 6 := Classical.byContradiction (fun t => c21 h h0 t)
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c9 h h1 t)
  have h6 : p true 1 5 := Classical.byContradiction (fun t => c10 h h2 t)
  have h7 : p true 3 4 := Classical.byContradiction (fun t => c16 h h3 t)
  have h8 : ¬ p true 4 6 := fun t => c553 h _x26 _x24 _x29 h5 t h4
  have h9 : ¬ p true 2 5 := fun t => c101 h _x24 _x23 t h6 h5 h7
  have h10 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h8)
  have h11 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h9)
  exact c386 h _x6 _x1 _x7 h11 _x19 h10
theorem c5391 (_x6 : p false 0 6) (_x36 : ¬ p true 2 6) (_x18 : p false 3 6) (_x19 : p false 4 5) (_x22 : ¬ p true 0 1) (_x24 : p true 0 3) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h2 : ¬ p false 0 5 := fun t => c5385 h t _x18 _x19 h1 _x24 _x12 _x29 _x23 _x38
  have h3 : p true 0 5 := Classical.byContradiction (fun t => c5 h h2 t)
  have h4 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h5 : ¬ p false 2 4 := fun t => c5390 h t _x6 h0 h3 _x18 _x19 h1 _x24 h4 _x12 _x29 _x23
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c13 h h5 t)
  have h7 : ¬ p true 1 4 := fun t => c91 h h3 _x23 h6 t _x29 _x38
  have h8 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h7)
  have h9 : ¬ p false 5 6 := fun t => c752 h h8 h4 _x12 _x18 t _x19
  have h10 : ¬ p false 2 5 := fun t => c398 h _x6 h1 h8 _x19 t h0
  have h11 : ¬ p false 0 4 := fun t => c250 h _x6 t h8 h4 _x12 _x18
  have h12 : ¬ p false 3 4 := fun t => c170 h _x6 h1 h8 t _x12 h0
  have h13 : p true 5 6 := Classical.byContradiction (fun t => c21 h h9 t)
  have h14 : p true 2 5 := Classical.byContradiction (fun t => c14 h h10 t)
  have h15 : p true 0 4 := Classical.byContradiction (fun t => c4 h h11 t)
  have h16 : p true 3 4 := Classical.byContradiction (fun t => c16 h h12 t)
  have h17 : ¬ p true 4 6 := fun t => c645 h _x24 _x23 h6 t h13 _x38
  have h18 : ¬ p true 1 2 := fun t => c135 h h3 h15 h6 t _x29 _x38
  have h19 : ¬ p true 3 6 := fun t => c705 h h15 _x24 t h13 h14 h6
  have h20 : ¬ p true 1 5 := fun t => c113 h h15 _x24 _x29 t h14 h6
  have h21 : ¬ p true 0 6 := fun t => c635 h t _x23 h6 h16 _x38 h13
  exact c1401 h _x22 h18 h7 h20 h21 _x36 h19 h17
theorem c5392 (_x34 : p true 2 4) (_x27 : p true 0 6) (_x36 : ¬ p true 2 6) (_x18 : p false 3 6) (_x40 : ¬ p true 4 5) (_x1 : p false 0 1) (_x24 : p true 0 3) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h1 : ¬ p false 0 5 := fun t => c5385 h t _x18 h0 _x1 _x24 _x12 _x29 _x23 _x38
  have h2 : p true 0 5 := Classical.byContradiction (fun t => c5 h h1 t)
  have h3 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h4 : ¬ p true 1 4 := fun t => c91 h h2 _x23 _x34 t _x29 _x38
  have h5 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h4)
  have h6 : ¬ p false 5 6 := fun t => c752 h h5 h3 _x12 _x18 t h0
  have h7 : p true 5 6 := Classical.byContradiction (fun t => c21 h h6 t)
  have h8 : ¬ p true 4 6 := fun t => c645 h _x24 _x23 _x34 t h7 _x38
  have h9 : ¬ p true 1 2 := fun t => c311 h _x27 _x23 t _x29 _x38 h7
  have h10 : ¬ p true 3 4 := fun t => c635 h _x27 _x23 _x34 t _x38 h7
  have h11 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h8)
  have h12 : ¬ p false 0 4 := fun t => c144 h t _x1 h3 _x12 _x18 h11
  have h13 : ¬ p false 1 5 := fun t => c750 h t h3 _x12 _x18 h11 h0
  have h14 : p true 0 4 := Classical.byContradiction (fun t => c4 h h12 t)
  have h15 : p true 1 5 := Classical.byContradiction (fun t => c10 h h13 t)
  have h16 : ¬ p true 2 3 := fun t => c137 h h2 h14 _x34 t _x29 h15
  have h17 : ¬ p true 2 5 := fun t => c113 h h14 _x24 _x29 h15 t _x34
  exact c1487 h h9 h16 h17 _x36 h4 h10 _x40 h8
theorem c5393 (_x41 : ¬ p true 4 6) (_x30 : ¬ p true 1 4) (_x3 : ¬ p false 0 3) (_x9 : p false 1 4) (_x31 : p true 1 5) (_x21 : ¬ p false 5 6) (_x28 : ¬ p true 1 2) (_x42 : p true 5 6) (_x6 : ¬ p false 0 6) (_x36 : ¬ p true 2 6) (_x18 : p false 3 6) (_x40 : ¬ p true 4 5) (_x1 : p false 0 1) (_x24 : p true 0 3) (_x7 : p false 1 2) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) : False := by
  have h0 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h2 : ¬ p false 3 5 := fun t => c780 h _x9 _x7 h0 _x18 t h1
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h4 : ¬ p true 2 3 := fun t => c323 h h3 _x23 t _x29 _x31 _x42
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h6 : ¬ p false 0 4 := fun t => c144 h t _x1 _x7 _x12 _x18 h5
  have h7 : ¬ p false 1 5 := fun t => c750 h t _x7 _x12 _x18 h5 h1
  have h8 : ¬ p false 0 2 := fun t => c176 h t _x1 _x9 h5 _x18 _x12
  have h9 : p true 0 4 := Classical.byContradiction (fun t => c4 h h6 t)
  have h10 : p false 2 5 := Classical.byContradiction (fun t => c1065 h h8 _x3 h6 _x6 h7 t h2 _x21)
  have h11 : ¬ p true 3 4 := fun t => c595 h h3 h9 t _x29 _x31 _x42
  have h12 : ¬ p false 1 6 := fun t => c842 h t _x9 h1 h10 _x12 _x18
  have h13 : p true 2 5 := Classical.byContradiction (fun t => c1487 h _x28 h4 t _x36 _x30 h11 _x40 _x41)
  have h14 : p true 1 6 := Classical.byContradiction (fun t => c11 h h12 t)
  exact c337 h _x24 _x23 h13 _x42 h14 _x29
theorem c5394 (_x41 : p true 4 6) (_x31 : p true 1 5) (_x42 : p true 5 6) (_x27 : p true 0 6) (_x15 : p false 2 6) (_x26 : p true 0 5) (_x18 : p false 3 6) (_x1 : p false 0 1) (_x24 : p true 0 3) (_x7 : p false 1 2) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 3 4 := fun t => c611 h _x27 _x26 _x31 _x29 t _x41
  have h1 : ¬ p true 0 4 := fun t => c557 h t _x24 _x29 _x31 _x42 _x41
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h0)
  have h3 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h1)
  exact c150 h h3 _x1 _x7 _x15 _x18 h2
theorem c5395 (_x31 : p true 1 5) (_x21 : ¬ p false 5 6) (_x42 : p true 5 6) (_x6 : ¬ p false 0 6) (_x36 : ¬ p true 2 6) (_x18 : p false 3 6) (_x40 : ¬ p true 4 5) (_x1 : p false 0 1) (_x24 : p true 0 3) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h1 : ¬ p true 1 2 := fun t => c311 h h0 _x23 t _x29 _x38 _x42
  have h2 : ¬ p true 2 4 := fun t => c5392 h t h0 _x36 _x18 _x40 _x1 _x24 _x12 _x29 _x23 _x38
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h2)
  have h4 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h6 : ¬ p false 0 5 := fun t => c5385 h t _x18 h5 _x1 _x24 _x12 _x29 _x23 _x38
  have h7 : p true 0 5 := Classical.byContradiction (fun t => c5 h h6 t)
  have h8 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h9 : ¬ p true 4 6 := fun t => c5394 h t _x31 _x42 h0 h4 h7 _x18 _x1 _x24 h8 _x29
  have h10 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h9)
  have h11 : ¬ p false 0 4 := fun t => c144 h t _x1 h8 _x12 _x18 h10
  have h12 : p true 0 4 := Classical.byContradiction (fun t => c4 h h11 t)
  have h13 : ¬ p false 0 3 := fun t => c148 h t _x1 h8 h3 h10 _x18
  have h14 : ¬ p true 1 4 := fun t => c587 h h0 h12 t _x29 _x38 _x42
  have h15 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h14)
  exact c5393 h h9 h14 h13 h15 _x31 _x21 h1 _x42 _x6 _x36 _x18 _x40 _x1 _x24 h8 _x12 _x29 _x23
theorem c5396 (_x21 : ¬ p false 5 6) (_x42 : p true 5 6) (_x6 : ¬ p false 0 6) (_x36 : ¬ p true 2 6) (_x18 : p false 3 6) (_x40 : ¬ p true 4 5) (_x1 : p false 0 1) (_x24 : p true 0 3) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h1 : ¬ p true 2 4 := fun t => c5392 h t h0 _x36 _x18 _x40 _x1 _x24 _x12 _x29 _x23 _x38
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h1)
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h5 : ¬ p false 0 5 := fun t => c5385 h t _x18 h4 _x1 _x24 _x12 _x29 _x23 _x38
  have h6 : p true 0 5 := Classical.byContradiction (fun t => c5 h h5 t)
  have h7 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h8 : ¬ p true 1 5 := fun t => c5395 h t _x21 _x42 _x6 _x36 _x18 _x40 _x1 _x24 _x12 _x29 _x23 _x38
  have h9 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h8)
  have h10 : ¬ p false 4 6 := fun t => c750 h h9 h7 _x12 _x18 t h4
  have h11 : ¬ p false 0 3 := fun t => c66 h t _x1 h9 h4 h2 _x12
  have h12 : ¬ p false 1 6 := fun t => c858 h t h9 h4 h2 _x12 _x18
  have h13 : ¬ p false 3 4 := fun t => c778 h h9 h7 h3 _x18 t h4
  have h14 : ¬ p false 1 3 := fun t => c818 h h9 t _x18 h3 h2 h4
  have h15 : p true 4 6 := Classical.byContradiction (fun t => c20 h h10 t)
  have h16 : p false 3 5 := Classical.byContradiction (fun t => c1724 h h11 h14 h13 t _x6 h12 h10 _x21)
  have h17 : ¬ p true 1 4 := fun t => c553 h h6 _x24 _x29 t h15 _x42
  have h18 : ¬ p false 1 4 := fun t => c832 h h9 t h2 h3 _x18 h16
  exact c9 h h18 h17
theorem c5397 (_x42 : p true 5 6) (_x6 : ¬ p false 0 6) (_x36 : ¬ p true 2 6) (_x18 : p false 3 6) (_x40 : ¬ p true 4 5) (_x1 : p false 0 1) (_x24 : p true 0 3) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h3 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h4 : p false 5 6 := Classical.byContradiction (fun t => c5396 h t _x42 _x6 _x36 _x18 _x40 _x1 _x24 _x12 _x29 _x23 _x38)
  have h5 : ¬ p false 1 4 := fun t => c752 h t h3 _x12 _x18 h4 h2
  have h6 : ¬ p false 0 4 := fun t => c392 h t _x1 h3 h1 h4 h2
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c9 h h5 t)
  have h8 : p true 0 4 := Classical.byContradiction (fun t => c4 h h6 t)
  exact c587 h h0 h8 h7 _x29 _x38 _x42
theorem c5398 (_x18 : p false 3 6) (_x40 : ¬ p true 4 5) (_x22 : ¬ p true 0 1) (_x24 : p true 0 3) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h2 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h3 : ¬ p false 0 5 := fun t => c5385 h t _x18 h0 h1 _x24 _x12 _x29 _x23 _x38
  have h4 : p true 0 5 := Classical.byContradiction (fun t => c5 h h3 t)
  have h5 : ¬ p true 2 6 := fun t => c5389 h t _x18 _x40 _x22 _x24 _x12 _x29 _x23 _x38
  have h6 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h5)
  have h7 : ¬ p false 0 6 := fun t => c5391 h t h5 _x18 h0 _x22 _x24 _x12 _x29 _x23 _x38
  have h8 : p true 0 6 := Classical.byContradiction (fun t => c6 h h7 t)
  have h9 : ¬ p true 2 4 := fun t => c5392 h t h8 h5 _x18 _x40 h1 _x24 _x12 _x29 _x23 _x38
  have h10 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h9)
  have h11 : ¬ p true 5 6 := fun t => c5397 h t h7 h5 _x18 _x40 h1 _x24 _x12 _x29 _x23 _x38
  have h12 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h11)
  have h13 : ¬ p false 1 4 := fun t => c752 h t h2 _x12 _x18 h12 h0
  have h14 : ¬ p false 1 3 := fun t => c760 h t h2 h10 h0 h12 _x18
  have h15 : ¬ p false 0 4 := fun t => c392 h t h1 h2 h6 h12 h0
  have h16 : p true 1 4 := Classical.byContradiction (fun t => c9 h h13 t)
  have h17 : p true 0 4 := Classical.byContradiction (fun t => c4 h h15 t)
  have h18 : ¬ p true 4 6 := fun t => c615 h h8 h4 _x38 _x29 h16 t
  have h19 : ¬ p true 2 5 := fun t => c103 h h17 _x23 t _x38 _x29 h16
  have h20 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h18)
  have h21 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h19)
  have h22 : ¬ p false 1 5 := fun t => c750 h t h2 _x12 _x18 h20 h0
  have h23 : ¬ p false 0 3 := fun t => c148 h t h1 h2 h10 h20 _x18
  have h24 : p true 1 5 := Classical.byContradiction (fun t => c10 h h22 t)
  have h25 : p false 1 6 := Classical.byContradiction (fun t => c862 h h23 h15 h3 h7 h14 h13 h22 t)
  have h26 : ¬ p true 3 6 := fun t => c591 h h8 h17 h16 h24 _x38 t
  have h27 : ¬ p true 2 3 := fun t => c89 h h17 _x23 t _x38 h24 h16
  have h28 : ¬ p false 3 4 := fun t => c770 h h25 h2 h21 h0 t _x18
  have h29 : p true 3 4 := Classical.byContradiction (fun t => c16 h h28 t)
  have h30 : ¬ p true 1 2 := fun t => c75 h h4 _x23 t h16 h29 _x38
  have h31 : ¬ p true 1 6 := fun t => c617 h h8 h4 _x38 h29 h16 t
  exact c1587 h h30 h27 h9 h19 h31 h26 h18 h11
theorem c5399 (_x20 : p false 4 6) (_x13 : p false 2 4) (_x30 : p true 1 4) (_x15 : p false 2 6) (_x21 : p false 5 6) (_x6 : ¬ p false 0 6) (_x18 : ¬ p false 3 6) (_x19 : p false 4 5) (_x1 : p false 0 1) (_x7 : p false 1 2) (_x12 : p false 2 3) (_x38 : p true 3 5) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h1 : ¬ p false 0 4 := fun t => c392 h t _x1 _x7 _x15 _x21 _x19
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c4 h h1 t)
  have h3 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h4 : ¬ p true 1 5 := fun t => c591 h h0 h2 _x30 t _x38 h3
  have h5 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h4)
  have h6 : ¬ p false 0 5 := fun t => c384 h t _x1 _x7 _x13 _x20 _x21
  have h7 : ¬ p false 1 3 := fun t => c792 h h5 t _x12 _x13 _x20 _x21
  have h8 : ¬ p false 3 4 := fun t => c744 h h5 _x7 _x12 t _x20 _x21
  have h9 : ¬ p false 0 2 := fun t => c412 h t _x1 h5 _x19 _x20 _x15
  have h10 : p true 0 5 := Classical.byContradiction (fun t => c5 h h6 t)
  have h11 : p false 3 5 := Classical.byContradiction (fun t => c963 h h9 h1 h6 _x6 h7 h8 t _x18)
  have h12 : ¬ p true 1 6 := fun t => c593 h h10 h2 _x30 t h3 _x38
  have h13 : ¬ p false 1 6 := fun t => c746 h t _x7 _x12 h11 _x19 _x20
  exact c11 h h13 h12
theorem c5400 (_x30 : p true 1 4) (_x36 : ¬ p true 2 6) (_x42 : ¬ p true 5 6) (_x6 : ¬ p false 0 6) (_x18 : ¬ p false 3 6) (_x40 : ¬ p true 4 5) (_x1 : p false 0 1) (_x24 : p true 0 3) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h4 : ¬ p false 0 4 := fun t => c392 h t _x1 h0 h3 h1 h2
  have h5 : p true 0 4 := Classical.byContradiction (fun t => c4 h h4 t)
  have h6 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h7 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h8 : ¬ p true 2 4 := fun t => c211 h h6 _x23 t _x30 _x29 h7
  have h9 : ¬ p true 1 5 := fun t => c591 h h6 h5 _x30 t _x38 h7
  have h10 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h8)
  have h11 : ¬ p false 4 6 := fun t => c5399 h t h10 _x30 h3 h1 _x6 _x18 h2 _x1 h0 _x12 _x38
  have h12 : p true 4 6 := Classical.byContradiction (fun t => c20 h h11 t)
  have h13 : ¬ p true 0 5 := fun t => c615 h h6 t _x38 _x29 _x30 h12
  have h14 : ¬ p true 1 2 := fun t => c197 h _x24 _x23 t _x30 h12 h7
  have h15 : ¬ p true 2 3 := fun t => c203 h h6 _x23 t _x29 _x30 h12
  exact c1539 h h14 h15 h8 _x36 h13 h9 _x40 _x42
theorem c5401 (_x41 : p true 4 6) (_x36 : ¬ p true 2 6) (_x42 : ¬ p true 5 6) (_x6 : ¬ p false 0 6) (_x40 : ¬ p true 4 5) (_x22 : ¬ p true 0 1) (_x24 : p true 0 3) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h4 : ¬ p false 3 6 := fun t => c5398 h t _x40 _x22 _x24 _x12 _x29 _x23 _x38
  have h5 : ¬ p true 1 4 := fun t => c5400 h t _x36 _x42 _x6 h4 _x40 h3 _x24 _x12 _x29 _x23 _x38
  have h6 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h5)
  have h7 : ¬ p false 0 2 := fun t => c400 h t h3 h6 h2 h1 h0
  have h8 : ¬ p false 1 3 := fun t => c800 h h6 t _x12 h0 h1 h2
  have h9 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h10 : ¬ p false 0 4 := fun t => c392 h t h3 h9 h0 h1 h2
  have h11 : p true 0 4 := Classical.byContradiction (fun t => c4 h h10 t)
  have h12 : p true 3 6 := Classical.byContradiction (fun t => c18 h h4 t)
  have h13 : ¬ p true 1 6 := fun t => c5033 h _x29 _x41 h1 h11 _x23 h6 _x38 h0 h3 t _x24
  have h14 : ¬ p true 1 2 := fun t => c193 h h11 _x23 t _x29 h12 _x41
  have h15 : ¬ p true 2 5 := fun t => c649 h h11 _x23 t _x38 h12 _x41
  have h16 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h13)
  have h17 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h15)
  have h18 : p true 0 5 := Classical.byContradiction (fun t => c1349 h _x22 h14 h5 h13 t h15 _x40 _x42)
  have h19 : ¬ p false 3 4 := fun t => c834 h h16 h6 t _x12 h17 h1
  have h20 : ¬ p false 3 5 := fun t => c844 h h16 h6 h2 t _x12 h0
  have h21 : ¬ p true 2 4 := fun t => c643 h h18 _x23 t _x41 h12 _x38
  have h22 : p false 0 5 := Classical.byContradiction (fun t => c963 h h7 h10 t _x6 h8 h19 h20 h4)
  have h23 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h21)
  exact c396 h h22 h3 h6 h23 h0 h1
theorem c5402 (_x36 : ¬ p true 2 6) (_x42 : ¬ p true 5 6) (_x6 : ¬ p false 0 6) (_x40 : ¬ p true 4 5) (_x22 : ¬ p true 0 1) (_x24 : p true 0 3) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h2 : ¬ p false 3 6 := fun t => c5398 h t _x40 _x22 _x24 _x12 _x29 _x23 _x38
  have h3 : p true 3 6 := Classical.byContradiction (fun t => c18 h h2 t)
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h5 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h6 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h7 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h8 : ¬ p false 0 4 := fun t => c392 h t h5 h6 h7 h0 h4
  have h9 : p true 0 4 := Classical.byContradiction (fun t => c4 h h8 t)
  have h10 : ¬ p true 1 4 := fun t => c5400 h t _x36 _x42 _x6 h2 _x40 h5 _x24 _x12 _x29 _x23 _x38
  have h11 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h10)
  have h12 : ¬ p false 1 3 := fun t => c800 h h11 t _x12 h7 h0 h4
  have h13 : ¬ p false 0 2 := fun t => c400 h t h5 h11 h4 h0 h7
  have h14 : ¬ p true 4 6 := fun t => c5401 h t _x36 _x42 _x6 _x40 _x22 _x24 _x12 _x29 _x23 _x38
  have h15 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h14)
  have h16 : ¬ p false 0 5 := fun t => c390 h t h5 h6 h7 h15 h4
  have h17 : ¬ p false 3 5 := fun t => c748 h h11 h6 _x12 t h0 h15
  have h18 : ¬ p false 0 3 := fun t => c174 h t h5 h11 h15 h7 _x12
  have h19 : p true 0 5 := Classical.byContradiction (fun t => c5 h h16 t)
  have h20 : p false 3 4 := Classical.byContradiction (fun t => c963 h h13 h8 h16 _x6 h12 t h17 h2)
  have h21 : ¬ p false 1 5 := fun t => c836 h t h11 h20 _x12 h7 h0
  have h22 : ¬ p false 1 6 := fun t => c742 h t h6 _x12 h20 h4 h0
  have h23 : p true 1 5 := Classical.byContradiction (fun t => c10 h h21 t)
  have h24 : p true 1 6 := Classical.byContradiction (fun t => c11 h h22 t)
  have h25 : ¬ p true 2 5 := fun t => c331 h h1 _x23 t h23 _x29 h3
  have h26 : ¬ p true 3 4 := fun t => c599 h h1 h9 t _x38 h23 h24
  have h27 : ¬ p true 2 3 := fun t => c329 h h19 _x23 t h3 h24 h23
  exact c5030 h h26 h9 _x23 h10 h17 _x36 h19 h27 h5 h22 h18 h25
theorem c5403 (_x20 : p false 4 6) (_x15 : p false 2 6) (_x9 : p false 1 4) (_x36 : p true 2 6) (_x21 : p false 5 6) (_x6 : ¬ p false 0 6) (_x18 : ¬ p false 3 6) (_x19 : p false 4 5) (_x1 : p false 0 1) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p false 0 2 := fun t => c400 h t _x1 _x9 _x19 _x21 _x15
  have h1 : ¬ p false 1 3 := fun t => c800 h _x9 t _x12 _x15 _x21 _x19
  have h2 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h3 : ¬ p false 0 4 := fun t => c392 h t _x1 h2 _x15 _x21 _x19
  have h4 : ¬ p false 0 5 := fun t => c390 h t _x1 h2 _x15 _x20 _x19
  have h5 : ¬ p false 3 5 := fun t => c748 h _x9 h2 _x12 t _x21 _x20
  have h6 : p true 0 5 := Classical.byContradiction (fun t => c5 h h4 t)
  have h7 : p false 3 4 := Classical.byContradiction (fun t => c963 h h0 h3 h4 _x6 h1 t h5 _x18)
  have h8 : ¬ p true 1 6 := fun t => c339 h h6 _x23 _x36 t _x29 _x38
  have h9 : ¬ p false 1 6 := fun t => c742 h t h2 _x12 h7 _x19 _x21
  exact c11 h h9 h8
theorem c5404 (_x15 : p false 2 6) (_x30 : ¬ p true 1 4) (_x9 : p false 1 4) (_x42 : ¬ p true 5 6) (_x6 : ¬ p false 0 6) (_x40 : ¬ p true 4 5) (_x22 : ¬ p true 0 1) (_x24 : p true 0 3) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c5402 h t _x42 _x6 _x40 _x22 _x24 _x12 _x29 _x23 _x38)
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h2 : ¬ p false 3 6 := fun t => c5398 h t _x40 _x22 _x24 _x12 _x29 _x23 _x38
  have h3 : p true 3 6 := Classical.byContradiction (fun t => c18 h h2 t)
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h5 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h6 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h7 : ¬ p false 0 4 := fun t => c392 h t h5 h6 _x15 h1 h4
  have h8 : p true 0 4 := Classical.byContradiction (fun t => c4 h h7 t)
  have h9 : ¬ p false 4 6 := fun t => c5403 h t _x15 _x9 h0 h1 _x6 h2 h4 h5 _x12 _x29 _x23 _x38
  have h10 : p true 4 6 := Classical.byContradiction (fun t => c20 h h9 t)
  have h11 : ¬ p true 1 6 := fun t => c5033 h _x29 h10 h1 h8 _x23 _x9 _x38 _x15 h5 t _x24
  have h12 : ¬ p true 1 2 := fun t => c229 h h8 _x24 _x29 t h0 h10
  have h13 : ¬ p true 2 5 := fun t => c649 h h8 _x23 t _x38 h3 h10
  have h14 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h11)
  have h15 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h13)
  have h16 : p true 0 5 := Classical.byContradiction (fun t => c1349 h _x22 h12 _x30 h11 t h13 _x40 _x42)
  have h17 : ¬ p false 3 4 := fun t => c834 h h14 _x9 t _x12 h15 h1
  have h18 : ¬ p true 3 4 := fun t => c663 h h16 _x23 h0 h10 t _x38
  exact c16 h h17 h18
theorem c5405 (_x26 : p true 0 5) (_x41 : p true 4 6) (_x36 : p true 2 6) (_x21 : p false 5 6) (_x19 : p false 4 5) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h1 : ¬ p true 1 6 := fun t => c339 h _x26 _x23 _x36 t _x29 _x38
  have h2 : ¬ p true 3 4 := fun t => c663 h _x26 _x23 _x36 _x41 t _x38
  have h3 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h1)
  have h4 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h2)
  exact c742 h h3 h0 _x12 h4 _x19 _x21
theorem c5406 (_x41 : p true 4 6) (_x30 : ¬ p true 1 4) (_x9 : p false 1 4) (_x42 : ¬ p true 5 6) (_x6 : ¬ p false 0 6) (_x40 : ¬ p true 4 5) (_x22 : ¬ p true 0 1) (_x24 : p true 0 3) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c5402 h t _x42 _x6 _x40 _x22 _x24 _x12 _x29 _x23 _x38)
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h4 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h5 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h6 : ¬ p true 0 5 := fun t => c5405 h t _x41 h0 h1 h3 _x12 _x29 _x23 _x38
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h6)
  have h8 : ¬ p false 3 4 := fun t => c22 h h7 h4 h5 _x12 t h3
  have h9 : p true 3 4 := Classical.byContradiction (fun t => c16 h h8 t)
  have h10 : ¬ p true 1 2 := fun t => c191 h h2 _x23 t _x29 h9 _x41
  have h11 : ¬ p true 2 5 := fun t => c647 h h2 _x23 t _x38 h9 _x41
  have h12 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h11)
  have h13 : p true 1 6 := Classical.byContradiction (fun t => c1349 h _x22 h10 _x30 t h6 h11 _x40 _x42)
  have h14 : ¬ p true 1 5 := fun t => c341 h _x24 _x23 h0 h13 t _x38
  have h15 : ¬ p true 2 4 := fun t => c217 h _x24 _x23 t _x41 h13 _x29
  have h16 : ¬ p true 0 4 := fun t => c219 h t _x23 h0 h13 _x29 h9
  have h17 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h14)
  have h18 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h15)
  have h19 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h16)
  have h20 : ¬ p false 1 6 := fun t => c476 h h7 h19 h18 h5 t h1
  exact c2057 h _x12 _x6 h20 h17 h4 h7 _x9 h5 h19 h12
theorem c5407 (_x26 : ¬ p true 0 5) (_x20 : p false 4 6) (_x15 : ¬ p false 2 6) (_x9 : p false 1 4) (_x36 : p true 2 6) (_x42 : ¬ p true 5 6) (_x27 : p true 0 6) (_x18 : ¬ p false 3 6) (_x40 : ¬ p true 4 5) (_x1 : p false 0 1) (_x24 : p true 0 3) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h1 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h2 : ¬ p false 3 5 := fun t => c748 h _x9 h1 _x12 t h0 _x20
  have h3 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h6 : ¬ p false 3 4 := fun t => c22 h h5 _x1 h1 _x12 t h4
  have h7 : ¬ p false 0 3 := fun t => c114 h h5 t _x12 h1 _x9 h4
  have h8 : ¬ p false 0 2 := fun t => c432 h h5 t h1 _x9 _x20 h0
  have h9 : ¬ p false 2 4 := fun t => c384 h h5 _x1 h1 t _x20 h0
  have h10 : p true 3 4 := Classical.byContradiction (fun t => c16 h h6 t)
  have h11 : p true 2 4 := Classical.byContradiction (fun t => c13 h h9 t)
  have h12 : p false 2 5 := Classical.byContradiction (fun t => c1418 h h8 h9 t _x15 h7 h6 h2 _x18)
  have h13 : ¬ p true 1 6 := fun t => c215 h _x27 _x23 h11 h10 _x29 t
  have h14 : ¬ p false 0 4 := fun t => c388 h t _x1 h1 h12 h0 _x20
  have h15 : p true 0 4 := Classical.byContradiction (fun t => c4 h h14 t)
  have h16 : ¬ p true 1 2 := fun t => c259 h _x27 h15 h10 _x29 t _x36
  have h17 : ¬ p true 2 5 := fun t => c719 h _x27 h15 h10 _x38 t _x36
  exact c2657 h h16 h13 _x40 _x23 _x26 h17 _x42 _x36 h3 h15 h11 _x24
theorem c5408 (_x30 : ¬ p true 1 4) (_x9 : p false 1 4) (_x42 : ¬ p true 5 6) (_x6 : ¬ p false 0 6) (_x40 : ¬ p true 4 5) (_x22 : ¬ p true 0 1) (_x24 : p true 0 3) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c5402 h t _x42 _x6 _x40 _x22 _x24 _x12 _x29 _x23 _x38)
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h3 : ¬ p false 3 6 := fun t => c5398 h t _x40 _x22 _x24 _x12 _x29 _x23 _x38
  have h4 : p true 3 6 := Classical.byContradiction (fun t => c18 h h3 t)
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h6 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h7 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h8 : ¬ p false 2 6 := fun t => c5404 h t _x30 _x9 _x42 _x6 _x40 _x22 _x24 _x12 _x29 _x23 _x38
  have h9 : ¬ p true 4 6 := fun t => c5406 h t _x30 _x9 _x42 _x6 _x40 _x22 _x24 _x12 _x29 _x23 _x38
  have h10 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h9)
  have h11 : ¬ p false 3 5 := fun t => c748 h _x9 h7 _x12 t h1 h10
  have h12 : p true 0 5 := Classical.byContradiction (fun t => c5407 h t h10 h8 _x9 h0 _x42 h2 h3 _x40 h6 _x24 _x12 _x29 _x23 _x38)
  have h13 : ¬ p true 1 6 := fun t => c339 h h12 _x23 h0 t _x29 _x38
  have h14 : ¬ p true 1 5 := fun t => c343 h h12 _x23 h0 h4 _x29 t
  have h15 : ¬ p true 1 2 := fun t => c379 h h2 h12 _x38 _x29 t h0
  have h16 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h13)
  have h17 : ¬ p false 3 4 := fun t => c742 h h16 h7 _x12 t h5 h1
  have h18 : p true 3 4 := Classical.byContradiction (fun t => c16 h h17 t)
  have h19 : ¬ p true 2 4 := fun t => c737 h h2 h12 _x38 h18 t h0
  have h20 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h19)
  have h21 : p true 0 4 := Classical.byContradiction (fun t => c1299 h _x22 h15 h14 h13 t h19 _x40 h9)
  have h22 : ¬ p false 0 5 := fun t => c384 h t h6 h7 h20 h10 h1
  have h23 : ¬ p false 1 3 := fun t => c790 h h16 t _x12 h20 h5 h1
  have h24 : ¬ p false 0 2 := fun t => c428 h t h6 h16 h1 h5 h20
  have h25 : ¬ p true 2 5 := fun t => c719 h h2 h21 h18 _x38 t h0
  have h26 : p false 0 4 := Classical.byContradiction (fun t => c963 h h24 t h22 _x6 h23 h17 h11 h3)
  have h27 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h25)
  exact c388 h h26 h6 h7 h27 h1 h10
theorem c5409 (_x9 : p false 1 4) (_x42 : ¬ p true 5 6) (_x6 : ¬ p false 0 6) (_x40 : ¬ p true 4 5) (_x22 : ¬ p true 0 1) (_x24 : p true 0 3) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c5402 h t _x42 _x6 _x40 _x22 _x24 _x12 _x29 _x23 _x38)
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h3 : ¬ p false 3 6 := fun t => c5398 h t _x40 _x22 _x24 _x12 _x29 _x23 _x38
  have h4 : p true 3 6 := Classical.byContradiction (fun t => c18 h h3 t)
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h6 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h7 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h8 : p true 1 4 := Classical.byContradiction (fun t => c5408 h t _x9 _x42 _x6 _x40 _x22 _x24 _x12 _x29 _x23 _x38)
  have h9 : ¬ p true 2 4 := fun t => c231 h h2 _x24 _x29 h8 t h0
  have h10 : ¬ p true 4 6 := fun t => c225 h _x24 _x23 h0 t h8 _x29
  have h11 : ¬ p true 0 4 := fun t => c223 h t _x23 h0 h4 _x29 h8
  have h12 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h9)
  have h13 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h10)
  have h14 : ¬ p false 2 6 := fun t => c5399 h h13 h12 h8 t h1 _x6 h3 h5 h6 h7 _x12 _x38
  have h15 : p true 0 5 := Classical.byContradiction (fun t => c5407 h t h13 h14 _x9 h0 _x42 h2 h3 _x40 h6 _x24 _x12 _x29 _x23 _x38)
  have h16 : ¬ p true 1 6 := fun t => c339 h h15 _x23 h0 t _x29 _x38
  have h17 : ¬ p true 1 5 := fun t => c343 h h15 _x23 h0 h4 _x29 t
  have h18 : ¬ p true 1 2 := fun t => c379 h h2 h15 _x38 _x29 t h0
  exact c1299 h _x22 h18 h17 h16 h11 h9 _x40 h10
theorem c5410 (_x42 : ¬ p true 5 6) (_x6 : ¬ p false 0 6) (_x40 : ¬ p true 4 5) (_x22 : ¬ p true 0 1) (_x24 : p true 0 3) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h1 : ¬ p false 3 6 := fun t => c5398 h t _x40 _x22 _x24 _x12 _x29 _x23 _x38
  have h2 : p true 3 6 := Classical.byContradiction (fun t => c18 h h1 t)
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h4 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h5 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h6 : p true 2 6 := Classical.byContradiction (fun t => c5402 h t _x42 _x6 _x40 _x22 _x24 _x12 _x29 _x23 _x38)
  have h7 : ¬ p false 1 4 := fun t => c5409 h t _x42 _x6 _x40 _x22 _x24 _x12 _x29 _x23 _x38
  have h8 : p true 1 4 := Classical.byContradiction (fun t => c9 h h7 t)
  have h9 : ¬ p true 2 4 := fun t => c231 h h0 _x24 _x29 h8 t h6
  have h10 : ¬ p true 4 6 := fun t => c225 h _x24 _x23 h6 t h8 _x29
  have h11 : ¬ p true 0 4 := fun t => c223 h t _x23 h6 h2 _x29 h8
  have h12 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h9)
  have h13 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h10)
  have h14 : ¬ p false 0 5 := fun t => c384 h t h3 h4 h12 h13 h5
  have h15 : p true 0 5 := Classical.byContradiction (fun t => c5 h h14 t)
  have h16 : ¬ p true 1 6 := fun t => c339 h h15 _x23 h6 t _x29 _x38
  have h17 : ¬ p true 1 5 := fun t => c343 h h15 _x23 h6 h2 _x29 t
  have h18 : ¬ p true 1 2 := fun t => c379 h h0 h15 _x38 _x29 t h6
  exact c1299 h _x22 h18 h17 h16 h11 h9 _x40 h10
theorem c5411 (_x41 : ¬ p true 4 6) (_x21 : p false 5 6) (_x36 : p true 2 6) (_x6 : ¬ p false 0 6) (_x40 : ¬ p true 4 5) (_x22 : ¬ p true 0 1) (_x24 : p true 0 3) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p true 5 6 := Classical.byContradiction (fun t => c5410 h t _x6 _x40 _x22 _x24 _x12 _x29 _x23 _x38)
  have h1 : ¬ p true 1 5 := fun t => c345 h _x24 _x23 _x36 h0 t _x29
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h1)
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h4 : ¬ p true 1 2 := fun t => c311 h h3 _x23 t _x29 _x38 h0
  have h5 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h6 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h8 : ¬ p false 3 4 := fun t => c744 h h2 h6 _x12 t h7 _x21
  have h9 : p true 3 4 := Classical.byContradiction (fun t => c16 h h8 t)
  have h10 : ¬ p true 0 4 := fun t => c667 h t _x23 _x36 h0 _x38 h9
  have h11 : ¬ p true 2 4 := fun t => c635 h h3 _x23 t h9 _x38 h0
  have h12 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h10)
  have h13 : p true 1 6 := Classical.byContradiction (fun t => c1299 h _x22 h4 h1 t h10 h11 _x40 _x41)
  have h14 : ¬ p false 2 5 := fun t => c388 h h12 h5 h6 t _x21 h7
  have h15 : ¬ p true 2 5 := fun t => c337 h _x24 _x23 t h0 h13 _x29
  exact c14 h h14 h15
theorem c5412 (_x21 : p false 5 6) (_x36 : p true 2 6) (_x6 : ¬ p false 0 6) (_x40 : ¬ p true 4 5) (_x22 : ¬ p true 0 1) (_x24 : p true 0 3) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p true 5 6 := Classical.byContradiction (fun t => c5410 h t _x6 _x40 _x22 _x24 _x12 _x29 _x23 _x38)
  have h1 : ¬ p true 1 5 := fun t => c345 h _x24 _x23 _x36 h0 t _x29
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h1)
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h4 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h5 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h6 : p true 4 6 := Classical.byContradiction (fun t => c5411 h t _x21 _x36 _x6 _x40 _x22 _x24 _x12 _x29 _x23 _x38)
  have h7 : ¬ p true 2 4 := fun t => c645 h _x24 _x23 t h6 h0 _x38
  have h8 : ¬ p true 1 4 := fun t => c225 h _x24 _x23 _x36 h6 t _x29
  have h9 : ¬ p true 0 5 := fun t => c5405 h t h6 _x36 _x21 h3 _x12 _x29 _x23 _x38
  have h10 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h7)
  have h11 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h8)
  have h12 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h9)
  have h13 : ¬ p false 1 3 := fun t => c34 h h12 h4 t _x12 h10 h3
  have h14 : ¬ p false 3 5 := fun t => c46 h h12 h4 h11 h10 _x12 t
  have h15 : ¬ p false 0 3 := fun t => c66 h t h4 h2 h3 h10 _x12
  have h16 : ¬ p false 3 4 := fun t => c22 h h12 h4 h5 _x12 t h3
  have h17 : ¬ p false 2 6 := fun t => c396 h h12 h4 h11 h10 t _x21
  have h18 : ¬ p false 4 6 := fun t => c384 h h12 h4 h5 h10 t _x21
  have h19 : p false 1 6 := Classical.byContradiction (fun t => c1726 h h15 h13 h16 h14 _x6 t h17 h18)
  have h20 : p true 3 4 := Classical.byContradiction (fun t => c16 h h16 t)
  have h21 : ¬ p false 0 4 := fun t => c476 h h12 t h10 h5 h19 _x21
  have h22 : ¬ p true 0 4 := fun t => c667 h t _x23 _x36 h0 _x38 h20
  exact c4 h h21 h22
theorem c5413 (_x16 : ¬ p false 3 4) (_x20 : ¬ p false 4 6) (_x17 : ¬ p false 3 5) (_x4 : p false 0 4) (_x3 : ¬ p false 0 3) (_x9 : p false 1 4) (_x41 : p true 4 6) (_x21 : ¬ p false 5 6) (_x10 : p false 1 5) (_x36 : p true 2 6) (_x42 : p true 5 6) (_x6 : ¬ p false 0 6) (_x1 : p false 0 1) (_x24 : p true 0 3) (_x7 : p false 1 2) (_x12 : p false 2 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 2 4 := fun t => c645 h _x24 _x23 t _x41 _x42 _x38
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h0)
  have h2 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h3 : ¬ p true 0 5 := fun t => c663 h t _x23 _x36 _x41 h2 _x38
  have h4 : ¬ p true 2 5 := fun t => c657 h _x24 _x23 t _x42 _x41 h2
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h6 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h4)
  have h7 : ¬ p false 1 3 := fun t => c136 h h5 _x4 h1 _x12 t _x10
  have h8 : p false 1 6 := Classical.byContradiction (fun t => c2057 h _x12 _x6 t _x10 _x1 h5 _x9 _x7 _x4 h6)
  have h9 : p false 2 6 := Classical.byContradiction (fun t => c1723 h _x3 h7 _x16 _x17 _x6 t _x20 _x21)
  exact c480 h h5 _x4 h1 h9 h8 _x10
theorem c5414 (_x26 : p true 0 5) (_x25 : ¬ p true 0 4) (_x34 : ¬ p true 2 4) (_x41 : p true 4 6) (_x31 : ¬ p true 1 5) (_x36 : p true 2 6) (_x28 : ¬ p true 1 2) (_x40 : ¬ p true 4 5) (_x22 : ¬ p true 0 1) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 1 6 := fun t => c339 h _x26 _x23 _x36 t _x29 _x38
  have h1 : ¬ p true 3 4 := fun t => c663 h _x26 _x23 _x36 _x41 t _x38
  exact c1301 h _x22 _x28 _x31 h0 _x25 _x34 h1 _x40
theorem c5415 (_x25 : ¬ p true 0 4) (_x41 : p true 4 6) (_x36 : p true 2 6) (_x6 : ¬ p false 0 6) (_x40 : ¬ p true 4 5) (_x22 : ¬ p true 0 1) (_x24 : p true 0 3) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h1 : p true 5 6 := Classical.byContradiction (fun t => c5410 h t _x6 _x40 _x22 _x24 _x12 _x29 _x23 _x38)
  have h2 : ¬ p true 1 5 := fun t => c345 h _x24 _x23 _x36 h1 t _x29
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h2)
  have h4 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h5 : ¬ p true 2 4 := fun t => c645 h _x24 _x23 t _x41 h1 _x38
  have h6 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h5)
  have h7 : ¬ p false 0 3 := fun t => c66 h t h4 h3 h0 h6 _x12
  have h8 : ¬ p true 1 4 := fun t => c225 h _x24 _x23 _x36 _x41 t _x29
  have h9 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h8)
  have h10 : ¬ p false 5 6 := fun t => c5412 h t _x36 _x6 _x40 _x22 _x24 _x12 _x29 _x23 _x38
  have h11 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h12 : ¬ p true 1 2 := fun t => c311 h h11 _x23 t _x29 _x38 h1
  have h13 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h14 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h15 : ¬ p false 3 5 := fun t => c24 h h14 h4 h13 _x12 t h0
  have h16 : ¬ p true 0 5 := fun t => c5414 h t _x25 h5 _x41 h2 _x36 h12 _x40 _x22 _x29 _x23 _x38
  have h17 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h16)
  have h18 : ¬ p false 3 4 := fun t => c22 h h17 h4 h13 _x12 t h0
  have h19 : ¬ p false 1 3 := fun t => c136 h h17 h14 h6 _x12 t h3
  have h20 : p true 3 4 := Classical.byContradiction (fun t => c16 h h18 t)
  have h21 : p false 4 6 := Classical.byContradiction (fun t => c5413 h h18 t h15 h14 h7 h9 _x41 h10 h3 _x36 h1 _x6 h4 _x24 h13 _x12 _x23 _x38)
  have h22 : ¬ p true 2 5 := fun t => c657 h _x24 _x23 t h1 _x41 h20
  have h23 : ¬ p false 2 6 := fun t => c390 h h17 h4 h13 t h21 h0
  have h24 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h22)
  have h25 : p false 1 6 := Classical.byContradiction (fun t => c1725 h h7 h19 h18 h15 _x6 t h23 h10)
  exact c486 h h17 h14 h21 h25 h13 h24
theorem c5416 (_x41 : p true 4 6) (_x36 : p true 2 6) (_x6 : ¬ p false 0 6) (_x40 : ¬ p true 4 5) (_x22 : ¬ p true 0 1) (_x24 : p true 0 3) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p false 5 6 := fun t => c5412 h t _x36 _x6 _x40 _x22 _x24 _x12 _x29 _x23 _x38
  have h1 : p true 5 6 := Classical.byContradiction (fun t => c5410 h t _x6 _x40 _x22 _x24 _x12 _x29 _x23 _x38)
  have h2 : ¬ p true 1 5 := fun t => c345 h _x24 _x23 _x36 h1 t _x29
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h2)
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h5 : ¬ p false 3 6 := fun t => c5398 h t _x40 _x22 _x24 _x12 _x29 _x23 _x38
  have h6 : p true 3 6 := Classical.byContradiction (fun t => c18 h h5 t)
  have h7 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h8 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h9 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h10 : ¬ p true 2 4 := fun t => c645 h _x24 _x23 t _x41 h1 _x38
  have h11 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h10)
  have h12 : ¬ p false 0 3 := fun t => c66 h t h8 h3 h7 h11 _x12
  have h13 : p true 0 4 := Classical.byContradiction (fun t => c5415 h t _x41 _x36 _x6 _x40 _x22 _x24 _x12 _x29 _x23 _x38)
  have h14 : ¬ p true 3 4 := fun t => c667 h h13 _x23 _x36 h1 _x38 t
  have h15 : ¬ p true 2 5 := fun t => c649 h h13 _x23 t _x38 h6 _x41
  have h16 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h14)
  have h17 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h15)
  have h18 : ¬ p false 0 5 := fun t => c22 h t h8 h9 _x12 h16 h7
  have h19 : ¬ p false 0 2 := fun t => c68 h t h8 h3 h7 h16 _x12
  have h20 : ¬ p false 0 4 := fun t => c58 h t h8 h3 h17 _x12 h16
  have h21 : p false 1 6 := Classical.byContradiction (fun t => c5027 h h3 t _x29 h19 h0 h12 h16 h4 h15 h5 h18)
  have h22 : ¬ p false 4 6 := fun t => c850 h h21 h3 h17 _x12 h16 t
  have h23 : ¬ p false 2 6 := fun t => c860 h h21 h3 h7 h16 _x12 t
  exact c1112 h h19 h12 h20 h18 h23 h5 h22 h0
theorem c5417 (_x25 : p true 0 4) (_x36 : p true 2 6) (_x6 : ¬ p false 0 6) (_x40 : ¬ p true 4 5) (_x22 : ¬ p true 0 1) (_x24 : p true 0 3) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 4 6 := fun t => c5416 h t _x36 _x6 _x40 _x22 _x24 _x12 _x29 _x23 _x38
  have h1 : p true 5 6 := Classical.byContradiction (fun t => c5410 h t _x6 _x40 _x22 _x24 _x12 _x29 _x23 _x38)
  have h2 : ¬ p true 1 5 := fun t => c345 h _x24 _x23 _x36 h1 t _x29
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h4 : ¬ p true 1 2 := fun t => c311 h h3 _x23 t _x29 _x38 h1
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h6 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h7 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h8 : ¬ p true 2 4 := fun t => c697 h _x25 _x24 _x38 h1 _x36 t
  have h9 : ¬ p true 3 4 := fun t => c667 h _x25 _x23 _x36 h1 _x38 t
  have h10 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h9)
  have h11 : p true 1 6 := Classical.byContradiction (fun t => c1297 h _x22 h4 h2 t h8 h9 _x40 h0)
  have h12 : ¬ p false 0 5 := fun t => c22 h t h6 h7 _x12 h10 h5
  have h13 : ¬ p true 0 5 := fun t => c339 h t _x23 _x36 h11 _x29 _x38
  exact c5 h h12 h13
theorem c5418 (_x37 : ¬ p true 3 4) (_x25 : ¬ p true 0 4) (_x41 : ¬ p true 4 6) (_x31 : ¬ p true 1 5) (_x36 : p true 2 6) (_x28 : ¬ p true 1 2) (_x40 : ¬ p true 4 5) (_x22 : ¬ p true 0 1) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h2 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h4 : p true 1 6 := Classical.byContradiction (fun t => c1298 h _x22 _x28 _x31 t _x25 _x37 _x40 _x41)
  have h5 : ¬ p false 0 5 := fun t => c22 h t h1 h2 _x12 h3 h0
  have h6 : ¬ p true 0 5 := fun t => c339 h t _x23 _x36 h4 _x29 _x38
  exact c5 h h5 h6
theorem c5419 (_x36 : p true 2 6) (_x6 : ¬ p false 0 6) (_x40 : ¬ p true 4 5) (_x22 : ¬ p true 0 1) (_x24 : p true 0 3) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h1 : p true 5 6 := Classical.byContradiction (fun t => c5410 h t _x6 _x40 _x22 _x24 _x12 _x29 _x23 _x38)
  have h2 : ¬ p true 1 2 := fun t => c311 h h0 _x23 t _x29 _x38 h1
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h4 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h5 : ¬ p true 1 5 := fun t => c345 h _x24 _x23 _x36 h1 t _x29
  have h6 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h5)
  have h7 : ¬ p true 4 6 := fun t => c5416 h t _x36 _x6 _x40 _x22 _x24 _x12 _x29 _x23 _x38
  have h8 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h7)
  have h9 : ¬ p true 0 4 := fun t => c5417 h t _x36 _x6 _x40 _x22 _x24 _x12 _x29 _x23 _x38
  have h10 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h9)
  have h11 : p true 3 4 := Classical.byContradiction (fun t => c5418 h t h9 h7 h5 _x36 h2 _x40 _x22 _x12 _x29 _x23 _x38)
  have h12 : ¬ p true 2 4 := fun t => c635 h h0 _x23 t h11 _x38 h1
  have h13 : p true 1 6 := Classical.byContradiction (fun t => c1299 h _x22 h2 h5 t h9 h12 _x40 h7)
  have h14 : ¬ p true 2 5 := fun t => c337 h _x24 _x23 t h1 h13 _x29
  have h15 : ¬ p true 0 5 := fun t => c339 h t _x23 _x36 h13 _x29 _x38
  have h16 : ¬ p true 1 4 := fun t => c221 h _x24 _x23 _x36 h13 t h11
  have h17 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h14)
  have h18 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h15)
  have h19 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h16)
  have h20 : p false 1 6 := Classical.byContradiction (fun t => c2057 h _x12 _x6 t h6 h3 h18 h19 h4 h10 h17)
  exact c486 h h18 h10 h8 h20 h4 h17
theorem c5420 (_x31 : ¬ p true 1 5) (_x34 : ¬ p true 2 4) (_x25 : ¬ p true 0 4) (_x41 : ¬ p true 4 6) (_x15 : p false 2 6) (_x28 : ¬ p true 1 2) (_x42 : p true 5 6) (_x40 : ¬ p true 4 5) (_x22 : ¬ p true 0 1) (_x24 : p true 0 3) (_x29 : p true 1 3) (_x23 : p true 0 2) : False := by
  have h0 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h4 : p true 1 6 := Classical.byContradiction (fun t => c1299 h _x22 _x28 _x31 t _x25 _x34 _x40 _x41)
  have h5 : ¬ p false 2 5 := fun t => c408 h h0 h2 h3 t _x15 h1
  have h6 : ¬ p true 2 5 := fun t => c337 h _x24 _x23 t _x42 h4 _x29
  exact c14 h h5 h6
theorem c5421 (_x37 : p true 3 4) (_x25 : ¬ p true 0 4) (_x26 : p true 0 5) (_x41 : ¬ p true 4 6) (_x36 : ¬ p true 2 6) (_x42 : p true 5 6) (_x27 : p true 0 6) (_x39 : p true 3 6) (_x40 : ¬ p true 4 5) (_x22 : ¬ p true 0 1) (_x24 : p true 0 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h1 : ¬ p true 1 2 := fun t => c311 h _x27 _x23 t _x29 _x38 _x42
  have h2 : ¬ p true 2 4 := fun t => c635 h _x27 _x23 t _x37 _x38 _x42
  have h3 : p true 1 5 := Classical.byContradiction (fun t => c5420 h t h2 _x25 _x41 h0 h1 _x42 _x40 _x22 _x24 _x29 _x23)
  have h4 : ¬ p true 2 3 := fun t => c323 h _x27 _x23 t _x29 h3 _x42
  have h5 : ¬ p true 2 5 := fun t => c331 h _x27 _x23 t h3 _x29 _x39
  have h6 : ¬ p true 1 4 := fun t => c613 h _x27 _x26 h3 t _x37 _x39
  exact c1489 h h1 h4 h5 _x36 _x25 h6 _x40 _x41
theorem c5422 (_x25 : ¬ p true 0 4) (_x41 : ¬ p true 4 6) (_x6 : ¬ p false 0 6) (_x40 : ¬ p true 4 5) (_x22 : ¬ p true 0 1) (_x24 : p true 0 3) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h2 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h3 : ¬ p true 2 6 := fun t => c5419 h t _x6 _x40 _x22 _x24 _x12 _x29 _x23 _x38
  have h4 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h3)
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h6 : ¬ p false 0 5 := fun t => c390 h t h0 h2 h4 h5 h1
  have h7 : p true 0 5 := Classical.byContradiction (fun t => c5 h h6 t)
  have h8 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h9 : p true 5 6 := Classical.byContradiction (fun t => c5410 h t _x6 _x40 _x22 _x24 _x12 _x29 _x23 _x38)
  have h10 : ¬ p true 1 2 := fun t => c311 h h8 _x23 t _x29 _x38 h9
  have h11 : ¬ p false 3 6 := fun t => c5398 h t _x40 _x22 _x24 _x12 _x29 _x23 _x38
  have h12 : p true 3 6 := Classical.byContradiction (fun t => c18 h h11 t)
  have h13 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h14 : ¬ p true 3 4 := fun t => c5421 h t _x25 h7 _x41 h3 h9 h8 h12 _x40 _x22 _x24 _x29 _x23 _x38
  have h15 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h14)
  have h16 : ¬ p false 1 6 := fun t => c178 h h13 h0 t h4 _x12 h15
  have h17 : p true 1 6 := Classical.byContradiction (fun t => c11 h h16 t)
  have h18 : ¬ p true 2 5 := fun t => c337 h _x24 _x23 t h9 h17 _x29
  have h19 : ¬ p true 2 3 := fun t => c325 h h7 _x23 t _x29 h17 h9
  exact c1488 h h10 h19 h18 h3 _x25 h14 _x40 _x41
theorem c5423 (_x33 : p true 2 3) (_x37 : ¬ p true 3 4) (_x25 : p true 0 4) (_x26 : p true 0 5) (_x41 : ¬ p true 4 6) (_x28 : ¬ p true 1 2) (_x42 : p true 5 6) (_x27 : p true 0 6) (_x39 : p true 3 6) (_x40 : ¬ p true 4 5) (_x22 : ¬ p true 0 1) (_x29 : p true 1 3) (_x23 : p true 0 2) : False := by
  have h0 : ¬ p true 1 6 := fun t => c325 h _x26 _x23 _x33 _x29 t _x42
  have h1 : ¬ p true 1 5 := fun t => c323 h _x27 _x23 _x33 _x29 t _x42
  have h2 : ¬ p true 2 4 := fun t => c709 h _x26 _x25 t _x33 _x39 _x42
  exact c1297 h _x22 _x28 h1 h0 h2 _x37 _x40 _x41
theorem c5424 (_x37 : ¬ p true 3 4) (_x30 : ¬ p true 1 4) (_x25 : p true 0 4) (_x26 : p true 0 5) (_x41 : ¬ p true 4 6) (_x36 : ¬ p true 2 6) (_x28 : ¬ p true 1 2) (_x42 : p true 5 6) (_x27 : p true 0 6) (_x39 : p true 3 6) (_x40 : ¬ p true 4 5) (_x22 : ¬ p true 0 1) (_x24 : p true 0 3) (_x29 : p true 1 3) (_x23 : p true 0 2) : False := by
  have h0 : ¬ p true 2 3 := fun t => c5423 h t _x37 _x25 _x26 _x41 _x28 _x42 _x27 _x39 _x40 _x22 _x29 _x23
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c1487 h _x28 h0 t _x36 _x30 _x37 _x40 _x41)
  have h2 : ¬ p true 1 6 := fun t => c337 h _x24 _x23 h1 _x42 t _x29
  have h3 : ¬ p true 2 4 := fun t => c705 h _x25 _x24 _x39 _x42 h1 t
  have h4 : ¬ p true 1 5 := fun t => c331 h _x27 _x23 h1 t _x29 _x39
  exact c1297 h _x22 _x28 h4 h2 h3 _x37 _x40 _x41
theorem c5425 (_x41 : ¬ p true 4 6) (_x6 : ¬ p false 0 6) (_x40 : ¬ p true 4 5) (_x22 : ¬ p true 0 1) (_x24 : p true 0 3) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 2 6 := fun t => c5419 h t _x6 _x40 _x22 _x24 _x12 _x29 _x23 _x38
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h0)
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h3 : p true 5 6 := Classical.byContradiction (fun t => c5410 h t _x6 _x40 _x22 _x24 _x12 _x29 _x23 _x38)
  have h4 : ¬ p true 1 2 := fun t => c311 h h2 _x23 t _x29 _x38 h3
  have h5 : ¬ p false 3 6 := fun t => c5398 h t _x40 _x22 _x24 _x12 _x29 _x23 _x38
  have h6 : p true 3 6 := Classical.byContradiction (fun t => c18 h h5 t)
  have h7 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h8 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h9 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h10 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h11 : ¬ p false 0 5 := fun t => c390 h t h8 h9 h1 h10 h7
  have h12 : p true 0 5 := Classical.byContradiction (fun t => c5 h h11 t)
  have h13 : p true 0 4 := Classical.byContradiction (fun t => c5422 h t _x41 _x6 _x40 _x22 _x24 _x12 _x29 _x23 _x38)
  have h14 : ¬ p true 1 4 := fun t => c587 h h2 h13 t _x29 _x38 h3
  have h15 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h14)
  have h16 : p true 3 4 := Classical.byContradiction (fun t => c5424 h t h14 h13 h12 _x41 h0 h4 h3 h2 h6 _x40 _x22 _x24 _x29 _x23)
  have h17 : ¬ p true 1 5 := fun t => c595 h h2 h13 h16 _x29 t h3
  have h18 : ¬ p true 1 6 := fun t => c597 h h12 h13 h16 _x29 t h3
  have h19 : ¬ p true 2 5 := fun t => c655 h h13 _x23 t h3 h6 h16
  have h20 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h17)
  have h21 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h18)
  have h22 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h19)
  have h23 : ¬ p false 1 3 := fun t => c798 h h20 t _x12 h1 h10 h7
  have h24 : ¬ p false 0 4 := fun t => c408 h t h8 h20 h22 h1 h10
  have h25 : ¬ p false 3 5 := fun t => c846 h h20 h15 h10 h1 _x12 t
  have h26 : ¬ p false 3 4 := fun t => c850 h h21 h20 h22 _x12 t h10
  exact c2865 h h25 h7 h5 h26 h23 h11 h10 _x6 h22 h24 h21
theorem c5426 (_x25 : p true 0 4) (_x6 : ¬ p false 0 6) (_x40 : ¬ p true 4 5) (_x22 : ¬ p true 0 1) (_x24 : p true 0 3) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p true 5 6 := Classical.byContradiction (fun t => c5410 h t _x6 _x40 _x22 _x24 _x12 _x29 _x23 _x38)
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c5425 h t _x6 _x40 _x22 _x24 _x12 _x29 _x23 _x38)
  have h2 : ¬ p true 2 4 := fun t => c645 h _x24 _x23 t h1 h0 _x38
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h2)
  have h4 : ¬ p true 2 6 := fun t => c5419 h t _x6 _x40 _x22 _x24 _x12 _x29 _x23 _x38
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h4)
  have h6 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h7 : ¬ p false 3 6 := fun t => c5398 h t _x40 _x22 _x24 _x12 _x29 _x23 _x38
  have h8 : p true 3 6 := Classical.byContradiction (fun t => c18 h h7 t)
  have h9 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h10 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h11 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h12 : ¬ p true 1 4 := fun t => c587 h h6 _x25 t _x29 _x38 h0
  have h13 : ¬ p true 2 5 := fun t => c649 h _x25 _x23 t _x38 h8 h1
  have h14 : ¬ p true 2 3 := fun t => c629 h _x25 _x23 t _x38 h0 h1
  have h15 : ¬ p true 1 5 := fun t => c557 h _x25 _x24 _x29 t h0 h1
  have h16 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h12)
  have h17 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h13)
  have h18 : p true 1 6 := Classical.byContradiction (fun t => c1192 h _x22 h12 h15 t h14 h2 h13 h4)
  have h19 : ¬ p false 0 3 := fun t => c54 h t h10 h16 h9 h17 _x12
  have h20 : ¬ p false 5 6 := fun t => c5033 h _x29 h1 t _x25 _x23 h16 _x38 h5 h10 h18 _x24
  have h21 : ¬ p true 0 5 := fun t => c607 h t _x25 h1 h18 _x29 _x38
  have h22 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h21)
  have h23 : ¬ p false 3 4 := fun t => c22 h h22 h10 h11 _x12 t h9
  have h24 : ¬ p false 1 3 := fun t => c34 h h22 h10 t _x12 h3 h9
  have h25 : ¬ p false 3 5 := fun t => c46 h h22 h10 h16 h3 _x12 t
  have h26 : ¬ p false 4 6 := fun t => c390 h h22 h10 h11 h5 t h9
  have h27 : ¬ p false 1 6 := fun t => c418 h h22 h10 t h5 h3 h9
  exact c1724 h h19 h24 h23 h25 _x6 h27 h26 h20
theorem c5427 (_x5 : p false 0 5) (_x11 : ¬ p false 1 6) (_x8 : ¬ p false 1 3) (_x21 : ¬ p false 5 6) (_x17 : ¬ p false 3 5) (_x13 : p false 2 4) (_x41 : p true 4 6) (_x15 : p false 2 6) (_x6 : ¬ p false 0 6) (_x19 : p false 4 5) (_x1 : p false 0 1) (_x24 : p true 0 3) (_x7 : p false 1 2) (_x12 : p false 2 3) (_x38 : p true 3 5) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h1 : ¬ p false 3 4 := fun t => c22 h _x5 _x1 _x7 _x12 t _x19
  have h2 : ¬ p false 4 6 := fun t => c390 h _x5 _x1 _x7 _x15 t _x19
  have h3 : p false 0 3 := Classical.byContradiction (fun t => c1724 h t _x8 h1 _x17 _x6 _x11 h2 _x21)
  have h4 : ¬ p false 1 5 := fun t => c66 h h3 _x1 t _x19 _x13 _x12
  have h5 : ¬ p false 1 4 := fun t => c114 h _x5 h3 _x12 _x7 t _x19
  have h6 : p true 1 5 := Classical.byContradiction (fun t => c10 h h4 t)
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c9 h h5 t)
  exact c571 h h0 _x24 _x38 h6 h7 _x41
theorem c5428 (_x35 : ¬ p true 2 5) (_x25 : ¬ p true 0 4) (_x41 : p true 4 6) (_x36 : ¬ p true 2 6) (_x42 : p true 5 6) (_x6 : ¬ p false 0 6) (_x40 : ¬ p true 4 5) (_x1 : p false 0 1) (_x24 : p true 0 3) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h3 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h4 : ¬ p false 5 6 := fun t => c392 h h3 _x1 h0 h1 t h2
  have h5 : ¬ p false 3 5 := fun t => c24 h h3 _x1 h0 _x12 t h2
  have h6 : ¬ p true 2 4 := fun t => c645 h _x24 _x23 t _x41 _x42 _x38
  have h7 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h6)
  have h8 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h9 : ¬ p true 1 2 := fun t => c311 h h8 _x23 t _x29 _x38 _x42
  have h10 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h11 : ¬ p false 1 3 := fun t => c36 h h3 _x1 t _x12 h10 h2
  have h12 : ¬ p false 1 6 := fun t => c420 h h3 _x1 t h1 h10 h2
  have h13 : p true 1 6 := Classical.byContradiction (fun t => c11 h h12 t)
  have h14 : ¬ p false 0 5 := fun t => c5427 h t h12 h11 h4 h5 h7 _x41 h1 _x6 h2 _x1 _x24 h0 _x12 _x38
  have h15 : p true 0 5 := Classical.byContradiction (fun t => c5 h h14 t)
  have h16 : ¬ p true 1 4 := fun t => c615 h h8 h15 _x38 _x29 t _x41
  have h17 : ¬ p true 2 3 := fun t => c325 h h15 _x23 t _x29 h13 _x42
  have h18 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h16)
  have h19 : p true 3 4 := Classical.byContradiction (fun t => c1491 h h9 h17 _x35 _x36 _x25 h16 t _x40)
  have h20 : ¬ p false 0 3 := fun t => c54 h t _x1 h18 h2 h10 _x12
  have h21 : ¬ p true 1 5 := fun t => c611 h h8 h15 t _x29 h19 _x41
  have h22 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h21)
  have h23 : ¬ p false 3 4 := fun t => c58 h h3 _x1 h22 h10 _x12 t
  have h24 : ¬ p false 4 6 := fun t => c408 h h3 _x1 h22 h10 h1 t
  exact c1724 h h20 h11 h23 h5 _x6 h12 h24 h4
theorem c5429 (_x6 : ¬ p false 0 6) (_x40 : ¬ p true 4 5) (_x22 : ¬ p true 0 1) (_x24 : p true 0 3) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p false 3 6 := fun t => c5398 h t _x40 _x22 _x24 _x12 _x29 _x23 _x38
  have h1 : p true 3 6 := Classical.byContradiction (fun t => c18 h h0 t)
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h4 : p true 5 6 := Classical.byContradiction (fun t => c5410 h t _x6 _x40 _x22 _x24 _x12 _x29 _x23 _x38)
  have h5 : ¬ p true 1 2 := fun t => c311 h h3 _x23 t _x29 _x38 h4
  have h6 : ¬ p true 2 6 := fun t => c5419 h t _x6 _x40 _x22 _x24 _x12 _x29 _x23 _x38
  have h7 : p true 4 6 := Classical.byContradiction (fun t => c5425 h t _x6 _x40 _x22 _x24 _x12 _x29 _x23 _x38)
  have h8 : ¬ p true 2 4 := fun t => c645 h _x24 _x23 t h7 h4 _x38
  have h9 : ¬ p true 0 4 := fun t => c5426 h t _x6 _x40 _x22 _x24 _x12 _x29 _x23 _x38
  have h10 : p true 2 5 := Classical.byContradiction (fun t => c5428 h t h9 h7 h6 h4 _x6 _x40 h2 _x24 _x12 _x29 _x23 _x38)
  have h11 : ¬ p true 3 4 := fun t => c657 h _x24 _x23 h10 h4 h7 t
  have h12 : ¬ p true 1 6 := fun t => c337 h _x24 _x23 h10 h4 t _x29
  have h13 : ¬ p true 1 5 := fun t => c331 h h3 _x23 h10 t _x29 h1
  exact c1301 h _x22 h5 h13 h12 h9 h8 h11 _x40
theorem c5430 (_x10 : p false 1 5) (_x27 : p true 0 6) (_x41 : p true 4 6) (_x15 : p false 2 6) (_x6 : p false 0 6) (_x39 : p true 3 6) (_x40 : ¬ p true 4 5) (_x22 : ¬ p true 0 1) (_x24 : p true 0 3) (_x7 : p false 1 2) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h2 : ¬ p false 0 4 := fun t => c482 h _x6 t h0 _x10 _x7 _x15
  have h3 : ¬ p false 2 4 := fun t => c410 h _x6 h1 _x10 h0 t _x15
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c4 h h2 t)
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c13 h h3 t)
  have h6 : ¬ p true 1 2 := fun t => c193 h h4 _x23 t _x29 _x39 _x41
  have h7 : ¬ p true 2 5 := fun t => c649 h h4 _x23 t _x38 _x39 _x41
  have h8 : ¬ p true 0 5 := fun t => c643 h t _x23 h5 _x41 _x39 _x38
  have h9 : ¬ p true 1 4 := fun t => c211 h _x27 _x23 h5 t _x29 _x39
  have h10 : ¬ p true 1 6 := fun t => c217 h _x24 _x23 h5 _x41 t _x29
  have h11 : ¬ p true 5 6 := fun t => c645 h _x24 _x23 h5 _x41 t _x38
  exact c1349 h _x22 h6 h9 h10 h8 h7 _x40 h11
theorem c5431 (_x27 : p true 0 6) (_x41 : p true 4 6) (_x15 : p false 2 6) (_x6 : p false 0 6) (_x39 : p true 3 6) (_x40 : ¬ p true 4 5) (_x22 : ¬ p true 0 1) (_x24 : p true 0 3) (_x7 : p false 1 2) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h2 : ¬ p false 1 5 := fun t => c5430 h t _x27 _x41 _x15 _x6 _x39 _x40 _x22 _x24 _x7 _x29 _x23 _x38
  have h3 : p true 1 5 := Classical.byContradiction (fun t => c10 h h2 t)
  have h4 : ¬ p true 1 4 := fun t => c571 h _x27 _x24 _x38 h3 t _x41
  have h5 : ¬ p true 2 5 := fun t => c331 h _x27 _x23 t h3 _x29 _x39
  have h6 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h4)
  have h7 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h5)
  exact c398 h _x6 h1 h6 h0 h7 _x15
theorem c5432 (_x35 : ¬ p true 2 5) (_x31 : p true 1 5) (_x27 : ¬ p true 0 6) (_x41 : p true 4 6) (_x36 : ¬ p true 2 6) (_x6 : p false 0 6) (_x39 : p true 3 6) (_x19 : p false 4 5) (_x22 : ¬ p true 0 1) (_x24 : p true 0 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h3 : ¬ p false 1 4 := fun t => c398 h _x6 h1 t _x19 h2 h0
  have h4 : p true 1 4 := Classical.byContradiction (fun t => c9 h h3 t)
  have h5 : ¬ p true 0 5 := fun t => c583 h t _x24 _x39 _x41 h4 _x31
  have h6 : ¬ p true 1 2 := fun t => c197 h _x24 _x23 t h4 _x41 _x39
  have h7 : ¬ p true 2 4 := fun t => c93 h _x24 _x23 t h4 _x31 _x38
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h5)
  have h9 : p true 0 4 := Classical.byContradiction (fun t => c943 h _x22 t h5 _x27 h6 h7 _x35 _x36)
  have h10 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h7)
  have h11 : ¬ p false 1 6 := fun t => c418 h h8 h1 t h0 h10 _x19
  have h12 : ¬ p true 1 6 := fun t => c573 h h9 _x24 _x38 _x31 t _x41
  exact c11 h h11 h12
theorem c5433 (_x31 : p true 1 5) (_x41 : p true 4 6) (_x36 : ¬ p true 2 6) (_x40 : ¬ p true 4 5) (_x22 : ¬ p true 0 1) (_x24 : p true 0 3) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h1 : ¬ p false 3 6 := fun t => c5398 h t _x40 _x22 _x24 _x12 _x29 _x23 _x38
  have h2 : p true 3 6 := Classical.byContradiction (fun t => c18 h h1 t)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c5429 h t _x40 _x22 _x24 _x12 _x29 _x23 _x38)
  have h4 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h5 : ¬ p true 0 6 := fun t => c5431 h t _x41 h4 h3 h2 _x40 _x22 _x24 h0 _x29 _x23 _x38
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h7 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h8 : p true 2 5 := Classical.byContradiction (fun t => c5432 h t _x31 h5 _x41 _x36 h3 h2 h6 _x22 _x24 _x23 _x38)
  have h9 : ¬ p true 2 4 := fun t => c823 h _x31 _x29 h2 _x41 t h8
  have h10 : ¬ p true 1 6 := fun t => c333 h _x24 _x23 h8 _x31 t h2
  have h11 : ¬ p true 0 4 := fun t => c649 h t _x23 h8 _x38 h2 _x41
  have h12 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h9)
  have h13 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h10)
  have h14 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h11)
  have h15 : ¬ p false 5 6 := fun t => c382 h h3 h7 h0 h12 h6 t
  have h16 : ¬ p false 3 4 := fun t => c178 h h14 h7 h13 h4 _x12 t
  have h17 : p true 5 6 := Classical.byContradiction (fun t => c21 h h15 t)
  have h18 : p true 3 4 := Classical.byContradiction (fun t => c16 h h16 t)
  exact c657 h _x24 _x23 h8 h17 _x41 h18
theorem c5434 (_x41 : p true 4 6) (_x36 : ¬ p true 2 6) (_x40 : ¬ p true 4 5) (_x22 : ¬ p true 0 1) (_x24 : p true 0 3) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c5429 h t _x40 _x22 _x24 _x12 _x29 _x23 _x38)
  have h2 : ¬ p false 3 6 := fun t => c5398 h t _x40 _x22 _x24 _x12 _x29 _x23 _x38
  have h3 : p true 3 6 := Classical.byContradiction (fun t => c18 h h2 t)
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h5 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h6 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h7 : ¬ p true 1 5 := fun t => c5433 h t _x41 _x36 _x40 _x22 _x24 _x12 _x29 _x23 _x38
  have h8 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h7)
  have h9 : ¬ p false 0 4 := fun t => c482 h h1 t h4 h8 h6 h0
  have h10 : ¬ p false 2 4 := fun t => c410 h h1 h5 h8 h4 t h0
  have h11 : ¬ p false 3 5 := fun t => c290 h h1 h5 h8 t _x12 h0
  have h12 : p true 0 4 := Classical.byContradiction (fun t => c4 h h9 t)
  have h13 : p true 2 4 := Classical.byContradiction (fun t => c13 h h10 t)
  have h14 : ¬ p true 2 5 := fun t => c649 h h12 _x23 t _x38 h3 _x41
  have h15 : ¬ p true 0 5 := fun t => c643 h t _x23 h13 _x41 h3 _x38
  have h16 : ¬ p true 1 6 := fun t => c217 h _x24 _x23 h13 _x41 t _x29
  have h17 : ¬ p true 5 6 := fun t => c645 h _x24 _x23 h13 _x41 t _x38
  have h18 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h14)
  have h19 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h15)
  have h20 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h16)
  have h21 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h17)
  have h22 : ¬ p false 1 4 := fun t => c398 h h1 h5 t h4 h18 h0
  have h23 : ¬ p false 4 6 := fun t => c386 h h1 h5 h6 h18 h4 t
  have h24 : ¬ p false 0 3 := fun t => c358 h h1 t _x12 h18 h8 h20
  have h25 : ¬ p false 1 3 := fun t => c276 h h19 h5 t _x12 h0 h21
  exact c1625 h h24 h25 h11 h2 h9 h22 h10 h23
theorem c5435 (_x31 : ¬ p true 1 5) (_x37 : p true 3 4) (_x41 : ¬ p true 4 6) (_x36 : ¬ p true 2 6) (_x6 : p false 0 6) (_x39 : p true 3 6) (_x19 : p false 4 5) (_x1 : p false 0 1) (_x7 : p false 1 2) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h2 : ¬ p false 0 5 := fun t => c390 h t _x1 _x7 h0 h1 _x19
  have h3 : p true 0 5 := Classical.byContradiction (fun t => c5 h h2 t)
  have h4 : ¬ p false 2 5 := fun t => c386 h _x6 _x1 _x7 t _x19 h1
  have h5 : p true 2 5 := Classical.byContradiction (fun t => c14 h h4 t)
  have h6 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h7 : ¬ p false 0 4 := fun t => c482 h _x6 t _x19 h6 _x7 h0
  have h8 : ¬ p false 2 4 := fun t => c410 h _x6 _x1 h6 _x19 t h0
  have h9 : p true 0 4 := Classical.byContradiction (fun t => c4 h h7 t)
  have h10 : p true 2 4 := Classical.byContradiction (fun t => c13 h h8 t)
  have h11 : ¬ p true 1 2 := fun t => c135 h h3 h9 h10 t _x29 _x38
  have h12 : ¬ p true 1 4 := fun t => c103 h h9 _x23 h5 _x38 _x29 t
  have h13 : ¬ p true 5 6 := fun t => c655 h h9 _x23 h5 t _x39 _x37
  have h14 : ¬ p true 0 6 := fun t => c733 h t h3 h5 h10 _x37 _x39
  exact c2663 h _x31 h12 _x36 _x41 h11 h14 h13 h5 _x38 h9 h10
theorem c5436 (_x36 : ¬ p true 2 6) (_x40 : ¬ p true 4 5) (_x22 : ¬ p true 0 1) (_x24 : p true 0 3) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c5429 h t _x40 _x22 _x24 _x12 _x29 _x23 _x38)
  have h1 : ¬ p false 3 6 := fun t => c5398 h t _x40 _x22 _x24 _x12 _x29 _x23 _x38
  have h2 : p true 3 6 := Classical.byContradiction (fun t => c18 h h1 t)
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h4 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h5 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h6 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h7 : ¬ p true 4 6 := fun t => c5434 h t _x36 _x40 _x22 _x24 _x12 _x29 _x23 _x38
  have h8 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h7)
  have h9 : ¬ p false 2 5 := fun t => c386 h h0 h4 h5 t h3 h8
  have h10 : ¬ p false 3 4 := fun t => c142 h h0 h4 h5 _x12 t h8
  have h11 : ¬ p false 0 5 := fun t => c390 h t h4 h5 h6 h8 h3
  have h12 : p true 2 5 := Classical.byContradiction (fun t => c14 h h9 t)
  have h13 : p true 3 4 := Classical.byContradiction (fun t => c16 h h10 t)
  have h14 : p true 0 5 := Classical.byContradiction (fun t => c5 h h11 t)
  have h15 : p true 1 5 := Classical.byContradiction (fun t => c5435 h t h13 h7 _x36 h0 h2 h3 h4 h5 _x29 _x23 _x38)
  have h16 : ¬ p true 1 6 := fun t => c333 h _x24 _x23 h12 h15 t h2
  have h17 : ¬ p true 0 4 := fun t => c99 h t _x23 h12 h15 _x29 h13
  have h18 : ¬ p true 2 4 := fun t => c95 h h14 _x23 t h13 _x29 h15
  have h19 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h16)
  have h20 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h17)
  have h21 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h18)
  have h22 : ¬ p false 0 3 := fun t => c186 h t h4 h19 h8 h21 _x12
  have h23 : ¬ p false 5 6 := fun t => c392 h h20 h4 h5 h6 t h3
  have h24 : ¬ p false 1 3 := fun t => c256 h h0 h20 h21 _x12 t h19
  have h25 : ¬ p false 1 5 := fun t => c482 h h0 h20 h3 t h5 h6
  exact c1675 h h22 h24 h10 h1 h11 h25 h9 h23
theorem c5437 (_x31 : p true 1 5) (_x20 : p false 4 6) (_x36 : p true 2 6) (_x6 : p false 0 6) (_x18 : ¬ p false 3 6) (_x19 : p false 4 5) (_x1 : p false 0 1) (_x24 : p true 0 3) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h1 : ¬ p false 3 4 := fun t => c142 h _x6 _x1 h0 _x12 t _x20
  have h2 : p true 3 4 := Classical.byContradiction (fun t => c16 h h1 t)
  have h3 : ¬ p false 2 5 := fun t => c386 h _x6 _x1 h0 t _x19 _x20
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c14 h h3 t)
  have h5 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h6 : ¬ p true 5 6 := fun t => c345 h _x24 _x23 _x36 t _x31 _x29
  have h7 : ¬ p true 1 6 := fun t => c341 h _x24 _x23 _x36 t _x31 _x38
  have h8 : ¬ p true 0 5 := fun t => c343 h t _x23 _x36 h5 _x29 _x31
  have h9 : ¬ p true 0 4 := fun t => c99 h t _x23 h4 _x31 _x29 h2
  have h10 : ¬ p true 1 4 := fun t => c101 h _x24 _x23 h4 _x31 t h2
  have h11 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h6)
  have h12 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h7)
  have h13 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h8)
  have h14 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h9)
  have h15 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h10)
  have h16 : ¬ p false 2 4 := fun t => c382 h _x6 _x1 h0 t _x19 h11
  have h17 : ¬ p false 3 5 := fun t => c262 h _x6 _x1 h0 _x12 t h11
  have h18 : ¬ p false 0 2 := fun t => c432 h h13 t h0 h15 _x20 h11
  have h19 : ¬ p false 0 3 := fun t => c356 h h13 t _x12 h0 h12 h11
  have h20 : ¬ p false 2 6 := fun t => c468 h h13 h14 h15 h0 t h11
  exact c1418 h h18 h16 h3 h20 h19 h1 h17 _x18
theorem c5438 (_x25 : ¬ p true 0 4) (_x15 : ¬ p false 2 6) (_x31 : ¬ p true 1 5) (_x41 : ¬ p true 4 6) (_x6 : p false 0 6) (_x18 : ¬ p false 3 6) (_x40 : ¬ p true 4 5) (_x22 : ¬ p true 0 1) (_x24 : p true 0 3) (_x7 : p false 1 2) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h3 : ¬ p false 0 2 := fun t => c434 h _x6 t _x7 h2 h0 h1
  have h4 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h5 : ¬ p false 3 4 := fun t => c142 h _x6 h4 _x7 _x12 t h1
  have h6 : p true 3 4 := Classical.byContradiction (fun t => c16 h h5 t)
  have h7 : ¬ p false 2 5 := fun t => c386 h _x6 h4 _x7 t h0 h1
  have h8 : p true 2 5 := Classical.byContradiction (fun t => c14 h h7 t)
  have h9 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h10 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h11 : ¬ p false 3 5 := fun t => c24 h h10 h4 _x7 _x12 t h0
  have h12 : ¬ p false 0 3 := fun t => c116 h h10 t _x12 _x7 h2 h0
  have h13 : p false 2 4 := Classical.byContradiction (fun t => c1418 h h3 t h7 _x15 h12 h5 h11 _x18)
  have h14 : ¬ p false 5 6 := fun t => c382 h _x6 h4 _x7 h13 h0 t
  have h15 : ¬ p false 0 5 := fun t => c490 h _x6 t h2 _x7 h13 h1
  have h16 : p true 5 6 := Classical.byContradiction (fun t => c21 h h14 t)
  have h17 : p true 0 5 := Classical.byContradiction (fun t => c5 h h15 t)
  have h18 : ¬ p true 1 2 := fun t => c313 h h17 _x23 t _x29 h9 h16
  have h19 : ¬ p true 1 6 := fun t => c337 h _x24 _x23 h8 h16 t _x29
  have h20 : ¬ p true 2 4 := fun t => c637 h h17 _x23 t h6 h9 h16
  exact c1299 h _x22 h18 _x31 h19 _x25 h20 _x40 _x41
theorem c5439 (_x15 : ¬ p false 2 6) (_x41 : ¬ p true 4 6) (_x40 : ¬ p true 4 5) (_x22 : ¬ p true 0 1) (_x24 : p true 0 3) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h2 : ¬ p false 3 6 := fun t => c5398 h t _x40 _x22 _x24 _x12 _x29 _x23 _x38
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c5429 h t _x40 _x22 _x24 _x12 _x29 _x23 _x38)
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c5436 h t _x40 _x22 _x24 _x12 _x29 _x23 _x38)
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h6 : ¬ p true 1 5 := fun t => c5437 h t h5 h4 h3 h2 h1 h0 _x24 _x12 _x29 _x23 _x38
  have h7 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h6)
  have h8 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h9 : ¬ p false 3 4 := fun t => c142 h h3 h0 h8 _x12 t h5
  have h10 : p true 3 4 := Classical.byContradiction (fun t => c16 h h9 t)
  have h11 : ¬ p false 2 5 := fun t => c386 h h3 h0 h8 t h1 h5
  have h12 : p true 3 6 := Classical.byContradiction (fun t => c18 h h2 t)
  have h13 : p true 0 4 := Classical.byContradiction (fun t => c5438 h t _x15 h6 _x41 h3 h2 _x40 _x22 _x24 h8 _x12 _x29 _x23)
  have h14 : ¬ p true 5 6 := fun t => c667 h h13 _x23 h4 t _x38 h10
  have h15 : ¬ p true 1 4 := fun t => c223 h h13 _x23 h4 h12 _x29 t
  have h16 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h14)
  have h17 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h15)
  have h18 : ¬ p false 2 4 := fun t => c382 h h3 h0 h8 t h1 h16
  have h19 : ¬ p false 3 5 := fun t => c262 h h3 h0 h8 _x12 t h16
  have h20 : ¬ p false 0 3 := fun t => c354 h h3 t _x12 h8 h7 h16
  exact c2661 h _x15 h17 h16 h9 h11 h2 h19 h3 h1 h18 h20
theorem c5440 (_x41 : ¬ p true 4 6) (_x40 : ¬ p true 4 5) (_x22 : ¬ p true 0 1) (_x24 : p true 0 3) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c5436 h t _x40 _x22 _x24 _x12 _x29 _x23 _x38)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c5429 h t _x40 _x22 _x24 _x12 _x29 _x23 _x38)
  have h2 : ¬ p false 3 6 := fun t => c5398 h t _x40 _x22 _x24 _x12 _x29 _x23 _x38
  have h3 : p true 3 6 := Classical.byContradiction (fun t => c18 h h2 t)
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h5 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h6 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h8 : ¬ p false 2 5 := fun t => c386 h h1 h5 h6 t h4 h7
  have h9 : ¬ p false 3 4 := fun t => c142 h h1 h5 h6 _x12 t h7
  have h10 : p true 2 5 := Classical.byContradiction (fun t => c14 h h8 t)
  have h11 : p true 3 4 := Classical.byContradiction (fun t => c16 h h9 t)
  have h12 : ¬ p true 1 5 := fun t => c5437 h t h7 h0 h1 h2 h4 h5 _x24 _x12 _x29 _x23 _x38
  have h13 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h12)
  have h14 : p false 2 6 := Classical.byContradiction (fun t => c5439 h t _x41 _x40 _x22 _x24 _x12 _x29 _x23 _x38)
  have h15 : ¬ p false 0 5 := fun t => c390 h t h5 h6 h14 h7 h4
  have h16 : ¬ p false 0 4 := fun t => c482 h h1 t h4 h13 h6 h14
  have h17 : p true 0 5 := Classical.byContradiction (fun t => c5 h h15 t)
  have h18 : p true 0 4 := Classical.byContradiction (fun t => c4 h h16 t)
  exact c721 h h17 h18 h11 h3 h0 h10
theorem c5441 (_x15 : p false 2 6) (_x10 : p false 1 5) (_x9 : p false 1 4) (_x41 : p true 4 6) (_x6 : p false 0 6) (_x39 : p true 3 6) (_x19 : p false 4 5) (_x1 : p false 0 1) (_x7 : p false 1 2) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p false 0 4 := fun t => c482 h _x6 t _x19 _x10 _x7 _x15
  have h1 : ¬ p false 2 5 := fun t => c398 h _x6 _x1 _x9 _x19 t _x15
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c4 h h0 t)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h h1 t)
  exact c649 h h2 _x23 h3 _x38 _x39 _x41
theorem c5442 (_x37 : p true 3 4) (_x35 : ¬ p true 2 5) (_x28 : ¬ p true 1 2) (_x25 : p true 0 4) (_x30 : ¬ p true 1 4) (_x41 : p true 4 6) (_x36 : p true 2 6) (_x40 : ¬ p true 4 5) (_x22 : ¬ p true 0 1) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 0 5 := fun t => c663 h t _x23 _x36 _x41 _x37 _x38
  have h1 : ¬ p true 5 6 := fun t => c667 h _x25 _x23 _x36 t _x38 _x37
  have h2 : ¬ p true 1 6 := fun t => c219 h _x25 _x23 _x36 t _x29 _x37
  exact c1349 h _x22 _x28 _x30 h2 h0 _x35 _x40 h1
theorem c5443 (_x25 : p true 0 4) (_x10 : p false 1 5) (_x40 : ¬ p true 4 5) (_x22 : ¬ p true 0 1) (_x24 : p true 0 3) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h3 : ¬ p false 3 6 := fun t => c5398 h t _x40 _x22 _x24 _x12 _x29 _x23 _x38
  have h4 : p true 3 6 := Classical.byContradiction (fun t => c18 h h3 t)
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c5429 h t _x40 _x22 _x24 _x12 _x29 _x23 _x38)
  have h6 : p true 4 6 := Classical.byContradiction (fun t => c5440 h t _x40 _x22 _x24 _x12 _x29 _x23 _x38)
  have h7 : p true 2 6 := Classical.byContradiction (fun t => c5436 h t _x40 _x22 _x24 _x12 _x29 _x23 _x38)
  have h8 : ¬ p true 1 4 := fun t => c225 h _x24 _x23 h7 h6 t _x29
  have h9 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h8)
  have h10 : ¬ p false 2 6 := fun t => c5441 h t _x10 h9 h6 h5 h4 h2 h1 h0 _x23 _x38
  have h11 : ¬ p true 1 2 := fun t => c229 h _x25 _x24 _x29 t h7 h6
  have h12 : ¬ p true 2 5 := fun t => c649 h _x25 _x23 t _x38 h4 h6
  have h13 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h12)
  have h14 : ¬ p false 4 6 := fun t => c386 h h5 h1 h0 h13 h2 t
  have h15 : ¬ p false 0 3 := fun t => c54 h t h1 h9 h2 h13 _x12
  have h16 : ¬ p true 3 4 := fun t => c5442 h t h12 h11 _x25 h8 h6 h7 _x40 _x22 _x29 _x23 _x38
  have h17 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h16)
  have h18 : ¬ p false 0 5 := fun t => c22 h t h1 h0 _x12 h17 h2
  have h19 : ¬ p false 0 2 := fun t => c68 h t h1 _x10 h2 h17 _x12
  have h20 : p true 0 5 := Classical.byContradiction (fun t => c5 h h18 t)
  have h21 : ¬ p false 5 6 := fun t => c5405 h h20 h6 h7 t h2 _x12 _x29 _x23 _x38
  have h22 : ¬ p false 0 4 := fun t => c58 h t h1 _x10 h13 _x12 h17
  exact c1112 h h19 h15 h22 h18 h10 h3 h14 h21
theorem c5444 (_x14 : p false 2 5) (_x4 : p false 0 4) (_x15 : ¬ p false 2 6) (_x10 : p false 1 5) (_x9 : p false 1 4) (_x6 : p false 0 6) (_x19 : p false 4 5) (_x1 : p false 0 1) (_x7 : p false 1 2) (_x12 : p false 2 3) : False := by
  have h0 : ¬ p false 0 3 := fun t => c116 h _x4 t _x12 _x7 _x10 _x19
  have h1 : ¬ p false 3 5 := fun t => c24 h _x4 _x1 _x7 _x12 t _x19
  have h2 : ¬ p false 4 6 := fun t => c386 h _x6 _x1 _x7 _x14 _x19 t
  have h3 : ¬ p false 5 6 := fun t => c466 h _x6 _x4 _x9 _x7 _x14 t
  have h4 : ¬ p false 1 6 := fun t => c484 h _x6 _x4 _x19 _x14 _x7 t
  have h5 : ¬ p false 1 3 := fun t => c36 h _x4 _x1 t _x12 _x14 _x19
  have h6 : ¬ p false 3 4 := fun t => c58 h _x4 _x1 _x10 _x14 _x12 t
  exact c1722 h h0 h5 h6 h1 h4 _x15 h2 h3
theorem c5445 (_x16 : ¬ p false 3 4) (_x14 : ¬ p false 2 5) (_x3 : ¬ p false 0 3) (_x17 : ¬ p false 3 5) (_x15 : ¬ p false 2 6) (_x9 : p false 1 4) (_x41 : p true 4 6) (_x6 : p false 0 6) (_x18 : ¬ p false 3 6) (_x19 : p false 4 5) (_x1 : p false 0 1) (_x24 : p true 0 3) (_x7 : p false 1 2) (_x23 : p true 0 2) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h2 : ¬ p true 5 6 := fun t => c657 h _x24 _x23 h0 t _x41 h1
  have h3 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h2)
  have h4 : ¬ p false 2 4 := fun t => c382 h _x6 _x1 _x7 t _x19 h3
  exact c2661 h _x15 _x9 h3 _x16 _x14 _x18 _x17 _x6 _x19 h4 _x3
theorem c5446 (_x10 : p false 1 5) (_x40 : ¬ p true 4 5) (_x22 : ¬ p true 0 1) (_x24 : p true 0 3) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c5436 h t _x40 _x22 _x24 _x12 _x29 _x23 _x38)
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c5440 h t _x40 _x22 _x24 _x12 _x29 _x23 _x38)
  have h2 : ¬ p true 1 4 := fun t => c225 h _x24 _x23 h0 h1 t _x29
  have h3 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h2)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c5429 h t _x40 _x22 _x24 _x12 _x29 _x23 _x38)
  have h5 : ¬ p false 3 6 := fun t => c5398 h t _x40 _x22 _x24 _x12 _x29 _x23 _x38
  have h6 : p true 3 6 := Classical.byContradiction (fun t => c18 h h5 t)
  have h7 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h8 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h9 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h10 : ¬ p false 2 6 := fun t => c5441 h t _x10 h3 h1 h4 h6 h7 h8 h9 _x23 _x38
  have h11 : ¬ p true 0 4 := fun t => c5443 h t _x10 _x40 _x22 _x24 _x12 _x29 _x23 _x38
  have h12 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h11)
  have h13 : ¬ p false 3 5 := fun t => c24 h h12 h8 h9 _x12 t h7
  have h14 : ¬ p false 0 3 := fun t => c116 h h12 t _x12 h9 _x10 h7
  have h15 : ¬ p false 2 5 := fun t => c5444 h t h12 h10 _x10 h3 h4 h7 h8 h9 _x12
  have h16 : p false 3 4 := Classical.byContradiction (fun t => c5445 h t h15 h14 h13 h10 h3 h1 h4 h5 h7 h8 _x24 h9 _x23)
  have h17 : ¬ p false 0 5 := fun t => c22 h t h8 h9 _x12 h16 h7
  have h18 : ¬ p false 1 6 := fun t => c260 h h4 h12 h16 _x12 h9 t
  have h19 : p true 0 5 := Classical.byContradiction (fun t => c5 h h17 t)
  have h20 : p true 1 6 := Classical.byContradiction (fun t => c11 h h18 t)
  exact c339 h h19 _x23 h0 h20 _x29 _x38
theorem c5447 (_x40 : ¬ p true 4 5) (_x22 : ¬ p true 0 1) (_x24 : p true 0 3) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h1 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h3 : ¬ p false 3 6 := fun t => c5398 h t _x40 _x22 _x24 _x12 _x29 _x23 _x38
  have h4 : p true 3 6 := Classical.byContradiction (fun t => c18 h h3 t)
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c5429 h t _x40 _x22 _x24 _x12 _x29 _x23 _x38)
  have h6 : p true 2 6 := Classical.byContradiction (fun t => c5436 h t _x40 _x22 _x24 _x12 _x29 _x23 _x38)
  have h7 : p true 4 6 := Classical.byContradiction (fun t => c5440 h t _x40 _x22 _x24 _x12 _x29 _x23 _x38)
  have h8 : ¬ p true 1 4 := fun t => c225 h _x24 _x23 h6 h7 t _x29
  have h9 : ¬ p false 1 5 := fun t => c5446 h t _x40 _x22 _x24 _x12 _x29 _x23 _x38
  have h10 : p true 1 5 := Classical.byContradiction (fun t => c10 h h9 t)
  have h11 : ¬ p true 5 6 := fun t => c345 h _x24 _x23 h6 t h10 _x29
  have h12 : ¬ p true 1 6 := fun t => c341 h _x24 _x23 h6 t h10 _x38
  have h13 : ¬ p true 0 5 := fun t => c343 h t _x23 h6 h4 _x29 h10
  have h14 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h11)
  have h15 : ¬ p false 2 4 := fun t => c382 h h5 h0 h1 t h2 h14
  have h16 : p true 2 4 := Classical.byContradiction (fun t => c13 h h15 t)
  have h17 : ¬ p true 1 2 := fun t => c763 h h10 t h16 h7 h4 _x38
  have h18 : ¬ p true 2 5 := fun t => c823 h h10 _x29 h4 h7 h16 t
  exact c1349 h _x22 h17 h8 h12 h13 h18 _x40 h11
theorem c5448 (_x31 : p true 1 5) (_x19 : p false 4 5) (_x6 : p false 0 6) (_x39 : p true 3 6) (_x41 : p true 4 6) (_x40 : p true 4 5) (_x22 : ¬ p true 0 1) (_x24 : p true 0 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 2 5 := fun t => c653 h _x24 _x23 t _x40 _x41 _x39
  have h1 : ¬ p true 2 6 := fun t => c665 h _x24 _x23 t _x41 _x40 _x38
  have h2 : ¬ p true 0 6 := fun t => c555 h t _x24 _x29 _x31 _x40 _x41
  exact c5432 h h0 _x31 h2 _x41 h1 _x6 _x39 _x19 _x22 _x24 _x23 _x38
theorem c5449 (_x19 : p false 4 5) (_x6 : p false 0 6) (_x39 : p true 3 6) (_x41 : p true 4 6) (_x22 : ¬ p true 0 1) (_x24 : p true 0 3) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c5447 h t _x22 _x24 _x12 _x29 _x23 _x38)
  have h1 : ¬ p true 2 5 := fun t => c653 h _x24 _x23 t h0 _x41 _x39
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h1)
  have h3 : ¬ p true 2 6 := fun t => c665 h _x24 _x23 t _x41 h0 _x38
  have h4 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h3)
  have h5 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h6 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h7 : ¬ p false 3 6 := fun t => c5391 h _x6 h3 t _x19 _x22 _x24 _x12 _x29 _x23 _x38
  have h8 : ¬ p false 1 4 := fun t => c398 h _x6 h5 t _x19 h2 h4
  have h9 : ¬ p false 4 6 := fun t => c386 h _x6 h5 h6 h2 _x19 t
  have h10 : ¬ p true 1 5 := fun t => c5448 h t _x19 _x6 _x39 _x41 h0 _x22 _x24 _x29 _x23 _x38
  have h11 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h10)
  have h12 : ¬ p false 0 4 := fun t => c482 h _x6 t _x19 h11 h6 h4
  have h13 : ¬ p false 2 4 := fun t => c410 h _x6 h5 h11 _x19 t h4
  have h14 : ¬ p false 3 5 := fun t => c290 h _x6 h5 h11 t _x12 h4
  have h15 : p true 2 4 := Classical.byContradiction (fun t => c13 h h13 t)
  have h16 : ¬ p true 0 5 := fun t => c643 h t _x23 h15 _x41 _x39 _x38
  have h17 : ¬ p true 1 6 := fun t => c217 h _x24 _x23 h15 _x41 t _x29
  have h18 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h16)
  have h19 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h17)
  have h20 : ¬ p false 0 3 := fun t => c360 h h18 t _x12 h4 h19 h11
  have h21 : ¬ p false 1 3 := fun t => c372 h _x6 h18 h11 t _x12 h4
  exact c1625 h h20 h21 h14 h7 h12 h8 h13 h9
theorem c5450 (_x4 : ¬ p false 0 4) (_x13 : ¬ p false 2 4) (_x3 : ¬ p false 0 3) (_x8 : ¬ p false 1 3) (_x5 : p false 0 5) (_x17 : ¬ p false 3 5) (_x18 : ¬ p false 3 6) (_x19 : ¬ p false 4 5) (_x14 : p false 2 5) (_x15 : p false 2 6) (_x1 : p false 0 1) : False := by
  have h0 : p false 1 4 := Classical.byContradiction (fun t => c1626 h _x3 _x8 _x17 _x18 _x4 t _x13 _x19)
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c1623 h _x3 _x8 _x17 _x18 _x4 _x13 _x19 t)
  exact c402 h _x5 _x1 h0 h1 _x15 _x14
theorem c5451 (_x13 : ¬ p false 2 4) (_x3 : ¬ p false 0 3) (_x8 : ¬ p false 1 3) (_x5 : p false 0 5) (_x17 : ¬ p false 3 5) (_x18 : ¬ p false 3 6) (_x10 : p false 1 5) (_x19 : ¬ p false 4 5) (_x6 : p false 0 6) (_x14 : p false 2 5) (_x15 : p false 2 6) (_x1 : p false 0 1) : False := by
  have h0 : p false 0 4 := Classical.byContradiction (fun t => c5450 h t _x13 _x3 _x8 _x5 _x17 _x18 _x19 _x14 _x15 _x1)
  have h1 : ¬ p false 1 4 := fun t => c470 h _x6 h0 t _x10 _x14 _x15
  have h2 : ¬ p false 4 6 := fun t => c408 h h0 _x1 _x10 _x14 _x15 t
  exact c1622 h _x3 _x8 _x17 _x18 h1 _x13 _x19 h2
theorem c5452 (_x11 : p false 1 6) (_x5 : p false 0 5) (_x10 : p false 1 5) (_x19 : ¬ p false 4 5) (_x6 : p false 0 6) (_x14 : p false 2 5) (_x15 : p false 2 6) (_x1 : p false 0 1) (_x7 : p false 1 2) (_x12 : p false 2 3) : False := by
  have h0 : ¬ p false 1 3 := fun t => c372 h _x6 _x5 _x10 t _x12 _x15
  have h1 : ¬ p false 3 5 := fun t => c290 h _x6 _x1 _x10 t _x12 _x15
  have h2 : ¬ p false 3 6 := fun t => c286 h _x6 _x1 _x10 _x14 _x12 t
  have h3 : ¬ p false 0 3 := fun t => c358 h _x6 t _x12 _x14 _x10 _x11
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c5451 h t h3 h0 _x5 h1 h2 _x10 _x19 _x6 _x14 _x15 _x1)
  have h5 : ¬ p false 0 4 := fun t => c478 h _x6 t h4 _x14 _x10 _x11
  have h6 : ¬ p false 4 6 := fun t => c490 h _x6 _x5 _x10 _x7 h4 t
  have h7 : ¬ p false 1 4 := fun t => c492 h _x6 _x5 _x10 t h4 _x15
  exact c1624 h h3 h0 h1 h2 h5 h7 _x19 h6
theorem c5453 (_x26 : ¬ p true 0 5) (_x10 : p false 1 5) (_x19 : ¬ p false 4 5) (_x6 : p false 0 6) (_x35 : ¬ p true 2 5) (_x41 : p true 4 6) (_x22 : ¬ p true 0 1) (_x24 : p true 0 3) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c5447 h t _x22 _x24 _x12 _x29 _x23 _x38)
  have h2 : ¬ p true 2 6 := fun t => c665 h _x24 _x23 t _x41 h1 _x38
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h2)
  have h4 : ¬ p false 3 5 := fun t => c290 h _x6 h0 _x10 t _x12 h3
  have h5 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h6 : ¬ p false 3 6 := fun t => c286 h _x6 h0 _x10 h5 _x12 t
  have h7 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h9 : ¬ p false 1 3 := fun t => c372 h _x6 h8 _x10 t _x12 h3
  have h10 : ¬ p false 1 6 := fun t => c5452 h t h8 _x10 _x19 _x6 h5 h3 h0 h7 _x12
  have h11 : p true 1 6 := Classical.byContradiction (fun t => c11 h h10 t)
  have h12 : ¬ p true 2 4 := fun t => c217 h _x24 _x23 t _x41 h11 _x29
  have h13 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h12)
  have h14 : ¬ p false 4 6 := fun t => c490 h _x6 h8 _x10 h7 h13 t
  have h15 : ¬ p false 1 4 := fun t => c492 h _x6 h8 _x10 t h13 h3
  have h16 : p true 1 4 := Classical.byContradiction (fun t => c9 h h15 t)
  have h17 : ¬ p true 1 2 := fun t => c77 h _x24 _x23 t h16 h1 _x38
  have h18 : ¬ p true 0 6 := fun t => c575 h t _x24 _x38 h1 h16 h11
  have h19 : p true 0 4 := Classical.byContradiction (fun t => c943 h _x22 t _x26 h18 h17 h12 _x35 h2)
  have h20 : ¬ p true 5 6 := fun t => c577 h h19 _x24 _x38 t h11 h16
  have h21 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h20)
  have h22 : ¬ p false 0 4 := fun t => c474 h _x6 t h13 h7 _x10 h21
  have h23 : ¬ p false 0 3 := fun t => c354 h _x6 t _x12 h7 _x10 h21
  exact c1624 h h23 h9 h4 h6 h22 h15 _x19 h14
theorem c5454 (_x21 : p false 5 6) (_x3 : ¬ p false 0 3) (_x20 : ¬ p false 4 6) (_x4 : ¬ p false 0 4) (_x13 : p false 2 4) (_x17 : ¬ p false 3 5) (_x18 : ¬ p false 3 6) (_x19 : ¬ p false 4 5) (_x6 : p false 0 6) (_x14 : p false 2 5) (_x1 : p false 0 1) (_x12 : p false 2 3) : False := by
  have h0 : ¬ p false 1 4 := fun t => c394 h _x6 _x1 t _x13 _x14 _x21
  have h1 : ¬ p false 1 3 := fun t => c274 h _x6 _x1 t _x12 _x14 _x21
  exact c1624 h _x3 h1 _x17 _x18 _x4 h0 _x19 _x20
theorem c5455 (_x10 : p false 1 5) (_x6 : p false 0 6) (_x39 : p true 3 6) (_x41 : p true 4 6) (_x22 : ¬ p true 0 1) (_x24 : p true 0 3) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p false 4 5 := fun t => c5449 h t _x6 _x39 _x41 _x22 _x24 _x12 _x29 _x23 _x38
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c5447 h t _x22 _x24 _x12 _x29 _x23 _x38)
  have h2 : ¬ p true 2 5 := fun t => c653 h _x24 _x23 t h1 _x41 _x39
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h2)
  have h4 : ¬ p true 2 6 := fun t => c665 h _x24 _x23 t _x41 h1 _x38
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h4)
  have h6 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h7 : ¬ p false 3 6 := fun t => c286 h _x6 h6 _x10 h3 _x12 t
  have h8 : ¬ p false 3 5 := fun t => c290 h _x6 h6 _x10 t _x12 h5
  have h9 : p true 0 5 := Classical.byContradiction (fun t => c5453 h t _x10 h0 _x6 h2 _x41 _x22 _x24 _x12 _x29 _x23 _x38)
  have h10 : ¬ p true 2 4 := fun t => c643 h h9 _x23 t _x41 _x39 _x38
  have h11 : ¬ p true 1 6 := fun t => c559 h h9 _x24 _x29 t _x41 h1
  have h12 : ¬ p true 2 3 := fun t => c631 h h9 _x23 t _x39 _x41 h1
  have h13 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h10)
  have h14 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h11)
  have h15 : ¬ p false 0 4 := fun t => c478 h _x6 t h13 h3 _x10 h14
  have h16 : ¬ p false 4 6 := fun t => c406 h _x6 h6 _x10 h3 h13 t
  have h17 : ¬ p false 0 3 := fun t => c358 h _x6 t _x12 h3 _x10 h14
  have h18 : p true 0 4 := Classical.byContradiction (fun t => c4 h h15 t)
  have h19 : ¬ p false 5 6 := fun t => c5454 h t h17 h16 h15 h13 h8 h7 h0 _x6 h3 h6 _x12
  have h20 : ¬ p true 1 5 := fun t => c609 h h9 h18 _x41 _x39 _x29 t
  have h21 : p true 5 6 := Classical.byContradiction (fun t => c21 h h19 t)
  have h22 : p true 1 4 := Classical.byContradiction (fun t => c1192 h _x22 t h20 h11 h12 h10 h2 h4)
  exact c553 h h9 _x24 _x29 h22 _x41 h21
theorem c5456 (_x4 : ¬ p false 0 4) (_x18 : ¬ p false 3 6) (_x13 : p false 2 4) (_x31 : p true 1 5) (_x19 : ¬ p false 4 5) (_x6 : p false 0 6) (_x14 : p false 2 5) (_x39 : p true 3 6) (_x41 : p true 4 6) (_x40 : p true 4 5) (_x1 : p false 0 1) (_x24 : p true 0 3) (_x7 : p false 1 2) (_x12 : p false 2 3) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h1 : ¬ p true 1 6 := fun t => c581 h h0 _x24 _x39 t _x31 _x40
  have h2 : ¬ p true 0 5 := fun t => c609 h t h0 _x41 _x39 _x29 _x31
  have h3 : ¬ p true 5 6 := fun t => c557 h h0 _x24 _x29 _x31 t _x41
  have h4 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h1)
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h6 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h3)
  have h7 : ¬ p false 3 5 := fun t => c380 h _x6 h5 t _x12 _x7 h4
  have h8 : ¬ p false 4 6 := fun t => c422 h h5 _x1 h4 t _x13 _x14
  have h9 : ¬ p false 0 3 := fun t => c306 h t _x1 h4 h6 _x14 _x12
  exact c5454 h h6 h9 h8 _x4 _x13 h7 _x18 _x19 _x6 _x14 _x1 _x12
theorem c5457 (_x11 : p false 1 6) (_x4 : p false 0 4) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x6 : p false 0 6) (_x14 : p false 2 5) (_x39 : p true 3 6) (_x41 : p true 4 6) (_x40 : p true 4 5) (_x1 : p false 0 1) (_x7 : p false 1 2) (_x12 : p false 2 3) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p false 3 4 := fun t => c260 h _x6 _x4 t _x12 _x7 _x11
  have h1 : ¬ p false 5 6 := fun t => c426 h _x4 _x1 _x11 t _x14 _x13
  have h2 : p true 3 4 := Classical.byContradiction (fun t => c16 h h0 t)
  have h3 : p true 5 6 := Classical.byContradiction (fun t => c21 h h1 t)
  exact c2314 h _x27 h2 _x38 _x39 _x40 _x41 h3
theorem c5458 (_x32 : p true 1 6) (_x34 : ¬ p true 2 4) (_x31 : p true 1 5) (_x35 : ¬ p true 2 5) (_x39 : p true 3 6) (_x36 : ¬ p true 2 6) (_x41 : p true 4 6) (_x40 : p true 4 5) (_x22 : ¬ p true 0 1) (_x24 : p true 0 3) (_x29 : p true 1 3) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 0 6 := fun t => c555 h t _x24 _x29 _x31 _x40 _x41
  have h1 : ¬ p true 0 5 := fun t => c559 h t _x24 _x29 _x32 _x41 _x40
  have h2 : ¬ p true 0 4 := fun t => c573 h t _x24 _x38 _x31 _x32 _x41
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c3249 h h2 h0 t _x32 _x39 _x31 _x34 _x40 _x36 _x41 _x35 _x29)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c943 h _x22 h2 h1 h0 t _x34 _x35 _x36)
  exact c747 h _x32 h4 h3 _x38 _x40 _x41
theorem c5459 (_x6 : p false 0 6) (_x39 : p true 3 6) (_x41 : p true 4 6) (_x22 : ¬ p true 0 1) (_x24 : p true 0 3) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c5447 h t _x22 _x24 _x12 _x29 _x23 _x38)
  have h1 : ¬ p true 2 5 := fun t => c653 h _x24 _x23 t h0 _x41 _x39
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h1)
  have h3 : ¬ p true 2 6 := fun t => c665 h _x24 _x23 t _x41 h0 _x38
  have h4 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h5 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h6 : ¬ p false 4 5 := fun t => c5449 h t _x6 _x39 _x41 _x22 _x24 _x12 _x29 _x23 _x38
  have h7 : ¬ p false 1 5 := fun t => c5455 h t _x6 _x39 _x41 _x22 _x24 _x12 _x29 _x23 _x38
  have h8 : p true 1 5 := Classical.byContradiction (fun t => c10 h h7 t)
  have h9 : ¬ p true 0 6 := fun t => c555 h t _x24 _x29 h8 h0 _x41
  have h10 : ¬ p true 2 4 := fun t => c97 h _x24 _x23 t h0 h8 _x29
  have h11 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h10)
  have h12 : ¬ p true 1 6 := fun t => c5458 h t h10 h8 h1 _x39 h3 _x41 h0 _x22 _x24 _x29 _x38
  have h13 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h12)
  have h14 : ¬ p false 0 4 := fun t => c5457 h h13 t h11 h9 _x6 h2 _x39 _x41 h0 h4 h5 _x12 _x38
  have h15 : p true 0 4 := Classical.byContradiction (fun t => c4 h h14 t)
  have h16 : p false 3 6 := Classical.byContradiction (fun t => c5456 h h14 t h11 h8 h6 _x6 h2 _x39 _x41 h0 h4 _x24 h5 _x12 _x29)
  have h17 : ¬ p true 0 5 := fun t => c609 h t h15 _x41 _x39 _x29 h8
  have h18 : ¬ p false 0 5 := fun t => c302 h t h4 h13 h16 _x12 h2
  exact c5 h h18 h17
theorem c5460 (_x5 : p false 0 5) (_x11 : p false 1 6) (_x31 : ¬ p true 1 5) (_x33 : ¬ p true 2 3) (_x34 : ¬ p true 2 4) (_x27 : p true 0 6) (_x35 : ¬ p true 2 5) (_x36 : ¬ p true 2 6) (_x40 : p true 4 5) (_x22 : ¬ p true 0 1) (_x24 : p true 0 3) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x38 : p true 3 5) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h4 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h5 : ¬ p false 3 6 := fun t => c302 h _x5 h4 _x11 t _x12 h2
  have h6 : ¬ p false 3 5 := fun t => c298 h _x5 h4 _x11 h3 _x12 t
  have h7 : ¬ p false 4 6 := fun t => c422 h _x5 h4 _x11 t h1 h2
  have h8 : ¬ p false 0 4 := fun t => c480 h _x5 t h1 h3 _x11 h0
  have h9 : ¬ p false 4 5 := fun t => c418 h _x5 h4 _x11 h3 h1 t
  have h10 : ¬ p false 0 3 := fun t => c360 h _x5 t _x12 h3 _x11 h0
  have h11 : p true 0 4 := Classical.byContradiction (fun t => c4 h h8 t)
  have h12 : ¬ p true 1 6 := fun t => c605 h _x27 h11 _x40 _x38 _x29 t
  have h13 : p true 1 4 := Classical.byContradiction (fun t => c1192 h _x22 t _x31 h12 _x33 _x34 _x35 _x36)
  have h14 : ¬ p true 5 6 := fun t => c551 h _x27 _x24 _x29 h13 _x40 t
  have h15 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h14)
  have h16 : ¬ p false 1 4 := fun t => c396 h _x5 h4 t h1 h3 h15
  have h17 : ¬ p false 1 3 := fun t => c276 h _x5 h4 t _x12 h3 h15
  exact c1624 h h10 h17 h6 h5 h8 h16 h9 h7
theorem c5461 (_x26 : p true 0 5) (_x33 : ¬ p true 2 3) (_x34 : ¬ p true 2 4) (_x27 : p true 0 6) (_x35 : ¬ p true 2 5) (_x39 : p true 3 6) (_x36 : ¬ p true 2 6) (_x41 : p true 4 6) (_x40 : p true 4 5) (_x22 : ¬ p true 0 1) (_x24 : p true 0 3) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 1 5 := fun t => c555 h _x27 _x24 _x29 t _x40 _x41
  have h1 : ¬ p true 1 6 := fun t => c559 h _x26 _x24 _x29 t _x41 _x40
  have h2 : ¬ p true 1 4 := fun t => c619 h _x27 _x26 _x40 t _x29 _x39
  exact c1192 h _x22 h2 h0 h1 _x33 _x34 _x35 _x36
theorem c5462 (_x39 : p true 3 6) (_x41 : p true 4 6) (_x22 : ¬ p true 0 1) (_x24 : p true 0 3) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c5447 h t _x22 _x24 _x12 _x29 _x23 _x38)
  have h1 : ¬ p true 2 6 := fun t => c665 h _x24 _x23 t _x41 h0 _x38
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h3 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h4 : ¬ p true 2 5 := fun t => c653 h _x24 _x23 t h0 _x41 _x39
  have h5 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h4)
  have h6 : ¬ p false 0 6 := fun t => c5459 h t _x39 _x41 _x22 _x24 _x12 _x29 _x23 _x38
  have h7 : p true 0 6 := Classical.byContradiction (fun t => c6 h h6 t)
  have h8 : ¬ p true 2 4 := fun t => c639 h h7 _x23 t h0 _x38 _x39
  have h9 : ¬ p true 2 3 := fun t => c627 h h7 _x23 t _x38 h0 _x41
  have h10 : ¬ p true 1 5 := fun t => c555 h h7 _x24 _x29 t h0 _x41
  have h11 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h10)
  have h12 : ¬ p true 0 5 := fun t => c5461 h t h9 h8 h7 h4 _x39 h1 _x41 h0 _x22 _x24 _x29
  have h13 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h12)
  have h14 : ¬ p false 1 6 := fun t => c5460 h h13 t h10 h9 h8 h7 h4 h1 h0 _x22 _x24 _x12 _x29 _x38
  have h15 : p true 1 6 := Classical.byContradiction (fun t => c11 h h14 t)
  have h16 : ¬ p true 0 4 := fun t => c605 h h7 t h0 _x38 _x29 h15
  have h17 : ¬ p true 1 4 := fun t => c575 h h7 _x24 _x38 h0 t h15
  have h18 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h16)
  have h19 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h17)
  exact c2057 h _x12 h6 h14 h11 h2 h13 h19 h3 h18 h5
theorem c5463 (_x5 : p false 0 5) (_x33 : ¬ p true 2 3) (_x6 : ¬ p false 0 6) (_x31 : ¬ p true 1 5) (_x34 : ¬ p true 2 4) (_x35 : ¬ p true 2 5) (_x36 : ¬ p true 2 6) (_x40 : p true 4 5) (_x22 : ¬ p true 0 1) (_x24 : p true 0 3) (_x7 : p false 1 2) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x38 : p true 3 5) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h4 : ¬ p false 1 6 := fun t => c5460 h _x5 t _x31 _x33 _x34 h0 _x35 _x36 _x40 _x22 _x24 _x12 _x29 _x38
  have h5 : p true 1 6 := Classical.byContradiction (fun t => c11 h h4 t)
  have h6 : ¬ p true 0 4 := fun t => c605 h h0 t _x40 _x38 _x29 h5
  have h7 : ¬ p true 1 4 := fun t => c575 h h0 _x24 _x38 _x40 t h5
  have h8 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h6)
  have h9 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h7)
  exact c2057 h _x12 _x6 h4 h1 h3 _x5 h9 _x7 h8 h2
theorem c5464 (_x31 : ¬ p true 1 5) (_x34 : ¬ p true 2 4) (_x35 : ¬ p true 2 5) (_x41 : p true 4 6) (_x22 : ¬ p true 0 1) (_x24 : p true 0 3) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h1 : ¬ p true 3 6 := fun t => c5462 h t _x41 _x22 _x24 _x12 _x29 _x23 _x38
  have h2 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h1)
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c5447 h t _x22 _x24 _x12 _x29 _x23 _x38)
  have h4 : ¬ p true 2 6 := fun t => c665 h _x24 _x23 t _x41 h3 _x38
  have h5 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h6 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h7 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h8 : ¬ p false 0 6 := fun t => c286 h t h5 h7 h0 _x12 h2
  have h9 : p true 0 6 := Classical.byContradiction (fun t => c6 h h8 t)
  have h10 : ¬ p true 2 3 := fun t => c627 h h9 _x23 t _x38 h3 _x41
  have h11 : ¬ p false 0 5 := fun t => c5463 h t h10 h8 _x31 _x34 _x35 h4 h3 _x22 _x24 h6 _x12 _x29 _x38
  have h12 : p true 0 5 := Classical.byContradiction (fun t => c5 h h11 t)
  have h13 : ¬ p true 1 6 := fun t => c559 h h12 _x24 _x29 t _x41 h3
  have h14 : ¬ p true 1 4 := fun t => c615 h h9 h12 _x38 _x29 t _x41
  exact c1192 h _x22 h14 _x31 h13 h10 _x34 _x35 h4
theorem c5465 (_x26 : p true 0 5) (_x28 : ¬ p true 1 2) (_x37 : p true 3 4) (_x30 : p true 1 4) (_x31 : p true 1 5) (_x34 : ¬ p true 2 4) (_x35 : ¬ p true 2 5) (_x39 : ¬ p true 3 6) (_x41 : p true 4 6) (_x40 : p true 4 5) (_x24 : p true 0 3) (_x29 : p true 1 3) (_x23 : p true 0 2) : False := by
  have h0 : ¬ p true 0 6 := fun t => c555 h t _x24 _x29 _x31 _x40 _x41
  have h1 : ¬ p true 1 6 := fun t => c569 h _x26 _x24 _x37 _x41 t _x31
  have h2 : ¬ p true 2 3 := fun t => c83 h _x26 _x23 t _x29 _x30 _x40
  have h3 : ¬ p true 5 6 := fun t => c553 h _x26 _x24 _x29 _x30 _x41 t
  exact c1590 h _x28 h2 _x34 _x35 h0 h1 _x39 h3
theorem c5466 (_x34 : ¬ p true 2 4) (_x35 : ¬ p true 2 5) (_x41 : p true 4 6) (_x22 : ¬ p true 0 1) (_x24 : p true 0 3) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h1 : ¬ p true 3 6 := fun t => c5462 h t _x41 _x22 _x24 _x12 _x29 _x23 _x38
  have h2 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h1)
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c5447 h t _x22 _x24 _x12 _x29 _x23 _x38)
  have h4 : ¬ p true 2 6 := fun t => c665 h _x24 _x23 t _x41 h3 _x38
  have h5 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h6 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h7 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h8 : p true 1 5 := Classical.byContradiction (fun t => c5464 h t _x34 _x35 _x41 _x22 _x24 _x12 _x29 _x23 _x38)
  have h9 : ¬ p true 0 6 := fun t => c555 h t _x24 _x29 h8 h3 _x41
  have h10 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h9)
  have h11 : ¬ p false 1 4 := fun t => c166 h h10 h5 t h7 _x12 h2
  have h12 : ¬ p false 3 4 := fun t => c146 h h10 h5 h6 h7 t h2
  have h13 : p true 1 4 := Classical.byContradiction (fun t => c9 h h11 t)
  have h14 : p true 3 4 := Classical.byContradiction (fun t => c16 h h12 t)
  have h15 : ¬ p true 1 2 := fun t => c77 h _x24 _x23 t h13 h3 _x38
  have h16 : ¬ p true 0 5 := fun t => c5465 h t h15 h14 h13 h8 _x34 _x35 h1 _x41 h3 _x24 _x29 _x23
  have h17 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h16)
  have h18 : p true 0 4 := Classical.byContradiction (fun t => c943 h _x22 t h16 h9 h15 _x34 _x35 h4)
  have h19 : ¬ p false 1 6 := fun t => c302 h h17 h5 t h2 _x12 h0
  have h20 : ¬ p true 1 6 := fun t => c573 h h18 _x24 _x38 h8 t _x41
  exact c11 h h19 h20
theorem c5467 (_x35 : ¬ p true 2 5) (_x41 : p true 4 6) (_x22 : ¬ p true 0 1) (_x24 : p true 0 3) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 3 6 := fun t => c5462 h t _x41 _x22 _x24 _x12 _x29 _x23 _x38
  have h1 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h0)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c5447 h t _x22 _x24 _x12 _x29 _x23 _x38)
  have h3 : ¬ p true 2 6 := fun t => c665 h _x24 _x23 t _x41 h2 _x38
  have h4 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h3)
  have h5 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h6 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h7 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h8 : p true 2 4 := Classical.byContradiction (fun t => c5466 h t _x35 _x41 _x22 _x24 _x12 _x29 _x23 _x38)
  have h9 : ¬ p true 1 5 := fun t => c97 h _x24 _x23 h8 h2 t _x29
  have h10 : ¬ p true 1 6 := fun t => c217 h _x24 _x23 h8 _x41 t _x29
  have h11 : ¬ p true 5 6 := fun t => c645 h _x24 _x23 h8 _x41 t _x38
  have h12 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h9)
  have h13 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h10)
  have h14 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h11)
  have h15 : ¬ p false 0 6 := fun t => c286 h t h5 h12 h7 _x12 h1
  have h16 : ¬ p false 0 3 := fun t => c288 h t h5 h12 h7 h4 h1
  have h17 : ¬ p false 0 5 := fun t => c302 h t h5 h13 h1 _x12 h7
  have h18 : ¬ p false 0 2 := fun t => c296 h t h5 h12 h14 h1 _x12
  have h19 : p true 0 5 := Classical.byContradiction (fun t => c5 h h17 t)
  have h20 : ¬ p true 1 4 := fun t => c91 h h19 _x23 h8 t _x29 _x38
  have h21 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h20)
  have h22 : ¬ p false 4 5 := fun t => c752 h h21 h6 _x12 h1 h14 t
  have h23 : ¬ p false 3 4 := fun t => c834 h h13 h21 t _x12 h7 h14
  have h24 : ¬ p false 4 6 := fun t => c848 h h12 h21 t h1 _x12 h7
  have h25 : ¬ p false 2 4 := fun t => c828 h h12 h21 t _x12 h1 h14
  exact c1012 h h18 h16 h17 h15 h25 h23 h22 h24
theorem c5468 (_x34 : p true 2 4) (_x41 : p true 4 6) (_x22 : ¬ p true 0 1) (_x24 : p true 0 3) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c5447 h t _x22 _x24 _x12 _x29 _x23 _x38)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c5467 h t _x41 _x22 _x24 _x12 _x29 _x23 _x38)
  have h2 : ¬ p true 1 4 := fun t => c105 h _x24 _x23 h1 h0 t _x29
  have h3 : ¬ p true 3 6 := fun t => c5462 h t _x41 _x22 _x24 _x12 _x29 _x23 _x38
  have h4 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h3)
  have h5 : ¬ p true 2 6 := fun t => c665 h _x24 _x23 t _x41 h0 _x38
  have h6 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h7 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h8 : ¬ p true 1 5 := fun t => c97 h _x24 _x23 _x34 h0 t _x29
  have h9 : ¬ p true 5 6 := fun t => c645 h _x24 _x23 _x34 _x41 t _x38
  have h10 : ¬ p true 0 6 := fun t => c691 h t _x24 _x38 h1 _x34 _x41
  have h11 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h9)
  have h12 : p true 1 2 := Classical.byContradiction (fun t => c1400 h _x22 t h2 h8 h10 h5 h3 h9)
  have h13 : ¬ p false 0 5 := fun t => c264 h t h6 h7 _x12 h4 h11
  have h14 : ¬ p true 0 5 := fun t => c107 h t _x24 _x29 h12 _x34 h0
  exact c5 h h13 h14
theorem c5469 (_x41 : p true 4 6) (_x22 : ¬ p true 0 1) (_x24 : p true 0 3) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c5447 h t _x22 _x24 _x12 _x29 _x23 _x38)
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h2 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h3 : ¬ p true 2 6 := fun t => c665 h _x24 _x23 t _x41 h0 _x38
  have h4 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h3)
  have h5 : ¬ p true 3 6 := fun t => c5462 h t _x41 _x22 _x24 _x12 _x29 _x23 _x38
  have h6 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h5)
  have h7 : p true 2 5 := Classical.byContradiction (fun t => c5467 h t _x41 _x22 _x24 _x12 _x29 _x23 _x38)
  have h8 : ¬ p true 1 4 := fun t => c105 h _x24 _x23 h7 h0 t _x29
  have h9 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h8)
  have h10 : ¬ p true 2 4 := fun t => c5468 h t _x41 _x22 _x24 _x12 _x29 _x23 _x38
  have h11 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h10)
  have h12 : ¬ p false 0 6 := fun t => c166 h t h1 h9 h11 _x12 h6
  have h13 : ¬ p false 0 3 := fun t => c168 h t h1 h9 h11 h4 h6
  have h14 : p true 0 6 := Classical.byContradiction (fun t => c6 h h12 t)
  have h15 : ¬ p true 3 4 := fun t => c647 h h14 _x23 h7 _x38 t _x41
  have h16 : ¬ p true 1 6 := fun t => c335 h h14 _x23 h7 _x38 _x29 t
  have h17 : ¬ p true 1 5 := fun t => c555 h h14 _x24 _x29 t h0 _x41
  have h18 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h15)
  have h19 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h16)
  have h20 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h17)
  have h21 : ¬ p false 4 5 := fun t => c778 h h20 h2 h4 h6 h18 t
  have h22 : ¬ p false 0 4 := fun t => c150 h t h1 h2 h4 h6 h18
  have h23 : ¬ p false 0 2 := fun t => c184 h t h1 h19 h6 h18 h11
  have h24 : ¬ p false 5 6 := fun t => c756 h h20 h2 h11 h18 h6 t
  have h25 : ¬ p false 2 5 := fun t => c840 h h20 h9 h18 h6 h4 t
  have h26 : ¬ p false 3 5 := fun t => c856 h h19 h20 t h18 h11 h4
  exact c1062 h h23 h13 h22 h12 h25 h26 h21 h24
theorem c5470 (_x18 : p false 3 6) (_x10 : p false 1 5) (_x13 : p false 2 4) (_x9 : p false 1 4) (_x20 : p false 4 6) (_x1 : p false 0 1) (_x7 : p false 1 2) (_x12 : p false 2 3) : False := by
  have h0 : ¬ p false 0 4 := fun t => c144 h t _x1 _x7 _x12 _x18 _x20
  have h1 : ¬ p false 3 5 := fun t => c762 h _x10 _x7 _x13 _x20 _x18 t
  have h2 : ¬ p false 0 2 := fun t => c176 h t _x1 _x9 _x20 _x18 _x12
  have h3 : ¬ p false 0 3 := fun t => c148 h t _x1 _x7 _x13 _x20 _x18
  have h4 : ¬ p false 0 6 := fun t => c166 h t _x1 _x9 _x13 _x12 _x18
  have h5 : ¬ p false 5 6 := fun t => c828 h _x10 _x9 _x13 _x12 _x18 t
  have h6 : ¬ p false 4 5 := fun t => c750 h _x10 _x7 _x12 _x18 _x20 t
  have h7 : ¬ p false 2 5 := fun t => c848 h _x10 _x9 _x20 _x18 _x12 t
  exact c1062 h h2 h3 h0 h4 h7 h1 h6 h5
theorem c5471 (_x6 : ¬ p false 0 6) (_x32 : ¬ p true 1 6) (_x21 : ¬ p false 5 6) (_x39 : p true 3 6) (_x31 : ¬ p true 1 5) (_x34 : ¬ p true 2 4) (_x35 : p true 2 5) (_x41 : ¬ p true 4 6) (_x40 : p true 4 5) (_x22 : ¬ p true 0 1) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h3 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h4 : ¬ p false 3 5 := fun t => c854 h h3 h1 t _x12 h0 h2
  have h5 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h6 : ¬ p false 0 3 := fun t => c186 h t h5 h3 h2 h0 _x12
  have h7 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h8 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h9 : ¬ p true 3 4 := fun t => c651 h h8 _x23 _x35 _x40 t _x39
  have h10 : ¬ p true 1 2 := fun t => c311 h h8 _x23 t _x29 _x38 h7
  have h11 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h9)
  have h12 : p true 0 4 := Classical.byContradiction (fun t => c1300 h _x22 h10 _x31 _x32 t _x34 h9 _x41)
  have h13 : ¬ p false 2 5 := fun t => c850 h h3 h1 t _x12 h11 h2
  have h14 : ¬ p false 0 2 := fun t => c188 h t h5 h3 h2 h11 _x12
  have h15 : ¬ p true 2 6 := fun t => c661 h h12 _x23 t _x39 _x38 _x40
  have h16 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h15)
  have h17 : ¬ p false 4 5 := fun t => c860 h h3 h1 t h11 _x12 h16
  have h18 : ¬ p false 0 4 := fun t => c178 h t h5 h3 h16 _x12 h11
  exact c1062 h h14 h6 h18 _x6 h13 h4 h17 _x21
theorem c5472 (_x21 : ¬ p false 5 6) (_x31 : ¬ p true 1 5) (_x34 : ¬ p true 2 4) (_x35 : p true 2 5) (_x22 : ¬ p true 0 1) (_x24 : p true 0 3) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h2 : ¬ p true 4 6 := fun t => c5469 h t _x22 _x24 _x12 _x29 _x23 _x38
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h2)
  have h4 : p true 4 5 := Classical.byContradiction (fun t => c5447 h t _x22 _x24 _x12 _x29 _x23 _x38)
  have h5 : ¬ p true 1 4 := fun t => c105 h _x24 _x23 _x35 h4 t _x29
  have h6 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h5)
  have h7 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h8 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h9 : ¬ p false 3 6 := fun t => c5470 h t h8 h7 h6 h3 h1 h0 _x12
  have h10 : p true 3 6 := Classical.byContradiction (fun t => c18 h h9 t)
  have h11 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h12 : ¬ p true 1 6 := fun t => c337 h _x24 _x23 _x35 h11 t _x29
  have h13 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h12)
  have h14 : ¬ p false 0 3 := fun t => c186 h t h1 h13 h3 h7 _x12
  have h15 : p false 0 6 := Classical.byContradiction (fun t => c5471 h t h12 _x21 h10 _x31 _x34 _x35 h2 h4 _x22 _x12 _x29 _x23 _x38)
  have h16 : ¬ p false 2 5 := fun t => c406 h h15 h1 h8 t h7 h3
  have h17 : ¬ p false 3 4 := fun t => c142 h h15 h1 h0 _x12 t h3
  have h18 : ¬ p false 1 3 := fun t => c154 h h15 h1 t _x12 h7 h3
  have h19 : ¬ p false 0 5 := fun t => c490 h h15 t h8 h0 h7 h3
  have h20 : p false 4 5 := Classical.byContradiction (fun t => c1673 h h14 h18 h17 h9 h19 h16 t _x21)
  have h21 : p true 3 4 := Classical.byContradiction (fun t => c16 h h17 t)
  have h22 : ¬ p true 2 6 := fun t => c669 h _x24 _x23 t h11 h4 h21
  exact c5435 h _x31 h21 h2 h22 h15 h10 h20 h1 h0 _x29 _x23 _x38
theorem c5473 (_x31 : ¬ p true 1 5) (_x34 : ¬ p true 2 4) (_x35 : p true 2 5) (_x22 : ¬ p true 0 1) (_x24 : p true 0 3) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c5447 h t _x22 _x24 _x12 _x29 _x23 _x38)
  have h2 : ¬ p true 1 4 := fun t => c105 h _x24 _x23 _x35 h1 t _x29
  have h3 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h2)
  have h4 : ¬ p true 4 6 := fun t => c5469 h t _x22 _x24 _x12 _x29 _x23 _x38
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h4)
  have h6 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h7 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h8 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h9 : ¬ p false 3 6 := fun t => c5470 h t h8 h0 h3 h5 h6 h7 _x12
  have h10 : p true 3 6 := Classical.byContradiction (fun t => c18 h h9 t)
  have h11 : p false 5 6 := Classical.byContradiction (fun t => c5472 h t _x31 _x34 _x35 _x22 _x24 _x12 _x29 _x23 _x38)
  have h12 : ¬ p false 0 5 := fun t => c384 h t h6 h7 h0 h5 h11
  have h13 : ¬ p false 3 4 := fun t => c744 h h8 h7 _x12 t h5 h11
  have h14 : p true 0 5 := Classical.byContradiction (fun t => c5 h h12 t)
  have h15 : p true 3 4 := Classical.byContradiction (fun t => c16 h h13 t)
  have h16 : ¬ p true 2 6 := fun t => c659 h h14 _x23 t h10 h15 h1
  have h17 : ¬ p true 1 2 := fun t => c71 h h14 _x23 t _x29 h15 h1
  have h18 : ¬ p true 0 6 := fun t => c651 h t _x23 _x35 h1 h15 h10
  have h19 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h16)
  have h20 : p true 5 6 := Classical.byContradiction (fun t => c1399 h _x22 h17 h2 _x31 h18 h16 h4 t)
  have h21 : ¬ p false 0 4 := fun t => c414 h t h6 h8 h11 h19 h0
  have h22 : ¬ p true 0 4 := fun t => c655 h t _x23 _x35 h20 h10 h15
  exact c4 h h21 h22
theorem c5474 (_x21 : p false 5 6) (_x4 : p false 0 4) (_x8 : ¬ p false 1 3) (_x16 : ¬ p false 3 4) (_x3 : ¬ p false 0 3) (_x6 : p false 0 6) (_x11 : p false 1 6) (_x18 : ¬ p false 3 6) (_x13 : p false 2 4) (_x20 : p false 4 6) (_x1 : p false 0 1) (_x7 : p false 1 2) : False := by
  have h0 : ¬ p false 0 5 := fun t => c384 h t _x1 _x7 _x13 _x20 _x21
  have h1 : ¬ p false 2 5 := fun t => c426 h _x4 _x1 _x11 _x21 t _x13
  have h2 : ¬ p false 4 5 := fun t => c382 h _x6 _x1 _x7 _x13 t _x21
  have h3 : ¬ p false 1 5 := fun t => c474 h _x6 _x4 _x13 _x7 t _x21
  exact c1676 h _x3 _x8 _x16 _x18 h0 h3 h1 h2
theorem c5475 (_x5 : ¬ p false 0 5) (_x10 : ¬ p false 1 5) (_x21 : ¬ p false 5 6) (_x8 : ¬ p false 1 3) (_x16 : ¬ p false 3 4) (_x3 : ¬ p false 0 3) (_x6 : p false 0 6) (_x18 : ¬ p false 3 6) (_x20 : p false 4 6) (_x1 : p false 0 1) (_x7 : p false 1 2) : False := by
  have h0 : p false 2 5 := Classical.byContradiction (fun t => c1675 h _x3 _x8 _x16 _x18 _x5 _x10 t _x21)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c1674 h _x3 _x8 _x16 _x18 _x5 _x10 t _x21)
  exact c386 h _x6 _x1 _x7 h0 h1 _x20
theorem c5476 (_x10 : ¬ p false 1 5) (_x15 : p false 2 6) (_x21 : ¬ p false 5 6) (_x8 : ¬ p false 1 3) (_x16 : ¬ p false 3 4) (_x3 : ¬ p false 0 3) (_x6 : p false 0 6) (_x11 : p false 1 6) (_x18 : ¬ p false 3 6) (_x13 : p false 2 4) (_x9 : p false 1 4) (_x20 : p false 4 6) (_x1 : p false 0 1) (_x7 : p false 1 2) : False := by
  have h0 : p false 0 5 := Classical.byContradiction (fun t => c5475 h t _x10 _x21 _x8 _x16 _x3 _x6 _x18 _x20 _x1 _x7)
  have h1 : ¬ p false 2 5 := fun t => c496 h _x6 h0 t _x13 _x9 _x11
  have h2 : ¬ p false 4 5 := fun t => c498 h _x6 h0 t _x9 _x7 _x15
  exact c1672 h _x3 _x8 _x16 _x18 _x10 h1 h2 _x21
theorem c5477 (_x15 : p false 2 6) (_x21 : ¬ p false 5 6) (_x7 : p false 1 2) (_x8 : ¬ p false 1 3) (_x16 : ¬ p false 3 4) (_x3 : ¬ p false 0 3) (_x6 : p false 0 6) (_x11 : p false 1 6) (_x18 : ¬ p false 3 6) (_x13 : p false 2 4) (_x9 : p false 1 4) (_x20 : p false 4 6) (_x1 : p false 0 1) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c5476 h t _x15 _x21 _x8 _x16 _x3 _x6 _x11 _x18 _x13 _x9 _x20 _x1 _x7)
  have h1 : ¬ p false 2 5 := fun t => c406 h _x6 _x1 h0 t _x13 _x20
  have h2 : ¬ p false 0 5 := fun t => c490 h _x6 t h0 _x7 _x13 _x20
  have h3 : ¬ p false 4 5 := fun t => c410 h _x6 _x1 h0 t _x13 _x15
  exact c1673 h _x3 _x8 _x16 _x18 h2 h1 h3 _x21
theorem c5478 (_x18 : ¬ p false 3 6) (_x31 : p true 1 5) (_x13 : p false 2 4) (_x9 : p false 1 4) (_x35 : p true 2 5) (_x20 : p false 4 6) (_x1 : p false 0 1) (_x24 : p true 0 3) (_x7 : p false 1 2) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) : False := by
  have h0 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h1 : ¬ p true 1 6 := fun t => c333 h _x24 _x23 _x35 _x31 t h0
  have h2 : ¬ p true 0 6 := fun t => c331 h t _x23 _x35 _x31 _x29 h0
  have h3 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h1)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h2)
  have h5 : ¬ p false 0 3 := fun t => c186 h t _x1 h3 _x20 _x13 _x12
  have h6 : ¬ p false 3 4 := fun t => c142 h h4 _x1 _x7 _x12 t _x20
  have h7 : ¬ p false 1 3 := fun t => c154 h h4 _x1 t _x12 _x13 _x20
  have h8 : p true 3 4 := Classical.byContradiction (fun t => c16 h h6 t)
  have h9 : ¬ p true 0 4 := fun t => c99 h t _x23 _x35 _x31 _x29 h8
  have h10 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h9)
  have h11 : ¬ p false 5 6 := fun t => c5474 h t h10 h7 h6 h5 h4 h3 _x18 _x13 _x20 _x1 _x7
  have h12 : p true 5 6 := Classical.byContradiction (fun t => c21 h h11 t)
  have h13 : ¬ p true 2 6 := fun t => c345 h _x24 _x23 t h12 _x31 _x29
  have h14 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h13)
  exact c5477 h h14 h11 _x7 h7 h6 h5 h4 h3 _x18 _x13 _x9 _x20 _x1
theorem c5479 (_x14 : ¬ p false 2 5) (_x21 : ¬ p false 5 6) (_x11 : p false 1 6) (_x10 : ¬ p false 1 5) (_x6 : ¬ p false 0 6) (_x3 : ¬ p false 0 3) (_x2 : ¬ p false 0 2) (_x4 : ¬ p false 0 4) (_x20 : p false 4 6) (_x7 : p false 1 2) (_x12 : p false 2 3) : False := by
  have h0 : p false 3 5 := Classical.byContradiction (fun t => c1065 h _x2 _x3 _x4 _x6 _x10 _x14 t _x21)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c1064 h _x2 _x3 _x4 _x6 _x10 _x14 t _x21)
  exact c746 h _x11 _x7 _x12 h0 h1 _x20
theorem c5480 (_x21 : ¬ p false 5 6) (_x11 : p false 1 6) (_x10 : ¬ p false 1 5) (_x6 : ¬ p false 0 6) (_x3 : ¬ p false 0 3) (_x2 : ¬ p false 0 2) (_x4 : ¬ p false 0 4) (_x18 : p false 3 6) (_x13 : p false 2 4) (_x9 : p false 1 4) (_x20 : p false 4 6) (_x7 : p false 1 2) (_x12 : p false 2 3) : False := by
  have h0 : p false 2 5 := Classical.byContradiction (fun t => c5479 h t _x21 _x11 _x10 _x6 _x3 _x2 _x4 _x20 _x7 _x12)
  have h1 : ¬ p false 4 5 := fun t => c842 h _x11 _x9 t h0 _x12 _x18
  have h2 : ¬ p false 3 5 := fun t => c830 h _x11 _x9 _x13 h0 t _x18
  exact c1063 h _x2 _x3 _x4 _x6 _x10 h2 h1 _x21
theorem c5481 (_x34 : ¬ p true 2 4) (_x35 : p true 2 5) (_x22 : ¬ p true 0 1) (_x24 : p true 0 3) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c5447 h t _x22 _x24 _x12 _x29 _x23 _x38)
  have h1 : ¬ p true 1 4 := fun t => c105 h _x24 _x23 _x35 h0 t _x29
  have h2 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h1)
  have h3 : ¬ p true 4 6 := fun t => c5469 h t _x22 _x24 _x12 _x29 _x23 _x38
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h3)
  have h5 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h6 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h7 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h8 : p true 1 5 := Classical.byContradiction (fun t => c5473 h t _x34 _x35 _x22 _x24 _x12 _x29 _x23 _x38)
  have h9 : p false 3 6 := Classical.byContradiction (fun t => c5478 h t h8 h7 h2 _x35 h4 h5 _x24 h6 _x12 _x29 _x23)
  have h10 : ¬ p false 0 4 := fun t => c144 h t h5 h6 _x12 h9 h4
  have h11 : ¬ p false 0 2 := fun t => c176 h t h5 h2 h4 h9 _x12
  have h12 : ¬ p false 0 3 := fun t => c148 h t h5 h6 h7 h4 h9
  have h13 : ¬ p false 0 6 := fun t => c166 h t h5 h2 h7 _x12 h9
  have h14 : ¬ p false 1 5 := fun t => c5470 h h9 t h7 h2 h4 h5 h6 _x12
  have h15 : p true 0 4 := Classical.byContradiction (fun t => c4 h h10 t)
  have h16 : p true 0 6 := Classical.byContradiction (fun t => c6 h h13 t)
  have h17 : ¬ p true 3 4 := fun t => c99 h h15 _x23 _x35 h8 _x29 t
  have h18 : ¬ p true 1 6 := fun t => c605 h h16 h15 h0 _x38 _x29 t
  have h19 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h17)
  have h20 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h18)
  have h21 : p false 5 6 := Classical.byContradiction (fun t => c5480 h t h20 h14 h13 h12 h11 h10 h9 h7 h2 h4 h6 _x12)
  have h22 : ¬ p false 4 5 := fun t => c752 h h2 h6 _x12 h9 h21 t
  have h23 : ¬ p false 3 5 := fun t => c748 h h2 h6 _x12 t h21 h4
  have h24 : ¬ p false 2 5 := fun t => c774 h h2 h6 t h21 h9 h19
  exact c1066 h h11 h12 h10 h13 h14 h24 h23 h22
theorem c5482 (_x27 : p true 0 6) (_x37 : p true 3 4) (_x28 : ¬ p true 1 2) (_x31 : ¬ p true 1 5) (_x34 : p true 2 4) (_x30 : ¬ p true 1 4) (_x35 : p true 2 5) (_x41 : ¬ p true 4 6) (_x40 : p true 4 5) (_x22 : ¬ p true 0 1) (_x24 : p true 0 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 2 6 := fun t => c695 h _x27 _x24 _x38 _x40 _x34 t
  have h1 : ¬ p true 3 6 := fun t => c639 h _x27 _x23 _x34 _x40 _x38 t
  have h2 : ¬ p true 5 6 := fun t => c683 h _x27 _x24 _x37 _x34 _x35 t
  exact c1397 h _x22 _x28 _x30 _x31 h0 h1 _x41 h2
theorem c5483 (_x36 : ¬ p true 2 6) (_x27 : ¬ p true 0 6) (_x37 : p true 3 4) (_x26 : p true 0 5) (_x28 : ¬ p true 1 2) (_x31 : ¬ p true 1 5) (_x34 : p true 2 4) (_x30 : ¬ p true 1 4) (_x41 : ¬ p true 4 6) (_x22 : ¬ p true 0 1) (_x23 : p true 0 2) : False := by
  have h0 : p true 5 6 := Classical.byContradiction (fun t => c1399 h _x22 _x28 _x30 _x31 _x27 _x36 _x41 t)
  have h1 : p true 3 6 := Classical.byContradiction (fun t => c1401 h _x22 _x28 _x30 _x31 _x27 _x36 t _x41)
  exact c637 h _x26 _x23 _x34 _x37 h1 h0
theorem c5484 (_x21 : p false 5 6) (_x28 : ¬ p true 1 2) (_x18 : p false 3 6) (_x31 : ¬ p true 1 5) (_x34 : p true 2 4) (_x30 : ¬ p true 1 4) (_x35 : p true 2 5) (_x41 : ¬ p true 4 6) (_x40 : p true 4 5) (_x22 : ¬ p true 0 1) (_x24 : p true 0 3) (_x7 : p false 1 2) (_x12 : p false 2 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h2 : ¬ p false 0 4 := fun t => c144 h t h0 _x7 _x12 _x18 h1
  have h3 : p true 0 4 := Classical.byContradiction (fun t => c4 h h2 t)
  have h4 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h5 : ¬ p false 0 5 := fun t => c264 h t h0 _x7 _x12 _x18 _x21
  have h6 : ¬ p false 3 4 := fun t => c744 h h4 _x7 _x12 t h1 _x21
  have h7 : p true 0 5 := Classical.byContradiction (fun t => c5 h h5 t)
  have h8 : p true 3 4 := Classical.byContradiction (fun t => c16 h h6 t)
  have h9 : ¬ p true 0 6 := fun t => c5482 h t h8 _x28 _x31 _x34 _x30 _x35 _x41 _x40 _x22 _x24 _x23 _x38
  have h10 : p true 2 6 := Classical.byContradiction (fun t => c5483 h t h9 h8 h7 _x28 _x31 _x34 _x30 _x41 _x22 _x23)
  have h11 : ¬ p true 3 6 := fun t => c661 h h3 _x23 h10 t _x38 _x40
  have h12 : ¬ p true 5 6 := fun t => c669 h _x24 _x23 h10 t _x40 h8
  exact c1398 h _x22 _x28 _x30 _x31 h9 h11 _x41 h12
theorem c5485 (_x18 : p false 3 6) (_x35 : p true 2 5) (_x22 : ¬ p true 0 1) (_x24 : p true 0 3) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c5447 h t _x22 _x24 _x12 _x29 _x23 _x38)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c5481 h t _x35 _x22 _x24 _x12 _x29 _x23 _x38)
  have h2 : ¬ p true 1 5 := fun t => c97 h _x24 _x23 h1 h0 t _x29
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h2)
  have h4 : ¬ p true 1 4 := fun t => c105 h _x24 _x23 _x35 h0 t _x29
  have h5 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h4)
  have h6 : ¬ p true 4 6 := fun t => c5469 h t _x22 _x24 _x12 _x29 _x23 _x38
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h6)
  have h8 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h9 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h10 : ¬ p false 0 4 := fun t => c144 h t h8 h9 _x12 _x18 h7
  have h11 : ¬ p false 0 2 := fun t => c176 h t h8 h5 h7 _x18 _x12
  have h12 : ¬ p false 4 5 := fun t => c750 h h3 h9 _x12 _x18 h7 t
  have h13 : ¬ p false 2 5 := fun t => c848 h h3 h5 h7 _x18 _x12 t
  have h14 : p true 0 4 := Classical.byContradiction (fun t => c4 h h10 t)
  have h15 : ¬ p true 1 2 := fun t => c73 h h14 _x23 t _x29 _x38 h0
  have h16 : ¬ p false 5 6 := fun t => c5484 h t h15 _x18 h2 h1 h4 _x35 h6 h0 _x22 _x24 h9 _x12 _x23 _x38
  have h17 : p true 5 6 := Classical.byContradiction (fun t => c21 h h16 t)
  have h18 : ¬ p true 2 6 := fun t => c697 h h14 _x24 _x38 h17 t h1
  have h19 : ¬ p true 3 6 := fun t => c705 h h14 _x24 t h17 _x35 h1
  have h20 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h18)
  have h21 : p true 0 6 := Classical.byContradiction (fun t => c1401 h _x22 h15 h4 h2 t h18 h19 h6)
  have h22 : ¬ p false 0 3 := fun t => c174 h t h8 h5 h7 h20 _x12
  have h23 : ¬ p false 3 5 := fun t => c846 h h3 h5 h7 h20 _x12 t
  have h24 : ¬ p true 3 4 := fun t => c683 h h21 _x24 t h1 _x35 h17
  have h25 : p false 0 6 := Classical.byContradiction (fun t => c1062 h h11 h22 h10 t h13 h23 h12 h16)
  have h26 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h24)
  exact c142 h h25 h8 h9 _x12 h26 h7
theorem c5486 (_x25 : p true 0 4) (_x42 : ¬ p true 5 6) (_x39 : p true 3 6) (_x31 : ¬ p true 1 5) (_x34 : p true 2 4) (_x30 : ¬ p true 1 4) (_x35 : p true 2 5) (_x41 : ¬ p true 4 6) (_x40 : p true 4 5) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 0 6 := fun t => c639 h t _x23 _x34 _x40 _x38 _x39
  have h1 : ¬ p true 1 2 := fun t => c73 h _x25 _x23 t _x29 _x38 _x40
  have h2 : ¬ p true 2 6 := fun t => c661 h _x25 _x23 t _x39 _x38 _x40
  exact c2663 h _x31 _x30 h2 _x41 h1 h0 _x42 _x35 _x38 _x25 _x34
theorem c5487 (_x35 : p true 2 5) (_x22 : ¬ p true 0 1) (_x24 : p true 0 3) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 4 6 := fun t => c5469 h t _x22 _x24 _x12 _x29 _x23 _x38
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h0)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c5447 h t _x22 _x24 _x12 _x29 _x23 _x38)
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h4 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h5 : ¬ p true 1 4 := fun t => c105 h _x24 _x23 _x35 h2 t _x29
  have h6 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h5)
  have h7 : p true 2 4 := Classical.byContradiction (fun t => c5481 h t _x35 _x22 _x24 _x12 _x29 _x23 _x38)
  have h8 : ¬ p true 1 5 := fun t => c97 h _x24 _x23 h7 h2 t _x29
  have h9 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h8)
  have h10 : ¬ p false 3 6 := fun t => c5485 h t _x35 _x22 _x24 _x12 _x29 _x23 _x38
  have h11 : p true 3 6 := Classical.byContradiction (fun t => c18 h h10 t)
  have h12 : ¬ p true 0 6 := fun t => c639 h t _x23 h7 h2 _x38 h11
  have h13 : ¬ p true 5 6 := fun t => c641 h _x24 _x23 h7 h2 t h11
  have h14 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h12)
  have h15 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h13)
  have h16 : ¬ p false 3 4 := fun t => c142 h h14 h3 h4 _x12 t h1
  have h17 : ¬ p false 0 3 := fun t => c234 h h14 t _x12 h4 h6 h1
  have h18 : ¬ p false 3 5 := fun t => c748 h h6 h4 _x12 t h15 h1
  have h19 : p true 3 4 := Classical.byContradiction (fun t => c16 h h16 t)
  have h20 : ¬ p true 0 4 := fun t => c5486 h t h13 h11 h8 h7 h5 _x35 h0 h2 _x29 _x23 _x38
  have h21 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h20)
  have h22 : ¬ p false 2 4 := fun t => c474 h h14 h21 t h4 h9 h15
  have h23 : ¬ p false 2 5 := fun t => c388 h h21 h3 h4 t h15 h1
  have h24 : ¬ p false 0 2 := fun t => c436 h h21 t h4 h9 h15 h1
  have h25 : p false 2 6 := Classical.byContradiction (fun t => c1418 h h24 h22 h23 t h17 h16 h18 h10)
  have h26 : ¬ p false 0 5 := fun t => c488 h t h21 h1 h25 h4 h9
  have h27 : p true 0 5 := Classical.byContradiction (fun t => c5 h h26 t)
  have h28 : ¬ p true 1 2 := fun t => c107 h h27 _x24 _x29 t h7 h2
  have h29 : ¬ p true 2 6 := fun t => c699 h h27 _x24 h11 t h7 h2
  exact c5483 h h29 h12 h19 h27 h28 h8 h7 h5 h0 _x22 _x23
theorem c5488 (_x27 : ¬ p true 0 6) (_x34 : p true 2 4) (_x22 : ¬ p true 0 1) (_x24 : p true 0 3) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c5447 h t _x22 _x24 _x12 _x29 _x23 _x38)
  have h1 : ¬ p true 1 5 := fun t => c97 h _x24 _x23 _x34 h0 t _x29
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h1)
  have h3 : ¬ p true 2 5 := fun t => c5487 h t _x22 _x24 _x12 _x29 _x23 _x38
  have h4 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h3)
  have h5 : ¬ p true 4 6 := fun t => c5469 h t _x22 _x24 _x12 _x29 _x23 _x38
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h5)
  have h7 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h8 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h9 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h10 : ¬ p false 3 6 := fun t => c286 h h9 h7 h2 h4 _x12 t
  have h11 : ¬ p false 2 4 := fun t => c406 h h9 h7 h2 h4 t h6
  have h12 : ¬ p false 4 5 := fun t => c386 h h9 h7 h8 h4 t h6
  have h13 : p true 3 6 := Classical.byContradiction (fun t => c18 h h10 t)
  have h14 : ¬ p true 5 6 := fun t => c641 h _x24 _x23 _x34 h0 t h13
  have h15 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h14)
  have h16 : ¬ p false 3 5 := fun t => c262 h h9 h7 h8 _x12 t h15
  have h17 : ¬ p false 1 3 := fun t => c274 h h9 h7 t _x12 h4 h15
  have h18 : ¬ p false 0 4 := fun t => c388 h t h7 h8 h4 h15 h6
  have h19 : ¬ p false 0 3 := fun t => c354 h h9 t _x12 h8 h2 h15
  have h20 : p true 0 4 := Classical.byContradiction (fun t => c4 h h18 t)
  have h21 : p false 1 4 := Classical.byContradiction (fun t => c1626 h h19 h17 h16 h10 h18 t h11 h12)
  have h22 : ¬ p true 1 2 := fun t => c73 h h20 _x23 t _x29 _x38 h0
  have h23 : ¬ p true 2 6 := fun t => c661 h h20 _x23 t h13 _x38 h0
  have h24 : ¬ p false 0 5 := fun t => c494 h h9 t h4 h8 h21 h6
  have h25 : p true 1 4 := Classical.byContradiction (fun t => c1399 h _x22 h22 t h1 _x27 h23 h5 h14)
  have h26 : p true 0 5 := Classical.byContradiction (fun t => c5 h h24 t)
  exact c91 h h26 _x23 _x34 h25 _x29 _x38
theorem c5489 (_x34 : p true 2 4) (_x22 : ¬ p true 0 1) (_x24 : p true 0 3) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 2 5 := fun t => c5487 h t _x22 _x24 _x12 _x29 _x23 _x38
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h0)
  have h2 : ¬ p true 4 6 := fun t => c5469 h t _x22 _x24 _x12 _x29 _x23 _x38
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h2)
  have h4 : p true 4 5 := Classical.byContradiction (fun t => c5447 h t _x22 _x24 _x12 _x29 _x23 _x38)
  have h5 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h6 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h7 : ¬ p true 1 5 := fun t => c97 h _x24 _x23 _x34 h4 t _x29
  have h8 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h7)
  have h9 : p true 0 6 := Classical.byContradiction (fun t => c5488 h t _x34 _x22 _x24 _x12 _x29 _x23 _x38)
  have h10 : ¬ p true 2 6 := fun t => c695 h h9 _x24 _x38 h4 _x34 t
  have h11 : ¬ p true 3 6 := fun t => c639 h h9 _x23 _x34 h4 _x38 t
  have h12 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h10)
  have h13 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h11)
  have h14 : ¬ p false 0 4 := fun t => c408 h t h5 h8 h1 h12 h3
  have h15 : ¬ p false 1 4 := fun t => c848 h h8 t h3 h13 _x12 h1
  have h16 : p true 0 4 := Classical.byContradiction (fun t => c4 h h14 t)
  have h17 : p true 1 4 := Classical.byContradiction (fun t => c9 h h15 t)
  have h18 : ¬ p true 5 6 := fun t => c587 h h9 h16 h17 _x29 _x38 t
  have h19 : ¬ p true 0 5 := fun t => c91 h t _x23 _x34 h17 _x29 _x38
  have h20 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h18)
  have h21 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h19)
  exact c264 h h21 h5 h6 _x12 h13 h20
theorem c5490 (_x30 : p true 1 4) (_x26 : p true 0 5) (_x32 : ¬ p true 1 6) (_x28 : ¬ p true 1 2) (_x27 : p true 0 6) (_x34 : ¬ p true 2 4) (_x35 : ¬ p true 2 5) (_x41 : ¬ p true 4 6) (_x40 : p true 4 5) (_x24 : p true 0 3) (_x29 : p true 1 3) (_x23 : p true 0 2) : False := by
  have h0 : ¬ p true 3 6 := fun t => c619 h _x27 _x26 _x40 _x30 _x29 t
  have h1 : ¬ p true 5 6 := fun t => c551 h _x27 _x24 _x29 _x30 _x40 t
  have h2 : ¬ p true 2 3 := fun t => c83 h _x26 _x23 t _x29 _x30 _x40
  exact c1587 h _x28 h2 _x34 _x35 _x32 h0 _x41 h1
theorem c5491 (_x25 : p true 0 4) (_x31 : ¬ p true 1 5) (_x22 : ¬ p true 0 1) (_x24 : p true 0 3) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h1 : ¬ p true 2 4 := fun t => c5489 h t _x22 _x24 _x12 _x29 _x23 _x38
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h1)
  have h3 : ¬ p true 2 5 := fun t => c5487 h t _x22 _x24 _x12 _x29 _x23 _x38
  have h4 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h3)
  have h5 : ¬ p true 4 6 := fun t => c5469 h t _x22 _x24 _x12 _x29 _x23 _x38
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h5)
  have h7 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h8 : ¬ p false 0 6 := fun t => c406 h t h0 h7 h4 h2 h6
  have h9 : p true 0 6 := Classical.byContradiction (fun t => c6 h h8 t)
  have h10 : p true 4 5 := Classical.byContradiction (fun t => c5447 h t _x22 _x24 _x12 _x29 _x23 _x38)
  have h11 : ¬ p true 1 2 := fun t => c73 h _x25 _x23 t _x29 _x38 h10
  have h12 : ¬ p true 1 6 := fun t => c605 h h9 _x25 h10 _x38 _x29 t
  have h13 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h12)
  have h14 : ¬ p false 3 5 := fun t => c854 h h13 h7 t _x12 h2 h6
  have h15 : ¬ p false 0 5 := fun t => c422 h t h0 h13 h6 h2 h4
  have h16 : ¬ p false 3 4 := fun t => c850 h h13 h7 h4 _x12 t h6
  have h17 : p true 0 5 := Classical.byContradiction (fun t => c5 h h15 t)
  have h18 : p true 3 4 := Classical.byContradiction (fun t => c16 h h16 t)
  have h19 : ¬ p true 1 4 := fun t => c5490 h t h17 h12 h11 h9 h1 h3 h5 h10 _x24 _x29 _x23
  have h20 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h19)
  have h21 : ¬ p false 3 6 := fun t => c848 h h7 h20 h6 t _x12 h4
  have h22 : p true 3 6 := Classical.byContradiction (fun t => c18 h h21 t)
  have h23 : ¬ p true 2 6 := fun t => c661 h _x25 _x23 t h22 _x38 h10
  have h24 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h23)
  have h25 : p true 2 3 := Classical.byContradiction (fun t => c1192 h _x22 h19 _x31 h12 t h1 h3 h23)
  have h26 : ¬ p false 0 4 := fun t => c408 h t h0 h7 h4 h24 h6
  have h27 : ¬ p true 5 6 := fun t => c623 h h9 _x23 h25 h18 h10 t
  have h28 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h27)
  have h29 : ¬ p false 1 3 := fun t => c796 h h20 t _x12 h4 h28 h6
  have h30 : ¬ p false 0 2 := fun t => c416 h t h0 h7 h28 h6 h2
  exact c963 h h30 h26 h15 h8 h29 h16 h14 h21
theorem c5492 (_x31 : ¬ p true 1 5) (_x22 : ¬ p true 0 1) (_x24 : p true 0 3) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 2 5 := fun t => c5487 h t _x22 _x24 _x12 _x29 _x23 _x38
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h0)
  have h2 : ¬ p true 4 6 := fun t => c5469 h t _x22 _x24 _x12 _x29 _x23 _x38
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h2)
  have h4 : p true 4 5 := Classical.byContradiction (fun t => c5447 h t _x22 _x24 _x12 _x29 _x23 _x38)
  have h5 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h6 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h7 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h8 : ¬ p true 0 4 := fun t => c5491 h t _x31 _x22 _x24 _x12 _x29 _x23 _x38
  have h9 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h8)
  have h10 : ¬ p false 3 4 := fun t => c58 h h9 h5 h7 h1 _x12 t
  have h11 : ¬ p false 5 6 := fun t => c388 h h9 h5 h6 h1 t h3
  have h12 : ¬ p false 2 6 := fun t => c408 h h9 h5 h7 h1 t h3
  have h13 : p true 3 4 := Classical.byContradiction (fun t => c16 h h10 t)
  have h14 : p true 5 6 := Classical.byContradiction (fun t => c21 h h11 t)
  have h15 : p true 2 6 := Classical.byContradiction (fun t => c15 h h12 t)
  exact c669 h _x24 _x23 h15 h14 h4 h13
theorem c5493 (_x27 : p true 0 6) (_x16 : ¬ p false 3 4) (_x15 : p false 2 6) (_x21 : ¬ p false 5 6) (_x18 : ¬ p false 3 6) (_x4 : p false 0 4) (_x31 : p true 1 5) (_x14 : p false 2 5) (_x20 : p false 4 6) (_x40 : p true 4 5) (_x1 : p false 0 1) (_x24 : p true 0 3) (_x12 : p false 2 3) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h1 : ¬ p false 1 3 := fun t => c156 h _x4 _x1 t _x12 _x15 _x20
  have h2 : ¬ p false 1 5 := fun t => c408 h _x4 _x1 t _x14 _x15 _x20
  have h3 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h4 : ¬ p true 1 4 := fun t => c551 h _x27 _x24 _x29 t _x40 h3
  have h5 : ¬ p true 1 6 := fun t => c567 h _x27 _x24 h0 _x40 _x31 t
  have h6 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h4)
  have h7 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h5)
  have h8 : ¬ p false 0 3 := fun t => c174 h t _x1 h6 _x20 _x15 _x12
  have h9 : ¬ p false 0 5 := fun t => c402 h t _x1 h6 _x20 _x15 _x14
  have h10 : ¬ p false 4 5 := fun t => c420 h _x4 _x1 h7 _x15 _x14 t
  exact c1674 h h8 h1 _x16 _x18 h9 h2 h10 _x21
theorem c5494 (_x9 : p false 1 4) (_x6 : p false 0 6) (_x16 : ¬ p false 3 4) (_x8 : ¬ p false 1 3) (_x10 : ¬ p false 1 5) (_x15 : p false 2 6) (_x21 : ¬ p false 5 6) (_x18 : ¬ p false 3 6) (_x14 : p false 2 5) (_x20 : p false 4 6) (_x1 : p false 0 1) (_x7 : p false 1 2) (_x12 : p false 2 3) : False := by
  have h0 : ¬ p false 0 3 := fun t => c174 h t _x1 _x9 _x20 _x15 _x12
  have h1 : ¬ p false 0 5 := fun t => c402 h t _x1 _x9 _x20 _x15 _x14
  exact c5475 h h1 _x10 _x21 _x8 _x16 h0 _x6 _x18 _x20 _x1 _x7
theorem c5495 (_x16 : ¬ p false 3 4) (_x36 : ¬ p true 2 6) (_x28 : ¬ p true 1 2) (_x4 : p false 0 4) (_x31 : p true 1 5) (_x34 : ¬ p true 2 4) (_x14 : p false 2 5) (_x20 : p false 4 6) (_x40 : p true 4 5) (_x1 : p false 0 1) (_x24 : p true 0 3) (_x7 : p false 1 2) (_x12 : p false 2 3) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h1 : ¬ p false 1 3 := fun t => c156 h _x4 _x1 t _x12 h0 _x20
  have h2 : ¬ p false 1 5 := fun t => c408 h _x4 _x1 t _x14 h0 _x20
  have h3 : ¬ p false 5 6 := fun t => c388 h _x4 _x1 _x7 _x14 t _x20
  have h4 : p true 5 6 := Classical.byContradiction (fun t => c21 h h3 t)
  have h5 : ¬ p false 3 6 := fun t => c144 h _x4 _x1 _x7 _x12 t _x20
  have h6 : p true 3 6 := Classical.byContradiction (fun t => c18 h h5 t)
  have h7 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h8 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h9 : ¬ p true 0 6 := fun t => c5493 h t _x16 h0 h3 h5 _x4 _x31 _x14 _x20 _x40 _x1 _x24 _x12 _x29
  have h10 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h9)
  have h11 : ¬ p false 1 4 := fun t => c5494 h t h10 _x16 h1 h2 h0 h3 h5 _x14 _x20 _x1 _x7 _x12
  have h12 : p true 1 4 := Classical.byContradiction (fun t => c9 h h11 t)
  have h13 : ¬ p true 1 6 := fun t => c3161 h _x24 t _x28 h12 h4 _x34 h6 h8 _x31 _x40 _x36
  have h14 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h13)
  have h15 : ¬ p false 0 3 := fun t => c186 h t _x1 h14 _x20 h7 _x12
  have h16 : ¬ p false 0 5 := fun t => c422 h t _x1 h14 _x20 h7 _x14
  exact c5475 h h16 h2 h3 h1 _x16 h15 h10 h5 _x20 _x1 _x7
theorem c5496 (_x25 : ¬ p true 0 4) (_x31 : p true 1 5) (_x34 : ¬ p true 2 4) (_x35 : ¬ p true 2 5) (_x41 : ¬ p true 4 6) (_x40 : p true 4 5) (_x1 : p false 0 1) (_x24 : p true 0 3) (_x7 : p false 1 2) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) : False := by
  have h0 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h3 : ¬ p false 3 6 := fun t => c144 h h2 _x1 _x7 _x12 t h1
  have h4 : ¬ p false 5 6 := fun t => c388 h h2 _x1 _x7 h0 t h1
  have h5 : p true 3 6 := Classical.byContradiction (fun t => c18 h h3 t)
  have h6 : p true 5 6 := Classical.byContradiction (fun t => c21 h h4 t)
  have h7 : ¬ p true 1 2 := fun t => c317 h _x24 _x23 t _x31 h6 h5
  have h8 : ¬ p true 2 6 := fun t => c345 h _x24 _x23 t h6 _x31 _x29
  have h9 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h8)
  have h10 : p false 3 4 := Classical.byContradiction (fun t => c5495 h t h8 h7 h2 _x31 _x34 h0 h1 _x40 _x1 _x24 _x7 _x12 _x29)
  have h11 : ¬ p false 0 6 := fun t => c142 h t _x1 _x7 _x12 h10 h1
  have h12 : ¬ p false 1 6 := fun t => c178 h h2 _x1 t h9 _x12 h10
  have h13 : p true 0 6 := Classical.byContradiction (fun t => c6 h h11 t)
  have h14 : p true 1 6 := Classical.byContradiction (fun t => c11 h h12 t)
  have h15 : ¬ p true 2 3 := fun t => c323 h h13 _x23 t _x29 _x31 h6
  have h16 : ¬ p true 1 4 := fun t => c551 h h13 _x24 _x29 t _x40 h6
  have h17 : ¬ p true 3 4 := fun t => c567 h h13 _x24 t _x40 _x31 h14
  exact c1490 h h7 h15 _x35 h8 _x25 h16 h17 _x41
theorem c5497 (_x4 : p false 0 4) (_x11 : p false 1 6) (_x36 : ¬ p true 2 6) (_x28 : ¬ p true 1 2) (_x31 : p true 1 5) (_x34 : ¬ p true 2 4) (_x14 : p false 2 5) (_x20 : p false 4 6) (_x40 : p true 4 5) (_x1 : p false 0 1) (_x24 : p true 0 3) (_x7 : p false 1 2) (_x12 : p false 2 3) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c5495 h t _x36 _x28 _x4 _x31 _x34 _x14 _x20 _x40 _x1 _x24 _x7 _x12 _x29)
  exact c178 h _x4 _x1 _x11 h0 _x12 h1
theorem c5498 (_x16 : p false 3 4) (_x4 : ¬ p false 0 4) (_x3 : ¬ p false 0 3) (_x11 : p false 1 6) (_x21 : ¬ p false 5 6) (_x25 : p true 0 4) (_x31 : p true 1 5) (_x14 : p false 2 5) (_x20 : p false 4 6) (_x40 : p true 4 5) (_x1 : p false 0 1) (_x7 : p false 1 2) (_x12 : p false 2 3) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 0 6 := fun t => c142 h t _x1 _x7 _x12 _x16 _x20
  have h1 : ¬ p false 1 5 := fun t => c850 h _x11 t _x14 _x12 _x16 _x20
  have h2 : ¬ p false 3 5 := fun t => c766 h _x11 _x7 _x14 t _x16 _x20
  have h3 : ¬ p false 0 2 := fun t => c188 h t _x1 _x11 _x20 _x16 _x12
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c6 h h0 t)
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c1063 h h3 _x3 _x4 h0 h1 h2 t _x21)
  have h6 : ¬ p true 3 6 := fun t => c603 h h4 _x25 _x40 _x31 _x29 t
  have h7 : ¬ p false 3 6 := fun t => c770 h _x11 _x7 _x14 h5 _x16 t
  exact c18 h h7 h6
theorem c5499 (_x21 : ¬ p false 5 6) (_x36 : ¬ p true 2 6) (_x33 : ¬ p true 2 3) (_x28 : ¬ p true 1 2) (_x25 : p true 0 4) (_x31 : p true 1 5) (_x34 : ¬ p true 2 4) (_x35 : ¬ p true 2 5) (_x41 : ¬ p true 4 6) (_x40 : p true 4 5) (_x1 : p false 0 1) (_x24 : p true 0 3) (_x7 : p false 1 2) (_x12 : p false 2 3) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h3 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h4 : ¬ p true 1 6 := fun t => c561 h _x25 _x24 _x29 t h3 _x40
  have h5 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h4)
  have h6 : ¬ p false 0 3 := fun t => c186 h t _x1 h5 h2 h0 _x12
  have h7 : ¬ p false 0 5 := fun t => c422 h t _x1 h5 h2 h0 h1
  have h8 : ¬ p false 0 4 := fun t => c5497 h t h5 _x36 _x28 _x31 _x34 h1 h2 _x40 _x1 _x24 _x7 _x12 _x29
  have h9 : ¬ p false 3 4 := fun t => c5498 h t h8 h6 h5 _x21 _x25 _x31 h1 h2 _x40 _x1 _x7 _x12 _x29
  have h10 : p true 3 4 := Classical.byContradiction (fun t => c16 h h9 t)
  have h11 : ¬ p true 0 6 := fun t => c595 h t _x25 h10 _x29 _x31 h3
  have h12 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h11)
  have h13 : p true 3 6 := Classical.byContradiction (fun t => c1591 h _x28 _x33 _x34 _x35 h11 h4 t _x41)
  have h14 : ¬ p false 1 5 := fun t => c406 h h12 _x1 t h1 h0 h2
  have h15 : ¬ p false 1 3 := fun t => c154 h h12 _x1 t _x12 h0 h2
  have h16 : p false 3 6 := Classical.byContradiction (fun t => c5475 h h7 h14 _x21 h15 h9 h6 h12 t h2 _x1 _x7)
  have h17 : ¬ p true 1 4 := fun t => c585 h _x25 _x24 h13 h3 _x31 t
  have h18 : ¬ p false 1 4 := fun t => c166 h h12 _x1 t h0 _x12 h16
  exact c9 h h18 h17
theorem c5500 (_x27 : ¬ p true 0 6) (_x32 : ¬ p true 1 6) (_x21 : p false 5 6) (_x33 : ¬ p true 2 3) (_x28 : ¬ p true 1 2) (_x25 : p true 0 4) (_x31 : p true 1 5) (_x34 : ¬ p true 2 4) (_x35 : ¬ p true 2 5) (_x41 : ¬ p true 4 6) (_x1 : p false 0 1) (_x24 : p true 0 3) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h3 : p true 3 6 := Classical.byContradiction (fun t => c1591 h _x28 _x33 _x34 _x35 _x27 _x32 t _x41)
  have h4 : p true 5 6 := Classical.byContradiction (fun t => c1589 h _x28 _x33 _x34 _x35 _x27 _x32 _x41 t)
  have h5 : ¬ p false 1 4 := fun t => c394 h h2 _x1 t h0 h1 _x21
  have h6 : ¬ p true 1 4 := fun t => c585 h _x25 _x24 h3 h4 _x31 t
  exact c9 h h5 h6
theorem c5501 (_x32 : ¬ p true 1 6) (_x37 : p true 3 4) (_x21 : p false 5 6) (_x33 : ¬ p true 2 3) (_x28 : ¬ p true 1 2) (_x25 : p true 0 4) (_x31 : p true 1 5) (_x34 : ¬ p true 2 4) (_x35 : ¬ p true 2 5) (_x41 : ¬ p true 4 6) (_x40 : p true 4 5) (_x1 : p false 0 1) (_x24 : p true 0 3) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c5500 h t _x32 _x21 _x33 _x28 _x25 _x31 _x34 _x35 _x41 _x1 _x24)
  have h1 : ¬ p true 3 6 := fun t => c603 h h0 _x25 _x40 _x31 _x29 t
  have h2 : ¬ p true 5 6 := fun t => c595 h h0 _x25 _x37 _x29 _x31 t
  exact c1587 h _x28 _x33 _x34 _x35 _x32 h1 _x41 h2
theorem c5502 (_x37 : p true 3 4) (_x26 : p true 0 5) (_x21 : p false 5 6) (_x33 : ¬ p true 2 3) (_x28 : ¬ p true 1 2) (_x25 : p true 0 4) (_x31 : p true 1 5) (_x34 : ¬ p true 2 4) (_x35 : ¬ p true 2 5) (_x41 : ¬ p true 4 6) (_x40 : p true 4 5) (_x1 : p false 0 1) (_x24 : p true 0 3) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 6 := Classical.byContradiction (fun t => c5501 h t _x37 _x21 _x33 _x28 _x25 _x31 _x34 _x35 _x41 _x40 _x1 _x24 _x29)
  have h1 : ¬ p true 0 6 := fun t => c567 h t _x24 _x37 _x40 _x31 h0
  have h2 : ¬ p true 3 6 := fun t => c601 h _x26 _x25 _x37 t h0 _x31
  have h3 : ¬ p true 5 6 := fun t => c597 h _x26 _x25 _x37 _x29 h0 t
  exact c1588 h _x28 _x33 _x34 _x35 h1 h2 _x41 h3
theorem c5503 (_x21 : p false 5 6) (_x22 : ¬ p true 0 1) (_x24 : p true 0 3) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c5447 h t _x22 _x24 _x12 _x29 _x23 _x38)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c5492 h t _x22 _x24 _x12 _x29 _x23 _x38)
  have h2 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h4 : ¬ p true 4 6 := fun t => c5469 h t _x22 _x24 _x12 _x29 _x23 _x38
  have h5 : ¬ p true 2 5 := fun t => c5487 h t _x22 _x24 _x12 _x29 _x23 _x38
  have h6 : ¬ p true 2 4 := fun t => c5489 h t _x22 _x24 _x12 _x29 _x23 _x38
  have h7 : p true 0 4 := Classical.byContradiction (fun t => c5496 h t h1 h6 h5 h4 h0 h3 _x24 h2 _x12 _x29 _x23)
  have h8 : ¬ p true 2 3 := fun t => c85 h h7 _x23 t _x29 h1 h0
  have h9 : ¬ p true 1 2 := fun t => c73 h h7 _x23 t _x29 _x38 h0
  have h10 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h6)
  have h11 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h5)
  have h12 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h4)
  have h13 : ¬ p false 0 5 := fun t => c384 h t h3 h2 h10 h12 _x21
  have h14 : p true 0 5 := Classical.byContradiction (fun t => c5 h h13 t)
  have h15 : ¬ p true 3 4 := fun t => c5502 h t h14 _x21 h8 h9 h7 h1 h6 h5 h4 h0 h3 _x24 _x29
  have h16 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h15)
  have h17 : ¬ p false 0 6 := fun t => c142 h t h3 h2 _x12 h16 h12
  have h18 : p true 0 6 := Classical.byContradiction (fun t => c6 h h17 t)
  have h19 : ¬ p true 3 6 := fun t => c603 h h18 h7 h0 h1 _x29 t
  have h20 : ¬ p true 1 6 := fun t => c605 h h18 h7 h0 _x38 _x29 t
  have h21 : ¬ p true 1 4 := fun t => c5490 h t h14 h20 h9 h18 h6 h5 h4 h0 _x24 _x29 _x23
  have h22 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h19)
  have h23 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h21)
  exact c774 h h23 h2 h11 _x21 h22 h16
theorem c5504 (_x22 : ¬ p true 0 1) (_x24 : p true 0 3) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c5447 h t _x22 _x24 _x12 _x29 _x23 _x38)
  have h3 : ¬ p true 4 6 := fun t => c5469 h t _x22 _x24 _x12 _x29 _x23 _x38
  have h4 : ¬ p true 2 5 := fun t => c5487 h t _x22 _x24 _x12 _x29 _x23 _x38
  have h5 : ¬ p true 2 4 := fun t => c5489 h t _x22 _x24 _x12 _x29 _x23 _x38
  have h6 : p true 1 5 := Classical.byContradiction (fun t => c5492 h t _x22 _x24 _x12 _x29 _x23 _x38)
  have h7 : p true 0 4 := Classical.byContradiction (fun t => c5496 h t h6 h5 h4 h3 h2 h1 _x24 h0 _x12 _x29 _x23)
  have h8 : ¬ p true 1 2 := fun t => c73 h h7 _x23 t _x29 _x38 h2
  have h9 : ¬ p true 2 3 := fun t => c85 h h7 _x23 t _x29 h6 h2
  have h10 : ¬ p false 5 6 := fun t => c5503 h t _x22 _x24 _x12 _x29 _x23 _x38
  have h11 : p true 5 6 := Classical.byContradiction (fun t => c21 h h10 t)
  have h12 : p true 2 6 := Classical.byContradiction (fun t => c5499 h h10 t h9 h8 h7 h6 h5 h4 h3 h2 h1 _x24 h0 _x12 _x29)
  exact c345 h _x24 _x23 h12 h11 h6 _x29
theorem c5505 (_x40 : p true 4 5) (_x35 : ¬ p true 2 5) (_x41 : ¬ p true 4 6) (_x1 : p false 0 1) (_x36 : p true 2 6) (_x22 : p true 0 1) (_x7 : p false 1 2) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 5 6 := fun t => c281 h _x23 _x22 _x29 _x38 t _x36
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h0)
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h4 : ¬ p false 0 4 := fun t => c388 h t _x1 _x7 h3 h1 h2
  have h5 : p true 0 4 := Classical.byContradiction (fun t => c4 h h4 t)
  have h6 : ¬ p true 2 4 := fun t => c45 h _x23 _x22 _x29 _x38 _x40 t
  have h7 : ¬ p true 1 2 := fun t => c73 h h5 _x23 t _x29 _x38 _x40
  have h8 : ¬ p true 3 6 := fun t => c661 h h5 _x23 _x36 t _x38 _x40
  have h9 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h6)
  have h10 : ¬ p false 0 5 := fun t => c384 h t _x1 _x7 h9 h2 h1
  have h11 : p true 0 5 := Classical.byContradiction (fun t => c5 h h10 t)
  have h12 : ¬ p true 1 6 := fun t => c339 h h11 _x23 _x36 t _x29 _x38
  have h13 : p true 2 3 := Classical.byContradiction (fun t => c1587 h h7 t h6 _x35 h12 h8 _x41 h0)
  have h14 : ¬ p true 0 6 := fun t => c725 h t h5 _x40 _x38 h13 _x36
  have h15 : ¬ p true 1 5 := fun t => c85 h h5 _x23 h13 _x29 t _x40
  have h16 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h14)
  have h17 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h15)
  exact c406 h h16 _x1 h17 h3 h9 h2
theorem c5506 (_x10 : p false 1 5) (_x19 : p false 4 5) (_x14 : p false 2 5) (_x20 : p false 4 6) (_x1 : p false 0 1) (_x21 : p false 5 6) (_x36 : p true 2 6) (_x22 : p true 0 1) (_x7 : p false 1 2) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) : False := by
  have h0 : ¬ p false 0 6 := fun t => c386 h t _x1 _x7 _x14 _x19 _x20
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c6 h h0 t)
  have h2 : ¬ p false 0 4 := fun t => c388 h t _x1 _x7 _x14 _x21 _x20
  have h3 : p true 0 4 := Classical.byContradiction (fun t => c4 h h2 t)
  have h4 : ¬ p false 3 4 := fun t => c744 h _x10 _x7 _x12 t _x20 _x21
  have h5 : ¬ p false 3 6 := fun t => c750 h _x10 _x7 _x12 t _x20 _x19
  have h6 : p true 3 4 := Classical.byContradiction (fun t => c16 h h4 t)
  have h7 : ¬ p true 1 6 := fun t => c219 h h3 _x23 _x36 t _x29 h6
  have h8 : ¬ p true 2 4 := fun t => c159 h h1 _x22 _x29 h6 t _x36
  have h9 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h7)
  have h10 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h8)
  have h11 : ¬ p false 0 5 := fun t => c422 h t _x1 h9 _x20 h10 _x14
  have h12 : ¬ p false 1 3 := fun t => c790 h h9 t _x12 h10 _x19 _x21
  have h13 : ¬ p false 3 5 := fun t => c746 h h9 _x7 _x12 t _x19 _x20
  exact c2865 h h13 _x19 h5 h4 h12 h11 _x20 h0 _x14 h2 h9
theorem c5507 (_x35 : ¬ p true 2 5) (_x41 : ¬ p true 4 6) (_x1 : p false 0 1) (_x36 : p true 2 6) (_x24 : p true 0 3) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c5504 h t _x24 _x12 _x29 _x23 _x38)
  have h2 : ¬ p true 5 6 := fun t => c281 h _x23 h1 _x29 _x38 t _x36
  have h3 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h2)
  have h4 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h5 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h6 : ¬ p true 4 5 := fun t => c5505 h t _x35 _x41 _x1 _x36 h1 h4 _x29 _x23 _x38
  have h7 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h6)
  have h8 : ¬ p false 0 6 := fun t => c386 h t _x1 h4 h5 h7 h0
  have h9 : p true 0 6 := Classical.byContradiction (fun t => c6 h h8 t)
  have h10 : ¬ p false 1 5 := fun t => c5506 h t h7 h5 h0 _x1 h3 _x36 h1 h4 _x12 _x29 _x23
  have h11 : p true 1 5 := Classical.byContradiction (fun t => c10 h h10 t)
  have h12 : ¬ p true 2 3 := fun t => c291 h h9 h1 h11 _x38 t _x36
  have h13 : ¬ p true 3 6 := fun t => c293 h _x23 h1 h11 _x38 t _x36
  have h14 : ¬ p true 1 6 := fun t => c341 h _x24 _x23 _x36 t h11 _x38
  have h15 : ¬ p true 1 2 := fun t => c363 h h9 _x24 _x38 h11 t _x36
  have h16 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h13)
  have h17 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h14)
  have h18 : p true 2 4 := Classical.byContradiction (fun t => c1587 h h15 h12 t _x35 h14 h13 _x41 h2)
  have h19 : ¬ p false 3 4 := fun t => c770 h h17 h4 h5 h7 t h16
  have h20 : ¬ p true 3 4 := fun t => c65 h _x23 h1 h11 _x38 t h18
  exact c16 h h19 h20
theorem c5508 (_x41 : ¬ p true 4 6) (_x1 : p false 0 1) (_x36 : p true 2 6) (_x24 : p true 0 3) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c5504 h t _x24 _x12 _x29 _x23 _x38)
  have h1 : ¬ p true 5 6 := fun t => c281 h _x23 h0 _x29 _x38 t _x36
  have h2 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h1)
  have h3 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h5 : p true 2 5 := Classical.byContradiction (fun t => c5507 h t _x41 _x1 _x36 _x24 _x12 _x29 _x23 _x38)
  have h6 : ¬ p true 0 6 := fun t => c279 h t h0 _x29 _x38 h5 _x36
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h6)
  have h8 : ¬ p false 3 4 := fun t => c142 h h7 _x1 h3 _x12 t h4
  have h9 : ¬ p false 3 5 := fun t => c262 h h7 _x1 h3 _x12 t h2
  have h10 : p true 3 4 := Classical.byContradiction (fun t => c16 h h8 t)
  have h11 : ¬ p true 1 4 := fun t => c53 h _x23 h0 t h10 _x38 h5
  have h12 : ¬ p true 4 5 := fun t => c41 h _x23 h0 _x29 h10 t h5
  have h13 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h11)
  have h14 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h12)
  have h15 : ¬ p false 0 3 := fun t => c234 h h7 t _x12 h3 h13 h4
  have h16 : ¬ p false 3 6 := fun t => c752 h h13 h3 _x12 t h2 h14
  have h17 : ¬ p false 2 5 := fun t => c386 h h7 _x1 h3 t h14 h4
  have h18 : ¬ p false 2 4 := fun t => c382 h h7 _x1 h3 t h14 h2
  have h19 : p false 2 6 := Classical.byContradiction (fun t => c2661 h t h13 h2 h8 h17 h16 h9 h7 h14 h18 h15)
  have h20 : p true 3 6 := Classical.byContradiction (fun t => c18 h h16 t)
  have h21 : ¬ p false 0 5 := fun t => c390 h t _x1 h3 h19 h4 h14
  have h22 : ¬ p true 0 5 := fun t => c283 h t h0 _x29 h20 _x36 h5
  exact c5 h h21 h22
theorem c5509 (_x1 : p false 0 1) (_x36 : p true 2 6) (_x24 : p true 0 3) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c5504 h t _x24 _x12 _x29 _x23 _x38)
  have h1 : ¬ p true 5 6 := fun t => c281 h _x23 h0 _x29 _x38 t _x36
  have h2 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h1)
  have h3 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c5508 h t _x1 _x36 _x24 _x12 _x29 _x23 _x38)
  have h5 : ¬ p true 4 5 := fun t => c665 h _x24 _x23 _x36 h4 t _x38
  have h6 : ¬ p true 3 4 := fun t => c161 h _x23 h0 _x29 t h4 _x36
  have h7 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h5)
  have h8 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h6)
  have h9 : ¬ p true 0 5 := fun t => c5405 h t h4 _x36 h2 h7 _x12 _x29 _x23 _x38
  have h10 : ¬ p false 0 5 := fun t => c22 h t _x1 h3 _x12 h8 h7
  exact c5 h h10 h9
theorem c5510 (_x41 : p true 4 6) (_x36 : p true 2 6) (_x24 : p true 0 3) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p false 0 1 := fun t => c5509 h t _x36 _x24 _x12 _x29 _x23 _x38
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c5504 h t _x24 _x12 _x29 _x23 _x38)
  have h2 : ¬ p true 5 6 := fun t => c281 h _x23 h1 _x29 _x38 t _x36
  have h3 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h2)
  have h4 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h5 : ¬ p true 4 5 := fun t => c665 h _x24 _x23 _x36 _x41 t _x38
  have h6 : ¬ p true 3 4 := fun t => c161 h _x23 h1 _x29 t _x41 _x36
  have h7 : ¬ p true 1 4 := fun t => c225 h _x24 _x23 _x36 _x41 t _x29
  have h8 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h5)
  have h9 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h6)
  have h10 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h7)
  have h11 : ¬ p true 0 5 := fun t => c5405 h t _x41 _x36 h3 h8 _x12 _x29 _x23 _x38
  have h12 : ¬ p false 1 6 := fun t => c742 h t h4 _x12 h9 h8 h3
  have h13 : ¬ p false 3 6 := fun t => c752 h h10 h4 _x12 t h3 h8
  have h14 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h11)
  have h15 : p true 1 6 := Classical.byContradiction (fun t => c11 h h12 t)
  have h16 : ¬ p false 0 3 := fun t => c114 h h14 t _x12 h4 h10 h8
  have h17 : ¬ p true 1 5 := fun t => c341 h _x24 _x23 _x36 h15 t _x38
  have h18 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h17)
  have h19 : ¬ p false 4 6 := fun t => c744 h h18 h4 _x12 h9 t h3
  have h20 : ¬ p false 2 6 := fun t => c836 h h18 h10 h9 _x12 t h3
  have h21 : ¬ p false 0 4 := fun t => c140 h h14 t h9 _x12 h4 h18
  have h22 : ¬ p false 0 2 := fun t => c86 h h14 t _x12 h9 h10 h18
  exact c1136 h h0 h22 h16 h21 h12 h20 h13 h19
theorem c5511 (_x16 : p false 3 4) (_x19 : p false 4 5) (_x20 : p false 4 6) (_x21 : p false 5 6) (_x36 : p true 2 6) (_x24 : p true 0 3) (_x7 : p false 1 2) (_x12 : p false 2 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p false 1 6 := fun t => c742 h t _x7 _x12 _x16 _x19 _x21
  have h1 : ¬ p false 1 5 := fun t => c744 h t _x7 _x12 _x16 _x20 _x21
  have h2 : p true 1 6 := Classical.byContradiction (fun t => c11 h h0 t)
  have h3 : p true 1 5 := Classical.byContradiction (fun t => c10 h h1 t)
  exact c341 h _x24 _x23 _x36 h2 h3 _x38
theorem c5512 (_x5 : p false 0 5) (_x35 : ¬ p true 2 5) (_x34 : ¬ p true 2 4) (_x32 : ¬ p true 1 6) (_x39 : ¬ p true 3 6) (_x31 : p true 1 5) (_x37 : p true 3 4) (_x19 : p false 4 5) (_x41 : ¬ p true 4 6) (_x42 : ¬ p true 5 6) (_x36 : p true 2 6) (_x22 : p true 0 1) (_x7 : p false 1 2) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x38 : p true 3 5) : False := by
  have h0 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h2 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h5 : ¬ p false 0 6 := fun t => c738 h t _x5 _x19 h1 _x12 h3
  have h6 : ¬ p false 0 4 := fun t => c486 h _x5 t h4 h2 _x7 h0
  have h7 : p true 0 6 := Classical.byContradiction (fun t => c6 h h5 t)
  have h8 : p true 0 4 := Classical.byContradiction (fun t => c4 h h6 t)
  have h9 : ¬ p true 1 2 := fun t => c259 h h7 h8 _x37 _x29 t _x36
  have h10 : ¬ p true 2 3 := fun t => c291 h h7 _x22 _x31 _x38 t _x36
  exact c1587 h h9 h10 _x34 _x35 _x32 _x39 _x41 _x42
theorem c5513 (_x31 : p true 1 5) (_x19 : p false 4 5) (_x36 : p true 2 6) (_x24 : p true 0 3) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c5504 h t _x24 _x12 _x29 _x23 _x38)
  have h2 : ¬ p true 5 6 := fun t => c281 h _x23 h1 _x29 _x38 t _x36
  have h3 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h2)
  have h4 : ¬ p true 4 6 := fun t => c5510 h t _x36 _x24 _x12 _x29 _x23 _x38
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h4)
  have h6 : ¬ p false 3 4 := fun t => c5511 h t _x19 h5 h3 _x36 _x24 h0 _x12 _x23 _x38
  have h7 : p true 3 4 := Classical.byContradiction (fun t => c16 h h6 t)
  have h8 : ¬ p true 3 6 := fun t => c293 h _x23 h1 _x31 _x38 t _x36
  have h9 : ¬ p true 1 6 := fun t => c341 h _x24 _x23 _x36 t _x31 _x38
  have h10 : ¬ p true 2 4 := fun t => c65 h _x23 h1 _x31 _x38 h7 t
  have h11 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h8)
  have h12 : ¬ p false 1 4 := fun t => c752 h t h0 _x12 h11 h3 _x19
  have h13 : p true 1 4 := Classical.byContradiction (fun t => c9 h h12 t)
  have h14 : ¬ p true 2 5 := fun t => c101 h _x24 _x23 t _x31 h13 h7
  have h15 : ¬ p false 0 5 := fun t => c5512 h t h14 h10 h9 h8 _x31 h7 _x19 h4 h2 _x36 h1 h0 _x12 _x29 _x38
  have h16 : p true 0 5 := Classical.byContradiction (fun t => c5 h h15 t)
  have h17 : ¬ p true 1 2 := fun t => c75 h h16 _x23 t h13 h7 _x38
  have h18 : ¬ p true 2 3 := fun t => c87 h h16 _x23 t h7 h13 _x31
  exact c1587 h h17 h18 h10 h14 h9 h8 h4 h2
theorem c5514 (_x4 : ¬ p false 0 4) (_x8 : ¬ p false 1 3) (_x5 : ¬ p false 0 5) (_x17 : ¬ p false 3 5) (_x9 : p false 1 4) (_x18 : ¬ p false 3 6) (_x16 : ¬ p false 3 4) (_x19 : p false 4 5) (_x1 : ¬ p false 0 1) (_x21 : p false 5 6) (_x7 : p false 1 2) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c968 h _x1 _x4 _x5 t _x8 _x16 _x17 _x18)
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c983 h _x1 t _x4 _x5 _x8 _x16 _x17 _x18)
  exact c430 h h0 h1 _x7 _x9 _x19 _x21
theorem c5515 (_x5 : ¬ p false 0 5) (_x9 : p false 1 4) (_x10 : p false 1 5) (_x16 : ¬ p false 3 4) (_x19 : p false 4 5) (_x20 : p false 4 6) (_x1 : ¬ p false 0 1) (_x21 : p false 5 6) (_x36 : p true 2 6) (_x22 : p true 0 1) (_x7 : p false 1 2) (_x12 : p false 2 3) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 3 5 := fun t => c748 h _x9 _x7 _x12 t _x21 _x20
  have h1 : ¬ p false 3 6 := fun t => c750 h _x10 _x7 _x12 t _x20 _x19
  have h2 : p true 3 6 := Classical.byContradiction (fun t => c18 h h1 t)
  have h3 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h4 : ¬ p true 2 5 := fun t => c283 h h3 _x22 _x29 h2 _x36 t
  have h5 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h4)
  have h6 : ¬ p false 1 3 := fun t => c796 h _x9 t _x12 h5 _x21 _x20
  have h7 : p false 0 4 := Classical.byContradiction (fun t => c5514 h t h6 _x5 h0 _x9 h1 _x16 _x19 _x1 _x21 _x7)
  have h8 : ¬ p false 0 6 := fun t => c466 h t h7 _x9 _x7 h5 _x21
  have h9 : ¬ p false 0 2 := fun t => c436 h h7 t _x7 _x10 _x21 _x20
  exact c973 h _x1 h9 _x5 h8 h6 _x16 h0 h1
theorem c5516 (_x4 : p false 0 4) (_x2 : ¬ p false 0 2) (_x11 : p false 1 6) (_x3 : ¬ p false 0 3) (_x5 : p false 0 5) (_x17 : ¬ p false 3 5) (_x9 : p false 1 4) (_x18 : ¬ p false 3 6) (_x16 : ¬ p false 3 4) (_x20 : p false 4 6) (_x21 : p false 5 6) (_x7 : p false 1 2) : False := by
  have h0 : ¬ p false 2 4 := fun t => c476 h _x5 _x4 t _x7 _x11 _x21
  have h1 : ¬ p false 2 5 := fun t => c486 h _x5 _x4 _x20 _x11 _x7 t
  have h2 : ¬ p false 2 6 := fun t => c468 h _x5 _x4 _x9 _x7 t _x21
  exact c1418 h _x2 h0 h1 h2 _x3 _x16 _x17 _x18
theorem c5517 (_x11 : p false 1 6) (_x9 : p false 1 4) (_x10 : p false 1 5) (_x16 : ¬ p false 3 4) (_x19 : p false 4 5) (_x20 : p false 4 6) (_x1 : ¬ p false 0 1) (_x21 : p false 5 6) (_x36 : p true 2 6) (_x22 : p true 0 1) (_x7 : p false 1 2) (_x12 : p false 2 3) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 5 := Classical.byContradiction (fun t => c5515 h t _x9 _x10 _x16 _x19 _x20 _x1 _x21 _x36 _x22 _x7 _x12 _x29)
  have h1 : ¬ p false 0 3 := fun t => c114 h h0 t _x12 _x7 _x9 _x19
  have h2 : ¬ p false 3 5 := fun t => c748 h _x9 _x7 _x12 t _x21 _x20
  have h3 : ¬ p false 3 6 := fun t => c750 h _x10 _x7 _x12 t _x20 _x19
  have h4 : p true 3 6 := Classical.byContradiction (fun t => c18 h h3 t)
  have h5 : ¬ p false 0 2 := fun t => c438 h h0 t _x7 _x11 _x20 _x19
  have h6 : ¬ p false 0 4 := fun t => c5516 h t h5 _x11 h1 h0 h2 _x9 h3 _x16 _x20 _x21 _x7
  have h7 : p true 0 4 := Classical.byContradiction (fun t => c4 h h6 t)
  have h8 : ¬ p true 2 4 := fun t => c163 h h7 _x22 _x29 h4 _x36 t
  have h9 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h8)
  have h10 : ¬ p false 1 3 := fun t => c792 h _x10 t _x12 h9 _x20 _x21
  have h11 : ¬ p false 0 6 := fun t => c490 h t h0 _x10 _x7 h9 _x20
  exact c978 h _x1 h5 h6 h11 h10 _x16 h2 h3
theorem c5518 (_x19 : p false 4 5) (_x36 : p true 2 6) (_x24 : p true 0 3) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 4 6 := fun t => c5510 h t _x36 _x24 _x12 _x29 _x23 _x38
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h0)
  have h2 : ¬ p false 0 1 := fun t => c5509 h t _x36 _x24 _x12 _x29 _x23 _x38
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c5504 h t _x24 _x12 _x29 _x23 _x38)
  have h4 : ¬ p true 5 6 := fun t => c281 h _x23 h3 _x29 _x38 t _x36
  have h5 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h4)
  have h6 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h7 : ¬ p false 3 4 := fun t => c5511 h t _x19 h1 h5 _x36 _x24 h6 _x12 _x23 _x38
  have h8 : p true 3 4 := Classical.byContradiction (fun t => c16 h h7 t)
  have h9 : ¬ p true 1 5 := fun t => c5513 h t _x19 _x36 _x24 _x12 _x29 _x23 _x38
  have h10 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h9)
  have h11 : ¬ p false 3 6 := fun t => c750 h h10 h6 _x12 t h1 _x19
  have h12 : p true 3 6 := Classical.byContradiction (fun t => c18 h h11 t)
  have h13 : ¬ p true 1 4 := fun t => c173 h _x23 h3 t h8 h12 _x36
  have h14 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h13)
  have h15 : ¬ p false 1 6 := fun t => c5517 h t h14 h10 h7 _x19 h1 h2 h5 _x36 h3 h6 _x12 _x29
  have h16 : p true 1 6 := Classical.byContradiction (fun t => c11 h h15 t)
  have h17 : ¬ p true 0 5 := fun t => c339 h t _x23 _x36 h16 _x29 _x38
  have h18 : ¬ p true 0 4 := fun t => c219 h t _x23 _x36 h16 _x29 h8
  have h19 : ¬ p true 2 5 := fun t => c301 h _x24 h3 h16 _x36 t _x38
  have h20 : ¬ p true 2 4 := fun t => c181 h _x24 h3 h16 _x36 t h8
  exact c1805 h h18 h13 h20 h0 h17 h9 h19 h4
theorem c5519 (_x39 : p true 3 6) (_x40 : p true 4 5) (_x41 : ¬ p true 4 6) (_x36 : p true 2 6) (_x22 : p true 0 1) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 2 4 := fun t => c45 h _x23 _x22 _x29 _x38 _x40 t
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h0)
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h3 : ¬ p true 5 6 := fun t => c281 h _x23 _x22 _x29 _x38 t _x36
  have h4 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h3)
  have h5 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h6 : ¬ p true 0 4 := fun t => c661 h t _x23 _x36 _x39 _x38 _x40
  have h7 : ¬ p true 1 5 := fun t => c293 h _x23 _x22 t _x38 _x39 _x36
  have h8 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h6)
  have h9 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h7)
  have h10 : ¬ p false 0 6 := fun t => c474 h t h8 h1 h5 h9 h4
  have h11 : ¬ p false 3 4 := fun t => c744 h h9 h5 _x12 t h2 h4
  have h12 : p true 0 6 := Classical.byContradiction (fun t => c6 h h10 t)
  have h13 : p true 3 4 := Classical.byContradiction (fun t => c16 h h11 t)
  have h14 : ¬ p true 2 5 := fun t => c279 h h12 _x22 _x29 _x38 t _x36
  have h15 : ¬ p true 1 4 := fun t => c519 h h12 _x22 t _x40 _x38 _x39
  have h16 : ¬ p true 0 5 := fun t => c659 h t _x23 _x36 _x39 h13 _x40
  exact c1805 h h6 h15 h0 _x41 h16 h7 h14 h3
theorem c5520 (_x37 : p true 3 4) (_x32 : ¬ p true 1 6) (_x31 : p true 1 5) (_x30 : ¬ p true 1 4) (_x39 : ¬ p true 3 6) (_x40 : p true 4 5) (_x41 : ¬ p true 4 6) (_x42 : ¬ p true 5 6) (_x22 : p true 0 1) (_x24 : p true 0 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 2 4 := fun t => c45 h _x23 _x22 _x29 _x38 _x40 t
  have h1 : ¬ p true 2 5 := fun t => c41 h _x23 _x22 _x29 _x37 _x40 t
  have h2 : ¬ p true 1 2 := fun t => c5268 h _x40 _x42 _x41 _x22 _x24 h0 _x37 _x30 t _x29 _x23 _x38
  have h3 : ¬ p true 2 3 := fun t => c69 h _x23 _x22 _x31 _x40 _x37 t
  exact c1587 h h2 h3 h0 h1 _x32 _x39 _x41 _x42
theorem c5521 (_x30 : ¬ p true 1 4) (_x36 : p true 2 6) (_x24 : p true 0 3) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c5504 h t _x24 _x12 _x29 _x23 _x38)
  have h1 : ¬ p true 4 6 := fun t => c5510 h t _x36 _x24 _x12 _x29 _x23 _x38
  have h2 : ¬ p false 4 5 := fun t => c5518 h t _x36 _x24 _x12 _x29 _x23 _x38
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c19 h h2 t)
  have h4 : ¬ p true 3 6 := fun t => c5519 h t h3 h1 _x36 h0 _x12 _x29 _x23 _x38
  have h5 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h4)
  have h6 : ¬ p true 2 4 := fun t => c45 h _x23 h0 _x29 _x38 h3 t
  have h7 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h6)
  have h8 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h1)
  have h9 : ¬ p true 5 6 := fun t => c281 h _x23 h0 _x29 _x38 t _x36
  have h10 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h9)
  have h11 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h12 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h13 : ¬ p false 3 5 := fun t => c748 h h12 h11 _x12 t h10 h8
  have h14 : ¬ p false 1 5 := fun t => c828 h t h12 h7 _x12 h5 h10
  have h15 : p true 1 5 := Classical.byContradiction (fun t => c10 h h14 t)
  have h16 : ¬ p true 1 6 := fun t => c341 h _x24 _x23 _x36 t h15 _x38
  have h17 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h16)
  have h18 : ¬ p true 3 4 := fun t => c5520 h t h16 h15 _x30 h4 h3 h1 h9 h0 _x24 _x29 _x23 _x38
  have h19 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h18)
  have h20 : ¬ p false 2 5 := fun t => c834 h h17 h12 h19 _x12 t h10
  have h21 : p true 2 5 := Classical.byContradiction (fun t => c14 h h20 t)
  have h22 : ¬ p true 0 6 := fun t => c279 h t h0 _x29 _x38 h21 _x36
  have h23 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h22)
  have h24 : ¬ p false 0 4 := fun t => c260 h h23 t h19 _x12 h11 h17
  have h25 : ¬ p false 0 3 := fun t => c244 h h23 t h19 h7 h11 h17
  have h26 : ¬ p false 0 2 := fun t => c194 h h23 t h11 h12 h19 h5
  exact c2466 h h24 h2 h14 h20 h25 h26 h8 h13 _x12 h11 h19
theorem c5522 (_x36 : p true 2 6) (_x24 : p true 0 3) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c5504 h t _x24 _x12 _x29 _x23 _x38)
  have h1 : ¬ p true 5 6 := fun t => c281 h _x23 h0 _x29 _x38 t _x36
  have h2 : ¬ p true 4 6 := fun t => c5510 h t _x36 _x24 _x12 _x29 _x23 _x38
  have h3 : ¬ p false 4 5 := fun t => c5518 h t _x36 _x24 _x12 _x29 _x23 _x38
  have h4 : p true 4 5 := Classical.byContradiction (fun t => c19 h h3 t)
  have h5 : ¬ p true 2 4 := fun t => c45 h _x23 h0 _x29 _x38 h4 t
  have h6 : ¬ p true 3 6 := fun t => c5519 h t h4 h2 _x36 h0 _x12 _x29 _x23 _x38
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c5521 h t _x36 _x24 _x12 _x29 _x23 _x38)
  have h8 : ¬ p true 1 2 := fun t => c77 h _x24 _x23 t h7 h4 _x38
  have h9 : ¬ p true 2 3 := fun t => c57 h _x23 h0 h7 h4 _x38 t
  have h10 : ¬ p true 2 5 := fun t => c105 h _x24 _x23 t h4 h7 _x29
  have h11 : p true 0 6 := Classical.byContradiction (fun t => c1588 h h8 h9 h5 h10 t h6 h2 h1)
  have h12 : p true 1 6 := Classical.byContradiction (fun t => c1587 h h8 h9 h5 h10 t h6 h2 h1)
  exact c575 h h11 _x24 _x38 h4 h7 h12
theorem c5523 (_x39 : ¬ p true 3 6) (_x41 : ¬ p true 4 6) (_x35 : ¬ p true 2 5) (_x33 : ¬ p true 2 3) (_x28 : ¬ p true 1 2) (_x30 : p true 1 4) (_x42 : ¬ p true 5 6) (_x34 : ¬ p true 2 4) (_x40 : p true 4 5) (_x24 : p true 0 3) (_x38 : p true 3 5) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c1588 h _x28 _x33 _x34 _x35 t _x39 _x41 _x42)
  have h1 : p true 1 6 := Classical.byContradiction (fun t => c1587 h _x28 _x33 _x34 _x35 t _x39 _x41 _x42)
  exact c575 h h0 _x24 _x38 _x40 _x30 h1
theorem c5524 (_x41 : ¬ p true 4 6) (_x35 : ¬ p true 2 5) (_x33 : ¬ p true 2 3) (_x28 : ¬ p true 1 2) (_x30 : p true 1 4) (_x42 : ¬ p true 5 6) (_x34 : ¬ p true 2 4) (_x40 : p true 4 5) (_x15 : p false 2 6) (_x22 : p true 0 1) (_x24 : p true 0 3) (_x7 : p false 1 2) (_x12 : p false 2 3) (_x38 : p true 3 5) : False := by
  have h0 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h4 : p true 3 6 := Classical.byContradiction (fun t => c5523 h t _x41 _x35 _x33 _x28 _x30 _x42 _x34 _x40 _x24 _x38)
  have h5 : ¬ p true 0 6 := fun t => c519 h t _x22 _x30 _x40 _x38 h4
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h5)
  have h7 : p true 1 6 := Classical.byContradiction (fun t => c1589 h _x28 _x33 _x34 _x35 h5 t _x41 _x42)
  have h8 : ¬ p true 0 5 := fun t => c579 h t _x24 h4 h7 _x30 _x40
  have h9 : ¬ p true 0 4 := fun t => c541 h t _x22 h7 h4 _x38 _x40
  have h10 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h8)
  have h11 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h9)
  have h12 : ¬ p false 0 3 := fun t => c672 h h10 t _x12 h2 h3 h1
  have h13 : ¬ p false 0 1 := fun t => c384 h h10 t _x7 h2 h3 h1
  have h14 : ¬ p false 1 5 := fun t => c490 h h6 h10 t _x7 h2 h3
  have h15 : ¬ p false 3 5 := fun t => c726 h h10 h11 h3 _x15 _x12 t
  have h16 : ¬ p false 1 4 := fun t => c494 h h6 h10 h0 _x7 t h3
  have h17 : ¬ p false 3 4 := fun t => c730 h h6 h10 h0 _x12 t h3
  have h18 : ¬ p false 3 6 := fun t => c708 h h10 h11 h2 _x12 t h1
  have h19 : ¬ p false 1 6 := fun t => c476 h h10 h11 h2 _x7 t h1
  exact c1218 h h13 h16 h14 h19 h12 h17 h15 h18
theorem c5525 (_x30 : p true 1 4) (_x42 : ¬ p true 5 6) (_x19 : ¬ p false 4 5) (_x24 : p true 0 3) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c5504 h t _x24 _x12 _x29 _x23 _x38)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h3 : ¬ p true 2 4 := fun t => c45 h _x23 h1 _x29 _x38 h2 t
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h3)
  have h5 : ¬ p true 2 6 := fun t => c5522 h t _x24 _x12 _x29 _x23 _x38
  have h6 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h5)
  have h7 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h8 : ¬ p true 1 2 := fun t => c77 h _x24 _x23 t _x30 h2 _x38
  have h9 : ¬ p true 2 3 := fun t => c57 h _x23 h1 _x30 h2 _x38 t
  have h10 : ¬ p true 2 5 := fun t => c105 h _x24 _x23 t h2 _x30 _x29
  have h11 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h10)
  have h12 : p true 4 6 := Classical.byContradiction (fun t => c5524 h t h10 h9 h8 _x30 _x42 h3 h2 h6 h1 _x24 h7 _x12 _x38)
  have h13 : ¬ p true 0 6 := fun t => c507 h t h1 _x29 _x38 h2 h12
  have h14 : ¬ p true 1 6 := fun t => c545 h _x24 h1 t h12 h2 _x38
  have h15 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h13)
  have h16 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h14)
  have h17 : p true 3 6 := Classical.byContradiction (fun t => c1590 h h8 h9 h3 h10 h13 h14 t _x42)
  have h18 : ¬ p true 0 5 := fun t => c511 h t h1 _x29 h17 h12 h2
  have h19 : ¬ p true 1 5 := fun t => c533 h _x24 h1 t h2 h12 h17
  have h20 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h18)
  have h21 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h19)
  have h22 : ¬ p false 0 3 := fun t => c356 h h20 t _x12 h7 h16 h0
  have h23 : ¬ p false 0 4 := fun t => c480 h h20 t h4 h6 h16 h21
  have h24 : ¬ p false 3 5 := fun t => c380 h h15 h20 t _x12 h7 h16
  have h25 : ¬ p false 1 4 := fun t => c496 h h15 h20 h11 h4 t h16
  have h26 : ¬ p false 1 3 := fun t => c376 h h15 h20 h11 _x12 t h16
  have h27 : ¬ p false 4 6 := fun t => c490 h h15 h20 h21 h7 h4 t
  have h28 : ¬ p false 3 6 := fun t => c370 h h15 h20 h21 h7 _x12 t
  exact c1624 h h22 h26 h24 h28 h23 h25 _x19 h27
theorem c5526 (_x39 : p true 3 6) (_x11 : p false 1 6) (_x6 : p false 0 6) (_x41 : p true 4 6) (_x9 : p false 1 4) (_x13 : p false 2 4) (_x40 : p true 4 5) (_x22 : p true 0 1) (_x24 : p true 0 3) (_x29 : p true 1 3) (_x23 : p true 0 2) : False := by
  have h0 : ¬ p true 0 5 := fun t => c511 h t _x22 _x29 _x39 _x41 _x40
  have h1 : ¬ p true 2 5 := fun t => c653 h _x24 _x23 t _x40 _x41 _x39
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h0)
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h1)
  exact c496 h _x6 h2 h3 _x13 _x9 _x11
theorem c5527 (_x41 : p true 4 6) (_x42 : ¬ p true 5 6) (_x19 : ¬ p false 4 5) (_x24 : p true 0 3) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 1 4 := fun t => c5525 h t _x42 _x19 _x24 _x12 _x29 _x23 _x38
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h0)
  have h2 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c5504 h t _x24 _x12 _x29 _x23 _x38)
  have h4 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h5 : ¬ p true 2 4 := fun t => c45 h _x23 h3 _x29 _x38 h4 t
  have h6 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h5)
  have h7 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h8 : ¬ p true 0 6 := fun t => c507 h t h3 _x29 _x38 h4 _x41
  have h9 : ¬ p true 1 6 := fun t => c545 h _x24 h3 t _x41 h4 _x38
  have h10 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h8)
  have h11 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h9)
  have h12 : ¬ p false 3 5 := fun t => c826 h h11 h1 h6 _x12 t h2
  have h13 : ¬ p false 0 3 := fun t => c238 h h10 t _x12 h6 h1 h11
  have h14 : ¬ p true 3 6 := fun t => c5526 h t h11 h10 _x41 h1 h6 h4 h3 _x24 _x29 _x23
  have h15 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h14)
  have h16 : ¬ p false 0 4 := fun t => c250 h h10 t h1 h7 _x12 h15
  have h17 : ¬ p false 1 5 := fun t => c828 h t h1 h6 _x12 h15 h2
  have h18 : ¬ p false 0 1 := fun t => c166 h h10 t h1 h6 _x12 h15
  have h19 : p true 0 4 := Classical.byContradiction (fun t => c4 h h16 t)
  have h20 : p true 1 5 := Classical.byContradiction (fun t => c10 h h17 t)
  have h21 : ¬ p true 2 3 := fun t => c85 h h19 _x23 t _x29 h20 h4
  have h22 : ¬ p true 1 2 := fun t => c73 h h19 _x23 t _x29 _x38 h4
  have h23 : p true 2 5 := Classical.byContradiction (fun t => c1590 h h22 h21 h5 t h8 h9 h14 _x42)
  have h24 : ¬ p true 3 4 := fun t => c99 h h19 _x23 h23 h20 _x29 t
  have h25 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h24)
  have h26 : ¬ p false 2 5 := fun t => c834 h h11 h1 h25 _x12 t h2
  have h27 : ¬ p false 0 2 := fun t => c194 h h10 t h7 h1 h25 h15
  exact c1086 h h18 h27 h13 h16 h17 h26 h12 _x19
theorem c5528 (_x6 : p false 0 6) (_x14 : ¬ p false 2 5) (_x16 : p false 3 4) (_x10 : ¬ p false 1 5) (_x18 : p false 3 6) (_x17 : ¬ p false 3 5) (_x20 : p false 4 6) (_x9 : p false 1 4) (_x19 : ¬ p false 4 5) (_x7 : p false 1 2) (_x12 : p false 2 3) : False := by
  have h0 : ¬ p false 0 3 := fun t => c234 h _x6 t _x12 _x7 _x9 _x20
  have h1 : ¬ p false 0 4 := fun t => c250 h _x6 t _x9 _x7 _x12 _x18
  have h2 : ¬ p false 0 2 := fun t => c194 h _x6 t _x7 _x9 _x16 _x18
  exact c2466 h h1 _x19 _x10 _x14 h0 h2 _x20 _x17 _x12 _x7 _x16
theorem c5529 (_x3 : ¬ p false 0 3) (_x4 : ¬ p false 0 4) (_x14 : ¬ p false 2 5) (_x16 : p false 3 4) (_x10 : ¬ p false 1 5) (_x18 : p false 3 6) (_x17 : ¬ p false 3 5) (_x20 : p false 4 6) (_x9 : p false 1 4) (_x19 : ¬ p false 4 5) (_x7 : p false 1 2) (_x12 : p false 2 3) : False := by
  have h0 : ¬ p false 0 6 := fun t => c5528 h t _x14 _x16 _x10 _x18 _x17 _x20 _x9 _x19 _x7 _x12
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c1071 h t _x3 _x4 h0 _x10 _x14 _x17 _x19)
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2466 h _x4 _x19 _x10 _x14 _x3 t _x20 _x17 _x12 _x7 _x16)
  exact c176 h h2 h1 _x9 _x20 _x18 _x12
theorem c5530 (_x4 : ¬ p false 0 4) (_x11 : p false 1 6) (_x14 : ¬ p false 2 5) (_x16 : p false 3 4) (_x10 : ¬ p false 1 5) (_x18 : p false 3 6) (_x17 : ¬ p false 3 5) (_x20 : p false 4 6) (_x9 : p false 1 4) (_x19 : ¬ p false 4 5) (_x15 : p false 2 6) (_x7 : p false 1 2) (_x12 : p false 2 3) : False := by
  have h0 : ¬ p false 0 6 := fun t => c5528 h t _x14 _x16 _x10 _x18 _x17 _x20 _x9 _x19 _x7 _x12
  have h1 : p false 0 3 := Classical.byContradiction (fun t => c5529 h t _x4 _x14 _x16 _x10 _x18 _x17 _x20 _x9 _x19 _x7 _x12)
  have h2 : ¬ p false 0 2 := fun t => c220 h h1 t _x15 _x11 _x9 _x16
  have h3 : ¬ p false 0 1 := fun t => c152 h h1 t _x7 _x15 _x20 _x16
  exact c1076 h h3 h2 _x4 h0 _x10 _x14 _x17 _x19
theorem c5531 (_x11 : p false 1 6) (_x14 : ¬ p false 2 5) (_x16 : p false 3 4) (_x10 : ¬ p false 1 5) (_x18 : p false 3 6) (_x17 : ¬ p false 3 5) (_x20 : p false 4 6) (_x9 : p false 1 4) (_x19 : ¬ p false 4 5) (_x15 : p false 2 6) (_x7 : p false 1 2) (_x12 : p false 2 3) : False := by
  have h0 : ¬ p false 0 6 := fun t => c5528 h t _x14 _x16 _x10 _x18 _x17 _x20 _x9 _x19 _x7 _x12
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c5530 h t _x11 _x14 _x16 _x10 _x18 _x17 _x20 _x9 _x19 _x15 _x7 _x12)
  have h2 : ¬ p false 0 1 := fun t => c144 h h1 t _x7 _x12 _x18 _x20
  have h3 : ¬ p false 0 3 := fun t => c248 h h1 t _x18 _x15 _x7 _x9
  have h4 : ¬ p false 0 2 := fun t => c198 h h1 t _x7 _x11 _x18 _x16
  exact c1081 h h2 h4 h3 h0 _x10 _x14 _x17 _x19
theorem c5532 (_x35 : p true 2 5) (_x18 : p false 3 6) (_x42 : ¬ p true 5 6) (_x19 : ¬ p false 4 5) (_x24 : p true 0 3) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 1 4 := fun t => c5525 h t _x42 _x19 _x24 _x12 _x29 _x23 _x38
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h0)
  have h2 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c5504 h t _x24 _x12 _x29 _x23 _x38)
  have h4 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h5 : ¬ p true 2 4 := fun t => c45 h _x23 h3 _x29 _x38 h4 t
  have h6 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h5)
  have h7 : ¬ p false 1 5 := fun t => c828 h t h1 h6 _x12 _x18 h2
  have h8 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h9 : ¬ p true 4 6 := fun t => c5527 h t _x42 _x19 _x24 _x12 _x29 _x23 _x38
  have h10 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h9)
  have h11 : ¬ p false 3 5 := fun t => c748 h h1 h8 _x12 t h2 h10
  have h12 : ¬ p true 2 6 := fun t => c5522 h t _x24 _x12 _x29 _x23 _x38
  have h13 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h12)
  have h14 : ¬ p true 3 4 := fun t => c41 h _x23 h3 _x29 t h4 _x35
  have h15 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h14)
  have h16 : ¬ p false 2 5 := fun t => c774 h h1 h8 t h2 _x18 h15
  have h17 : ¬ p false 0 6 := fun t => c5528 h t h16 h15 h7 _x18 h11 h10 h1 _x19 h8 _x12
  have h18 : p true 0 6 := Classical.byContradiction (fun t => c6 h h17 t)
  have h19 : ¬ p false 1 6 := fun t => c5531 h t h16 h15 h7 _x18 h11 h10 h1 _x19 h13 h8 _x12
  have h20 : ¬ p true 1 6 := fun t => c335 h h18 _x23 _x35 _x38 _x29 t
  exact c11 h h19 h20
theorem c5533 (_x39 : ¬ p true 3 6) (_x42 : ¬ p true 5 6) (_x19 : ¬ p false 4 5) (_x24 : p true 0 3) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 4 6 := fun t => c5527 h t _x42 _x19 _x24 _x12 _x29 _x23 _x38
  have h1 : ¬ p true 1 4 := fun t => c5525 h t _x42 _x19 _x24 _x12 _x29 _x23 _x38
  have h2 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h1)
  have h3 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c5504 h t _x24 _x12 _x29 _x23 _x38)
  have h5 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h6 : ¬ p true 2 4 := fun t => c45 h _x23 h4 _x29 _x38 h5 t
  have h7 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h6)
  have h8 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h9 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h10 : ¬ p false 1 5 := fun t => c828 h t h2 h7 _x12 h9 h3
  have h11 : p true 1 5 := Classical.byContradiction (fun t => c10 h h10 t)
  have h12 : ¬ p true 2 5 := fun t => c5532 h t h9 _x42 _x19 _x24 _x12 _x29 _x23 _x38
  have h13 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h12)
  have h14 : ¬ p false 3 4 := fun t => c774 h h2 h8 h13 h3 h9 t
  have h15 : p true 3 4 := Classical.byContradiction (fun t => c16 h h14 t)
  have h16 : ¬ p true 1 2 := fun t => c5268 h h5 _x42 h0 h4 _x24 h6 h15 h1 t _x29 _x23 _x38
  have h17 : ¬ p true 2 3 := fun t => c69 h _x23 h4 h11 h5 h15 t
  have h18 : p true 1 6 := Classical.byContradiction (fun t => c5520 h h15 t h11 h1 _x39 h5 h0 _x42 h4 _x24 _x29 _x23 _x38)
  have h19 : p true 0 6 := Classical.byContradiction (fun t => c1588 h h16 h17 h6 h12 t _x39 h0 _x42)
  exact c567 h h19 _x24 h15 h5 h11 h18
theorem c5535 (_x37 : p true 3 4) (_x31 : p true 1 5) (_x14 : p false 2 5) (_x39 : p true 3 6) (_x41 : ¬ p true 4 6) (_x30 : ¬ p true 1 4) (_x42 : ¬ p true 5 6) (_x40 : p true 4 5) (_x22 : p true 0 1) (_x24 : p true 0 3) (_x7 : p false 1 2) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h2 : ¬ p true 2 4 := fun t => c45 h _x23 _x22 _x29 _x38 _x40 t
  have h3 : ¬ p true 2 5 := fun t => c41 h _x23 _x22 _x29 _x37 _x40 t
  have h4 : ¬ p true 0 6 := fun t => c531 h t _x22 _x31 _x40 _x37 _x39
  have h5 : ¬ p true 1 2 := fun t => c5268 h _x40 _x42 _x41 _x22 _x24 h2 _x37 _x30 t _x29 _x23 _x38
  have h6 : ¬ p true 2 3 := fun t => c69 h _x23 _x22 _x31 _x40 _x37 t
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h4)
  have h8 : p true 1 6 := Classical.byContradiction (fun t => c1589 h h5 h6 h2 h3 h4 t _x41 _x42)
  have h9 : ¬ p false 0 5 := fun t => c494 h h7 t _x14 _x7 h1 h0
  have h10 : ¬ p true 0 5 := fun t => c539 h t _x22 h8 _x39 _x37 _x40
  exact c5 h h9 h10
theorem c5536 (_x31 : p true 1 5) (_x14 : p false 2 5) (_x39 : p true 3 6) (_x41 : ¬ p true 4 6) (_x30 : ¬ p true 1 4) (_x42 : ¬ p true 5 6) (_x40 : p true 4 5) (_x24 : p true 0 3) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h2 : ¬ p true 2 6 := fun t => c5522 h t _x24 _x12 _x29 _x23 _x38
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c5504 h t _x24 _x12 _x29 _x23 _x38)
  have h4 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h5 : ¬ p true 3 4 := fun t => c5535 h t _x31 _x14 _x39 _x41 _x30 _x42 _x40 h3 _x24 h4 _x29 _x23 _x38
  have h6 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h5)
  have h7 : ¬ p false 1 6 := fun t => c834 h t h0 h6 _x12 _x14 h1
  have h8 : p true 1 6 := Classical.byContradiction (fun t => c11 h h7 t)
  have h9 : ¬ p true 2 5 := fun t => c333 h _x24 _x23 t _x31 h8 _x39
  have h10 : ¬ p true 0 4 := fun t => c541 h t h3 h8 _x39 _x38 _x40
  have h11 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h10)
  have h12 : ¬ p false 0 6 := fun t => c714 h t h11 h6 _x12 _x14 h1
  have h13 : p true 0 6 := Classical.byContradiction (fun t => c6 h h12 t)
  have h14 : ¬ p true 1 2 := fun t => c315 h h13 _x23 t _x31 _x38 _x39
  have h15 : ¬ p true 2 3 := fun t => c327 h h13 _x23 t _x38 _x31 h8
  exact c5023 h h5 h10 _x30 h2 _x38 h3 h15 h8 h14 _x24 h9
theorem c5537 (_x32 : p true 1 6) (_x35 : ¬ p true 2 5) (_x37 : p true 3 4) (_x31 : ¬ p true 1 5) (_x39 : p true 3 6) (_x41 : ¬ p true 4 6) (_x30 : ¬ p true 1 4) (_x42 : ¬ p true 5 6) (_x34 : ¬ p true 2 4) (_x40 : p true 4 5) (_x22 : p true 0 1) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 0 5 := fun t => c539 h t _x22 _x32 _x39 _x37 _x40
  have h1 : ¬ p true 0 4 := fun t => c541 h t _x22 _x32 _x39 _x38 _x40
  exact c1805 h h1 _x30 _x34 _x41 h0 _x31 _x35 _x42
theorem c5538 (_x4 : p false 0 4) (_x11 : p false 1 6) (_x16 : ¬ p false 3 4) (_x18 : ¬ p false 3 6) (_x10 : p false 1 5) (_x8 : ¬ p false 1 3) (_x14 : p false 2 5) (_x17 : ¬ p false 3 5) (_x20 : p false 4 6) (_x21 : p false 5 6) (_x13 : p false 2 4) (_x7 : p false 1 2) : False := by
  have h0 : ¬ p false 0 1 := fun t => c388 h _x4 t _x7 _x14 _x21 _x20
  have h1 : ¬ p false 0 2 := fun t => c436 h _x4 t _x7 _x10 _x21 _x20
  have h2 : ¬ p false 0 6 := fun t => c474 h t _x4 _x13 _x7 _x10 _x21
  have h3 : ¬ p false 0 5 := fun t => c476 h t _x4 _x13 _x7 _x11 _x21
  exact c973 h h0 h1 h3 h2 _x8 _x16 _x17 _x18
theorem c5539 (_x5 : ¬ p false 0 5) (_x6 : ¬ p false 0 6) (_x4 : ¬ p false 0 4) (_x16 : ¬ p false 3 4) (_x18 : ¬ p false 3 6) (_x10 : p false 1 5) (_x8 : ¬ p false 1 3) (_x17 : ¬ p false 3 5) (_x20 : p false 4 6) (_x21 : p false 5 6) (_x13 : p false 2 4) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c968 h t _x4 _x5 _x6 _x8 _x16 _x17 _x18)
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c963 h t _x4 _x5 _x6 _x8 _x16 _x17 _x18)
  exact c416 h h1 h0 _x10 _x21 _x20 _x13
theorem c5540 (_x6 : ¬ p false 0 6) (_x4 : ¬ p false 0 4) (_x11 : p false 1 6) (_x16 : ¬ p false 3 4) (_x18 : ¬ p false 3 6) (_x10 : p false 1 5) (_x8 : ¬ p false 1 3) (_x17 : ¬ p false 3 5) (_x20 : p false 4 6) (_x9 : p false 1 4) (_x21 : p false 5 6) (_x13 : p false 2 4) (_x15 : p false 2 6) : False := by
  have h0 : p false 0 5 := Classical.byContradiction (fun t => c5539 h t _x6 _x4 _x16 _x18 _x10 _x8 _x17 _x20 _x21 _x13)
  have h1 : ¬ p false 0 2 := fun t => c444 h h0 t _x13 _x9 _x11 _x21
  have h2 : ¬ p false 0 1 := fun t => c396 h h0 t _x9 _x13 _x15 _x21
  exact c978 h h2 h1 _x4 _x6 _x8 _x16 _x17 _x18
theorem c5541 (_x14 : p false 2 5) (_x39 : p true 3 6) (_x41 : ¬ p true 4 6) (_x30 : ¬ p true 1 4) (_x42 : ¬ p true 5 6) (_x40 : p true 4 5) (_x24 : p true 0 3) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h2 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h4 : ¬ p false 3 5 := fun t => c748 h h1 h2 _x12 t h0 h3
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c5504 h t _x24 _x12 _x29 _x23 _x38)
  have h6 : ¬ p true 2 4 := fun t => c45 h _x23 h5 _x29 _x38 _x40 t
  have h7 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h6)
  have h8 : ¬ p true 2 6 := fun t => c5522 h t _x24 _x12 _x29 _x23 _x38
  have h9 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h8)
  have h10 : ¬ p false 1 3 := fun t => c796 h h1 t _x12 _x14 h0 h3
  have h11 : ¬ p true 1 5 := fun t => c5536 h t _x14 _x39 _x41 _x30 _x42 _x40 _x24 _x12 _x29 _x23 _x38
  have h12 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h11)
  have h13 : ¬ p false 3 6 := fun t => c848 h h12 h1 h3 t _x12 _x14
  have h14 : ¬ p false 3 4 := fun t => c836 h h12 h1 t _x12 h9 h0
  have h15 : p true 3 4 := Classical.byContradiction (fun t => c16 h h14 t)
  have h16 : ¬ p true 2 5 := fun t => c41 h _x23 h5 _x29 h15 _x40 t
  have h17 : ¬ p true 1 6 := fun t => c5537 h t h16 h15 h11 _x39 _x41 _x30 _x42 h6 _x40 h5 _x38
  have h18 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h17)
  have h19 : ¬ p false 0 4 := fun t => c5538 h t h18 h14 h13 h12 h10 _x14 h4 h3 h0 h7 h2
  have h20 : p false 0 6 := Classical.byContradiction (fun t => c5540 h t h19 h18 h14 h13 h12 h10 h4 h3 h1 h0 h7 h9)
  have h21 : ¬ p false 0 5 := fun t => c494 h h20 t _x14 h2 h1 h3
  have h22 : ¬ p false 0 2 := fun t => c450 h h20 t _x14 h12 h1 h3
  have h23 : ¬ p false 0 1 := fun t => c394 h h20 t h1 h7 _x14 h0
  exact c983 h h23 h22 h19 h21 h10 h14 h4 h13
theorem c5542 (_x42 : ¬ p true 5 6) (_x19 : ¬ p false 4 5) (_x24 : p true 0 3) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c5504 h t _x24 _x12 _x29 _x23 _x38)
  have h2 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h3 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h4 : ¬ p true 1 4 := fun t => c5525 h t _x42 _x19 _x24 _x12 _x29 _x23 _x38
  have h5 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h4)
  have h6 : ¬ p true 4 6 := fun t => c5527 h t _x42 _x19 _x24 _x12 _x29 _x23 _x38
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h6)
  have h8 : ¬ p false 3 5 := fun t => c748 h h5 h2 _x12 t h3 h7
  have h9 : p true 3 6 := Classical.byContradiction (fun t => c5533 h t _x42 _x19 _x24 _x12 _x29 _x23 _x38)
  have h10 : ¬ p false 2 5 := fun t => c5541 h t h9 h6 h4 _x42 h0 _x24 _x12 _x29 _x23 _x38
  have h11 : p true 2 5 := Classical.byContradiction (fun t => c14 h h10 t)
  have h12 : ¬ p true 1 6 := fun t => c305 h _x23 h1 t h9 _x38 h11
  have h13 : ¬ p true 3 4 := fun t => c41 h _x23 h1 _x29 t h0 h11
  have h14 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h12)
  have h15 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h13)
  have h16 : ¬ p false 1 5 := fun t => c744 h t h2 _x12 h15 h7 h3
  have h17 : p true 1 5 := Classical.byContradiction (fun t => c10 h h16 t)
  have h18 : ¬ p true 0 6 := fun t => c331 h t _x23 h11 h17 _x29 h9
  have h19 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h18)
  have h20 : ¬ p false 0 3 := fun t => c234 h h19 t _x12 h2 h5 h7
  have h21 : ¬ p false 0 4 := fun t => c260 h h19 t h15 _x12 h2 h14
  have h22 : ¬ p false 0 2 := fun t => c206 h h19 t _x12 h15 h5 h14
  exact c2466 h h21 _x19 h16 h10 h20 h22 h7 h8 _x12 h2 h15
theorem c5543 (_x6 : p false 0 6) (_x21 : ¬ p false 5 6) (_x10 : ¬ p false 1 5) (_x20 : p false 4 6) (_x16 : p false 3 4) (_x9 : p false 1 4) (_x18 : p false 3 6) (_x14 : ¬ p false 2 5) (_x13 : p false 2 4) (_x19 : ¬ p false 4 5) (_x7 : p false 1 2) (_x12 : p false 2 3) : False := by
  have h0 : ¬ p false 0 3 := fun t => c234 h _x6 t _x12 _x7 _x9 _x20
  have h1 : ¬ p false 0 4 := fun t => c250 h _x6 t _x9 _x7 _x12 _x18
  have h2 : ¬ p false 0 1 := fun t => c166 h _x6 t _x9 _x13 _x12 _x18
  have h3 : ¬ p false 0 2 := fun t => c194 h _x6 t _x7 _x9 _x16 _x18
  exact c1084 h h2 h3 h0 h1 _x10 _x14 _x19 _x21
theorem c5544 (_x2 : ¬ p false 0 2) (_x4 : ¬ p false 0 4) (_x6 : ¬ p false 0 6) (_x21 : ¬ p false 5 6) (_x10 : ¬ p false 1 5) (_x20 : p false 4 6) (_x16 : p false 3 4) (_x14 : ¬ p false 2 5) (_x19 : ¬ p false 4 5) (_x15 : p false 2 6) (_x7 : p false 1 2) : False := by
  have h0 : p false 0 3 := Classical.byContradiction (fun t => c1064 h _x2 t _x4 _x6 _x10 _x14 _x19 _x21)
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c1074 h t _x2 _x4 _x6 _x10 _x14 _x19 _x21)
  exact c152 h h0 h1 _x7 _x15 _x20 _x16
theorem c5545 (_x4 : ¬ p false 0 4) (_x6 : ¬ p false 0 6) (_x21 : ¬ p false 5 6) (_x10 : ¬ p false 1 5) (_x20 : p false 4 6) (_x11 : p false 1 6) (_x16 : p false 3 4) (_x9 : p false 1 4) (_x18 : p false 3 6) (_x14 : ¬ p false 2 5) (_x13 : p false 2 4) (_x19 : ¬ p false 4 5) (_x15 : p false 2 6) (_x7 : p false 1 2) : False := by
  have h0 : p false 0 2 := Classical.byContradiction (fun t => c5544 h t _x4 _x6 _x21 _x10 _x20 _x16 _x14 _x19 _x15 _x7)
  have h1 : ¬ p false 0 3 := fun t => c220 h t h0 _x15 _x11 _x9 _x16
  have h2 : ¬ p false 0 1 := fun t => c184 h h0 t _x11 _x18 _x16 _x13
  exact c1069 h h2 h1 _x4 _x6 _x10 _x14 _x19 _x21
theorem c5546 (_x10 : ¬ p false 1 5) (_x20 : p false 4 6) (_x11 : p false 1 6) (_x16 : p false 3 4) (_x9 : p false 1 4) (_x18 : p false 3 6) (_x14 : ¬ p false 2 5) (_x13 : p false 2 4) (_x19 : ¬ p false 4 5) (_x15 : p false 2 6) (_x7 : p false 1 2) (_x12 : p false 2 3) : False := by
  have h0 : p false 3 5 := Classical.byContradiction (fun t => c5531 h _x11 _x14 _x16 _x10 _x18 t _x20 _x9 _x19 _x15 _x7 _x12)
  have h1 : ¬ p false 5 6 := fun t => c748 h _x9 _x7 _x12 h0 t _x20
  have h2 : ¬ p false 0 6 := fun t => c5543 h t h1 _x10 _x20 _x16 _x9 _x18 _x14 _x13 _x19 _x7 _x12
  have h3 : p false 0 4 := Classical.byContradiction (fun t => c5545 h t h2 h1 _x10 _x20 _x11 _x16 _x9 _x18 _x14 _x13 _x19 _x15 _x7)
  have h4 : ¬ p false 0 1 := fun t => c144 h h3 t _x7 _x12 _x18 _x20
  have h5 : ¬ p false 0 3 := fun t => c248 h h3 t _x18 _x15 _x7 _x9
  have h6 : ¬ p false 0 2 := fun t => c198 h h3 t _x7 _x11 _x18 _x16
  exact c1079 h h4 h6 h5 h2 _x10 _x14 _x19 h1
theorem c5547 (_x4 : p false 0 4) (_x6 : ¬ p false 0 6) (_x21 : ¬ p false 5 6) (_x17 : ¬ p false 3 5) (_x1 : ¬ p false 0 1) (_x11 : p false 1 6) (_x16 : p false 3 4) (_x9 : p false 1 4) (_x18 : p false 3 6) (_x14 : ¬ p false 2 5) (_x19 : ¬ p false 4 5) (_x15 : p false 2 6) (_x7 : p false 1 2) : False := by
  have h0 : ¬ p false 0 3 := fun t => c248 h _x4 t _x18 _x15 _x7 _x9
  have h1 : ¬ p false 0 2 := fun t => c198 h _x4 t _x7 _x11 _x18 _x16
  exact c1077 h _x1 h1 h0 _x6 _x14 _x17 _x19 _x21
theorem c5548 (_x6 : ¬ p false 0 6) (_x21 : ¬ p false 5 6) (_x7 : p false 1 2) (_x17 : ¬ p false 3 5) (_x1 : ¬ p false 0 1) (_x11 : p false 1 6) (_x16 : p false 3 4) (_x9 : p false 1 4) (_x18 : p false 3 6) (_x14 : ¬ p false 2 5) (_x19 : ¬ p false 4 5) (_x15 : p false 2 6) : False := by
  have h0 : ¬ p false 0 4 := fun t => c5547 h t _x6 _x21 _x17 _x1 _x11 _x16 _x9 _x18 _x14 _x19 _x15 _x7
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c1072 h _x1 t h0 _x6 _x14 _x17 _x19 _x21)
  have h2 : p false 0 3 := Classical.byContradiction (fun t => c1067 h _x1 t h0 _x6 _x14 _x17 _x19 _x21)
  exact c220 h h2 h1 _x15 _x11 _x9 _x16
theorem c5549 (_x20 : p false 4 6) (_x11 : p false 1 6) (_x12 : p false 2 3) (_x16 : p false 3 4) (_x9 : p false 1 4) (_x18 : p false 3 6) (_x14 : ¬ p false 2 5) (_x13 : p false 2 4) (_x19 : ¬ p false 4 5) (_x15 : p false 2 6) (_x7 : p false 1 2) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c5546 h t _x20 _x11 _x16 _x9 _x18 _x14 _x13 _x19 _x15 _x7 _x12)
  have h1 : ¬ p false 0 1 := fun t => c5470 h _x18 h0 _x13 _x9 _x20 t _x7 _x12
  have h2 : ¬ p false 3 5 := fun t => c762 h h0 _x7 _x13 _x20 _x18 t
  have h3 : ¬ p false 5 6 := fun t => c828 h h0 _x9 _x13 _x12 _x18 t
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c5548 h t h3 _x7 h2 h1 _x11 _x16 _x9 _x18 _x14 _x19 _x15)
  have h5 : ¬ p false 0 3 := fun t => c234 h h4 t _x12 _x7 _x9 _x20
  have h6 : ¬ p false 0 4 := fun t => c250 h h4 t _x9 _x7 _x12 _x18
  have h7 : ¬ p false 0 2 := fun t => c194 h h4 t _x7 _x9 _x16 _x18
  exact c1082 h h1 h7 h5 h6 _x14 h2 _x19 h3
theorem c5550 (_x14 : ¬ p false 2 5) (_x19 : ¬ p false 4 5) (_x24 : p true 0 3) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p true 5 6 := Classical.byContradiction (fun t => c5542 h t _x19 _x24 _x12 _x29 _x23 _x38)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c5504 h t _x24 _x12 _x29 _x23 _x38)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h3 : ¬ p true 2 4 := fun t => c45 h _x23 h1 _x29 _x38 h2 t
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h3)
  have h5 : ¬ p true 2 6 := fun t => c5522 h t _x24 _x12 _x29 _x23 _x38
  have h6 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h5)
  have h7 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h8 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h9 : ¬ p true 3 6 := fun t => c285 h _x23 h1 _x29 t h0 h8
  have h10 : ¬ p true 1 4 := fun t => c105 h _x24 _x23 h8 h2 t _x29
  have h11 : ¬ p true 3 4 := fun t => c41 h _x23 h1 _x29 t h2 h8
  have h12 : ¬ p true 1 6 := fun t => c337 h _x24 _x23 h8 h0 t _x29
  have h13 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h9)
  have h14 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h10)
  have h15 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h11)
  have h16 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h12)
  have h17 : ¬ p false 4 6 := fun t => c5549 h t h16 _x12 h15 h14 h13 _x14 h4 _x19 h6 h7
  have h18 : p true 4 6 := Classical.byContradiction (fun t => c20 h h17 t)
  have h19 : ¬ p true 0 4 := fun t => c509 h t h1 _x29 _x38 h0 h18
  have h20 : ¬ p true 0 6 := fun t => c507 h t h1 _x29 _x38 h2 h18
  exact c1861 h h19 h10 h3 h11 h20 h12 h5 h9
theorem c5551 (_x41 : p true 4 6) (_x16 : p false 3 4) (_x42 : p true 5 6) (_x40 : p true 4 5) (_x22 : p true 0 1) (_x24 : p true 0 3) (_x7 : p false 1 2) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 0 4 := fun t => c509 h t _x22 _x29 _x38 _x42 _x41
  have h1 : ¬ p true 0 6 := fun t => c507 h t _x22 _x29 _x38 _x40 _x41
  have h2 : ¬ p true 1 6 := fun t => c545 h _x24 _x22 t _x41 _x40 _x38
  have h3 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h0)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h1)
  have h5 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h2)
  exact c260 h h4 h3 _x16 _x12 _x7 h5
theorem c5552 (_x6 : p false 0 6) (_x10 : ¬ p false 1 5) (_x17 : ¬ p false 3 5) (_x21 : ¬ p false 5 6) (_x11 : p false 1 6) (_x9 : p false 1 4) (_x20 : p false 4 6) (_x16 : p false 3 4) (_x19 : ¬ p false 4 5) (_x7 : p false 1 2) (_x12 : p false 2 3) : False := by
  have h0 : ¬ p false 0 3 := fun t => c234 h _x6 t _x12 _x7 _x9 _x20
  have h1 : ¬ p false 0 1 := fun t => c142 h _x6 t _x7 _x12 _x16 _x20
  have h2 : ¬ p false 0 4 := fun t => c260 h _x6 t _x16 _x12 _x7 _x11
  have h3 : ¬ p false 0 2 := fun t => c206 h _x6 t _x12 _x16 _x9 _x11
  exact c1083 h h1 h3 h0 h2 _x10 _x17 _x19 _x21
theorem c5553 (_x2 : ¬ p false 0 2) (_x18 : p false 3 6) (_x4 : ¬ p false 0 4) (_x10 : ¬ p false 1 5) (_x17 : ¬ p false 3 5) (_x21 : ¬ p false 5 6) (_x11 : p false 1 6) (_x9 : p false 1 4) (_x20 : p false 4 6) (_x16 : p false 3 4) (_x13 : p false 2 4) (_x19 : ¬ p false 4 5) (_x15 : p false 2 6) (_x7 : p false 1 2) (_x12 : p false 2 3) : False := by
  have h0 : ¬ p false 0 6 := fun t => c5552 h t _x10 _x17 _x21 _x11 _x9 _x20 _x16 _x19 _x7 _x12
  have h1 : p false 0 3 := Classical.byContradiction (fun t => c5480 h _x21 _x11 _x10 h0 t _x2 _x4 _x18 _x13 _x9 _x20 _x7 _x12)
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c1073 h t _x2 _x4 h0 _x10 _x17 _x19 _x21)
  exact c152 h h1 h2 _x7 _x15 _x20 _x16
theorem c5554 (_x4 : ¬ p false 0 4) (_x10 : ¬ p false 1 5) (_x17 : ¬ p false 3 5) (_x21 : ¬ p false 5 6) (_x11 : p false 1 6) (_x9 : p false 1 4) (_x20 : p false 4 6) (_x16 : p false 3 4) (_x42 : p true 5 6) (_x13 : p false 2 4) (_x19 : ¬ p false 4 5) (_x15 : p false 2 6) (_x22 : p true 0 1) (_x7 : p false 1 2) (_x12 : p false 2 3) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 0 6 := fun t => c5552 h t _x10 _x17 _x21 _x11 _x9 _x20 _x16 _x19 _x7 _x12
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h3 : ¬ p true 3 6 := fun t => c513 h h2 _x22 _x29 t _x42 h1
  have h4 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h3)
  have h5 : p false 0 2 := Classical.byContradiction (fun t => c5553 h t h4 _x4 _x10 _x17 _x21 _x11 _x9 _x20 _x16 _x13 _x19 _x15 _x7 _x12)
  have h6 : ¬ p false 0 3 := fun t => c220 h t h5 _x15 _x11 _x9 _x16
  have h7 : ¬ p false 0 1 := fun t => c184 h h5 t _x11 h4 _x16 _x13
  exact c1068 h h7 h6 _x4 h0 _x10 _x17 _x19 _x21
theorem c5555 (_x11 : p false 1 6) (_x9 : p false 1 4) (_x16 : p false 3 4) (_x19 : ¬ p false 4 5) (_x24 : p true 0 3) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c5504 h t _x24 _x12 _x29 _x23 _x38)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h3 : p true 5 6 := Classical.byContradiction (fun t => c5542 h t _x19 _x24 _x12 _x29 _x23 _x38)
  have h4 : ¬ p true 4 6 := fun t => c5551 h t _x16 h3 h2 h1 _x24 h0 _x12 _x29 _x38
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h4)
  have h6 : p false 2 5 := Classical.byContradiction (fun t => c5550 h t _x19 _x24 _x12 _x29 _x23 _x38)
  have h7 : ¬ p true 2 4 := fun t => c45 h _x23 h1 _x29 _x38 h2 t
  have h8 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h7)
  have h9 : ¬ p true 2 6 := fun t => c5522 h t _x24 _x12 _x29 _x23 _x38
  have h10 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h9)
  have h11 : ¬ p false 5 6 := fun t => c834 h _x11 _x9 _x16 _x12 h6 t
  have h12 : ¬ p false 3 5 := fun t => c838 h _x11 _x9 _x16 t h6 h10
  have h13 : ¬ p false 1 5 := fun t => c850 h _x11 t h6 _x12 _x16 h5
  have h14 : p true 1 5 := Classical.byContradiction (fun t => c10 h h13 t)
  have h15 : ¬ p false 0 6 := fun t => c5552 h t h13 h12 h11 _x11 _x9 h5 _x16 _x19 h0 _x12
  have h16 : p true 0 6 := Classical.byContradiction (fun t => c6 h h15 t)
  have h17 : ¬ p true 3 4 := fun t => c503 h h16 h1 _x29 t h2 h3
  have h18 : ¬ p true 2 3 := fun t => c323 h h16 _x23 t _x29 h14 h3
  have h19 : ¬ p true 1 2 := fun t => c311 h h16 _x23 t _x29 _x38 h3
  have h20 : ¬ p true 1 4 := fun t => c551 h h16 _x24 _x29 t h2 h3
  have h21 : p false 0 4 := Classical.byContradiction (fun t => c5554 h t h13 h12 h11 _x11 _x9 h5 _x16 h3 h8 _x19 h10 h1 h0 _x12 _x29)
  have h22 : ¬ p false 0 1 := fun t => c178 h h21 t _x11 h10 _x12 _x16
  have h23 : ¬ p false 0 3 := fun t => c236 h h21 t _x12 h0 _x11 h5
  have h24 : p false 0 2 := Classical.byContradiction (fun t => c1078 h h22 t h23 h15 h13 h12 _x19 h11)
  have h25 : ¬ p false 3 6 := fun t => c208 h h21 h24 _x12 t _x11 _x9
  have h26 : p true 3 6 := Classical.byContradiction (fun t => c18 h h25 t)
  have h27 : ¬ p true 2 5 := fun t => c285 h _x23 h1 _x29 h26 h3 t
  have h28 : ¬ p true 0 4 := fun t => c513 h t h1 _x29 h26 h3 h2
  exact c1490 h h19 h18 h27 h9 h28 h20 h17 h4
theorem c5556 (_x9 : p false 1 4) (_x16 : p false 3 4) (_x19 : ¬ p false 4 5) (_x24 : p true 0 3) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c5504 h t _x24 _x12 _x29 _x23 _x38)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h3 : p true 5 6 := Classical.byContradiction (fun t => c5542 h t _x19 _x24 _x12 _x29 _x23 _x38)
  have h4 : ¬ p true 4 6 := fun t => c5551 h t _x16 h3 h2 h1 _x24 h0 _x12 _x29 _x38
  have h5 : ¬ p true 2 6 := fun t => c5522 h t _x24 _x12 _x29 _x23 _x38
  have h6 : ¬ p false 1 6 := fun t => c5555 h t _x9 _x16 _x19 _x24 _x12 _x29 _x23 _x38
  have h7 : p true 1 6 := Classical.byContradiction (fun t => c11 h h6 t)
  have h8 : ¬ p true 3 4 := fun t => c549 h _x24 h1 h7 h3 h2 t
  have h9 : ¬ p true 2 5 := fun t => c337 h _x24 _x23 t h3 h7 _x29
  have h10 : ¬ p true 2 3 := fun t => c309 h _x23 h1 h7 h3 _x38 t
  have h11 : ¬ p true 0 4 := fun t => c561 h t _x24 _x29 h7 h3 h2
  have h12 : ¬ p true 1 2 := fun t => c321 h _x24 _x23 t h7 h3 _x38
  have h13 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h11)
  have h14 : p true 1 4 := Classical.byContradiction (fun t => c1490 h h12 h10 h9 h5 h11 t h8 h4)
  have h15 : ¬ p true 3 6 := fun t => c521 h _x24 h1 h14 h2 h3 t
  have h16 : ¬ p true 0 6 := fun t => c551 h t _x24 _x29 h14 h2 h3
  have h17 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h15)
  have h18 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h16)
  exact c250 h h18 h13 _x9 h0 _x12 h17
theorem c5557 (_x16 : p false 3 4) (_x19 : ¬ p false 4 5) (_x24 : p true 0 3) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p false 2 5 := Classical.byContradiction (fun t => c5550 h t _x19 _x24 _x12 _x29 _x23 _x38)
  have h1 : p true 5 6 := Classical.byContradiction (fun t => c5542 h t _x19 _x24 _x12 _x29 _x23 _x38)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c5504 h t _x24 _x12 _x29 _x23 _x38)
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h4 : ¬ p true 2 4 := fun t => c45 h _x23 h2 _x29 _x38 h3 t
  have h5 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h4)
  have h6 : ¬ p true 2 6 := fun t => c5522 h t _x24 _x12 _x29 _x23 _x38
  have h7 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h6)
  have h8 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h9 : ¬ p true 4 6 := fun t => c5551 h t _x16 h1 h3 h2 _x24 h8 _x12 _x29 _x38
  have h10 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h9)
  have h11 : ¬ p false 1 4 := fun t => c5556 h t _x16 _x19 _x24 _x12 _x29 _x23 _x38
  have h12 : p true 1 4 := Classical.byContradiction (fun t => c9 h h11 t)
  have h13 : ¬ p true 1 2 := fun t => c77 h _x24 _x23 t h12 h3 _x38
  have h14 : ¬ p true 3 6 := fun t => c521 h _x24 h2 h12 h3 h1 t
  have h15 : ¬ p true 2 3 := fun t => c57 h _x23 h2 h12 h3 _x38 t
  have h16 : ¬ p true 2 5 := fun t => c105 h _x24 _x23 t h3 h12 _x29
  have h17 : ¬ p true 0 6 := fun t => c551 h t _x24 _x29 h12 h3 h1
  have h18 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h14)
  have h19 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h17)
  have h20 : p true 1 6 := Classical.byContradiction (fun t => c1591 h h13 h15 h4 h16 h17 t h14 h9)
  have h21 : ¬ p false 0 1 := fun t => c142 h h19 t h8 _x12 _x16 h10
  have h22 : ¬ p false 0 5 := fun t => c732 h h19 t h0 h5 _x16 h18
  have h23 : ¬ p true 0 4 := fun t => c561 h t _x24 _x29 h20 h1 h3
  have h24 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h23)
  have h25 : ¬ p false 1 6 := fun t => c260 h h19 h24 _x16 _x12 h8 t
  have h26 : ¬ p false 5 6 := fun t => c714 h h19 h24 _x16 _x12 h0 t
  have h27 : ¬ p false 3 5 := fun t => c710 h h19 h24 h5 h0 t h18
  have h28 : ¬ p false 1 3 := fun t => c258 h h19 h24 _x16 t h8 h7
  exact c1318 h h21 h28 h11 h25 h22 h27 _x19 h26
theorem c5558 (_x4 : p false 0 4) (_x41 : ¬ p true 4 6) (_x32 : ¬ p true 1 6) (_x16 : ¬ p false 3 4) (_x14 : p false 2 5) (_x42 : p true 5 6) (_x34 : ¬ p true 2 4) (_x19 : ¬ p false 4 5) (_x22 : p true 0 1) (_x7 : p false 1 2) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) : False := by
  have h0 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h1 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h3 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h4 : ¬ p true 0 6 := fun t => c503 h t _x22 _x29 h3 h2 _x42
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h4)
  have h6 : ¬ p true 2 5 := fun t => c41 h _x23 _x22 _x29 h3 h2 t
  have h7 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h8 : ¬ p false 0 5 := fun t => c486 h t _x4 h0 h1 _x7 _x14
  have h9 : ¬ p false 1 5 := fun t => c478 h h5 _x4 h7 _x14 t h1
  have h10 : ¬ p false 1 3 := fun t => c256 h h5 _x4 h7 _x12 t h1
  have h11 : ¬ p false 0 3 := fun t => c236 h _x4 t _x12 _x7 h1 h0
  have h12 : p true 0 5 := Classical.byContradiction (fun t => c5 h h8 t)
  have h13 : p true 1 5 := Classical.byContradiction (fun t => c10 h h9 t)
  have h14 : ¬ p true 1 2 := fun t => c71 h h12 _x23 t _x29 h3 h2
  have h15 : ¬ p true 2 3 := fun t => c69 h _x23 _x22 h13 h2 h3 t
  have h16 : p true 3 6 := Classical.byContradiction (fun t => c1591 h h14 h15 _x34 h6 h4 _x32 t _x41)
  have h17 : ¬ p true 1 4 := fun t => c517 h h12 _x22 t h3 h16 _x42
  have h18 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h17)
  have h19 : ¬ p false 3 6 := fun t => c250 h h5 _x4 h18 _x7 _x12 t
  have h20 : ¬ p false 5 6 := fun t => c466 h h5 _x4 h18 _x7 _x14 t
  exact c1674 h h11 h10 _x16 h19 h8 h9 _x19 h20
theorem c5559 (_x41 : ¬ p true 4 6) (_x19 : ¬ p false 4 5) (_x24 : p true 0 3) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c5504 h t _x24 _x12 _x29 _x23 _x38)
  have h2 : p true 5 6 := Classical.byContradiction (fun t => c5542 h t _x19 _x24 _x12 _x29 _x23 _x38)
  have h3 : ¬ p false 3 4 := fun t => c5557 h t _x19 _x24 _x12 _x29 _x23 _x38
  have h4 : p true 3 4 := Classical.byContradiction (fun t => c16 h h3 t)
  have h5 : ¬ p true 0 6 := fun t => c503 h t h1 _x29 h4 h0 h2
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h5)
  have h7 : ¬ p true 1 6 := fun t => c549 h _x24 h1 t h2 h0 h4
  have h8 : ¬ p true 2 5 := fun t => c41 h _x23 h1 _x29 h4 h0 t
  have h9 : p false 2 5 := Classical.byContradiction (fun t => c5550 h t _x19 _x24 _x12 _x29 _x23 _x38)
  have h10 : ¬ p true 2 4 := fun t => c45 h _x23 h1 _x29 _x38 h0 t
  have h11 : ¬ p true 2 6 := fun t => c5522 h t _x24 _x12 _x29 _x23 _x38
  have h12 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h11)
  have h13 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h14 : ¬ p false 0 4 := fun t => c5558 h t _x41 h7 h3 h9 h2 h10 _x19 h1 h13 _x12 _x29 _x23
  have h15 : p true 0 4 := Classical.byContradiction (fun t => c4 h h14 t)
  have h16 : ¬ p true 3 6 := fun t => c513 h h15 h1 _x29 t h2 h0
  have h17 : ¬ p true 1 2 := fun t => c73 h h15 _x23 t _x29 _x38 h0
  have h18 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h16)
  have h19 : p true 2 3 := Classical.byContradiction (fun t => c1591 h h17 t h10 h8 h5 h7 h16 _x41)
  have h20 : ¬ p true 1 4 := fun t => c57 h _x23 h1 t h0 _x38 h19
  have h21 : ¬ p true 1 5 := fun t => c85 h h15 _x23 h19 _x29 t h0
  have h22 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h20)
  have h23 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h21)
  exact c5325 h h9 h1 h18 h12 h22 h23 h6 h2 _x12 _x29 _x38
theorem c5560 (_x19 : ¬ p false 4 5) (_x24 : p true 0 3) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c5504 h t _x24 _x12 _x29 _x23 _x38)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h2 : ¬ p true 2 4 := fun t => c45 h _x23 h0 _x29 _x38 h1 t
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h2)
  have h4 : p true 5 6 := Classical.byContradiction (fun t => c5542 h t _x19 _x24 _x12 _x29 _x23 _x38)
  have h5 : p false 2 5 := Classical.byContradiction (fun t => c5550 h t _x19 _x24 _x12 _x29 _x23 _x38)
  have h6 : ¬ p false 3 4 := fun t => c5557 h t _x19 _x24 _x12 _x29 _x23 _x38
  have h7 : p true 3 4 := Classical.byContradiction (fun t => c16 h h6 t)
  have h8 : ¬ p true 0 6 := fun t => c503 h t h0 _x29 h7 h1 h4
  have h9 : ¬ p true 1 6 := fun t => c549 h _x24 h0 t h4 h1 h7
  have h10 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h8)
  have h11 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h9)
  have h12 : p true 4 6 := Classical.byContradiction (fun t => c5559 h t _x19 _x24 _x12 _x29 _x23 _x38)
  have h13 : ¬ p true 0 4 := fun t => c509 h t h0 _x29 _x38 h4 h12
  have h14 : ¬ p true 1 5 := fun t => c537 h _x24 h0 t h4 h12 h7
  have h15 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h13)
  have h16 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h14)
  exact c478 h h10 h15 h3 h5 h16 h11
theorem c5561 (_x40 : p true 4 5) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x37 : p true 3 4) (_x22 : p true 0 1) (_x24 : p true 0 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 0 6 := fun t => c527 h t _x22 _x31 _x38 _x37 _x41
  have h1 : ¬ p true 5 6 := fun t => c537 h _x24 _x22 _x31 t _x41 _x37
  have h2 : ¬ p true 2 4 := fun t => c65 h _x23 _x22 _x31 _x38 _x37 t
  have h3 : ¬ p true 2 5 := fun t => c41 h _x23 _x22 _x29 _x37 _x40 t
  have h4 : ¬ p true 1 6 := fun t => c545 h _x24 _x22 t _x41 _x40 _x38
  have h5 : ¬ p true 3 6 := fun t => c533 h _x24 _x22 _x31 _x40 _x41 t
  have h6 : ¬ p true 2 3 := fun t => c69 h _x23 _x22 _x31 _x40 _x37 t
  have h7 : ¬ p true 1 2 := fun t => c81 h _x24 _x23 t _x31 _x40 _x37
  exact c1590 h h7 h6 h2 h3 h0 h4 h5 h1
theorem c5562 (_x32 : ¬ p true 1 6) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x42 : ¬ p true 5 6) (_x34 : ¬ p true 2 4) (_x4 : p false 0 4) (_x6 : p false 0 6) (_x37 : p true 3 4) (_x19 : p false 4 5) (_x36 : ¬ p true 2 6) (_x24 : p true 0 3) (_x7 : p false 1 2) (_x29 : p true 1 3) (_x23 : p true 0 2) : False := by
  have h0 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h1 : ¬ p false 1 5 := fun t => c482 h _x6 _x4 _x19 t _x7 h0
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c10 h h1 t)
  have h3 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h4 : ¬ p false 2 5 := fun t => c484 h _x6 _x4 _x19 t _x7 h3
  have h5 : p true 2 5 := Classical.byContradiction (fun t => c14 h h4 t)
  have h6 : ¬ p true 1 4 := fun t => c101 h _x24 _x23 h5 h2 t _x37
  have h7 : ¬ p true 0 4 := fun t => c99 h t _x23 h5 h2 _x29 _x37
  exact c1855 h h7 h6 _x34 _x40 _x27 _x32 _x36 _x42
theorem c5563 (_x4 : p false 0 4) (_x6 : p false 0 6) (_x41 : p true 4 6) (_x16 : ¬ p false 3 4) (_x24 : p true 0 3) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c5560 h t _x24 _x12 _x29 _x23 _x38)
  have h2 : ¬ p true 2 6 := fun t => c5522 h t _x24 _x12 _x29 _x23 _x38
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h2)
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c5504 h t _x24 _x12 _x29 _x23 _x38)
  have h5 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h6 : ¬ p false 3 5 := fun t => c724 h _x6 _x4 h1 t _x12 h3
  have h7 : ¬ p false 1 5 := fun t => c482 h _x6 _x4 h1 t h5 h3
  have h8 : p true 1 5 := Classical.byContradiction (fun t => c10 h h7 t)
  have h9 : ¬ p true 2 4 := fun t => c65 h _x23 h4 h8 _x38 h0 t
  have h10 : ¬ p true 5 6 := fun t => c537 h _x24 h4 h8 t _x41 h0
  have h11 : ¬ p true 0 6 := fun t => c527 h t h4 h8 _x38 h0 _x41
  have h12 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h9)
  have h13 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h10)
  have h14 : ¬ p false 0 1 := fun t => c382 h _x6 t h5 h12 h1 h13
  have h15 : ¬ p false 0 3 := fun t => c670 h _x6 t _x12 h12 h1 h13
  have h16 : ¬ p true 4 5 := fun t => c5561 h t h8 _x41 h0 h4 _x24 _x29 _x23 _x38
  have h17 : p true 1 6 := Classical.byContradiction (fun t => c5562 h t h16 h11 h10 h9 _x4 _x6 h0 h1 h2 _x24 h5 _x29 _x23)
  have h18 : ¬ p true 0 5 := fun t => c569 h t _x24 h0 _x41 h17 h8
  have h19 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h18)
  have h20 : ¬ p false 3 6 := fun t => c738 h _x6 h19 h1 h12 _x12 t
  have h21 : ¬ p false 1 6 := fun t => c500 h _x6 h19 h1 h12 h5 t
  have h22 : ¬ p false 1 4 := fun t => c498 h _x6 h19 h1 t h5 h3
  exact c1218 h h14 h22 h7 h21 h15 _x16 h6 h20
theorem c5564 (_x32 : p true 1 6) (_x40 : ¬ p true 4 5) (_x25 : p true 0 4) (_x41 : p true 4 6) (_x37 : p true 3 4) (_x36 : ¬ p true 2 6) (_x22 : p true 0 1) (_x24 : p true 0 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 5 6 := fun t => c509 h _x25 _x22 _x29 _x38 t _x41
  have h1 : ¬ p true 2 4 := fun t => c217 h _x24 _x23 t _x41 _x32 _x29
  have h2 : ¬ p true 2 3 := fun t => c189 h _x23 _x22 _x32 _x41 _x37 t
  have h3 : ¬ p true 1 2 := fun t => c201 h _x24 _x23 t _x32 _x41 _x37
  have h4 : ¬ p true 0 5 := fun t => c543 h t _x22 _x32 _x41 _x37 _x38
  have h5 : ¬ p true 1 5 := fun t => c573 h _x25 _x24 _x38 t _x32 _x41
  exact c1539 h h3 h2 h1 _x36 h4 h5 _x40 h0
theorem c5565 (_x10 : p false 1 5) (_x5 : ¬ p false 0 5) (_x8 : ¬ p false 1 3) (_x1 : ¬ p false 0 1) (_x13 : p false 2 4) (_x11 : p false 1 6) (_x4 : ¬ p false 0 4) (_x6 : p false 0 6) (_x41 : p true 4 6) (_x16 : ¬ p false 3 4) (_x19 : p false 4 5) (_x15 : p false 2 6) (_x22 : p true 0 1) (_x12 : p false 2 3) (_x38 : p true 3 5) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h1 : ¬ p false 3 6 := fun t => c858 h _x11 _x10 _x19 _x13 _x12 t
  have h2 : ¬ p false 0 2 := fun t => c446 h _x6 t _x13 _x19 _x10 _x11
  have h3 : p true 3 6 := Classical.byContradiction (fun t => c18 h h1 t)
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c983 h _x1 h2 _x4 _x5 _x8 _x16 t h1)
  have h5 : ¬ p true 1 4 := fun t => c523 h h0 _x22 t _x41 h3 _x38
  have h6 : ¬ p false 1 4 := fun t => c844 h _x11 t _x19 h4 _x12 _x15
  exact c9 h h6 h5
theorem c5566 (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x32 : ¬ p true 1 6) (_x6 : p false 0 6) (_x41 : p true 4 6) (_x16 : ¬ p false 3 4) (_x24 : p true 0 3) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c5504 h t _x24 _x12 _x29 _x23 _x38)
  have h2 : ¬ p false 0 4 := fun t => c5563 h t _x6 _x41 _x16 _x24 _x12 _x29 _x23 _x38
  have h3 : p true 0 4 := Classical.byContradiction (fun t => c4 h h2 t)
  have h4 : ¬ p true 5 6 := fun t => c509 h h3 h1 _x29 _x38 t _x41
  have h5 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h4)
  have h6 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h7 : p false 4 5 := Classical.byContradiction (fun t => c5560 h t _x24 _x12 _x29 _x23 _x38)
  have h8 : ¬ p true 2 6 := fun t => c5522 h t _x24 _x12 _x29 _x23 _x38
  have h9 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h8)
  have h10 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h11 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h12 : ¬ p false 0 1 := fun t => c382 h _x6 t h10 h11 h7 h5
  have h13 : ¬ p false 1 3 := fun t => c790 h h0 t _x12 h11 h7 h5
  have h14 : ¬ p false 0 5 := fun t => c500 h _x6 t h7 h11 h10 h0
  have h15 : ¬ p false 1 5 := fun t => c5565 h t h14 h13 h12 h11 h0 h2 _x6 _x41 _x16 h7 h9 h1 _x12 _x38
  have h16 : p true 1 5 := Classical.byContradiction (fun t => c10 h h15 t)
  have h17 : ¬ p true 2 5 := fun t => c99 h h3 _x23 t h16 _x29 h6
  have h18 : ¬ p true 1 2 := fun t => c79 h h3 _x23 t h16 _x38 h6
  have h19 : ¬ p true 3 6 := fun t => c529 h h3 h1 h16 _x38 t _x41
  have h20 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h17)
  have h21 : p true 2 3 := Classical.byContradiction (fun t => c1590 h h18 t _x34 h17 _x27 _x32 h19 h4)
  have h22 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h19)
  have h23 : ¬ p false 1 4 := fun t => c842 h h0 t h7 h20 _x12 h22
  have h24 : ¬ p true 1 4 := fun t => c89 h h3 _x23 h21 _x38 h16 t
  exact c9 h h23 h24
theorem c5567 (_x27 : ¬ p true 0 6) (_x40 : ¬ p true 4 5) (_x6 : p false 0 6) (_x41 : p true 4 6) (_x16 : ¬ p false 3 4) (_x24 : p true 0 3) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c5504 h t _x24 _x12 _x29 _x23 _x38)
  have h1 : ¬ p true 2 6 := fun t => c5522 h t _x24 _x12 _x29 _x23 _x38
  have h2 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h3 : ¬ p false 0 4 := fun t => c5563 h t _x6 _x41 _x16 _x24 _x12 _x29 _x23 _x38
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c4 h h3 t)
  have h5 : ¬ p true 1 6 := fun t => c5564 h t _x40 h4 _x41 h2 h1 h0 _x24 _x29 _x23 _x38
  have h6 : ¬ p true 5 6 := fun t => c509 h h4 h0 _x29 _x38 t _x41
  have h7 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h6)
  have h8 : p false 4 5 := Classical.byContradiction (fun t => c5560 h t _x24 _x12 _x29 _x23 _x38)
  have h9 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h10 : p true 2 4 := Classical.byContradiction (fun t => c5566 h t _x27 h5 _x6 _x41 _x16 _x24 _x12 _x29 _x23 _x38)
  have h11 : ¬ p true 3 6 := fun t => c165 h _x23 h0 _x29 t _x41 h10
  have h12 : ¬ p true 1 5 := fun t => c65 h _x23 h0 t _x38 h2 h10
  have h13 : ¬ p true 2 5 := fun t => c43 h h4 h0 _x29 _x38 t h10
  have h14 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h11)
  have h15 : p true 0 5 := Classical.byContradiction (fun t => c1906 h t h12 h13 _x40 _x27 h5 h1 h11)
  have h16 : ¬ p false 1 4 := fun t => c752 h t h9 _x12 h14 h7 h8
  have h17 : ¬ p true 1 4 := fun t => c91 h h15 _x23 h10 t _x29 _x38
  exact c9 h h16 h17
theorem c5568 (_x34 : p true 2 4) (_x10 : p false 1 5) (_x21 : p false 5 6) (_x6 : p false 0 6) (_x41 : p true 4 6) (_x24 : p true 0 3) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c5560 h t _x24 _x12 _x29 _x23 _x38)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c5504 h t _x24 _x12 _x29 _x23 _x38)
  have h2 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h3 : ¬ p true 3 6 := fun t => c165 h _x23 h1 _x29 t _x41 _x34
  have h4 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h3)
  have h5 : ¬ p false 1 4 := fun t => c752 h t h2 _x12 h4 _x21 h0
  have h6 : ¬ p false 0 5 := fun t => c370 h _x6 t _x10 h2 _x12 h4
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c9 h h5 t)
  have h8 : p true 0 5 := Classical.byContradiction (fun t => c5 h h6 t)
  exact c91 h h8 _x23 _x34 h7 _x29 _x38
theorem c5569 (_x40 : ¬ p true 4 5) (_x6 : p false 0 6) (_x41 : p true 4 6) (_x16 : ¬ p false 3 4) (_x24 : p true 0 3) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c5504 h t _x24 _x12 _x29 _x23 _x38)
  have h1 : ¬ p false 0 4 := fun t => c5563 h t _x6 _x41 _x16 _x24 _x12 _x29 _x23 _x38
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c4 h h1 t)
  have h3 : ¬ p true 5 6 := fun t => c509 h h2 h0 _x29 _x38 t _x41
  have h4 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h3)
  have h5 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c5560 h t _x24 _x12 _x29 _x23 _x38)
  have h7 : ¬ p true 2 6 := fun t => c5522 h t _x24 _x12 _x29 _x23 _x38
  have h8 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h7)
  have h9 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h10 : ¬ p true 1 6 := fun t => c5564 h t _x40 h2 _x41 h5 h7 h0 _x24 _x29 _x23 _x38
  have h11 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h10)
  have h12 : p true 0 6 := Classical.byContradiction (fun t => c5567 h t _x40 _x6 _x41 _x16 _x24 _x12 _x29 _x23 _x38)
  have h13 : ¬ p true 1 5 := fun t => c527 h h12 h0 t _x38 h5 _x41
  have h14 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h13)
  have h15 : ¬ p true 2 4 := fun t => c5568 h t h14 h4 _x6 _x41 _x24 _x12 _x29 _x23 _x38
  have h16 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h15)
  have h17 : ¬ p false 0 1 := fun t => c382 h _x6 t h9 h16 h6 h4
  have h18 : ¬ p false 1 3 := fun t => c790 h h11 t _x12 h16 h6 h4
  have h19 : ¬ p false 0 5 := fun t => c500 h _x6 t h6 h16 h9 h11
  exact c5565 h h14 h19 h18 h17 h16 h11 h1 _x6 _x41 _x16 h6 h8 h0 _x12 _x38
theorem c5570 (_x6 : p false 0 6) (_x41 : p true 4 6) (_x16 : ¬ p false 3 4) (_x24 : p true 0 3) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c5504 h t _x24 _x12 _x29 _x23 _x38)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c5569 h t _x6 _x41 _x16 _x24 _x12 _x29 _x23 _x38)
  have h2 : ¬ p true 2 4 := fun t => c45 h _x23 h0 _x29 _x38 h1 t
  have h3 : ¬ p true 0 6 := fun t => c507 h t h0 _x29 _x38 h1 _x41
  have h4 : ¬ p true 1 6 := fun t => c545 h _x24 h0 t _x41 h1 _x38
  exact c5566 h h2 h3 h4 _x6 _x41 _x16 _x24 _x12 _x29 _x23 _x38
theorem c5571 (_x4 : ¬ p false 0 4) (_x17 : ¬ p false 3 5) (_x9 : p false 1 4) (_x5 : ¬ p false 0 5) (_x8 : ¬ p false 1 3) (_x21 : p false 5 6) (_x18 : ¬ p false 3 6) (_x6 : ¬ p false 0 6) (_x16 : ¬ p false 3 4) (_x19 : p false 4 5) (_x15 : p false 2 6) (_x7 : p false 1 2) : False := by
  have h0 : p false 0 2 := Classical.byContradiction (fun t => c963 h t _x4 _x5 _x6 _x8 _x16 _x17 _x18)
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c5514 h _x4 _x8 _x5 _x17 _x9 _x18 _x16 _x19 t _x21 _x7)
  exact c400 h h0 h1 _x9 _x19 _x21 _x15
theorem c5572 (_x5 : ¬ p false 0 5) (_x21 : p false 5 6) (_x11 : p false 1 6) (_x13 : p false 2 4) (_x10 : p false 1 5) (_x6 : ¬ p false 0 6) (_x41 : p true 4 6) (_x16 : ¬ p false 3 4) (_x19 : p false 4 5) (_x15 : p false 2 6) (_x7 : p false 1 2) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p false 1 3 := fun t => c790 h _x11 t _x12 _x13 _x19 _x21
  have h1 : ¬ p false 3 6 := fun t => c858 h _x11 _x10 _x19 _x13 _x12 t
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h3 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h4 : ¬ p true 1 4 := fun t => c615 h h2 h3 _x38 _x29 t _x41
  have h5 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h4)
  have h6 : ¬ p false 3 5 := fun t => c844 h _x11 h5 _x19 t _x12 _x15
  have h7 : p false 0 4 := Classical.byContradiction (fun t => c5571 h t h6 h5 _x5 h0 _x21 h1 _x6 _x16 _x19 _x15 _x7)
  have h8 : ¬ p false 0 1 := fun t => c414 h h7 t _x10 _x21 _x15 _x13
  have h9 : ¬ p false 0 2 := fun t => c460 h h7 t _x15 _x11 _x10 _x19
  exact c973 h h8 h9 _x5 _x6 h0 _x16 h6 h1
theorem c5573 (_x9 : p false 1 4) (_x4 : ¬ p false 0 4) (_x5 : p false 0 5) (_x21 : p false 5 6) (_x18 : ¬ p false 3 6) (_x11 : p false 1 6) (_x13 : p false 2 4) (_x6 : ¬ p false 0 6) (_x16 : ¬ p false 3 4) (_x19 : p false 4 5) (_x15 : p false 2 6) (_x12 : p false 2 3) : False := by
  have h0 : ¬ p false 0 1 := fun t => c418 h _x5 t _x11 _x15 _x13 _x19
  have h1 : ¬ p false 1 3 := fun t => c790 h _x11 t _x12 _x13 _x19 _x21
  have h2 : ¬ p false 3 5 := fun t => c844 h _x11 _x9 _x19 t _x12 _x15
  have h3 : ¬ p false 0 2 := fun t => c444 h _x5 t _x13 _x9 _x11 _x21
  exact c978 h h0 h3 _x4 _x6 h1 _x16 h2 _x18
theorem c5574 (_x21 : p false 5 6) (_x11 : p false 1 6) (_x34 : ¬ p true 2 4) (_x41 : p true 4 6) (_x16 : ¬ p false 3 4) (_x24 : p true 0 3) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c5560 h t _x24 _x12 _x29 _x23 _x38)
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c5504 h t _x24 _x12 _x29 _x23 _x38)
  have h3 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h4 : ¬ p false 0 6 := fun t => c5570 h t _x41 _x16 _x24 _x12 _x29 _x23 _x38
  have h5 : p true 0 6 := Classical.byContradiction (fun t => c6 h h4 t)
  have h6 : ¬ p true 1 5 := fun t => c527 h h5 h2 t _x38 h3 _x41
  have h7 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h6)
  have h8 : ¬ p false 3 6 := fun t => c858 h _x11 h7 h0 h1 _x12 t
  have h9 : p true 3 6 := Classical.byContradiction (fun t => c18 h h8 t)
  have h10 : ¬ p true 1 2 := fun t => c191 h h5 _x23 t _x29 h3 _x41
  have h11 : ¬ p true 4 5 := fun t => c507 h h5 h2 _x29 _x38 t _x41
  have h12 : ¬ p true 2 6 := fun t => c5522 h t _x24 _x12 _x29 _x23 _x38
  have h13 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h12)
  have h14 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h15 : p false 0 5 := Classical.byContradiction (fun t => c5572 h t _x21 _x11 h1 h7 h4 _x41 _x16 h0 h13 h14 _x12 _x29 _x38)
  have h16 : ¬ p false 0 4 := fun t => c480 h h15 t h1 h13 _x11 h7
  have h17 : p true 0 4 := Classical.byContradiction (fun t => c4 h h16 t)
  have h18 : ¬ p true 5 6 := fun t => c509 h h17 h2 _x29 _x38 t _x41
  have h19 : ¬ p false 1 4 := fun t => c5573 h t h16 h15 _x21 h8 _x11 h1 h4 _x16 h0 h13 _x12
  have h20 : p true 1 4 := Classical.byContradiction (fun t => c9 h h19 t)
  have h21 : ¬ p true 2 3 := fun t => c203 h h5 _x23 t _x29 h20 _x41
  have h22 : ¬ p true 0 5 := fun t => c523 h t h2 h20 _x41 h9 _x38
  exact c1539 h h10 h21 _x34 h12 h22 h6 h11 h18
theorem c5575 (_x11 : p false 1 6) (_x34 : ¬ p true 2 4) (_x41 : p true 4 6) (_x16 : ¬ p false 3 4) (_x24 : p true 0 3) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c5504 h t _x24 _x12 _x29 _x23 _x38)
  have h2 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h3 : ¬ p false 0 6 := fun t => c5570 h t _x41 _x16 _x24 _x12 _x29 _x23 _x38
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c6 h h3 t)
  have h5 : ¬ p true 1 5 := fun t => c527 h h4 h1 t _x38 h2 _x41
  have h6 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h5)
  have h7 : ¬ p true 2 6 := fun t => c5522 h t _x24 _x12 _x29 _x23 _x38
  have h8 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h7)
  have h9 : ¬ p false 5 6 := fun t => c5574 h t _x11 _x34 _x41 _x16 _x24 _x12 _x29 _x23 _x38
  have h10 : p true 5 6 := Classical.byContradiction (fun t => c21 h h9 t)
  have h11 : ¬ p true 0 4 := fun t => c509 h t h1 _x29 _x38 h10 _x41
  have h12 : ¬ p true 0 5 := fun t => c505 h t h1 _x29 h2 _x41 h10
  have h13 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h11)
  have h14 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h12)
  exact c480 h h14 h13 h0 h8 _x11 h6
theorem c5576 (_x34 : ¬ p true 2 4) (_x41 : p true 4 6) (_x16 : ¬ p false 3 4) (_x24 : p true 0 3) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c5504 h t _x24 _x12 _x29 _x23 _x38)
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h2 : ¬ p false 0 6 := fun t => c5570 h t _x41 _x16 _x24 _x12 _x29 _x23 _x38
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c6 h h2 t)
  have h4 : ¬ p true 1 5 := fun t => c527 h h3 h0 t _x38 h1 _x41
  have h5 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h4)
  have h6 : ¬ p true 1 2 := fun t => c191 h h3 _x23 t _x29 h1 _x41
  have h7 : ¬ p true 4 5 := fun t => c507 h h3 h0 _x29 _x38 t _x41
  have h8 : p false 4 5 := Classical.byContradiction (fun t => c5560 h t _x24 _x12 _x29 _x23 _x38)
  have h9 : ¬ p true 2 6 := fun t => c5522 h t _x24 _x12 _x29 _x23 _x38
  have h10 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h9)
  have h11 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h12 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h13 : ¬ p false 1 6 := fun t => c5575 h t _x34 _x41 _x16 _x24 _x12 _x29 _x23 _x38
  have h14 : p true 1 6 := Classical.byContradiction (fun t => c11 h h13 t)
  have h15 : ¬ p true 2 3 := fun t => c189 h _x23 h0 h14 _x41 h1 t
  have h16 : ¬ p true 0 5 := fun t => c543 h t h0 h14 _x41 h1 _x38
  have h17 : ¬ p true 0 4 := fun t => c5564 h h14 h7 t _x41 h1 h9 h0 _x24 _x29 _x23 _x38
  have h18 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h16)
  have h19 : p true 5 6 := Classical.byContradiction (fun t => c1539 h h6 h15 _x34 h9 h16 h4 h7 t)
  have h20 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h17)
  have h21 : ¬ p false 4 6 := fun t => c488 h h18 h20 t h10 h11 h5
  have h22 : ¬ p false 1 3 := fun t => c136 h h18 h20 h12 _x12 t h5
  have h23 : ¬ p true 1 4 := fun t => c525 h _x24 h0 t _x41 h19 _x38
  have h24 : ¬ p false 0 3 := fun t => c116 h h20 t _x12 h11 h5 h8
  have h25 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h23)
  have h26 : ¬ p false 5 6 := fun t => c468 h h18 h20 h25 h11 h10 t
  have h27 : ¬ p false 3 5 := fun t => c130 h h18 h20 h25 h11 _x12 t
  exact c1724 h h24 h22 _x16 h27 h2 h13 h21 h26
theorem c5577 (_x41 : p true 4 6) (_x16 : ¬ p false 3 4) (_x24 : p true 0 3) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c5560 h t _x24 _x12 _x29 _x23 _x38)
  have h2 : ¬ p true 2 6 := fun t => c5522 h t _x24 _x12 _x29 _x23 _x38
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c5504 h t _x24 _x12 _x29 _x23 _x38)
  have h4 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h5 : ¬ p false 0 6 := fun t => c5570 h t _x41 _x16 _x24 _x12 _x29 _x23 _x38
  have h6 : p true 0 6 := Classical.byContradiction (fun t => c6 h h5 t)
  have h7 : ¬ p true 1 5 := fun t => c527 h h6 h3 t _x38 h0 _x41
  have h8 : ¬ p true 4 5 := fun t => c507 h h6 h3 _x29 _x38 t _x41
  have h9 : ¬ p true 2 5 := fun t => c647 h h6 _x23 t _x38 h0 _x41
  have h10 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h7)
  have h11 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h9)
  have h12 : p true 2 4 := Classical.byContradiction (fun t => c5576 h t _x41 _x16 _x24 _x12 _x29 _x23 _x38)
  have h13 : ¬ p true 3 6 := fun t => c165 h _x23 h3 _x29 t _x41 h12
  have h14 : ¬ p true 1 6 := fun t => c217 h _x24 _x23 h12 _x41 t _x29
  have h15 : ¬ p true 5 6 := fun t => c645 h _x24 _x23 h12 _x41 t _x38
  have h16 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h13)
  have h17 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h14)
  have h18 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h15)
  have h19 : ¬ p false 0 1 := fun t => c5392 h h12 h6 h2 h16 h8 t _x24 _x12 _x29 _x23 _x38
  have h20 : ¬ p false 4 6 := fun t => c750 h h10 h4 _x12 h16 t h1
  have h21 : ¬ p false 1 4 := fun t => c842 h h17 t h1 h11 _x12 h16
  have h22 : ¬ p false 2 4 := fun t => c858 h h17 h10 h1 t _x12 h16
  have h23 : p true 1 4 := Classical.byContradiction (fun t => c9 h h21 t)
  have h24 : ¬ p true 0 5 := fun t => c91 h t _x23 h12 h23 _x29 _x38
  have h25 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h24)
  have h26 : ¬ p false 0 3 := fun t => c356 h h25 t _x12 h4 h17 h18
  have h27 : ¬ p false 0 2 := fun t => c328 h h25 t _x12 h16 h17 h10
  exact c1030 h h19 h27 h26 h5 h21 h22 _x16 h20
theorem c5578 (_x6 : p false 0 6) (_x5 : p false 0 5) (_x39 : p true 3 6) (_x10 : p false 1 5) (_x41 : ¬ p true 4 6) (_x37 : p true 3 4) (_x19 : p false 4 5) (_x36 : ¬ p true 2 6) (_x22 : p true 0 1) (_x7 : p false 1 2) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h2 : ¬ p false 0 4 := fun t => c488 h _x5 t h0 h1 _x7 _x10
  have h3 : p true 0 4 := Classical.byContradiction (fun t => c4 h h2 t)
  have h4 : ¬ p false 2 4 := fun t => c490 h _x6 _x5 _x10 _x7 t h0
  have h5 : ¬ p false 1 4 := fun t => c498 h _x6 _x5 _x19 t _x7 h1
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c13 h h4 t)
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c9 h h5 t)
  have h8 : ¬ p true 4 5 := fun t => c45 h _x23 _x22 _x29 _x38 t h6
  have h9 : ¬ p true 1 5 := fun t => c65 h _x23 _x22 t _x38 _x37 h6
  have h10 : ¬ p true 2 5 := fun t => c43 h h3 _x22 _x29 _x38 t h6
  have h11 : ¬ p true 1 6 := fun t => c185 h _x23 _x22 t _x39 _x37 h6
  have h12 : ¬ p true 0 6 := fun t => c211 h t _x23 h6 h7 _x29 _x39
  have h13 : ¬ p true 0 5 := fun t => c91 h t _x23 h6 h7 _x29 _x38
  exact c1905 h h13 h9 h10 h8 h12 h11 _x36 _x41
theorem c5579 (_x11 : p false 1 6) (_x6 : ¬ p false 0 6) (_x1 : ¬ p false 0 1) (_x4 : ¬ p false 0 4) (_x5 : p false 0 5) (_x18 : ¬ p false 3 6) (_x8 : ¬ p false 1 3) (_x20 : p false 4 6) (_x16 : ¬ p false 3 4) (_x19 : p false 4 5) (_x7 : p false 1 2) (_x12 : p false 2 3) : False := by
  have h0 : ¬ p false 3 5 := fun t => c746 h _x11 _x7 _x12 t _x19 _x20
  have h1 : ¬ p false 0 2 := fun t => c438 h _x5 t _x7 _x11 _x20 _x19
  exact c978 h _x1 h1 _x4 _x6 _x8 _x16 h0 _x18
theorem c5580 (_x30 : p true 1 4) (_x42 : ¬ p true 5 6) (_x40 : ¬ p true 4 5) (_x34 : ¬ p true 2 4) (_x32 : p true 1 6) (_x27 : p true 0 6) (_x25 : p true 0 4) (_x39 : p true 3 6) (_x37 : p true 3 4) (_x36 : ¬ p true 2 6) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 1 5 := fun t => c599 h _x27 _x25 _x37 _x38 t _x32
  have h1 : ¬ p true 1 2 := fun t => c199 h _x25 _x23 t _x32 _x39 _x37
  have h2 : ¬ p true 0 5 := fun t => c617 h _x27 t _x38 _x37 _x30 _x32
  have h3 : ¬ p true 2 3 := fun t => c209 h _x25 _x23 t _x39 _x32 _x30
  exact c1539 h h1 h3 _x34 _x36 h2 h0 _x40 _x42
theorem c5581 (_x5 : p false 0 5) (_x10 : p false 1 5) (_x21 : p false 5 6) (_x16 : ¬ p false 3 4) (_x24 : p true 0 3) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c5560 h t _x24 _x12 _x29 _x23 _x38)
  have h1 : ¬ p true 4 6 := fun t => c5577 h t _x16 _x24 _x12 _x29 _x23 _x38
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h1)
  have h3 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h4 : ¬ p false 3 6 := fun t => c750 h _x10 h3 _x12 t h2 h0
  have h5 : p true 3 6 := Classical.byContradiction (fun t => c18 h h4 t)
  have h6 : ¬ p true 2 6 := fun t => c5522 h t _x24 _x12 _x29 _x23 _x38
  have h7 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h6)
  have h8 : ¬ p false 1 3 := fun t => c798 h _x10 t _x12 h7 h2 h0
  have h9 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h10 : p true 0 1 := Classical.byContradiction (fun t => c5504 h t _x24 _x12 _x29 _x23 _x38)
  have h11 : ¬ p false 0 4 := fun t => c488 h _x5 t h2 h7 h3 _x10
  have h12 : ¬ p false 0 1 := fun t => c390 h _x5 t h3 h7 h2 h0
  have h13 : p true 0 4 := Classical.byContradiction (fun t => c4 h h11 t)
  have h14 : ¬ p false 0 6 := fun t => c5578 h t _x5 h5 _x10 h1 h9 h0 h6 h10 h3 _x29 _x23 _x38
  have h15 : p true 0 6 := Classical.byContradiction (fun t => c6 h h14 t)
  have h16 : ¬ p false 1 6 := fun t => c5579 h t h14 h12 h11 _x5 h4 h8 h2 _x16 h0 h3 _x12
  have h17 : p true 1 6 := Classical.byContradiction (fun t => c11 h h16 t)
  have h18 : ¬ p true 2 4 := fun t => c185 h _x23 h10 h17 h5 h9 t
  have h19 : ¬ p true 4 5 := fun t => c541 h h13 h10 h17 h5 _x38 t
  have h20 : ¬ p true 5 6 := fun t => c547 h h13 h10 h17 t _x38 h9
  have h21 : ¬ p true 1 4 := fun t => c5580 h t h20 h19 h18 h17 h15 h13 h5 h9 h6 _x23 _x38
  have h22 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h21)
  have h23 : ¬ p false 3 5 := fun t => c846 h _x10 h22 h2 h7 _x12 t
  have h24 : ¬ p false 0 2 := fun t => c432 h _x5 t h3 h22 h2 _x21
  exact c978 h h12 h24 h11 h14 h8 _x16 h23 h4
theorem c5582 (_x6 : ¬ p false 0 6) (_x14 : p false 2 5) (_x32 : p true 1 6) (_x5 : ¬ p false 0 5) (_x10 : p false 1 5) (_x21 : p false 5 6) (_x20 : p false 4 6) (_x16 : ¬ p false 3 4) (_x19 : p false 4 5) (_x15 : p false 2 6) (_x7 : p false 1 2) (_x12 : p false 2 3) (_x38 : p true 3 5) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h1 : ¬ p false 3 6 := fun t => c750 h _x10 _x7 _x12 t _x20 _x19
  have h2 : ¬ p false 1 3 := fun t => c798 h _x10 t _x12 _x15 _x20 _x19
  have h3 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h5 : ¬ p true 1 4 := fun t => c617 h h4 h0 _x38 h3 t _x32
  have h6 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h5)
  have h7 : ¬ p false 3 5 := fun t => c846 h _x10 h6 _x20 _x15 _x12 t
  have h8 : p false 0 4 := Classical.byContradiction (fun t => c5571 h t h7 h6 _x5 h2 _x21 h1 _x6 _x16 _x19 _x15 _x7)
  have h9 : ¬ p false 0 1 := fun t => c408 h h8 t _x10 _x14 _x15 _x20
  have h10 : ¬ p false 0 2 := fun t => c436 h h8 t _x7 _x10 _x21 _x20
  exact c973 h h9 h10 _x5 _x6 h2 _x16 h7 h1
theorem c5583 (_x32 : p true 1 6) (_x5 : ¬ p false 0 5) (_x10 : p false 1 5) (_x21 : p false 5 6) (_x20 : p false 4 6) (_x16 : ¬ p false 3 4) (_x19 : p false 4 5) (_x15 : p false 2 6) (_x22 : p true 0 1) (_x7 : p false 1 2) (_x12 : p false 2 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h1 : ¬ p false 3 6 := fun t => c750 h _x10 _x7 _x12 t _x20 _x19
  have h2 : p true 3 6 := Classical.byContradiction (fun t => c18 h h1 t)
  have h3 : ¬ p false 1 3 := fun t => c798 h _x10 t _x12 _x15 _x20 _x19
  have h4 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h5 : ¬ p true 2 4 := fun t => c185 h _x23 _x22 _x32 h2 h4 t
  have h6 : ¬ p true 2 5 := fun t => c305 h _x23 _x22 _x32 h2 _x38 t
  have h7 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h5)
  have h8 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h6)
  have h9 : p false 0 6 := Classical.byContradiction (fun t => c5582 h t h8 _x32 _x5 _x10 _x21 _x20 _x16 _x19 _x15 _x7 _x12 _x38)
  have h10 : ¬ p false 0 4 := fun t => c474 h h9 t h7 _x7 _x10 _x21
  have h11 : ¬ p false 0 2 := fun t => c434 h h9 t _x7 _x10 _x19 _x20
  have h12 : ¬ p false 0 1 := fun t => c382 h h9 t _x7 h7 _x19 _x21
  have h13 : p true 0 4 := Classical.byContradiction (fun t => c4 h h10 t)
  have h14 : p false 3 5 := Classical.byContradiction (fun t => c983 h h12 h11 h10 _x5 h3 _x16 t h1)
  have h15 : ¬ p true 1 4 := fun t => c593 h h0 h13 t _x32 h2 _x38
  have h16 : ¬ p false 1 4 := fun t => c748 h t _x7 _x12 h14 _x21 _x20
  exact c9 h h16 h15
theorem c5584 (_x6 : p false 0 6) (_x17 : ¬ p false 3 5) (_x5 : ¬ p false 0 5) (_x18 : ¬ p false 3 6) (_x8 : ¬ p false 1 3) (_x10 : p false 1 5) (_x41 : ¬ p true 4 6) (_x16 : ¬ p false 3 4) (_x19 : p false 4 5) (_x36 : ¬ p true 2 6) (_x22 : p true 0 1) (_x7 : p false 1 2) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h2 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h4 : ¬ p false 0 4 := fun t => c482 h _x6 t _x19 _x10 _x7 h3
  have h5 : ¬ p false 0 2 := fun t => c434 h _x6 t _x7 _x10 _x19 h1
  have h6 : p false 0 1 := Classical.byContradiction (fun t => c983 h t h5 h4 _x5 _x8 _x16 _x17 _x18)
  have h7 : ¬ p false 2 4 := fun t => c410 h _x6 h6 _x10 _x19 t h3
  have h8 : p true 1 5 := Classical.byContradiction (fun t => c5435 h t h2 _x41 _x36 _x6 h0 _x19 h6 _x7 _x29 _x23 _x38)
  have h9 : p true 2 4 := Classical.byContradiction (fun t => c13 h h7 t)
  exact c65 h _x23 _x22 h8 _x38 h2 h9
theorem c5585 (_x4 : ¬ p false 0 4) (_x6 : ¬ p false 0 6) (_x17 : ¬ p false 3 5) (_x5 : ¬ p false 0 5) (_x18 : ¬ p false 3 6) (_x8 : ¬ p false 1 3) (_x10 : p false 1 5) (_x20 : p false 4 6) (_x16 : ¬ p false 3 4) (_x19 : p false 4 5) (_x15 : p false 2 6) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c968 h t _x4 _x5 _x6 _x8 _x16 _x17 _x18)
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c963 h t _x4 _x5 _x6 _x8 _x16 _x17 _x18)
  exact c412 h h1 h0 _x10 _x19 _x20 _x15
theorem c5586 (_x10 : p false 1 5) (_x21 : p false 5 6) (_x16 : ¬ p false 3 4) (_x24 : p true 0 3) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 4 6 := fun t => c5577 h t _x16 _x24 _x12 _x29 _x23 _x38
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h0)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c5560 h t _x24 _x12 _x29 _x23 _x38)
  have h3 : ¬ p true 2 6 := fun t => c5522 h t _x24 _x12 _x29 _x23 _x38
  have h4 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h3)
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c5504 h t _x24 _x12 _x29 _x23 _x38)
  have h6 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h7 : ¬ p false 1 3 := fun t => c798 h _x10 t _x12 h4 h1 h2
  have h8 : ¬ p false 3 6 := fun t => c750 h _x10 h6 _x12 t h1 h2
  have h9 : ¬ p false 0 5 := fun t => c5581 h t _x10 _x21 _x16 _x24 _x12 _x29 _x23 _x38
  have h10 : ¬ p true 1 6 := fun t => c5583 h t h9 _x10 _x21 h1 _x16 h2 h4 h5 h6 _x12 _x23 _x38
  have h11 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h10)
  have h12 : ¬ p false 3 5 := fun t => c746 h h11 h6 _x12 t h2 h1
  have h13 : ¬ p false 0 6 := fun t => c5584 h t h12 h9 h8 h7 _x10 h0 _x16 h2 h3 h5 h6 _x29 _x23 _x38
  have h14 : p false 0 4 := Classical.byContradiction (fun t => c5585 h t h13 h12 h9 h8 h7 _x10 h1 _x16 h2 h4)
  have h15 : ¬ p false 0 1 := fun t => c392 h h14 t h6 h4 _x21 h2
  have h16 : ¬ p false 0 2 := fun t => c436 h h14 t h6 _x10 _x21 h1
  exact c973 h h15 h16 h9 h13 h7 _x16 h12 h8
end A5.SevenCert
