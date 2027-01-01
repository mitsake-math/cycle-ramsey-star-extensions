import A5Seven056
namespace A5.SevenCert
variable {p : Coloring} (h : Bad p)
include h
theorem c12377 (_x9 : ¬ p false 1 4) (_x2 : p false 0 2) (_x5 : ¬ p false 0 5) (_x14 : ¬ p false 2 5) (_x4 : ¬ p false 0 4) (_x13 : ¬ p false 2 4) (_x15 : p false 2 6) (_x10 : ¬ p false 1 5) (_x1 : p false 0 1) (_x20 : ¬ p false 4 6) (_x8 : p false 1 3) : False := by
  have h0 : p false 3 5 := Classical.byContradiction (fun t => c1781 h _x4 _x9 _x13 _x20 _x5 _x10 _x14 t)
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c1780 h _x4 _x9 _x13 _x20 _x5 _x10 _x14 t)
  exact c280 h _x2 _x1 _x8 h0 h1 _x15
theorem c12378 (_x2 : p false 0 2) (_x5 : ¬ p false 0 5) (_x14 : ¬ p false 2 5) (_x4 : ¬ p false 0 4) (_x15 : p false 2 6) (_x16 : p false 3 4) (_x10 : ¬ p false 1 5) (_x1 : p false 0 1) (_x20 : ¬ p false 4 6) (_x8 : p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h3 : ¬ p false 2 4 := fun t => c158 h _x6 _x1 _x8 _x16 t _x15
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h5 : p false 1 4 := Classical.byContradiction (fun t => c12377 h t _x2 _x5 _x14 _x4 h3 _x15 _x10 _x1 _x20 _x8)
  have h6 : ¬ p false 2 3 := fun t => c170 h _x6 _x1 h5 _x16 t _x15
  have h7 : ¬ p false 3 6 := fun t => c172 h _x2 _x1 h5 _x16 t _x15
  have h8 : p true 2 3 := Classical.byContradiction (fun t => c12 h h6 t)
  have h9 : p true 3 6 := Classical.byContradiction (fun t => c18 h h7 t)
  exact c729 h h0 h2 h4 h9 h8 h1
theorem c12380 (_x12 : ¬ p false 2 3) (_x19 : ¬ p false 4 5) (_x2 : ¬ p false 0 2) (_x5 : ¬ p false 0 5) (_x14 : ¬ p false 2 5) (_x4 : ¬ p false 0 4) (_x13 : ¬ p false 2 4) (_x16 : p false 3 4) (_x10 : ¬ p false 1 5) (_x1 : p false 0 1) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x6 : p false 0 6) : False := by
  have h0 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h4 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h5 : ¬ p true 5 6 := fun t => c437 h h3 h4 h2 h1 t h0
  have h6 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h5)
  have h7 : p false 1 4 := Classical.byContradiction (fun t => c1484 h _x2 _x7 _x12 _x14 _x4 t _x19 _x20)
  have h8 : p false 3 5 := Classical.byContradiction (fun t => c1536 h _x2 _x7 _x12 _x13 _x5 _x10 t _x19)
  exact c514 h _x6 _x1 h7 _x16 h8 h6
theorem c12381 (_x24 : ¬ p true 0 3) (_x30 : p true 1 4) (_x42 : ¬ p true 5 6) (_x23 : p true 0 2) (_x32 : ¬ p true 1 6) (_x25 : p true 0 4) (_x36 : ¬ p true 2 6) (_x37 : ¬ p true 3 4) (_x31 : p true 1 5) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 2 3 := Classical.byContradiction (fun t => c1760 h _x24 _x29 t _x37 _x27 _x32 _x36 _x42)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c1750 h _x24 _x29 _x37 t _x27 _x32 _x36 _x42)
  exact c89 h _x25 _x23 h0 h1 _x31 _x30
theorem c12382 (_x5 : ¬ p false 0 5) (_x4 : ¬ p false 0 4) (_x36 : ¬ p true 2 6) (_x37 : ¬ p true 3 4) (_x10 : ¬ p false 1 5) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c12373 h t _x20 _x7 _x29 _x27)
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h4 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h5 : ¬ p false 2 5 := fun t => c12376 h t _x4 h4 h3 _x10 h2 _x20 _x7 h1 h0
  have h6 : p true 2 5 := Classical.byContradiction (fun t => c14 h h5 t)
  have h7 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h8 : ¬ p false 2 4 := fun t => c158 h h0 h2 h1 h3 t h4
  have h9 : p true 2 4 := Classical.byContradiction (fun t => c13 h h8 t)
  have h10 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h11 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h12 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h13 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h14 : ¬ p true 1 6 := fun t => c487 h h13 h7 h11 t h12 h6
  have h15 : ¬ p false 0 2 := fun t => c12378 h t _x5 h5 _x4 h4 h3 _x10 h2 _x20 h1 h0
  have h16 : p true 0 2 := Classical.byContradiction (fun t => c2 h h15 t)
  have h17 : ¬ p true 5 6 := fun t => c437 h h7 h16 h12 h10 t h11
  have h18 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h17)
  have h19 : ¬ p false 4 5 := fun t => c502 h h0 h2 h1 h3 t h18
  have h20 : p false 2 3 := Classical.byContradiction (fun t => c12380 h t h19 h15 _x5 h5 _x4 h8 h3 _x10 h2 _x20 _x7 h0)
  have h21 : ¬ p false 1 4 := fun t => c170 h h0 h2 t h3 h20 h4
  have h22 : p true 1 4 := Classical.byContradiction (fun t => c9 h h21 t)
  have h23 : p true 0 3 := Classical.byContradiction (fun t => c12381 h t h22 h17 h16 h14 h7 _x36 _x37 h10 _x29 _x27)
  have h24 : ¬ p true 2 3 := fun t => c119 h h13 h23 t h9 h22 h10
  have h25 : ¬ p true 3 5 := fun t => c127 h h7 h23 t h10 h12 h9
  exact c1740 h _x29 h24 _x37 h25 _x27 h14 _x36 h17
theorem c12383 (_x39 : ¬ p true 3 6) (_x26 : ¬ p true 0 5) (_x23 : ¬ p true 0 2) (_x22 : ¬ p true 0 1) (_x42 : p true 5 6) (_x30 : p true 1 4) (_x37 : ¬ p true 3 4) (_x41 : p true 4 6) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c998 h _x22 _x23 _x26 _x27 _x29 _x37 t _x39)
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c1000 h _x22 _x23 _x26 _x27 _x29 t _x37 _x39)
  exact c749 h _x30 _x28 h1 h0 _x42 _x41
theorem c12384 (_x12 : p false 2 3) (_x2 : p false 0 2) (_x5 : p false 0 5) (_x4 : ¬ p false 0 4) (_x15 : p false 2 6) (_x37 : ¬ p true 3 4) (_x10 : ¬ p false 1 5) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c12373 h t _x20 _x7 _x29 _x27)
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h4 : ¬ p false 2 5 := fun t => c12376 h t _x4 _x15 h3 _x10 h2 _x20 _x7 h1 h0
  have h5 : p true 2 5 := Classical.byContradiction (fun t => c14 h h4 t)
  have h6 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h7 : ¬ p false 2 4 := fun t => c158 h h0 h2 h1 h3 t _x15
  have h8 : p true 2 4 := Classical.byContradiction (fun t => c13 h h7 t)
  have h9 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h10 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h11 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h12 : ¬ p false 4 5 := fun t => c740 h h0 _x5 t h3 _x12 _x15
  have h13 : ¬ p false 1 4 := fun t => c170 h h0 h2 t h3 _x12 _x15
  have h14 : ¬ p false 5 6 := fun t => c6874 h _x12 _x2 _x4 _x7 h1 h7 _x5 _x10 h3 _x15 h12 t
  have h15 : p true 4 5 := Classical.byContradiction (fun t => c19 h h12 t)
  have h16 : p true 1 4 := Classical.byContradiction (fun t => c9 h h13 t)
  have h17 : p true 5 6 := Classical.byContradiction (fun t => c21 h h14 t)
  have h18 : p false 3 5 := Classical.byContradiction (fun t => c1777 h _x4 h13 h7 _x20 _x10 h4 t h14)
  have h19 : ¬ p true 0 1 := fun t => c389 h h6 t h11 h5 h17 h10
  have h20 : ¬ p true 0 2 := fun t => c437 h h6 t h11 h9 h17 h10
  have h21 : ¬ p false 1 6 := fun t => c338 h _x5 _x2 _x15 t h1 h18
  have h22 : p true 1 6 := Classical.byContradiction (fun t => c11 h h21 t)
  have h23 : ¬ p true 0 5 := fun t => c487 h t h6 h10 h22 h11 h5
  have h24 : p true 3 6 := Classical.byContradiction (fun t => c12383 h t h23 h20 h19 h17 h16 _x37 h10 h11 _x29 _x27)
  have h25 : p true 3 5 := Classical.byContradiction (fun t => c4260 h h24 h23 h20 h16 h10 h19 h11 _x37 h15 h5 t h17)
  exact c763 h h9 h11 h8 h10 h24 h25
theorem c12385 (_x42 : p true 5 6) (_x30 : p true 1 4) (_x33 : p true 2 3) (_x2 : p false 0 2) (_x5 : p false 0 5) (_x35 : p true 2 5) (_x25 : p true 0 4) (_x15 : p false 2 6) (_x37 : ¬ p true 3 4) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : ¬ p true 3 6 := fun t => c849 h _x31 _x30 _x41 t _x33 _x35
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : ¬ p true 0 1 := fun t => c389 h _x25 t _x28 _x35 _x42 _x41
  have h3 : ¬ p true 0 2 := fun t => c437 h _x25 t _x28 _x31 _x42 _x41
  have h4 : ¬ p true 3 5 := fun t => c749 h _x30 _x28 _x33 t _x42 _x41
  have h5 : p true 0 5 := Classical.byContradiction (fun t => c12383 h h0 t h3 h2 _x42 _x30 _x37 _x41 _x28 _x29 _x27)
  have h6 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h4)
  have h7 : ¬ p true 1 6 := fun t => c487 h h5 _x25 _x41 t _x28 _x35
  have h8 : ¬ p false 1 6 := fun t => c338 h _x5 _x2 _x15 t h1 h6
  exact c11 h h8 h7
theorem c12386 (_x30 : p true 1 4) (_x33 : p true 2 3) (_x2 : p false 0 2) (_x5 : p false 0 5) (_x35 : p true 2 5) (_x25 : p true 0 4) (_x36 : ¬ p true 2 6) (_x37 : ¬ p true 3 4) (_x31 : p true 1 5) (_x1 : p false 0 1) (_x41 : p true 4 6) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h4 : ¬ p false 2 4 := fun t => c158 h h2 _x1 h1 h0 t h3
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c13 h h4 t)
  have h6 : ¬ p true 3 6 := fun t => c849 h _x31 _x30 _x41 t _x33 _x35
  have h7 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h6)
  have h8 : ¬ p false 4 5 := fun t => c658 h _x5 _x2 h3 h7 h0 t
  have h9 : p true 4 5 := Classical.byContradiction (fun t => c19 h h8 t)
  have h10 : ¬ p true 5 6 := fun t => c12385 h t _x30 _x33 _x2 _x5 _x35 _x25 h3 _x37 _x31 _x41 _x28 _x29 _x27
  have h11 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h10)
  have h12 : ¬ p false 3 5 := fun t => c280 h _x2 _x1 h1 t h11 h3
  have h13 : p true 3 5 := Classical.byContradiction (fun t => c17 h h12 t)
  have h14 : ¬ p true 0 5 := fun t => c131 h t _x25 _x30 _x28 _x33 h13
  have h15 : ¬ p true 0 1 := fun t => c63 h _x25 t _x31 h13 _x33 h5
  have h16 : ¬ p true 0 2 := fun t => c89 h _x25 t _x33 h13 _x31 _x30
  have h17 : ¬ p true 1 6 := fun t => c747 h t _x28 _x33 h13 h9 _x41
  exact c3610 h h14 h16 h15 _x30 h6 h17 _x31 _x33 h10 _x36 _x35
theorem c12387 (_x2 : p false 0 2) (_x4 : ¬ p false 0 4) (_x36 : ¬ p true 2 6) (_x37 : ¬ p true 3 4) (_x10 : ¬ p false 1 5) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 0 5 := Classical.byContradiction (fun t => c12382 h t _x4 _x36 _x37 _x10 _x20 _x7 _x29 _x27)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c12373 h t _x20 _x7 _x29 _x27)
  have h4 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h6 : ¬ p false 2 5 := fun t => c12376 h t _x4 h5 h4 _x10 h3 _x20 _x7 h2 h1
  have h7 : p true 2 5 := Classical.byContradiction (fun t => c14 h h6 t)
  have h8 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h9 : ¬ p false 2 4 := fun t => c158 h h1 h3 h2 h4 t h5
  have h10 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h11 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h12 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h13 : ¬ p false 2 3 := fun t => c12384 h t _x2 h0 _x4 h5 _x37 _x10 _x20 _x7 _x29 _x27
  have h14 : p true 2 3 := Classical.byContradiction (fun t => c12 h h13 t)
  have h15 : ¬ p true 1 4 := fun t => c12386 h t h14 _x2 h0 h7 h8 _x36 _x37 h10 h3 h11 h12 _x29 _x27
  have h16 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h15)
  have h17 : ¬ p false 3 6 := fun t => c172 h _x2 h3 h16 h4 t h5
  have h18 : p true 3 6 := Classical.byContradiction (fun t => c18 h h17 t)
  have h19 : ¬ p false 4 5 := fun t => c11603 h h5 _x20 h17 h13 h16 h6 h3 _x2 _x7 t h9 h0
  have h20 : ¬ p true 4 5 := fun t => c751 h h10 h12 h14 h18 h11 t
  exact c19 h h19 h20
theorem c12388 (_x4 : ¬ p false 0 4) (_x36 : ¬ p true 2 6) (_x37 : ¬ p true 3 4) (_x10 : ¬ p false 1 5) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c12373 h t _x20 _x7 _x29 _x27)
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h8 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h9 : ¬ p false 2 5 := fun t => c12376 h t _x4 h0 h1 _x10 h3 _x20 _x7 h6 h7
  have h10 : p false 0 5 := Classical.byContradiction (fun t => c12382 h t _x4 _x36 _x37 _x10 _x20 _x7 _x29 _x27)
  have h11 : ¬ p false 0 2 := fun t => c12387 h t _x4 _x36 _x37 _x10 _x20 _x7 _x29 _x27
  have h12 : p true 0 2 := Classical.byContradiction (fun t => c2 h h11 t)
  have h13 : ¬ p true 5 6 := fun t => c437 h h8 h12 h5 h2 t h4
  have h14 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h13)
  have h15 : ¬ p false 2 3 := fun t => c276 h h10 h3 h6 t h0 h14
  have h16 : ¬ p false 4 5 := fun t => c502 h h7 h3 h6 h1 t h14
  have h17 : p true 2 3 := Classical.byContradiction (fun t => c12 h h15 t)
  have h18 : p false 1 4 := Classical.byContradiction (fun t => c1484 h h11 _x7 h15 h9 _x4 t h16 _x20)
  have h19 : p true 4 5 := Classical.byContradiction (fun t => c19 h h16 t)
  have h20 : ¬ p false 3 6 := fun t => c516 h h10 h3 h18 h1 t h14
  have h21 : ¬ p true 3 6 := fun t => c751 h h2 h5 h17 t h4 h19
  exact c18 h h20 h21
theorem c12389 (_x2 : p false 0 2) (_x39 : ¬ p true 3 6) (_x14 : p false 2 5) (_x4 : p false 0 4) (_x34 : p true 2 4) (_x15 : p false 2 6) (_x37 : ¬ p true 3 4) (_x1 : p false 0 1) (_x41 : p true 4 6) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h2 : ¬ p false 0 5 := fun t => c282 h t _x1 h0 h1 _x15 _x14
  have h3 : p true 0 5 := Classical.byContradiction (fun t => c5 h h2 t)
  have h4 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h5 : ¬ p false 4 5 := fun t => c40 h _x2 _x1 h0 h4 t _x14
  have h6 : ¬ p false 1 6 := fun t => c218 h _x4 _x2 _x15 t h0 h4
  have h7 : ¬ p false 5 6 := fun t => c284 h _x2 _x1 h0 h1 t _x14
  have h8 : p true 4 5 := Classical.byContradiction (fun t => c19 h h5 t)
  have h9 : p true 1 6 := Classical.byContradiction (fun t => c11 h h6 t)
  have h10 : p true 5 6 := Classical.byContradiction (fun t => c21 h h7 t)
  exact c4706 h _x34 _x28 _x41 h9 h10 _x39 h8 _x29 _x37 h3
theorem c12390 (_x14 : p false 2 5) (_x4 : p false 0 4) (_x15 : p false 2 6) (_x37 : ¬ p true 3 4) (_x10 : ¬ p false 1 5) (_x1 : p false 0 1) (_x41 : p true 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : ¬ p false 2 4 := fun t => c158 h _x6 _x1 h1 h0 t _x15
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c13 h h2 t)
  have h4 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h6 : ¬ p false 3 5 := fun t => c278 h _x6 _x1 h1 t _x14 _x15
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c17 h h6 t)
  have h8 : ¬ p true 3 6 := fun t => c763 h h4 h5 h3 _x41 t h7
  have h9 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h8)
  have h10 : ¬ p false 0 5 := fun t => c282 h t _x1 h1 h9 _x15 _x14
  have h11 : p true 0 5 := Classical.byContradiction (fun t => c5 h h10 t)
  have h12 : ¬ p false 0 2 := fun t => c12389 h t h8 _x14 _x4 h3 _x15 _x37 _x1 _x41 h5 _x29
  have h13 : p true 0 2 := Classical.byContradiction (fun t => c2 h h12 t)
  have h14 : ¬ p true 1 6 := fun t => c449 h h11 h13 h3 _x41 t h4
  have h15 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h14)
  have h16 : ¬ p false 4 5 := fun t => c420 h _x4 _x1 h15 _x15 _x14 t
  have h17 : ¬ p false 2 3 := fun t => c178 h _x4 _x1 h15 _x15 t h0
  exact c1536 h h12 _x7 h17 h2 h10 _x10 h6 h16
theorem c12391 (_x26 : p true 0 5) (_x32 : p true 1 6) (_x24 : p true 0 3) (_x35 : p true 2 5) (_x34 : p true 2 4) (_x37 : ¬ p true 3 4) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : ¬ p true 0 4 := fun t => c487 h _x26 t _x41 _x32 _x28 _x35
  have h1 : ¬ p true 3 6 := fun t => c703 h _x26 _x24 t _x41 _x34 _x35
  have h2 : ¬ p true 0 1 := fun t => c423 h _x26 t _x32 _x41 _x34 _x35
  have h3 : ¬ p true 0 2 := fun t => c449 h _x26 t _x34 _x41 _x32 _x31
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c1003 h h2 h3 h0 _x27 _x29 _x37 t h1)
  have h5 : p true 2 3 := Classical.byContradiction (fun t => c1005 h h2 h3 h0 _x27 _x29 t _x37 h1)
  exact c855 h _x32 _x31 h4 h5 _x34 _x41
theorem c12392 (_x25 : p true 0 4) (_x42 : p true 5 6) (_x39 : ¬ p true 3 6) (_x26 : ¬ p true 0 5) (_x24 : p true 0 3) (_x35 : p true 2 5) (_x34 : p true 2 4) (_x37 : ¬ p true 3 4) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : ¬ p true 3 5 := fun t => c127 h _x25 _x24 t _x31 _x28 _x34
  have h1 : ¬ p true 0 2 := fun t => c437 h _x25 t _x28 _x31 _x42 _x41
  have h2 : ¬ p true 0 1 := fun t => c389 h _x25 t _x28 _x35 _x42 _x41
  exact c998 h h2 h1 _x26 _x27 _x29 _x37 h0 _x39
theorem c12393 (_x22 : p true 0 1) (_x25 : ¬ p true 0 4) (_x42 : p true 5 6) (_x40 : p true 4 5) (_x39 : ¬ p true 3 6) (_x26 : ¬ p true 0 5) (_x24 : p true 0 3) (_x34 : p true 2 4) (_x37 : ¬ p true 3 4) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : ¬ p true 0 2 := fun t => c417 h t _x22 _x31 _x42 _x41 _x34
  have h1 : ¬ p true 2 3 := fun t => c67 h _x24 _x22 _x31 _x40 _x34 t
  exact c990 h h0 _x25 _x26 _x27 _x29 h1 _x37 _x39
theorem c12394 (_x42 : p true 5 6) (_x40 : p true 4 5) (_x30 : p true 1 4) (_x39 : ¬ p true 3 6) (_x32 : p true 1 6) (_x24 : p true 0 3) (_x35 : p true 2 5) (_x34 : p true 2 4) (_x37 : ¬ p true 3 4) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : ¬ p true 0 5 := fun t => c12391 h t _x32 _x24 _x35 _x34 _x37 _x31 _x41 _x28 _x29 _x27
  have h1 : ¬ p true 0 4 := fun t => c12392 h t _x42 _x39 h0 _x24 _x35 _x34 _x37 _x31 _x41 _x28 _x29 _x27
  have h2 : ¬ p true 0 1 := fun t => c12393 h t h1 _x42 _x40 _x39 h0 _x24 _x34 _x37 _x31 _x41 _x29 _x27
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c3314 h h0 h1 h2 _x39 _x30 _x31 _x37 _x41 t _x29 _x35)
  have h4 : p true 2 3 := Classical.byContradiction (fun t => c3298 h h0 h1 h2 t _x41 _x31 _x39 _x30 _x37 _x29 _x35)
  exact c855 h _x32 _x31 h3 h4 _x34 _x41
theorem c12395 (_x39 : ¬ p true 3 6) (_x2 : p false 0 2) (_x35 : p true 2 5) (_x4 : p false 0 4) (_x15 : p false 2 6) (_x37 : ¬ p true 3 4) (_x31 : p true 1 5) (_x1 : p false 0 1) (_x41 : p true 4 6) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h3 : ¬ p false 2 4 := fun t => c158 h h2 _x1 h1 h0 t _x15
  have h4 : p true 2 4 := Classical.byContradiction (fun t => c13 h h3 t)
  have h5 : ¬ p false 0 3 := fun t => c4853 h h4 _x4 t _x2 _x1
  have h6 : p true 0 3 := Classical.byContradiction (fun t => c3 h h5 t)
  have h7 : ¬ p false 1 6 := fun t => c218 h _x4 _x2 _x15 t h1 h0
  have h8 : p true 1 6 := Classical.byContradiction (fun t => c11 h h7 t)
  have h9 : ¬ p true 0 5 := fun t => c12391 h t h8 h6 _x35 h4 _x37 _x31 _x41 _x28 _x29 _x27
  have h10 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h9)
  have h11 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h12 : ¬ p false 1 4 := fun t => c172 h _x2 _x1 t h0 h11 _x15
  have h13 : ¬ p false 4 5 := fun t => c658 h h10 _x2 _x15 h11 h0 t
  have h14 : p true 1 4 := Classical.byContradiction (fun t => c9 h h12 t)
  have h15 : p true 4 5 := Classical.byContradiction (fun t => c19 h h13 t)
  have h16 : ¬ p true 5 6 := fun t => c12394 h t h15 h14 _x39 h8 h6 _x35 h4 _x37 _x31 _x41 _x28 _x29 _x27
  have h17 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h16)
  have h18 : ¬ p false 2 3 := fun t => c276 h h10 _x1 h1 t _x15 h17
  have h19 : ¬ p false 3 5 := fun t => c666 h _x4 _x2 _x15 h17 t h0
  have h20 : p true 2 3 := Classical.byContradiction (fun t => c12 h h18 t)
  have h21 : p true 3 5 := Classical.byContradiction (fun t => c17 h h19 t)
  exact c747 h h8 _x28 h20 h21 h15 _x41
theorem c12396 (_x2 : p false 0 2) (_x14 : ¬ p false 2 5) (_x4 : p false 0 4) (_x15 : p false 2 6) (_x37 : ¬ p true 3 4) (_x31 : p true 1 5) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c12373 h t _x20 _x7 _x29 _x27)
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h5 : ¬ p false 2 4 := fun t => c158 h h4 h1 h3 h2 t _x15
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c13 h h5 t)
  have h7 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h8 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h9 : ¬ p false 0 3 := fun t => c4853 h h6 _x4 t _x2 h1
  have h10 : ¬ p false 1 6 := fun t => c218 h _x4 _x2 _x15 t h3 h2
  have h11 : p true 0 3 := Classical.byContradiction (fun t => c3 h h9 t)
  have h12 : p true 1 6 := Classical.byContradiction (fun t => c11 h h10 t)
  have h13 : ¬ p true 0 5 := fun t => c12391 h t h12 h11 h0 h6 _x37 _x31 h7 h8 _x29 _x27
  have h14 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h13)
  have h15 : p true 3 6 := Classical.byContradiction (fun t => c12395 h t _x2 h0 _x4 _x15 _x37 _x31 h1 h7 h8 _x29 _x27)
  have h16 : ¬ p true 0 1 := fun t => c149 h h11 t h8 h6 h7 h15
  have h17 : ¬ p true 3 5 := fun t => c763 h _x31 h8 h6 h7 h15 t
  have h18 : ¬ p true 0 4 := fun t => c247 h t h11 h15 h12 h8 h6
  have h19 : ¬ p true 0 2 := fun t => c333 h h11 t h0 _x31 h12 h15
  have h20 : p true 2 3 := Classical.byContradiction (fun t => c996 h h16 h18 h13 _x27 _x29 t _x37 h17)
  have h21 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h17)
  have h22 : ¬ p true 4 5 := fun t => c751 h _x31 h8 h20 h15 h7 t
  have h23 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h22)
  have h24 : ¬ p false 2 3 := fun t => c740 h h4 h14 h23 h2 t _x15
  exact c12117 h h19 h13 h17 h23 h10 h18 _x14 _x4 h14 h24 h21 _x31 _x20 _x7 _x29 _x27
theorem c12397 (_x21 : p false 5 6) (_x12 : ¬ p false 2 3) (_x11 : p false 1 6) (_x5 : ¬ p false 0 5) (_x2 : ¬ p false 0 2) (_x4 : p false 0 4) (_x13 : ¬ p false 2 4) (_x16 : p false 3 4) (_x10 : ¬ p false 1 5) (_x1 : p false 0 1) (_x7 : ¬ p false 1 2) (_x8 : p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p false 4 5 := fun t => c502 h _x6 _x1 _x8 _x16 t _x21
  have h1 : ¬ p false 3 5 := fun t => c546 h _x4 _x1 _x11 _x21 t _x16
  exact c1536 h _x2 _x7 _x12 _x13 _x5 _x10 h1 h0
theorem c12398 (_x12 : ¬ p false 2 3) (_x11 : p false 1 6) (_x6 : p false 0 6) (_x5 : ¬ p false 0 5) (_x2 : ¬ p false 0 2) (_x4 : p false 0 4) (_x13 : ¬ p false 2 4) (_x16 : p false 3 4) (_x10 : ¬ p false 1 5) (_x1 : p false 0 1) (_x7 : ¬ p false 1 2) (_x8 : p false 1 3) : False := by
  have h0 : ¬ p false 5 6 := fun t => c12397 h t _x12 _x11 _x5 _x2 _x4 _x13 _x16 _x10 _x1 _x7 _x8 _x6
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c1535 h _x2 _x7 _x12 _x13 _x5 _x10 t h0)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c1534 h _x2 _x7 _x12 _x13 _x5 _x10 t h0)
  exact c604 h _x6 _x4 h2 h1 _x8 _x11
theorem c12399 (_x5 : ¬ p false 0 5) (_x2 : ¬ p false 0 2) (_x4 : p false 0 4) (_x15 : p false 2 6) (_x16 : p false 3 4) (_x10 : ¬ p false 1 5) (_x1 : p false 0 1) (_x41 : p true 4 6) (_x7 : ¬ p false 1 2) (_x8 : p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h1 : ¬ p false 2 4 := fun t => c158 h _x6 _x1 _x8 _x16 t _x15
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c13 h h1 t)
  have h3 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h4 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h5 : ¬ p true 1 6 := fun t => c449 h h4 h0 h2 _x41 t h3
  have h6 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h5)
  have h7 : ¬ p false 2 3 := fun t => c178 h _x4 _x1 h6 _x15 t _x16
  exact c12398 h h7 h6 _x6 _x5 _x2 _x4 h1 _x16 _x10 _x1 _x7 _x8
theorem c12400 (_x39 : ¬ p true 3 6) (_x26 : ¬ p true 0 5) (_x22 : ¬ p true 0 1) (_x25 : ¬ p true 0 4) (_x32 : p true 1 6) (_x30 : p true 1 4) (_x35 : p true 2 5) (_x34 : p true 2 4) (_x37 : ¬ p true 3 4) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x29 : ¬ p true 1 3) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c3314 h _x26 _x25 _x22 _x39 _x30 _x31 _x37 _x41 t _x29 _x35)
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c3298 h _x26 _x25 _x22 t _x41 _x31 _x39 _x30 _x37 _x29 _x35)
  exact c855 h _x32 _x31 h0 h1 _x34 _x41
theorem c12401 (_x12 : p false 2 3) (_x5 : p false 0 5) (_x23 : p true 0 2) (_x35 : p true 2 5) (_x4 : p false 0 4) (_x15 : p false 2 6) (_x37 : ¬ p true 3 4) (_x31 : p true 1 5) (_x1 : p false 0 1) (_x41 : p true 4 6) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : ¬ p false 2 4 := fun t => c158 h _x6 _x1 h1 h0 t _x15
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c13 h h2 t)
  have h4 : ¬ p false 5 6 := fun t => c716 h _x5 _x4 h0 _x12 _x15 t
  have h5 : ¬ p false 1 4 := fun t => c252 h _x6 _x4 t h1 _x12 _x15
  have h6 : ¬ p false 4 5 := fun t => c740 h _x6 _x5 t h0 _x12 _x15
  have h7 : ¬ p false 1 6 := fun t => c178 h _x4 _x1 t _x15 _x12 h0
  have h8 : p true 5 6 := Classical.byContradiction (fun t => c21 h h4 t)
  have h9 : p true 1 4 := Classical.byContradiction (fun t => c9 h h5 t)
  have h10 : p true 4 5 := Classical.byContradiction (fun t => c19 h h6 t)
  have h11 : p true 1 6 := Classical.byContradiction (fun t => c11 h h7 t)
  have h12 : ¬ p true 0 4 := fun t => c441 h t _x23 _x28 h11 h8 h10
  have h13 : ¬ p true 0 1 := fun t => c405 h _x23 t h9 _x41 h8 _x35
  have h14 : ¬ p true 0 5 := fun t => c433 h t _x23 _x28 h9 _x41 h8
  have h15 : p true 3 6 := Classical.byContradiction (fun t => c12400 h t h14 h13 h12 h11 h9 _x35 h3 _x37 _x31 _x41 _x29)
  have h16 : ¬ p true 3 5 := fun t => c763 h _x31 _x28 h3 _x41 h15 t
  have h17 : ¬ p true 2 3 := fun t => c751 h _x31 _x28 t h15 _x41 h10
  exact c3310 h h14 h12 h13 h17 h9 _x31 _x37 _x41 h16 _x29 _x35
theorem c12402 (_x32 : p true 1 6) (_x39 : ¬ p true 3 6) (_x33 : p true 2 3) (_x23 : p true 0 2) (_x35 : p true 2 5) (_x34 : p true 2 4) (_x37 : ¬ p true 3 4) (_x31 : p true 1 5) (_x1 : p false 0 1) (_x41 : p true 4 6) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h3 : ¬ p true 0 5 := fun t => c449 h t _x23 _x34 _x41 _x32 _x31
  have h4 : ¬ p true 0 4 := fun t => c453 h t _x23 _x35 _x31 _x32 _x41
  have h5 : ¬ p true 3 5 := fun t => c855 h _x32 _x31 t _x33 _x34 _x41
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c993 h t h4 h3 _x27 _x29 _x37 h5 _x39)
  have h7 : ¬ p true 5 6 := fun t => c417 h _x23 h6 _x31 t _x41 _x34
  have h8 : ¬ p true 4 5 := fun t => c425 h _x23 h6 _x32 _x41 t _x35
  have h9 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h7)
  have h10 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h8)
  exact c502 h h2 _x1 h1 h0 h10 h9
theorem c12403 (_x39 : ¬ p true 3 6) (_x36 : ¬ p true 2 6) (_x37 : ¬ p true 3 4) (_x10 : ¬ p false 1 5) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c12373 h t _x20 _x7 _x29 _x27)
  have h4 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h6 : p false 0 4 := Classical.byContradiction (fun t => c12388 h t _x36 _x37 _x10 _x20 _x7 _x29 _x27)
  have h7 : ¬ p false 2 5 := fun t => c12390 h t h6 h5 _x37 _x10 h3 h2 _x7 _x29 h0
  have h8 : p true 2 5 := Classical.byContradiction (fun t => c14 h h7 t)
  have h9 : ¬ p false 0 2 := fun t => c12396 h t h7 h6 h5 _x37 h4 _x20 _x7 _x29 _x27
  have h10 : p true 0 2 := Classical.byContradiction (fun t => c2 h h9 t)
  have h11 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h12 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h13 : p false 0 5 := Classical.byContradiction (fun t => c12399 h t h9 h6 h5 h12 _x10 h3 h2 _x7 h11 h0)
  have h14 : ¬ p false 2 3 := fun t => c12401 h t h13 h10 h8 h6 h5 _x37 h4 h3 h2 h1 _x29 h0
  have h15 : p true 2 3 := Classical.byContradiction (fun t => c12 h h14 t)
  have h16 : ¬ p false 2 4 := fun t => c158 h h0 h3 h11 h12 t h5
  have h17 : p true 2 4 := Classical.byContradiction (fun t => c13 h h16 t)
  have h18 : ¬ p true 1 6 := fun t => c12402 h t _x39 h15 h10 h8 h17 _x37 h4 h3 h2 _x29 _x27
  have h19 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h18)
  have h20 : ¬ p false 4 5 := fun t => c620 h h0 h13 t h12 h11 h19
  have h21 : ¬ p false 5 6 := fun t => c596 h h13 h6 h12 h11 h19 t
  have h22 : p false 3 5 := Classical.byContradiction (fun t => c1532 h h9 _x7 h14 h16 _x10 t h20 h21)
  have h23 : p true 5 6 := Classical.byContradiction (fun t => c21 h h21 t)
  have h24 : ¬ p true 0 1 := fun t => c12108 h h19 _x36 h8 h6 h13 h15 h22 h4 t h2 h1 h11 _x27
  have h25 : ¬ p false 1 4 := fun t => c616 h h0 h13 h22 h12 t h19
  have h26 : ¬ p true 0 4 := fun t => c437 h t h10 h1 h4 h23 h2
  have h27 : p true 1 4 := Classical.byContradiction (fun t => c9 h h25 t)
  have h28 : ¬ p true 0 5 := fun t => c433 h t h10 h1 h27 h2 h23
  have h29 : p true 3 5 := Classical.byContradiction (fun t => c3314 h h28 h26 h24 _x39 h27 h4 _x37 h2 t _x29 h8)
  exact c749 h h27 h1 h15 h29 h23 h2
theorem c12404 (_x36 : ¬ p true 2 6) (_x37 : ¬ p true 3 4) (_x10 : ¬ p false 1 5) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c12373 h t _x20 _x7 _x29 _x27)
  have h3 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h7 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h8 : ¬ p false 2 4 := fun t => c158 h h6 h2 h5 h0 t h7
  have h9 : p false 0 4 := Classical.byContradiction (fun t => c12388 h t _x36 _x37 _x10 _x20 _x7 _x29 _x27)
  have h10 : ¬ p false 2 5 := fun t => c12390 h t h9 h7 _x37 _x10 h2 h3 _x7 _x29 h6
  have h11 : p true 2 5 := Classical.byContradiction (fun t => c14 h h10 t)
  have h12 : ¬ p false 0 2 := fun t => c12396 h t h10 h9 h7 _x37 h1 _x20 _x7 _x29 _x27
  have h13 : p true 0 2 := Classical.byContradiction (fun t => c2 h h12 t)
  have h14 : p false 0 5 := Classical.byContradiction (fun t => c12399 h t h12 h9 h7 h0 _x10 h2 h3 _x7 h5 h6)
  have h15 : ¬ p false 2 3 := fun t => c12401 h t h14 h13 h11 h9 h7 _x37 h1 h2 h3 h4 _x29 h6
  have h16 : p true 2 3 := Classical.byContradiction (fun t => c12 h h15 t)
  have h17 : p true 3 6 := Classical.byContradiction (fun t => c12403 h t _x36 _x37 _x10 _x20 _x7 _x29 _x27)
  have h18 : ¬ p true 4 5 := fun t => c751 h h1 h4 h16 h17 h3 t
  have h19 : ¬ p true 1 4 := fun t => c849 h h1 t h3 h17 h16 h11
  have h20 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h18)
  have h21 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h19)
  have h22 : ¬ p false 5 6 := fun t => c502 h h6 h2 h5 h0 h20 t
  have h23 : ¬ p false 1 6 := fun t => c620 h h6 h14 h20 h0 h5 t
  have h24 : ¬ p false 3 6 := fun t => c618 h h6 h14 h20 h21 h5 t
  exact c1582 h h12 _x7 h15 h8 h23 h24 _x20 h22
theorem c12405 (_x12 : p false 2 3) (_x40 : p true 4 5) (_x14 : p false 2 5) (_x25 : p true 0 4) (_x36 : p true 2 6) (_x37 : ¬ p true 3 4) (_x31 : p true 1 5) (_x1 : p false 0 1) (_x41 : p true 4 6) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : ¬ p true 0 5 := fun t => c489 h t _x25 _x41 _x36 _x28 _x31
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h0)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h4 : ¬ p false 2 4 := fun t => c38 h h1 _x1 h2 h3 t _x14
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c13 h h4 t)
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h7 : ¬ p false 5 6 := fun t => c274 h h6 _x1 h2 _x12 _x14 t
  have h8 : ¬ p false 1 4 := fun t => c50 h h1 _x1 t h3 _x12 _x14
  have h9 : p true 5 6 := Classical.byContradiction (fun t => c21 h h7 t)
  have h10 : p true 1 4 := Classical.byContradiction (fun t => c9 h h8 t)
  have h11 : ¬ p true 0 1 := fun t => c393 h _x25 t _x28 _x36 h9 _x40
  have h12 : ¬ p true 0 2 := fun t => c437 h _x25 t _x28 _x31 h9 _x41
  have h13 : p true 3 6 := Classical.byContradiction (fun t => c12383 h t h0 h12 h11 h9 h10 _x37 _x41 _x28 _x29 _x27)
  have h14 : ¬ p true 3 5 := fun t => c763 h _x31 _x28 h5 _x41 h13 t
  have h15 : ¬ p true 2 3 := fun t => c751 h _x31 _x28 t h13 _x41 _x40
  exact c1001 h h11 h12 h0 _x27 _x29 h15 _x37 h14
theorem c12406 (_x14 : p false 2 5) (_x2 : p false 0 2) (_x4 : ¬ p false 0 4) (_x37 : ¬ p true 3 4) (_x10 : ¬ p false 1 5) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c12404 h t _x37 _x10 _x20 _x7 _x29 _x27)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h3 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h5 : ¬ p true 0 5 := fun t => c489 h t h4 h3 h0 h1 h2
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h5)
  have h7 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h8 : p false 0 1 := Classical.byContradiction (fun t => c12373 h t _x20 _x7 _x29 _x27)
  have h9 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h10 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h11 : ¬ p false 2 6 := fun t => c12376 h _x14 _x4 t h7 _x10 h8 _x20 _x7 h9 h10
  have h12 : ¬ p false 2 4 := fun t => c38 h h6 h8 h9 h7 t _x14
  have h13 : ¬ p false 4 5 := fun t => c40 h _x2 h8 h9 h7 t _x14
  have h14 : p true 4 5 := Classical.byContradiction (fun t => c19 h h13 t)
  have h15 : ¬ p false 2 3 := fun t => c12405 h t h14 _x14 h4 h0 _x37 h2 h8 h3 h1 _x29 _x27
  have h16 : p true 2 3 := Classical.byContradiction (fun t => c12 h h15 t)
  have h17 : ¬ p true 3 6 := fun t => c751 h h2 h1 h16 t h3 h14
  have h18 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h17)
  have h19 : ¬ p false 5 6 := fun t => c284 h _x2 h8 h9 h18 t _x14
  have h20 : p true 5 6 := Classical.byContradiction (fun t => c21 h h19 t)
  have h21 : p false 3 5 := Classical.byContradiction (fun t => c1512 h _x7 h15 h12 h11 _x10 t h13 h19)
  have h22 : ¬ p true 0 1 := fun t => c393 h h4 t h1 h0 h20 h14
  have h23 : ¬ p true 0 2 := fun t => c437 h h4 t h1 h2 h20 h3
  have h24 : ¬ p false 1 4 := fun t => c52 h _x2 h8 t h7 h21 _x14
  have h25 : ¬ p true 1 4 := fun t => c12383 h h17 h5 h23 h22 h20 t _x37 h3 h1 _x29 _x27
  exact c9 h h24 h25
theorem c12407 (_x23 : ¬ p true 0 2) (_x40 : p true 4 5) (_x39 : ¬ p true 3 6) (_x15 : ¬ p false 2 6) (_x22 : ¬ p true 0 1) (_x14 : ¬ p false 2 5) (_x2 : p false 0 2) (_x26 : ¬ p true 0 5) (_x25 : p true 0 4) (_x37 : ¬ p true 3 4) (_x31 : p true 1 5) (_x1 : p false 0 1) (_x20 : ¬ p false 4 6) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 2 3 := Classical.byContradiction (fun t => c1000 h _x22 _x23 _x26 _x27 _x29 t _x37 _x39)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c998 h _x22 _x23 _x26 _x27 _x29 _x37 t _x39)
  have h2 : ¬ p true 0 3 := fun t => c117 h _x25 t h0 _x28 _x31 _x40
  have h3 : ¬ p false 0 3 := fun t => c4960 h h1 _x20 _x14 _x15 t _x2 _x1
  exact c3 h h3 h2
theorem c12408 (_x40 : p true 4 5) (_x39 : ¬ p true 3 6) (_x15 : ¬ p false 2 6) (_x12 : p false 2 3) (_x14 : ¬ p false 2 5) (_x2 : p false 0 2) (_x25 : p true 0 4) (_x36 : p true 2 6) (_x37 : ¬ p true 3 4) (_x31 : p true 1 5) (_x1 : p false 0 1) (_x20 : ¬ p false 4 6) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : ¬ p true 0 1 := fun t => c409 h _x25 t _x31 h1 _x36 h0
  have h3 : ¬ p true 0 5 := fun t => c489 h t _x25 h0 _x36 _x28 _x31
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h6 : p true 0 2 := Classical.byContradiction (fun t => c12407 h t _x40 _x39 _x15 h2 _x14 _x2 h3 _x25 _x37 _x31 _x1 _x20 _x28 _x29 _x27)
  have h7 : ¬ p true 1 6 := fun t => c461 h _x25 h6 _x36 t _x31 _x40
  have h8 : ¬ p true 5 6 := fun t => c437 h _x25 h6 _x28 _x31 t h0
  have h9 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h7)
  have h10 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h8)
  exact c324 h h4 _x2 _x12 h5 h9 h10
theorem c12409 (_x39 : ¬ p true 3 6) (_x15 : ¬ p false 2 6) (_x12 : p false 2 3) (_x14 : ¬ p false 2 5) (_x2 : p false 0 2) (_x25 : p true 0 4) (_x36 : p true 2 6) (_x37 : ¬ p true 3 4) (_x31 : p true 1 5) (_x1 : p false 0 1) (_x20 : ¬ p false 4 6) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : ¬ p true 0 1 := fun t => c409 h _x25 t _x31 h1 _x36 h0
  have h3 : ¬ p true 0 5 := fun t => c489 h t _x25 h0 _x36 _x28 _x31
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h5 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h8 : ¬ p true 4 5 := fun t => c12408 h t _x39 _x15 _x12 _x14 _x2 _x25 _x36 _x37 _x31 _x1 _x20 _x28 _x29 _x27
  have h9 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h8)
  have h10 : ¬ p false 5 6 := fun t => c502 h h7 _x1 h6 h5 h9 t
  have h11 : ¬ p false 1 4 := fun t => c82 h h4 _x2 _x12 h6 t h9
  have h12 : p true 5 6 := Classical.byContradiction (fun t => c21 h h10 t)
  have h13 : p true 1 4 := Classical.byContradiction (fun t => c9 h h11 t)
  have h14 : ¬ p true 0 2 := fun t => c437 h _x25 t _x28 _x31 h12 h0
  exact c12383 h _x39 h3 h14 h2 h12 h13 _x37 h0 _x28 _x29 _x27
theorem c12410 (_x40 : p true 4 5) (_x15 : ¬ p false 2 6) (_x12 : p false 2 3) (_x14 : ¬ p false 2 5) (_x2 : p false 0 2) (_x25 : p true 0 4) (_x36 : p true 2 6) (_x37 : ¬ p true 3 4) (_x31 : p true 1 5) (_x1 : p false 0 1) (_x20 : ¬ p false 4 6) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 3 6 := Classical.byContradiction (fun t => c12409 h t _x15 _x12 _x14 _x2 _x25 _x36 _x37 _x31 _x1 _x20 _x28 _x29 _x27)
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : ¬ p true 0 1 := fun t => c409 h _x25 t _x31 h2 _x36 h1
  have h4 : ¬ p true 0 5 := fun t => c489 h t _x25 h1 _x36 _x28 _x31
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h4)
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h7 : ¬ p true 2 3 := fun t => c751 h _x31 _x28 t h0 h1 _x40
  have h8 : ¬ p true 0 3 := fun t => c701 h _x25 t h0 _x36 h2 _x40
  have h9 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h8)
  have h10 : ¬ p true 3 5 := fun t => c4960 h t _x20 _x14 _x15 h9 _x2 _x1
  have h11 : p true 0 2 := Classical.byContradiction (fun t => c1001 h h3 t h4 _x27 _x29 h7 _x37 h10)
  have h12 : ¬ p true 1 6 := fun t => c461 h _x25 h11 _x36 t _x31 _x40
  have h13 : ¬ p true 5 6 := fun t => c437 h _x25 h11 _x28 _x31 t h1
  have h14 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h12)
  have h15 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h13)
  exact c324 h h5 _x2 _x12 h6 h14 h15
theorem c12411 (_x12 : p false 2 3) (_x2 : p false 0 2) (_x4 : ¬ p false 0 4) (_x37 : ¬ p true 3 4) (_x10 : ¬ p false 1 5) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c12404 h t _x37 _x10 _x20 _x7 _x29 _x27)
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h3 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h4 : ¬ p false 2 5 := fun t => c12406 h t _x2 _x4 _x37 _x10 _x20 _x7 _x29 _x27
  have h5 : p true 2 5 := Classical.byContradiction (fun t => c14 h h4 t)
  have h6 : ¬ p true 0 1 := fun t => c409 h h3 t h2 h5 h1 h0
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h8 : ¬ p true 0 5 := fun t => c489 h t h3 h0 h1 h7 h2
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h8)
  have h10 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h11 : p false 0 1 := Classical.byContradiction (fun t => c12373 h t _x20 _x7 _x29 _x27)
  have h12 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h13 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h14 : ¬ p false 2 6 := fun t => c12384 h _x12 _x2 h9 _x4 t _x37 _x10 _x20 _x7 _x29 _x27
  have h15 : p true 3 6 := Classical.byContradiction (fun t => c12409 h t h14 _x12 h4 _x2 h3 h1 _x37 h2 h11 _x20 h7 _x29 _x27)
  have h16 : ¬ p true 4 5 := fun t => c12410 h t h14 _x12 h4 _x2 h3 h1 _x37 h2 h11 _x20 h7 _x29 _x27
  have h17 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h16)
  have h18 : ¬ p false 2 4 := fun t => c34 h h9 h11 h12 _x12 t h17
  have h19 : ¬ p false 1 6 := fun t => c620 h h13 h9 h17 h10 h12 t
  have h20 : ¬ p false 1 4 := fun t => c82 h h9 _x2 _x12 h12 t h17
  have h21 : p true 2 4 := Classical.byContradiction (fun t => c13 h h18 t)
  have h22 : p true 1 6 := Classical.byContradiction (fun t => c11 h h19 t)
  have h23 : p true 1 4 := Classical.byContradiction (fun t => c9 h h20 t)
  have h24 : ¬ p true 3 5 := fun t => c763 h h2 h7 h21 h0 h15 t
  have h25 : ¬ p true 2 3 := fun t => c849 h h2 h23 h0 h15 t h5
  exact c3366 h h6 h25 h2 _x37 h0 h23 h24 _x29 h22 h21 h1 h5
theorem c12412 (_x15 : p false 2 6) (_x18 : p false 3 6) (_x33 : p true 2 3) (_x35 : p true 2 5) (_x2 : p false 0 2) (_x25 : p true 0 4) (_x36 : p true 2 6) (_x37 : ¬ p true 3 4) (_x31 : p true 1 5) (_x1 : p false 0 1) (_x41 : p true 4 6) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : ¬ p true 0 5 := fun t => c489 h t _x25 _x41 _x36 _x28 _x31
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h0)
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : ¬ p false 1 4 := fun t => c172 h _x2 _x1 t h2 _x18 _x15
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c9 h h4 t)
  have h6 : ¬ p true 3 5 := fun t => c847 h _x31 h5 _x41 _x36 _x33 t
  have h7 : ¬ p true 5 6 := fun t => c12385 h t h5 _x33 _x2 h1 _x35 _x25 _x15 _x37 _x31 _x41 _x28 _x29 _x27
  have h8 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h6)
  have h9 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h7)
  exact c280 h _x2 _x1 h3 h8 h9 _x15
theorem c12413 (_x19 : ¬ p false 4 5) (_x15 : ¬ p false 2 6) (_x39 : ¬ p true 3 6) (_x12 : ¬ p false 2 3) (_x22 : ¬ p true 0 1) (_x14 : ¬ p false 2 5) (_x2 : p false 0 2) (_x26 : ¬ p true 0 5) (_x4 : ¬ p false 0 4) (_x37 : ¬ p true 3 4) (_x31 : p true 1 5) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h4 : p false 0 1 := Classical.byContradiction (fun t => c12373 h t _x20 _x7 _x29 _x27)
  have h5 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h7 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h8 : p false 1 4 := Classical.byContradiction (fun t => c1464 h _x7 _x12 _x14 _x15 _x4 t _x19 _x20)
  have h9 : p true 0 2 := Classical.byContradiction (fun t => c12407 h t h7 _x39 _x15 _x22 _x14 _x2 _x26 h2 _x37 _x31 h4 _x20 h6 _x29 _x27)
  have h10 : ¬ p false 5 6 := fun t => c516 h h1 h4 h8 h3 h0 t
  have h11 : ¬ p true 5 6 := fun t => c437 h h2 h9 h6 _x31 t h5
  exact c21 h h10 h11
theorem c12414 (_x39 : ¬ p true 3 6) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x2 : p false 0 2) (_x4 : ¬ p false 0 4) (_x36 : p true 2 6) (_x37 : ¬ p true 3 4) (_x31 : p true 1 5) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h4 : ¬ p true 0 1 := fun t => c409 h h2 t _x31 h3 _x36 h1
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h6 : ¬ p true 0 5 := fun t => c489 h t h2 h1 _x36 h5 _x31
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h6)
  have h8 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h9 : p false 0 1 := Classical.byContradiction (fun t => c12373 h t _x20 _x7 _x29 _x27)
  have h10 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h11 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h12 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h13 : ¬ p false 2 6 := fun t => c12412 h t h12 h0 h3 _x2 h2 _x36 _x37 _x31 h9 h1 h5 _x29 _x27
  have h14 : p false 4 5 := Classical.byContradiction (fun t => c12413 h t h13 _x39 _x12 h4 _x14 _x2 h6 _x4 _x37 _x31 _x20 _x7 _x29 _x27)
  have h15 : ¬ p false 5 6 := fun t => c502 h h11 h9 h10 h8 h14 t
  have h16 : ¬ p false 1 4 := fun t => c618 h h11 h7 h14 t h10 h12
  have h17 : p true 5 6 := Classical.byContradiction (fun t => c21 h h15 t)
  have h18 : p true 1 4 := Classical.byContradiction (fun t => c9 h h16 t)
  have h19 : ¬ p true 0 2 := fun t => c437 h h2 t h5 _x31 h17 h1
  exact c12383 h _x39 h6 h19 h4 h17 h18 _x37 h1 h5 _x29 _x27
theorem c12415 (_x2 : p false 0 2) (_x4 : ¬ p false 0 4) (_x37 : ¬ p true 3 4) (_x10 : ¬ p false 1 5) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c12404 h t _x37 _x10 _x20 _x7 _x29 _x27)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h3 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h5 : ¬ p true 0 5 := fun t => c489 h t h4 h3 h0 h1 h2
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h5)
  have h7 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h8 : p false 0 1 := Classical.byContradiction (fun t => c12373 h t _x20 _x7 _x29 _x27)
  have h9 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h10 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h11 : ¬ p false 2 5 := fun t => c12406 h t _x2 _x4 _x37 _x10 _x20 _x7 _x29 _x27
  have h12 : p true 2 5 := Classical.byContradiction (fun t => c14 h h11 t)
  have h13 : ¬ p false 2 3 := fun t => c12411 h t _x2 _x4 _x37 _x10 _x20 _x7 _x29 _x27
  have h14 : p true 2 3 := Classical.byContradiction (fun t => c12 h h13 t)
  have h15 : p true 3 6 := Classical.byContradiction (fun t => c12414 h t h13 h11 _x2 _x4 h0 _x37 h2 _x20 _x7 _x29 _x27)
  have h16 : ¬ p true 4 5 := fun t => c751 h h2 h1 h14 h15 h3 t
  have h17 : ¬ p true 1 4 := fun t => c849 h h2 t h3 h15 h14 h12
  have h18 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h16)
  have h19 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h17)
  have h20 : ¬ p false 5 6 := fun t => c502 h h10 h8 h9 h7 h18 t
  have h21 : ¬ p false 1 6 := fun t => c620 h h10 h6 h18 h7 h9 t
  have h22 : ¬ p false 3 6 := fun t => c618 h h10 h6 h18 h19 h9 t
  have h23 : p true 5 6 := Classical.byContradiction (fun t => c21 h h20 t)
  have h24 : p false 2 4 := Classical.byContradiction (fun t => c1562 h _x7 h13 t h11 h21 h22 _x20 h20)
  have h25 : ¬ p true 0 3 := fun t => c677 h h4 t h14 h12 h23 h3
  have h26 : ¬ p false 2 6 := fun t => c158 h h10 h8 h9 h7 h24 t
  have h27 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h25)
  exact c5002 h h22 _x20 h11 h26 h27 _x2 h8
theorem c12416 (_x14 : p false 2 5) (_x2 : ¬ p false 0 2) (_x5 : p false 0 5) (_x4 : ¬ p false 0 4) (_x16 : p false 3 4) (_x10 : ¬ p false 1 5) (_x1 : p false 0 1) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x8 : p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h4 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h5 : ¬ p true 5 6 := fun t => c437 h h3 h4 h2 h1 t h0
  have h6 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h5)
  have h7 : ¬ p false 4 5 := fun t => c502 h _x6 _x1 _x8 _x16 t h6
  have h8 : p true 4 5 := Classical.byContradiction (fun t => c19 h h7 t)
  have h9 : ¬ p false 2 6 := fun t => c12376 h _x14 _x4 t _x16 _x10 _x1 _x20 _x7 _x8 _x6
  have h10 : ¬ p false 2 3 := fun t => c274 h _x6 _x1 _x8 t _x14 h6
  have h11 : p true 2 3 := Classical.byContradiction (fun t => c12 h h10 t)
  have h12 : p false 1 4 := Classical.byContradiction (fun t => c1479 h _x2 _x7 h10 h9 _x4 t h7 _x20)
  have h13 : ¬ p true 3 6 := fun t => c751 h h1 h2 h11 t h0 h8
  have h14 : ¬ p false 3 6 := fun t => c516 h _x5 _x1 h12 _x16 t h6
  exact c18 h h14 h13
theorem c12417 (_x9 : p false 1 4) (_x40 : p true 4 5) (_x21 : p false 5 6) (_x23 : p true 0 2) (_x5 : p false 0 5) (_x25 : p true 0 4) (_x36 : p true 2 6) (_x16 : p false 3 4) (_x1 : p false 0 1) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p false 3 6 := fun t => c516 h _x5 _x1 _x9 _x16 t _x21
  have h1 : ¬ p false 3 5 := fun t => c514 h _x6 _x1 _x9 _x16 t _x21
  have h2 : p true 3 6 := Classical.byContradiction (fun t => c18 h h0 t)
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h h1 t)
  exact c661 h _x25 _x23 _x36 h2 h3 _x40
theorem c12418 (_x4 : ¬ p false 0 4) (_x37 : ¬ p true 3 4) (_x10 : ¬ p false 1 5) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c12404 h t _x37 _x10 _x20 _x7 _x29 _x27)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c12373 h t _x20 _x7 _x29 _x27)
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h8 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h9 : ¬ p true 0 5 := fun t => c489 h t h8 h4 h0 h5 h2
  have h10 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h9)
  have h11 : ¬ p false 0 2 := fun t => c12415 h t _x4 _x37 _x10 _x20 _x7 _x29 _x27
  have h12 : p true 0 2 := Classical.byContradiction (fun t => c2 h h11 t)
  have h13 : ¬ p true 5 6 := fun t => c437 h h8 h12 h5 h2 t h4
  have h14 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h13)
  have h15 : ¬ p false 4 5 := fun t => c502 h h7 h3 h6 h1 t h14
  have h16 : p true 4 5 := Classical.byContradiction (fun t => c19 h h15 t)
  have h17 : ¬ p false 2 5 := fun t => c12416 h t h11 h10 _x4 h1 _x10 h3 _x20 _x7 h6 h7
  have h18 : ¬ p false 1 4 := fun t => c12417 h t h16 h14 h12 h10 h8 h0 h1 h3 h7
  have h19 : p false 2 3 := Classical.byContradiction (fun t => c1484 h h11 _x7 t h17 _x4 h18 h15 _x20)
  have h20 : p false 2 6 := Classical.byContradiction (fun t => c1474 h h11 _x7 h17 t _x4 h18 h15 _x20)
  exact c276 h h10 h3 h6 h19 h20 h14
theorem c12419 (_x26 : p true 0 5) (_x14 : p false 2 5) (_x24 : p true 0 3) (_x2 : p false 0 2) (_x36 : p true 2 6) (_x37 : ¬ p true 3 4) (_x31 : p true 1 5) (_x1 : p false 0 1) (_x41 : p true 4 6) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : ¬ p false 4 5 := fun t => c40 h _x2 _x1 h1 h0 t _x14
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c19 h h2 t)
  have h4 : ¬ p true 0 1 := fun t => c391 h _x26 t _x28 _x36 _x41 h3
  have h5 : ¬ p true 2 3 := fun t => c679 h _x26 _x24 t _x36 _x41 h3
  have h6 : ¬ p true 0 4 := fun t => c489 h _x26 t _x41 _x36 _x28 _x31
  have h7 : ¬ p true 3 6 := fun t => c369 h _x26 _x24 t _x36 _x28 _x31
  have h8 : p true 0 2 := Classical.byContradiction (fun t => c1005 h h4 t h6 _x27 _x29 h5 _x37 h7)
  have h9 : ¬ p true 1 4 := fun t => c463 h _x26 h8 _x36 _x41 t _x31
  have h10 : ¬ p true 3 5 := fun t => c665 h _x24 h8 _x36 _x41 h3 t
  have h11 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h9)
  have h12 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h10)
  exact c52 h _x2 _x1 h11 h0 h12 _x14
theorem c12420 (_x39 : ¬ p true 3 6) (_x32 : p true 1 6) (_x30 : p true 1 4) (_x42 : p true 5 6) (_x25 : ¬ p true 0 4) (_x34 : p true 2 4) (_x26 : ¬ p true 0 5) (_x40 : p true 4 5) (_x24 : p true 0 3) (_x36 : p true 2 6) (_x37 : ¬ p true 3 4) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : ¬ p true 0 1 := fun t => c12393 h t _x25 _x42 _x40 _x39 _x26 _x24 _x34 _x37 _x31 _x41 _x29 _x27
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c3925 h _x29 _x31 _x36 _x40 _x34 _x39 _x30 t _x32 _x41 _x42 _x28)
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c12383 h _x39 _x26 t h0 _x42 _x30 _x37 _x41 _x28 _x29 _x27)
  exact c341 h _x24 h2 _x36 _x32 _x31 h1
theorem c12421 (_x12 : p false 2 3) (_x14 : p false 2 5) (_x2 : p false 0 2) (_x4 : p false 0 4) (_x36 : p true 2 6) (_x37 : ¬ p true 3 4) (_x31 : p true 1 5) (_x1 : p false 0 1) (_x41 : p true 4 6) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h2 : ¬ p false 0 3 := fun t => c4881 h _x4 t _x1 _x2
  have h3 : p true 0 3 := Classical.byContradiction (fun t => c3 h h2 t)
  have h4 : ¬ p true 0 5 := fun t => c12419 h t _x14 h3 _x2 _x36 _x37 _x31 _x1 _x41 _x28 _x29 _x27
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h4)
  have h6 : ¬ p false 2 4 := fun t => c38 h h5 _x1 h0 h1 t _x14
  have h7 : p true 2 4 := Classical.byContradiction (fun t => c13 h h6 t)
  have h8 : ¬ p false 4 5 := fun t => c40 h _x2 _x1 h0 h1 t _x14
  have h9 : p true 4 5 := Classical.byContradiction (fun t => c19 h h8 t)
  have h10 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h11 : ¬ p false 5 6 := fun t => c274 h h10 _x1 h0 _x12 _x14 t
  have h12 : ¬ p false 1 4 := fun t => c50 h h5 _x1 t h1 _x12 _x14
  have h13 : ¬ p false 1 6 := fun t => c376 h h10 h5 _x14 _x12 h0 t
  have h14 : ¬ p true 0 4 := fun t => c12405 h _x12 h9 _x14 t _x36 _x37 _x31 _x1 _x41 _x28 _x29 _x27
  have h15 : p true 5 6 := Classical.byContradiction (fun t => c21 h h11 t)
  have h16 : p true 1 4 := Classical.byContradiction (fun t => c9 h h12 t)
  have h17 : p true 1 6 := Classical.byContradiction (fun t => c11 h h13 t)
  have h18 : p true 3 6 := Classical.byContradiction (fun t => c12420 h t h17 h16 h15 h14 h7 h4 h9 h3 _x36 _x37 _x31 _x41 _x28 _x29 _x27)
  have h19 : ¬ p true 3 5 := fun t => c763 h _x31 _x28 h7 _x41 h18 t
  exact c4350 h h9 h7 h17 h16 _x28 _x37 h18 _x36 _x14 h19 h15 _x4 _x2
theorem c12422 (_x14 : p false 2 5) (_x2 : p false 0 2) (_x37 : ¬ p true 3 4) (_x10 : ¬ p false 1 5) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 0 4 := Classical.byContradiction (fun t => c12418 h t _x37 _x10 _x20 _x7 _x29 _x27)
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c12373 h t _x20 _x7 _x29 _x27)
  have h2 : ¬ p false 0 3 := fun t => c4881 h h0 t h1 _x2
  have h3 : p true 0 3 := Classical.byContradiction (fun t => c3 h h2 t)
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c12404 h t _x37 _x10 _x20 _x7 _x29 _x27)
  have h5 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h6 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h7 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h8 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h9 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h10 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h11 : ¬ p false 2 6 := fun t => c12390 h _x14 h0 t _x37 _x10 h1 h7 _x7 _x29 h10
  have h12 : ¬ p false 4 5 := fun t => c40 h _x2 h1 h9 h5 t _x14
  have h13 : p true 4 5 := Classical.byContradiction (fun t => c19 h h12 t)
  have h14 : ¬ p true 0 5 := fun t => c12419 h t _x14 h3 _x2 h4 _x37 h6 h1 h7 h8 _x29 _x27
  have h15 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h14)
  have h16 : ¬ p false 2 4 := fun t => c38 h h15 h1 h9 h5 t _x14
  have h17 : p true 2 4 := Classical.byContradiction (fun t => c13 h h16 t)
  have h18 : ¬ p false 2 3 := fun t => c12421 h t _x14 _x2 h0 h4 _x37 h6 h1 h7 h8 _x29 _x27
  have h19 : p true 2 3 := Classical.byContradiction (fun t => c12 h h18 t)
  have h20 : ¬ p true 3 6 := fun t => c751 h h6 h8 h19 t h7 h13
  have h21 : ¬ p true 0 4 := fun t => c117 h t h3 h19 h8 h6 h13
  have h22 : ¬ p true 0 1 := fun t => c67 h h3 t h6 h13 h17 h19
  have h23 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h20)
  have h24 : p true 3 5 := Classical.byContradiction (fun t => c993 h h22 h21 h14 _x27 _x29 _x37 t h20)
  have h25 : ¬ p false 5 6 := fun t => c284 h _x2 h1 h9 h23 t _x14
  have h26 : ¬ p true 1 6 := fun t => c747 h t h8 h19 h24 h13 h7
  have h27 : p false 3 5 := Classical.byContradiction (fun t => c1512 h _x7 h18 h16 h11 _x10 t h12 h25)
  have h28 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h26)
  exact c334 h h10 _x2 _x14 h27 h9 h28
theorem c12424 (_x30 : p true 1 4) (_x39 : ¬ p true 3 6) (_x25 : ¬ p true 0 4) (_x26 : p true 0 5) (_x35 : p true 2 5) (_x36 : p true 2 6) (_x37 : ¬ p true 3 4) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : ¬ p true 0 1 := fun t => c403 h _x26 t _x30 _x41 _x36 _x35
  have h1 : ¬ p true 0 2 := fun t => c463 h _x26 t _x36 _x41 _x30 _x31
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c3922 h _x27 _x25 h0 _x29 _x37 _x31 _x36 _x39 _x30 t _x41)
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c1005 h h0 h1 _x25 _x27 _x29 t _x37 _x39)
  exact c847 h _x31 _x30 _x41 _x36 h3 h2
theorem c12425 (_x12 : p false 2 3) (_x9 : p false 1 4) (_x18 : p false 3 6) (_x26 : p true 0 5) (_x35 : p true 2 5) (_x24 : p true 0 3) (_x2 : p false 0 2) (_x37 : ¬ p true 3 4) (_x31 : p true 1 5) (_x1 : p false 0 1) (_x41 : p true 4 6) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h2 : ¬ p false 1 6 := fun t => c206 h h1 _x2 _x12 h0 _x9 t
  have h3 : ¬ p false 2 4 := fun t => c166 h h1 _x1 _x9 t _x12 _x18
  have h4 : p true 1 6 := Classical.byContradiction (fun t => c11 h h2 t)
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c13 h h3 t)
  exact c12391 h _x26 h4 _x24 _x35 h5 _x37 _x31 _x41 _x28 _x29 _x27
theorem c12426 (_x26 : p true 0 5) (_x35 : p true 2 5) (_x24 : p true 0 3) (_x2 : p false 0 2) (_x36 : p true 2 6) (_x37 : ¬ p true 3 4) (_x31 : p true 1 5) (_x1 : p false 0 1) (_x41 : p true 4 6) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h2 : ¬ p true 0 4 := fun t => c489 h _x26 t _x41 _x36 _x28 _x31
  have h3 : ¬ p true 3 6 := fun t => c369 h _x26 _x24 t _x36 _x28 _x31
  have h4 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h3)
  have h5 : ¬ p true 1 4 := fun t => c12424 h t h3 h2 _x26 _x35 _x36 _x37 _x31 _x41 _x29 _x27
  have h6 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h5)
  have h7 : ¬ p false 2 3 := fun t => c12425 h t h6 h4 _x26 _x35 _x24 _x2 _x37 _x31 _x1 _x41 _x28 _x29 _x27
  have h8 : ¬ p false 2 4 := fun t => c210 h h1 _x2 t h6 h0 h4
  have h9 : p true 2 3 := Classical.byContradiction (fun t => c12 h h7 t)
  have h10 : p true 2 4 := Classical.byContradiction (fun t => c13 h h8 t)
  have h11 : ¬ p true 1 6 := fun t => c361 h _x26 _x24 h9 _x36 t _x31
  have h12 : ¬ p true 4 5 := fun t => c679 h _x26 _x24 h9 _x36 _x41 t
  have h13 : ¬ p true 5 6 := fun t => c673 h _x26 _x24 h9 h10 _x41 t
  exact c1849 h h2 h5 _x37 h12 _x27 h11 h3 h13
theorem c12427 (_x39 : ¬ p true 3 6) (_x25 : p true 0 4) (_x15 : ¬ p false 2 6) (_x14 : ¬ p false 2 5) (_x24 : p true 0 3) (_x2 : p false 0 2) (_x36 : p true 2 6) (_x37 : ¬ p true 3 4) (_x31 : p true 1 5) (_x1 : p false 0 1) (_x20 : ¬ p false 4 6) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : ¬ p true 3 5 := fun t => c693 h _x25 _x24 t h1 _x36 h0
  have h3 : ¬ p true 0 1 := fun t => c409 h _x25 t _x31 h1 _x36 h0
  have h4 : ¬ p true 0 5 := fun t => c12426 h t h1 _x24 _x2 _x36 _x37 _x31 _x1 h0 _x28 _x29 _x27
  have h5 : ¬ p false 2 3 := fun t => c12409 h _x39 _x15 t _x14 _x2 _x25 _x36 _x37 _x31 _x1 _x20 _x28 _x29 _x27
  have h6 : p true 0 2 := Classical.byContradiction (fun t => c998 h h3 t h4 _x27 _x29 _x37 h2 _x39)
  have h7 : p true 2 3 := Classical.byContradiction (fun t => c12 h h5 t)
  have h8 : ¬ p true 5 6 := fun t => c437 h _x25 h6 _x28 _x31 t h0
  have h9 : ¬ p true 1 6 := fun t => c453 h _x25 h6 h1 _x31 t h0
  have h10 : ¬ p true 4 5 := fun t => c117 h _x25 _x24 h7 _x28 _x31 t
  have h11 : ¬ p true 1 4 := fun t => c121 h _x25 _x24 h7 h1 _x31 t
  exact c1343 h h3 _x29 h11 h9 h4 h2 h10 h8
theorem c12428 (_x25 : p true 0 4) (_x15 : ¬ p false 2 6) (_x14 : ¬ p false 2 5) (_x24 : p true 0 3) (_x2 : p false 0 2) (_x36 : p true 2 6) (_x37 : ¬ p true 3 4) (_x31 : p true 1 5) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c12373 h t _x20 _x7 _x29 _x27)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h4 : ¬ p true 0 5 := fun t => c12426 h t h3 _x24 _x2 _x36 _x37 _x31 h2 h1 h0 _x29 _x27
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h4)
  have h6 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h9 : ¬ p true 3 5 := fun t => c693 h _x25 _x24 t h3 _x36 h1
  have h10 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h9)
  have h11 : p true 3 6 := Classical.byContradiction (fun t => c12427 h t _x25 _x15 _x14 _x24 _x2 _x36 _x37 _x31 h2 _x20 h0 _x29 _x27)
  have h12 : ¬ p true 4 5 := fun t => c701 h _x25 _x24 h11 _x36 h3 t
  have h13 : ¬ p true 1 4 := fun t => c249 h _x25 _x24 h11 _x36 h0 t
  have h14 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h12)
  have h15 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h13)
  have h16 : ¬ p false 5 6 := fun t => c502 h h8 h2 h7 h6 h14 t
  have h17 : ¬ p false 1 6 := fun t => c620 h h8 h5 h14 h6 h7 t
  have h18 : ¬ p false 2 4 := fun t => c44 h _x2 h2 h7 h10 h14 t
  have h19 : ¬ p false 3 6 := fun t => c618 h h8 h5 h14 h15 h7 t
  have h20 : ¬ p false 2 3 := fun t => c82 h h5 _x2 t h7 h15 h14
  exact c1562 h _x7 h20 h18 _x14 h17 h19 _x20 h16
theorem c12429 (_x33 : ¬ p true 2 3) (_x40 : p true 4 5) (_x39 : ¬ p true 3 6) (_x25 : ¬ p true 0 4) (_x26 : ¬ p true 0 5) (_x36 : p true 2 6) (_x37 : ¬ p true 3 4) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c995 h t _x25 _x26 _x27 _x29 _x33 _x37 _x39)
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c990 h t _x25 _x26 _x27 _x29 _x33 _x37 _x39)
  exact c413 h h1 h0 _x31 _x40 _x41 _x36
theorem c12430 (_x30 : p true 1 4) (_x33 : p true 2 3) (_x39 : ¬ p true 3 6) (_x25 : ¬ p true 0 4) (_x26 : ¬ p true 0 5) (_x24 : p true 0 3) (_x36 : p true 2 6) (_x37 : ¬ p true 3 4) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : ¬ p true 0 1 := fun t => c175 h _x24 t _x30 _x41 _x36 _x33
  have h1 : ¬ p true 3 5 := fun t => c847 h _x31 _x30 _x41 _x36 _x33 t
  exact c993 h h0 _x25 _x26 _x27 _x29 _x37 h1 _x39
theorem c12431 (_x40 : p true 4 5) (_x12 : p false 2 3) (_x39 : ¬ p true 3 6) (_x25 : ¬ p true 0 4) (_x26 : ¬ p true 0 5) (_x24 : p true 0 3) (_x2 : p false 0 2) (_x4 : p false 0 4) (_x36 : p true 2 6) (_x37 : ¬ p true 3 4) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h5 : p true 2 3 := Classical.byContradiction (fun t => c12429 h t _x40 _x39 _x25 _x26 _x36 _x37 _x31 _x41 _x29 _x27)
  have h6 : ¬ p true 1 4 := fun t => c12430 h t h5 _x39 _x25 _x26 _x24 _x36 _x37 _x31 _x41 _x29 _x27
  have h7 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h6)
  have h8 : ¬ p false 5 6 := fun t => c588 h h1 _x4 h7 h3 h0 t
  have h9 : ¬ p false 1 6 := fun t => c206 h h4 _x2 _x12 h2 h7 t
  have h10 : p true 5 6 := Classical.byContradiction (fun t => c21 h h8 t)
  have h11 : p true 1 6 := Classical.byContradiction (fun t => c11 h h9 t)
  have h12 : ¬ p true 0 1 := fun t => c295 h _x24 t _x31 h10 _x36 h5
  have h13 : ¬ p true 3 5 := fun t => c747 h h11 _x28 h5 t _x40 _x41
  exact c993 h h12 _x25 _x26 _x27 _x29 _x37 h13 _x39
theorem c12432 (_x12 : p false 2 3) (_x39 : ¬ p true 3 6) (_x25 : ¬ p true 0 4) (_x35 : p true 2 5) (_x2 : p false 0 2) (_x4 : p false 0 4) (_x36 : p true 2 6) (_x37 : ¬ p true 3 4) (_x31 : p true 1 5) (_x1 : p false 0 1) (_x41 : p true 4 6) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h1 : ¬ p false 0 3 := fun t => c4881 h _x4 t _x1 _x2
  have h2 : p true 0 3 := Classical.byContradiction (fun t => c3 h h1 t)
  have h3 : ¬ p true 0 5 := fun t => c12426 h t _x35 h2 _x2 _x36 _x37 _x31 _x1 _x41 _x28 _x29 _x27
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h5 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h8 : ¬ p true 4 5 := fun t => c12431 h t _x12 _x39 _x25 h3 h2 _x2 _x4 _x36 _x37 _x31 _x41 _x28 _x29 _x27
  have h9 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h8)
  have h10 : ¬ p false 5 6 := fun t => c502 h h7 _x1 h6 h5 h9 t
  have h11 : ¬ p false 1 6 := fun t => c620 h h7 h4 h9 h5 h6 t
  have h12 : ¬ p false 2 4 := fun t => c738 h h7 h4 h9 t _x12 h0
  have h13 : ¬ p false 1 4 := fun t => c618 h h7 h4 h9 t h6 h0
  have h14 : p true 5 6 := Classical.byContradiction (fun t => c21 h h10 t)
  have h15 : p true 1 6 := Classical.byContradiction (fun t => c11 h h11 t)
  have h16 : p true 2 4 := Classical.byContradiction (fun t => c13 h h12 t)
  have h17 : p true 1 4 := Classical.byContradiction (fun t => c9 h h13 t)
  have h18 : p true 0 1 := Classical.byContradiction (fun t => c12400 h _x39 h3 t _x25 h15 h17 _x35 h16 _x37 _x31 _x41 _x29)
  have h19 : ¬ p true 3 5 := fun t => c49 h h2 h18 h17 h16 _x35 t
  have h20 : ¬ p true 0 2 := fun t => c417 h t h18 _x31 h14 _x41 h16
  exact c988 h h20 _x25 h3 _x27 _x29 _x37 h19 _x39
theorem c12433 (_x39 : ¬ p true 3 6) (_x2 : p false 0 2) (_x37 : ¬ p true 3 4) (_x10 : ¬ p false 1 5) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c12404 h t _x37 _x10 _x20 _x7 _x29 _x27)
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c12418 h t _x37 _x10 _x20 _x7 _x29 _x27)
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c12373 h t _x20 _x7 _x29 _x27)
  have h4 : ¬ p false 0 3 := fun t => c4881 h h2 t h3 _x2
  have h5 : p true 0 3 := Classical.byContradiction (fun t => c3 h h4 t)
  have h6 : ¬ p false 2 5 := fun t => c12422 h t _x2 _x37 _x10 _x20 _x7 _x29 _x27
  have h7 : ¬ p false 2 6 := fun t => c12396 h _x2 h6 h2 t _x37 h0 _x20 _x7 _x29 _x27
  have h8 : ¬ p true 0 4 := fun t => c12428 h t h7 h6 h5 _x2 h1 _x37 h0 _x20 _x7 _x29 _x27
  have h9 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h10 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h11 : p true 2 5 := Classical.byContradiction (fun t => c14 h h6 t)
  have h12 : ¬ p true 0 5 := fun t => c12426 h t h11 h5 _x2 h1 _x37 h0 h3 h10 h9 _x29 _x27
  have h13 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h12)
  have h14 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h15 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h16 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h17 : ¬ p false 2 3 := fun t => c12432 h t _x39 h8 h11 _x2 h2 h1 _x37 h0 h3 h10 h9 _x29 _x27
  have h18 : p true 2 3 := Classical.byContradiction (fun t => c12 h h17 t)
  have h19 : ¬ p true 1 4 := fun t => c12430 h t h18 _x39 h8 h12 h5 h1 _x37 h0 h10 _x29 _x27
  have h20 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h19)
  have h21 : ¬ p false 4 5 := fun t => c618 h h15 h13 t h20 h14 h16
  have h22 : ¬ p false 5 6 := fun t => c588 h h13 h2 h20 h14 h16 t
  have h23 : ¬ p false 2 4 := fun t => c210 h h15 _x2 t h20 h14 h16
  have h24 : p true 4 5 := Classical.byContradiction (fun t => c19 h h21 t)
  have h25 : p true 5 6 := Classical.byContradiction (fun t => c21 h h22 t)
  have h26 : p false 3 5 := Classical.byContradiction (fun t => c1512 h _x7 h17 h23 h7 _x10 t h21 h22)
  have h27 : ¬ p true 0 1 := fun t => c295 h h5 t h0 h25 h1 h18
  have h28 : ¬ p false 1 6 := fun t => c592 h h13 h2 h20 t h16 h26
  have h29 : p true 3 5 := Classical.byContradiction (fun t => c993 h h27 h8 h12 _x27 _x29 _x37 t _x39)
  have h30 : p true 1 6 := Classical.byContradiction (fun t => c11 h h28 t)
  exact c747 h h30 h9 h18 h29 h24 h10
theorem c12434 (_x40 : p true 4 5) (_x12 : p false 2 3) (_x39 : p true 3 6) (_x25 : ¬ p true 0 4) (_x15 : ¬ p false 2 6) (_x14 : ¬ p false 2 5) (_x24 : p true 0 3) (_x2 : p false 0 2) (_x36 : p true 2 6) (_x37 : ¬ p true 3 4) (_x10 : ¬ p false 1 5) (_x1 : p false 0 1) (_x20 : ¬ p false 4 6) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h2 : ¬ p true 0 1 := fun t => c289 h _x24 t h1 h0 _x36 _x39
  have h3 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h4 : ¬ p true 0 5 := fun t => c12426 h t h0 _x24 _x2 _x36 _x37 h1 _x1 h3 _x28 _x29 _x27
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h4)
  have h6 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h9 : ¬ p true 2 3 := fun t => c751 h h1 _x28 t _x39 h3 _x40
  have h10 : ¬ p true 0 2 := fun t => c653 h _x24 t h0 _x40 h3 _x39
  have h11 : p true 3 5 := Classical.byContradiction (fun t => c996 h h2 _x25 h4 _x27 _x29 h9 _x37 t)
  have h12 : ¬ p true 2 4 := fun t => c12162 h _x39 t h10 h4 _x25 _x36 _x40 h9 h1 h3 _x28 _x29
  have h13 : ¬ p true 1 4 := fun t => c781 h t _x28 _x36 _x39 h11 _x40
  have h14 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h12)
  have h15 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h13)
  have h16 : ¬ p false 4 5 := fun t => c34 h h5 _x1 h7 _x12 h14 t
  have h17 : ¬ p false 1 6 := fun t => c214 h h8 _x2 h14 h6 h7 t
  have h18 : ¬ p false 3 6 := fun t => c166 h h8 _x1 h15 h14 _x12 t
  have h19 : ¬ p false 3 5 := fun t => c90 h h5 _x2 h14 h15 h7 t
  exact c1862 h _x10 _x14 h19 h16 h17 _x15 h18 _x20
theorem c12435 (_x12 : p false 2 3) (_x39 : p true 3 6) (_x25 : ¬ p true 0 4) (_x15 : ¬ p false 2 6) (_x14 : ¬ p false 2 5) (_x24 : p true 0 3) (_x2 : p false 0 2) (_x36 : p true 2 6) (_x37 : ¬ p true 3 4) (_x10 : ¬ p false 1 5) (_x1 : p false 0 1) (_x20 : ¬ p false 4 6) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h2 : ¬ p true 0 1 := fun t => c289 h _x24 t h1 h0 _x36 _x39
  have h3 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h4 : ¬ p true 0 5 := fun t => c12426 h t h0 _x24 _x2 _x36 _x37 h1 _x1 h3 _x28 _x29 _x27
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h4)
  have h6 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h9 : ¬ p true 4 5 := fun t => c12434 h t _x12 _x39 _x25 _x15 _x14 _x24 _x2 _x36 _x37 _x10 _x1 _x20 _x28 _x29 _x27
  have h10 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h9)
  have h11 : ¬ p false 5 6 := fun t => c502 h h8 _x1 h7 h6 h10 t
  have h12 : ¬ p false 2 4 := fun t => c34 h h5 _x1 h7 _x12 t h10
  have h13 : ¬ p false 1 4 := fun t => c82 h h5 _x2 _x12 h7 t h10
  have h14 : p true 5 6 := Classical.byContradiction (fun t => c21 h h11 t)
  have h15 : p true 2 4 := Classical.byContradiction (fun t => c13 h h12 t)
  have h16 : p true 1 4 := Classical.byContradiction (fun t => c9 h h13 t)
  have h17 : ¬ p true 0 2 := fun t => c317 h _x24 t _x28 h1 h14 _x39
  exact c2529 h h16 h2 h1 _x25 _x36 h17 h4 h15 h3 _x39 h0
theorem c12436 (_x2 : p false 0 2) (_x37 : ¬ p true 3 4) (_x10 : ¬ p false 1 5) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 0 4 := Classical.byContradiction (fun t => c12418 h t _x37 _x10 _x20 _x7 _x29 _x27)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c12404 h t _x37 _x10 _x20 _x7 _x29 _x27)
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h3 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h4 : p false 0 1 := Classical.byContradiction (fun t => c12373 h t _x20 _x7 _x29 _x27)
  have h5 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h9 : ¬ p false 0 3 := fun t => c4881 h h0 t h4 _x2
  have h10 : p true 0 3 := Classical.byContradiction (fun t => c3 h h9 t)
  have h11 : ¬ p false 2 5 := fun t => c12422 h t _x2 _x37 _x10 _x20 _x7 _x29 _x27
  have h12 : p true 2 5 := Classical.byContradiction (fun t => c14 h h11 t)
  have h13 : ¬ p false 2 6 := fun t => c12396 h _x2 h11 h0 t _x37 h3 _x20 _x7 _x29 _x27
  have h14 : ¬ p true 0 5 := fun t => c12426 h t h12 h10 _x2 h1 _x37 h3 h4 h5 h6 _x29 _x27
  have h15 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h14)
  have h16 : ¬ p true 0 4 := fun t => c12428 h t h13 h11 h10 _x2 h1 _x37 h3 _x20 _x7 _x29 _x27
  have h17 : p true 3 6 := Classical.byContradiction (fun t => c12433 h t _x2 _x37 _x10 _x20 _x7 _x29 _x27)
  have h18 : ¬ p true 0 1 := fun t => c289 h h10 t h3 h12 h1 h17
  have h19 : ¬ p false 2 3 := fun t => c12435 h t h17 h16 h13 h11 h10 _x2 h1 _x37 _x10 h4 _x20 h6 _x29 _x27
  have h20 : p true 2 3 := Classical.byContradiction (fun t => c12 h h19 t)
  have h21 : ¬ p true 4 5 := fun t => c751 h h3 h6 h20 h17 h5 t
  have h22 : ¬ p true 1 4 := fun t => c849 h h3 t h5 h17 h20 h12
  have h23 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h21)
  have h24 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h22)
  have h25 : ¬ p false 5 6 := fun t => c502 h h8 h4 h7 h2 h23 t
  have h26 : ¬ p false 1 6 := fun t => c620 h h8 h15 h23 h2 h7 t
  have h27 : ¬ p false 3 6 := fun t => c618 h h8 h15 h23 h24 h7 t
  have h28 : p true 5 6 := Classical.byContradiction (fun t => c21 h h25 t)
  have h29 : p true 1 6 := Classical.byContradiction (fun t => c11 h h26 t)
  have h30 : p false 2 4 := Classical.byContradiction (fun t => c1562 h _x7 h19 t h11 h26 h27 _x20 h25)
  have h31 : ¬ p true 0 2 := fun t => c317 h h10 t h6 h3 h28 h17
  have h32 : ¬ p false 3 5 := fun t => c44 h _x2 h4 h7 t h23 h30
  have h33 : p true 2 4 := Classical.byContradiction (fun t => c3484 h h14 h31 h18 h3 h22 h21 h20 _x37 h29 t h12)
  have h34 : p true 3 5 := Classical.byContradiction (fun t => c17 h h32 t)
  exact c763 h h3 h6 h33 h5 h17 h34
theorem c12437 (_x25 : p true 0 4) (_x23 : p true 0 2) (_x4 : p false 0 4) (_x36 : p true 2 6) (_x16 : p false 3 4) (_x31 : p true 1 5) (_x1 : p false 0 1) (_x41 : p true 4 6) (_x28 : p true 1 2) (_x8 : p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p true 0 5 := fun t => c489 h t _x25 _x41 _x36 _x28 _x31
  have h1 : ¬ p true 5 6 := fun t => c437 h _x25 _x23 _x28 _x31 t _x41
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h0)
  have h3 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h1)
  have h4 : ¬ p false 4 5 := fun t => c502 h _x6 _x1 _x8 _x16 t h3
  have h5 : ¬ p false 1 6 := fun t => c596 h h2 _x4 _x16 _x8 t h3
  have h6 : p true 4 5 := Classical.byContradiction (fun t => c19 h h4 t)
  have h7 : p true 1 6 := Classical.byContradiction (fun t => c11 h h5 t)
  exact c461 h _x25 _x23 _x36 h7 _x31 h6
theorem c12441 (_x21 : ¬ p false 5 6) (_x13 : ¬ p false 2 4) (_x9 : p false 1 4) (_x15 : ¬ p false 2 6) (_x5 : ¬ p false 0 5) (_x18 : p false 3 6) (_x2 : ¬ p false 0 2) (_x10 : ¬ p false 1 5) (_x1 : p false 0 1) (_x7 : ¬ p false 1 2) (_x6 : p false 0 6) : False := by
  have h0 : p false 3 5 := Classical.byContradiction (fun t => c1525 h _x2 _x7 _x13 _x15 _x5 _x10 t _x21)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c1524 h _x2 _x7 _x13 _x15 _x5 _x10 t _x21)
  exact c518 h _x6 _x1 _x9 h1 h0 _x18
theorem c12442 (_x13 : ¬ p false 2 4) (_x9 : p false 1 4) (_x5 : ¬ p false 0 5) (_x18 : p false 3 6) (_x2 : ¬ p false 0 2) (_x4 : p false 0 4) (_x16 : p false 3 4) (_x10 : ¬ p false 1 5) (_x1 : p false 0 1) (_x41 : p true 4 6) (_x7 : ¬ p false 1 2) (_x8 : p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p false 2 6 := fun t => c12399 h _x5 _x2 _x4 t _x16 _x10 _x1 _x41 _x7 _x8 _x6
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h3 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h4 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h5 : ¬ p true 1 6 := fun t => c449 h h1 h2 h4 _x41 t h3
  have h6 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h5)
  have h7 : p false 5 6 := Classical.byContradiction (fun t => c12441 h t _x13 _x9 h0 _x5 _x18 _x2 _x10 _x1 _x7 _x6)
  have h8 : ¬ p false 4 5 := fun t => c502 h _x6 _x1 _x8 _x16 t h7
  have h9 : ¬ p false 3 5 := fun t => c546 h _x4 _x1 h6 h7 t _x16
  exact c1526 h _x2 _x7 _x13 h0 _x5 _x10 h9 h8
theorem c12443 (_x21 : ¬ p false 5 6) (_x12 : ¬ p false 2 3) (_x9 : p false 1 4) (_x15 : ¬ p false 2 6) (_x5 : ¬ p false 0 5) (_x18 : p false 3 6) (_x2 : ¬ p false 0 2) (_x10 : ¬ p false 1 5) (_x1 : p false 0 1) (_x7 : ¬ p false 1 2) (_x6 : p false 0 6) : False := by
  have h0 : p false 3 5 := Classical.byContradiction (fun t => c1530 h _x2 _x7 _x12 _x15 _x5 _x10 t _x21)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c1529 h _x2 _x7 _x12 _x15 _x5 _x10 t _x21)
  exact c518 h _x6 _x1 _x9 h1 h0 _x18
theorem c12444 (_x5 : ¬ p false 0 5) (_x18 : p false 3 6) (_x2 : ¬ p false 0 2) (_x4 : p false 0 4) (_x36 : p true 2 6) (_x16 : p false 3 4) (_x10 : ¬ p false 1 5) (_x1 : p false 0 1) (_x41 : p true 4 6) (_x7 : ¬ p false 1 2) (_x8 : p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h2 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h3 : ¬ p false 2 6 := fun t => c12399 h _x5 _x2 _x4 t _x16 _x10 _x1 _x41 _x7 _x8 _x6
  have h4 : ¬ p true 1 4 := fun t => c463 h h2 h0 _x36 _x41 t h1
  have h5 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h4)
  have h6 : p false 2 4 := Classical.byContradiction (fun t => c12442 h t h5 _x5 _x18 _x2 _x4 _x16 _x10 _x1 _x41 _x7 _x8 _x6)
  have h7 : ¬ p false 2 3 := fun t => c166 h _x6 _x1 h5 h6 t _x18
  have h8 : p false 5 6 := Classical.byContradiction (fun t => c12443 h t h7 h5 h3 _x5 _x18 _x2 _x10 _x1 _x7 _x6)
  have h9 : ¬ p false 4 5 := fun t => c502 h _x6 _x1 _x8 _x16 t h8
  have h10 : ¬ p false 3 5 := fun t => c586 h _x6 _x4 h5 _x8 t h8
  exact c1531 h _x2 _x7 h7 h3 _x5 _x10 h10 h9
theorem c12445 (_x12 : p false 2 3) (_x17 : ¬ p false 3 5) (_x21 : ¬ p false 5 6) (_x19 : ¬ p false 4 5) (_x9 : p false 1 4) (_x18 : p false 3 6) (_x2 : ¬ p false 0 2) (_x4 : p false 0 4) (_x10 : ¬ p false 1 5) (_x1 : p false 0 1) (_x7 : ¬ p false 1 2) (_x8 : p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p false 2 6 := fun t => c252 h _x6 _x4 _x9 _x8 _x12 t
  have h1 : ¬ p false 2 4 := fun t => c166 h _x6 _x1 _x9 t _x12 _x18
  exact c1522 h _x2 _x7 h1 h0 _x10 _x17 _x19 _x21
theorem c12446 (_x26 : p true 0 5) (_x18 : p false 3 6) (_x2 : ¬ p false 0 2) (_x4 : p false 0 4) (_x36 : p true 2 6) (_x16 : p false 3 4) (_x10 : ¬ p false 1 5) (_x1 : p false 0 1) (_x41 : p true 4 6) (_x7 : ¬ p false 1 2) (_x8 : p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p false 0 5 := Classical.byContradiction (fun t => c12444 h t _x18 _x2 _x4 _x36 _x16 _x10 _x1 _x41 _x7 _x8 _x6)
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : ¬ p true 1 4 := fun t => c463 h _x26 h1 _x36 _x41 t h2
  have h5 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h4)
  have h6 : ¬ p false 4 5 := fun t => c618 h _x6 h0 t h5 _x8 _x18
  have h7 : ¬ p false 5 6 := fun t => c588 h h0 _x4 h5 _x8 _x18 t
  have h8 : p true 4 5 := Classical.byContradiction (fun t => c19 h h6 t)
  have h9 : ¬ p true 1 6 := fun t => c439 h _x26 h1 h3 t _x41 h8
  have h10 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h9)
  have h11 : ¬ p false 3 5 := fun t => c616 h _x6 h0 t _x16 h5 h10
  have h12 : ¬ p false 2 3 := fun t => c12445 h t h11 h7 h6 h5 _x18 _x2 _x4 _x10 _x1 _x7 _x8 _x6
  have h13 : p false 2 6 := Classical.byContradiction (fun t => c1527 h _x2 _x7 h12 t _x10 h11 h6 h7)
  have h14 : p false 2 4 := Classical.byContradiction (fun t => c1532 h _x2 _x7 h12 t _x10 h11 h6 h7)
  exact c158 h _x6 _x1 _x8 _x16 h14 h13
theorem c12447 (_x15 : p false 2 6) (_x12 : p false 2 3) (_x5 : p false 0 5) (_x23 : p true 0 2) (_x4 : p false 0 4) (_x37 : ¬ p true 3 4) (_x10 : ¬ p false 1 5) (_x1 : p false 0 1) (_x41 : p true 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : ¬ p false 2 5 := fun t => c12390 h t _x4 _x15 _x37 _x10 _x1 _x41 _x7 _x29 _x6
  have h3 : ¬ p true 2 5 := fun t => c12401 h _x12 _x5 _x23 t _x4 _x15 _x37 h0 _x1 _x41 h1 _x29 _x6
  exact c14 h h2 h3
theorem c12448 (_x40 : p true 4 5) (_x30 : p true 1 4) (_x26 : ¬ p true 0 5) (_x39 : ¬ p true 3 6) (_x25 : ¬ p true 0 4) (_x23 : p true 0 2) (_x36 : p true 2 6) (_x37 : ¬ p true 3 4) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : ¬ p true 0 1 := fun t => c413 h _x23 t _x31 _x40 _x41 _x36
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c12429 h t _x40 _x39 _x25 _x26 _x36 _x37 _x31 _x41 _x29 _x27)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c993 h h0 _x25 _x26 _x27 _x29 _x37 t _x39)
  exact c847 h _x31 _x30 _x41 _x36 h1 h2
theorem c12449 (_x30 : p true 1 4) (_x12 : p false 2 3) (_x26 : ¬ p true 0 5) (_x5 : p false 0 5) (_x39 : ¬ p true 3 6) (_x25 : ¬ p true 0 4) (_x23 : p true 0 2) (_x4 : p false 0 4) (_x36 : p true 2 6) (_x37 : ¬ p true 3 4) (_x31 : p true 1 5) (_x1 : p false 0 1) (_x41 : p true 4 6) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h3 : ¬ p true 4 5 := fun t => c12448 h t _x30 _x26 _x39 _x25 _x23 _x36 _x37 _x31 _x41 _x29 _x27
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h3)
  have h5 : ¬ p false 2 5 := fun t => c36 h _x4 _x1 h1 _x12 t h4
  have h6 : ¬ p false 1 6 := fun t => c620 h h2 _x5 h4 h0 h1 t
  have h7 : ¬ p false 2 4 := fun t => c34 h _x5 _x1 h1 _x12 t h4
  have h8 : p true 2 5 := Classical.byContradiction (fun t => c14 h h5 t)
  have h9 : p true 1 6 := Classical.byContradiction (fun t => c11 h h6 t)
  have h10 : p true 2 4 := Classical.byContradiction (fun t => c13 h h7 t)
  have h11 : p true 0 1 := Classical.byContradiction (fun t => c12400 h _x39 _x26 t _x25 h9 _x30 h8 h10 _x37 _x31 _x41 _x29)
  have h12 : ¬ p false 5 6 := fun t => c502 h h2 _x1 h1 h0 h4 t
  have h13 : ¬ p true 5 6 := fun t => c417 h _x23 h11 _x31 t _x41 h10
  exact c21 h h12 h13
theorem c12450 (_x12 : p false 2 3) (_x39 : ¬ p true 3 6) (_x37 : ¬ p true 3 4) (_x10 : ¬ p false 1 5) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c12373 h t _x20 _x7 _x29 _x27)
  have h4 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c12404 h t _x37 _x10 _x20 _x7 _x29 _x27)
  have h6 : p false 0 4 := Classical.byContradiction (fun t => c12418 h t _x37 _x10 _x20 _x7 _x29 _x27)
  have h7 : ¬ p false 0 2 := fun t => c12436 h t _x37 _x10 _x20 _x7 _x29 _x27
  have h8 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h9 : ¬ p true 0 5 := fun t => c12446 h t h8 h7 h6 h5 h4 _x10 h3 h2 _x7 h1 h0
  have h10 : p false 0 5 := Classical.byContradiction (fun t => c12444 h t h8 h7 h6 h5 h4 _x10 h3 h2 _x7 h1 h0)
  have h11 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h12 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h13 : p true 0 2 := Classical.byContradiction (fun t => c2 h h7 t)
  have h14 : ¬ p true 0 4 := fun t => c12437 h t h13 h6 h5 h4 h12 h3 h2 h11 h1 h0
  have h15 : ¬ p true 1 4 := fun t => c12449 h t _x12 h9 h10 _x39 h14 h13 h6 h5 _x37 h12 h3 h2 _x29 _x27
  have h16 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h15)
  have h17 : ¬ p false 4 5 := fun t => c618 h h0 h10 t h16 h1 h8
  have h18 : ¬ p false 5 6 := fun t => c588 h h10 h6 h16 h1 h8 t
  have h19 : ¬ p false 2 5 := fun t => c50 h h10 h3 h16 h4 _x12 t
  have h20 : ¬ p false 2 4 := fun t => c166 h h0 h3 h16 t _x12 h8
  have h21 : p true 4 5 := Classical.byContradiction (fun t => c19 h h17 t)
  have h22 : p false 3 5 := Classical.byContradiction (fun t => c12445 h _x12 t h18 h17 h16 h8 h7 h6 _x10 h3 _x7 h1 h0)
  have h23 : p true 2 5 := Classical.byContradiction (fun t => c14 h h19 t)
  have h24 : p true 2 4 := Classical.byContradiction (fun t => c13 h h20 t)
  have h25 : p true 2 3 := Classical.byContradiction (fun t => c12429 h t h21 _x39 h14 h9 h5 _x37 h12 h2 _x29 _x27)
  have h26 : ¬ p false 1 6 := fun t => c592 h h10 h6 h16 t h8 h22
  have h27 : ¬ p true 1 6 := fun t => c12402 h t _x39 h25 h13 h23 h24 _x37 h12 h3 h2 _x29 _x27
  exact c11 h h26 h27
theorem c12451 (_x30 : p true 1 4) (_x33 : p true 2 3) (_x26 : ¬ p true 0 5) (_x39 : ¬ p true 3 6) (_x25 : ¬ p true 0 4) (_x23 : p true 0 2) (_x4 : p false 0 4) (_x36 : p true 2 6) (_x37 : ¬ p true 3 4) (_x31 : p true 1 5) (_x1 : p false 0 1) (_x41 : p true 4 6) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h3 : ¬ p true 4 5 := fun t => c12448 h t _x30 _x26 _x39 _x25 _x23 _x36 _x37 _x31 _x41 _x29 _x27
  have h4 : ¬ p true 3 5 := fun t => c847 h _x31 _x30 _x41 _x36 _x33 t
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h3)
  have h6 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h4)
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c993 h t _x25 _x26 _x27 _x29 _x37 h4 _x39)
  have h8 : ¬ p false 5 6 := fun t => c502 h h2 _x1 h1 h0 h5 t
  have h9 : p true 5 6 := Classical.byContradiction (fun t => c21 h h8 t)
  have h10 : ¬ p true 2 5 := fun t => c405 h _x23 h7 _x30 _x41 h9 t
  have h11 : ¬ p false 2 5 := fun t => c12128 h h9 _x23 t _x4 _x33 h6 _x31 h7 _x41 h2
  exact c14 h h11 h10
theorem c12452 (_x39 : ¬ p true 3 6) (_x37 : ¬ p true 3 4) (_x10 : ¬ p false 1 5) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h4 : p false 0 1 := Classical.byContradiction (fun t => c12373 h t _x20 _x7 _x29 _x27)
  have h5 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h6 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h7 : p true 2 6 := Classical.byContradiction (fun t => c12404 h t _x37 _x10 _x20 _x7 _x29 _x27)
  have h8 : p false 0 4 := Classical.byContradiction (fun t => c12418 h t _x37 _x10 _x20 _x7 _x29 _x27)
  have h9 : ¬ p false 0 2 := fun t => c12436 h t _x37 _x10 _x20 _x7 _x29 _x27
  have h10 : p true 0 2 := Classical.byContradiction (fun t => c2 h h9 t)
  have h11 : ¬ p true 0 4 := fun t => c12437 h t h10 h8 h7 h6 h5 h4 h3 h2 h1 h0
  have h12 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h13 : p false 0 5 := Classical.byContradiction (fun t => c12444 h t h12 h9 h8 h7 h6 _x10 h4 h3 _x7 h1 h0)
  have h14 : ¬ p true 0 5 := fun t => c12446 h t h12 h9 h8 h7 h6 _x10 h4 h3 _x7 h1 h0
  have h15 : ¬ p false 2 3 := fun t => c12450 h t _x39 _x37 _x10 _x20 _x7 _x29 _x27
  have h16 : p true 2 3 := Classical.byContradiction (fun t => c12 h h15 t)
  have h17 : ¬ p true 1 4 := fun t => c12451 h t h16 h14 _x39 h11 h10 h8 h7 _x37 h5 h4 h3 _x29 _x27
  have h18 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h17)
  have h19 : ¬ p false 4 5 := fun t => c618 h h0 h13 t h18 h1 h12
  have h20 : ¬ p false 5 6 := fun t => c588 h h13 h8 h18 h1 h12 t
  have h21 : p true 4 5 := Classical.byContradiction (fun t => c19 h h19 t)
  have h22 : ¬ p true 0 1 := fun t => c413 h h10 t h5 h21 h3 h7
  have h23 : p true 3 5 := Classical.byContradiction (fun t => c993 h h22 h11 h14 _x27 _x29 _x37 t _x39)
  have h24 : ¬ p true 1 6 := fun t => c747 h t h2 h16 h23 h21 h3
  have h25 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h24)
  have h26 : ¬ p false 3 5 := fun t => c616 h h0 h13 t h6 h18 h25
  have h27 : p false 2 6 := Classical.byContradiction (fun t => c1527 h h9 _x7 h15 t _x10 h26 h19 h20)
  have h28 : p false 2 4 := Classical.byContradiction (fun t => c1532 h h9 _x7 h15 t _x10 h26 h19 h20)
  exact c158 h h0 h4 h1 h6 h28 h27
theorem c12453 (_x19 : ¬ p false 4 5) (_x5 : ¬ p false 0 5) (_x12 : p false 2 3) (_x9 : p false 1 4) (_x26 : p true 0 5) (_x2 : ¬ p false 0 2) (_x4 : p false 0 4) (_x10 : ¬ p false 1 5) (_x41 : p true 4 6) (_x7 : ¬ p false 1 2) (_x8 : p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p false 2 6 := fun t => c252 h _x6 _x4 _x9 _x8 _x12 t
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h4 : ¬ p true 1 6 := fun t => c439 h _x26 h1 h2 t _x41 h3
  have h5 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h4)
  have h6 : ¬ p false 2 4 := fun t => c256 h _x6 _x4 t _x12 _x8 h5
  have h7 : p false 5 6 := Classical.byContradiction (fun t => c1524 h _x2 _x7 h6 h0 _x5 _x10 _x19 t)
  have h8 : p false 3 5 := Classical.byContradiction (fun t => c1526 h _x2 _x7 h6 h0 _x5 _x10 t _x19)
  exact c586 h _x6 _x4 _x9 _x8 h8 h7
theorem c12454 (_x11 : p false 1 6) (_x21 : ¬ p false 5 6) (_x19 : p false 4 5) (_x5 : ¬ p false 0 5) (_x12 : p false 2 3) (_x9 : p false 1 4) (_x3 : p false 0 3) (_x2 : ¬ p false 0 2) (_x4 : p false 0 4) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) (_x8 : p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p false 2 6 := fun t => c252 h _x6 _x4 _x9 _x8 _x12 t
  have h1 : ¬ p false 2 4 := fun t => c256 h _x6 _x4 t _x12 _x8 _x11
  have h2 : ¬ p false 3 5 := fun t => c574 h _x6 _x3 t _x19 _x9 _x11
  exact c1525 h _x2 _x7 h1 h0 _x5 _x10 h2 _x21
theorem c12455 (_x32 : p true 1 6) (_x30 : ¬ p true 1 4) (_x24 : ¬ p true 0 3) (_x26 : p true 0 5) (_x39 : p true 3 6) (_x25 : ¬ p true 0 4) (_x23 : p true 0 2) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) : False := by
  have h0 : ¬ p true 2 4 := fun t => c449 h _x26 _x23 t _x41 _x32 _x31
  have h1 : ¬ p true 3 5 := fun t => c319 h _x26 _x23 _x28 _x32 _x39 t
  have h2 : ¬ p true 2 3 := fun t => c329 h _x26 _x23 t _x39 _x32 _x31
  have h3 : ¬ p true 4 5 := fun t => c439 h _x26 _x23 _x28 _x32 _x41 t
  exact c1661 h _x24 _x29 h2 h1 _x25 _x30 h0 h3
theorem c12456 (_x12 : p false 2 3) (_x11 : p false 1 6) (_x9 : p false 1 4) (_x26 : p true 0 5) (_x39 : p true 3 6) (_x2 : ¬ p false 0 2) (_x4 : p false 0 4) (_x16 : p false 3 4) (_x10 : ¬ p false 1 5) (_x41 : p true 4 6) (_x7 : ¬ p false 1 2) (_x8 : p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : ¬ p false 2 4 := fun t => c256 h _x6 _x4 t _x12 _x8 _x11
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c13 h h2 t)
  have h4 : ¬ p true 3 5 := fun t => c763 h h0 h1 h3 _x41 _x39 t
  have h5 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h4)
  have h6 : ¬ p false 0 5 := fun t => c616 h _x6 t h5 _x16 _x9 _x11
  have h7 : ¬ p false 4 5 := fun t => c604 h _x6 _x4 t h5 _x8 _x11
  exact c12453 h h7 h6 _x12 _x9 _x26 _x2 _x4 _x10 _x41 _x7 _x8 _x6
theorem c12457 (_x26 : p true 0 5) (_x39 : p true 3 6) (_x2 : ¬ p false 0 2) (_x4 : p false 0 4) (_x36 : p true 2 6) (_x16 : p false 3 4) (_x10 : ¬ p false 1 5) (_x1 : p false 0 1) (_x41 : p true 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h4 : ¬ p true 0 4 := fun t => c12437 h t h3 _x4 _x36 _x16 h2 _x1 _x41 h1 h0 _x6
  have h5 : ¬ p true 0 3 := fun t => c369 h _x26 t _x39 _x36 h1 h2
  have h6 : ¬ p true 1 4 := fun t => c463 h _x26 h3 _x36 _x41 t h2
  have h7 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h5)
  have h8 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h6)
  have h9 : ¬ p true 1 6 := fun t => c12455 h t h6 h5 _x26 _x39 h4 h3 h2 _x41 h1 _x29
  have h10 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h9)
  have h11 : ¬ p false 2 3 := fun t => c12456 h t h10 h8 _x26 _x39 _x2 _x4 _x16 _x10 _x41 _x7 h0 _x6
  have h12 : p true 2 3 := Classical.byContradiction (fun t => c12 h h11 t)
  have h13 : ¬ p true 4 5 := fun t => c751 h h2 h1 h12 _x39 _x41 t
  have h14 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h13)
  have h15 : ¬ p false 5 6 := fun t => c502 h _x6 _x1 h0 _x16 h14 t
  have h16 : ¬ p false 0 5 := fun t => c620 h _x6 t h14 _x16 h0 h10
  have h17 : ¬ p false 3 5 := fun t => c574 h _x6 h7 t h14 h8 h10
  have h18 : ¬ p false 2 6 := fun t => c12399 h h16 _x2 _x4 t _x16 _x10 _x1 _x41 _x7 h0 _x6
  exact c1530 h _x2 _x7 h11 h18 h16 _x10 h17 h15
theorem c12458 (_x40 : p true 4 5) (_x30 : p true 1 4) (_x26 : ¬ p true 0 5) (_x39 : p true 3 6) (_x25 : ¬ p true 0 4) (_x23 : p true 0 2) (_x36 : p true 2 6) (_x37 : ¬ p true 3 4) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : ¬ p true 0 1 := fun t => c413 h _x23 t _x31 _x40 _x41 _x36
  have h1 : ¬ p true 2 3 := fun t => c751 h _x31 _x28 t _x39 _x41 _x40
  have h2 : ¬ p true 3 5 := fun t => c781 h _x30 _x28 _x36 _x39 t _x40
  exact c996 h h0 _x25 _x26 _x27 _x29 h1 _x37 h2
theorem c12459 (_x30 : p true 1 4) (_x12 : p false 2 3) (_x26 : ¬ p true 0 5) (_x39 : p true 3 6) (_x23 : p true 0 2) (_x4 : p false 0 4) (_x36 : p true 2 6) (_x37 : ¬ p true 3 4) (_x31 : p true 1 5) (_x1 : p false 0 1) (_x41 : p true 4 6) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h4 : ¬ p true 0 4 := fun t => c12437 h t _x23 _x4 _x36 h3 _x31 _x1 _x41 _x28 h2 h1
  have h5 : ¬ p true 4 5 := fun t => c12458 h t _x30 _x26 _x39 h4 _x23 _x36 _x37 _x31 _x41 _x28 _x29 _x27
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h5)
  have h7 : ¬ p false 5 6 := fun t => c502 h h1 _x1 h2 h3 h6 t
  have h8 : ¬ p false 2 5 := fun t => c36 h _x4 _x1 h2 _x12 t h6
  have h9 : ¬ p false 2 4 := fun t => c34 h h0 _x1 h2 _x12 t h6
  have h10 : p true 5 6 := Classical.byContradiction (fun t => c21 h h7 t)
  have h11 : p true 2 5 := Classical.byContradiction (fun t => c14 h h8 t)
  have h12 : p true 2 4 := Classical.byContradiction (fun t => c13 h h9 t)
  have h13 : ¬ p true 0 1 := fun t => c417 h _x23 t _x31 h10 _x41 h12
  have h14 : ¬ p true 2 3 := fun t => c849 h _x31 _x30 _x41 _x39 t h11
  have h15 : ¬ p true 3 5 := fun t => c769 h _x30 _x28 h11 t _x39 _x41
  exact c996 h h13 h4 _x26 _x27 _x29 h14 _x37 h15
theorem c12460 (_x19 : ¬ p false 4 5) (_x15 : ¬ p false 2 6) (_x12 : p false 2 3) (_x26 : ¬ p true 0 5) (_x39 : p true 3 6) (_x23 : p true 0 2) (_x4 : p false 0 4) (_x36 : p true 2 6) (_x37 : ¬ p true 3 4) (_x10 : ¬ p false 1 5) (_x1 : p false 0 1) (_x20 : ¬ p false 4 6) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h3 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h4 : ¬ p true 1 4 := fun t => c12459 h t _x12 _x26 _x39 _x23 _x4 _x36 _x37 h3 _x1 h2 _x28 _x29 _x27
  have h5 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h4)
  have h6 : ¬ p false 2 5 := fun t => c50 h h0 _x1 h5 h1 _x12 t
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h9 : ¬ p true 0 4 := fun t => c12437 h t _x23 _x4 _x36 h1 h3 _x1 h2 _x28 h8 h7
  have h10 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h11 : ¬ p true 0 1 := fun t => c413 h _x23 t h3 h10 h2 _x36
  have h12 : ¬ p true 2 3 := fun t => c751 h h3 _x28 t _x39 h2 h10
  have h13 : p true 3 5 := Classical.byContradiction (fun t => c996 h h11 h9 _x26 _x27 _x29 h12 _x37 t)
  have h14 : ¬ p true 2 4 := fun t => c763 h h3 _x28 t h2 _x39 h13
  have h15 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h14)
  have h16 : ¬ p false 3 5 := fun t => c46 h h0 _x1 h5 h15 _x12 t
  have h17 : ¬ p false 3 6 := fun t => c166 h h7 _x1 h5 h15 _x12 t
  have h18 : ¬ p false 1 6 := fun t => c256 h h7 _x4 h15 _x12 h8 t
  exact c1862 h _x10 h6 h16 _x19 h18 _x15 h17 _x20
theorem c12461 (_x12 : p false 2 3) (_x37 : ¬ p true 3 4) (_x10 : ¬ p false 1 5) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c12373 h t _x20 _x7 _x29 _x27)
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c12404 h t _x37 _x10 _x20 _x7 _x29 _x27)
  have h5 : p false 0 4 := Classical.byContradiction (fun t => c12418 h t _x37 _x10 _x20 _x7 _x29 _x27)
  have h6 : ¬ p false 0 2 := fun t => c12436 h t _x37 _x10 _x20 _x7 _x29 _x27
  have h7 : p true 3 6 := Classical.byContradiction (fun t => c12452 h t _x37 _x10 _x20 _x7 _x29 _x27)
  have h8 : ¬ p true 0 5 := fun t => c12457 h t h7 h6 h5 h4 h3 _x10 h2 h1 _x7 _x29 h0
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h8)
  have h10 : p true 0 2 := Classical.byContradiction (fun t => c2 h h6 t)
  have h11 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h12 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h13 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h14 : ¬ p false 2 6 := fun t => c12447 h t _x12 h9 h10 h5 _x37 _x10 h2 h1 _x7 _x29 h0
  have h15 : ¬ p true 1 4 := fun t => c12459 h t _x12 h8 h7 h10 h5 h4 _x37 h11 h2 h1 h12 _x29 _x27
  have h16 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h15)
  have h17 : ¬ p false 2 5 := fun t => c50 h h9 h2 h16 h3 _x12 t
  have h18 : p false 4 5 := Classical.byContradiction (fun t => c12460 h t h14 _x12 h8 h7 h10 h5 h4 _x37 _x10 h2 _x20 h12 _x29 _x27)
  have h19 : ¬ p false 5 6 := fun t => c502 h h0 h2 h13 h3 h18 t
  have h20 : ¬ p false 1 6 := fun t => c620 h h0 h9 h18 h3 h13 t
  have h21 : ¬ p false 2 4 := fun t => c34 h h9 h2 h13 _x12 t h18
  have h22 : ¬ p false 3 6 := fun t => c618 h h0 h9 h18 h16 h13 t
  exact c1572 h h6 _x7 h21 h17 h20 h22 _x20 h19
theorem c12462 (_x30 : p true 1 4) (_x42 : p true 5 6) (_x33 : p true 2 3) (_x5 : p false 0 5) (_x39 : p true 3 6) (_x16 : p false 3 4) (_x31 : p true 1 5) (_x1 : p false 0 1) (_x41 : p true 4 6) (_x8 : p false 1 3) : False := by
  have h0 : ¬ p true 2 5 := fun t => c849 h _x31 _x30 _x41 _x39 _x33 t
  have h1 : ¬ p true 2 4 := fun t => c829 h _x31 _x30 t _x33 _x39 _x42
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h0)
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h1)
  exact c38 h _x5 _x1 _x8 _x16 h3 h2
theorem c12463 (_x37 : ¬ p true 3 4) (_x10 : ¬ p false 1 5) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c12373 h t _x20 _x7 _x29 _x27)
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h6 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h7 : p true 2 6 := Classical.byContradiction (fun t => c12404 h t _x37 _x10 _x20 _x7 _x29 _x27)
  have h8 : p false 0 4 := Classical.byContradiction (fun t => c12418 h t _x37 _x10 _x20 _x7 _x29 _x27)
  have h9 : ¬ p false 0 2 := fun t => c12436 h t _x37 _x10 _x20 _x7 _x29 _x27
  have h10 : p true 3 6 := Classical.byContradiction (fun t => c12452 h t _x37 _x10 _x20 _x7 _x29 _x27)
  have h11 : ¬ p true 0 5 := fun t => c12457 h t h10 h9 h8 h7 h6 _x10 h1 h2 _x7 _x29 h5
  have h12 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h11)
  have h13 : ¬ p false 2 3 := fun t => c12461 h t _x37 _x10 _x20 _x7 _x29 _x27
  have h14 : p true 2 3 := Classical.byContradiction (fun t => c12 h h13 t)
  have h15 : ¬ p true 4 5 := fun t => c751 h h0 h3 h14 h10 h2 t
  have h16 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h15)
  have h17 : ¬ p false 5 6 := fun t => c502 h h5 h1 h4 h6 h16 t
  have h18 : ¬ p false 1 6 := fun t => c620 h h5 h12 h16 h6 h4 t
  have h19 : p true 5 6 := Classical.byContradiction (fun t => c21 h h17 t)
  have h20 : ¬ p true 1 4 := fun t => c12462 h t h19 h14 h12 h10 h6 h0 h1 h2 h4
  have h21 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h20)
  have h22 : ¬ p false 3 6 := fun t => c618 h h5 h12 h16 h21 h4 t
  have h23 : p false 2 4 := Classical.byContradiction (fun t => c1582 h h9 _x7 h13 t h18 h22 _x20 h17)
  have h24 : p false 2 5 := Classical.byContradiction (fun t => c1577 h h9 _x7 h13 t h18 h22 _x20 h17)
  exact c38 h h12 h1 h4 h6 h23 h24
theorem c12464 (_x16 : p false 3 4) (_x9 : ¬ p false 1 4) (_x12 : p false 2 3) (_x26 : p true 0 5) (_x15 : p false 2 6) (_x4 : ¬ p false 0 4) (_x2 : p false 0 2) (_x10 : ¬ p false 1 5) (_x1 : p false 0 1) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x8 : p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : ¬ p false 2 4 := fun t => c158 h _x6 _x1 _x8 _x16 t _x15
  have h4 : ¬ p false 2 5 := fun t => c12376 h t _x4 _x15 _x16 _x10 _x1 _x20 _x7 _x8 _x6
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c12378 h _x2 t h4 _x4 _x15 _x16 _x10 _x1 _x20 _x8 _x6)
  have h6 : ¬ p false 4 5 := fun t => c740 h _x6 h5 t _x16 _x12 _x15
  have h7 : p true 2 5 := Classical.byContradiction (fun t => c14 h h4 t)
  have h8 : ¬ p false 5 6 := fun t => c6874 h _x12 _x2 _x4 _x7 _x8 h3 h5 _x10 _x16 _x15 h6 t
  have h9 : ¬ p true 1 6 := fun t => c487 h _x26 h0 h1 t h2 h7
  have h10 : p false 3 5 := Classical.byContradiction (fun t => c1777 h _x4 _x9 h3 _x20 _x10 h4 t h8)
  have h11 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h9)
  exact c338 h h5 _x2 _x15 h11 _x8 h10
theorem c12465 (_x21 : ¬ p false 5 6) (_x5 : ¬ p false 0 5) (_x16 : ¬ p false 3 4) (_x9 : ¬ p false 1 4) (_x15 : p false 2 6) (_x4 : ¬ p false 0 4) (_x10 : ¬ p false 1 5) (_x1 : p false 0 1) (_x20 : ¬ p false 4 6) (_x8 : p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p false 3 5 := Classical.byContradiction (fun t => c1774 h _x4 _x9 _x16 _x20 _x5 _x10 t _x21)
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c1775 h _x4 _x9 _x16 _x20 _x5 _x10 t _x21)
  exact c278 h _x6 _x1 _x8 h0 h1 _x15
theorem c12466 (_x5 : ¬ p false 0 5) (_x16 : ¬ p false 3 4) (_x9 : ¬ p false 1 4) (_x18 : p false 3 6) (_x15 : p false 2 6) (_x4 : ¬ p false 0 4) (_x2 : p false 0 2) (_x10 : ¬ p false 1 5) (_x1 : p false 0 1) (_x20 : ¬ p false 4 6) (_x8 : p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c12465 h t _x5 _x16 _x9 _x15 _x4 _x10 _x1 _x20 _x8 _x6)
  have h1 : ¬ p false 2 5 := fun t => c284 h _x2 _x1 _x8 _x18 h0 t
  have h2 : ¬ p false 3 5 := fun t => c280 h _x2 _x1 _x8 t h0 _x15
  exact c1776 h _x4 _x9 _x16 _x20 _x5 _x10 h1 h2
theorem c12467 (_x9 : ¬ p false 1 4) (_x18 : p false 3 6) (_x12 : p false 2 3) (_x26 : p true 0 5) (_x15 : p false 2 6) (_x4 : ¬ p false 0 4) (_x2 : p false 0 2) (_x10 : ¬ p false 1 5) (_x1 : p false 0 1) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x8 : p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : ¬ p false 3 4 := fun t => c12464 h t _x9 _x12 _x26 _x15 _x4 _x2 _x10 _x1 _x20 _x7 _x8 _x6
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c12466 h t h3 _x9 _x18 _x15 _x4 _x2 _x10 _x1 _x20 _x8 _x6)
  have h5 : ¬ p false 5 6 := fun t => c276 h h4 _x1 _x8 _x12 _x15 t
  have h6 : ¬ p false 2 5 := fun t => c282 h h4 _x1 _x8 _x18 _x15 t
  have h7 : p true 2 5 := Classical.byContradiction (fun t => c14 h h6 t)
  have h8 : p false 3 5 := Classical.byContradiction (fun t => c1772 h _x4 _x9 h3 _x20 _x10 h6 t h5)
  have h9 : ¬ p true 1 6 := fun t => c487 h _x26 h0 h1 t h2 h7
  have h10 : ¬ p false 1 6 := fun t => c338 h h4 _x2 _x15 t _x8 h8
  exact c11 h h10 h9
theorem c12468 (_x21 : ¬ p false 5 6) (_x5 : ¬ p false 0 5) (_x16 : ¬ p false 3 4) (_x13 : ¬ p false 2 4) (_x15 : p false 2 6) (_x4 : ¬ p false 0 4) (_x10 : ¬ p false 1 5) (_x1 : p false 0 1) (_x20 : ¬ p false 4 6) (_x8 : p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p false 3 5 := Classical.byContradiction (fun t => c1769 h _x4 _x13 _x16 _x20 _x5 _x10 t _x21)
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c1770 h _x4 _x13 _x16 _x20 _x5 _x10 t _x21)
  exact c278 h _x6 _x1 _x8 h0 h1 _x15
theorem c12469 (_x5 : ¬ p false 0 5) (_x16 : ¬ p false 3 4) (_x13 : ¬ p false 2 4) (_x18 : p false 3 6) (_x15 : p false 2 6) (_x4 : ¬ p false 0 4) (_x2 : p false 0 2) (_x10 : ¬ p false 1 5) (_x1 : p false 0 1) (_x20 : ¬ p false 4 6) (_x8 : p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c12468 h t _x5 _x16 _x13 _x15 _x4 _x10 _x1 _x20 _x8 _x6)
  have h1 : ¬ p false 2 5 := fun t => c284 h _x2 _x1 _x8 _x18 h0 t
  have h2 : ¬ p false 3 5 := fun t => c280 h _x2 _x1 _x8 t h0 _x15
  exact c1771 h _x4 _x13 _x16 _x20 _x5 _x10 h1 h2
theorem c12470 (_x18 : p false 3 6) (_x12 : p false 2 3) (_x26 : p true 0 5) (_x15 : p false 2 6) (_x4 : ¬ p false 0 4) (_x2 : p false 0 2) (_x10 : ¬ p false 1 5) (_x1 : p false 0 1) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x8 : p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : p false 1 4 := Classical.byContradiction (fun t => c12467 h t _x18 _x12 _x26 _x15 _x4 _x2 _x10 _x1 _x20 _x7 _x8 _x6)
  have h3 : ¬ p false 2 4 := fun t => c210 h _x6 _x2 t h2 _x8 _x18
  have h4 : ¬ p false 3 4 := fun t => c172 h _x2 _x1 h2 t _x18 _x15
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c13 h h3 t)
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c12469 h t h4 h3 _x18 _x15 _x4 _x2 _x10 _x1 _x20 _x8 _x6)
  have h7 : ¬ p false 5 6 := fun t => c276 h h6 _x1 _x8 _x12 _x15 t
  have h8 : ¬ p false 2 5 := fun t => c282 h h6 _x1 _x8 _x18 _x15 t
  have h9 : p true 5 6 := Classical.byContradiction (fun t => c21 h h7 t)
  have h10 : p false 3 5 := Classical.byContradiction (fun t => c1767 h _x4 h3 h4 _x20 _x10 h8 t h7)
  have h11 : ¬ p true 1 6 := fun t => c477 h _x26 h0 h5 h1 t h9
  have h12 : ¬ p false 1 6 := fun t => c338 h h6 _x2 _x15 t _x8 h10
  exact c11 h h12 h11
theorem c12471 (_x5 : ¬ p false 0 5) (_x16 : ¬ p false 3 4) (_x9 : ¬ p false 1 4) (_x12 : p false 2 3) (_x15 : p false 2 6) (_x4 : ¬ p false 0 4) (_x2 : p false 0 2) (_x10 : ¬ p false 1 5) (_x1 : p false 0 1) (_x20 : ¬ p false 4 6) (_x8 : p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c12465 h t _x5 _x16 _x9 _x15 _x4 _x10 _x1 _x20 _x8 _x6)
  have h1 : ¬ p false 2 5 := fun t => c274 h _x6 _x1 _x8 _x12 t h0
  have h2 : ¬ p false 3 5 := fun t => c280 h _x2 _x1 _x8 t h0 _x15
  exact c1776 h _x4 _x9 _x16 _x20 _x5 _x10 h1 h2
theorem c12472 (_x9 : ¬ p false 1 4) (_x11 : p false 1 6) (_x12 : p false 2 3) (_x26 : p true 0 5) (_x15 : p false 2 6) (_x4 : ¬ p false 0 4) (_x2 : p false 0 2) (_x10 : ¬ p false 1 5) (_x1 : p false 0 1) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x8 : p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p false 3 4 := fun t => c12464 h t _x9 _x12 _x26 _x15 _x4 _x2 _x10 _x1 _x20 _x7 _x8 _x6
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c12471 h t h0 _x9 _x12 _x15 _x4 _x2 _x10 _x1 _x20 _x8 _x6)
  have h2 : ¬ p false 5 6 := fun t => c276 h h1 _x1 _x8 _x12 _x15 t
  have h3 : ¬ p false 2 5 := fun t => c376 h _x6 h1 t _x12 _x8 _x11
  have h4 : ¬ p false 3 5 := fun t => c338 h h1 _x2 _x15 _x11 _x8 t
  exact c1772 h _x4 _x9 h0 _x20 _x10 h3 h4 h2
theorem c12473 (_x21 : ¬ p false 5 6) (_x5 : ¬ p false 0 5) (_x9 : p false 1 4) (_x39 : p true 3 6) (_x26 : p true 0 5) (_x36 : ¬ p true 2 6) (_x4 : ¬ p false 0 4) (_x37 : p true 3 4) (_x10 : ¬ p false 1 5) (_x1 : p false 0 1) (_x20 : ¬ p false 4 6) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h3 : ¬ p true 2 3 := fun t => c141 h _x26 h1 _x37 t _x28 h2
  have h4 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h3)
  have h5 : ¬ p false 3 4 := fun t => c170 h _x6 _x1 _x9 t h4 h0
  have h6 : ¬ p true 1 6 := fun t => c601 h _x26 h1 _x37 _x39 t h2
  have h7 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h9 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h10 : p false 2 4 := Classical.byContradiction (fun t => c12468 h _x21 _x5 h5 t h0 _x4 _x10 _x1 _x20 h8 _x6)
  have h11 : ¬ p true 0 1 := fun t => c535 h h1 t h2 h9 _x39 _x37
  have h12 : ¬ p true 2 4 := fun t => c757 h h2 _x28 t _x37 _x39 h9
  have h13 : ¬ p true 0 2 := fun t => c437 h h1 t _x28 h2 h9 h7
  have h14 : ¬ p false 0 3 := fun t => c230 h _x6 t h8 _x9 h10 h0
  have h15 : p true 1 4 := Classical.byContradiction (fun t => c1205 h h11 _x29 t h6 h13 h3 h12 _x36)
  have h16 : p true 0 3 := Classical.byContradiction (fun t => c3 h h14 t)
  exact c583 h _x26 h16 _x39 h7 h15 h2
theorem c12474 (_x21 : p false 5 6) (_x32 : ¬ p true 1 6) (_x39 : p true 3 6) (_x33 : ¬ p true 2 3) (_x36 : ¬ p true 2 6) (_x25 : p true 0 4) (_x2 : p false 0 2) (_x37 : p true 3 4) (_x31 : p true 1 5) (_x1 : p false 0 1) (_x41 : p true 4 6) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : ¬ p false 2 5 := fun t => c274 h _x6 _x1 h2 h0 t _x21
  have h4 : ¬ p false 3 5 := fun t => c280 h _x2 _x1 h2 t _x21 h1
  have h5 : p true 2 5 := Classical.byContradiction (fun t => c14 h h3 t)
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h h4 t)
  have h7 : ¬ p true 0 1 := fun t => c31 h _x25 t _x28 h5 h6 _x37
  have h8 : ¬ p true 0 2 := fun t => c79 h _x25 t _x28 _x31 h6 _x37
  have h9 : ¬ p true 2 4 := fun t => c763 h _x31 _x28 t _x41 _x39 h6
  have h10 : ¬ p true 1 4 := fun t => c769 h t _x28 h5 h6 _x39 _x41
  exact c1205 h h7 _x29 h10 _x32 h8 _x33 h9 _x36
theorem c12475 (_x26 : p true 0 5) (_x36 : ¬ p true 2 6) (_x4 : ¬ p false 0 4) (_x2 : p false 0 2) (_x37 : p true 3 4) (_x10 : ¬ p false 1 5) (_x1 : p false 0 1) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h3 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h6 : ¬ p true 2 3 := fun t => c141 h _x26 h1 _x37 t h4 h2
  have h7 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h6)
  have h8 : ¬ p false 3 6 := fun t => c12470 h t h7 _x26 h0 _x4 _x2 _x10 _x1 _x20 _x7 h5 _x6
  have h9 : p true 3 6 := Classical.byContradiction (fun t => c18 h h8 t)
  have h10 : ¬ p true 1 6 := fun t => c601 h _x26 h1 _x37 h9 t h2
  have h11 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h10)
  have h12 : p false 1 4 := Classical.byContradiction (fun t => c12472 h t h11 h7 _x26 h0 _x4 _x2 _x10 _x1 _x20 _x7 h5 _x6)
  have h13 : ¬ p false 5 6 := fun t => c12474 h t h10 h9 h6 _x36 h1 _x2 _x37 h2 _x1 h3 h4 _x29 _x6
  have h14 : p true 5 6 := Classical.byContradiction (fun t => c21 h h13 t)
  have h15 : p false 0 5 := Classical.byContradiction (fun t => c12473 h h13 t h12 h9 _x26 _x36 _x4 _x37 _x10 _x1 _x20 h4 _x29 _x6)
  have h16 : ¬ p true 0 1 := fun t => c535 h h1 t h2 h14 h9 _x37
  have h17 : ¬ p true 2 4 := fun t => c757 h h2 h4 t _x37 h9 h14
  have h18 : ¬ p true 0 2 := fun t => c437 h h1 t h4 h2 h14 h3
  have h19 : ¬ p false 2 5 := fun t => c376 h _x6 h15 t h7 h5 h11
  have h20 : p true 1 4 := Classical.byContradiction (fun t => c1205 h h16 _x29 t h10 h18 h6 h17 _x36)
  have h21 : p true 2 5 := Classical.byContradiction (fun t => c14 h h19 t)
  exact c775 h h20 h4 h21 h14 h9 _x37
theorem c12476 (_x16 : p false 3 4) (_x21 : ¬ p false 5 6) (_x9 : ¬ p false 1 4) (_x36 : ¬ p true 2 6) (_x4 : ¬ p false 0 4) (_x2 : p false 0 2) (_x10 : ¬ p false 1 5) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h4 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h5 : ¬ p true 0 2 := fun t => c437 h h3 t h2 h1 h4 h0
  have h6 : p true 3 4 := Classical.byContradiction (fun t => c12463 h t _x10 _x20 _x7 _x29 _x27)
  have h7 : ¬ p true 2 3 := fun t => c745 h h1 h2 t h6 h0 h4
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h9 : p false 0 1 := Classical.byContradiction (fun t => c12373 h t _x20 _x7 _x29 _x27)
  have h10 : ¬ p true 0 5 := fun t => c12475 h t _x36 _x4 _x2 h6 _x10 h9 _x20 _x7 _x29 h8
  have h11 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h10)
  have h12 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h13 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h14 : ¬ p false 2 4 := fun t => c158 h h8 h9 h13 _x16 t h12
  have h15 : ¬ p false 2 5 := fun t => c12376 h t _x4 h12 _x16 _x10 h9 _x20 _x7 h13 h8
  have h16 : p true 2 4 := Classical.byContradiction (fun t => c13 h h14 t)
  have h17 : p false 3 5 := Classical.byContradiction (fun t => c1777 h _x4 _x9 h14 _x20 _x10 h15 t _x21)
  have h18 : p true 2 5 := Classical.byContradiction (fun t => c14 h h15 t)
  have h19 : ¬ p true 3 6 := fun t => c757 h h1 h2 h16 h6 t h4
  have h20 : ¬ p false 1 6 := fun t => c338 h h11 _x2 h12 t h13 h17
  have h21 : ¬ p true 0 1 := fun t => c389 h h3 t h2 h18 h4 h0
  have h22 : p true 3 5 := Classical.byContradiction (fun t => c999 h h21 h5 h10 _x27 _x29 h7 t h19)
  have h23 : p true 1 6 := Classical.byContradiction (fun t => c11 h h20 t)
  exact c767 h h23 h2 h18 h22 h6 h0
theorem c12477 (_x39 : ¬ p true 3 6) (_x16 : ¬ p false 3 4) (_x21 : ¬ p false 5 6) (_x9 : ¬ p false 1 4) (_x26 : ¬ p true 0 5) (_x15 : p false 2 6) (_x4 : ¬ p false 0 4) (_x2 : p false 0 2) (_x37 : p true 3 4) (_x10 : ¬ p false 1 5) (_x1 : p false 0 1) (_x20 : ¬ p false 4 6) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h3 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h4 : ¬ p true 0 2 := fun t => c437 h h2 t _x28 h1 h3 h0
  have h5 : ¬ p true 2 3 := fun t => c745 h h1 _x28 t _x37 h0 h3
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h8 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h9 : ¬ p false 2 5 := fun t => c282 h h6 _x1 h7 h8 _x15 t
  have h10 : p true 2 5 := Classical.byContradiction (fun t => c14 h h9 t)
  have h11 : p false 3 5 := Classical.byContradiction (fun t => c1772 h _x4 _x9 _x16 _x20 _x10 h9 t _x21)
  have h12 : ¬ p true 0 1 := fun t => c389 h h2 t _x28 h10 h3 h0
  have h13 : ¬ p false 1 6 := fun t => c338 h h6 _x2 _x15 t h7 h11
  have h14 : p true 3 5 := Classical.byContradiction (fun t => c999 h h12 h4 _x26 _x27 _x29 h5 t _x39)
  have h15 : p true 1 6 := Classical.byContradiction (fun t => c11 h h13 t)
  exact c767 h h15 _x28 h10 h14 _x37 h0
theorem c12478 (_x21 : ¬ p false 5 6) (_x9 : ¬ p false 1 4) (_x36 : ¬ p true 2 6) (_x4 : ¬ p false 0 4) (_x2 : p false 0 2) (_x10 : ¬ p false 1 5) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c12373 h t _x20 _x7 _x29 _x27)
  have h3 : p true 3 4 := Classical.byContradiction (fun t => c12463 h t _x10 _x20 _x7 _x29 _x27)
  have h4 : ¬ p true 0 5 := fun t => c12475 h t _x36 _x4 _x2 h3 _x10 h2 _x20 _x7 _x29 h1
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h6 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h7 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h8 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h9 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h10 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h11 : ¬ p true 2 3 := fun t => c745 h h7 h9 t h3 h8 h10
  have h12 : ¬ p false 3 4 := fun t => c12476 h t _x21 _x9 _x36 _x4 _x2 _x10 _x20 _x7 _x29 _x27
  have h13 : p true 3 6 := Classical.byContradiction (fun t => c12477 h t h12 _x21 _x9 h4 h5 _x4 _x2 h3 _x10 h2 _x20 h9 _x29 _x27)
  have h14 : ¬ p true 0 1 := fun t => c535 h h6 t h7 h10 h13 h3
  have h15 : ¬ p true 2 4 := fun t => c757 h h7 h9 t h3 h13 h10
  have h16 : ¬ p true 0 3 := fun t => c585 h h6 t h13 h10 h7 h0
  have h17 : ¬ p true 2 5 := fun t => c775 h h0 h9 t h10 h13 h3
  exact c947 h h14 h16 h4 _x27 h11 h15 h17 _x36
theorem c12479 (_x16 : p false 3 4) (_x23 : ¬ p true 0 2) (_x42 : ¬ p true 5 6) (_x38 : p true 3 5) (_x33 : p true 2 3) (_x30 : p true 1 4) (_x26 : ¬ p true 0 5) (_x36 : ¬ p true 2 6) (_x4 : ¬ p false 0 4) (_x10 : ¬ p false 1 5) (_x1 : p false 0 1) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x8 : p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h3 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : ¬ p false 2 4 := fun t => c158 h _x6 _x1 _x8 _x16 t h0
  have h6 : ¬ p false 2 5 := fun t => c12376 h t _x4 h0 _x16 _x10 _x1 _x20 _x7 _x8 _x6
  have h7 : p true 2 4 := Classical.byContradiction (fun t => c13 h h5 t)
  have h8 : p true 2 5 := Classical.byContradiction (fun t => c14 h h6 t)
  have h9 : ¬ p true 3 6 := fun t => c763 h h2 h4 h7 h3 t _x38
  have h10 : ¬ p true 0 1 := fun t => c63 h h1 t h2 _x38 _x33 h7
  have h11 : ¬ p true 1 6 := fun t => c855 h t h2 _x38 _x33 h7 h3
  exact c3610 h _x26 _x23 h10 _x30 h9 h11 h2 _x33 _x42 _x36 h8
theorem c12480 (_x39 : ¬ p true 3 6) (_x23 : ¬ p true 0 2) (_x42 : ¬ p true 5 6) (_x33 : p true 2 3) (_x30 : p true 1 4) (_x26 : ¬ p true 0 5) (_x36 : ¬ p true 2 6) (_x25 : p true 0 4) (_x37 : p true 3 4) (_x31 : p true 1 5) (_x1 : p false 0 1) (_x41 : p true 4 6) (_x8 : p false 1 3) : False := by
  have h0 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h2 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h3 : ¬ p false 2 5 := fun t => c282 h h0 _x1 _x8 h2 h1 t
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c14 h h3 t)
  have h5 : ¬ p true 0 1 := fun t => c59 h _x25 t _x31 h4 _x33 _x37
  have h6 : ¬ p true 1 6 := fun t => c851 h t _x31 h4 _x33 _x37 _x41
  exact c3610 h _x26 _x23 h5 _x30 _x39 h6 _x31 _x33 _x42 _x36 h4
theorem c12481 (_x9 : ¬ p false 1 4) (_x36 : ¬ p true 2 6) (_x4 : ¬ p false 0 4) (_x2 : p false 0 2) (_x10 : ¬ p false 1 5) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c12373 h t _x20 _x7 _x29 _x27)
  have h2 : p true 3 4 := Classical.byContradiction (fun t => c12463 h t _x10 _x20 _x7 _x29 _x27)
  have h3 : ¬ p true 0 5 := fun t => c12475 h t _x36 _x4 _x2 h2 _x10 h1 _x20 _x7 _x29 h0
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h6 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h7 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h8 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h9 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h10 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h11 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h12 : p false 5 6 := Classical.byContradiction (fun t => c12478 h t _x9 _x36 _x4 _x2 _x10 _x20 _x7 _x29 _x27)
  have h13 : ¬ p false 2 3 := fun t => c276 h h4 h1 h10 t h5 h12
  have h14 : ¬ p false 3 5 := fun t => c280 h _x2 h1 h10 t h12 h5
  have h15 : p true 2 3 := Classical.byContradiction (fun t => c12 h h13 t)
  have h16 : p true 3 5 := Classical.byContradiction (fun t => c17 h h14 t)
  have h17 : ¬ p true 5 6 := fun t => c745 h h7 h9 h15 h2 h8 t
  have h18 : ¬ p true 0 2 := fun t => c79 h h6 t h9 h7 h16 h2
  have h19 : ¬ p false 3 4 := fun t => c12479 h t h18 h17 h16 h15 h11 h3 _x36 _x4 _x10 h1 _x20 _x7 h10 h0
  have h20 : p true 3 6 := Classical.byContradiction (fun t => c12480 h t h18 h17 h15 h11 h3 _x36 h6 h2 h7 h1 h8 h10)
  have h21 : ¬ p true 2 4 := fun t => c763 h h7 h9 t h8 h20 h16
  have h22 : ¬ p true 4 5 := fun t => c751 h h7 h9 h15 h20 h8 t
  have h23 : ¬ p true 2 5 := fun t => c849 h h7 h11 h8 h20 h15 t
  have h24 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h21)
  have h25 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h22)
  have h26 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h23)
  have h27 : ¬ p false 1 6 := fun t => c7895 h t h5 h1 h25 h2 h12 h9 h24 h11 h16
  have h28 : ¬ p false 3 6 := fun t => c282 h h4 h1 h10 t h5 h26
  exact c1212 h _x7 _x9 _x10 h27 h13 h19 h14 h28
theorem c12482 (_x39 : ¬ p true 3 6) (_x12 : p false 2 3) (_x9 : p false 1 4) (_x26 : ¬ p true 0 5) (_x15 : p false 2 6) (_x4 : ¬ p false 0 4) (_x2 : p false 0 2) (_x37 : p true 3 4) (_x10 : ¬ p false 1 5) (_x1 : p false 0 1) (_x20 : ¬ p false 4 6) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h5 : ¬ p false 5 6 := fun t => c276 h h3 _x1 h4 _x12 _x15 t
  have h6 : p true 5 6 := Classical.byContradiction (fun t => c21 h h5 t)
  have h7 : ¬ p true 0 2 := fun t => c437 h h2 t _x28 h1 h6 h0
  have h8 : ¬ p true 2 3 := fun t => c745 h h1 _x28 t _x37 h0 h6
  have h9 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h10 : ¬ p false 3 4 := fun t => c170 h h9 _x1 _x9 t _x12 _x15
  have h11 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h12 : ¬ p false 2 5 := fun t => c282 h h3 _x1 h4 h11 _x15 t
  have h13 : ¬ p false 2 4 := fun t => c210 h h9 _x2 t _x9 h4 h11
  have h14 : p true 2 5 := Classical.byContradiction (fun t => c14 h h12 t)
  have h15 : p false 3 5 := Classical.byContradiction (fun t => c1767 h _x4 h13 h10 _x20 _x10 h12 t h5)
  have h16 : ¬ p true 0 1 := fun t => c389 h h2 t _x28 h14 h6 h0
  have h17 : ¬ p false 1 6 := fun t => c338 h h3 _x2 _x15 t h4 h15
  have h18 : p true 3 5 := Classical.byContradiction (fun t => c999 h h16 h7 _x26 _x27 _x29 h8 t _x39)
  have h19 : p true 1 6 := Classical.byContradiction (fun t => c11 h h17 t)
  exact c767 h h19 _x28 h14 h18 _x37 h0
theorem c12483 (_x12 : p false 2 3) (_x9 : p false 1 4) (_x26 : ¬ p true 0 5) (_x15 : p false 2 6) (_x4 : ¬ p false 0 4) (_x2 : p false 0 2) (_x37 : p true 3 4) (_x10 : ¬ p false 1 5) (_x1 : p false 0 1) (_x20 : ¬ p false 4 6) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : ¬ p false 5 6 := fun t => c276 h h0 _x1 h3 _x12 _x15 t
  have h5 : ¬ p false 4 5 := fun t => c82 h h0 _x2 _x12 h3 _x9 t
  have h6 : p true 5 6 := Classical.byContradiction (fun t => c21 h h4 t)
  have h7 : p true 4 5 := Classical.byContradiction (fun t => c19 h h5 t)
  have h8 : p true 3 6 := Classical.byContradiction (fun t => c12482 h t _x12 _x9 _x26 _x15 _x4 _x2 _x37 _x10 _x1 _x20 _x28 _x29 _x27)
  have h9 : ¬ p true 2 4 := fun t => c757 h h1 _x28 t _x37 h8 h6
  have h10 : ¬ p true 3 5 := fun t => c2314 h _x27 _x37 t h8 h7 h2 h6
  have h11 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h9)
  have h12 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h10)
  exact c90 h h0 _x2 h11 _x9 h3 h12
theorem c12484 (_x36 : ¬ p true 2 6) (_x4 : ¬ p false 0 4) (_x2 : p false 0 2) (_x10 : ¬ p false 1 5) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c12463 h t _x10 _x20 _x7 _x29 _x27)
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c12373 h t _x20 _x7 _x29 _x27)
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h8 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h9 : ¬ p true 0 5 := fun t => c12475 h t _x36 _x4 _x2 h1 _x10 h3 _x20 _x7 _x29 h7
  have h10 : p false 1 4 := Classical.byContradiction (fun t => c12481 h t _x36 _x4 _x2 _x10 _x20 _x7 _x29 _x27)
  have h11 : ¬ p false 2 3 := fun t => c12483 h t h10 h9 h8 _x4 _x2 h1 _x10 h3 _x20 h5 _x29 _x27
  have h12 : p true 2 3 := Classical.byContradiction (fun t => c12 h h11 t)
  have h13 : ¬ p true 5 6 := fun t => c745 h h2 h5 h12 h1 h4 t
  have h14 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h13)
  have h15 : ¬ p false 4 5 := fun t => c400 h _x2 h3 h10 t h14 h8
  have h16 : ¬ p false 3 5 := fun t => c280 h _x2 h3 h6 t h14 h8
  have h17 : p true 4 5 := Classical.byContradiction (fun t => c19 h h15 t)
  have h18 : p true 3 5 := Classical.byContradiction (fun t => c17 h h16 t)
  have h19 : ¬ p true 3 6 := fun t => c751 h h2 h5 h12 t h4 h17
  have h20 : ¬ p true 0 3 := fun t => c117 h h0 t h12 h5 h2 h17
  have h21 : ¬ p true 0 2 := fun t => c79 h h0 t h5 h2 h18 h1
  have h22 : ¬ p true 1 6 := fun t => c747 h t h5 h12 h18 h17 h4
  have h23 : ¬ p true 0 1 := fun t => c25 h h0 t h5 h12 h18 h17
  exact c1155 h h23 h21 h20 h9 h22 _x36 h19 h13
theorem c12485 (_x39 : ¬ p true 3 6) (_x23 : ¬ p true 0 2) (_x33 : ¬ p true 2 3) (_x42 : p true 5 6) (_x12 : p false 2 3) (_x26 : ¬ p true 0 5) (_x38 : ¬ p true 3 5) (_x36 : p true 2 6) (_x25 : p true 0 4) (_x31 : p true 1 5) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h2 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c999 h t _x23 _x26 _x27 _x29 _x33 _x38 _x39)
  exact c12209 h _x42 h2 h0 _x36 _x25 _x12 _x31 h3 _x28 h1
theorem c12486 (_x42 : p true 5 6) (_x12 : p false 2 3) (_x36 : p true 2 6) (_x25 : p true 0 4) (_x37 : p true 3 4) (_x31 : p true 1 5) (_x1 : p false 0 1) (_x41 : p true 4 6) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : ¬ p true 0 5 := fun t => c489 h t _x25 _x41 _x36 _x28 _x31
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h0)
  have h2 : ¬ p true 3 5 := fun t => c783 h _x31 _x28 _x36 _x41 _x37 t
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : ¬ p true 2 3 := fun t => c745 h _x31 _x28 t _x37 _x41 _x42
  have h5 : ¬ p true 0 2 := fun t => c437 h _x25 t _x28 _x31 _x42 _x41
  have h6 : p true 3 6 := Classical.byContradiction (fun t => c12485 h t h5 h4 _x42 _x12 h0 h2 _x36 _x25 _x31 _x28 _x29 _x27)
  have h7 : ¬ p true 4 5 := fun t => c779 h _x31 _x28 _x36 h6 _x37 t
  have h8 : ¬ p true 2 4 := fun t => c757 h _x31 _x28 t _x37 h6 _x42
  have h9 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h7)
  have h10 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h8)
  exact c34 h h1 _x1 h3 _x12 h10 h9
theorem c12487 (_x12 : p false 2 3) (_x30 : p true 1 4) (_x36 : p true 2 6) (_x25 : p true 0 4) (_x2 : p false 0 2) (_x37 : p true 3 4) (_x31 : p true 1 5) (_x1 : p false 0 1) (_x41 : p true 4 6) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : ¬ p true 3 5 := fun t => c783 h _x31 _x28 _x36 _x41 _x37 t
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h0)
  have h2 : ¬ p true 0 5 := fun t => c489 h t _x25 _x41 _x36 _x28 _x31
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h5 : ¬ p true 5 6 := fun t => c12486 h t _x12 _x36 _x25 _x37 _x31 _x1 _x41 _x28 _x29 _x27
  have h6 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h5)
  have h7 : ¬ p false 1 6 := fun t => c308 h _x2 _x1 t h6 h1 _x12
  have h8 : ¬ p false 2 5 := fun t => c274 h h4 _x1 h3 _x12 t h6
  have h9 : p true 1 6 := Classical.byContradiction (fun t => c11 h h7 t)
  have h10 : p true 2 5 := Classical.byContradiction (fun t => c14 h h8 t)
  have h11 : ¬ p true 0 2 := fun t => c453 h _x25 t h10 _x31 h9 _x41
  have h12 : ¬ p true 3 6 := fun t => c841 h _x31 _x30 _x37 t _x36 h10
  have h13 : ¬ p true 0 1 := fun t => c409 h _x25 t _x31 h10 _x36 _x41
  have h14 : ¬ p true 2 3 := fun t => c851 h h9 _x31 h10 t _x37 _x41
  exact c999 h h13 h11 h2 _x27 _x29 h14 h0 h12
theorem c12488 (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) (_x21 : p false 5 6) (_x12 : ¬ p false 2 3) (_x9 : ¬ p false 1 4) (_x4 : ¬ p false 0 4) (_x1 : p false 0 1) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x8 : p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c1465 h _x7 _x12 _x14 _x15 _x4 _x9 t _x20)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c1464 h _x7 _x12 _x14 _x15 _x4 _x9 t _x20)
  exact c502 h _x6 _x1 _x8 h0 h1 _x21
theorem c12489 (_x9 : ¬ p false 1 4) (_x4 : ¬ p false 0 4) (_x2 : p false 0 2) (_x10 : ¬ p false 1 5) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 3 4 := Classical.byContradiction (fun t => c12463 h t _x10 _x20 _x7 _x29 _x27)
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c12484 h t _x4 _x2 _x10 _x20 _x7 _x29 _x27)
  have h5 : ¬ p true 3 5 := fun t => c783 h h2 h3 h4 h1 h0 t
  have h6 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h5)
  have h7 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h8 : p false 0 1 := Classical.byContradiction (fun t => c12373 h t _x20 _x7 _x29 _x27)
  have h9 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h10 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h11 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h12 : ¬ p false 2 3 := fun t => c12487 h t h11 h4 h7 _x2 h0 h2 h8 h1 h3 _x29 _x27
  have h13 : p true 2 3 := Classical.byContradiction (fun t => c12 h h12 t)
  have h14 : ¬ p true 5 6 := fun t => c745 h h2 h3 h13 h0 h1 t
  have h15 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h14)
  have h16 : ¬ p false 2 6 := fun t => c280 h _x2 h8 h9 h6 h15 t
  have h17 : p false 2 5 := Classical.byContradiction (fun t => c12488 h t h16 h15 h12 _x9 _x4 h8 _x20 _x7 h9 h10)
  have h18 : ¬ p false 3 6 := fun t => c284 h _x2 h8 h9 t h15 h17
  have h19 : ¬ p false 1 6 := fun t => c334 h h10 _x2 h17 h6 h9 t
  have h20 : p true 3 6 := Classical.byContradiction (fun t => c18 h h18 t)
  have h21 : p true 1 6 := Classical.byContradiction (fun t => c11 h h19 t)
  have h22 : ¬ p true 4 5 := fun t => c779 h h2 h3 h4 h20 h0 t
  have h23 : ¬ p true 0 1 := fun t => c151 h h7 t h3 h4 h20 h0
  have h24 : ¬ p true 2 5 := fun t => c841 h h2 h11 h0 h20 h4 t
  have h25 : ¬ p true 0 3 := fun t => c249 h h7 t h20 h4 h3 h11
  have h26 : ¬ p true 0 2 := fun t => c209 h h7 t h13 h20 h21 h11
  exact c1102 h h23 h26 h25 _x27 h24 h5 h22 h14
theorem c12490 (_x12 : p false 2 3) (_x9 : p false 1 4) (_x36 : p true 2 6) (_x25 : p true 0 4) (_x2 : p false 0 2) (_x37 : p true 3 4) (_x31 : p true 1 5) (_x1 : p false 0 1) (_x41 : p true 4 6) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : ¬ p true 0 5 := fun t => c489 h t _x25 _x41 _x36 _x28 _x31
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h0)
  have h2 : ¬ p true 3 5 := fun t => c783 h _x31 _x28 _x36 _x41 _x37 t
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h2)
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h6 : ¬ p false 4 5 := fun t => c82 h h1 _x2 _x12 h4 _x9 t
  have h7 : ¬ p true 5 6 := fun t => c12486 h t _x12 _x36 _x25 _x37 _x31 _x1 _x41 _x28 _x29 _x27
  have h8 : p true 4 5 := Classical.byContradiction (fun t => c19 h h6 t)
  have h9 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h7)
  have h10 : ¬ p true 3 6 := fun t => c779 h _x31 _x28 _x36 t _x37 h8
  have h11 : ¬ p false 1 6 := fun t => c308 h _x2 _x1 t h9 h3 _x12
  have h12 : ¬ p false 2 5 := fun t => c274 h h5 _x1 h4 _x12 t h9
  have h13 : p true 1 6 := Classical.byContradiction (fun t => c11 h h11 t)
  have h14 : p true 2 5 := Classical.byContradiction (fun t => c14 h h12 t)
  have h15 : ¬ p true 0 2 := fun t => c453 h _x25 t h14 _x31 h13 _x41
  have h16 : ¬ p true 2 3 := fun t => c861 h h13 _x31 h8 _x37 t _x36
  have h17 : ¬ p true 0 1 := fun t => c421 h _x25 t h13 _x36 h14 h8
  exact c999 h h17 h15 h0 _x27 _x29 h16 h2 h10
theorem c12491 (_x18 : p false 3 6) (_x16 : ¬ p false 3 4) (_x15 : ¬ p false 2 6) (_x21 : p false 5 6) (_x12 : ¬ p false 2 3) (_x9 : p false 1 4) (_x5 : p false 0 5) (_x4 : ¬ p false 0 4) (_x2 : p false 0 2) (_x1 : p false 0 1) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x8 : p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p false 4 5 := fun t => c618 h _x6 _x5 t _x9 _x8 _x18
  have h1 : ¬ p false 2 5 := fun t => c284 h _x2 _x1 _x8 _x18 _x21 t
  exact c1463 h _x7 _x12 h1 _x15 _x4 _x16 h0 _x20
theorem c12492 (_x4 : ¬ p false 0 4) (_x2 : p false 0 2) (_x10 : ¬ p false 1 5) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 3 4 := Classical.byContradiction (fun t => c12463 h t _x10 _x20 _x7 _x29 _x27)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c12373 h t _x20 _x7 _x29 _x27)
  have h3 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h7 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h8 : p true 2 6 := Classical.byContradiction (fun t => c12484 h t _x4 _x2 _x10 _x20 _x7 _x29 _x27)
  have h9 : ¬ p true 3 5 := fun t => c783 h h1 h4 h8 h3 h0 t
  have h10 : ¬ p true 0 5 := fun t => c489 h t h7 h3 h8 h4 h1
  have h11 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h9)
  have h12 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h10)
  have h13 : p false 1 4 := Classical.byContradiction (fun t => c12489 h t _x4 _x2 _x10 _x20 _x7 _x29 _x27)
  have h14 : ¬ p false 2 4 := fun t => c90 h h12 _x2 t h13 h5 h11
  have h15 : p true 2 4 := Classical.byContradiction (fun t => c13 h h14 t)
  have h16 : ¬ p false 2 3 := fun t => c12490 h t h13 h8 h7 _x2 h0 h1 h2 h3 h4 _x29 _x27
  have h17 : p true 2 3 := Classical.byContradiction (fun t => c12 h h16 t)
  have h18 : ¬ p true 5 6 := fun t => c745 h h1 h4 h17 h0 h3 t
  have h19 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h18)
  have h20 : ¬ p false 2 6 := fun t => c280 h _x2 h2 h5 h11 h19 t
  have h21 : ¬ p false 3 4 := fun t => c514 h h6 h2 h13 t h11 h19
  have h22 : ¬ p false 3 6 := fun t => c12491 h t h21 h20 h19 h16 h13 h12 _x4 _x2 h2 _x20 _x7 h5 h6
  have h23 : p true 3 6 := Classical.byContradiction (fun t => c18 h h22 t)
  have h24 : ¬ p true 4 5 := fun t => c779 h h1 h4 h8 h23 h0 t
  have h25 : ¬ p true 0 1 := fun t => c151 h h7 t h4 h8 h23 h0
  have h26 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h24)
  have h27 : ¬ p false 0 3 := fun t => c550 h h6 t h5 h13 h26 h19
  have h28 : p true 0 3 := Classical.byContradiction (fun t => c3 h h27 t)
  have h29 : ¬ p true 1 6 := fun t => c247 h h7 h28 h23 t h4 h15
  have h30 : ¬ p true 1 4 := fun t => c249 h h7 h28 h23 h8 h4 t
  exact c1343 h h25 _x29 h30 h29 h10 h9 h24 h18
theorem c12493 (_x39 : ¬ p true 3 6) (_x21 : ¬ p false 5 6) (_x9 : ¬ p false 1 4) (_x15 : p false 2 6) (_x4 : p false 0 4) (_x2 : p false 0 2) (_x37 : p true 3 4) (_x10 : ¬ p false 1 5) (_x1 : p false 0 1) (_x20 : ¬ p false 4 6) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : ¬ p false 0 3 := fun t => c4639 h _x37 _x4 t _x2 _x1
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c3 h h0 t)
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h3 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h4 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h5 : ¬ p true 0 1 := fun t => c537 h h1 t h3 h4 h2 _x37
  have h6 : ¬ p true 2 3 := fun t => c745 h h3 _x28 t _x37 h2 h4
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h9 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h10 : ¬ p false 2 4 := fun t => c162 h _x4 _x1 h8 h9 _x15 t
  have h11 : p true 2 4 := Classical.byContradiction (fun t => c13 h h10 t)
  have h12 : ¬ p true 0 5 := fun t => c125 h t h1 _x37 h11 _x28 h3
  have h13 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h12)
  have h14 : ¬ p false 2 5 := fun t => c282 h h13 _x1 h8 h9 _x15 t
  have h15 : p true 2 5 := Classical.byContradiction (fun t => c14 h h14 t)
  have h16 : ¬ p true 0 2 := fun t => c101 h h1 t h15 h3 h7 _x37
  have h17 : p true 3 5 := Classical.byContradiction (fun t => c999 h h5 h16 h12 _x27 _x29 h6 t _x39)
  have h18 : ¬ p true 1 6 := fun t => c767 h t _x28 h15 h17 _x37 h2
  have h19 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h18)
  have h20 : ¬ p false 3 4 := fun t => c218 h _x4 _x2 _x15 h19 h8 t
  have h21 : ¬ p false 3 5 := fun t => c338 h h13 _x2 _x15 h19 h8 t
  exact c1762 h _x9 h10 h20 _x20 _x10 h14 h21 _x21
theorem c12494 (_x21 : ¬ p false 5 6) (_x9 : ¬ p false 1 4) (_x36 : ¬ p true 2 6) (_x4 : p false 0 4) (_x2 : p false 0 2) (_x37 : p true 3 4) (_x10 : ¬ p false 1 5) (_x1 : p false 0 1) (_x20 : ¬ p false 4 6) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h2 : ¬ p false 0 3 := fun t => c4639 h _x37 _x4 t _x2 _x1
  have h3 : p true 0 3 := Classical.byContradiction (fun t => c3 h h2 t)
  have h4 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h5 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h6 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h7 : ¬ p true 2 3 := fun t => c745 h h4 _x28 t _x37 h5 h6
  have h8 : ¬ p true 0 1 := fun t => c537 h h3 t h4 h6 h5 _x37
  have h9 : p true 3 6 := Classical.byContradiction (fun t => c12493 h t _x21 _x9 h1 _x4 _x2 _x37 _x10 _x1 _x20 _x28 _x29 _x27)
  have h10 : ¬ p true 0 5 := fun t => c583 h t h3 h9 h5 h0 h4
  have h11 : ¬ p true 2 4 := fun t => c757 h h4 _x28 t _x37 h9 h6
  have h12 : ¬ p true 0 4 := fun t => c585 h t h3 h9 h6 h4 h0
  have h13 : ¬ p true 2 5 := fun t => c775 h h0 _x28 t h6 h9 _x37
  exact c942 h h8 h12 h10 _x27 h7 h11 h13 _x36
theorem c12495 (_x12 : p false 2 3) (_x36 : ¬ p true 2 6) (_x4 : p false 0 4) (_x2 : p false 0 2) (_x37 : p true 3 4) (_x10 : ¬ p false 1 5) (_x1 : p false 0 1) (_x20 : ¬ p false 4 6) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h1 : ¬ p false 0 3 := fun t => c4639 h _x37 _x4 t _x2 _x1
  have h2 : p true 0 3 := Classical.byContradiction (fun t => c3 h h1 t)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h5 : ¬ p false 1 4 := fun t => c252 h h4 _x4 t h3 _x12 h0
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c9 h h5 t)
  have h7 : p false 5 6 := Classical.byContradiction (fun t => c12494 h t h5 _x36 _x4 _x2 _x37 _x10 _x1 _x20 _x28 _x29 _x27)
  have h8 : ¬ p false 0 5 := fun t => c276 h t _x1 h3 _x12 h0 h7
  have h9 : ¬ p false 2 5 := fun t => c274 h h4 _x1 h3 _x12 t h7
  have h10 : p true 0 5 := Classical.byContradiction (fun t => c5 h h8 t)
  have h11 : p true 2 5 := Classical.byContradiction (fun t => c14 h h9 t)
  exact c123 h h10 h2 _x37 h6 _x28 h11
theorem c12496 (_x26 : p true 0 5) (_x30 : p true 1 4) (_x21 : p false 5 6) (_x24 : p true 0 3) (_x2 : p false 0 2) (_x37 : p true 3 4) (_x31 : p true 1 5) (_x1 : p false 0 1) (_x41 : p true 4 6) (_x28 : p true 1 2) (_x8 : p false 1 3) : False := by
  have h0 : ¬ p true 2 5 := fun t => c123 h _x26 _x24 _x37 _x30 _x28 t
  have h1 : ¬ p true 3 6 := fun t => c583 h _x26 _x24 t _x41 _x30 _x31
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h0)
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h1)
  exact c284 h _x2 _x1 _x8 h3 _x21 h2
theorem c12497 (_x39 : ¬ p true 3 6) (_x30 : p true 1 4) (_x33 : p true 2 3) (_x36 : ¬ p true 2 6) (_x4 : p false 0 4) (_x2 : p false 0 2) (_x37 : p true 3 4) (_x31 : p true 1 5) (_x1 : p false 0 1) (_x41 : p true 4 6) (_x28 : p true 1 2) (_x8 : p false 1 3) : False := by
  have h0 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h1 : ¬ p true 5 6 := fun t => c745 h _x31 _x28 _x33 _x37 _x41 t
  have h2 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h1)
  have h3 : ¬ p false 3 5 := fun t => c280 h _x2 _x1 _x8 t h2 h0
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h h3 t)
  have h5 : ¬ p false 0 3 := fun t => c4639 h _x37 _x4 t _x2 _x1
  have h6 : p true 0 3 := Classical.byContradiction (fun t => c3 h h5 t)
  have h7 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h8 : ¬ p false 2 4 := fun t => c162 h _x4 _x1 _x8 h7 h0 t
  have h9 : ¬ p false 2 5 := fun t => c284 h _x2 _x1 _x8 h7 h2 t
  have h10 : p true 2 4 := Classical.byContradiction (fun t => c13 h h8 t)
  have h11 : p true 2 5 := Classical.byContradiction (fun t => c14 h h9 t)
  have h12 : ¬ p true 0 1 := fun t => c61 h h6 t _x31 h11 h10 _x37
  have h13 : ¬ p true 0 2 := fun t => c93 h h6 t h10 _x30 _x31 h4
  have h14 : ¬ p true 1 6 := fun t => c855 h t _x31 h4 _x33 h10 _x41
  exact c3611 h h13 h12 _x30 _x39 _x37 h10 h14 _x31 _x33 h1 _x36 h11 _x28
theorem c12498 (_x9 : ¬ p false 1 4) (_x33 : p true 2 3) (_x36 : ¬ p true 2 6) (_x4 : p false 0 4) (_x2 : p false 0 2) (_x37 : p true 3 4) (_x10 : ¬ p false 1 5) (_x1 : p false 0 1) (_x41 : p true 4 6) (_x7 : ¬ p false 1 2) (_x8 : p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : ¬ p true 5 6 := fun t => c745 h h1 h2 _x33 _x37 _x41 t
  have h4 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h3)
  have h5 : ¬ p false 3 5 := fun t => c280 h _x2 _x1 _x8 t h4 h0
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h h5 t)
  have h7 : ¬ p false 0 3 := fun t => c4639 h _x37 _x4 t _x2 _x1
  have h8 : p true 0 3 := Classical.byContradiction (fun t => c3 h h7 t)
  have h9 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h10 : ¬ p true 0 5 := fun t => c12496 h t h9 h4 h8 _x2 _x37 h1 _x1 _x41 h2 _x8
  have h11 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h10)
  have h12 : p true 3 6 := Classical.byContradiction (fun t => c12497 h t h9 _x33 _x36 _x4 _x2 _x37 h1 _x1 _x41 h2 _x8)
  have h13 : ¬ p true 2 4 := fun t => c763 h h1 h2 t _x41 h12 h6
  have h14 : ¬ p true 4 5 := fun t => c751 h h1 h2 _x33 h12 _x41 t
  have h15 : ¬ p true 2 5 := fun t => c849 h h1 h9 _x41 h12 _x33 t
  have h16 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h13)
  have h17 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h14)
  have h18 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h15)
  have h19 : ¬ p false 3 4 := fun t => c38 h h11 _x1 _x8 t h16 h18
  have h20 : ¬ p false 3 6 := fun t => c162 h _x4 _x1 _x8 t h0 h16
  have h21 : ¬ p false 1 6 := fun t => c7741 h h4 _x10 t h18 h19 _x4 h11 h7 h16 _x9 h5
  exact c5089 h _x9 h21 h19 h0 h20 h5 _x6 h7 h16 h17 _x7
theorem c12499 (_x36 : ¬ p true 2 6) (_x2 : p false 0 2) (_x10 : ¬ p false 1 5) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 0 4 := Classical.byContradiction (fun t => c12492 h t _x2 _x10 _x20 _x7 _x29 _x27)
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c12463 h t _x10 _x20 _x7 _x29 _x27)
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c12373 h t _x20 _x7 _x29 _x27)
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h8 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h9 : ¬ p false 2 3 := fun t => c12495 h t _x36 h0 _x2 h1 _x10 h3 _x20 h5 _x29 _x27
  have h10 : p true 2 3 := Classical.byContradiction (fun t => c12 h h9 t)
  have h11 : ¬ p true 5 6 := fun t => c745 h h2 h5 h10 h1 h4 t
  have h12 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h11)
  have h13 : p false 1 4 := Classical.byContradiction (fun t => c12498 h t h10 _x36 h0 _x2 h1 _x10 h3 h4 _x7 h6 h7)
  have h14 : ¬ p false 3 6 := fun t => c222 h h0 _x2 h8 t h6 h13
  have h15 : ¬ p false 4 5 := fun t => c400 h _x2 h3 h13 t h12 h8
  have h16 : p true 3 6 := Classical.byContradiction (fun t => c18 h h14 t)
  have h17 : p true 4 5 := Classical.byContradiction (fun t => c19 h h15 t)
  exact c751 h h2 h5 h10 h16 h4 h17
theorem c12500 (_x39 : ¬ p true 3 6) (_x30 : p true 1 4) (_x25 : ¬ p true 0 4) (_x33 : ¬ p true 2 3) (_x22 : ¬ p true 0 1) (_x38 : ¬ p true 3 5) (_x36 : p true 2 6) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c1004 h _x22 t _x25 _x27 _x29 _x33 _x38 _x39)
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c994 h _x22 _x25 t _x27 _x29 _x33 _x38 _x39)
  exact c463 h h1 h0 _x36 _x41 _x30 _x31
theorem c12501 (_x30 : p true 1 4) (_x42 : p true 5 6) (_x22 : ¬ p true 0 1) (_x36 : p true 2 6) (_x4 : p false 0 4) (_x37 : p true 3 4) (_x31 : p true 1 5) (_x1 : p false 0 1) (_x41 : p true 4 6) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : ¬ p true 2 3 := fun t => c745 h _x31 _x28 t _x37 _x41 _x42
  have h1 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h0)
  have h2 : ¬ p true 0 4 := fun t => c12486 h _x42 h1 _x36 t _x37 _x31 _x1 _x41 _x28 _x29 _x27
  have h3 : ¬ p true 3 5 := fun t => c783 h _x31 _x28 _x36 _x41 _x37 t
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h5 : p true 3 6 := Classical.byContradiction (fun t => c12500 h t _x30 h2 h0 _x22 h3 _x36 _x31 _x41 _x29 _x27)
  have h6 : ¬ p true 4 5 := fun t => c779 h _x31 _x28 _x36 h5 _x37 t
  have h7 : ¬ p true 2 5 := fun t => c841 h _x31 _x30 _x37 h5 _x36 t
  have h8 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h6)
  have h9 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h7)
  exact c36 h _x4 _x1 h4 h1 h9 h8
theorem c12502 (_x42 : p true 5 6) (_x36 : p true 2 6) (_x4 : p false 0 4) (_x2 : p false 0 2) (_x37 : p true 3 4) (_x31 : p true 1 5) (_x1 : p false 0 1) (_x41 : p true 4 6) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : ¬ p true 3 5 := fun t => c783 h _x31 _x28 _x36 _x41 _x37 t
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h0)
  have h2 : ¬ p false 0 3 := fun t => c4639 h _x37 _x4 t _x2 _x1
  have h3 : p true 0 3 := Classical.byContradiction (fun t => c3 h h2 t)
  have h4 : ¬ p true 0 1 := fun t => c153 h h3 t _x28 _x36 _x41 _x37
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h6 : ¬ p true 2 3 := fun t => c745 h _x31 _x28 t _x37 _x41 _x42
  have h7 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h6)
  have h8 : ¬ p true 1 4 := fun t => c12501 h t _x42 h4 _x36 _x4 _x37 _x31 _x1 _x41 _x28 _x29 _x27
  have h9 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h8)
  have h10 : ¬ p false 2 5 := fun t => c102 h _x4 _x2 t h1 h5 h9
  have h11 : ¬ p false 4 5 := fun t => c56 h _x2 _x1 h9 t h1 h7
  have h12 : p true 2 5 := Classical.byContradiction (fun t => c14 h h10 t)
  have h13 : p true 4 5 := Classical.byContradiction (fun t => c19 h h11 t)
  have h14 : ¬ p true 0 5 := fun t => c689 h t h3 _x37 _x41 _x36 h12
  have h15 : ¬ p true 0 2 := fun t => c657 h h3 t h12 _x42 _x41 _x37
  have h16 : ¬ p true 3 6 := fun t => c779 h _x31 _x28 _x36 t _x37 h13
  exact c999 h h4 h15 h14 _x27 _x29 h6 h0 h16
theorem c12503 (_x12 : p false 2 3) (_x21 : p false 5 6) (_x22 : ¬ p true 0 1) (_x38 : ¬ p true 3 5) (_x36 : p true 2 6) (_x4 : p false 0 4) (_x2 : p false 0 2) (_x37 : p true 3 4) (_x31 : p true 1 5) (_x1 : p false 0 1) (_x41 : p true 4 6) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h3 : ¬ p false 1 4 := fun t => c586 h h0 _x4 t h1 h2 _x21
  have h4 : p true 1 4 := Classical.byContradiction (fun t => c9 h h3 t)
  have h5 : ¬ p false 0 3 := fun t => c4639 h _x37 _x4 t _x2 _x1
  have h6 : p true 0 3 := Classical.byContradiction (fun t => c3 h h5 t)
  have h7 : ¬ p false 1 6 := fun t => c308 h _x2 _x1 t _x21 h2 _x12
  have h8 : ¬ p false 2 4 := fun t => c706 h h0 _x4 t _x12 h2 _x21
  have h9 : ¬ p false 2 5 := fun t => c274 h h0 _x1 h1 _x12 t _x21
  have h10 : p true 1 6 := Classical.byContradiction (fun t => c11 h h7 t)
  have h11 : p true 2 4 := Classical.byContradiction (fun t => c13 h h8 t)
  have h12 : p true 2 5 := Classical.byContradiction (fun t => c14 h h9 t)
  have h13 : ¬ p true 3 6 := fun t => c853 h h10 _x31 h12 h11 _x37 t
  have h14 : ¬ p true 0 2 := fun t => c221 h h6 t _x36 h10 h4 _x37
  have h15 : ¬ p true 2 3 := fun t => c851 h h10 _x31 h12 t _x37 _x41
  exact c3587 h _x27 h14 _x22 h15 h10 h13 h4 _x29 _x38 _x36 h12
theorem c12504 (_x18 : p false 3 6) (_x12 : ¬ p false 2 3) (_x9 : ¬ p false 1 4) (_x21 : p false 5 6) (_x36 : p true 2 6) (_x4 : p false 0 4) (_x2 : p false 0 2) (_x37 : p true 3 4) (_x31 : p true 1 5) (_x1 : p false 0 1) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x8 : p false 1 3) : False := by
  have h0 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h3 : ¬ p false 0 3 := fun t => c4639 h _x37 _x4 t _x2 _x1
  have h4 : p true 0 3 := Classical.byContradiction (fun t => c3 h h3 t)
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h6 : ¬ p true 0 5 := fun t => c12496 h t h5 _x21 h4 _x2 _x37 _x31 _x1 h2 h1 _x8
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h6)
  have h8 : ¬ p true 3 5 := fun t => c783 h _x31 h1 _x36 h2 _x37 t
  have h9 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h8)
  have h10 : ¬ p false 2 6 := fun t => c280 h _x2 _x1 _x8 h9 _x21 t
  have h11 : ¬ p false 4 5 := fun t => c512 h _x4 _x1 _x8 _x18 _x21 t
  have h12 : ¬ p false 2 5 := fun t => c284 h _x2 _x1 _x8 _x18 _x21 t
  have h13 : p true 4 5 := Classical.byContradiction (fun t => c19 h h11 t)
  have h14 : p false 3 4 := Classical.byContradiction (fun t => c1462 h _x7 _x12 h12 h10 _x9 t h11 _x20)
  have h15 : ¬ p true 1 6 := fun t => c861 h t _x31 h13 _x37 h0 _x36
  have h16 : ¬ p false 1 6 := fun t => c596 h h7 _x4 h14 _x8 t _x21
  exact c11 h h16 h15
theorem c12505 (_x2 : p false 0 2) (_x10 : ¬ p false 1 5) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 3 4 := Classical.byContradiction (fun t => c12463 h t _x10 _x20 _x7 _x29 _x27)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c12373 h t _x20 _x7 _x29 _x27)
  have h3 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h7 : p false 0 4 := Classical.byContradiction (fun t => c12492 h t _x2 _x10 _x20 _x7 _x29 _x27)
  have h8 : ¬ p false 0 3 := fun t => c4639 h h0 h7 t _x2 h2
  have h9 : p true 0 3 := Classical.byContradiction (fun t => c3 h h8 t)
  have h10 : p true 2 6 := Classical.byContradiction (fun t => c12499 h t _x2 _x10 _x20 _x7 _x29 _x27)
  have h11 : ¬ p true 3 5 := fun t => c783 h h1 h4 h10 h3 h0 t
  have h12 : ¬ p true 0 1 := fun t => c153 h h9 t h4 h10 h3 h0
  have h13 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h11)
  have h14 : ¬ p true 5 6 := fun t => c12502 h t h10 h7 _x2 h0 h1 h2 h3 h4 _x29 _x27
  have h15 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h14)
  have h16 : ¬ p false 1 4 := fun t => c586 h h6 h7 t h5 h13 h15
  have h17 : p true 1 4 := Classical.byContradiction (fun t => c9 h h16 t)
  have h18 : ¬ p false 2 3 := fun t => c12503 h t h15 h12 h11 h10 h7 _x2 h0 h1 h2 h3 _x29 _x27
  have h19 : ¬ p false 3 6 := fun t => c12504 h t h18 h16 h15 h10 h7 _x2 h0 h1 h2 _x20 _x7 h5
  have h20 : p true 3 6 := Classical.byContradiction (fun t => c18 h h19 t)
  have h21 : ¬ p true 4 5 := fun t => c779 h h1 h4 h10 h20 h0 t
  have h22 : ¬ p true 0 4 := fun t => c249 h t h9 h20 h10 h4 h17
  have h23 : ¬ p true 2 5 := fun t => c841 h h1 h17 h0 h20 h10 t
  have h24 : ¬ p true 0 2 := fun t => c197 h h9 t h4 h17 h3 h20
  exact c1097 h h12 h24 h22 _x27 h23 h11 h21 h14
theorem c12506 (_x39 : ¬ p true 3 6) (_x15 : p false 2 6) (_x21 : ¬ p false 5 6) (_x23 : p true 0 2) (_x37 : p true 3 4) (_x10 : ¬ p false 1 5) (_x1 : p false 0 1) (_x20 : ¬ p false 4 6) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h1 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h3 : ¬ p true 0 4 := fun t => c437 h t _x23 _x28 h2 h1 h0
  have h4 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h3)
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h6 : ¬ p true 2 3 := fun t => c745 h h2 _x28 t _x37 h0 h1
  have h7 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h6)
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h9 : ¬ p false 1 4 := fun t => c252 h h8 h4 t h5 h7 _x15
  have h10 : p true 1 4 := Classical.byContradiction (fun t => c9 h h9 t)
  have h11 : ¬ p true 0 5 := fun t => c433 h t _x23 _x28 h10 h0 h1
  have h12 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h11)
  have h13 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h14 : ¬ p false 2 4 := fun t => c162 h h4 _x1 h5 h13 _x15 t
  have h15 : ¬ p false 2 5 := fun t => c282 h h12 _x1 h5 h13 _x15 t
  have h16 : p true 2 4 := Classical.byContradiction (fun t => c13 h h14 t)
  have h17 : ¬ p true 0 1 := fun t => c417 h _x23 t h2 h1 h0 h16
  have h18 : p true 3 5 := Classical.byContradiction (fun t => c994 h h17 h3 h11 _x27 _x29 h6 t _x39)
  have h19 : ¬ p true 1 6 := fun t => c755 h t _x28 h16 _x37 h18 h1
  have h20 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h19)
  have h21 : ¬ p false 3 4 := fun t => c178 h h4 _x1 h20 _x15 h7 t
  have h22 : ¬ p false 3 5 := fun t => c298 h h12 _x1 h20 _x15 h7 t
  exact c1762 h h9 h14 h21 _x20 _x10 h15 h22 _x21
theorem c12507 (_x36 : ¬ p true 2 6) (_x21 : ¬ p false 5 6) (_x23 : p true 0 2) (_x37 : p true 3 4) (_x10 : ¬ p false 1 5) (_x1 : p false 0 1) (_x20 : ¬ p false 4 6) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h2 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h3 : ¬ p true 0 4 := fun t => c437 h t _x23 _x28 h1 h2 h0
  have h4 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h3)
  have h5 : ¬ p true 2 3 := fun t => c745 h h1 _x28 t _x37 h0 h2
  have h6 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h5)
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h9 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h10 : ¬ p false 1 4 := fun t => c252 h h8 h4 t h7 h6 h9
  have h11 : p true 1 4 := Classical.byContradiction (fun t => c9 h h10 t)
  have h12 : ¬ p true 0 5 := fun t => c433 h t _x23 _x28 h11 h0 h2
  have h13 : p true 3 6 := Classical.byContradiction (fun t => c12506 h t h9 _x21 _x23 _x37 _x10 _x1 _x20 _x28 _x29 _x27)
  have h14 : ¬ p true 2 4 := fun t => c757 h h1 _x28 t _x37 h13 h2
  have h15 : ¬ p true 2 5 := fun t => c775 h h11 _x28 t h2 h13 _x37
  have h16 : ¬ p true 0 3 := fun t => c197 h t _x23 _x28 h11 h0 h13
  exact c937 h h16 h3 h12 _x27 h5 h14 h15 _x36
theorem c12508 (_x30 : p true 1 4) (_x36 : p true 2 6) (_x42 : p true 5 6) (_x23 : p true 0 2) (_x37 : p true 3 4) (_x31 : p true 1 5) (_x1 : p false 0 1) (_x41 : p true 4 6) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : ¬ p true 0 4 := fun t => c437 h t _x23 _x28 _x31 _x42 _x41
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h0)
  have h2 : ¬ p true 2 3 := fun t => c745 h _x31 _x28 t _x37 _x41 _x42
  have h3 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h2)
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c12501 h _x30 _x42 t _x36 h1 _x37 _x31 _x1 _x41 _x28 _x29 _x27)
  have h6 : ¬ p true 4 5 := fun t => c413 h _x23 h5 _x31 t _x41 _x36
  have h7 : ¬ p true 2 5 := fun t => c405 h _x23 h5 _x30 _x41 _x42 t
  have h8 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h6)
  have h9 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h7)
  exact c36 h h1 _x1 h4 h3 h9 h8
theorem c12509 (_x39 : ¬ p true 3 6) (_x21 : ¬ p false 5 6) (_x10 : ¬ p false 1 5) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c12373 h t _x20 _x7 _x29 _x27)
  have h3 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h4 : p true 3 4 := Classical.byContradiction (fun t => c12463 h t _x10 _x20 _x7 _x29 _x27)
  have h5 : ¬ p false 0 2 := fun t => c12505 h t _x10 _x20 _x7 _x29 _x27
  have h6 : p true 0 2 := Classical.byContradiction (fun t => c2 h h5 t)
  have h7 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h8 : p true 2 6 := Classical.byContradiction (fun t => c12507 h t _x21 h6 h4 _x10 h2 _x20 h0 _x29 _x27)
  have h9 : ¬ p true 1 4 := fun t => c12508 h t h8 h7 h6 h4 h3 h2 h1 h0 _x29 _x27
  have h10 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h9)
  have h11 : ¬ p true 3 5 := fun t => c783 h h3 h0 h8 h1 h4 t
  have h12 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h11)
  have h13 : ¬ p true 0 4 := fun t => c437 h t h6 h0 h3 h7 h1
  have h14 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h13)
  have h15 : ¬ p true 2 3 := fun t => c745 h h3 h0 t h4 h1 h7
  have h16 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h15)
  have h17 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h18 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h19 : ¬ p false 2 6 := fun t => c12506 h _x39 t _x21 h6 h4 _x10 h2 _x20 h0 _x29 _x27
  have h20 : ¬ p false 2 4 := fun t => c166 h h17 h2 h10 t h16 h18
  have h21 : p true 2 4 := Classical.byContradiction (fun t => c13 h h20 t)
  have h22 : p false 0 5 := Classical.byContradiction (fun t => c12441 h _x21 h20 h10 h19 t h18 h5 _x10 h2 _x7 h17)
  have h23 : ¬ p true 0 1 := fun t => c417 h h6 t h3 h7 h1 h21
  have h24 : ¬ p false 1 6 := fun t => c592 h h22 h14 h10 t h18 h12
  have h25 : p true 0 5 := Classical.byContradiction (fun t => c994 h h23 h13 t _x27 _x29 h15 h11 _x39)
  have h26 : p true 1 6 := Classical.byContradiction (fun t => c11 h h24 t)
  exact c4409 h h3 h26 _x29 h0 h11 h7 h1 h21 h4 h25
theorem c12510 (_x21 : ¬ p false 5 6) (_x10 : ¬ p false 1 5) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : ¬ p false 0 2 := fun t => c12505 h t _x10 _x20 _x7 _x29 _x27
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c2 h h0 t)
  have h2 : p true 3 4 := Classical.byContradiction (fun t => c12463 h t _x10 _x20 _x7 _x29 _x27)
  have h3 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h4 : p false 0 1 := Classical.byContradiction (fun t => c12373 h t _x20 _x7 _x29 _x27)
  have h5 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h7 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h8 : ¬ p true 2 3 := fun t => c745 h h3 h6 t h2 h5 h7
  have h9 : ¬ p true 0 4 := fun t => c437 h t h1 h6 h3 h7 h5
  have h10 : p true 2 6 := Classical.byContradiction (fun t => c12507 h t _x21 h1 h2 _x10 h4 _x20 h6 _x29 _x27)
  have h11 : ¬ p true 3 5 := fun t => c783 h h3 h6 h10 h5 h2 t
  have h12 : ¬ p true 1 4 := fun t => c12508 h t h10 h7 h1 h2 h3 h4 h5 h6 _x29 _x27
  have h13 : p true 3 6 := Classical.byContradiction (fun t => c12509 h t _x21 _x10 _x20 _x7 _x29 _x27)
  have h14 : ¬ p true 4 5 := fun t => c779 h h3 h6 h10 h13 h2 t
  have h15 : ¬ p true 2 4 := fun t => c757 h h3 h6 t h2 h13 h7
  have h16 : ¬ p true 0 3 := fun t => c317 h t h1 h6 h3 h7 h13
  exact c1661 h h16 _x29 h8 h11 h9 h12 h15 h14
theorem c12511 (_x12 : p false 2 3) (_x25 : p true 0 4) (_x36 : ¬ p true 2 6) (_x21 : p false 5 6) (_x23 : p true 0 2) (_x37 : p true 3 4) (_x31 : p true 1 5) (_x1 : p false 0 1) (_x41 : p true 4 6) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h3 : ¬ p true 3 5 := fun t => c79 h _x25 _x23 _x28 _x31 t _x37
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h3)
  have h5 : ¬ p false 2 5 := fun t => c278 h h0 _x1 h1 h4 t h2
  have h6 : p true 2 5 := Classical.byContradiction (fun t => c14 h h5 t)
  have h7 : ¬ p true 1 6 := fun t => c453 h _x25 _x23 h6 _x31 t _x41
  have h8 : ¬ p true 5 6 := fun t => c437 h _x25 _x23 _x28 _x31 t _x41
  have h9 : ¬ p false 0 5 := fun t => c276 h t _x1 h1 _x12 h2 _x21
  have h10 : p true 0 5 := Classical.byContradiction (fun t => c5 h h9 t)
  have h11 : ¬ p true 2 3 := fun t => c141 h h10 _x25 _x37 t _x28 _x31
  have h12 : ¬ p true 4 5 := fun t => c12199 h _x23 t h8 _x37 h10 h11 _x36 _x25 _x31 _x41 _x28 _x29 _x27
  have h13 : p true 0 3 := Classical.byContradiction (fun t => c1755 h t _x29 h11 h3 _x27 h7 _x36 h8)
  have h14 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h12)
  have h15 : ¬ p true 1 4 := fun t => c101 h h13 _x23 h6 _x31 t _x37
  have h16 : ¬ p false 1 4 := fun t => c800 h t h1 _x12 h2 _x21 h14
  exact c9 h h16 h15
theorem c12512 (_x9 : ¬ p false 1 4) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x4 : ¬ p false 0 4) (_x21 : p false 5 6) (_x2 : ¬ p false 0 2) (_x1 : p false 0 1) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x8 : p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c1484 h _x2 _x7 _x12 _x14 _x4 _x9 t _x20)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c1485 h _x2 _x7 _x12 _x14 _x4 _x9 t _x20)
  exact c502 h _x6 _x1 _x8 h1 h0 _x21
theorem c12513 (_x4 : ¬ p false 0 4) (_x36 : ¬ p true 2 6) (_x10 : ¬ p false 1 5) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c12510 h t _x10 _x20 _x7 _x29 _x27)
  have h2 : ¬ p false 0 2 := fun t => c12505 h t _x10 _x20 _x7 _x29 _x27
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c2 h h2 t)
  have h4 : p true 3 4 := Classical.byContradiction (fun t => c12463 h t _x10 _x20 _x7 _x29 _x27)
  have h5 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h6 : p false 0 1 := Classical.byContradiction (fun t => c12373 h t _x20 _x7 _x29 _x27)
  have h7 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h8 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h9 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h10 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h11 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h12 : ¬ p true 5 6 := fun t => c437 h h11 h3 h8 h5 t h7
  have h13 : ¬ p true 3 5 := fun t => c79 h h11 h3 h8 h5 t h4
  have h14 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h13)
  have h15 : ¬ p false 2 5 := fun t => c278 h h10 h6 h9 h14 t h0
  have h16 : p true 2 5 := Classical.byContradiction (fun t => c14 h h15 t)
  have h17 : ¬ p true 1 6 := fun t => c453 h h11 h3 h16 h5 t h7
  have h18 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h17)
  have h19 : ¬ p false 2 3 := fun t => c12511 h t h11 _x36 h1 h3 h4 h5 h6 h7 h8 _x29 _x27
  have h20 : p true 2 3 := Classical.byContradiction (fun t => c12 h h19 t)
  have h21 : ¬ p true 0 5 := fun t => c141 h t h11 h4 h20 h8 h5
  have h22 : ¬ p true 0 1 := fun t => c59 h h11 t h5 h16 h20 h4
  have h23 : p false 1 4 := Classical.byContradiction (fun t => c12512 h t h19 h15 _x4 h1 h2 h6 _x20 _x7 h9 h10)
  have h24 : ¬ p false 3 4 := fun t => c514 h h10 h6 h23 t h14 h1
  have h25 : p false 4 5 := Classical.byContradiction (fun t => c1483 h h2 _x7 h19 h15 _x4 h24 t _x20)
  have h26 : ¬ p false 0 3 := fun t => c574 h h10 t h14 h25 h23 h18
  have h27 : p true 0 3 := Classical.byContradiction (fun t => c3 h h26 t)
  have h28 : ¬ p true 4 5 := fun t => c81 h h27 h3 h8 h5 t h4
  have h29 : ¬ p true 1 4 := fun t => c101 h h27 h3 h16 h5 t h4
  exact c1343 h h22 _x29 h29 h17 h21 h13 h28 h12
theorem c12514 (_x12 : p false 2 3) (_x4 : p false 0 4) (_x36 : ¬ p true 2 6) (_x21 : p false 5 6) (_x23 : p true 0 2) (_x37 : p true 3 4) (_x31 : p true 1 5) (_x1 : p false 0 1) (_x41 : p true 4 6) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h3 : ¬ p false 2 5 := fun t => c274 h h2 _x1 h1 _x12 t _x21
  have h4 : ¬ p false 1 4 := fun t => c252 h h2 _x4 t h1 _x12 h0
  have h5 : ¬ p false 0 5 := fun t => c276 h t _x1 h1 _x12 h0 _x21
  have h6 : p true 2 5 := Classical.byContradiction (fun t => c14 h h3 t)
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c9 h h4 t)
  have h8 : p true 0 5 := Classical.byContradiction (fun t => c5 h h5 t)
  have h9 : ¬ p true 0 3 := fun t => c101 h t _x23 h6 _x31 h7 _x37
  have h10 : ¬ p true 5 6 := fun t => c433 h h8 _x23 _x28 h7 _x41 t
  have h11 : ¬ p true 2 3 := fun t => c87 h h8 _x23 t _x37 h7 _x31
  have h12 : ¬ p true 3 5 := fun t => c75 h h8 _x23 _x28 h7 _x37 t
  have h13 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h9)
  have h14 : p true 1 6 := Classical.byContradiction (fun t => c1755 h h9 _x29 h11 h12 _x27 t _x36 h10)
  have h15 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h12)
  have h16 : ¬ p false 2 4 := fun t => c696 h _x4 h13 h15 _x21 h0 t
  have h17 : ¬ p true 2 4 := fun t => c449 h h8 _x23 t _x41 h14 _x31
  exact c13 h h16 h17
theorem c12515 (_x39 : ¬ p true 3 6) (_x38 : p true 3 5) (_x26 : ¬ p true 0 5) (_x30 : p true 1 4) (_x42 : ¬ p true 5 6) (_x4 : p false 0 4) (_x36 : ¬ p true 2 6) (_x23 : p true 0 2) (_x37 : p true 3 4) (_x31 : p true 1 5) (_x1 : p false 0 1) (_x28 : p true 1 2) (_x8 : p false 1 3) : False := by
  have h0 : ¬ p true 0 4 := fun t => c79 h t _x23 _x28 _x31 _x38 _x37
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h4 : ¬ p false 2 4 := fun t => c162 h _x4 _x1 _x8 h3 h2 t
  have h5 : ¬ p false 2 5 := fun t => c282 h h1 _x1 _x8 h3 h2 t
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c13 h h4 t)
  have h7 : p true 2 5 := Classical.byContradiction (fun t => c14 h h5 t)
  have h8 : ¬ p true 0 3 := fun t => c93 h t _x23 h6 _x30 _x31 _x38
  have h9 : ¬ p true 0 1 := fun t => c65 h _x23 t _x31 _x38 _x37 h6
  exact c5072 h _x36 h7 _x39 _x37 _x42 h9 h0 h8 _x28 _x26 _x38
theorem c12516 (_x38 : p true 3 5) (_x9 : ¬ p false 1 4) (_x12 : ¬ p false 2 3) (_x4 : p false 0 4) (_x36 : ¬ p true 2 6) (_x23 : p true 0 2) (_x37 : p true 3 4) (_x10 : ¬ p false 1 5) (_x1 : p false 0 1) (_x41 : p true 4 6) (_x7 : ¬ p false 1 2) (_x8 : p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h3 : ¬ p true 0 5 := fun t => c87 h t _x23 h1 _x37 h2 h0
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h6 : ¬ p true 5 6 := fun t => c745 h h0 h5 h1 _x37 _x41 t
  have h7 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h8 : p true 3 6 := Classical.byContradiction (fun t => c12515 h t _x38 h3 h2 h6 _x4 _x36 _x23 _x37 h0 _x1 h5 _x8)
  have h9 : ¬ p true 2 4 := fun t => c763 h h0 h5 t _x41 h8 _x38
  have h10 : ¬ p true 2 5 := fun t => c849 h h0 h2 _x41 h8 h1 t
  have h11 : ¬ p true 0 3 := fun t => c197 h t _x23 h5 h2 _x41 h8
  have h12 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h9)
  have h13 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h10)
  have h14 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h11)
  have h15 : ¬ p false 3 4 := fun t => c38 h h4 _x1 _x8 t h12 h13
  have h16 : ¬ p false 3 6 := fun t => c162 h _x4 _x1 _x8 t h7 h12
  have h17 : ¬ p false 1 6 := fun t => c232 h _x4 h14 _x8 t h7 h12
  have h18 : ¬ p false 3 5 := fun t => c278 h _x6 _x1 _x8 t h13 h7
  exact c1212 h _x7 _x9 _x10 h17 _x12 h15 h18 h16
theorem c12517 (_x9 : ¬ p false 1 4) (_x12 : ¬ p false 2 3) (_x4 : p false 0 4) (_x36 : ¬ p true 2 6) (_x21 : p false 5 6) (_x2 : ¬ p false 0 2) (_x37 : p true 3 4) (_x10 : ¬ p false 1 5) (_x1 : p false 0 1) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x8 : p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h3 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h6 : ¬ p true 0 5 := fun t => c87 h t h2 h0 _x37 h5 h3
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h6)
  have h8 : ¬ p true 3 5 := fun t => c12516 h t _x9 _x12 _x4 _x36 h2 _x37 _x10 _x1 h4 _x7 _x8 _x6
  have h9 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h8)
  have h10 : ¬ p false 2 5 := fun t => c278 h _x6 _x1 _x8 h9 t h1
  have h11 : p true 2 5 := Classical.byContradiction (fun t => c14 h h10 t)
  have h12 : ¬ p true 1 6 := fun t => c851 h t h3 h11 h0 _x37 h4
  have h13 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h12)
  have h14 : ¬ p false 3 4 := fun t => c596 h h7 _x4 t _x8 h13 _x21
  have h15 : ¬ p false 4 5 := fun t => c604 h _x6 _x4 t h9 _x8 h13
  exact c1482 h _x2 _x7 _x12 h10 _x9 h14 h15 _x20
theorem c12518 (_x18 : p false 3 6) (_x17 : ¬ p false 3 5) (_x9 : p false 1 4) (_x12 : ¬ p false 2 3) (_x4 : p false 0 4) (_x15 : p false 2 6) (_x21 : p false 5 6) (_x2 : ¬ p false 0 2) (_x10 : ¬ p false 1 5) (_x1 : p false 0 1) (_x7 : ¬ p false 1 2) (_x8 : p false 1 3) : False := by
  have h0 : ¬ p false 2 4 := fun t => c162 h _x4 _x1 _x8 _x18 _x15 t
  have h1 : ¬ p false 4 5 := fun t => c512 h _x4 _x1 _x8 _x18 _x21 t
  have h2 : ¬ p false 0 5 := fun t => c588 h t _x4 _x9 _x8 _x18 _x21
  exact c1536 h _x2 _x7 _x12 h0 h2 _x10 _x17 h1
theorem c12519 (_x26 : p true 0 5) (_x40 : ¬ p true 4 5) (_x34 : ¬ p true 2 4) (_x39 : p true 3 6) (_x25 : ¬ p true 0 4) (_x42 : ¬ p true 5 6) (_x33 : p true 2 3) (_x36 : ¬ p true 2 6) (_x23 : p true 0 2) (_x37 : p true 3 4) (_x31 : p true 1 5) (_x27 : ¬ p true 0 6) : False := by
  have h0 : ¬ p true 1 4 := fun t => c87 h _x26 _x23 _x33 _x37 t _x31
  have h1 : ¬ p true 1 6 := fun t => c329 h _x26 _x23 _x33 _x39 t _x31
  exact c1855 h _x25 h0 _x34 _x40 _x27 h1 _x36 _x42
theorem c12520 (_x36 : ¬ p true 2 6) (_x10 : ¬ p false 1 5) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c12510 h t _x10 _x20 _x7 _x29 _x27)
  have h1 : ¬ p false 0 2 := fun t => c12505 h t _x10 _x20 _x7 _x29 _x27
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h h1 t)
  have h3 : p true 3 4 := Classical.byContradiction (fun t => c12463 h t _x10 _x20 _x7 _x29 _x27)
  have h4 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h5 : p false 0 1 := Classical.byContradiction (fun t => c12373 h t _x20 _x7 _x29 _x27)
  have h6 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h9 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h10 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h11 : p false 0 4 := Classical.byContradiction (fun t => c12513 h t _x36 _x10 _x20 _x7 _x29 _x27)
  have h12 : ¬ p false 2 3 := fun t => c12514 h t h11 _x36 h0 h2 h3 h4 h5 h6 h7 _x29 _x27
  have h13 : p true 2 3 := Classical.byContradiction (fun t => c12 h h12 t)
  have h14 : ¬ p true 5 6 := fun t => c745 h h4 h7 h13 h3 h6 t
  have h15 : p false 1 4 := Classical.byContradiction (fun t => c12517 h t h12 h11 _x36 h0 h1 h3 _x10 h5 _x20 _x7 h8 h9)
  have h16 : ¬ p false 3 5 := fun t => c586 h h9 h11 h15 h8 t h0
  have h17 : p true 3 5 := Classical.byContradiction (fun t => c17 h h16 t)
  have h18 : ¬ p true 0 4 := fun t => c79 h t h2 h7 h4 h17 h3
  have h19 : ¬ p false 3 6 := fun t => c12518 h t h16 h15 h12 h11 h10 h0 h1 _x10 h5 _x7 h8
  have h20 : p true 3 6 := Classical.byContradiction (fun t => c18 h h19 t)
  have h21 : ¬ p true 2 4 := fun t => c763 h h4 h7 t h6 h20 h17
  have h22 : ¬ p true 4 5 := fun t => c751 h h4 h7 h13 h20 h6 t
  have h23 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h21)
  have h24 : ¬ p true 0 5 := fun t => c12519 h t h22 h21 h20 h18 h14 h13 _x36 h2 h3 h4 _x27
  have h25 : ¬ p false 0 5 := fun t => c396 h t h5 h15 h23 h10 h0
  exact c5 h h25 h24
theorem c12521 (_x9 : ¬ p false 1 4) (_x15 : ¬ p false 2 6) (_x14 : ¬ p false 2 5) (_x4 : ¬ p false 0 4) (_x21 : p false 5 6) (_x2 : ¬ p false 0 2) (_x1 : p false 0 1) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x8 : p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c1474 h _x2 _x7 _x14 _x15 _x4 _x9 t _x20)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c1475 h _x2 _x7 _x14 _x15 _x4 _x9 t _x20)
  exact c502 h _x6 _x1 _x8 h1 h0 _x21
theorem c12522 (_x12 : p false 2 3) (_x4 : ¬ p false 0 4) (_x36 : p true 2 6) (_x21 : p false 5 6) (_x2 : ¬ p false 0 2) (_x37 : p true 3 4) (_x31 : p true 1 5) (_x1 : p false 0 1) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h3 : ¬ p true 0 5 := fun t => c489 h t h2 h1 _x36 h0 _x31
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h5 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h6 : ¬ p true 5 6 := fun t => c437 h h2 h5 h0 _x31 t h1
  have h7 : ¬ p true 3 5 := fun t => c783 h _x31 h0 _x36 h1 _x37 t
  have h8 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h7)
  have h9 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h10 : ¬ p false 2 5 := fun t => c274 h _x6 _x1 h9 _x12 t _x21
  have h11 : ¬ p false 2 6 := fun t => c276 h h4 _x1 h9 _x12 t _x21
  have h12 : p true 2 5 := Classical.byContradiction (fun t => c14 h h10 t)
  have h13 : ¬ p true 0 1 := fun t => c409 h h2 t _x31 h12 _x36 h1
  have h14 : ¬ p true 1 6 := fun t => c453 h h2 h5 h12 _x31 t h1
  have h15 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h14)
  have h16 : p false 1 4 := Classical.byContradiction (fun t => c12521 h t h11 h10 _x4 _x21 _x2 _x1 _x20 _x7 h9 _x6)
  have h17 : ¬ p false 3 4 := fun t => c514 h _x6 _x1 h16 t h8 _x21
  have h18 : p false 4 5 := Classical.byContradiction (fun t => c1473 h _x2 _x7 h10 h11 _x4 h17 t _x20)
  have h19 : ¬ p false 0 3 := fun t => c574 h _x6 t h8 h18 h16 h15
  have h20 : p true 0 3 := Classical.byContradiction (fun t => c3 h h19 t)
  have h21 : ¬ p true 4 5 := fun t => c81 h h20 h5 h0 _x31 t _x37
  have h22 : ¬ p true 1 4 := fun t => c101 h h20 h5 h12 _x31 t _x37
  exact c1343 h h13 _x29 h22 h14 h3 h7 h21 h6
theorem c12523 (_x9 : ¬ p false 1 4) (_x12 : ¬ p false 2 3) (_x5 : p false 0 5) (_x4 : ¬ p false 0 4) (_x17 : p false 3 5) (_x21 : p false 5 6) (_x2 : ¬ p false 0 2) (_x10 : ¬ p false 1 5) (_x1 : p false 0 1) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x8 : p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p false 2 5 := Classical.byContradiction (fun t => c12512 h _x9 _x12 t _x4 _x21 _x2 _x1 _x20 _x7 _x8 _x6)
  have h1 : ¬ p false 3 4 := fun t => c12416 h h0 _x2 _x5 _x4 t _x10 _x1 _x20 _x7 _x8 _x6
  have h2 : ¬ p false 2 6 := fun t => c278 h _x6 _x1 _x8 _x17 h0 t
  exact c1480 h _x2 _x7 _x12 h2 _x4 _x9 h1 _x20
theorem c12524 (_x14 : ¬ p false 2 5) (_x16 : ¬ p false 3 4) (_x9 : p false 1 4) (_x12 : ¬ p false 2 3) (_x4 : ¬ p false 0 4) (_x36 : p true 2 6) (_x2 : ¬ p false 0 2) (_x37 : p true 3 4) (_x31 : p true 1 5) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h3 : ¬ p true 0 5 := fun t => c489 h t h2 h1 _x36 h0 _x31
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h5 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h6 : ¬ p true 5 6 := fun t => c437 h h2 h5 h0 _x31 t h1
  have h7 : ¬ p true 3 5 := fun t => c783 h _x31 h0 _x36 h1 _x37 t
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h9 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h10 : p false 4 5 := Classical.byContradiction (fun t => c1483 h _x2 _x7 _x12 _x14 _x4 _x16 t _x20)
  have h11 : ¬ p true 0 1 := fun t => c409 h h2 t _x31 h9 _x36 h1
  have h12 : ¬ p true 1 6 := fun t => c453 h h2 h5 h9 _x31 t h1
  have h13 : ¬ p false 3 6 := fun t => c618 h _x6 h4 h10 _x9 h8 t
  have h14 : p true 3 6 := Classical.byContradiction (fun t => c18 h h13 t)
  have h15 : ¬ p true 4 5 := fun t => c779 h _x31 h0 _x36 h14 _x37 t
  have h16 : ¬ p true 1 4 := fun t => c841 h _x31 t _x37 h14 _x36 h9
  exact c1343 h h11 _x29 h16 h12 h3 h7 h15 h6
theorem c12525 (_x4 : ¬ p false 0 4) (_x36 : p true 2 6) (_x21 : p false 5 6) (_x2 : ¬ p false 0 2) (_x37 : p true 3 4) (_x10 : ¬ p false 1 5) (_x1 : p false 0 1) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : ¬ p true 3 5 := fun t => c783 h h1 h2 _x36 h0 _x37 t
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h3)
  have h5 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h7 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h8 : ¬ p true 5 6 := fun t => c437 h h7 h5 h2 h1 t h0
  have h9 : ¬ p true 0 5 := fun t => c489 h t h7 h0 _x36 h2 h1
  have h10 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h9)
  have h11 : ¬ p false 2 3 := fun t => c12522 h t _x4 _x36 _x21 _x2 _x37 h1 _x1 _x20 _x7 _x29 _x6
  have h12 : p false 1 4 := Classical.byContradiction (fun t => c12523 h t h11 h10 _x4 h4 _x21 _x2 _x10 _x1 _x20 _x7 h6 _x6)
  have h13 : ¬ p false 3 4 := fun t => c514 h _x6 _x1 h12 t h4 _x21
  have h14 : p false 2 5 := Classical.byContradiction (fun t => c12524 h t h13 h12 h11 _x4 _x36 _x2 _x37 h1 _x20 _x7 _x29 _x6)
  have h15 : ¬ p false 2 6 := fun t => c278 h _x6 _x1 h6 h4 h14 t
  have h16 : p false 4 5 := Classical.byContradiction (fun t => c1478 h _x2 _x7 h11 h15 _x4 h13 t _x20)
  have h17 : ¬ p false 3 6 := fun t => c618 h _x6 h10 h16 h12 h6 t
  have h18 : ¬ p false 0 3 := fun t => c550 h _x6 t h6 h12 h16 _x21
  have h19 : p true 3 6 := Classical.byContradiction (fun t => c18 h h17 t)
  have h20 : p true 0 3 := Classical.byContradiction (fun t => c3 h h18 t)
  have h21 : ¬ p true 4 5 := fun t => c779 h h1 h2 _x36 h19 _x37 t
  have h22 : ¬ p true 0 1 := fun t => c151 h h7 t h2 _x36 h19 _x37
  have h23 : ¬ p true 1 6 := fun t => c199 h h7 h5 h2 t h19 _x37
  have h24 : ¬ p true 1 4 := fun t => c197 h h20 h5 h2 t h0 h19
  exact c1343 h h22 _x29 h24 h23 h9 h3 h21 h8
theorem c12526 (_x12 : p false 2 3) (_x10 : ¬ p false 1 5) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h1 : ¬ p false 0 2 := fun t => c12505 h t _x10 _x20 _x7 _x29 _x27
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h h1 t)
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c12520 h t _x10 _x20 _x7 _x29 _x27)
  have h4 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h7 : p true 3 4 := Classical.byContradiction (fun t => c12463 h t _x10 _x20 _x7 _x29 _x27)
  have h8 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h9 : ¬ p true 3 5 := fun t => c783 h h4 h8 h3 h0 h7 t
  have h10 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h9)
  have h11 : p false 5 6 := Classical.byContradiction (fun t => c12510 h t _x10 _x20 _x7 _x29 _x27)
  have h12 : p false 0 1 := Classical.byContradiction (fun t => c12373 h t _x20 _x7 _x29 _x27)
  have h13 : p false 0 4 := Classical.byContradiction (fun t => c12525 h t h3 h11 h1 h7 _x10 h12 _x20 _x7 _x29 h5)
  have h14 : ¬ p false 1 4 := fun t => c586 h h5 h13 t h6 h10 h11
  have h15 : p true 1 4 := Classical.byContradiction (fun t => c9 h h14 t)
  have h16 : ¬ p true 0 5 := fun t => c463 h t h2 h3 h0 h15 h4
  have h17 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h16)
  have h18 : ¬ p false 2 5 := fun t => c274 h h5 h12 h6 _x12 t h11
  have h19 : ¬ p false 2 6 := fun t => c276 h h17 h12 h6 _x12 t h11
  have h20 : p true 2 5 := Classical.byContradiction (fun t => c14 h h18 t)
  have h21 : ¬ p true 3 6 := fun t => c841 h h4 h15 h7 t h3 h20
  have h22 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h21)
  have h23 : ¬ p false 4 5 := fun t => c512 h h13 h12 h6 h22 h11 t
  have h24 : p true 4 5 := Classical.byContradiction (fun t => c19 h h23 t)
  have h25 : p false 3 4 := Classical.byContradiction (fun t => c1472 h h1 _x7 h18 h19 h14 t h23 _x20)
  have h26 : ¬ p true 0 1 := fun t => c413 h h2 t h4 h24 h0 h3
  have h27 : ¬ p false 1 6 := fun t => c596 h h17 h13 h25 h6 t h11
  have h28 : ¬ p true 0 4 := fun t => c12437 h t h2 h13 h3 h25 h4 h12 h0 h8 h6 h5
  have h29 : p true 2 3 := Classical.byContradiction (fun t => c994 h h26 h28 h16 _x27 _x29 t h9 h21)
  have h30 : p true 1 6 := Classical.byContradiction (fun t => c11 h h27 t)
  exact c851 h h30 h4 h20 h29 h7 h0
theorem c12527 (_x14 : ¬ p false 2 5) (_x12 : ¬ p false 2 3) (_x9 : ¬ p false 1 4) (_x4 : p false 0 4) (_x36 : p true 2 6) (_x21 : p false 5 6) (_x2 : ¬ p false 0 2) (_x37 : p true 3 4) (_x31 : p true 1 5) (_x1 : p false 0 1) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x8 : p false 1 3) : False := by
  have h0 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h4 : ¬ p true 0 5 := fun t => c463 h t h2 _x36 h1 h3 _x31
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h4)
  have h6 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h7 : ¬ p true 3 6 := fun t => c841 h _x31 h3 _x37 t _x36 h6
  have h8 : ¬ p true 1 6 := fun t => c851 h t _x31 h6 h0 _x37 h1
  have h9 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h7)
  have h10 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h8)
  have h11 : ¬ p false 4 5 := fun t => c512 h _x4 _x1 _x8 h9 _x21 t
  have h12 : ¬ p false 3 4 := fun t => c596 h h5 _x4 t _x8 h10 _x21
  exact c1482 h _x2 _x7 _x12 _x14 _x9 h12 h11 _x20
theorem c12528 (_x19 : ¬ p false 4 5) (_x15 : ¬ p false 2 6) (_x12 : ¬ p false 2 3) (_x9 : ¬ p false 1 4) (_x4 : p false 0 4) (_x36 : p true 2 6) (_x21 : p false 5 6) (_x2 : ¬ p false 0 2) (_x37 : p true 3 4) (_x31 : p true 1 5) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x8 : p false 1 3) : False := by
  have h0 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h4 : ¬ p true 0 5 := fun t => c463 h t h2 _x36 h1 h3 _x31
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h4)
  have h6 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h7 : p false 3 4 := Classical.byContradiction (fun t => c1477 h _x2 _x7 _x12 _x15 _x9 t _x19 _x20)
  have h8 : ¬ p true 1 6 := fun t => c861 h t _x31 h6 _x37 h0 _x36
  have h9 : ¬ p false 1 6 := fun t => c596 h h5 _x4 h7 _x8 t _x21
  exact c11 h h9 h8
theorem c12529 (_x10 : ¬ p false 1 5) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c12373 h t _x20 _x7 _x29 _x27)
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h5 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h6 : p true 3 4 := Classical.byContradiction (fun t => c12463 h t _x10 _x20 _x7 _x29 _x27)
  have h7 : ¬ p false 0 2 := fun t => c12505 h t _x10 _x20 _x7 _x29 _x27
  have h8 : p true 0 2 := Classical.byContradiction (fun t => c2 h h7 t)
  have h9 : p false 5 6 := Classical.byContradiction (fun t => c12510 h t _x10 _x20 _x7 _x29 _x27)
  have h10 : p true 2 6 := Classical.byContradiction (fun t => c12520 h t _x10 _x20 _x7 _x29 _x27)
  have h11 : ¬ p true 3 5 := fun t => c783 h h5 h2 h10 h1 h6 t
  have h12 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h11)
  have h13 : p false 0 4 := Classical.byContradiction (fun t => c12525 h t h10 h9 h7 h6 _x10 h0 _x20 _x7 _x29 h4)
  have h14 : ¬ p false 1 4 := fun t => c586 h h4 h13 t h3 h12 h9
  have h15 : p true 1 4 := Classical.byContradiction (fun t => c9 h h14 t)
  have h16 : ¬ p true 5 6 := fun t => c12508 h h15 h10 t h8 h6 h5 h0 h1 h2 _x29 _x27
  have h17 : ¬ p false 2 3 := fun t => c12526 h t _x10 _x20 _x7 _x29 _x27
  have h18 : p true 2 3 := Classical.byContradiction (fun t => c12 h h17 t)
  have h19 : p false 2 5 := Classical.byContradiction (fun t => c12527 h t h17 h14 h13 h10 h9 h7 h6 h5 h0 _x20 _x7 h3)
  have h20 : ¬ p false 2 6 := fun t => c278 h h4 h0 h3 h12 h19 t
  have h21 : ¬ p false 2 4 := fun t => c42 h h13 h0 h3 h12 h19 t
  have h22 : p true 2 4 := Classical.byContradiction (fun t => c13 h h21 t)
  have h23 : p false 4 5 := Classical.byContradiction (fun t => c12528 h t h20 h17 h14 h13 h10 h9 h7 h6 h5 _x20 _x7 h3)
  have h24 : ¬ p false 3 6 := fun t => c512 h h13 h0 h3 t h9 h23
  have h25 : ¬ p false 1 6 := fun t => c604 h h4 h13 h23 h12 h3 t
  have h26 : p true 3 6 := Classical.byContradiction (fun t => c18 h h24 t)
  have h27 : p true 1 6 := Classical.byContradiction (fun t => c11 h h25 t)
  have h28 : ¬ p true 2 5 := fun t => c841 h h5 h15 h6 h26 h10 t
  exact c3788 h h6 h22 h2 h10 h15 h26 h18 h27 h1 h16 h28
theorem c12530 (_x15 : p false 2 6) (_x31 : p true 1 5) (_x9 : ¬ p false 1 4) (_x16 : p false 3 4) (_x12 : p false 2 3) (_x4 : ¬ p false 0 4) (_x2 : p false 0 2) (_x10 : p false 1 5) (_x1 : p false 0 1) (_x20 : ¬ p false 4 6) (_x28 : p true 1 2) (_x8 : p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p false 5 6 := fun t => c322 h _x6 _x2 _x12 _x8 _x10 t
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h2 : ¬ p false 3 5 := fun t => c290 h _x6 _x1 _x10 t _x12 _x15
  have h3 : ¬ p false 0 5 := fun t => c372 h _x6 t _x10 _x8 _x12 _x15
  have h4 : ¬ p false 2 4 := fun t => c158 h _x6 _x1 _x8 _x16 t _x15
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17 h h2 t)
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c13 h h4 t)
  have h7 : p false 2 5 := Classical.byContradiction (fun t => c1778 h _x4 _x9 h4 _x20 h3 t h2 h0)
  have h8 : ¬ p true 3 6 := fun t => c763 h _x31 _x28 h6 h1 t h5
  have h9 : ¬ p false 3 6 := fun t => c330 h _x6 _x2 h7 _x10 _x8 t
  exact c18 h h9 h8
theorem c12531 (_x31 : p true 1 5) (_x9 : ¬ p false 1 4) (_x37 : ¬ p true 3 4) (_x12 : p false 2 3) (_x4 : ¬ p false 0 4) (_x2 : p false 0 2) (_x10 : p false 1 5) (_x1 : p false 0 1) (_x20 : ¬ p false 4 6) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h1 : ¬ p false 4 5 := fun t => c68 h _x2 _x1 _x10 t h0 _x12
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c19 h h1 t)
  have h3 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h7 : ¬ p false 2 6 := fun t => c12530 h t _x31 _x9 h0 _x12 _x4 _x2 _x10 _x1 _x20 _x28 h5 h6
  have h8 : p true 2 6 := Classical.byContradiction (fun t => c15 h h7 t)
  have h9 : p false 2 5 := Classical.byContradiction (fun t => c12410 h h2 h7 _x12 t _x2 h3 h8 _x37 _x31 _x1 _x20 _x28 _x29 _x27)
  exact c12405 h _x12 h2 h9 h3 h8 _x37 _x31 _x1 h4 _x28 _x29 _x27
theorem c12532 (_x36 : ¬ p true 2 6) (_x31 : ¬ p true 1 5) (_x9 : ¬ p false 1 4) (_x16 : p false 3 4) (_x21 : ¬ p false 5 6) (_x12 : p false 2 3) (_x4 : ¬ p false 0 4) (_x10 : p false 1 5) (_x1 : p false 0 1) (_x20 : ¬ p false 4 6) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h1 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h3 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h6 : ¬ p false 3 5 := fun t => c290 h _x6 _x1 _x10 t _x12 h5
  have h7 : ¬ p false 0 5 := fun t => c372 h _x6 t _x10 h4 _x12 h5
  have h8 : ¬ p false 2 4 := fun t => c158 h _x6 _x1 h4 _x16 t h5
  have h9 : p true 3 5 := Classical.byContradiction (fun t => c17 h h6 t)
  have h10 : p true 0 5 := Classical.byContradiction (fun t => c5 h h7 t)
  have h11 : p true 2 4 := Classical.byContradiction (fun t => c13 h h8 t)
  have h12 : p false 2 5 := Classical.byContradiction (fun t => c1778 h _x4 _x9 h8 _x20 h7 t h6 _x21)
  have h13 : ¬ p true 2 3 := fun t => c749 h h0 _x28 t h9 h1 h3
  have h14 : ¬ p true 0 2 := fun t => c433 h h10 t _x28 h0 h3 h1
  have h15 : ¬ p true 0 1 := fun t => c385 h h10 t _x28 h11 h3 h1
  have h16 : ¬ p true 1 6 := fun t => c477 h h10 h2 h11 _x28 t h1
  have h17 : ¬ p false 0 3 := fun t => c350 h _x6 t h4 _x10 h12 h5
  have h18 : p true 2 5 := Classical.byContradiction (fun t => c1199 h h15 _x29 _x31 h16 h14 h13 t _x36)
  have h19 : p true 0 3 := Classical.byContradiction (fun t => c3 h h17 t)
  exact c129 h h2 h19 h9 h18 _x28 h0
theorem c12533 (_x38 : p true 3 5) (_x34 : p true 2 4) (_x15 : ¬ p false 2 6) (_x36 : p true 2 6) (_x30 : p true 1 4) (_x40 : p true 4 5) (_x42 : p true 5 6) (_x12 : p false 2 3) (_x25 : p true 0 4) (_x2 : p false 0 2) (_x10 : p false 1 5) (_x1 : p false 0 1) (_x20 : ¬ p false 4 6) (_x28 : p true 1 2) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p true 3 6 := fun t => c781 h _x30 _x28 _x36 t _x38 _x40
  have h1 : ¬ p true 0 3 := fun t => c697 h _x25 t _x38 _x42 _x36 _x34
  have h2 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h0)
  have h3 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h1)
  have h4 : ¬ p false 2 5 := fun t => c286 h _x6 _x1 _x10 t _x12 h2
  exact c4960 h _x38 _x20 h4 _x15 h3 _x2 _x1
theorem c12534 (_x9 : ¬ p false 1 4) (_x37 : ¬ p true 3 4) (_x12 : p false 2 3) (_x4 : ¬ p false 0 4) (_x2 : p false 0 2) (_x10 : p false 1 5) (_x1 : p false 0 1) (_x20 : ¬ p false 4 6) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h1 : ¬ p false 4 5 := fun t => c68 h _x2 _x1 _x10 t h0 _x12
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c19 h h1 t)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h5 : ¬ p false 5 6 := fun t => c322 h h4 _x2 _x12 h3 _x10 t
  have h6 : p true 5 6 := Classical.byContradiction (fun t => c21 h h5 t)
  have h7 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h8 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h9 : ¬ p true 1 5 := fun t => c12531 h t _x9 _x37 _x12 _x4 _x2 _x10 _x1 _x20 _x28 _x29 _x27
  have h10 : p true 2 6 := Classical.byContradiction (fun t => c12532 h t h9 _x9 h0 h5 _x12 _x4 _x10 _x1 _x20 _x28 _x29 h4)
  have h11 : ¬ p true 0 5 := fun t => c469 h t h7 h8 _x28 h10 h6
  have h12 : ¬ p true 0 1 := fun t => c393 h h7 t _x28 h10 h6 h2
  have h13 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h11)
  have h14 : ¬ p false 2 6 := fun t => c372 h h4 h13 _x10 h3 _x12 t
  have h15 : ¬ p false 2 4 := fun t => c94 h h13 _x2 t h0 h3 _x10
  have h16 : p true 2 4 := Classical.byContradiction (fun t => c13 h h15 t)
  have h17 : ¬ p true 3 5 := fun t => c12533 h t h16 h14 h10 h8 h2 h6 _x12 h7 _x2 _x10 _x1 _x20 _x28 h4
  have h18 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h17)
  have h19 : ¬ p false 1 6 := fun t => c326 h h4 _x2 _x12 h18 _x10 t
  have h20 : p true 1 6 := Classical.byContradiction (fun t => c11 h h19 t)
  have h21 : p false 3 6 := Classical.byContradiction (fun t => c1827 h _x4 _x9 h15 h1 h19 h14 t h5)
  have h22 : ¬ p true 0 2 := fun t => c441 h h7 t _x28 h20 h6 h2
  have h23 : ¬ p false 2 5 := fun t => c286 h h4 _x1 _x10 t _x12 h21
  have h24 : p true 3 6 := Classical.byContradiction (fun t => c998 h h12 h22 h11 _x27 _x29 _x37 h17 t)
  have h25 : p true 2 3 := Classical.byContradiction (fun t => c1001 h h12 h22 h11 _x27 _x29 t _x37 h17)
  have h26 : p true 2 5 := Classical.byContradiction (fun t => c14 h h23 t)
  exact c843 h h20 h8 h2 h26 h25 h24
theorem c12535 (_x37 : ¬ p true 3 4) (_x12 : p false 2 3) (_x4 : ¬ p false 0 4) (_x2 : p false 0 2) (_x10 : p false 1 5) (_x1 : p false 0 1) (_x20 : ¬ p false 4 6) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h2 : ¬ p false 5 6 := fun t => c322 h h1 _x2 _x12 h0 _x10 t
  have h3 : p true 5 6 := Classical.byContradiction (fun t => c21 h h2 t)
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h5 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h6 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h7 : ¬ p false 4 5 := fun t => c68 h _x2 _x1 _x10 t h6 _x12
  have h8 : p true 4 5 := Classical.byContradiction (fun t => c19 h h7 t)
  have h9 : p false 1 4 := Classical.byContradiction (fun t => c12534 h t _x37 _x12 _x4 _x2 _x10 _x1 _x20 _x28 _x29 _x27)
  have h10 : ¬ p false 2 6 := fun t => c170 h h1 _x1 h9 h6 _x12 t
  have h11 : ¬ p false 1 6 := fun t => c206 h h1 _x2 _x12 h6 h9 t
  have h12 : ¬ p false 0 5 := fun t => c86 h t _x2 _x12 h6 h9 _x10
  have h13 : p true 2 6 := Classical.byContradiction (fun t => c15 h h10 t)
  have h14 : p true 1 6 := Classical.byContradiction (fun t => c11 h h11 t)
  have h15 : p true 0 5 := Classical.byContradiction (fun t => c5 h h12 t)
  have h16 : ¬ p true 0 1 := fun t => c393 h h4 t _x28 h13 h3 h8
  have h17 : ¬ p true 2 5 := fun t => c487 h h15 h4 h5 h14 _x28 t
  have h18 : ¬ p true 2 4 := fun t => c477 h h15 h4 t _x28 h14 h3
  have h19 : ¬ p true 0 2 := fun t => c441 h h4 t _x28 h14 h3 h8
  have h20 : ¬ p true 1 5 := fun t => c489 h h15 h4 h5 h13 _x28 t
  have h21 : ¬ p true 1 4 := fun t => c469 h h15 h4 t _x28 h13 h3
  have h22 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h17)
  have h23 : p true 2 3 := Classical.byContradiction (fun t => c1211 h h16 _x29 h21 h20 h19 t h18 h17)
  have h24 : ¬ p false 0 3 := fun t => c100 h t _x2 h22 _x10 h9 h6
  have h25 : ¬ p true 0 3 := fun t => c681 h h4 t h23 h13 h3 h8
  exact c3 h h24 h25
theorem c12536 (_x31 : p true 1 5) (_x9 : ¬ p false 1 4) (_x12 : p false 2 3) (_x4 : ¬ p false 0 4) (_x2 : p false 0 2) (_x10 : p false 1 5) (_x1 : p false 0 1) (_x20 : ¬ p false 4 6) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c12535 h t _x12 _x4 _x2 _x10 _x1 _x20 _x28 _x29 _x27)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h4 : ¬ p false 5 6 := fun t => c322 h h3 _x2 _x12 h2 _x10 t
  have h5 : p true 5 6 := Classical.byContradiction (fun t => c21 h h4 t)
  have h6 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h7 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h8 : ¬ p true 2 6 := fun t => c12486 h h5 _x12 t h6 h1 _x31 _x1 h7 _x28 _x29 _x27
  have h9 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h8)
  have h10 : ¬ p false 3 5 := fun t => c290 h h3 _x1 _x10 t _x12 h9
  have h11 : ¬ p false 0 5 := fun t => c372 h h3 t _x10 h2 _x12 h9
  have h12 : ¬ p false 3 4 := fun t => c12530 h h9 _x31 _x9 t _x12 _x4 _x2 _x10 _x1 _x20 _x28 h2 h3
  have h13 : p true 0 5 := Classical.byContradiction (fun t => c5 h h11 t)
  have h14 : p false 2 5 := Classical.byContradiction (fun t => c1773 h _x4 _x9 h12 _x20 h11 t h10 h4)
  have h15 : ¬ p false 0 3 := fun t => c350 h h3 t h2 _x10 h14 h9
  have h16 : ¬ p false 3 6 := fun t => c330 h h3 _x2 h14 _x10 h2 t
  have h17 : p true 0 3 := Classical.byContradiction (fun t => c3 h h15 t)
  have h18 : p true 3 6 := Classical.byContradiction (fun t => c18 h h16 t)
  exact c583 h h13 h17 h18 h7 h0 _x31
theorem c12537 (_x36 : ¬ p true 2 6) (_x31 : ¬ p true 1 5) (_x9 : ¬ p false 1 4) (_x37 : p true 3 4) (_x21 : ¬ p false 5 6) (_x12 : p false 2 3) (_x4 : ¬ p false 0 4) (_x10 : p false 1 5) (_x1 : p false 0 1) (_x20 : ¬ p false 4 6) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h1 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h5 : ¬ p false 3 4 := fun t => c12532 h _x36 _x31 _x9 t _x21 _x12 _x4 _x10 _x1 _x20 _x28 _x29 _x6
  have h6 : ¬ p false 3 5 := fun t => c290 h _x6 _x1 _x10 t _x12 h4
  have h7 : ¬ p false 0 5 := fun t => c372 h _x6 t _x10 h3 _x12 h4
  have h8 : p false 2 5 := Classical.byContradiction (fun t => c1773 h _x4 _x9 h5 _x20 h7 t h6 _x21)
  have h9 : p true 3 5 := Classical.byContradiction (fun t => c17 h h6 t)
  have h10 : p true 0 5 := Classical.byContradiction (fun t => c5 h h7 t)
  have h11 : ¬ p false 0 3 := fun t => c350 h _x6 t h3 _x10 h8 h4
  have h12 : ¬ p true 2 3 := fun t => c749 h h0 _x28 t h9 h1 h2
  have h13 : ¬ p true 0 2 := fun t => c433 h h10 t _x28 h0 h2 h1
  have h14 : p true 0 3 := Classical.byContradiction (fun t => c3 h h11 t)
  have h15 : ¬ p true 2 5 := fun t => c123 h h10 h14 _x37 h0 _x28 t
  have h16 : ¬ p true 1 6 := fun t => c565 h h10 h14 _x37 h0 t h1
  have h17 : ¬ p true 0 1 := fun t => c525 h h14 t h0 h2 h1 h9
  exact c1199 h h17 _x29 _x31 h16 h13 h12 h15 _x36
theorem c12538 (_x16 : p false 3 4) (_x18 : ¬ p false 3 6) (_x15 : ¬ p false 2 6) (_x11 : ¬ p false 1 6) (_x17 : p false 3 5) (_x9 : ¬ p false 1 4) (_x21 : ¬ p false 5 6) (_x12 : p false 2 3) (_x4 : ¬ p false 0 4) (_x2 : p false 0 2) (_x10 : p false 1 5) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 4 5 := fun t => c68 h _x2 _x1 _x10 t _x16 _x12
  have h1 : ¬ p false 2 4 := fun t => c64 h _x2 _x1 _x10 _x17 _x16 t
  exact c1827 h _x4 _x9 h1 h0 _x11 _x15 _x18 _x21
theorem c12539 (_x18 : ¬ p false 3 6) (_x15 : ¬ p false 2 6) (_x11 : ¬ p false 1 6) (_x17 : p false 3 5) (_x36 : p true 2 6) (_x9 : ¬ p false 1 4) (_x21 : ¬ p false 5 6) (_x12 : p false 2 3) (_x4 : ¬ p false 0 4) (_x2 : p false 0 2) (_x10 : p false 1 5) (_x1 : p false 0 1) (_x28 : p true 1 2) (_x8 : p false 1 3) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h2 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h3 : ¬ p true 0 3 := fun t => c249 h h1 t h2 _x36 _x28 h0
  have h4 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h3)
  have h5 : ¬ p false 3 4 := fun t => c12538 h t _x18 _x15 _x11 _x17 _x9 _x21 _x12 _x4 _x2 _x10 _x1
  have h6 : p false 2 4 := Classical.byContradiction (fun t => c1832 h _x4 _x9 t h5 _x11 _x15 _x18 _x21)
  have h7 : p false 4 5 := Classical.byContradiction (fun t => c1822 h _x4 _x9 h5 t _x11 _x15 _x18 _x21)
  exact c96 h h4 _x2 h6 h7 _x10 _x8
theorem c12540 (_x9 : ¬ p false 1 4) (_x12 : p false 2 3) (_x4 : ¬ p false 0 4) (_x2 : p false 0 2) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c12373 h t _x20 _x7 _x29 _x27)
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c12529 h t _x20 _x7 _x29 _x27)
  have h3 : p true 3 4 := Classical.byContradiction (fun t => c12535 h t _x12 _x4 _x2 h2 h1 _x20 h0 _x29 _x27)
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h6 : ¬ p false 5 6 := fun t => c322 h h5 _x2 _x12 h4 h2 t
  have h7 : p true 5 6 := Classical.byContradiction (fun t => c21 h h6 t)
  have h8 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h9 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h10 : ¬ p true 1 5 := fun t => c12536 h t _x9 _x12 _x4 _x2 h2 h1 _x20 h0 _x29 _x27
  have h11 : p true 2 6 := Classical.byContradiction (fun t => c12537 h t h10 _x9 h3 h6 _x12 _x4 h2 h1 _x20 h0 _x29 h5)
  have h12 : ¬ p true 3 5 := fun t => c787 h h9 h0 h11 h7 t h3
  have h13 : ¬ p true 0 5 := fun t => c469 h t h8 h9 h0 h11 h7
  have h14 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h12)
  have h15 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h13)
  have h16 : ¬ p false 1 6 := fun t => c326 h h5 _x2 _x12 h14 h2 t
  have h17 : ¬ p false 2 6 := fun t => c290 h h5 h1 h2 h14 _x12 t
  have h18 : ¬ p true 0 1 := fun t => c12351 h _x4 h3 h15 h11 h2 t _x20 _x7 _x29 h5
  have h19 : p true 1 6 := Classical.byContradiction (fun t => c11 h h16 t)
  have h20 : p false 3 6 := Classical.byContradiction (fun t => c12539 h t h17 h16 h14 h11 _x9 h6 _x12 _x4 _x2 h2 h1 h0 h4)
  have h21 : ¬ p false 2 5 := fun t => c286 h h5 h1 h2 t _x12 h20
  have h22 : p true 2 5 := Classical.byContradiction (fun t => c14 h h21 t)
  have h23 : ¬ p true 2 3 := fun t => c835 h h19 h9 h3 t h22 h7
  have h24 : ¬ p true 0 2 := fun t => c457 h h8 t h22 h7 h19 h9
  have h25 : ¬ p true 3 6 := fun t => c775 h h9 h0 h22 h7 t h3
  exact c999 h h18 h24 h13 _x27 _x29 h23 h12 h25
theorem c12541 (_x15 : p false 2 6) (_x9 : p false 1 4) (_x37 : p true 3 4) (_x12 : p false 2 3) (_x4 : ¬ p false 0 4) (_x2 : p false 0 2) (_x10 : p false 1 5) (_x1 : p false 0 1) (_x20 : ¬ p false 4 6) (_x8 : p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p false 5 6 := fun t => c322 h _x6 _x2 _x12 _x8 _x10 t
  have h1 : p true 5 6 := Classical.byContradiction (fun t => c21 h h0 t)
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h3 : ¬ p false 3 5 := fun t => c290 h _x6 _x1 _x10 t _x12 _x15
  have h4 : ¬ p false 0 5 := fun t => c372 h _x6 t _x10 _x8 _x12 _x15
  have h5 : ¬ p false 3 4 := fun t => c170 h _x6 _x1 _x9 t _x12 _x15
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h h3 t)
  have h7 : ¬ p false 2 4 := fun t => c8645 h _x15 _x6 h6 _x1 _x9 t h1 _x12 _x10 h2
  have h8 : p false 2 5 := Classical.byContradiction (fun t => c1768 h _x4 h7 h5 _x20 h4 t h3 h0)
  have h9 : ¬ p false 3 6 := fun t => c330 h _x6 _x2 h8 _x10 _x8 t
  have h10 : ¬ p false 4 5 := fun t => c398 h _x6 _x1 _x9 t h8 _x15
  have h11 : p true 3 6 := Classical.byContradiction (fun t => c18 h h9 t)
  have h12 : p true 4 5 := Classical.byContradiction (fun t => c19 h h10 t)
  exact c2332 h _x37 h6 h1 h2 h12 h11
theorem c12542 (_x38 : p true 3 5) (_x39 : p true 3 6) (_x31 : ¬ p true 1 5) (_x36 : p true 2 6) (_x9 : p false 1 4) (_x37 : p true 3 4) (_x42 : p true 5 6) (_x12 : p false 2 3) (_x25 : p true 0 4) (_x2 : p false 0 2) (_x41 : p true 4 6) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) : False := by
  have h0 : ¬ p true 0 1 := fun t => c151 h _x25 t _x28 _x36 _x39 _x37
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : ¬ p true 1 4 := fun t => c787 h t _x28 _x36 _x42 _x38 _x37
  have h3 : ¬ p true 0 2 := fun t => c667 h _x25 t _x36 _x42 _x38 _x37
  have h4 : ¬ p true 4 5 := fun t => c3184 h _x38 _x42 _x41 _x39 _x36 t _x37
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h4)
  have h6 : ¬ p false 0 5 := fun t => c82 h t _x2 _x12 h1 _x9 h5
  have h7 : p true 0 5 := Classical.byContradiction (fun t => c5 h h6 t)
  have h8 : ¬ p true 2 3 := fun t => c717 h h7 _x25 _x37 t _x36 _x42
  have h9 : ¬ p true 2 5 := fun t => c721 h h7 _x25 _x37 _x39 _x36 t
  have h10 : ¬ p true 2 4 := fun t => c713 h h7 _x25 t _x36 _x39 _x38
  exact c1211 h h0 _x29 h2 _x31 h3 h8 h10 h9
theorem c12543 (_x14 : p false 2 5) (_x31 : ¬ p true 1 5) (_x15 : ¬ p false 2 6) (_x9 : p false 1 4) (_x37 : p true 3 4) (_x12 : p false 2 3) (_x4 : ¬ p false 0 4) (_x2 : p false 0 2) (_x10 : p false 1 5) (_x1 : p false 0 1) (_x41 : p true 4 6) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : ¬ p false 5 6 := fun t => c322 h _x6 _x2 _x12 h1 _x10 t
  have h3 : p true 5 6 := Classical.byContradiction (fun t => c21 h h2 t)
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h5 : ¬ p false 3 6 := fun t => c330 h _x6 _x2 _x14 _x10 h1 t
  have h6 : p true 3 6 := Classical.byContradiction (fun t => c18 h h5 t)
  have h7 : ¬ p true 0 1 := fun t => c151 h h4 t _x28 h0 h6 _x37
  have h8 : ¬ p true 3 5 := fun t => c12542 h t h6 _x31 h0 _x9 _x37 h3 _x12 h4 _x2 _x41 _x28 _x29
  have h9 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h8)
  have h10 : ¬ p false 1 6 := fun t => c326 h _x6 _x2 _x12 h9 _x10 t
  have h11 : ¬ p false 3 4 := fun t => c52 h _x2 _x1 _x9 t h9 _x14
  have h12 : ¬ p false 4 5 := fun t => c56 h _x2 _x1 _x9 t h9 _x12
  have h13 : p true 1 6 := Classical.byContradiction (fun t => c11 h h10 t)
  have h14 : p true 4 5 := Classical.byContradiction (fun t => c19 h h12 t)
  have h15 : p false 2 4 := Classical.byContradiction (fun t => c1817 h _x4 t h11 h12 h10 _x15 h5 h2)
  have h16 : ¬ p true 2 5 := fun t => c771 h h13 _x28 t h14 _x37 h6
  have h17 : ¬ p true 0 2 := fun t => c199 h h4 t _x28 h13 h6 _x37
  have h18 : ¬ p true 2 3 := fun t => c743 h h13 _x28 t _x37 h14 h3
  have h19 : ¬ p false 0 5 := fun t => c90 h t _x2 h15 _x9 h1 h9
  have h20 : p true 0 5 := Classical.byContradiction (fun t => c5 h h19 t)
  have h21 : ¬ p true 1 4 := fun t => c469 h h20 h4 t _x28 h0 h3
  have h22 : ¬ p true 2 4 := fun t => c477 h h20 h4 t _x28 h13 h3
  exact c1211 h h7 _x29 h21 _x31 h17 h18 h22 h16
theorem c12544 (_x38 : p true 3 5) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) (_x25 : p true 0 4) (_x2 : p false 0 2) (_x1 : p false 0 1) (_x20 : ¬ p false 4 6) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h3 : ¬ p false 0 3 := fun t => c4960 h _x38 _x20 _x14 _x15 t _x2 _x1
  have h4 : ¬ p true 0 3 := fun t => c693 h _x25 t _x38 h0 h1 h2
  exact c3 h h3 h4
theorem c12545 (_x12 : p false 2 3) (_x4 : ¬ p false 0 4) (_x2 : p false 0 2) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c12529 h t _x20 _x7 _x29 _x27)
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c12373 h t _x20 _x7 _x29 _x27)
  have h3 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h7 : ¬ p false 5 6 := fun t => c322 h h6 _x2 _x12 h5 h1 t
  have h8 : p true 5 6 := Classical.byContradiction (fun t => c21 h h7 t)
  have h9 : p true 3 4 := Classical.byContradiction (fun t => c12535 h t _x12 _x4 _x2 h1 h2 _x20 h4 _x29 _x27)
  have h10 : p false 1 4 := Classical.byContradiction (fun t => c12540 h t _x12 _x4 _x2 _x20 _x7 _x29 _x27)
  have h11 : ¬ p false 2 6 := fun t => c12541 h t h10 h9 _x12 _x4 _x2 h1 h2 _x20 h5 h6
  have h12 : p true 2 6 := Classical.byContradiction (fun t => c15 h h11 t)
  have h13 : ¬ p true 1 5 := fun t => c12486 h h8 _x12 h12 h0 h9 t h2 h3 h4 _x29 _x27
  have h14 : ¬ p false 2 5 := fun t => c12543 h t h13 h11 h10 h9 _x12 _x4 _x2 h1 h2 h3 h4 _x29 h6
  have h15 : p true 2 5 := Classical.byContradiction (fun t => c14 h h14 t)
  have h16 : ¬ p true 0 1 := fun t => c389 h h0 t h4 h15 h8 h3
  have h17 : ¬ p true 3 5 := fun t => c12544 h t h14 h11 h0 _x2 h2 _x20
  have h18 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h17)
  have h19 : ¬ p false 1 6 := fun t => c326 h h6 _x2 _x12 h18 h1 t
  have h20 : ¬ p false 4 5 := fun t => c56 h _x2 h2 h10 t h18 _x12
  have h21 : p true 1 6 := Classical.byContradiction (fun t => c11 h h19 t)
  have h22 : p true 4 5 := Classical.byContradiction (fun t => c19 h h20 t)
  have h23 : ¬ p true 3 6 := fun t => c771 h h21 h4 h15 h22 h9 t
  have h24 : ¬ p true 0 5 := fun t => c487 h t h0 h3 h21 h4 h15
  have h25 : ¬ p true 2 3 := fun t => c743 h h21 h4 t h9 h22 h8
  have h26 : ¬ p true 0 2 := fun t => c441 h h0 t h4 h21 h8 h22
  exact c999 h h16 h26 h24 _x27 _x29 h25 h17 h23
theorem c12546 (_x14 : p false 2 5) (_x15 : p false 2 6) (_x9 : ¬ p false 1 4) (_x16 : p false 3 4) (_x12 : ¬ p false 2 3) (_x4 : ¬ p false 0 4) (_x2 : p false 0 2) (_x10 : p false 1 5) (_x1 : p false 0 1) (_x20 : ¬ p false 4 6) (_x8 : p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p false 0 3 := fun t => c350 h _x6 t _x8 _x10 _x14 _x15
  have h1 : ¬ p false 3 5 := fun t => c278 h _x6 _x1 _x8 t _x14 _x15
  have h2 : ¬ p false 3 6 := fun t => c330 h _x6 _x2 _x14 _x10 _x8 t
  have h3 : ¬ p false 4 5 := fun t => c40 h _x2 _x1 _x8 _x16 t _x14
  exact c1619 h h0 _x12 h1 h2 _x4 _x9 h3 _x20
theorem c12548 (_x38 : p true 3 5) (_x35 : p true 2 5) (_x15 : p false 2 6) (_x30 : p true 1 4) (_x33 : p true 2 3) (_x25 : p true 0 4) (_x2 : p false 0 2) (_x10 : p false 1 5) (_x41 : p true 4 6) (_x28 : p true 1 2) (_x8 : p false 1 3) : False := by
  have h0 : ¬ p true 3 6 := fun t => c769 h _x30 _x28 _x35 _x38 t _x41
  have h1 : ¬ p true 0 5 := fun t => c131 h t _x25 _x30 _x28 _x33 _x38
  have h2 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h0)
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  exact c342 h h3 _x2 _x15 h2 _x8 _x10
theorem c12549 (_x15 : p false 2 6) (_x9 : ¬ p false 1 4) (_x16 : p false 3 4) (_x12 : ¬ p false 2 3) (_x4 : ¬ p false 0 4) (_x2 : p false 0 2) (_x10 : p false 1 5) (_x1 : p false 0 1) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x8 : p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h3 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : ¬ p false 2 4 := fun t => c158 h _x6 _x1 _x8 _x16 t _x15
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c13 h h5 t)
  have h7 : ¬ p false 2 5 := fun t => c12546 h t _x15 _x9 _x16 _x12 _x4 _x2 _x10 _x1 _x20 _x8 _x6
  have h8 : p true 2 5 := Classical.byContradiction (fun t => c14 h h7 t)
  have h9 : ¬ p true 3 5 := fun t => c12548 h t h8 _x15 h0 h1 h2 _x2 _x10 h3 h4 _x8
  have h10 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h9)
  have h11 : ¬ p false 3 6 := fun t => c292 h _x2 _x1 _x10 h10 t _x15
  have h12 : ¬ p false 5 6 := fun t => c280 h _x2 _x1 _x8 h10 t _x15
  have h13 : p true 3 6 := Classical.byContradiction (fun t => c18 h h11 t)
  have h14 : p true 0 3 := Classical.byContradiction (fun t => c7057 h _x12 _x9 _x7 h11 _x6 t _x10 _x16 _x20 _x1)
  have h15 : p true 5 6 := Classical.byContradiction (fun t => c21 h h12 t)
  exact c705 h h2 h14 h13 h15 h8 h6
theorem c12550 (_x18 : ¬ p false 3 6) (_x36 : p true 2 6) (_x9 : ¬ p false 1 4) (_x16 : p false 3 4) (_x12 : ¬ p false 2 3) (_x25 : p true 0 4) (_x10 : p false 1 5) (_x1 : p false 0 1) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x6 : p false 0 6) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h3 : p true 0 3 := Classical.byContradiction (fun t => c7057 h _x12 _x9 _x7 _x18 _x6 t _x10 _x16 _x20 _x1)
  exact c249 h _x25 h3 h2 _x36 h1 h0
theorem c12551 (_x9 : ¬ p false 1 4) (_x16 : p false 3 4) (_x12 : ¬ p false 2 3) (_x4 : ¬ p false 0 4) (_x2 : p false 0 2) (_x10 : p false 1 5) (_x1 : p false 0 1) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x8 : p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h1 : ¬ p false 2 6 := fun t => c12549 h t _x9 _x16 _x12 _x4 _x2 _x10 _x1 _x20 _x7 _x8 _x6
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h h1 t)
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c12550 h t h2 _x9 _x16 _x12 h0 _x10 _x1 _x20 _x7 _x6)
  have h4 : ¬ p false 2 5 := fun t => c330 h _x6 _x2 t _x10 _x8 h3
  have h5 : ¬ p false 4 5 := fun t => c530 h _x6 _x1 _x10 t _x16 h3
  exact c1464 h _x7 _x12 h4 h1 _x4 _x9 h5 _x20
theorem c12552 (_x14 : p false 2 5) (_x18 : ¬ p false 3 6) (_x13 : ¬ p false 2 4) (_x15 : p false 2 6) (_x9 : p false 1 4) (_x12 : ¬ p false 2 3) (_x4 : ¬ p false 0 4) (_x10 : p false 1 5) (_x1 : p false 0 1) (_x20 : ¬ p false 4 6) (_x8 : p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p false 0 3 := fun t => c350 h _x6 t _x8 _x10 _x14 _x15
  have h1 : ¬ p false 3 5 := fun t => c278 h _x6 _x1 _x8 t _x14 _x15
  have h2 : ¬ p false 4 5 := fun t => c398 h _x6 _x1 _x9 t _x14 _x15
  exact c1618 h h0 _x12 h1 _x18 _x4 _x13 h2 _x20
theorem c12553 (_x11 : p false 1 6) (_x19 : ¬ p false 4 5) (_x5 : p false 0 5) (_x18 : ¬ p false 3 6) (_x13 : ¬ p false 2 4) (_x15 : p false 2 6) (_x9 : p false 1 4) (_x16 : p false 3 4) (_x12 : ¬ p false 2 3) (_x4 : ¬ p false 0 4) (_x2 : p false 0 2) (_x20 : ¬ p false 4 6) (_x8 : p false 1 3) : False := by
  have h0 : ¬ p false 3 5 := fun t => c338 h _x5 _x2 _x15 _x11 _x8 t
  have h1 : ¬ p false 0 3 := fun t => c220 h t _x2 _x15 _x11 _x9 _x16
  exact c1618 h h1 _x12 h0 _x18 _x4 _x13 _x19 _x20
theorem c12554 (_x15 : p false 2 6) (_x16 : p false 3 4) (_x12 : ¬ p false 2 3) (_x4 : ¬ p false 0 4) (_x2 : p false 0 2) (_x10 : p false 1 5) (_x1 : p false 0 1) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x8 : p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p false 1 4 := Classical.byContradiction (fun t => c12551 h t _x16 _x12 _x4 _x2 _x10 _x1 _x20 _x7 _x8 _x6)
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h3 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : ¬ p false 2 4 := fun t => c158 h _x6 _x1 _x8 _x16 t _x15
  have h6 : ¬ p false 3 6 := fun t => c172 h _x2 _x1 h0 _x16 t _x15
  have h7 : p true 2 4 := Classical.byContradiction (fun t => c13 h h5 t)
  have h8 : p true 3 6 := Classical.byContradiction (fun t => c18 h h6 t)
  have h9 : ¬ p false 2 5 := fun t => c12552 h t h6 h5 _x15 h0 _x12 _x4 _x10 _x1 _x20 _x8 _x6
  have h10 : p true 2 5 := Classical.byContradiction (fun t => c14 h h9 t)
  have h11 : ¬ p true 0 5 := fun t => c729 h t h2 h3 h8 h1 h10
  have h12 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h11)
  have h13 : ¬ p false 4 5 := fun t => c11603 h _x15 _x20 h6 _x12 h0 h9 _x1 _x2 _x7 t h5 h12
  have h14 : p true 4 5 := Classical.byContradiction (fun t => c19 h h13 t)
  have h15 : ¬ p false 1 6 := fun t => c12553 h t h13 h12 h6 h5 _x15 h0 _x16 _x12 _x4 _x2 _x20 _x8
  have h16 : p true 1 6 := Classical.byContradiction (fun t => c11 h h15 t)
  have h17 : p false 5 6 := Classical.byContradiction (fun t => c1562 h _x7 _x12 h5 h9 h15 h6 _x20 t)
  have h18 : ¬ p true 3 5 := fun t => c759 h h16 h4 h7 h14 t h8
  have h19 : ¬ p false 3 5 := fun t => c280 h _x2 _x1 _x8 t h17 _x15
  exact c17 h h19 h18
theorem c12555 (_x14 : p false 2 5) (_x36 : p true 2 6) (_x9 : p false 1 4) (_x16 : p false 3 4) (_x12 : ¬ p false 2 3) (_x4 : ¬ p false 0 4) (_x2 : p false 0 2) (_x10 : p false 1 5) (_x1 : p false 0 1) (_x20 : ¬ p false 4 6) (_x8 : p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h2 : ¬ p false 3 6 := fun t => c330 h _x6 _x2 _x14 _x10 _x8 t
  have h3 : ¬ p false 4 5 := fun t => c40 h _x2 _x1 _x8 _x16 t _x14
  have h4 : ¬ p false 0 3 := fun t => c100 h t _x2 _x14 _x10 _x9 _x16
  have h5 : ¬ p false 3 5 := fun t => c52 h _x2 _x1 _x9 _x16 t _x14
  have h6 : p true 4 5 := Classical.byContradiction (fun t => c19 h h3 t)
  have h7 : p true 0 3 := Classical.byContradiction (fun t => c3 h h4 t)
  have h8 : p false 2 4 := Classical.byContradiction (fun t => c1618 h h4 _x12 h5 h2 _x4 t h3 _x20)
  have h9 : ¬ p true 0 5 := fun t => c679 h t h7 h0 _x36 h1 h6
  have h10 : ¬ p false 0 5 := fun t => c94 h t _x2 h8 _x16 _x8 _x10
  exact c5 h h10 h9
theorem c12556 (_x37 : ¬ p true 3 4) (_x12 : ¬ p false 2 3) (_x4 : ¬ p false 0 4) (_x2 : p false 0 2) (_x10 : p false 1 5) (_x1 : p false 0 1) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x8 : p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h5 : p false 1 4 := Classical.byContradiction (fun t => c12551 h t h4 _x12 _x4 _x2 _x10 _x1 _x20 _x7 _x8 _x6)
  have h6 : ¬ p false 2 6 := fun t => c12554 h t h4 _x12 _x4 _x2 _x10 _x1 _x20 _x7 _x8 _x6
  have h7 : p true 2 6 := Classical.byContradiction (fun t => c15 h h6 t)
  have h8 : ¬ p false 2 5 := fun t => c12555 h t h7 h5 h4 _x12 _x4 _x2 _x10 _x1 _x20 _x8 _x6
  have h9 : p true 2 5 := Classical.byContradiction (fun t => c14 h h8 t)
  have h10 : ¬ p true 3 5 := fun t => c12544 h t h8 h6 h1 _x2 _x1 _x20
  have h11 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h10)
  have h12 : ¬ p false 5 6 := fun t => c514 h _x6 _x1 h5 h4 h11 t
  have h13 : ¬ p false 2 4 := fun t => c64 h _x2 _x1 _x10 h11 h4 t
  have h14 : p true 5 6 := Classical.byContradiction (fun t => c21 h h12 t)
  have h15 : p true 2 4 := Classical.byContradiction (fun t => c13 h h13 t)
  have h16 : ¬ p true 0 1 := fun t => c389 h h1 t h3 h9 h14 h2
  have h17 : ¬ p true 0 3 := fun t => c677 h h1 t h0 h9 h14 h2
  have h18 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h17)
  have h19 : p false 3 6 := Classical.byContradiction (fun t => c5002 h t _x20 h8 h6 h18 _x2 _x1)
  have h20 : ¬ p false 0 5 := fun t => c612 h _x6 t _x10 h5 h4 h19
  have h21 : p true 0 5 := Classical.byContradiction (fun t => c5 h h20 t)
  have h22 : ¬ p true 1 5 := fun t => c489 h h21 h1 h2 h7 h3 t
  have h23 : ¬ p true 1 4 := fun t => c469 h h21 h1 t h3 h7 h14
  have h24 : ¬ p true 1 6 := fun t => c487 h h21 h1 h2 t h3 h9
  have h25 : ¬ p true 3 6 := fun t => c709 h h21 h1 h15 h0 t h14
  exact c1243 h h16 h23 h22 h24 h17 _x37 h10 h25
theorem c12557 (_x14 : p false 2 5) (_x15 : p false 2 6) (_x9 : ¬ p false 1 4) (_x12 : ¬ p false 2 3) (_x4 : ¬ p false 0 4) (_x2 : p false 0 2) (_x10 : p false 1 5) (_x1 : p false 0 1) (_x20 : ¬ p false 4 6) (_x8 : p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p false 0 3 := fun t => c350 h _x6 t _x8 _x10 _x14 _x15
  have h1 : ¬ p false 3 5 := fun t => c278 h _x6 _x1 _x8 t _x14 _x15
  have h2 : ¬ p false 3 6 := fun t => c330 h _x6 _x2 _x14 _x10 _x8 t
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c1620 h h0 _x12 h1 h2 _x4 _x9 t _x20)
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c1619 h h0 _x12 h1 h2 _x4 _x9 t _x20)
  exact c410 h _x6 _x1 _x10 h4 h3 _x15
theorem c12558 (_x15 : p false 2 6) (_x9 : ¬ p false 1 4) (_x37 : p true 3 4) (_x12 : ¬ p false 2 3) (_x4 : ¬ p false 0 4) (_x2 : p false 0 2) (_x10 : p false 1 5) (_x1 : p false 0 1) (_x20 : ¬ p false 4 6) (_x28 : p true 1 2) (_x8 : p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h3 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h4 : ¬ p false 2 5 := fun t => c12557 h t _x15 _x9 _x12 _x4 _x2 _x10 _x1 _x20 _x8 _x6
  have h5 : p true 2 5 := Classical.byContradiction (fun t => c14 h h4 t)
  have h6 : ¬ p true 3 5 := fun t => c12548 h t h5 _x15 h0 h1 h2 _x2 _x10 h3 _x28 _x8
  have h7 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h6)
  have h8 : ¬ p false 3 6 := fun t => c292 h _x2 _x1 _x10 h7 t _x15
  have h9 : ¬ p false 5 6 := fun t => c280 h _x2 _x1 _x8 h7 t _x15
  have h10 : p true 3 6 := Classical.byContradiction (fun t => c18 h h8 t)
  have h11 : p true 5 6 := Classical.byContradiction (fun t => c21 h h9 t)
  exact c775 h h0 _x28 h5 h11 h10 _x37
theorem c12559 (_x38 : p true 3 5) (_x23 : ¬ p true 0 2) (_x24 : ¬ p true 0 3) (_x22 : ¬ p true 0 1) (_x39 : p true 3 6) (_x36 : p true 2 6) (_x30 : p true 1 4) (_x37 : p true 3 4) (_x33 : p true 2 3) (_x41 : p true 4 6) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 1 5 := fun t => c783 h t _x28 _x36 _x41 _x37 _x38
  have h1 : ¬ p true 5 6 := fun t => c787 h _x30 _x28 _x36 t _x38 _x37
  have h2 : ¬ p true 4 5 := fun t => c781 h _x30 _x28 _x36 _x39 _x38 t
  have h3 : ¬ p true 2 5 := fun t => c769 h _x30 _x28 t _x38 _x39 _x41
  exact c3776 h _x23 _x24 _x22 h0 h2 _x30 _x39 _x33 h1 h3 _x28
theorem c12560 (_x21 : ¬ p false 5 6) (_x11 : ¬ p false 1 6) (_x17 : p false 3 5) (_x18 : ¬ p false 3 6) (_x15 : ¬ p false 2 6) (_x16 : ¬ p false 3 4) (_x9 : ¬ p false 1 4) (_x4 : ¬ p false 0 4) (_x2 : p false 0 2) (_x1 : p false 0 1) (_x8 : p false 1 3) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c1822 h _x4 _x9 _x16 t _x11 _x15 _x18 _x21)
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c1832 h _x4 _x9 t _x16 _x11 _x15 _x18 _x21)
  exact c44 h _x2 _x1 _x8 _x17 h0 h1
theorem c12561 (_x40 : p true 4 5) (_x38 : ¬ p true 3 5) (_x23 : ¬ p true 0 2) (_x32 : p true 1 6) (_x24 : ¬ p true 0 3) (_x22 : ¬ p true 0 1) (_x39 : p true 3 6) (_x37 : p true 3 4) (_x33 : p true 2 3) (_x41 : p true 4 6) (_x28 : p true 1 2) (_x27 : ¬ p true 0 6) : False := by
  have h0 : ¬ p true 5 6 := fun t => c743 h _x32 _x28 _x33 _x37 _x40 t
  have h1 : ¬ p true 1 5 := fun t => c751 h t _x28 _x33 _x39 _x41 _x40
  have h2 : ¬ p true 2 5 := fun t => c771 h _x32 _x28 t _x40 _x37 _x39
  exact c1105 h _x22 _x23 _x24 _x27 h1 h2 _x38 h0
theorem c12562 (_x35 : ¬ p true 2 5) (_x34 : p true 2 4) (_x40 : ¬ p true 4 5) (_x38 : ¬ p true 3 5) (_x23 : ¬ p true 0 2) (_x32 : p true 1 6) (_x22 : ¬ p true 0 1) (_x39 : p true 3 6) (_x36 : p true 2 6) (_x30 : p true 1 4) (_x37 : p true 3 4) (_x33 : p true 2 3) (_x41 : p true 4 6) (_x28 : p true 1 2) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 5 6 := Classical.byContradiction (fun t => c3788 h _x37 _x34 _x28 _x36 _x30 _x39 _x33 _x32 _x41 t _x35)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c3906 h _x23 _x27 _x22 t _x40 _x34 _x39 _x38 _x32 _x35 _x28)
  exact c745 h h1 _x28 _x33 _x37 _x41 h0
theorem c12563 (_x17 : p false 3 5) (_x39 : p true 3 6) (_x14 : p false 2 5) (_x36 : p true 2 6) (_x30 : p true 1 4) (_x37 : p true 3 4) (_x33 : p true 2 3) (_x25 : p true 0 4) (_x2 : p false 0 2) (_x1 : p false 0 1) (_x41 : p true 4 6) (_x28 : p true 1 2) (_x8 : p false 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : ¬ p true 0 3 := fun t => c249 h _x25 t _x39 _x36 _x28 _x30
  have h1 : ¬ p true 0 1 := fun t => c151 h _x25 t _x28 _x36 _x39 _x37
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h3 : ¬ p false 1 6 := fun t => c334 h h2 _x2 _x14 _x17 _x8 t
  have h4 : p true 1 6 := Classical.byContradiction (fun t => c11 h h3 t)
  have h5 : ¬ p true 0 2 := fun t => c199 h _x25 t _x28 h4 _x39 _x37
  have h6 : ¬ p true 3 5 := fun t => c12559 h t h5 h0 h1 _x39 _x36 _x30 _x37 _x33 _x41 _x28
  have h7 : ¬ p true 4 5 := fun t => c12561 h t h6 h5 h4 h0 h1 _x39 _x37 _x33 _x41 _x28 _x27
  have h8 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h7)
  have h9 : ¬ p false 2 4 := fun t => c44 h _x2 _x1 _x8 _x17 h8 t
  have h10 : p true 2 4 := Classical.byContradiction (fun t => c13 h h9 t)
  have h11 : p true 2 5 := Classical.byContradiction (fun t => c12562 h t h10 h7 h6 h5 h4 h1 _x39 _x36 _x30 _x37 _x33 _x41 _x28 _x27)
  have h12 : ¬ p true 1 5 := fun t => c841 h t _x30 _x37 _x39 _x36 h11
  have h13 : ¬ p true 5 6 := fun t => c775 h _x30 _x28 h11 t _x39 _x37
  exact c1103 h h1 h5 h0 _x27 h12 h6 h7 h13
theorem c12564 (_x9 : ¬ p false 1 4) (_x12 : ¬ p false 2 3) (_x4 : ¬ p false 0 4) (_x2 : p false 0 2) (_x10 : p false 1 5) (_x1 : p false 0 1) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x8 : p false 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c12556 h t _x12 _x4 _x2 _x10 _x1 _x20 _x7 _x8 h0)
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h3 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h7 : ¬ p false 3 4 := fun t => c12551 h _x9 t _x12 _x4 _x2 _x10 _x1 _x20 _x7 _x8 h0
  have h8 : ¬ p false 2 6 := fun t => c12558 h t _x9 h1 _x12 _x4 _x2 _x10 _x1 _x20 h5 _x8 h0
  have h9 : p true 2 6 := Classical.byContradiction (fun t => c15 h h8 t)
  have h10 : p false 2 5 := Classical.byContradiction (fun t => c1465 h _x7 _x12 t h8 _x4 _x9 h7 _x20)
  have h11 : ¬ p false 3 6 := fun t => c330 h h0 _x2 h10 _x10 _x8 t
  have h12 : p true 3 6 := Classical.byContradiction (fun t => c18 h h11 t)
  have h13 : ¬ p true 0 1 := fun t => c151 h h3 t h5 h9 h12 h1
  have h14 : ¬ p true 0 3 := fun t => c249 h h3 t h12 h9 h5 h6
  have h15 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h14)
  have h16 : ¬ p false 3 5 := fun t => c12563 h t h12 h10 h9 h6 h1 h2 h3 _x2 _x1 h4 h5 _x8 _x27
  have h17 : p true 3 5 := Classical.byContradiction (fun t => c17 h h16 t)
  have h18 : ¬ p true 5 6 := fun t => c787 h h6 h5 h9 t h17 h1
  have h19 : p true 0 2 := Classical.byContradiction (fun t => c12559 h h17 t h14 h13 h12 h9 h6 h1 h2 h4 h5)
  have h20 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h18)
  have h21 : ¬ p true 1 6 := fun t => c199 h h3 h19 h5 t h12 h1
  have h22 : ¬ p false 1 6 := fun t => c336 h h15 _x2 h10 h20 t _x8
  exact c11 h h22 h21
theorem c12565 (_x14 : p false 2 5) (_x15 : p false 2 6) (_x9 : p false 1 4) (_x37 : p true 3 4) (_x12 : ¬ p false 2 3) (_x4 : ¬ p false 0 4) (_x2 : p false 0 2) (_x10 : p false 1 5) (_x1 : p false 0 1) (_x20 : ¬ p false 4 6) (_x8 : p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h1 : ¬ p false 0 3 := fun t => c350 h _x6 t _x8 _x10 _x14 _x15
  have h2 : ¬ p false 3 5 := fun t => c278 h _x6 _x1 _x8 t _x14 _x15
  have h3 : ¬ p false 3 6 := fun t => c330 h _x6 _x2 _x14 _x10 _x8 t
  have h4 : ¬ p false 4 5 := fun t => c398 h _x6 _x1 _x9 t _x14 _x15
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17 h h2 t)
  have h6 : p false 2 4 := Classical.byContradiction (fun t => c1618 h h1 _x12 h2 h3 _x4 t h4 _x20)
  have h7 : p true 3 6 := Classical.byContradiction (fun t => c18 h h3 t)
  have h8 : p true 4 5 := Classical.byContradiction (fun t => c19 h h4 t)
  have h9 : ¬ p true 5 6 := fun t => c2332 h _x37 h5 t h0 h8 h7
  have h10 : ¬ p false 5 6 := fun t => c394 h _x6 _x1 _x9 h6 _x14 t
  exact c21 h h10 h9
theorem c12566 (_x18 : p false 3 6) (_x36 : ¬ p true 2 6) (_x14 : ¬ p false 2 5) (_x16 : ¬ p false 3 4) (_x15 : p false 2 6) (_x9 : p false 1 4) (_x37 : p true 3 4) (_x33 : p true 2 3) (_x4 : ¬ p false 0 4) (_x2 : p false 0 2) (_x10 : p false 1 5) (_x1 : p false 0 1) (_x20 : ¬ p false 4 6) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h5 : ¬ p false 3 5 := fun t => c292 h _x2 _x1 _x10 t _x18 _x15
  have h6 : ¬ p false 0 5 := fun t => c342 h t _x2 _x15 _x18 h3 _x10
  have h7 : ¬ p false 2 4 := fun t => c210 h h4 _x2 t _x9 h3 _x18
  have h8 : p true 3 5 := Classical.byContradiction (fun t => c17 h h5 t)
  have h9 : p true 0 5 := Classical.byContradiction (fun t => c5 h h6 t)
  have h10 : p false 5 6 := Classical.byContradiction (fun t => c1768 h _x4 h7 _x16 _x20 h6 _x14 h5 t)
  have h11 : ¬ p true 1 4 := fun t => c12548 h h8 h0 _x15 t _x33 h1 _x2 _x10 h2 _x28 h3
  have h12 : ¬ p true 0 1 := fun t => c31 h h1 t _x28 h0 h8 _x37
  have h13 : ¬ p true 1 5 := fun t => c141 h h9 h1 _x37 _x33 _x28 t
  have h14 : ¬ p true 3 6 := fun t => c729 h h9 h1 h2 t _x33 h0
  have h15 : ¬ p false 0 3 := fun t => c344 h t _x2 _x15 h10 _x10 h3
  have h16 : p true 5 6 := Classical.byContradiction (fun t => c1395 h h12 _x29 h11 h13 _x27 _x36 h14 t)
  have h17 : p true 0 3 := Classical.byContradiction (fun t => c3 h h15 t)
  exact c677 h h1 h17 _x33 h0 h16 h2
theorem c12567 (_x18 : ¬ p false 3 6) (_x15 : p false 2 6) (_x9 : p false 1 4) (_x12 : ¬ p false 2 3) (_x4 : ¬ p false 0 4) (_x2 : p false 0 2) (_x10 : p false 1 5) (_x1 : p false 0 1) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x8 : p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p true 3 4 := Classical.byContradiction (fun t => c12556 h t _x12 _x4 _x2 _x10 _x1 _x20 _x7 _x8 _x6)
  have h1 : ¬ p false 2 5 := fun t => c12565 h t _x15 _x9 h0 _x12 _x4 _x2 _x10 _x1 _x20 _x8 _x6
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h h1 t)
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h5 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h7 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h8 : ¬ p true 0 5 := fun t => c729 h t h4 h5 h7 h3 h2
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h8)
  have h10 : ¬ p false 2 4 := fun t => c492 h _x6 h9 _x10 _x9 t _x15
  have h11 : ¬ p false 4 5 := fun t => c11603 h _x15 _x20 _x18 _x12 _x9 h1 _x1 _x2 _x7 t h10 h9
  have h12 : p true 4 5 := Classical.byContradiction (fun t => c19 h h11 t)
  have h13 : ¬ p true 1 6 := fun t => c771 h t h6 h2 h12 h0 h7
  have h14 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h13)
  have h15 : ¬ p false 3 5 := fun t => c338 h h9 _x2 _x15 h14 _x8 t
  have h16 : p true 3 5 := Classical.byContradiction (fun t => c17 h h15 t)
  have h17 : p false 0 3 := Classical.byContradiction (fun t => c1618 h t _x12 h15 _x18 _x4 h10 h11 _x20)
  have h18 : ¬ p true 5 6 := fun t => c2332 h h0 h16 t h5 h12 h7
  have h19 : ¬ p false 5 6 := fun t => c344 h h17 _x2 _x15 t _x10 _x8
  exact c21 h h19 h18
theorem c12568 (_x15 : p false 2 6) (_x4 : ¬ p false 0 4) (_x2 : p false 0 2) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c12373 h t _x20 _x7 _x29 _x27)
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c12529 h t _x20 _x7 _x29 _x27)
  have h3 : ¬ p false 2 3 := fun t => c12545 h t _x4 _x2 _x20 _x7 _x29 _x27
  have h4 : p false 1 4 := Classical.byContradiction (fun t => c12564 h t h3 _x4 _x2 h2 h1 _x20 _x7 h0 _x27)
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h6 : p true 3 4 := Classical.byContradiction (fun t => c12556 h t h3 _x4 _x2 h2 h1 _x20 _x7 h0 h5)
  have h7 : p true 2 3 := Classical.byContradiction (fun t => c12 h h3 t)
  have h8 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h9 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h10 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h11 : ¬ p false 3 4 := fun t => c12554 h _x15 t h3 _x4 _x2 h2 h1 _x20 _x7 h0 h5
  have h12 : ¬ p false 2 5 := fun t => c12565 h t _x15 h4 h6 h3 _x4 _x2 h2 h1 _x20 h0 h5
  have h13 : p false 3 6 := Classical.byContradiction (fun t => c12567 h t _x15 h4 h3 _x4 _x2 h2 h1 _x20 _x7 h0 h5)
  have h14 : ¬ p false 3 5 := fun t => c292 h _x2 h1 h2 t h13 _x15
  have h15 : ¬ p false 0 5 := fun t => c342 h t _x2 _x15 h13 h0 h2
  have h16 : p true 2 6 := Classical.byContradiction (fun t => c12566 h h13 t h12 h11 _x15 h4 h6 h7 _x4 _x2 h2 h1 _x20 h10 _x29 _x27)
  have h17 : p true 3 5 := Classical.byContradiction (fun t => c17 h h14 t)
  have h18 : p true 0 5 := Classical.byContradiction (fun t => c5 h h15 t)
  exact c727 h h18 h8 h9 h16 h7 h17
theorem c12569 (_x17 : p false 3 5) (_x39 : p true 3 6) (_x14 : p false 2 5) (_x9 : p false 1 4) (_x37 : p true 3 4) (_x33 : p true 2 3) (_x25 : p true 0 4) (_x2 : p false 0 2) (_x1 : p false 0 1) (_x41 : p true 4 6) (_x28 : p true 1 2) (_x8 : p false 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : ¬ p true 0 1 := fun t => c145 h _x25 t _x28 _x33 _x39 _x41
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h2 : ¬ p false 1 6 := fun t => c334 h h1 _x2 _x14 _x17 _x8 t
  have h3 : p true 1 6 := Classical.byContradiction (fun t => c11 h h2 t)
  have h4 : ¬ p true 0 2 := fun t => c199 h _x25 t _x28 h3 _x39 _x37
  have h5 : ¬ p true 0 3 := fun t => c237 h _x25 t _x33 _x28 h3 _x41
  have h6 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h5)
  have h7 : ¬ p false 4 5 := fun t => c104 h h6 _x2 _x14 t _x9 _x8
  have h8 : ¬ p false 2 4 := fun t => c48 h h6 _x1 _x9 t _x14 _x17
  have h9 : p true 4 5 := Classical.byContradiction (fun t => c19 h h7 t)
  have h10 : p true 2 4 := Classical.byContradiction (fun t => c13 h h8 t)
  have h11 : ¬ p true 3 5 := fun t => c759 h h3 _x28 h10 h9 t _x39
  exact c12561 h h9 h11 h4 h3 h5 h0 _x39 _x37 _x33 _x41 _x28 _x27
theorem c12570 (_x19 : p false 4 5) (_x14 : p false 2 5) (_x9 : p false 1 4) (_x33 : p true 2 3) (_x25 : p true 0 4) (_x2 : p false 0 2) (_x41 : p true 4 6) (_x28 : p true 1 2) (_x8 : p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p false 0 3 := fun t => c104 h t _x2 _x14 _x19 _x9 _x8
  have h1 : ¬ p false 1 6 := fun t => c454 h _x6 _x2 _x14 _x19 _x9 t
  have h2 : p true 0 3 := Classical.byContradiction (fun t => c3 h h0 t)
  have h3 : p true 1 6 := Classical.byContradiction (fun t => c11 h h1 t)
  exact c237 h _x25 h2 _x33 _x28 h3 _x41
theorem c12571 (_x14 : p false 2 5) (_x36 : p true 2 6) (_x9 : p false 1 4) (_x37 : p true 3 4) (_x12 : ¬ p false 2 3) (_x4 : ¬ p false 0 4) (_x2 : p false 0 2) (_x10 : p false 1 5) (_x1 : p false 0 1) (_x20 : ¬ p false 4 6) (_x28 : p true 1 2) (_x8 : p false 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h4 : ¬ p false 3 6 := fun t => c330 h h3 _x2 _x14 _x10 _x8 t
  have h5 : p true 3 6 := Classical.byContradiction (fun t => c18 h h4 t)
  have h6 : ¬ p false 3 5 := fun t => c12569 h t h5 _x14 _x9 _x37 h0 h1 _x2 _x1 h2 _x28 _x8 _x27
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c17 h h6 t)
  have h8 : ¬ p true 0 5 := fun t => c727 h t h1 h2 _x36 h0 h7
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h8)
  have h10 : ¬ p false 4 5 := fun t => c12570 h t _x14 _x9 h0 h1 _x2 h2 _x28 _x8 h3
  have h11 : p true 4 5 := Classical.byContradiction (fun t => c19 h h10 t)
  have h12 : ¬ p true 1 6 := fun t => c747 h t _x28 h0 h7 h11 h2
  have h13 : ¬ p true 5 6 := fun t => c2332 h _x37 h7 t h2 h11 h5
  have h14 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h12)
  have h15 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h13)
  have h16 : ¬ p false 2 4 := fun t => c496 h h3 h9 _x14 t _x9 h14
  have h17 : ¬ p false 0 3 := fun t => c336 h t _x2 _x14 h15 h14 _x8
  exact c1618 h h17 _x12 h6 h4 _x4 h16 h10 _x20
theorem c12572 (_x18 : p false 3 6) (_x17 : p false 3 5) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) (_x9 : p false 1 4) (_x37 : p true 3 4) (_x12 : ¬ p false 2 3) (_x4 : ¬ p false 0 4) (_x10 : p false 1 5) (_x1 : p false 0 1) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x6 : p false 0 6) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h3 : ¬ p false 4 5 := fun t => c518 h _x6 _x1 _x9 t _x17 _x18
  have h4 : ¬ p false 0 5 := fun t => c12006 h _x12 _x10 t _x15 _x18 _x20 _x4 _x1 _x14 _x7 _x17 _x6
  have h5 : p false 3 4 := Classical.byContradiction (fun t => c1463 h _x7 _x12 _x14 _x15 _x4 t h3 _x20)
  have h6 : p true 0 5 := Classical.byContradiction (fun t => c5 h h4 t)
  have h7 : ¬ p false 5 6 := fun t => c514 h _x6 _x1 _x9 h5 _x17 t
  have h8 : ¬ p true 5 6 := fun t => c717 h h6 h2 _x37 h1 h0 t
  exact c21 h h7 h8
theorem c12573 (_x4 : ¬ p false 0 4) (_x2 : p false 0 2) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c12529 h t _x20 _x7 _x29 _x27)
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c12373 h t _x20 _x7 _x29 _x27)
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h6 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h7 : ¬ p false 2 3 := fun t => c12545 h t _x4 _x2 _x20 _x7 _x29 _x27
  have h8 : p true 2 3 := Classical.byContradiction (fun t => c12 h h7 t)
  have h9 : p true 3 4 := Classical.byContradiction (fun t => c12556 h t h7 _x4 _x2 h0 h1 _x20 _x7 h4 h5)
  have h10 : p false 1 4 := Classical.byContradiction (fun t => c12564 h t h7 _x4 _x2 h0 h1 _x20 _x7 h4 _x27)
  have h11 : ¬ p false 2 6 := fun t => c12568 h t _x4 _x2 _x20 _x7 _x29 _x27
  have h12 : p true 2 6 := Classical.byContradiction (fun t => c15 h h11 t)
  have h13 : ¬ p false 2 5 := fun t => c12571 h t h12 h10 h9 h7 _x4 _x2 h0 h1 _x20 h3 h4 _x27
  have h14 : p true 2 5 := Classical.byContradiction (fun t => c14 h h13 t)
  have h15 : ¬ p true 3 5 := fun t => c12544 h t h13 h11 h6 _x2 h1 _x20
  have h16 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h15)
  have h17 : ¬ p false 3 6 := fun t => c12572 h t h16 h13 h11 h10 h9 h7 _x4 h0 h1 _x20 _x7 h5
  have h18 : p true 3 6 := Classical.byContradiction (fun t => c18 h h17 t)
  have h19 : ¬ p false 0 3 := fun t => c5002 h h17 _x20 h13 h11 t _x2 h1
  have h20 : ¬ p true 0 1 := fun t => c145 h h6 t h3 h8 h18 h2
  have h21 : ¬ p true 0 5 := fun t => c729 h t h6 h2 h18 h8 h14
  have h22 : p true 0 3 := Classical.byContradiction (fun t => c3 h h19 t)
  have h23 : ¬ p true 1 6 := fun t => c237 h h6 h22 h8 h3 t h2
  have h24 : ¬ p true 5 6 := fun t => c677 h h6 h22 h8 h14 t h2
  have h25 : ¬ p true 1 4 := fun t => c249 h h6 h22 h18 h12 h3 t
  have h26 : ¬ p true 4 5 := fun t => c701 h h6 h22 h18 h12 h14 t
  exact c1343 h h20 _x29 h25 h23 h21 h15 h26 h24
theorem c12574 (_x14 : p false 2 5) (_x9 : ¬ p false 1 4) (_x12 : p false 2 3) (_x4 : p false 0 4) (_x2 : p false 0 2) (_x10 : p false 1 5) (_x1 : p false 0 1) (_x41 : p true 4 6) (_x8 : p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p false 4 5 := fun t => c84 h _x4 _x2 _x12 _x8 _x10 t
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c19 h h0 t)
  have h2 : ¬ p false 5 6 := fun t => c322 h _x6 _x2 _x12 _x8 _x10 t
  have h3 : p true 5 6 := Classical.byContradiction (fun t => c21 h h2 t)
  have h4 : ¬ p false 3 4 := fun t => c58 h _x4 _x1 _x10 _x14 _x12 t
  have h5 : ¬ p false 3 6 := fun t => c330 h _x6 _x2 _x14 _x10 _x8 t
  have h6 : p true 3 4 := Classical.byContradiction (fun t => c16 h h4 t)
  have h7 : p true 3 6 := Classical.byContradiction (fun t => c18 h h5 t)
  have h8 : ¬ p true 3 5 := fun t => c2332 h h6 t h3 _x41 h1 h7
  have h9 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h8)
  have h10 : ¬ p false 1 6 := fun t => c326 h _x6 _x2 _x12 h9 _x10 t
  have h11 : ¬ p false 2 6 := fun t => c290 h _x6 _x1 _x10 h9 _x12 t
  have h12 : ¬ p false 2 4 := fun t => c62 h _x4 _x1 _x10 h9 _x12 t
  exact c2077 h _x2 h11 h10 _x9 h12 _x12 h5 _x6 _x10 h4 _x8 _x4
theorem c12575 (_x15 : p false 2 6) (_x37 : ¬ p true 3 4) (_x35 : p true 2 5) (_x30 : p true 1 4) (_x40 : p true 4 5) (_x42 : p true 5 6) (_x12 : p false 2 3) (_x4 : p false 0 4) (_x10 : p false 1 5) (_x1 : p false 0 1) (_x41 : p true 4 6) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : ¬ p false 3 5 := fun t => c290 h _x6 _x1 _x10 t _x12 _x15
  have h3 : ¬ p false 0 5 := fun t => c372 h _x6 t _x10 h1 _x12 _x15
  have h4 : ¬ p false 1 6 := fun t => c178 h _x4 _x1 t _x15 _x12 h0
  have h5 : ¬ p false 2 4 := fun t => c158 h _x6 _x1 h1 h0 t _x15
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h h2 t)
  have h7 : p true 0 5 := Classical.byContradiction (fun t => c5 h h3 t)
  have h8 : p true 1 6 := Classical.byContradiction (fun t => c11 h h4 t)
  have h9 : p true 2 4 := Classical.byContradiction (fun t => c13 h h5 t)
  have h10 : ¬ p true 3 6 := fun t => c769 h _x30 _x28 _x35 h6 t _x41
  exact c4706 h h9 _x28 _x41 h8 _x42 h10 _x40 _x29 _x37 h7
theorem c12576 (_x38 : p true 3 5) (_x15 : ¬ p false 2 6) (_x37 : ¬ p true 3 4) (_x14 : ¬ p false 2 5) (_x30 : p true 1 4) (_x40 : p true 4 5) (_x42 : p true 5 6) (_x24 : p true 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) (_x20 : ¬ p false 4 6) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h2 : ¬ p true 0 4 := fun t => c12544 h _x38 _x14 _x15 t _x2 _x1 _x20
  have h3 : ¬ p true 2 3 := fun t => c749 h _x30 _x28 t _x38 _x42 h1
  have h4 : ¬ p true 0 1 := fun t => c525 h _x24 t _x30 h1 _x42 _x38
  have h5 : ¬ p true 0 2 := fun t => c77 h _x24 t _x28 _x30 _x40 _x38
  have h6 : ¬ p true 3 6 := fun t => c769 h _x30 _x28 h0 _x38 t h1
  exact c1005 h h4 h5 h2 _x27 _x29 h3 _x37 h6
theorem c12577 (_x25 : p true 0 4) (_x26 : ¬ p true 0 5) (_x32 : p true 1 6) (_x38 : ¬ p true 3 5) (_x36 : p true 2 6) (_x37 : ¬ p true 3 4) (_x35 : p true 2 5) (_x30 : p true 1 4) (_x40 : p true 4 5) (_x42 : p true 5 6) (_x24 : p true 0 3) (_x41 : p true 4 6) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) : False := by
  have h0 : ¬ p true 0 1 := fun t => c393 h _x25 t _x28 _x36 _x42 _x40
  have h1 : ¬ p true 2 3 := fun t => c677 h _x25 _x24 t _x35 _x42 _x41
  have h2 : ¬ p true 0 2 := fun t => c441 h _x25 t _x28 _x32 _x42 _x40
  exact c3439 h _x26 h2 h0 _x30 h1 _x29 _x37 _x38 _x42 _x35 _x28
theorem c12578 (_x39 : ¬ p true 3 6) (_x34 : p true 2 4) (_x32 : p true 1 6) (_x38 : ¬ p true 3 5) (_x36 : p true 2 6) (_x37 : ¬ p true 3 4) (_x35 : p true 2 5) (_x30 : p true 1 4) (_x40 : p true 4 5) (_x42 : p true 5 6) (_x24 : p true 0 3) (_x41 : p true 4 6) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : ¬ p true 0 5 := fun t => c4706 h _x34 _x28 _x41 _x32 _x42 _x39 _x40 _x29 _x37 t
  have h1 : ¬ p true 0 4 := fun t => c12577 h t h0 _x32 _x38 _x36 _x37 _x35 _x30 _x40 _x42 _x24 _x41 _x28 _x29
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c993 h t h1 h0 _x27 _x29 _x37 _x38 _x39)
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c988 h t h1 h0 _x27 _x29 _x37 _x38 _x39)
  exact c401 h h3 h2 _x30 _x40 _x42 _x36
theorem c12579 (_x34 : p true 2 4) (_x32 : p true 1 6) (_x27 : ¬ p true 0 6) (_x38 : ¬ p true 3 5) (_x36 : p true 2 6) (_x37 : ¬ p true 3 4) (_x35 : p true 2 5) (_x30 : p true 1 4) (_x40 : p true 4 5) (_x42 : p true 5 6) (_x24 : p true 0 3) (_x41 : p true 4 6) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) : False := by
  have h0 : p true 3 6 := Classical.byContradiction (fun t => c12578 h t _x34 _x32 _x38 _x36 _x37 _x35 _x30 _x40 _x42 _x24 _x41 _x28 _x29 _x27)
  have h1 : ¬ p true 2 3 := fun t => c753 h _x30 _x28 t h0 _x42 _x40
  have h2 : ¬ p true 0 2 := fun t => c653 h _x24 t _x35 _x40 _x41 h0
  have h3 : ¬ p true 0 1 := fun t => c521 h _x24 t _x30 _x40 _x42 h0
  have h4 : ¬ p true 0 5 := fun t => c703 h t _x24 h0 _x41 _x34 _x35
  exact c1001 h h3 h2 h4 _x27 _x29 h1 _x37 _x38
theorem c12580 (_x37 : ¬ p true 3 4) (_x9 : ¬ p false 1 4) (_x12 : p false 2 3) (_x4 : p false 0 4) (_x2 : p false 0 2) (_x10 : p false 1 5) (_x1 : p false 0 1) (_x20 : ¬ p false 4 6) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h3 : ¬ p false 2 5 := fun t => c12574 h t _x9 _x12 _x4 _x2 _x10 _x1 h2 h1 h0
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c14 h h3 t)
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h6 : ¬ p false 4 5 := fun t => c84 h _x4 _x2 _x12 h1 _x10 t
  have h7 : p true 4 5 := Classical.byContradiction (fun t => c19 h h6 t)
  have h8 : ¬ p false 5 6 := fun t => c322 h h0 _x2 _x12 h1 _x10 t
  have h9 : p true 5 6 := Classical.byContradiction (fun t => c21 h h8 t)
  have h10 : ¬ p false 0 3 := fun t => c4881 h _x4 t _x1 _x2
  have h11 : p true 0 3 := Classical.byContradiction (fun t => c3 h h10 t)
  have h12 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h13 : ¬ p false 2 6 := fun t => c12575 h t _x37 h4 h5 h7 h9 _x12 _x4 _x10 _x1 h2 _x28 _x29 h0
  have h14 : p true 2 6 := Classical.byContradiction (fun t => c15 h h13 t)
  have h15 : ¬ p true 3 5 := fun t => c12576 h t h13 _x37 h3 h5 h7 h9 h11 _x2 _x1 _x20 _x28 _x29 _x27
  have h16 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h15)
  have h17 : ¬ p false 1 6 := fun t => c598 h h0 _x4 h12 h16 _x10 t
  have h18 : ¬ p false 2 4 := fun t => c62 h _x4 _x1 _x10 h16 _x12 t
  have h19 : p true 1 6 := Classical.byContradiction (fun t => c11 h h17 t)
  have h20 : p true 2 4 := Classical.byContradiction (fun t => c13 h h18 t)
  exact c12579 h h20 h19 _x27 h15 h14 _x37 h4 h5 h7 h9 h11 h2 _x28 _x29
theorem c12581 (_x9 : ¬ p false 1 4) (_x12 : p false 2 3) (_x4 : p false 0 4) (_x2 : p false 0 2) (_x10 : p false 1 5) (_x1 : p false 0 1) (_x20 : ¬ p false 4 6) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : ¬ p false 4 5 := fun t => c84 h _x4 _x2 _x12 h0 _x10 t
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c19 h h1 t)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h4 : ¬ p false 5 6 := fun t => c322 h h3 _x2 _x12 h0 _x10 t
  have h5 : p true 5 6 := Classical.byContradiction (fun t => c21 h h4 t)
  have h6 : ¬ p false 0 3 := fun t => c4881 h _x4 t _x1 _x2
  have h7 : p true 0 3 := Classical.byContradiction (fun t => c3 h h6 t)
  have h8 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h9 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h10 : ¬ p false 2 5 := fun t => c12574 h t _x9 _x12 _x4 _x2 _x10 _x1 h8 h0 h3
  have h11 : p true 2 5 := Classical.byContradiction (fun t => c14 h h10 t)
  have h12 : p true 3 4 := Classical.byContradiction (fun t => c12580 h t _x9 _x12 _x4 _x2 _x10 _x1 _x20 _x28 _x29 _x27)
  have h13 : ¬ p true 0 2 := fun t => c657 h h7 t h11 h5 h8 h12
  have h14 : ¬ p true 0 1 := fun t => c33 h h7 t _x28 h11 h2 h12
  have h15 : ¬ p true 0 5 := fun t => c123 h t h7 h12 h9 _x28 h11
  have h16 : ¬ p true 3 6 := fun t => c775 h h9 _x28 h11 h5 t h12
  have h17 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h15)
  have h18 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h16)
  have h19 : ¬ p false 2 6 := fun t => c372 h h3 h17 _x10 h0 _x12 t
  have h20 : ¬ p false 1 6 := fun t => c328 h h17 _x2 _x12 h18 t _x10
  have h21 : p true 2 6 := Classical.byContradiction (fun t => c15 h h19 t)
  have h22 : p true 1 6 := Classical.byContradiction (fun t => c11 h h20 t)
  have h23 : ¬ p true 3 5 := fun t => c787 h h9 _x28 h21 h5 t h12
  have h24 : ¬ p true 2 3 := fun t => c835 h h22 h9 h12 t h11 h5
  exact c3587 h _x27 h13 h14 h24 h22 h16 h9 _x29 h23 h21 h11
theorem c12582 (_x14 : p false 2 5) (_x38 : p true 3 5) (_x12 : p false 2 3) (_x4 : p false 0 4) (_x2 : p false 0 2) (_x10 : p false 1 5) (_x1 : p false 0 1) (_x41 : p true 4 6) (_x8 : p false 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : ¬ p false 4 5 := fun t => c84 h _x4 _x2 _x12 _x8 _x10 t
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c19 h h0 t)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h3 : ¬ p false 5 6 := fun t => c322 h h2 _x2 _x12 _x8 _x10 t
  have h4 : p true 5 6 := Classical.byContradiction (fun t => c21 h h3 t)
  have h5 : ¬ p false 3 4 := fun t => c58 h _x4 _x1 _x10 _x14 _x12 t
  have h6 : ¬ p false 3 6 := fun t => c330 h h2 _x2 _x14 _x10 _x8 t
  have h7 : p true 3 4 := Classical.byContradiction (fun t => c16 h h5 t)
  have h8 : p true 3 6 := Classical.byContradiction (fun t => c18 h h6 t)
  exact c2314 h _x27 h7 _x38 h8 h1 _x41 h4
end A5.SevenCert
