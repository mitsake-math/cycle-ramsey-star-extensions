import A5Seven064
namespace A5.SevenCert
variable {p : Coloring} (h : Bad p)
include h
theorem c14225 (_x24 : p true 0 3) (_x20 : p false 4 6) (_x13 : ¬ p false 2 4) (_x4 : p false 0 4) (_x5 : ¬ p false 0 5) (_x25 : p true 0 4) (_x42 : p true 5 6) (_x10 : p false 1 5) (_x15 : ¬ p false 2 6) (_x27 : p true 0 6) (_x16 : p false 3 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h3 : ¬ p true 3 5 := fun t => c697 h _x25 _x24 t _x42 h2 h0
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h3)
  have h5 : ¬ p true 0 1 := fun t => c14224 h t _x24 _x20 _x13 _x4 _x5 _x25 _x42 _x10 _x15 _x27 _x16 _x8 _x7
  have h6 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h5)
  have h7 : ¬ p false 3 6 := fun t => c528 h _x4 h6 _x10 h4 t _x20
  have h8 : p true 3 6 := Classical.byContradiction (fun t => c18 h h7 t)
  have h9 : ¬ p true 2 3 := fun t => c709 h h1 _x25 h0 t h8 _x42
  have h10 : ¬ p true 2 5 := fun t => c705 h _x25 _x24 h8 _x42 t h0
  have h11 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h9)
  have h12 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h10)
  exact c58 h _x4 h6 _x10 h12 h11 _x16
theorem c14226 (_x20 : p false 4 6) (_x13 : ¬ p false 2 4) (_x4 : p false 0 4) (_x5 : ¬ p false 0 5) (_x25 : p true 0 4) (_x42 : p true 5 6) (_x10 : p false 1 5) (_x15 : ¬ p false 2 6) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h3 : ¬ p true 1 6 := fun t => c477 h h1 _x25 h2 h0 t _x42
  have h4 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h3)
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h6 : ¬ p true 1 4 := fun t => c469 h h1 _x25 t h0 h5 _x42
  have h7 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h8 : ¬ p true 0 3 := fun t => c14225 h t _x20 _x13 _x4 _x5 _x25 _x42 _x10 _x15 _x27 h7 _x8 _x7
  have h9 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h8)
  have h10 : ¬ p false 3 5 := fun t => c572 h _x4 h9 t _x10 h4 _x20
  have h11 : p true 3 5 := Classical.byContradiction (fun t => c17 h h10 t)
  have h12 : ¬ p true 2 3 := fun t => c707 h _x27 _x25 h2 t h11 _x42
  have h13 : ¬ p true 3 6 := fun t => c713 h h1 _x25 h2 h5 t h11
  have h14 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h13)
  have h15 : ¬ p true 4 5 := fun t => c9995 h h0 h3 h8 _x37 h5 h12 h6 _x27 _x42 _x25 h2 h13 t
  have h16 : ¬ p false 4 5 := fun t => c580 h _x4 h9 h14 h4 _x10 t
  exact c19 h h16 h15
theorem c14227 (_x24 : p true 0 3) (_x22 : ¬ p true 0 1) (_x41 : p true 4 6) (_x31 : ¬ p true 1 5) (_x32 : ¬ p true 1 6) (_x34 : p true 2 4) (_x4 : p false 0 4) (_x30 : ¬ p true 1 4) (_x26 : p true 0 5) (_x25 : p true 0 4) (_x42 : p true 5 6) (_x10 : p false 1 5) (_x36 : p true 2 6) (_x37 : ¬ p true 3 4) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h2 : ¬ p true 3 5 := fun t => c697 h _x25 _x24 t _x42 _x36 _x34
  have h3 : ¬ p true 2 3 := fun t => c673 h _x26 _x24 t _x34 _x41 _x42
  have h4 : p true 3 6 := Classical.byContradiction (fun t => c1242 h _x22 _x30 _x31 _x32 h3 _x37 h2 t)
  have h5 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h3)
  have h6 : ¬ p true 2 5 := fun t => c705 h _x25 _x24 h4 _x42 t _x34
  have h7 : ¬ p false 2 5 := fun t => c58 h _x4 h0 _x10 t h5 h1
  exact c14 h h7 h6
theorem c14228 (_x4 : p false 0 4) (_x5 : ¬ p false 0 5) (_x21 : ¬ p false 5 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c14206 h t _x21 _x37 _x29 _x7)
  have h1 : ¬ p false 2 6 := fun t => c13889 h t _x37 _x29 _x7
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h h1 t)
  have h3 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h6 : ¬ p true 1 4 := fun t => c469 h h5 h0 t h4 h2 h3
  have h7 : p false 1 5 := Classical.byContradiction (fun t => c14110 h t _x37 _x29 _x7)
  have h8 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h9 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h10 : ¬ p false 2 4 := fun t => c14222 h t _x4 _x5 _x21 _x37 _x29 _x7
  have h11 : p true 2 4 := Classical.byContradiction (fun t => c13 h h10 t)
  have h12 : ¬ p true 1 6 := fun t => c477 h h5 h0 h11 h4 t h3
  have h13 : ¬ p true 1 5 := fun t => c475 h h8 h0 h11 h4 t h3
  have h14 : ¬ p false 4 6 := fun t => c14226 h t h10 _x4 _x5 h0 h3 h7 h1 h8 _x37 h9 _x7
  have h15 : p true 4 6 := Classical.byContradiction (fun t => c20 h h14 t)
  have h16 : ¬ p true 0 1 := fun t => c385 h h5 t h4 h11 h15 h3
  have h17 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h16)
  have h18 : ¬ p true 0 3 := fun t => c14227 h t h16 h15 h13 h12 h11 _x4 h6 h5 h0 h3 h7 h2 _x37
  have h19 : p true 2 3 := Classical.byContradiction (fun t => c14161 h t h18 h17 h14 h5 _x4 _x21 h7 h2 h8 _x37 h9 _x7)
  have h20 : ¬ p true 3 5 := fun t => c727 h h5 h0 h15 h2 h19 t
  have h21 : ¬ p true 3 6 := fun t => c709 h h5 h0 h11 h19 t h3
  exact c1243 h h16 h6 h13 h12 h18 _x37 h20 h21
theorem c14229 (_x33 : ¬ p true 2 3) (_x39 : ¬ p true 3 6) (_x41 : ¬ p true 4 6) (_x38 : ¬ p true 3 5) (_x40 : ¬ p true 4 5) (_x20 : p false 4 6) (_x13 : p false 2 4) (_x30 : ¬ p true 1 4) (_x26 : p true 0 5) (_x25 : p true 0 4) (_x42 : p true 5 6) (_x10 : p false 1 5) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h1 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c1637 h _x29 _x33 _x38 _x39 _x30 t _x40 _x41)
  have h3 : ¬ p false 1 6 := fun t => c854 h t _x10 h0 h1 _x13 _x20
  have h4 : ¬ p true 1 6 := fun t => c477 h _x26 _x25 h2 _x28 t _x42
  exact c11 h h3 h4
theorem c14230 (_x1 : ¬ p false 0 1) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x19 : p false 4 5) (_x20 : p false 4 6) (_x4 : ¬ p false 0 4) (_x5 : ¬ p false 0 5) (_x10 : p false 1 5) (_x15 : ¬ p false 2 6) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 0 3 := Classical.byContradiction (fun t => c934 h _x1 t _x4 _x5 _x7 _x12 _x14 _x15)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c919 h _x1 _x4 _x5 t _x7 _x12 _x14 _x15)
  exact c554 h h1 h0 _x8 _x10 _x19 _x20
theorem c14231 (_x14 : ¬ p false 2 5) (_x22 : p true 0 1) (_x24 : p true 0 3) (_x20 : p false 4 6) (_x13 : p false 2 4) (_x5 : ¬ p false 0 5) (_x21 : ¬ p false 5 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : ¬ p false 2 6 := fun t => c13889 h t _x37 _x29 _x7
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c15 h h2 t)
  have h4 : ¬ p true 3 5 := fun t => c273 h _x24 _x22 h1 h3 h0 t
  have h5 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h4)
  have h6 : p true 0 4 := Classical.byContradiction (fun t => c14206 h t _x21 _x37 _x29 _x7)
  have h7 : ¬ p true 4 5 := fun t => c393 h h6 _x22 h1 h3 h0 t
  have h8 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h7)
  have h9 : ¬ p false 0 4 := fun t => c14228 h t _x5 _x21 _x37 _x29 _x7
  have h10 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h11 : ¬ p true 1 4 := fun t => c469 h h10 h6 t h1 h3 h0
  have h12 : p false 1 5 := Classical.byContradiction (fun t => c14110 h t _x37 _x29 _x7)
  have h13 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h14 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h15 : ¬ p true 4 6 := fun t => c389 h h6 _x22 h1 h14 h0 t
  have h16 : ¬ p true 3 6 := fun t => c269 h _x24 _x22 h1 h14 h0 t
  have h17 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h16)
  have h18 : p true 2 3 := Classical.byContradiction (fun t => c14229 h t h16 h15 h4 h7 _x20 _x13 h11 h10 h6 h0 h12 _x29 h1)
  have h19 : ¬ p true 1 6 := fun t => c357 h h10 _x24 h18 h1 t h0
  have h20 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h19)
  have h21 : ¬ p false 2 3 := fun t => c854 h h20 h12 h5 t _x13 _x20
  have h22 : p false 0 1 := Classical.byContradiction (fun t => c14230 h t h21 _x14 h8 _x20 h9 _x5 h12 h2 h13 _x7)
  have h23 : p false 0 6 := Classical.byContradiction (fun t => c9134 h h17 _x5 t h22 h5 _x14 h2 h20 h12 h8 _x20)
  exact c506 h h23 h22 h13 h5 h8 _x20
theorem c14232 (_x1 : ¬ p false 0 1) (_x12 : p false 2 3) (_x11 : ¬ p false 1 6) (_x18 : ¬ p false 3 6) (_x14 : p false 2 5) (_x17 : p false 3 5) (_x13 : p false 2 4) (_x4 : ¬ p false 0 4) (_x9 : p false 1 4) (_x5 : ¬ p false 0 5) (_x21 : ¬ p false 5 6) (_x10 : p false 1 5) (_x15 : ¬ p false 2 6) : False := by
  have h0 : p false 0 3 := Classical.byContradiction (fun t => c8639 h _x21 _x11 _x14 _x15 t _x4 _x1 _x5 _x9 _x12 _x10)
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c1125 h _x1 t _x4 _x5 _x11 _x15 _x18 _x21)
  exact c92 h h0 h1 _x13 _x9 _x10 _x17
theorem c14233 (_x22 : p true 0 1) (_x24 : p true 0 3) (_x20 : p false 4 6) (_x13 : p false 2 4) (_x5 : ¬ p false 0 5) (_x21 : ¬ p false 5 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 0 4 := fun t => c14228 h t _x5 _x21 _x37 _x29 _x7
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c14206 h t _x21 _x37 _x29 _x7)
  have h2 : ¬ p false 2 6 := fun t => c13889 h t _x37 _x29 _x7
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c15 h h2 t)
  have h4 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h6 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h7 : ¬ p true 1 4 := fun t => c469 h h6 h1 t h5 h3 h4
  have h8 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h7)
  have h9 : p false 1 5 := Classical.byContradiction (fun t => c14110 h t _x37 _x29 _x7)
  have h10 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h11 : ¬ p true 4 5 := fun t => c393 h h1 _x22 h5 h3 h4 t
  have h12 : ¬ p true 3 5 := fun t => c273 h _x24 _x22 h5 h3 h4 t
  have h13 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h11)
  have h14 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h12)
  have h15 : p false 2 5 := Classical.byContradiction (fun t => c14231 h t _x22 _x24 _x20 _x13 _x5 _x21 _x37 _x29 _x7)
  have h16 : ¬ p false 3 6 := fun t => c822 h h9 h10 t _x20 _x13 h15
  have h17 : ¬ p false 1 6 := fun t => c810 h t h10 h14 h15 _x13 _x20
  have h18 : p true 3 6 := Classical.byContradiction (fun t => c18 h h16 t)
  have h19 : ¬ p true 2 3 := fun t => c265 h h6 _x22 h5 t h18 h4
  have h20 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h19)
  have h21 : p false 0 1 := Classical.byContradiction (fun t => c14232 h t h20 h17 h16 h15 h14 _x13 h0 h8 _x5 _x21 h9 h2)
  have h22 : ¬ p false 0 3 := fun t => c66 h t h21 h9 h13 _x13 h20
  have h23 : ¬ p false 0 2 := fun t => c44 h t h21 h10 h14 h13 _x13
  exact c1115 h h23 h22 h0 _x5 h17 h2 h16 _x21
theorem c14234 (_x38 : ¬ p true 3 5) (_x12 : p false 2 3) (_x35 : p true 2 5) (_x24 : p true 0 3) (_x20 : p false 4 6) (_x13 : p false 2 4) (_x30 : ¬ p true 1 4) (_x26 : p true 0 5) (_x25 : p true 0 4) (_x42 : p true 5 6) (_x10 : p false 1 5) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h1 : ¬ p false 1 6 := fun t => c854 h t _x10 h0 _x12 _x13 _x20
  have h2 : p true 1 6 := Classical.byContradiction (fun t => c11 h h1 t)
  have h3 : ¬ p true 4 6 := fun t => c487 h _x26 _x25 t h2 _x28 _x35
  have h4 : ¬ p true 2 3 := fun t => c357 h _x26 _x24 t _x28 h2 _x42
  have h5 : ¬ p true 3 6 := fun t => c367 h _x26 _x24 t h2 _x28 _x35
  have h6 : ¬ p true 2 4 := fun t => c477 h _x26 _x25 t _x28 h2 _x42
  have h7 : ¬ p true 4 5 := fun t => c485 h _x27 _x25 t _x35 _x28 h2
  exact c1637 h _x29 h4 _x38 h5 _x30 h6 h7 h3
theorem c14235 (_x12 : p false 2 3) (_x14 : ¬ p false 2 5) (_x22 : ¬ p true 0 1) (_x24 : p true 0 3) (_x20 : p false 4 6) (_x13 : p false 2 4) (_x4 : ¬ p false 0 4) (_x26 : p true 0 5) (_x25 : p true 0 4) (_x21 : ¬ p false 5 6) (_x10 : p false 1 5) (_x15 : ¬ p false 2 6) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h3 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h4 : ¬ p true 1 4 := fun t => c469 h _x26 _x25 t _x28 h2 h3
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h6 : ¬ p false 0 2 := fun t => c2437 h t h1 _x20 h5 _x13 _x12 _x14 _x15
  have h7 : ¬ p false 0 6 := fun t => c154 h t h1 h5 _x12 _x13 _x20
  have h8 : p true 0 2 := Classical.byContradiction (fun t => c2 h h6 t)
  have h9 : p true 3 5 := Classical.byContradiction (fun t => c14234 h t _x12 h0 _x24 _x20 _x13 h4 _x26 _x25 h3 _x10 _x27 _x29 _x28)
  have h10 : ¬ p true 2 4 := fun t => c697 h _x25 _x24 h9 h3 h2 t
  have h11 : ¬ p true 4 6 := fun t => c693 h _x25 _x24 h9 h0 h2 t
  have h12 : ¬ p true 1 5 := fun t => c363 h _x27 _x24 h9 t _x28 h2
  have h13 : ¬ p true 1 6 := fun t => c321 h _x24 h8 _x28 t h3 h9
  have h14 : p true 4 5 := Classical.byContradiction (fun t => c1292 h _x22 _x29 h12 h13 h10 _x37 t h11)
  have h15 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h13)
  have h16 : ¬ p true 3 6 := fun t => c661 h _x25 h8 h2 t h9 h14
  have h17 : ¬ p false 3 5 := fun t => c854 h h15 _x10 t _x12 _x13 _x20
  have h18 : ¬ p false 0 3 := fun t => c186 h t h1 h15 _x20 _x13 _x12
  have h19 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h16)
  have h20 : p false 4 5 := Classical.byContradiction (fun t => c1062 h h6 h18 _x4 h7 _x14 h17 t _x21)
  exact c858 h h15 _x10 h20 _x13 _x12 h19
theorem c14236 (_x14 : ¬ p false 2 5) (_x24 : p true 0 3) (_x20 : p false 4 6) (_x13 : p false 2 4) (_x5 : ¬ p false 0 5) (_x21 : ¬ p false 5 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p true 0 1 := fun t => c14233 h t _x24 _x20 _x13 _x5 _x21 _x37 _x29 _x7
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h0)
  have h2 : ¬ p false 0 4 := fun t => c14228 h t _x5 _x21 _x37 _x29 _x7
  have h3 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c14206 h t _x21 _x37 _x29 _x7)
  have h5 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h6 : p false 1 5 := Classical.byContradiction (fun t => c14110 h t _x37 _x29 _x7)
  have h7 : ¬ p false 2 6 := fun t => c13889 h t _x37 _x29 _x7
  have h8 : p true 2 6 := Classical.byContradiction (fun t => c15 h h7 t)
  have h9 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h10 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h11 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h12 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h13 : ¬ p false 2 3 := fun t => c14235 h t _x14 h0 _x24 _x20 _x13 h2 h3 h4 _x21 h6 h7 h9 _x37 _x29 h11
  have h14 : p true 2 3 := Classical.byContradiction (fun t => c12 h h13 t)
  have h15 : ¬ p true 4 5 := fun t => c681 h h4 _x24 h14 h8 h5 t
  have h16 : ¬ p true 1 5 := fun t => c355 h h9 _x24 h14 h11 t h5
  have h17 : ¬ p true 1 6 := fun t => c357 h h3 _x24 h14 h11 t h5
  have h18 : ¬ p true 4 6 := fun t => c677 h h4 _x24 h14 h12 h5 t
  have h19 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h15)
  have h20 : p true 2 4 := Classical.byContradiction (fun t => c1292 h h0 _x29 h16 h17 t _x37 h15 h18)
  have h21 : ¬ p true 3 5 := fun t => c697 h h4 _x24 t h5 h8 h20
  have h22 : ¬ p false 0 3 := fun t => c13825 h t h0 h14 h12 h19 h4 h20 h1 h3 h17 h9 _x37 h11
  have h23 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h21)
  have h24 : p false 0 6 := Classical.byContradiction (fun t => c914 h h22 h2 _x5 t _x7 h13 _x14 h7)
  exact c526 h h24 h1 h6 h23 h10 _x20
theorem c14237 (_x11 : ¬ p false 1 6) (_x3 : ¬ p false 0 3) (_x18 : ¬ p false 3 6) (_x22 : ¬ p true 0 1) (_x24 : p true 0 3) (_x13 : p false 2 4) (_x4 : ¬ p false 0 4) (_x5 : ¬ p false 0 5) (_x25 : p true 0 4) (_x21 : ¬ p false 5 6) (_x10 : p false 1 5) (_x15 : ¬ p false 2 6) (_x16 : p false 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h2 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h3 : ¬ p true 1 5 := fun t => c369 h h0 _x24 h2 h1 _x28 t
  have h4 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h5 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h6 : ¬ p true 1 4 := fun t => c469 h h0 _x25 t _x28 h1 h5
  have h7 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h8 : p false 0 2 := Classical.byContradiction (fun t => c1115 h t _x3 _x4 _x5 _x11 _x15 _x18 _x21)
  have h9 : ¬ p true 2 3 := fun t => c357 h h0 _x24 t _x28 h7 h5
  have h10 : ¬ p true 2 5 := fun t => c367 h h0 _x24 h2 h7 _x28 t
  have h11 : ¬ p true 2 4 := fun t => c477 h h0 _x25 t _x28 h7 h5
  have h12 : ¬ p false 3 5 := fun t => c64 h h8 h4 _x10 t _x16 _x13
  have h13 : p true 0 2 := Classical.byContradiction (fun t => c1211 h _x22 _x29 h6 h3 t h9 h11 h10)
  have h14 : p true 3 5 := Classical.byContradiction (fun t => c17 h h12 t)
  exact c321 h _x24 h13 _x28 h7 h5 h14
theorem c14238 (_x24 : p true 0 3) (_x20 : p false 4 6) (_x13 : p false 2 4) (_x5 : ¬ p false 0 5) (_x21 : ¬ p false 5 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 0 4 := fun t => c14228 h t _x5 _x21 _x37 _x29 _x7
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c14206 h t _x21 _x37 _x29 _x7)
  have h3 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h4 : p false 1 5 := Classical.byContradiction (fun t => c14110 h t _x37 _x29 _x7)
  have h5 : ¬ p false 2 6 := fun t => c13889 h t _x37 _x29 _x7
  have h6 : p true 2 6 := Classical.byContradiction (fun t => c15 h h5 t)
  have h7 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h8 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h9 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h10 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h11 : ¬ p true 0 1 := fun t => c14233 h t _x24 _x20 _x13 _x5 _x21 _x37 _x29 _x7
  have h12 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h11)
  have h13 : p false 2 5 := Classical.byContradiction (fun t => c14236 h t _x24 _x20 _x13 _x5 _x21 _x37 _x29 _x7)
  have h14 : ¬ p false 3 6 := fun t => c822 h h4 h9 t _x20 _x13 h13
  have h15 : ¬ p false 0 3 := fun t => c60 h t h12 h4 h13 _x13 h8
  have h16 : p true 3 6 := Classical.byContradiction (fun t => c18 h h14 t)
  have h17 : ¬ p true 1 5 := fun t => c369 h h1 _x24 h16 h6 h10 t
  have h18 : p false 1 6 := Classical.byContradiction (fun t => c14237 h t h15 h14 h11 _x24 _x13 h0 _x5 h2 _x21 h4 h5 h8 _x29 h10)
  have h19 : ¬ p false 3 5 := fun t => c810 h h18 h9 t h13 _x13 _x20
  have h20 : ¬ p false 2 3 := fun t => c850 h h18 h4 h13 t h8 _x20
  have h21 : p true 3 5 := Classical.byContradiction (fun t => c17 h h19 t)
  have h22 : p true 2 3 := Classical.byContradiction (fun t => c12 h h20 t)
  have h23 : ¬ p true 2 4 := fun t => c697 h h2 _x24 h21 h3 h6 t
  have h24 : ¬ p true 1 6 := fun t => c381 h h7 h1 h21 h22 h10 t
  have h25 : ¬ p true 4 5 := fun t => c681 h h2 _x24 h22 h6 h3 t
  have h26 : ¬ p true 4 6 := fun t => c727 h h1 h2 t h6 h22 h21
  exact c1292 h h11 _x29 h17 h24 h23 _x37 h25 h26
theorem c14239 (_x12 : p false 2 3) (_x11 : p false 1 6) (_x19 : p false 4 5) (_x22 : p true 0 1) (_x35 : p true 2 5) (_x20 : p false 4 6) (_x13 : p false 2 4) (_x10 : p false 1 5) (_x27 : p true 0 6) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p false 3 6 := fun t => c858 h _x11 _x10 _x19 _x13 _x12 t
  have h1 : ¬ p false 3 5 := fun t => c854 h _x11 _x10 t _x12 _x13 _x20
  have h2 : p true 3 6 := Classical.byContradiction (fun t => c18 h h0 t)
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h h1 t)
  exact c267 h _x27 _x22 _x28 _x35 h3 h2
theorem c14240 (_x22 : p true 0 1) (_x14 : ¬ p false 2 5) (_x20 : p false 4 6) (_x13 : p false 2 4) (_x5 : ¬ p false 0 5) (_x21 : ¬ p false 5 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : ¬ p true 0 3 := fun t => c14238 h t _x20 _x13 _x5 _x21 _x37 _x29 _x7
  have h2 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h1)
  have h3 : ¬ p false 0 4 := fun t => c14228 h t _x5 _x21 _x37 _x29 _x7
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c14206 h t _x21 _x37 _x29 _x7)
  have h5 : ¬ p false 2 6 := fun t => c13889 h t _x37 _x29 _x7
  have h6 : p true 2 6 := Classical.byContradiction (fun t => c15 h h5 t)
  have h7 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h8 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h9 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h10 : ¬ p true 1 4 := fun t => c469 h h9 h4 t h8 h6 h7
  have h11 : p false 1 5 := Classical.byContradiction (fun t => c14110 h t _x37 _x29 _x7)
  have h12 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h13 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h14 : ¬ p true 4 5 := fun t => c393 h h4 _x22 h8 h6 h7 t
  have h15 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h14)
  have h16 : ¬ p false 0 6 := fun t => c554 h t h2 h13 h11 h15 _x20
  have h17 : ¬ p false 0 2 := fun t => c96 h h2 t _x13 h15 h11 h13
  have h18 : p true 0 2 := Classical.byContradiction (fun t => c2 h h17 t)
  have h19 : ¬ p true 1 6 := fun t => c14214 h t h18 h14 _x22 h0 h1 h10 h9 h4 h7 h12 _x29 h8
  have h20 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h19)
  have h21 : ¬ p false 2 3 := fun t => c14239 h t h20 h15 _x22 h0 _x20 _x13 h11 h12 h8
  have h22 : p true 2 3 := Classical.byContradiction (fun t => c12 h h21 t)
  have h23 : p false 0 1 := Classical.byContradiction (fun t => c919 h t h3 _x5 h16 _x7 h21 _x14 h5)
  have h24 : ¬ p true 3 6 := fun t => c265 h h9 _x22 h8 h22 t h7
  have h25 : ¬ p false 3 6 := fun t => c532 h h2 h23 h11 h15 _x20 t
  exact c18 h h25 h24
theorem c14241 (_x12 : p false 2 3) (_x1 : p false 0 1) (_x14 : ¬ p false 2 5) (_x3 : p false 0 3) (_x20 : p false 4 6) (_x13 : p false 2 4) (_x25 : p true 0 4) (_x42 : p true 5 6) (_x10 : p false 1 5) (_x15 : ¬ p false 2 6) (_x8 : p false 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p false 0 2 := fun t => c2437 h t _x1 _x20 _x8 _x13 _x12 _x14 _x15
  have h1 : ¬ p false 4 5 := fun t => c66 h _x3 _x1 _x10 t _x13 _x12
  have h2 : ¬ p false 1 6 := fun t => c186 h _x3 _x1 t _x20 _x13 _x12
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c2 h h0 t)
  have h4 : p true 4 5 := Classical.byContradiction (fun t => c19 h h1 t)
  have h5 : p true 1 6 := Classical.byContradiction (fun t => c11 h h2 t)
  exact c441 h _x25 h3 _x28 h5 _x42 h4
theorem c14242 (_x11 : ¬ p false 1 6) (_x12 : ¬ p false 2 3) (_x1 : p false 0 1) (_x14 : ¬ p false 2 5) (_x3 : p false 0 3) (_x20 : p false 4 6) (_x13 : p false 2 4) (_x25 : p true 0 4) (_x21 : ¬ p false 5 6) (_x10 : p false 1 5) (_x27 : p true 0 6) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h3 : ¬ p true 4 5 := fun t => c485 h _x27 _x25 t h0 h1 h2
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h3)
  have h5 : ¬ p false 0 6 := fun t => c554 h t _x3 _x8 _x10 h4 _x20
  have h6 : ¬ p false 0 2 := fun t => c96 h _x3 t _x13 h4 _x10 _x8
  have h7 : ¬ p false 3 6 := fun t => c532 h _x3 _x1 _x10 h4 _x20 t
  exact c1580 h h6 _x7 _x12 _x14 h5 _x11 h7 _x21
theorem c14243 (_x40 : p true 4 5) (_x23 : p true 0 2) (_x33 : p true 2 3) (_x22 : ¬ p true 0 1) (_x35 : p true 2 5) (_x24 : ¬ p true 0 3) (_x30 : ¬ p true 1 4) (_x25 : p true 0 4) (_x42 : p true 5 6) (_x36 : p true 2 6) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 1 5 := fun t => c483 h _x27 _x25 _x40 t _x28 _x36
  have h1 : ¬ p true 3 5 := fun t => c725 h _x27 _x25 _x40 t _x33 _x36
  have h2 : ¬ p true 1 6 := fun t => c441 h _x25 _x23 _x28 t _x42 _x40
  have h3 : ¬ p true 3 6 := fun t => c723 h _x27 _x25 _x40 _x35 _x33 t
  exact c1243 h _x22 _x30 h0 h2 _x24 _x37 h1 h3
theorem c14244 (_x14 : ¬ p false 2 5) (_x20 : p false 4 6) (_x13 : p false 2 4) (_x5 : ¬ p false 0 5) (_x21 : ¬ p false 5 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p true 0 3 := fun t => c14238 h t _x20 _x13 _x5 _x21 _x37 _x29 _x7
  have h1 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h0)
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c14206 h t _x21 _x37 _x29 _x7)
  have h3 : ¬ p false 2 6 := fun t => c13889 h t _x37 _x29 _x7
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c15 h h3 t)
  have h5 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h7 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h8 : ¬ p true 1 4 := fun t => c469 h h7 h2 t h6 h4 h5
  have h9 : p false 1 5 := Classical.byContradiction (fun t => c14110 h t _x37 _x29 _x7)
  have h10 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h11 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h12 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h13 : ¬ p true 0 1 := fun t => c14240 h t _x14 _x20 _x13 _x5 _x21 _x37 _x29 _x7
  have h14 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h13)
  have h15 : ¬ p false 2 3 := fun t => c14241 h t h14 _x14 h1 _x20 _x13 h2 h5 h9 h3 h11 h6
  have h16 : p true 2 3 := Classical.byContradiction (fun t => c12 h h15 t)
  have h17 : p false 1 6 := Classical.byContradiction (fun t => c14242 h t h15 h14 _x14 h1 _x20 _x13 h2 _x21 h9 h10 h11 _x7)
  have h18 : ¬ p false 0 2 := fun t => c216 h h1 t _x13 _x20 h17 h11
  have h19 : p true 0 2 := Classical.byContradiction (fun t => c2 h h18 t)
  have h20 : ¬ p true 4 5 := fun t => c14243 h t h19 h16 h13 h12 h0 h8 h2 h5 h4 h10 _x37 h6
  have h21 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h20)
  have h22 : ¬ p false 3 6 := fun t => c532 h h1 h14 h9 h21 _x20 t
  have h23 : ¬ p false 3 5 := fun t => c544 h h1 h14 h17 _x20 h21 t
  have h24 : p true 3 6 := Classical.byContradiction (fun t => c18 h h22 t)
  have h25 : p true 3 5 := Classical.byContradiction (fun t => c17 h h23 t)
  have h26 : ¬ p true 1 5 := fun t => c371 h h10 h7 t h6 h16 h24
  have h27 : ¬ p true 4 6 := fun t => c729 h h7 h2 t h24 h16 h12
  have h28 : ¬ p true 2 4 := fun t => c709 h h7 h2 t h16 h24 h5
  have h29 : ¬ p true 1 6 := fun t => c381 h h10 h7 h25 h16 h6 t
  exact c1292 h h13 _x29 h26 h29 h28 _x37 h20 h27
theorem c14245 (_x20 : p false 4 6) (_x13 : p false 2 4) (_x5 : ¬ p false 0 5) (_x21 : ¬ p false 5 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 0 4 := fun t => c14228 h t _x5 _x21 _x37 _x29 _x7
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c14206 h t _x21 _x37 _x29 _x7)
  have h2 : ¬ p false 2 6 := fun t => c13889 h t _x37 _x29 _x7
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c15 h h2 t)
  have h4 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h6 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h7 : ¬ p true 1 4 := fun t => c469 h h6 h1 t h5 h3 h4
  have h8 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h7)
  have h9 : p false 1 5 := Classical.byContradiction (fun t => c14110 h t _x37 _x29 _x7)
  have h10 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h11 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h12 : ¬ p true 0 3 := fun t => c14238 h t _x20 _x13 _x5 _x21 _x37 _x29 _x7
  have h13 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h12)
  have h14 : p false 2 5 := Classical.byContradiction (fun t => c14244 h t _x20 _x13 _x5 _x21 _x37 _x29 _x7)
  have h15 : ¬ p false 3 6 := fun t => c822 h h9 h11 t _x20 _x13 h14
  have h16 : ¬ p false 0 1 := fun t => c60 h h13 t h9 h14 _x13 h10
  have h17 : ¬ p false 0 2 := fun t => c100 h h13 t h14 h9 h8 h10
  have h18 : p true 3 6 := Classical.byContradiction (fun t => c18 h h15 t)
  have h19 : p true 0 1 := Classical.byContradiction (fun t => c1 h h16 t)
  have h20 : p false 1 6 := Classical.byContradiction (fun t => c1125 h h16 h17 h0 _x5 t h2 h15 _x21)
  have h21 : ¬ p true 2 3 := fun t => c265 h h6 h19 h5 t h18 h4
  have h22 : ¬ p false 2 3 := fun t => c850 h h20 h9 h14 t h10 _x20
  exact c12 h h22 h21
theorem c14246 (_x35 : p true 2 5) (_x24 : p true 0 3) (_x20 : ¬ p false 4 6) (_x13 : p false 2 4) (_x4 : ¬ p false 0 4) (_x5 : ¬ p false 0 5) (_x25 : p true 0 4) (_x21 : ¬ p false 5 6) (_x10 : p false 1 5) (_x15 : ¬ p false 2 6) (_x37 : ¬ p true 3 4) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h3 : ¬ p true 1 5 := fun t => c489 h h0 _x25 h2 h1 _x28 t
  have h4 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h5 : ¬ p true 1 4 := fun t => c469 h h0 _x25 t _x28 h1 h4
  have h6 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h7 : ¬ p true 0 1 := fun t => c389 h _x25 t _x28 _x35 h4 h2
  have h8 : ¬ p true 1 6 := fun t => c487 h h0 _x25 h2 t _x28 _x35
  have h9 : ¬ p true 3 5 := fun t => c693 h _x25 _x24 t _x35 h1 h2
  have h10 : p true 3 6 := Classical.byContradiction (fun t => c12616 h t h9 h5 h8 h7 h3 h4 _x35 _x37 _x25 h2)
  have h11 : ¬ p true 2 3 := fun t => c677 h _x25 _x24 t _x35 h4 h2
  have h12 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h7)
  have h13 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h8)
  have h14 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h9)
  have h15 : ¬ p true 4 5 := fun t => c701 h _x25 _x24 h10 h1 _x35 t
  have h16 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h11)
  have h17 : ¬ p false 0 2 := fun t => c64 h t h12 _x10 h14 h6 _x13
  have h18 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h15)
  have h19 : ¬ p false 3 6 := fun t => c858 h h13 _x10 h18 _x13 h16 t
  have h20 : ¬ p false 0 3 := fun t => c66 h t h12 _x10 h18 _x13 h16
  exact c1112 h h17 h20 _x4 _x5 _x15 h19 _x20 _x21
theorem c14247 (_x11 : ¬ p false 1 6) (_x1 : ¬ p false 0 1) (_x12 : p false 2 3) (_x17 : p false 3 5) (_x22 : p true 0 1) (_x14 : p false 2 5) (_x20 : ¬ p false 4 6) (_x13 : p false 2 4) (_x4 : ¬ p false 0 4) (_x9 : p false 1 4) (_x5 : ¬ p false 0 5) (_x21 : ¬ p false 5 6) (_x10 : p false 1 5) (_x15 : ¬ p false 2 6) : False := by
  have h0 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h2 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h3 : p false 0 3 := Classical.byContradiction (fun t => c1119 h _x1 t _x4 _x5 _x11 _x15 _x20 _x21)
  have h4 : p false 3 6 := Classical.byContradiction (fun t => c14232 h _x1 _x12 _x11 t _x14 _x17 _x13 _x4 _x9 _x5 _x21 _x10 _x15)
  exact c8694 h h3 h2 _x22 _x9 _x17 _x4 h4 _x13 _x12 _x10 h0 h1
theorem c14248 (_x1 : ¬ p false 0 1) (_x12 : p false 2 3) (_x17 : p false 3 5) (_x19 : p false 4 5) (_x22 : p true 0 1) (_x14 : p false 2 5) (_x20 : ¬ p false 4 6) (_x13 : p false 2 4) (_x4 : ¬ p false 0 4) (_x9 : p false 1 4) (_x5 : ¬ p false 0 5) (_x21 : ¬ p false 5 6) (_x10 : p false 1 5) (_x15 : ¬ p false 2 6) (_x16 : p false 3 4) : False := by
  have h0 : p false 1 6 := Classical.byContradiction (fun t => c14247 h t _x1 _x12 _x17 _x22 _x14 _x20 _x13 _x4 _x9 _x5 _x21 _x10 _x15)
  have h1 : p false 0 3 := Classical.byContradiction (fun t => c12300 h _x12 _x9 t h0 _x4 _x15 _x16 _x14 _x19 _x5 _x1 _x20)
  have h2 : ¬ p false 3 6 := fun t => c852 h h0 _x10 _x14 _x13 _x16 t
  have h3 : ¬ p false 0 2 := fun t => c100 h h1 t _x14 _x10 _x9 _x16
  exact c1122 h _x1 h3 _x4 _x5 _x15 h2 _x20 _x21
theorem c14249 (_x1 : p false 0 1) (_x19 : p false 4 5) (_x14 : p false 2 5) (_x20 : ¬ p false 4 6) (_x13 : p false 2 4) (_x4 : ¬ p false 0 4) (_x5 : ¬ p false 0 5) (_x21 : ¬ p false 5 6) (_x10 : p false 1 5) (_x15 : ¬ p false 2 6) (_x16 : p false 3 4) (_x8 : p false 1 3) : False := by
  have h0 : ¬ p false 0 3 := fun t => c60 h t _x1 _x10 _x14 _x13 _x16
  have h1 : ¬ p false 0 2 := fun t => c40 h t _x1 _x8 _x16 _x19 _x14
  have h2 : p false 3 6 := Classical.byContradiction (fun t => c1112 h h1 h0 _x4 _x5 _x15 t _x20 _x21)
  have h3 : p false 1 6 := Classical.byContradiction (fun t => c1114 h h1 h0 _x4 _x5 t _x15 _x20 _x21)
  exact c852 h h3 _x10 _x14 _x13 _x16 h2
theorem c14250 (_x22 : p true 0 1) (_x14 : p false 2 5) (_x24 : p true 0 3) (_x20 : ¬ p false 4 6) (_x13 : p false 2 4) (_x4 : ¬ p false 0 4) (_x5 : ¬ p false 0 5) (_x25 : p true 0 4) (_x21 : ¬ p false 5 6) (_x10 : p false 1 5) (_x15 : ¬ p false 2 6) (_x16 : p false 3 4) (_x8 : p false 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h1 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h2 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h3 : ¬ p true 1 4 := fun t => c469 h h2 _x25 t _x28 h0 h1
  have h4 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h3)
  have h5 : ¬ p true 4 5 := fun t => c393 h _x25 _x22 _x28 h0 h1 t
  have h6 : ¬ p true 3 5 := fun t => c273 h _x24 _x22 _x28 h0 h1 t
  have h7 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h5)
  have h8 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h6)
  have h9 : ¬ p false 0 1 := fun t => c14249 h t h7 _x14 _x20 _x13 _x4 _x5 _x21 _x10 _x15 _x16 _x8
  have h10 : ¬ p false 2 3 := fun t => c14248 h h9 t h8 h7 _x22 _x14 _x20 _x13 _x4 h4 _x5 _x21 _x10 _x15 _x16
  have h11 : p true 2 3 := Classical.byContradiction (fun t => c12 h h10 t)
  have h12 : ¬ p true 1 6 := fun t => c357 h h2 _x24 h11 _x28 t h1
  have h13 : ¬ p true 3 6 := fun t => c265 h h2 _x22 _x28 h11 t h1
  have h14 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h12)
  have h15 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h13)
  exact c852 h h14 _x10 _x14 _x13 _x16 h15
theorem c14251 (_x11 : ¬ p false 1 6) (_x33 : ¬ p true 2 3) (_x3 : ¬ p false 0 3) (_x1 : p false 0 1) (_x35 : ¬ p true 2 5) (_x24 : p true 0 3) (_x20 : ¬ p false 4 6) (_x4 : ¬ p false 0 4) (_x5 : ¬ p false 0 5) (_x25 : p true 0 4) (_x21 : ¬ p false 5 6) (_x10 : p false 1 5) (_x15 : ¬ p false 2 6) (_x16 : p false 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h2 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h3 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h4 : p false 0 2 := Classical.byContradiction (fun t => c1114 h t _x3 _x4 _x5 _x11 _x15 _x20 _x21)
  have h5 : ¬ p true 2 4 := fun t => c477 h h1 _x25 t _x28 h3 h2
  exact c13691 h h4 _x33 h0 h2 _x35 h5 _x10 _x25 _x24 _x1 h3 _x16 _x29 _x28
theorem c14252 (_x24 : p true 0 3) (_x20 : ¬ p false 4 6) (_x13 : p false 2 4) (_x4 : ¬ p false 0 4) (_x5 : ¬ p false 0 5) (_x25 : p true 0 4) (_x21 : ¬ p false 5 6) (_x10 : p false 1 5) (_x15 : ¬ p false 2 6) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h2 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h3 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h4 : ¬ p true 1 4 := fun t => c469 h h3 _x25 t _x28 h1 h2
  have h5 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h7 : ¬ p true 2 5 := fun t => c14246 h t _x24 _x20 _x13 _x4 _x5 _x25 _x21 _x10 _x15 _x37 _x28
  have h8 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h7)
  have h9 : ¬ p true 0 1 := fun t => c14250 h t h8 _x24 _x20 _x13 _x4 _x5 _x25 _x21 _x10 _x15 h5 h6 _x28
  have h10 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h9)
  have h11 : ¬ p false 0 3 := fun t => c60 h t h10 _x10 h8 _x13 h5
  have h12 : ¬ p false 4 5 := fun t => c14249 h h10 t h8 _x20 _x13 _x4 _x5 _x21 _x10 _x15 h5 h6
  have h13 : p true 4 5 := Classical.byContradiction (fun t => c19 h h12 t)
  have h14 : ¬ p true 2 3 := fun t => c679 h h3 _x24 t h1 h0 h13
  have h15 : p false 1 6 := Classical.byContradiction (fun t => c14251 h t h14 h11 h10 h7 _x24 _x20 _x4 _x5 _x25 _x21 _x10 _x15 h5 _x29 _x28)
  have h16 : ¬ p false 3 6 := fun t => c852 h h15 _x10 h8 _x13 h5 t
  have h17 : p true 3 6 := Classical.byContradiction (fun t => c18 h h16 t)
  have h18 : p false 0 2 := Classical.byContradiction (fun t => c1112 h t h11 _x4 _x5 _x15 h16 _x20 _x21)
  have h19 : ¬ p true 2 4 := fun t => c699 h h3 _x24 h17 h1 t h13
  have h20 : ¬ p false 3 5 := fun t => c64 h h18 h10 _x10 t h5 _x13
  have h21 : ¬ p true 1 6 := fun t => c13691 h h18 h14 h0 h2 h7 h19 _x10 _x25 _x24 h10 t h5 _x29 _x28
  have h22 : p true 3 5 := Classical.byContradiction (fun t => c17 h h20 t)
  exact c13796 h h19 h4 h17 h14 h0 h9 h13 _x25 h22 _x24 h21 _x27 _x29 _x28
theorem c14253 (_x38 : ¬ p true 3 5) (_x32 : ¬ p true 1 6) (_x22 : ¬ p true 0 1) (_x35 : p true 2 5) (_x24 : ¬ p true 0 3) (_x31 : ¬ p true 1 5) (_x41 : p true 4 6) (_x30 : ¬ p true 1 4) (_x26 : p true 0 5) (_x25 : p true 0 4) (_x37 : ¬ p true 3 4) : False := by
  have h0 : p true 2 3 := Classical.byContradiction (fun t => c1246 h _x22 _x30 _x31 _x32 _x24 t _x37 _x38)
  have h1 : p true 3 6 := Classical.byContradiction (fun t => c1243 h _x22 _x30 _x31 _x32 _x24 _x37 _x38 t)
  exact c729 h _x26 _x25 _x41 h1 h0 _x35
theorem c14254 (_x14 : ¬ p false 2 5) (_x24 : ¬ p true 0 3) (_x20 : ¬ p false 4 6) (_x26 : p true 0 5) (_x25 : p true 0 4) (_x42 : p true 5 6) (_x15 : ¬ p false 2 6) (_x37 : ¬ p true 3 4) (_x28 : p true 1 2) : False := by
  have h0 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h3 : ¬ p true 1 5 := fun t => c489 h _x26 _x25 h2 h1 _x28 t
  have h4 : ¬ p true 1 4 := fun t => c469 h _x26 _x25 t _x28 h1 _x42
  have h5 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h6 : ¬ p true 0 1 := fun t => c389 h _x25 t _x28 h5 _x42 h2
  have h7 : ¬ p true 1 6 := fun t => c487 h _x26 _x25 h2 t _x28 h5
  have h8 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h6)
  have h9 : p true 3 5 := Classical.byContradiction (fun t => c14253 h t h7 h6 h5 _x24 h3 h2 h4 _x26 _x25 _x37)
  have h10 : ¬ p false 0 2 := fun t => c4960 h h9 _x20 _x14 _x15 h0 t h8
  have h11 : ¬ p true 2 3 := fun t => c727 h _x26 _x25 h2 h1 t h9
  have h12 : p true 0 2 := Classical.byContradiction (fun t => c2 h h10 t)
  have h13 : p true 3 6 := Classical.byContradiction (fun t => c1245 h h6 h4 h3 h7 _x24 h11 _x37 t)
  exact c649 h _x25 h12 h5 h9 h13 h2
theorem c14255 (_x13 : p false 2 4) (_x5 : ¬ p false 0 5) (_x21 : ¬ p false 5 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 0 4 := fun t => c14228 h t _x5 _x21 _x37 _x29 _x7
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c14206 h t _x21 _x37 _x29 _x7)
  have h2 : ¬ p false 2 6 := fun t => c13889 h t _x37 _x29 _x7
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c15 h h2 t)
  have h4 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h6 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h7 : ¬ p true 1 4 := fun t => c469 h h6 h1 t h5 h3 h4
  have h8 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h7)
  have h9 : p false 1 5 := Classical.byContradiction (fun t => c14110 h t _x37 _x29 _x7)
  have h10 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h11 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h12 : ¬ p false 4 6 := fun t => c14245 h t _x13 _x5 _x21 _x37 _x29 _x7
  have h13 : ¬ p true 0 3 := fun t => c14252 h t h12 _x13 h0 _x5 h1 _x21 h9 h2 h10 _x37 _x29 h5
  have h14 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h13)
  have h15 : p false 2 5 := Classical.byContradiction (fun t => c14254 h t h13 h12 h6 h1 h4 h2 _x37 h5)
  have h16 : ¬ p false 0 1 := fun t => c60 h h14 t h9 h15 _x13 h11
  have h17 : ¬ p false 0 2 := fun t => c100 h h14 t h15 h9 h8 h11
  have h18 : p false 1 6 := Classical.byContradiction (fun t => c1124 h h16 h17 h0 _x5 t h2 h12 _x21)
  have h19 : p false 3 6 := Classical.byContradiction (fun t => c1122 h h16 h17 h0 _x5 h2 t h12 _x21)
  exact c852 h h18 h9 h15 _x13 h11 h19
theorem c14256 (_x1 : ¬ p false 0 1) (_x19 : p false 4 5) (_x18 : p false 3 6) (_x14 : ¬ p false 2 5) (_x17 : p false 3 5) (_x20 : p false 4 6) (_x11 : p false 1 6) (_x13 : ¬ p false 2 4) (_x9 : p false 1 4) (_x5 : ¬ p false 0 5) (_x10 : p false 1 5) (_x15 : ¬ p false 2 6) (_x16 : p false 3 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 0 3 := Classical.byContradiction (fun t => c13957 h _x1 t _x13 _x17 _x14 _x19 _x11 _x5 _x15 _x8 _x7)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c9127 h _x13 _x16 _x20 t _x18 _x1 _x17 _x14 _x15 _x11 _x10 _x19)
  exact c570 h h1 h0 _x17 _x10 _x9 _x20
theorem c14257 (_x19 : p false 4 5) (_x18 : p false 3 6) (_x7 : ¬ p false 1 2) (_x14 : ¬ p false 2 5) (_x17 : p false 3 5) (_x20 : p false 4 6) (_x11 : p false 1 6) (_x13 : ¬ p false 2 4) (_x9 : p false 1 4) (_x5 : ¬ p false 0 5) (_x10 : p false 1 5) (_x15 : ¬ p false 2 6) (_x16 : p false 3 4) (_x8 : p false 1 3) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c14256 h t _x19 _x18 _x14 _x17 _x20 _x11 _x13 _x9 _x5 _x10 _x15 _x16 _x8 _x7)
  have h1 : ¬ p false 0 6 := fun t => c506 h t h0 _x8 _x17 _x19 _x20
  exact c9134 h _x18 _x5 h1 h0 _x17 _x14 _x15 _x11 _x10 _x19 _x20
theorem c14258 (_x14 : ¬ p false 2 5) (_x24 : p true 0 3) (_x20 : p false 4 6) (_x31 : ¬ p true 1 5) (_x13 : ¬ p false 2 4) (_x5 : ¬ p false 0 5) (_x25 : p true 0 4) (_x42 : p true 5 6) (_x10 : p false 1 5) (_x15 : ¬ p false 2 6) (_x37 : ¬ p true 3 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h2 : ¬ p true 3 5 := fun t => c697 h _x25 _x24 t _x42 h0 h1
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h2)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h6 : ¬ p true 1 6 := fun t => c477 h h5 _x25 h1 h4 t _x42
  have h7 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h6)
  have h8 : ¬ p true 1 4 := fun t => c469 h h5 _x25 t h4 h0 _x42
  have h9 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h8)
  have h10 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h11 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h12 : ¬ p true 3 6 := fun t => c705 h _x25 _x24 t _x42 h11 h1
  have h13 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h12)
  have h14 : ¬ p false 4 5 := fun t => c14257 h t h13 _x7 _x14 h3 _x20 h7 _x13 h9 _x5 _x10 _x15 h10 _x8
  have h15 : p true 4 5 := Classical.byContradiction (fun t => c19 h h14 t)
  have h16 : ¬ p true 0 1 := fun t => c393 h _x25 t h4 h0 _x42 h15
  have h17 : ¬ p true 2 3 := fun t => c681 h _x25 _x24 t h0 _x42 h15
  exact c1242 h h16 h8 _x31 h6 h17 _x37 h2 h12
theorem c14259 (_x1 : ¬ p false 0 1) (_x19 : p false 4 5) (_x12 : ¬ p false 2 3) (_x20 : p false 4 6) (_x13 : ¬ p false 2 4) (_x4 : ¬ p false 0 4) (_x5 : ¬ p false 0 5) (_x10 : p false 1 5) (_x15 : ¬ p false 2 6) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c920 h _x1 _x4 _x5 t _x7 _x12 _x13 _x15)
  have h1 : p false 0 3 := Classical.byContradiction (fun t => c935 h _x1 t _x4 _x5 _x7 _x12 _x13 _x15)
  exact c554 h h0 h1 _x8 _x10 _x19 _x20
theorem c14260 (_x24 : p true 0 3) (_x20 : p false 4 6) (_x31 : ¬ p true 1 5) (_x13 : ¬ p false 2 4) (_x4 : ¬ p false 0 4) (_x5 : ¬ p false 0 5) (_x25 : p true 0 4) (_x42 : p true 5 6) (_x10 : p false 1 5) (_x15 : ¬ p false 2 6) (_x37 : ¬ p true 3 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h3 : ¬ p true 1 6 := fun t => c477 h h1 _x25 h2 h0 t _x42
  have h4 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h3)
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h6 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h7 : ¬ p true 3 5 := fun t => c697 h _x25 _x24 t _x42 h5 h2
  have h8 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h7)
  have h9 : p false 2 5 := Classical.byContradiction (fun t => c14258 h t _x24 _x20 _x31 _x13 _x5 _x25 _x42 _x10 _x15 _x37 _x8 _x7)
  have h10 : ¬ p false 2 3 := fun t => c850 h h4 _x10 h9 t h6 _x20
  have h11 : p true 2 3 := Classical.byContradiction (fun t => c12 h h10 t)
  have h12 : ¬ p true 4 5 := fun t => c681 h _x25 _x24 h11 h5 _x42 t
  have h13 : ¬ p true 3 6 := fun t => c709 h h1 _x25 h2 h11 t _x42
  have h14 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h12)
  have h15 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h13)
  have h16 : p false 0 1 := Classical.byContradiction (fun t => c14259 h t h14 h10 _x20 _x13 _x4 _x5 _x10 _x15 _x8 _x7)
  have h17 : ¬ p false 0 3 := fun t => c532 h t h16 _x10 h14 _x20 h15
  have h18 : ¬ p false 0 6 := fun t => c506 h t h16 _x8 h8 h14 _x20
  exact c915 h h17 _x4 _x5 h18 _x7 h10 _x13 _x15
theorem c14261 (_x1 : ¬ p false 0 1) (_x14 : ¬ p false 2 5) (_x3 : p false 0 3) (_x20 : p false 4 6) (_x11 : p false 1 6) (_x13 : ¬ p false 2 4) (_x4 : ¬ p false 0 4) (_x25 : p true 0 4) (_x42 : p true 5 6) (_x10 : p false 1 5) (_x15 : ¬ p false 2 6) (_x16 : p false 3 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c9126 h _x7 _x4 _x13 _x16 t _x1 _x14 _x15 _x11 _x10 _x20)
  have h4 : ¬ p true 4 5 := fun t => c393 h _x25 h2 h1 h0 _x42 t
  have h5 : ¬ p false 4 5 := fun t => c554 h h3 _x3 _x8 _x10 t _x20
  exact c19 h h5 h4
theorem c14262 (_x22 : p true 0 1) (_x1 : p false 0 1) (_x35 : p true 2 5) (_x3 : p false 0 3) (_x20 : p false 4 6) (_x11 : p false 1 6) (_x25 : p true 0 4) (_x42 : p true 5 6) (_x10 : p false 1 5) (_x36 : p true 2 6) (_x27 : p true 0 6) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 4 5 := fun t => c393 h _x25 _x22 _x28 _x36 _x42 t
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h0)
  have h2 : ¬ p false 3 5 := fun t => c544 h _x3 _x1 _x11 _x20 h1 t
  have h3 : ¬ p false 3 6 := fun t => c532 h _x3 _x1 _x10 h1 _x20 t
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h h2 t)
  have h5 : p true 3 6 := Classical.byContradiction (fun t => c18 h h3 t)
  exact c267 h _x27 _x22 _x28 _x35 h4 h5
theorem c14263 (_x38 : ¬ p true 3 5) (_x40 : p true 4 5) (_x22 : ¬ p true 0 1) (_x24 : ¬ p true 0 3) (_x31 : ¬ p true 1 5) (_x32 : ¬ p true 1 6) (_x34 : p true 2 4) (_x30 : ¬ p true 1 4) (_x26 : p true 0 5) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x28 : p true 1 2) : False := by
  have h0 : p true 2 3 := Classical.byContradiction (fun t => c1246 h _x22 _x30 _x31 _x32 _x24 t _x37 _x38)
  exact c14162 h _x40 _x38 h0 _x22 _x31 _x34 _x30 _x24 _x26 _x27 _x37 _x28
theorem c14264 (_x40 : p true 4 5) (_x22 : ¬ p true 0 1) (_x35 : p true 2 5) (_x24 : ¬ p true 0 3) (_x31 : ¬ p true 1 5) (_x32 : ¬ p true 1 6) (_x34 : p true 2 4) (_x30 : ¬ p true 1 4) (_x26 : p true 0 5) (_x25 : p true 0 4) (_x36 : p true 2 6) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x28 : p true 1 2) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c14263 h t _x40 _x22 _x24 _x31 _x32 _x34 _x30 _x26 _x27 _x37 _x28)
  have h1 : ¬ p true 2 3 := fun t => c725 h _x27 _x25 _x40 h0 t _x36
  have h2 : ¬ p true 3 6 := fun t => c711 h _x27 _x25 _x34 _x35 h0 t
  exact c1245 h _x22 _x30 _x31 _x32 _x24 h1 _x37 h2
theorem c14265 (_x14 : ¬ p false 2 5) (_x24 : ¬ p true 0 3) (_x20 : p false 4 6) (_x13 : ¬ p false 2 4) (_x4 : ¬ p false 0 4) (_x26 : p true 0 5) (_x25 : p true 0 4) (_x42 : p true 5 6) (_x10 : p false 1 5) (_x15 : ¬ p false 2 6) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h3 : ¬ p true 1 6 := fun t => c477 h _x26 _x25 h2 h1 t _x42
  have h4 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h3)
  have h5 : ¬ p true 1 5 := fun t => c475 h _x27 _x25 h2 h1 t _x42
  have h6 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h7 : ¬ p true 1 4 := fun t => c469 h _x26 _x25 t h1 h6 _x42
  have h8 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h9 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h10 : p false 0 1 := Classical.byContradiction (fun t => c14261 h t _x14 h0 _x20 h4 _x13 _x4 _x25 _x42 _x10 _x15 h8 _x8 _x7)
  have h11 : ¬ p true 0 1 := fun t => c14262 h t h10 h9 h0 _x20 h4 _x25 _x42 _x10 h6 _x27 h1
  have h12 : ¬ p true 4 5 := fun t => c14264 h t h11 h9 _x24 h5 h3 h2 h7 _x26 _x25 h6 _x27 _x37 h1
  have h13 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h12)
  have h14 : ¬ p false 3 5 := fun t => c544 h h0 h10 h4 _x20 h13 t
  have h15 : ¬ p false 3 6 := fun t => c532 h h0 h10 _x10 h13 _x20 t
  have h16 : p true 3 5 := Classical.byContradiction (fun t => c17 h h14 t)
  have h17 : p true 3 6 := Classical.byContradiction (fun t => c18 h h15 t)
  exact c711 h _x27 _x25 h2 h9 h16 h17
theorem c14266 (_x20 : p false 4 6) (_x13 : ¬ p false 2 4) (_x4 : ¬ p false 0 4) (_x5 : ¬ p false 0 5) (_x25 : p true 0 4) (_x42 : p true 5 6) (_x10 : p false 1 5) (_x15 : ¬ p false 2 6) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h3 : ¬ p true 1 6 := fun t => c477 h h1 _x25 h2 h0 t _x42
  have h4 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h3)
  have h5 : ¬ p true 1 5 := fun t => c475 h _x27 _x25 h2 h0 t _x42
  have h6 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h7 : ¬ p true 1 4 := fun t => c469 h h1 _x25 t h0 h6 _x42
  have h8 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h7)
  have h9 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h10 : ¬ p true 0 3 := fun t => c14260 h t _x20 h5 _x13 _x4 _x5 _x25 _x42 _x10 _x15 _x37 _x8 _x7
  have h11 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h10)
  have h12 : p false 2 5 := Classical.byContradiction (fun t => c14265 h t h10 _x20 _x13 _x4 h1 _x25 _x42 _x10 _x15 _x27 _x37 _x8 _x7)
  have h13 : ¬ p false 2 3 := fun t => c850 h h4 _x10 h12 t h9 _x20
  have h14 : p true 2 3 := Classical.byContradiction (fun t => c12 h h13 t)
  have h15 : ¬ p true 3 5 := fun t => c707 h _x27 _x25 h2 h14 t _x42
  have h16 : ¬ p true 3 6 := fun t => c709 h h1 _x25 h2 h14 t _x42
  have h17 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h15)
  have h18 : p true 0 1 := Classical.byContradiction (fun t => c1243 h t h7 h5 h3 h10 _x37 h15 h16)
  have h19 : ¬ p false 0 6 := fun t => c570 h t h11 h17 _x10 h8 _x20
  have h20 : ¬ p true 4 5 := fun t => c393 h _x25 h18 h0 h6 _x42 t
  have h21 : p false 0 1 := Classical.byContradiction (fun t => c920 h t _x4 _x5 h19 _x7 h13 _x13 _x15)
  have h22 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h20)
  exact c544 h h11 h21 h4 _x20 h22 h17
theorem c14267 (_x24 : p true 0 3) (_x22 : ¬ p true 0 1) (_x20 : ¬ p false 4 6) (_x31 : ¬ p true 1 5) (_x32 : ¬ p true 1 6) (_x34 : p true 2 4) (_x4 : ¬ p false 0 4) (_x30 : ¬ p true 1 4) (_x5 : ¬ p false 0 5) (_x25 : p true 0 4) (_x21 : ¬ p false 5 6) (_x15 : ¬ p false 2 6) (_x37 : ¬ p true 3 4) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h2 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h3 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h4 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h5 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h6 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h7 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h8 : ¬ p true 3 5 := fun t => c697 h _x25 _x24 t h5 h6 _x34
  have h9 : ¬ p true 2 3 := fun t => c673 h h4 _x24 t _x34 h1 h5
  have h10 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h8)
  have h11 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h9)
  have h12 : p true 3 6 := Classical.byContradiction (fun t => c1242 h _x22 _x30 _x31 _x32 h9 _x37 h8 t)
  have h13 : ¬ p true 2 5 := fun t => c705 h _x25 _x24 h12 h5 t _x34
  have h14 : ¬ p true 4 5 := fun t => c699 h h4 _x24 h12 h6 _x34 t
  have h15 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h13)
  have h16 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h14)
  have h17 : ¬ p false 0 2 := fun t => c52 h t h0 h3 h7 h10 h15
  have h18 : ¬ p false 0 3 := fun t => c54 h t h0 h3 h16 h15 h11
  have h19 : ¬ p false 3 6 := fun t => c842 h h2 h3 h16 h15 h11 t
  exact c1112 h h17 h18 _x4 _x5 _x15 h19 _x20 _x21
theorem c14268 (_x40 : p true 4 5) (_x23 : p true 0 2) (_x24 : ¬ p true 0 3) (_x22 : ¬ p true 0 1) (_x31 : ¬ p true 1 5) (_x32 : ¬ p true 1 6) (_x34 : p true 2 4) (_x30 : ¬ p true 1 4) (_x26 : p true 0 5) (_x25 : p true 0 4) (_x36 : p true 2 6) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x28 : p true 1 2) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c14263 h t _x40 _x22 _x24 _x31 _x32 _x34 _x30 _x26 _x27 _x37 _x28)
  have h1 : ¬ p true 3 6 := fun t => c661 h _x25 _x23 _x36 t h0 _x40
  have h2 : ¬ p true 2 3 := fun t => c725 h _x27 _x25 _x40 h0 t _x36
  exact c1245 h _x22 _x30 _x31 _x32 _x24 h2 _x37 h1
theorem c14269 (_x5 : ¬ p false 0 5) (_x21 : ¬ p false 5 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c14206 h t _x21 _x37 _x29 _x7)
  have h1 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c14110 h t _x37 _x29 _x7)
  have h3 : ¬ p false 2 6 := fun t => c13889 h t _x37 _x29 _x7
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c15 h h3 t)
  have h5 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h6 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h8 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h9 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h10 : ¬ p true 1 4 := fun t => c469 h h9 h0 t h8 h4 h1
  have h11 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h10)
  have h12 : ¬ p false 0 4 := fun t => c14228 h t _x5 _x21 _x37 _x29 _x7
  have h13 : ¬ p false 2 4 := fun t => c14255 h t _x5 _x21 _x37 _x29 _x7
  have h14 : p true 2 4 := Classical.byContradiction (fun t => c13 h h13 t)
  have h15 : ¬ p true 1 6 := fun t => c477 h h9 h0 h14 h8 t h1
  have h16 : ¬ p true 1 5 := fun t => c475 h h5 h0 h14 h8 t h1
  have h17 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h15)
  have h18 : ¬ p false 4 6 := fun t => c14266 h t h13 h12 _x5 h0 h1 h2 h3 h5 _x37 h7 _x7
  have h19 : p true 4 6 := Classical.byContradiction (fun t => c20 h h18 t)
  have h20 : ¬ p true 0 1 := fun t => c385 h h9 t h8 h14 h19 h1
  have h21 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h20)
  have h22 : ¬ p true 0 3 := fun t => c14267 h t h20 h18 h16 h15 h14 h12 h10 _x5 h0 _x21 h3 _x37
  have h23 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h22)
  have h24 : p false 2 5 := Classical.byContradiction (fun t => c14254 h t h22 h18 h9 h0 h1 h3 _x37 h8)
  have h25 : ¬ p false 0 2 := fun t => c100 h h23 t h24 h2 h11 h6
  have h26 : p true 0 2 := Classical.byContradiction (fun t => c2 h h25 t)
  have h27 : ¬ p true 4 5 := fun t => c14268 h t h26 h22 h20 h16 h15 h14 h10 h9 h0 h4 h5 _x37 h8
  have h28 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h27)
  have h29 : ¬ p false 2 3 := fun t => c54 h h23 h21 h11 h28 h24 t
  have h30 : ¬ p false 0 6 := fun t => c566 h t h23 h6 h28 h2 h17
  have h31 : p true 2 3 := Classical.byContradiction (fun t => c12 h h29 t)
  have h32 : p false 3 6 := Classical.byContradiction (fun t => c1583 h h25 _x7 h29 h13 h30 t h18 _x21)
  have h33 : ¬ p true 3 5 := fun t => c707 h h5 h0 h14 h31 t h1
  have h34 : ¬ p true 3 6 := fun t => c709 h h9 h0 h14 h31 t h1
  exact c8544 h h15 h34 h22 h1 h10 h32 h24 h20 h33 h23 h31 h16 h19 h9
theorem c14270 (_x22 : p true 0 1) (_x14 : ¬ p false 2 5) (_x24 : p true 0 3) (_x20 : p false 4 6) (_x21 : ¬ p false 5 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c14206 h t _x21 _x37 _x29 _x7)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h5 : ¬ p true 1 4 := fun t => c467 h h1 h0 t h2 h4 h3
  have h6 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h5)
  have h7 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h9 : p false 1 5 := Classical.byContradiction (fun t => c14110 h t _x37 _x29 _x7)
  have h10 : p false 0 5 := Classical.byContradiction (fun t => c14269 h t _x21 _x37 _x29 _x7)
  have h11 : ¬ p false 0 6 := fun t => c610 h t h10 h9 h8 h7 _x20
  have h12 : ¬ p false 2 6 := fun t => c13889 h t _x37 _x29 _x7
  have h13 : p true 2 6 := Classical.byContradiction (fun t => c15 h h12 t)
  have h14 : ¬ p true 4 5 := fun t => c393 h h0 _x22 h2 h13 h3 t
  have h15 : ¬ p true 3 5 := fun t => c273 h _x24 _x22 h2 h13 h3 t
  have h16 : ¬ p true 4 6 := fun t => c389 h h0 _x22 h2 h4 h3 t
  have h17 : ¬ p true 3 6 := fun t => c269 h _x24 _x22 h2 h4 h3 t
  have h18 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h14)
  have h19 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h17)
  have h20 : ¬ p false 0 4 := fun t => c608 h h10 t _x20 h19 h8 h9
  have h21 : ¬ p false 0 1 := fun t => c510 h h10 t h8 h19 _x20 h18
  have h22 : ¬ p false 0 3 := fun t => c582 h h10 t h19 _x20 h6 h9
  have h23 : ¬ p false 1 6 := fun t => c8909 h _x7 h20 h21 _x14 h22 h19 t h12 h11 h9 h18
  have h24 : p true 1 6 := Classical.byContradiction (fun t => c11 h h23 t)
  have h25 : ¬ p true 2 3 := fun t => c307 h _x24 _x22 h24 h3 h4 t
  have h26 : ¬ p true 2 4 := fun t => c427 h h0 _x22 h24 h3 h4 t
  exact c1637 h _x29 h25 h15 h17 h5 h26 h14 h16
theorem c14271 (_x11 : ¬ p false 1 6) (_x1 : p false 0 1) (_x14 : ¬ p false 2 5) (_x6 : ¬ p false 0 6) (_x20 : p false 4 6) (_x2 : ¬ p false 0 2) (_x13 : p false 2 4) (_x5 : p false 0 5) (_x25 : p true 0 4) (_x21 : ¬ p false 5 6) (_x27 : p true 0 6) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h3 : ¬ p true 4 5 := fun t => c485 h _x27 _x25 t h0 h1 h2
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h3)
  have h5 : ¬ p false 2 3 := fun t => c34 h _x5 _x1 _x8 t _x13 h4
  have h6 : ¬ p false 3 6 := fun t => c510 h _x5 _x1 _x8 t _x20 h4
  exact c1580 h _x2 _x7 h5 _x14 _x6 _x11 h6 _x21
theorem c14272 (_x14 : ¬ p false 2 5) (_x24 : p true 0 3) (_x20 : p false 4 6) (_x13 : p false 2 4) (_x21 : ¬ p false 5 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c14110 h t _x37 _x29 _x7)
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c14269 h t _x21 _x37 _x29 _x7)
  have h4 : ¬ p false 0 6 := fun t => c610 h t h3 h2 h1 h0 _x20
  have h5 : ¬ p false 0 2 := fun t => c94 h h3 t _x13 h0 h1 h2
  have h6 : p true 0 4 := Classical.byContradiction (fun t => c14206 h t _x21 _x37 _x29 _x7)
  have h7 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h8 : ¬ p false 2 6 := fun t => c13889 h t _x37 _x29 _x7
  have h9 : p true 2 6 := Classical.byContradiction (fun t => c15 h h8 t)
  have h10 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h11 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h12 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h13 : ¬ p true 0 1 := fun t => c14270 h t _x14 _x24 _x20 _x21 _x37 _x29 _x7
  have h14 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h13)
  have h15 : p false 1 6 := Classical.byContradiction (fun t => c14271 h t h14 _x14 h4 _x20 h5 _x13 h3 h6 _x21 h10 h1 _x7)
  have h16 : ¬ p false 3 5 := fun t => c542 h h3 h14 h15 _x20 h0 t
  have h17 : ¬ p false 0 3 := fun t => c568 h h3 t h0 _x20 h15 h2
  have h18 : p true 3 5 := Classical.byContradiction (fun t => c17 h h16 t)
  have h19 : ¬ p true 2 4 := fun t => c697 h h6 _x24 h18 h7 h9 t
  have h20 : ¬ p true 1 5 := fun t => c363 h h10 _x24 h18 t h11 h9
  have h21 : ¬ p true 1 6 := fun t => c365 h h10 _x24 h18 h12 h11 t
  have h22 : ¬ p true 4 6 := fun t => c693 h h6 _x24 h18 h12 h9 t
  have h23 : p true 4 5 := Classical.byContradiction (fun t => c1292 h h13 _x29 h20 h21 h19 _x37 t h22)
  have h24 : ¬ p true 2 3 := fun t => c681 h h6 _x24 t h9 h7 h23
  have h25 : ¬ p true 3 6 := fun t => c701 h h6 _x24 t h9 h12 h23
  have h26 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h24)
  have h27 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h25)
  have h28 : ¬ p false 0 4 := fun t => c136 h h3 t _x13 h26 h1 h2
  have h29 : ¬ p false 4 5 := fun t => c858 h h15 h2 t _x13 h26 h27
  exact c1062 h h5 h17 h28 h4 _x14 h16 h29 _x21
theorem c14273 (_x24 : p true 0 3) (_x20 : p false 4 6) (_x13 : p false 2 4) (_x21 : ¬ p false 5 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c14110 h t _x37 _x29 _x7)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c14269 h t _x21 _x37 _x29 _x7)
  have h4 : ¬ p false 0 2 := fun t => c94 h h3 t _x13 h1 h2 h0
  have h5 : p true 0 2 := Classical.byContradiction (fun t => c2 h h4 t)
  have h6 : p true 0 4 := Classical.byContradiction (fun t => c14206 h t _x21 _x37 _x29 _x7)
  have h7 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h8 : ¬ p false 2 6 := fun t => c13889 h t _x37 _x29 _x7
  have h9 : p true 2 6 := Classical.byContradiction (fun t => c15 h h8 t)
  have h10 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h11 : p false 2 5 := Classical.byContradiction (fun t => c14272 h t _x24 _x20 _x13 _x21 _x37 _x29 _x7)
  have h12 : ¬ p false 3 6 := fun t => c822 h h0 h2 t _x20 _x13 h11
  have h13 : ¬ p false 0 1 := fun t => c38 h h3 t h2 h1 _x13 h11
  have h14 : p true 3 6 := Classical.byContradiction (fun t => c18 h h12 t)
  have h15 : p true 0 1 := Classical.byContradiction (fun t => c1 h h13 t)
  have h16 : ¬ p true 1 4 := fun t => c249 h h6 _x24 h14 h9 h10 t
  have h17 : ¬ p true 1 5 := fun t => c317 h _x24 h5 h10 t h7 h14
  have h18 : ¬ p true 3 5 := fun t => c273 h _x24 h15 h10 h9 h7 t
  have h19 : ¬ p true 2 5 := fun t => c269 h _x24 h15 h10 t h7 h14
  have h20 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h16)
  have h21 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h18)
  have h22 : ¬ p false 0 3 := fun t => c110 h h3 t h2 h20 _x13 h11
  have h23 : ¬ p false 1 6 := fun t => c810 h t h2 h21 h11 _x13 _x20
  have h24 : p true 1 6 := Classical.byContradiction (fun t => c11 h h23 t)
  have h25 : p false 0 4 := Classical.byContradiction (fun t => c1135 h h13 h4 h22 t h23 h8 h12 _x21)
  have h26 : ¬ p true 2 4 := fun t => c247 h h6 _x24 h14 h24 h10 t
  have h27 : ¬ p false 2 3 := fun t => c136 h h3 h25 _x13 t h2 h0
  have h28 : p true 2 3 := Classical.byContradiction (fun t => c12 h h27 t)
  have h29 : ¬ p true 0 5 := fun t => c357 h t _x24 h28 h10 h24 h7
  have h30 : ¬ p true 4 6 := fun t => c237 h h6 _x24 h28 h10 h24 t
  exact c1791 h h16 h26 _x37 h30 h29 h17 h19 h18
theorem c14274 (_x14 : ¬ p false 2 5) (_x11 : ¬ p false 1 6) (_x3 : p false 0 3) (_x6 : ¬ p false 0 6) (_x20 : p false 4 6) (_x2 : ¬ p false 0 2) (_x13 : p false 2 4) (_x5 : p false 0 5) (_x25 : p true 0 4) (_x21 : ¬ p false 5 6) (_x10 : p false 1 5) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : ¬ p true 1 4 := fun t => c467 h _x27 _x25 t h1 h2 h0
  have h4 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h3)
  have h5 : ¬ p false 3 6 := fun t => c582 h _x5 _x3 t _x20 h4 _x10
  have h6 : ¬ p false 2 3 := fun t => c118 h _x5 _x3 t _x13 h4 _x10
  exact c1580 h _x2 _x7 h6 _x14 _x6 _x11 h5 _x21
theorem c14275 (_x20 : p false 4 6) (_x13 : p false 2 4) (_x21 : ¬ p false 5 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c14110 h t _x37 _x29 _x7)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c14269 h t _x21 _x37 _x29 _x7)
  have h4 : ¬ p false 0 2 := fun t => c94 h h3 t _x13 h1 h2 h0
  have h5 : p true 0 2 := Classical.byContradiction (fun t => c2 h h4 t)
  have h6 : p true 0 4 := Classical.byContradiction (fun t => c14206 h t _x21 _x37 _x29 _x7)
  have h7 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h8 : ¬ p false 2 6 := fun t => c13889 h t _x37 _x29 _x7
  have h9 : p true 2 6 := Classical.byContradiction (fun t => c15 h h8 t)
  have h10 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h11 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h12 : ¬ p false 0 6 := fun t => c610 h t h3 h0 h2 h1 _x20
  have h13 : ¬ p true 0 3 := fun t => c14273 h t _x20 _x13 _x21 _x37 _x29 _x7
  have h14 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h13)
  have h15 : ¬ p false 1 6 := fun t => c568 h h3 h14 h1 _x20 t h0
  have h16 : p true 1 6 := Classical.byContradiction (fun t => c11 h h15 t)
  have h17 : ¬ p true 4 5 := fun t => c441 h h6 h5 h11 h16 h7 t
  have h18 : p false 2 5 := Classical.byContradiction (fun t => c14274 h t h15 h14 h12 _x20 h4 _x13 h3 h6 _x21 h0 h10 _x7)
  have h19 : ¬ p false 3 6 := fun t => c822 h h0 h2 t _x20 _x13 h18
  have h20 : ¬ p false 1 4 := fun t => c110 h h3 h14 h2 t _x13 h18
  have h21 : p true 3 6 := Classical.byContradiction (fun t => c18 h h19 t)
  have h22 : p true 1 4 := Classical.byContradiction (fun t => c9 h h20 t)
  have h23 : ¬ p true 2 3 := fun t => c251 h h10 h6 h22 h11 t h21
  have h24 : ¬ p true 2 5 := fun t => c467 h h10 h6 h22 h11 t h7
  have h25 : ¬ p true 0 5 := fun t => c469 h t h6 h22 h11 h9 h7
  have h26 : ¬ p true 1 5 := fun t => c465 h h6 h5 h9 h7 t h22
  exact c1711 h h13 _x29 h23 _x37 h25 h26 h24 h17
theorem c14276 (_x35 : p true 2 5) (_x24 : p true 0 3) (_x41 : p true 4 6) (_x13 : p false 2 4) (_x5 : p false 0 5) (_x25 : p true 0 4) (_x42 : p true 5 6) (_x36 : p true 2 6) (_x27 : p true 0 6) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 1 4 := fun t => c467 h _x27 _x25 t _x28 _x35 _x42
  have h1 : ¬ p true 0 1 := fun t => c389 h _x25 t _x28 _x35 _x42 _x41
  have h2 : ¬ p true 3 5 := fun t => c693 h _x25 _x24 t _x35 _x36 _x41
  have h3 : ¬ p true 2 3 := fun t => c677 h _x25 _x24 t _x35 _x42 _x41
  have h4 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h0)
  have h5 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h1)
  have h6 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h2)
  have h7 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h3)
  exact c46 h _x5 h5 h4 _x13 h7 h6
theorem c14277 (_x11 : ¬ p false 1 6) (_x1 : ¬ p false 0 1) (_x24 : p true 0 3) (_x20 : ¬ p false 4 6) (_x13 : p false 2 4) (_x5 : p false 0 5) (_x25 : p true 0 4) (_x21 : ¬ p false 5 6) (_x10 : p false 1 5) (_x15 : ¬ p false 2 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : ¬ p false 0 2 := fun t => c94 h _x5 t _x13 h2 h3 _x10
  have h5 : p true 0 2 := Classical.byContradiction (fun t => c2 h h4 t)
  have h6 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h7 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h8 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h9 : ¬ p true 2 3 := fun t => c237 h _x25 _x24 t _x28 h8 h1
  have h10 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h9)
  have h11 : ¬ p false 0 4 := fun t => c136 h _x5 t _x13 h10 h3 _x10
  have h12 : p false 0 3 := Classical.byContradiction (fun t => c1134 h _x1 h4 t h11 _x11 _x15 _x20 _x21)
  have h13 : ¬ p false 1 4 := fun t => c118 h _x5 h12 h10 _x13 t _x10
  have h14 : p true 1 4 := Classical.byContradiction (fun t => c9 h h13 t)
  have h15 : p true 3 6 := Classical.byContradiction (fun t => c12317 h h6 h5 t h9 h14 _x25 _x37 _x5 h7 _x10 h0 h1 _x28 _x29)
  exact c249 h _x25 _x24 h15 h7 _x28 h14
theorem c14278 (_x24 : p true 0 3) (_x20 : ¬ p false 4 6) (_x13 : p false 2 4) (_x5 : p false 0 5) (_x25 : p true 0 4) (_x21 : ¬ p false 5 6) (_x10 : p false 1 5) (_x15 : ¬ p false 2 6) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : ¬ p false 0 2 := fun t => c94 h _x5 t _x13 h1 h2 _x10
  have h4 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h6 : ¬ p true 2 5 := fun t => c14276 h t _x24 h0 _x13 _x5 _x25 h4 h5 _x27 _x28
  have h7 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h6)
  have h8 : ¬ p false 0 1 := fun t => c38 h _x5 t h2 h1 _x13 h7
  have h9 : p true 0 1 := Classical.byContradiction (fun t => c1 h h8 t)
  have h10 : p false 1 6 := Classical.byContradiction (fun t => c14277 h t h8 _x24 _x20 _x13 _x5 _x25 _x21 _x10 _x15 _x37 _x29 _x28)
  have h11 : ¬ p false 3 6 := fun t => c852 h h10 _x10 h7 _x13 h1 t
  have h12 : p true 3 6 := Classical.byContradiction (fun t => c18 h h11 t)
  have h13 : ¬ p true 1 4 := fun t => c249 h _x25 _x24 h12 h5 _x28 t
  have h14 : ¬ p true 2 3 := fun t => c145 h _x25 h9 _x28 t h12 h0
  have h15 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h13)
  have h16 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h14)
  have h17 : ¬ p false 0 3 := fun t => c110 h _x5 t h2 h15 _x13 h7
  have h18 : ¬ p false 0 4 := fun t => c136 h _x5 t _x13 h16 h2 _x10
  exact c1132 h h8 h3 h17 h18 _x15 h11 _x20 _x21
theorem c14279 (_x14 : ¬ p false 2 5) (_x24 : ¬ p true 0 3) (_x20 : ¬ p false 4 6) (_x13 : p false 2 4) (_x5 : p false 0 5) (_x25 : p true 0 4) (_x21 : ¬ p false 5 6) (_x10 : p false 1 5) (_x36 : p true 2 6) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h3 : ¬ p false 0 2 := fun t => c94 h _x5 t _x13 h2 _x8 _x10
  have h4 : p true 0 2 := Classical.byContradiction (fun t => c2 h h3 t)
  have h5 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h7 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h8 : ¬ p true 1 4 := fun t => c467 h _x27 _x25 t h6 h7 h5
  have h9 : ¬ p true 0 1 := fun t => c389 h _x25 t h6 h7 h5 h1
  have h10 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h8)
  have h11 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h9)
  have h12 : ¬ p false 2 3 := fun t => c118 h _x5 h0 t _x13 h10 _x10
  have h13 : p true 2 3 := Classical.byContradiction (fun t => c12 h h12 t)
  have h14 : ¬ p true 3 5 := fun t => c629 h _x25 h4 h13 t h5 h1
  have h15 : ¬ p true 4 5 := fun t => c14243 h t h4 h13 h9 h7 _x24 h8 _x25 h5 _x36 _x27 _x37 h6
  have h16 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h14)
  have h17 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h15)
  have h18 : ¬ p false 3 6 := fun t => c14085 h t h16 h10 h12 _x14 h17 _x20 h3 h11 _x21 h0 _x5 _x7
  exact c14086 h h18 h12 _x14 h17 _x20 h3 _x21 _x5 h2 _x8 _x7
theorem c14280 (_x13 : p false 2 4) (_x21 : ¬ p false 5 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 0 5 := Classical.byContradiction (fun t => c14269 h t _x21 _x37 _x29 _x7)
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c14206 h t _x21 _x37 _x29 _x7)
  have h2 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c14110 h t _x37 _x29 _x7)
  have h4 : ¬ p false 2 6 := fun t => c13889 h t _x37 _x29 _x7
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c15 h h4 t)
  have h6 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h7 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h9 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h10 : ¬ p false 4 6 := fun t => c14275 h t _x13 _x21 _x37 _x29 _x7
  have h11 : p true 4 6 := Classical.byContradiction (fun t => c20 h h10 t)
  have h12 : ¬ p true 0 3 := fun t => c14278 h t h10 _x13 h0 h1 _x21 h3 h4 h6 _x37 _x29 h9
  have h13 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h12)
  have h14 : p false 2 5 := Classical.byContradiction (fun t => c14279 h t h12 h10 _x13 h0 h1 _x21 h3 h5 h6 _x37 h8 _x7)
  have h15 : ¬ p false 0 1 := fun t => c38 h h0 t h8 h7 _x13 h14
  have h16 : ¬ p false 1 4 := fun t => c110 h h0 h13 h8 t _x13 h14
  have h17 : p true 0 1 := Classical.byContradiction (fun t => c1 h h15 t)
  have h18 : p true 1 4 := Classical.byContradiction (fun t => c9 h h16 t)
  have h19 : ¬ p true 4 5 := fun t => c393 h h1 h17 h9 h5 h2 t
  have h20 : p true 0 5 := Classical.byContradiction (fun t => c12315 h h19 h12 _x29 t h1 _x37 h0 h5 h3 h17 h11 h9)
  exact c469 h h20 h1 h18 h9 h5 h2
theorem c14281 (_x14 : ¬ p false 2 5) (_x24 : p true 0 3) (_x20 : p false 4 6) (_x21 : ¬ p false 5 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 2 6 := fun t => c13889 h t _x37 _x29 _x7
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c15 h h0 t)
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c14206 h t _x21 _x37 _x29 _x7)
  have h3 : ¬ p false 2 4 := fun t => c14280 h t _x21 _x37 _x29 _x7
  have h4 : p true 2 4 := Classical.byContradiction (fun t => c13 h h3 t)
  have h5 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h6 : ¬ p true 3 5 := fun t => c697 h h2 _x24 t h5 h1 h4
  have h7 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h6)
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c14269 h t _x21 _x37 _x29 _x7)
  have h9 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h10 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h11 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h12 : ¬ p true 0 1 := fun t => c14270 h t _x14 _x24 _x20 _x21 _x37 _x29 _x7
  have h13 : ¬ p true 1 4 := fun t => c467 h h9 h2 t h10 h11 h5
  have h14 : ¬ p true 3 6 := fun t => c705 h h2 _x24 t h5 h11 h4
  have h15 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h12)
  have h16 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h13)
  have h17 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h14)
  exact c522 h h8 h15 h16 _x20 h17 h7
theorem c14282 (_x3 : p false 0 3) (_x40 : ¬ p true 4 5) (_x22 : p true 0 1) (_x24 : p true 0 3) (_x20 : p false 4 6) (_x34 : p true 2 4) (_x5 : p false 0 5) (_x25 : p true 0 4) (_x42 : p true 5 6) (_x10 : p false 1 5) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 1 5 := fun t => c475 h _x27 _x25 _x34 _x28 t _x42
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h2 : ¬ p false 1 6 := fun t => c568 h _x5 _x3 h1 _x20 t _x10
  have h3 : p true 1 6 := Classical.byContradiction (fun t => c11 h h2 t)
  have h4 : ¬ p true 3 6 := fun t => c247 h _x25 _x24 t h3 _x28 _x34
  have h5 : ¬ p true 0 5 := fun t => c477 h t _x25 _x34 _x28 h3 _x42
  have h6 : ¬ p true 2 5 := fun t => c427 h _x25 _x22 h3 _x42 t _x34
  have h7 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h4)
  have h8 : p true 2 3 := Classical.byContradiction (fun t => c1691 h _x29 t _x37 h4 h5 h0 h6 _x40)
  have h9 : ¬ p false 1 4 := fun t => c582 h _x5 _x3 h7 _x20 t _x10
  have h10 : ¬ p true 1 4 := fun t => c239 h _x27 _x24 h8 _x34 t h3
  exact c9 h h9 h10
theorem c14283 (_x35 : p true 2 5) (_x1 : ¬ p false 0 1) (_x22 : p true 0 1) (_x14 : p false 2 5) (_x24 : p true 0 3) (_x6 : ¬ p false 0 6) (_x20 : p false 4 6) (_x34 : p true 2 4) (_x25 : p true 0 4) (_x42 : p true 5 6) (_x10 : p false 1 5) (_x15 : ¬ p false 2 6) (_x16 : p false 3 4) (_x28 : p true 1 2) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h1 : ¬ p true 3 5 := fun t => c697 h _x25 _x24 t _x42 h0 _x34
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h1)
  have h3 : ¬ p true 3 6 := fun t => c269 h _x24 _x22 _x28 _x35 _x42 t
  have h4 : ¬ p true 1 6 := fun t => c427 h _x25 _x22 t _x42 _x35 _x34
  have h5 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h3)
  have h6 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h4)
  exact c9157 h h5 _x16 _x6 _x1 h2 _x14 _x15 h6 _x10 _x20
theorem c14284 (_x18 : p false 3 6) (_x9 : p false 1 4) (_x1 : ¬ p false 0 1) (_x3 : ¬ p false 0 3) (_x14 : p false 2 5) (_x6 : ¬ p false 0 6) (_x20 : p false 4 6) (_x13 : ¬ p false 2 4) (_x5 : p false 0 5) (_x10 : p false 1 5) (_x15 : ¬ p false 2 6) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 0 4 := fun t => c608 h _x5 t _x20 _x18 _x8 _x10
  have h1 : ¬ p false 2 3 := fun t => c848 h _x10 _x9 _x20 _x18 t _x14
  exact c930 h _x1 _x3 h0 _x6 _x7 h1 _x13 _x15
theorem c14285 (_x11 : p false 1 6) (_x1 : ¬ p false 0 1) (_x3 : ¬ p false 0 3) (_x14 : p false 2 5) (_x17 : p false 3 5) (_x20 : p false 4 6) (_x13 : ¬ p false 2 4) (_x5 : p false 0 5) (_x10 : p false 1 5) (_x15 : ¬ p false 2 6) (_x16 : p false 3 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 0 6 := fun t => c610 h t _x5 _x10 _x8 _x16 _x20
  have h1 : ¬ p false 2 3 := fun t => c850 h _x11 _x10 _x14 t _x16 _x20
  have h2 : ¬ p false 0 4 := fun t => c606 h _x5 t _x20 _x11 _x8 _x17
  exact c930 h _x1 _x3 h2 h0 _x7 h1 _x13 _x15
theorem c14286 (_x1 : ¬ p false 0 1) (_x22 : p true 0 1) (_x24 : p true 0 3) (_x20 : p false 4 6) (_x21 : ¬ p false 5 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c14110 h t _x37 _x29 _x7)
  have h3 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c14206 h t _x21 _x37 _x29 _x7)
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c14269 h t _x21 _x37 _x29 _x7)
  have h6 : ¬ p false 2 4 := fun t => c14280 h t _x21 _x37 _x29 _x7
  have h7 : p true 2 4 := Classical.byContradiction (fun t => c13 h h6 t)
  have h8 : ¬ p false 2 6 := fun t => c13889 h t _x37 _x29 _x7
  have h9 : p true 2 6 := Classical.byContradiction (fun t => c15 h h8 t)
  have h10 : ¬ p true 4 5 := fun t => c393 h h4 _x22 h0 h9 h3 t
  have h11 : ¬ p false 0 3 := fun t => c14282 h t h10 _x22 _x24 _x20 h7 h5 h4 h3 h2 h1 _x37 _x29 h0
  have h12 : p false 2 5 := Classical.byContradiction (fun t => c14281 h t _x24 _x20 _x21 _x37 _x29 _x7)
  have h13 : ¬ p true 3 5 := fun t => c697 h h4 _x24 t h3 h9 h7
  have h14 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h13)
  have h15 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h16 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h17 : ¬ p false 0 6 := fun t => c610 h t h5 h2 h16 h15 _x20
  have h18 : ¬ p true 1 5 := fun t => c475 h h1 h4 h7 h0 t h3
  have h19 : ¬ p true 2 5 := fun t => c14283 h t _x1 _x22 h12 _x24 h17 _x20 h7 h4 h3 h2 h8 h15 h0
  have h20 : ¬ p false 1 6 := fun t => c14285 h t _x1 h11 h12 h14 _x20 h6 h5 h2 h8 h15 h16 _x7
  have h21 : p true 1 6 := Classical.byContradiction (fun t => c11 h h20 t)
  have h22 : ¬ p true 3 6 := fun t => c247 h h4 _x24 t h21 h0 h7
  have h23 : ¬ p true 0 5 := fun t => c477 h t h4 h7 h0 h21 h3
  have h24 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h22)
  have h25 : p true 2 3 := Classical.byContradiction (fun t => c1691 h _x29 t _x37 h22 h23 h18 h19 h10)
  have h26 : ¬ p false 1 4 := fun t => c14284 h h24 t _x1 h11 h12 h17 _x20 h6 h5 h2 h8 h16 _x7
  have h27 : ¬ p true 1 4 := fun t => c239 h h1 _x24 h25 h7 t h21
  exact c9 h h26 h27
theorem c14287 (_x22 : p true 0 1) (_x24 : p true 0 3) (_x20 : p false 4 6) (_x21 : ¬ p false 5 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 2 6 := fun t => c13889 h t _x37 _x29 _x7
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c15 h h0 t)
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c14206 h t _x21 _x37 _x29 _x7)
  have h3 : ¬ p false 2 4 := fun t => c14280 h t _x21 _x37 _x29 _x7
  have h4 : p true 2 4 := Classical.byContradiction (fun t => c13 h h3 t)
  have h5 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h6 : ¬ p true 3 5 := fun t => c697 h h2 _x24 t h5 h1 h4
  have h7 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h6)
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c14269 h t _x21 _x37 _x29 _x7)
  have h9 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h10 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h11 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h12 : ¬ p true 4 5 := fun t => c393 h h2 _x22 h11 h1 h5 t
  have h13 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h12)
  have h14 : p false 0 1 := Classical.byContradiction (fun t => c14286 h t _x22 _x24 _x20 _x21 _x37 _x29 _x7)
  have h15 : ¬ p false 1 6 := fun t => c542 h h8 h14 t _x20 h9 h7
  have h16 : ¬ p false 3 6 := fun t => c510 h h8 h14 h10 t _x20 h13
  have h17 : p true 1 6 := Classical.byContradiction (fun t => c11 h h15 t)
  have h18 : p true 3 6 := Classical.byContradiction (fun t => c18 h h16 t)
  exact c247 h h2 _x24 h18 h17 h11 h4
theorem c14288 (_x24 : p true 0 3) (_x20 : p false 4 6) (_x21 : ¬ p false 5 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c14110 h t _x37 _x29 _x7)
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c14269 h t _x21 _x37 _x29 _x7)
  have h4 : ¬ p false 0 6 := fun t => c610 h t h3 h2 h1 h0 _x20
  have h5 : ¬ p false 2 4 := fun t => c14280 h t _x21 _x37 _x29 _x7
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c13 h h5 t)
  have h7 : p true 0 4 := Classical.byContradiction (fun t => c14206 h t _x21 _x37 _x29 _x7)
  have h8 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h9 : ¬ p false 2 6 := fun t => c13889 h t _x37 _x29 _x7
  have h10 : p true 2 6 := Classical.byContradiction (fun t => c15 h h9 t)
  have h11 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h12 : ¬ p true 3 5 := fun t => c697 h h7 _x24 t h8 h10 h6
  have h13 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h12)
  have h14 : ¬ p true 0 1 := fun t => c14287 h t _x24 _x20 _x21 _x37 _x29 _x7
  have h15 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h14)
  have h16 : ¬ p false 1 6 := fun t => c542 h h3 h15 t _x20 h0 h13
  have h17 : p true 1 6 := Classical.byContradiction (fun t => c11 h h16 t)
  have h18 : ¬ p true 3 6 := fun t => c247 h h7 _x24 t h17 h11 h6
  have h19 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h18)
  have h20 : ¬ p false 0 4 := fun t => c608 h h3 t _x20 h19 h1 h2
  have h21 : ¬ p false 4 5 := fun t => c510 h h3 h15 h1 h19 _x20 t
  have h22 : ¬ p false 1 4 := fun t => c522 h h3 h15 t _x20 h19 h13
  exact c1830 h h20 h22 h5 h21 h4 h16 h9 _x21
theorem c14289 (_x22 : p true 0 1) (_x32 : p true 1 6) (_x24 : ¬ p true 0 3) (_x34 : p true 2 4) (_x25 : p true 0 4) (_x42 : p true 5 6) (_x36 : p true 2 6) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 0 5 := fun t => c477 h t _x25 _x34 _x28 _x32 _x42
  have h1 : ¬ p true 1 5 := fun t => c475 h _x27 _x25 _x34 _x28 t _x42
  have h2 : ¬ p true 4 5 := fun t => c393 h _x25 _x22 _x28 _x36 _x42 t
  have h3 : ¬ p true 3 6 := fun t => c13591 h _x25 t _x34 _x42 h2 _x22 _x32 _x27 _x37 _x29 _x28
  have h4 : ¬ p true 2 5 := fun t => c427 h _x25 _x22 _x32 _x42 t _x34
  exact c1701 h _x24 _x29 _x37 h3 h0 h1 h4 h2
theorem c14290 (_x14 : ¬ p false 2 5) (_x3 : p false 0 3) (_x6 : ¬ p false 0 6) (_x20 : p false 4 6) (_x13 : ¬ p false 2 4) (_x5 : p false 0 5) (_x25 : p true 0 4) (_x21 : ¬ p false 5 6) (_x10 : p false 1 5) (_x27 : p true 0 6) (_x16 : p false 3 4) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 1 6 := fun t => c568 h _x5 _x3 _x16 _x20 t _x10
  have h1 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h4 : ¬ p true 1 4 := fun t => c467 h _x27 _x25 t h2 h3 h1
  have h5 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h4)
  have h6 : ¬ p false 3 6 := fun t => c582 h _x5 _x3 t _x20 h5 _x10
  have h7 : p false 0 2 := Classical.byContradiction (fun t => c1575 h t _x7 _x13 _x14 _x6 h0 h6 _x21)
  have h8 : p false 2 3 := Classical.byContradiction (fun t => c1565 h _x7 t _x13 _x14 _x6 h0 h6 _x21)
  exact c86 h _x5 h7 h8 _x16 h5 _x10
theorem c14291 (_x18 : p false 3 6) (_x4 : ¬ p false 0 4) (_x1 : p false 0 1) (_x11 : ¬ p false 1 6) (_x3 : p false 0 3) (_x6 : ¬ p false 0 6) (_x20 : p false 4 6) (_x13 : ¬ p false 2 4) (_x5 : p false 0 5) (_x21 : ¬ p false 5 6) (_x10 : p false 1 5) (_x15 : ¬ p false 2 6) (_x8 : p false 1 3) : False := by
  have h0 : ¬ p false 4 5 := fun t => c510 h _x5 _x1 _x8 _x18 _x20 t
  have h1 : ¬ p false 1 4 := fun t => c582 h _x5 _x3 _x18 _x20 t _x10
  exact c1830 h _x4 h1 _x13 h0 _x6 _x11 _x15 _x21
theorem c14293 (_x2 : p false 0 2) (_x18 : ¬ p false 3 6) (_x14 : p false 2 5) (_x4 : ¬ p false 0 4) (_x1 : p false 0 1) (_x3 : p false 0 3) (_x6 : ¬ p false 0 6) (_x13 : ¬ p false 2 4) (_x21 : ¬ p false 5 6) (_x10 : p false 1 5) (_x15 : ¬ p false 2 6) (_x16 : p false 3 4) (_x8 : p false 1 3) : False := by
  have h0 : ¬ p false 1 4 := fun t => c100 h _x3 _x2 _x14 _x10 t _x16
  have h1 : ¬ p false 4 5 := fun t => c40 h _x2 _x1 _x8 _x16 t _x14
  exact c1828 h _x4 h0 _x13 h1 _x6 _x15 _x18 _x21
theorem c14294 (_x20 : p false 4 6) (_x21 : ¬ p false 5 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c14206 h t _x21 _x37 _x29 _x7)
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h4 : ¬ p false 2 4 := fun t => c14280 h t _x21 _x37 _x29 _x7
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c13 h h4 t)
  have h6 : ¬ p true 1 5 := fun t => c475 h h3 h2 h5 h1 t h0
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c14269 h t _x21 _x37 _x29 _x7)
  have h8 : p false 1 5 := Classical.byContradiction (fun t => c14110 h t _x37 _x29 _x7)
  have h9 : ¬ p false 2 6 := fun t => c13889 h t _x37 _x29 _x7
  have h10 : p true 2 6 := Classical.byContradiction (fun t => c15 h h9 t)
  have h11 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h12 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h13 : ¬ p false 0 6 := fun t => c610 h t h7 h8 h12 h11 _x20
  have h14 : ¬ p true 0 3 := fun t => c14288 h t _x20 _x21 _x37 _x29 _x7
  have h15 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h14)
  have h16 : ¬ p false 1 6 := fun t => c568 h h7 h15 h11 _x20 t h8
  have h17 : p true 1 6 := Classical.byContradiction (fun t => c11 h h16 t)
  have h18 : ¬ p true 0 5 := fun t => c477 h t h2 h5 h1 h17 h0
  have h19 : ¬ p true 0 1 := fun t => c14289 h t h17 h14 h5 h2 h0 h10 h3 _x37 _x29 h1
  have h20 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h19)
  have h21 : ¬ p false 0 4 := fun t => c14203 h _x20 h4 h15 h20 h7 t _x21 h8 h11 h12 _x7
  have h22 : p false 2 5 := Classical.byContradiction (fun t => c14290 h t h15 h13 _x20 h4 h7 h2 _x21 h8 h3 h11 _x7)
  have h23 : ¬ p false 3 6 := fun t => c14291 h t h21 h20 h16 h15 h13 _x20 h4 h7 _x21 h8 h9 h12
  have h24 : ¬ p false 0 2 := fun t => c14293 h t h23 h22 h21 h20 h15 h13 h4 _x21 h8 h9 h11 h12
  have h25 : p true 0 2 := Classical.byContradiction (fun t => c2 h h24 t)
  have h26 : p false 2 3 := Classical.byContradiction (fun t => c1585 h h24 _x7 t h4 h13 h16 h23 _x21)
  have h27 : ¬ p false 1 4 := fun t => c50 h h7 h20 t h11 h26 h22
  have h28 : p true 1 4 := Classical.byContradiction (fun t => c9 h h27 t)
  have h29 : p true 3 6 := Classical.byContradiction (fun t => c18 h h23 t)
  exact c13666 h h28 h18 h0 h14 h29 h25 h2 h6 h17 h3 _x37 _x29 h1
theorem c14295 (_x22 : p true 0 1) (_x24 : p true 0 3) (_x21 : ¬ p false 5 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 2 6 := fun t => c13889 h t _x37 _x29 _x7
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c15 h h0 t)
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c14206 h t _x21 _x37 _x29 _x7)
  have h3 : ¬ p false 2 4 := fun t => c14280 h t _x21 _x37 _x29 _x7
  have h4 : p true 2 4 := Classical.byContradiction (fun t => c13 h h3 t)
  have h5 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h6 : ¬ p true 3 5 := fun t => c697 h h2 _x24 t h5 h1 h4
  have h7 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h6)
  have h8 : ¬ p false 4 6 := fun t => c14294 h t _x21 _x37 _x29 _x7
  have h9 : p true 4 6 := Classical.byContradiction (fun t => c20 h h8 t)
  have h10 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h11 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h12 : ¬ p true 1 5 := fun t => c475 h h11 h2 h4 h10 t h5
  have h13 : p false 0 5 := Classical.byContradiction (fun t => c14269 h t _x21 _x37 _x29 _x7)
  have h14 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h15 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h16 : ¬ p true 4 5 := fun t => c393 h h2 _x22 h10 h1 h5 t
  have h17 : ¬ p true 2 5 := fun t => c389 h h2 _x22 h10 t h5 h9
  have h18 : ¬ p true 0 5 := fun t => c385 h t _x22 h10 h4 h9 h5
  have h19 : ¬ p true 3 6 := fun t => c149 h _x24 _x22 h10 h4 h9 t
  have h20 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h16)
  have h21 : p true 2 3 := Classical.byContradiction (fun t => c1691 h _x29 t _x37 h19 h18 h12 h17 h16)
  have h22 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h17)
  have h23 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h19)
  have h24 : ¬ p true 1 6 := fun t => c237 h h2 _x24 h21 h10 t h9
  have h25 : ¬ p true 1 4 := fun t => c175 h _x24 _x22 t h9 h1 h21
  have h26 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h24)
  have h27 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h25)
  have h28 : ¬ p false 0 6 := fun t => c620 h t h13 h20 h14 h15 h26
  have h29 : ¬ p false 0 1 := fun t => c538 h h13 t h26 h23 h14 h20
  have h30 : ¬ p false 0 3 := fun t => c578 h h13 t h23 h26 h27 h20
  have h31 : ¬ p false 2 3 := fun t => c842 h h26 h27 h20 h22 t h23
  have h32 : ¬ p false 0 4 := fun t => c592 h h13 t h27 h26 h23 h7
  exact c930 h h29 h30 h32 h28 _x7 h31 h3 h0
theorem c14296 (_x14 : ¬ p false 2 5) (_x12 : p false 2 3) (_x32 : p true 1 6) (_x1 : p false 0 1) (_x20 : ¬ p false 4 6) (_x13 : ¬ p false 2 4) (_x5 : p false 0 5) (_x25 : p true 0 4) (_x21 : ¬ p false 5 6) (_x10 : p false 1 5) (_x27 : p true 0 6) (_x16 : p false 3 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : ¬ p true 1 4 := fun t => c467 h _x27 _x25 t h1 h2 h0
  have h4 : ¬ p true 4 5 := fun t => c485 h _x27 _x25 t h2 h1 _x32
  have h5 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h3)
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h4)
  have h7 : p false 0 2 := Classical.byContradiction (fun t => c14088 h _x14 h5 _x13 h6 _x20 t _x1 _x21 _x5 _x16 _x8 _x7)
  exact c86 h _x5 h7 _x12 _x16 h5 _x10
theorem c14297 (_x11 : ¬ p false 1 6) (_x24 : p true 0 3) (_x21 : ¬ p false 5 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p true 0 1 := fun t => c14295 h t _x24 _x21 _x37 _x29 _x7
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h0)
  have h2 : ¬ p false 4 6 := fun t => c14294 h t _x21 _x37 _x29 _x7
  have h3 : p true 4 6 := Classical.byContradiction (fun t => c20 h h2 t)
  have h4 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h6 : p true 0 4 := Classical.byContradiction (fun t => c14206 h t _x21 _x37 _x29 _x7)
  have h7 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h8 : ¬ p false 2 4 := fun t => c14280 h t _x21 _x37 _x29 _x7
  have h9 : p true 2 4 := Classical.byContradiction (fun t => c13 h h8 t)
  have h10 : ¬ p true 1 5 := fun t => c475 h h7 h6 h9 h5 t h4
  have h11 : p false 0 5 := Classical.byContradiction (fun t => c14269 h t _x21 _x37 _x29 _x7)
  have h12 : p false 1 5 := Classical.byContradiction (fun t => c14110 h t _x37 _x29 _x7)
  have h13 : ¬ p false 2 6 := fun t => c13889 h t _x37 _x29 _x7
  have h14 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h15 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h16 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h17 : ¬ p true 3 6 := fun t => c247 h h6 _x24 t h16 h5 h9
  have h18 : ¬ p true 0 5 := fun t => c477 h t h6 h9 h5 h16 h4
  have h19 : ¬ p true 2 3 := fun t => c237 h h6 _x24 t h5 h16 h3
  have h20 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h17)
  have h21 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h19)
  have h22 : p false 2 5 := Classical.byContradiction (fun t => c14296 h t h21 h16 h1 h2 h8 h11 h6 _x21 h12 h7 h14 h15 _x7)
  have h23 : ¬ p false 0 6 := fun t => c286 h t h1 h12 h22 h21 h20
  have h24 : ¬ p false 1 4 := fun t => c50 h h11 h1 t h14 h21 h22
  have h25 : ¬ p false 0 4 := fun t => c58 h t h1 h12 h22 h21 h14
  have h26 : p true 1 4 := Classical.byContradiction (fun t => c9 h h24 t)
  have h27 : p false 4 5 := Classical.byContradiction (fun t => c1830 h h25 h24 h8 t h23 _x11 h13 _x21)
  have h28 : ¬ p true 2 5 := fun t => c467 h h7 h6 h26 h5 t h4
  have h29 : ¬ p false 0 2 := fun t => c40 h t h1 h15 h14 h27 h22
  have h30 : p true 4 5 := Classical.byContradiction (fun t => c1691 h _x29 h19 _x37 h17 h18 h10 h28 t)
  have h31 : p true 0 2 := Classical.byContradiction (fun t => c2 h h29 t)
  exact c441 h h6 h31 h5 h16 h4 h30
theorem c14298 (_x14 : ¬ p false 2 5) (_x22 : ¬ p true 0 1) (_x38 : ¬ p true 3 5) (_x24 : p true 0 3) (_x20 : ¬ p false 4 6) (_x13 : ¬ p false 2 4) (_x5 : p false 0 5) (_x25 : p true 0 4) (_x21 : ¬ p false 5 6) (_x10 : p false 1 5) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h2 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h5 : ¬ p true 1 5 := fun t => c475 h _x27 _x25 h4 h3 t h2
  have h6 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h7 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h8 : ¬ p true 1 4 := fun t => c467 h _x27 _x25 t h3 h7 h2
  have h9 : ¬ p true 3 6 := fun t => c705 h _x25 _x24 t h2 h7 h4
  have h10 : ¬ p true 2 3 := fun t => c677 h _x25 _x24 t h7 h2 h1
  have h11 : p true 1 6 := Classical.byContradiction (fun t => c12616 h h9 _x38 h8 t _x22 h5 h2 h7 _x37 _x25 h1)
  have h12 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h10)
  exact c14296 h _x14 h12 h11 h0 _x20 _x13 _x5 _x25 _x21 _x10 _x27 h6 _x8 _x7
theorem c14300 (_x18 : p false 3 6) (_x14 : p false 2 5) (_x11 : p false 1 6) (_x1 : p false 0 1) (_x24 : p true 0 3) (_x5 : p false 0 5) (_x25 : p true 0 4) (_x42 : p true 5 6) (_x36 : p true 2 6) (_x16 : p false 3 4) : False := by
  have h0 : ¬ p false 4 5 := fun t => c538 h _x5 _x1 _x11 _x18 _x16 t
  have h1 : ¬ p false 2 3 := fun t => c302 h _x5 _x1 _x11 _x18 t _x14
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c19 h h0 t)
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c12 h h1 t)
  exact c681 h _x25 _x24 h3 _x36 _x42 h2
theorem c14301 (_x24 : p true 0 3) (_x21 : ¬ p false 5 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 4 6 := fun t => c14294 h t _x21 _x37 _x29 _x7
  have h1 : ¬ p false 2 4 := fun t => c14280 h t _x21 _x37 _x29 _x7
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c13 h h1 t)
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c14269 h t _x21 _x37 _x29 _x7)
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c14206 h t _x21 _x37 _x29 _x7)
  have h5 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h6 : p false 1 5 := Classical.byContradiction (fun t => c14110 h t _x37 _x29 _x7)
  have h7 : ¬ p false 2 6 := fun t => c13889 h t _x37 _x29 _x7
  have h8 : p true 2 6 := Classical.byContradiction (fun t => c15 h h7 t)
  have h9 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h10 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h11 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h12 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h13 : ¬ p true 3 5 := fun t => c697 h h4 _x24 t h5 h8 h2
  have h14 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h13)
  have h15 : ¬ p true 0 1 := fun t => c14295 h t _x24 _x21 _x37 _x29 _x7
  have h16 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h15)
  have h17 : p false 1 6 := Classical.byContradiction (fun t => c14297 h t _x24 _x21 _x37 _x29 _x7)
  have h18 : p false 2 5 := Classical.byContradiction (fun t => c14298 h t h15 h13 _x24 h0 h1 h3 h4 _x21 h6 h9 _x37 h11 _x7)
  have h19 : ¬ p false 3 6 := fun t => c14300 h t h18 h17 h16 _x24 h3 h4 h5 h8 h10
  have h20 : p true 3 6 := Classical.byContradiction (fun t => c18 h h19 t)
  have h21 : ¬ p true 1 4 := fun t => c249 h h4 _x24 h20 h8 h12 t
  have h22 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h21)
  have h23 : ¬ p false 2 3 := fun t => c50 h h3 h16 h22 h10 t h18
  have h24 : ¬ p false 0 2 := fun t => c52 h t h16 h22 h10 h14 h18
  have h25 : ¬ p false 0 6 := fun t => c616 h t h3 h14 h10 h22 h17
  exact c1583 h h24 _x7 h23 h1 h25 h19 h0 _x21
theorem c14302 (_x22 : p true 0 1) (_x24 : ¬ p true 0 3) (_x41 : p true 4 6) (_x34 : p true 2 4) (_x5 : p false 0 5) (_x25 : p true 0 4) (_x42 : p true 5 6) (_x10 : p false 1 5) (_x36 : p true 2 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 4 5 := fun t => c393 h _x25 _x22 _x28 _x36 _x42 t
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c12315 h h0 _x24 _x29 t _x25 _x37 _x5 _x36 _x10 _x22 _x41 _x28)
  exact c385 h h1 _x22 _x28 _x34 _x41 _x42
theorem c14303 (_x11 : ¬ p false 1 6) (_x14 : ¬ p false 2 5) (_x1 : p false 0 1) (_x20 : ¬ p false 4 6) (_x13 : ¬ p false 2 4) (_x5 : p false 0 5) (_x25 : p true 0 4) (_x21 : ¬ p false 5 6) (_x10 : p false 1 5) (_x27 : p true 0 6) (_x16 : p false 3 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : ¬ p true 1 4 := fun t => c467 h _x27 _x25 t h0 h2 h1
  have h4 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h3)
  have h5 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h6 : ¬ p false 2 3 := fun t => c14296 h _x14 t h5 _x1 _x20 _x13 _x5 _x25 _x21 _x10 _x27 _x16 _x8 _x7
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c1564 h _x7 h6 _x13 _x14 t _x11 _x20 _x21)
  have h8 : p false 3 6 := Classical.byContradiction (fun t => c1562 h _x7 h6 _x13 _x14 _x11 t _x20 _x21)
  exact c612 h h7 _x5 _x10 h4 _x16 h8
theorem c14304 (_x40 : p true 4 5) (_x35 : p true 2 5) (_x22 : ¬ p true 0 1) (_x24 : ¬ p true 0 3) (_x41 : p true 4 6) (_x34 : p true 2 4) (_x25 : p true 0 4) (_x42 : p true 5 6) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 1 4 := fun t => c467 h _x27 _x25 t _x28 _x35 _x42
  have h1 : ¬ p true 1 5 := fun t => c475 h _x27 _x25 _x34 _x28 t _x42
  have h2 : ¬ p true 1 6 := fun t => c485 h _x27 _x25 _x40 _x35 _x28 t
  have h3 : ¬ p true 2 3 := fun t => c13881 h _x25 _x40 _x22 _x41 t _x35 _x42 _x34 h2 _x27 _x37 _x28
  have h4 : p true 3 6 := Classical.byContradiction (fun t => c1245 h _x22 h0 h1 h2 _x24 h3 _x37 t)
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c1246 h _x22 h0 h1 h2 _x24 h3 _x37 t)
  exact c711 h _x27 _x25 _x34 _x35 h5 h4
theorem c14305 (_x14 : ¬ p false 2 5) (_x22 : ¬ p true 0 1) (_x24 : ¬ p true 0 3) (_x20 : ¬ p false 4 6) (_x13 : ¬ p false 2 4) (_x5 : p false 0 5) (_x25 : p true 0 4) (_x21 : ¬ p false 5 6) (_x10 : p false 1 5) (_x15 : ¬ p false 2 6) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h1 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h4 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h5 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h7 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h8 : ¬ p true 1 4 := fun t => c467 h _x27 _x25 t h6 h7 h4
  have h9 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h8)
  have h10 : p false 1 6 := Classical.byContradiction (fun t => c14303 h t _x14 h0 _x20 _x13 _x5 _x25 _x21 _x10 _x27 h5 _x8 _x7)
  have h11 : ¬ p true 4 5 := fun t => c14304 h t h7 _x22 _x24 h2 h3 _x25 h4 _x27 _x37 h6
  have h12 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h11)
  have h13 : ¬ p false 3 6 := fun t => c538 h _x5 h0 h10 t h5 h12
  have h14 : p false 0 2 := Classical.byContradiction (fun t => c14088 h _x14 h9 _x13 h12 _x20 t h0 _x21 _x5 h5 _x8 _x7)
  exact c5002 h h13 _x20 _x14 _x15 h1 h14 h0
theorem c14306 (_x2 : p false 0 2) (_x18 : p false 3 6) (_x11 : ¬ p false 1 6) (_x14 : p false 2 5) (_x1 : p false 0 1) (_x3 : p false 0 3) (_x13 : ¬ p false 2 4) (_x21 : ¬ p false 5 6) (_x10 : p false 1 5) (_x15 : ¬ p false 2 6) (_x16 : p false 3 4) (_x8 : p false 1 3) : False := by
  have h0 : ¬ p false 0 4 := fun t => c98 h t _x2 _x14 _x10 _x8 _x16
  have h1 : ¬ p false 1 4 := fun t => c100 h _x3 _x2 _x14 _x10 t _x16
  have h2 : ¬ p false 4 5 := fun t => c40 h _x2 _x1 _x8 _x16 t _x14
  have h3 : ¬ p false 0 6 := fun t => c330 h t _x2 _x14 _x10 _x8 _x18
  exact c1830 h h0 h1 _x13 h2 h3 _x11 _x15 _x21
theorem c14307 (_x18 : p false 3 6) (_x11 : ¬ p false 1 6) (_x21 : ¬ p false 5 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c14206 h t _x21 _x37 _x29 _x7)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h3 : ¬ p false 2 4 := fun t => c14280 h t _x21 _x37 _x29 _x7
  have h4 : p true 2 4 := Classical.byContradiction (fun t => c13 h h3 t)
  have h5 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h6 : ¬ p true 0 5 := fun t => c477 h t h0 h4 h1 h5 h2
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h8 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h9 : ¬ p false 2 6 := fun t => c13889 h t _x37 _x29 _x7
  have h10 : p false 1 5 := Classical.byContradiction (fun t => c14110 h t _x37 _x29 _x7)
  have h11 : p false 0 5 := Classical.byContradiction (fun t => c14269 h t _x21 _x37 _x29 _x7)
  have h12 : ¬ p false 4 6 := fun t => c14294 h t _x21 _x37 _x29 _x7
  have h13 : ¬ p true 0 3 := fun t => c14301 h t _x21 _x37 _x29 _x7
  have h14 : p true 2 6 := Classical.byContradiction (fun t => c15 h h9 t)
  have h15 : p true 4 6 := Classical.byContradiction (fun t => c20 h h12 t)
  have h16 : ¬ p true 0 1 := fun t => c14302 h t h13 h15 h4 h11 h0 h2 h10 h14 _x37 _x29 h1
  have h17 : p false 2 5 := Classical.byContradiction (fun t => c14305 h t h16 h13 h12 h3 h11 h0 _x21 h10 h9 h8 _x37 h7 _x7)
  have h18 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h16)
  have h19 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h13)
  have h20 : ¬ p true 1 5 := fun t => c475 h h8 h0 h4 h1 t h2
  have h21 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h22 : ¬ p false 0 2 := fun t => c14306 h t _x18 _x11 h17 h18 h19 h3 _x21 h10 h9 h21 h7
  have h23 : p true 0 2 := Classical.byContradiction (fun t => c2 h h22 t)
  have h24 : ¬ p true 4 5 := fun t => c441 h h0 h23 h1 h5 h2 t
  have h25 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h24)
  have h26 : ¬ p false 0 6 := fun t => c530 h t h18 h10 h25 h21 _x18
  have h27 : p false 2 3 := Classical.byContradiction (fun t => c1584 h h22 _x7 t h3 h26 _x11 h12 _x21)
  have h28 : ¬ p false 1 4 := fun t => c50 h h11 h18 t h21 h27 h17
  have h29 : p true 1 4 := Classical.byContradiction (fun t => c9 h h28 t)
  have h30 : ¬ p true 2 5 := fun t => c467 h h8 h0 h29 h1 t h2
  have h31 : ¬ p true 3 6 := fun t => c13666 h h29 h6 h2 h13 t h23 h0 h20 h5 h8 _x37 _x29 h1
  exact c1701 h h13 _x29 _x37 h31 h6 h20 h30 h24
theorem c14308 (_x40 : p true 4 5) (_x18 : ¬ p false 3 6) (_x11 : ¬ p false 1 6) (_x14 : p false 2 5) (_x1 : p false 0 1) (_x3 : p false 0 3) (_x20 : ¬ p false 4 6) (_x13 : ¬ p false 2 4) (_x25 : p true 0 4) (_x21 : ¬ p false 5 6) (_x10 : p false 1 5) (_x15 : ¬ p false 2 6) (_x16 : p false 3 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h1 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h3 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h6 : ¬ p true 0 2 := fun t => c441 h _x25 t h5 h1 h3 _x40
  have h7 : ¬ p true 3 5 := fun t => c759 h h1 h5 h2 _x40 t h0
  have h8 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h6)
  have h9 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h7)
  have h10 : ¬ p false 0 4 := fun t => c98 h t h8 _x14 _x10 _x8 _x16
  have h11 : ¬ p false 1 4 := fun t => c100 h _x3 h8 _x14 _x10 t _x16
  have h12 : p false 0 6 := Classical.byContradiction (fun t => c14293 h h8 _x18 _x14 h10 _x1 _x3 t _x13 _x21 _x10 _x15 _x16 _x8)
  have h13 : ¬ p false 2 3 := fun t => c12538 h _x16 _x18 _x15 _x11 h9 h11 _x21 t h10 h8 _x10 _x1
  exact c12550 h _x18 h4 h11 _x16 h13 _x25 _x10 _x1 _x20 _x7 h12
theorem c14309 (_x11 : ¬ p false 1 6) (_x21 : ¬ p false 5 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h2 : ¬ p false 2 6 := fun t => c13889 h t _x37 _x29 _x7
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c14110 h t _x37 _x29 _x7)
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c14206 h t _x21 _x37 _x29 _x7)
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c14269 h t _x21 _x37 _x29 _x7)
  have h6 : ¬ p false 2 4 := fun t => c14280 h t _x21 _x37 _x29 _x7
  have h7 : ¬ p false 4 6 := fun t => c14294 h t _x21 _x37 _x29 _x7
  have h8 : ¬ p true 0 3 := fun t => c14301 h t _x21 _x37 _x29 _x7
  have h9 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h10 : p true 2 6 := Classical.byContradiction (fun t => c15 h h2 t)
  have h11 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h12 : p true 2 4 := Classical.byContradiction (fun t => c13 h h6 t)
  have h13 : p true 4 6 := Classical.byContradiction (fun t => c20 h h7 t)
  have h14 : ¬ p true 0 1 := fun t => c14302 h t h8 h13 h12 h5 h4 h11 h3 h10 _x37 _x29 h9
  have h15 : p false 2 5 := Classical.byContradiction (fun t => c14305 h t h14 h8 h7 h6 h5 h4 _x21 h3 h2 h1 _x37 h0 _x7)
  have h16 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h14)
  have h17 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h8)
  have h18 : ¬ p true 1 5 := fun t => c475 h h1 h4 h12 h9 t h11
  have h19 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h20 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h21 : ¬ p true 0 5 := fun t => c477 h t h4 h12 h9 h20 h11
  have h22 : ¬ p false 3 6 := fun t => c14307 h t _x11 _x21 _x37 _x29 _x7
  have h23 : p true 3 6 := Classical.byContradiction (fun t => c18 h h22 t)
  have h24 : ¬ p true 4 5 := fun t => c14308 h t h22 _x11 h15 h16 h17 h7 h6 h4 _x21 h3 h2 h19 h0 _x7
  have h25 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h24)
  have h26 : ¬ p false 0 2 := fun t => c40 h t h16 h0 h19 h25 h15
  have h27 : p true 0 2 := Classical.byContradiction (fun t => c2 h h26 t)
  have h28 : p false 2 3 := Classical.byContradiction (fun t => c1582 h h26 _x7 t h6 _x11 h22 h7 _x21)
  have h29 : ¬ p true 1 4 := fun t => c13666 h t h21 h11 h8 h23 h27 h4 h18 h20 h1 _x37 _x29 h9
  have h30 : ¬ p false 1 4 := fun t => c50 h h5 h16 t h19 h28 h15
  exact c9 h h30 h29
theorem c14310 (_x18 : p false 3 6) (_x11 : p false 1 6) (_x14 : p false 2 5) (_x22 : ¬ p true 0 1) (_x24 : ¬ p true 0 3) (_x31 : ¬ p true 1 5) (_x5 : p false 0 5) (_x25 : p true 0 4) (_x42 : p true 5 6) (_x10 : p false 1 5) (_x36 : p true 2 6) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x28 : p true 1 2) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h1 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h3 : ¬ p false 4 5 := fun t => c538 h _x5 h0 _x11 _x18 h2 t
  have h4 : ¬ p false 2 3 := fun t => c302 h _x5 h0 _x11 _x18 t _x14
  have h5 : ¬ p false 0 2 := fun t => c332 h h1 t _x14 _x10 _x11 _x18
  have h6 : p true 4 5 := Classical.byContradiction (fun t => c19 h h3 t)
  have h7 : p true 2 3 := Classical.byContradiction (fun t => c12 h h4 t)
  have h8 : p true 0 2 := Classical.byContradiction (fun t => c2 h h5 t)
  have h9 : ¬ p true 3 5 := fun t => c725 h _x27 _x25 h6 t h7 _x36
  have h10 : ¬ p true 3 6 := fun t => c633 h _x25 h8 h7 t _x42 h6
  have h11 : ¬ p true 1 6 := fun t => c441 h _x25 h8 _x28 t _x42 h6
  have h12 : ¬ p true 1 4 := fun t => c431 h _x27 h8 _x28 t h6 _x42
  exact c1243 h _x22 h12 _x31 h11 _x24 _x37 h9 h10
theorem c14313 (_x9 : p false 1 4) (_x40 : p true 4 5) (_x39 : p true 3 6) (_x14 : p false 2 5) (_x1 : p false 0 1) (_x3 : p false 0 3) (_x5 : p false 0 5) (_x25 : p true 0 4) (_x42 : p true 5 6) (_x10 : p false 1 5) (_x16 : p false 3 4) : False := by
  have h0 : ¬ p false 2 3 := fun t => c50 h _x5 _x1 _x9 _x16 t _x14
  have h1 : ¬ p false 0 2 := fun t => c100 h _x3 t _x14 _x10 _x9 _x16
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c12 h h0 t)
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c2 h h1 t)
  exact c633 h _x25 h3 h2 _x39 _x42 _x40
theorem c14314 (_x40 : p true 4 5) (_x18 : ¬ p false 3 6) (_x11 : p false 1 6) (_x14 : p false 2 5) (_x1 : p false 0 1) (_x3 : p false 0 3) (_x41 : p true 4 6) (_x13 : ¬ p false 2 4) (_x5 : p false 0 5) (_x25 : p true 0 4) (_x21 : ¬ p false 5 6) (_x10 : p false 1 5) (_x15 : ¬ p false 2 6) (_x27 : p true 0 6) (_x16 : p false 3 4) (_x8 : p false 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h1 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h2 : ¬ p false 1 4 := fun t => c14313 h t _x40 h0 _x14 _x1 _x3 _x5 _x25 h1 _x10 _x16
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c9 h h2 t)
  have h4 : ¬ p true 3 5 := fun t => c2371 h h3 _x27 t h0 _x40 _x41 h1
  have h5 : ¬ p true 2 3 := fun t => c753 h h3 _x28 t h0 h1 _x40
  have h6 : ¬ p true 0 2 := fun t => c431 h _x27 t _x28 h3 _x40 h1
  have h7 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h4)
  have h8 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h5)
  have h9 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h6)
  have h10 : ¬ p false 0 6 := fun t => c334 h t h9 _x14 h7 _x8 _x11
  have h11 : ¬ p false 0 4 := fun t => c58 h t _x1 _x10 _x14 h8 _x16
  exact c14293 h h9 _x18 _x14 h11 _x1 _x3 h10 _x13 _x21 _x10 _x15 _x16 _x8
theorem c14315 (_x21 : ¬ p false 5 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c14110 h t _x37 _x29 _x7)
  have h1 : ¬ p false 2 6 := fun t => c13889 h t _x37 _x29 _x7
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h h1 t)
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h4 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h7 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h8 : p true 0 4 := Classical.byContradiction (fun t => c14206 h t _x21 _x37 _x29 _x7)
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c14269 h t _x21 _x37 _x29 _x7)
  have h10 : ¬ p false 2 4 := fun t => c14280 h t _x21 _x37 _x29 _x7
  have h11 : p true 2 4 := Classical.byContradiction (fun t => c13 h h10 t)
  have h12 : ¬ p true 1 5 := fun t => c475 h h3 h8 h11 h6 t h7
  have h13 : ¬ p false 4 6 := fun t => c14294 h t _x21 _x37 _x29 _x7
  have h14 : p true 4 6 := Classical.byContradiction (fun t => c20 h h13 t)
  have h15 : ¬ p true 0 3 := fun t => c14301 h t _x21 _x37 _x29 _x7
  have h16 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h15)
  have h17 : ¬ p true 0 1 := fun t => c14302 h t h15 h14 h11 h9 h8 h7 h0 h2 _x37 _x29 h6
  have h18 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h17)
  have h19 : p false 2 5 := Classical.byContradiction (fun t => c14305 h t h17 h15 h13 h10 h9 h8 _x21 h0 h1 h3 _x37 h5 _x7)
  have h20 : p false 1 6 := Classical.byContradiction (fun t => c14309 h t _x21 _x37 _x29 _x7)
  have h21 : ¬ p false 3 6 := fun t => c14310 h t h20 h19 h17 h15 h12 h9 h8 h7 h0 h2 h3 _x37 h6
  have h22 : p true 3 6 := Classical.byContradiction (fun t => c18 h h21 t)
  have h23 : ¬ p true 4 5 := fun t => c14314 h t h21 h20 h19 h18 h16 h14 h10 h9 h8 _x21 h0 h1 h3 h4 h5 h6
  have h24 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h23)
  have h25 : ¬ p false 0 2 := fun t => c40 h t h18 h5 h4 h24 h19
  have h26 : ¬ p false 0 6 := fun t => c620 h t h9 h24 h4 h5 h20
  have h27 : p false 2 3 := Classical.byContradiction (fun t => c1583 h h25 _x7 t h10 h26 h21 h13 _x21)
  have h28 : ¬ p false 1 4 := fun t => c50 h h9 h18 t h4 h27 h19
  have h29 : p true 1 4 := Classical.byContradiction (fun t => c9 h h28 t)
  have h30 : ¬ p true 2 5 := fun t => c467 h h3 h8 h29 h6 t h7
  have h31 : ¬ p true 0 5 := fun t => c469 h t h8 h29 h6 h2 h7
  have h32 : ¬ p true 2 3 := fun t => c251 h h3 h8 h29 h6 t h22
  exact c1711 h h15 _x29 h32 _x37 h31 h12 h30 h23
theorem c14316 (_x1 : p false 0 1) (_x20 : p false 4 6) (_x42 : p true 5 6) (_x28 : p true 1 2) (_x26 : p true 0 5) (_x24 : p true 0 3) (_x25 : ¬ p true 0 4) (_x10 : p false 1 5) (_x36 : p true 2 6) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) : False := by
  have h0 : ¬ p true 2 4 := fun t => c14140 h _x24 t _x1 _x20 _x26 _x25 _x42 _x10 _x36 _x27 _x37 _x29 _x28
  exact c14133 h _x24 h0 _x1 _x20 _x26 _x25 _x42 _x10 _x36 _x27 _x37 _x29 _x28
theorem c14317 (_x13 : p false 2 4) (_x1 : ¬ p false 0 1) (_x3 : ¬ p false 0 3) (_x20 : p false 4 6) (_x42 : p true 5 6) (_x6 : ¬ p false 0 6) (_x5 : ¬ p false 0 5) (_x24 : p true 0 3) (_x21 : p false 5 6) (_x10 : p false 1 5) (_x15 : ¬ p false 2 6) (_x16 : p false 3 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : ¬ p false 2 3 := fun t => c792 h _x10 _x8 t _x13 _x20 _x21
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c12 h h2 t)
  have h4 : p false 2 5 := Classical.byContradiction (fun t => c924 h _x1 _x3 _x5 _x6 _x7 h2 t _x15)
  have h5 : ¬ p true 1 6 := fun t => c357 h h0 _x24 h3 h1 t _x42
  have h6 : ¬ p false 1 6 := fun t => c802 h t _x8 _x16 _x13 h4 _x21
  exact c11 h h6 h5
theorem c14318 (_x20 : p false 4 6) (_x42 : p true 5 6) (_x25 : ¬ p true 0 4) (_x5 : ¬ p false 0 5) (_x24 : p true 0 3) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c14110 h t _x37 _x29 _x7)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : p false 5 6 := Classical.byContradiction (fun t => c14315 h t _x37 _x29 _x7)
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h4 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h5 : ¬ p false 0 6 := fun t => c594 h t h4 h3 h1 h0 h2
  have h6 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h7 : ¬ p false 2 6 := fun t => c13889 h t _x37 _x29 _x7
  have h8 : p true 2 6 := Classical.byContradiction (fun t => c15 h h7 t)
  have h9 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h10 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h11 : ¬ p false 0 3 := fun t => c556 h h4 t h1 h0 h2 _x20
  have h12 : ¬ p false 0 1 := fun t => c14316 h t _x20 _x42 h10 h6 _x24 _x25 h0 h8 h9 _x37 _x29
  have h13 : p true 0 1 := Classical.byContradiction (fun t => c1 h h12 t)
  have h14 : ¬ p false 2 4 := fun t => c14317 h t h12 h11 _x20 _x42 h5 _x5 _x24 h2 h0 h7 h3 h1 _x7
  have h15 : p true 2 4 := Classical.byContradiction (fun t => c13 h h14 t)
  have h16 : p false 2 5 := Classical.byContradiction (fun t => c923 h h12 h11 _x5 h5 _x7 h14 t h7)
  have h17 : p false 2 3 := Classical.byContradiction (fun t => c925 h h12 h11 _x5 h5 _x7 t h14 h7)
  have h18 : ¬ p true 1 4 := fun t => c397 h h6 h13 t h15 h8 _x42
  have h19 : ¬ p false 1 4 := fun t => c796 h t h1 h17 h16 h2 _x20
  exact c9 h h19 h18
theorem c14319 (_x14 : ¬ p false 2 5) (_x1 : ¬ p false 0 1) (_x13 : p false 2 4) (_x41 : p true 4 6) (_x42 : p true 5 6) (_x6 : ¬ p false 0 6) (_x4 : p false 0 4) (_x5 : ¬ p false 0 5) (_x24 : p true 0 3) (_x21 : p false 5 6) (_x10 : p false 1 5) (_x15 : ¬ p false 2 6) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h4 : ¬ p true 3 6 := fun t => c269 h _x24 h0 h2 h3 _x42 t
  have h5 : ¬ p true 1 4 := fun t => c495 h _x27 h1 h3 h2 t _x41
  have h6 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h4)
  have h7 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h5)
  have h8 : ¬ p false 2 3 := fun t => c828 h _x10 h7 _x13 t h6 _x21
  have h9 : ¬ p false 0 3 := fun t => c584 h _x4 t h6 _x21 _x10 h7
  exact c924 h _x1 h9 _x5 _x6 _x7 h8 _x14 _x15
theorem c14320 (_x1 : ¬ p false 0 1) (_x13 : p false 2 4) (_x20 : ¬ p false 4 6) (_x42 : p true 5 6) (_x4 : p false 0 4) (_x5 : ¬ p false 0 5) (_x24 : p true 0 3) (_x21 : p false 5 6) (_x10 : p false 1 5) (_x15 : ¬ p false 2 6) (_x27 : p true 0 6) (_x16 : p false 3 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h1 : ¬ p false 0 6 := fun t => c594 h t _x4 _x16 _x8 _x10 _x21
  have h2 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : p false 2 5 := Classical.byContradiction (fun t => c14319 h t _x1 _x13 h0 _x42 h1 _x4 _x5 _x24 _x21 _x10 _x15 _x27 _x7)
  have h5 : ¬ p false 1 6 := fun t => c802 h t _x8 _x16 _x13 h4 _x21
  have h6 : ¬ p false 0 2 := fun t => c98 h _x4 t h4 _x10 _x8 _x16
  have h7 : ¬ p false 0 3 := fun t => c112 h _x4 t _x8 _x10 h4 _x13
  have h8 : p true 0 2 := Classical.byContradiction (fun t => c2 h h6 t)
  have h9 : p false 3 6 := Classical.byContradiction (fun t => c1131 h _x1 h6 h7 _x5 h5 _x15 t _x20)
  have h10 : ¬ p true 1 4 := fun t => c433 h h2 h8 h3 t h0 _x42
  have h11 : ¬ p false 1 4 := fun t => c824 h t _x8 h9 _x21 h4 _x13
  exact c9 h h11 h10
theorem c14321 (_x1 : p false 0 1) (_x20 : ¬ p false 4 6) (_x42 : p true 5 6) (_x25 : ¬ p true 0 4) (_x5 : ¬ p false 0 5) (_x24 : p true 0 3) (_x21 : p false 5 6) (_x10 : p false 1 5) (_x15 : ¬ p false 2 6) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h2 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h4 : ¬ p false 3 6 := fun t => c534 h h1 _x1 _x10 _x21 t h3
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c14152 h t _x24 _x1 _x20 _x5 _x25 _x42 _x10 _x15 _x27 _x37 _x29 _x28)
  have h6 : p true 3 6 := Classical.byContradiction (fun t => c18 h h4 t)
  have h7 : ¬ p true 2 3 := fun t => c673 h h2 _x24 t h5 h0 _x42
  have h8 : ¬ p true 2 5 := fun t => c703 h h2 _x24 h6 h0 h5 t
  have h9 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h7)
  have h10 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h8)
  exact c58 h h1 _x1 _x10 h10 h9 h3
theorem c14322 (_x42 : p true 5 6) (_x25 : ¬ p true 0 4) (_x5 : ¬ p false 0 5) (_x24 : p true 0 3) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h2 : p false 5 6 := Classical.byContradiction (fun t => c14315 h t _x37 _x29 _x7)
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c14110 h t _x37 _x29 _x7)
  have h4 : ¬ p false 2 6 := fun t => c13889 h t _x37 _x29 _x7
  have h5 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h6 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h8 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h9 : ¬ p false 4 6 := fun t => c14318 h t _x42 _x25 _x5 _x24 _x37 _x29 _x7
  have h10 : p true 4 6 := Classical.byContradiction (fun t => c20 h h9 t)
  have h11 : ¬ p false 0 1 := fun t => c14321 h t h9 _x42 _x25 _x5 _x24 h2 h3 h4 h5 _x37 _x29 h8
  have h12 : p true 0 1 := Classical.byContradiction (fun t => c1 h h11 t)
  have h13 : ¬ p false 2 4 := fun t => c14320 h h11 t h9 _x42 h0 _x5 _x24 h2 h3 h4 h5 h6 h7 _x7
  have h14 : ¬ p true 2 4 := fun t => c385 h h1 h12 h8 t h10 _x42
  exact c13 h h13 h14
theorem c14323 (_x34 : ¬ p true 2 4) (_x35 : ¬ p true 2 5) (_x31 : ¬ p true 1 5) (_x38 : ¬ p true 3 5) (_x33 : p true 2 3) (_x42 : ¬ p true 5 6) (_x25 : ¬ p true 0 4) (_x24 : p true 0 3) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x28 : p true 1 2) : False := by
  have h0 : p true 4 6 := Classical.byContradiction (fun t => c1792 h _x25 _x34 _x37 t _x31 _x35 _x38 _x42)
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c1807 h _x25 t _x34 _x37 _x31 _x35 _x38 _x42)
  exact c235 h _x27 _x24 _x33 _x28 h1 h0
theorem c14324 (_x1 : ¬ p false 0 1) (_x13 : p false 2 4) (_x20 : p false 4 6) (_x25 : ¬ p true 0 4) (_x5 : ¬ p false 0 5) (_x24 : p true 0 3) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c14315 h t _x37 _x29 _x7)
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c14110 h t _x37 _x29 _x7)
  have h3 : ¬ p false 2 3 := fun t => c792 h h2 h0 t _x13 _x20 h1
  have h4 : p true 2 3 := Classical.byContradiction (fun t => c12 h h3 t)
  have h5 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h6 : ¬ p false 0 3 := fun t => c556 h h5 t h0 h2 h1 _x20
  have h7 : ¬ p true 5 6 := fun t => c14322 h t _x25 _x5 _x24 _x37 _x29 _x7
  have h8 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h9 : ¬ p false 0 6 := fun t => c594 h t h5 h8 h0 h2 h1
  have h10 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h11 : ¬ p false 2 6 := fun t => c13889 h t _x37 _x29 _x7
  have h12 : p true 2 6 := Classical.byContradiction (fun t => c15 h h11 t)
  have h13 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h14 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h15 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h16 : p false 2 5 := Classical.byContradiction (fun t => c924 h _x1 h6 _x5 h9 _x7 h3 t h11)
  have h17 : ¬ p false 3 6 := fun t => c822 h h2 h0 t _x20 _x13 h16
  have h18 : ¬ p false 1 6 := fun t => c802 h t h0 h8 _x13 h16 h1
  have h19 : p true 3 6 := Classical.byContradiction (fun t => c18 h h17 t)
  have h20 : p true 1 6 := Classical.byContradiction (fun t => c11 h h18 t)
  have h21 : ¬ p true 3 5 := fun t => c271 h h10 h15 h14 h12 h19 t
  have h22 : ¬ p true 1 5 := fun t => c369 h h10 _x24 h19 h12 h14 t
  have h23 : ¬ p true 2 5 := fun t => c303 h h10 h15 h20 h19 h4 t
  have h24 : p true 2 4 := Classical.byContradiction (fun t => c14323 h t h23 h22 h21 h4 h7 _x25 _x24 h13 _x37 h14)
  have h25 : ¬ p true 4 6 := fun t => c13615 h t h24 h7 h10 _x24 h15 h20 h13 _x37 _x29 h14
  have h26 : ¬ p true 1 4 := fun t => c167 h h13 h15 t h24 h4 h19
  exact c1797 h _x25 h26 _x37 h25 h22 h23 h21 h7
theorem c14325 (_x13 : p false 2 4) (_x20 : p false 4 6) (_x25 : ¬ p true 0 4) (_x5 : ¬ p false 0 5) (_x24 : p true 0 3) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h2 : p false 5 6 := Classical.byContradiction (fun t => c14315 h t _x37 _x29 _x7)
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c14110 h t _x37 _x29 _x7)
  have h4 : ¬ p false 2 6 := fun t => c13889 h t _x37 _x29 _x7
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c15 h h4 t)
  have h6 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h7 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h9 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h10 : ¬ p false 2 3 := fun t => c792 h h3 h8 t _x13 _x20 h2
  have h11 : p true 2 3 := Classical.byContradiction (fun t => c12 h h10 t)
  have h12 : p false 0 1 := Classical.byContradiction (fun t => c14324 h t _x13 _x20 _x25 _x5 _x24 _x37 _x29 _x7)
  have h13 : ¬ p false 3 6 := fun t => c534 h h0 h12 h3 h2 t h7
  have h14 : ¬ p false 0 2 := fun t => c416 h t h12 h3 h2 _x20 _x13
  have h15 : ¬ p false 3 5 := fun t => c508 h h0 h12 h8 t h2 _x20
  have h16 : p true 3 6 := Classical.byContradiction (fun t => c18 h h13 t)
  have h17 : p true 0 2 := Classical.byContradiction (fun t => c2 h h14 t)
  have h18 : p true 3 5 := Classical.byContradiction (fun t => c17 h h15 t)
  have h19 : ¬ p true 1 5 := fun t => c369 h h1 _x24 h16 h5 h9 t
  have h20 : ¬ p true 0 1 := fun t => c271 h h1 t h9 h5 h16 h18
  have h21 : ¬ p true 1 6 := fun t => c319 h h1 h17 h9 t h16 h18
  have h22 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h21)
  have h23 : p true 2 4 := Classical.byContradiction (fun t => c13442 h t h11 _x25 h19 h20 h16 h1 h21 h17 _x37 _x29)
  have h24 : ¬ p false 2 5 := fun t => c802 h h22 h8 h7 _x13 t h2
  have h25 : ¬ p true 2 5 := fun t => c14138 h h18 h20 t _x24 h23 _x25 h5 h6 _x37 _x29 h9
  exact c14 h h24 h25
theorem c14326 (_x1 : ¬ p false 0 1) (_x20 : p false 4 6) (_x25 : ¬ p true 0 4) (_x5 : ¬ p false 0 5) (_x24 : p true 0 3) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 2 4 := fun t => c14325 h t _x20 _x25 _x5 _x24 _x37 _x29 _x7
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c13 h h0 t)
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : p false 5 6 := Classical.byContradiction (fun t => c14315 h t _x37 _x29 _x7)
  have h5 : p false 1 5 := Classical.byContradiction (fun t => c14110 h t _x37 _x29 _x7)
  have h6 : ¬ p false 0 3 := fun t => c556 h h2 t h3 h5 h4 _x20
  have h7 : ¬ p true 5 6 := fun t => c14322 h t _x25 _x5 _x24 _x37 _x29 _x7
  have h8 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h9 : ¬ p false 0 6 := fun t => c594 h t h2 h8 h3 h5 h4
  have h10 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h11 : ¬ p false 2 6 := fun t => c13889 h t _x37 _x29 _x7
  have h12 : p true 2 6 := Classical.byContradiction (fun t => c15 h h11 t)
  have h13 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h14 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h15 : p false 2 5 := Classical.byContradiction (fun t => c923 h _x1 h6 _x5 h9 _x7 h0 t h11)
  have h16 : p false 2 3 := Classical.byContradiction (fun t => c925 h _x1 h6 _x5 h9 _x7 t h0 h11)
  have h17 : ¬ p false 0 2 := fun t => c98 h h2 t h15 h5 h3 h8
  have h18 : ¬ p false 1 4 := fun t => c796 h t h3 h16 h15 h4 _x20
  have h19 : ¬ p false 1 6 := fun t => c850 h t h5 h15 h16 h8 _x20
  have h20 : p true 0 2 := Classical.byContradiction (fun t => c2 h h17 t)
  have h21 : p true 1 4 := Classical.byContradiction (fun t => c9 h h18 t)
  have h22 : p true 1 6 := Classical.byContradiction (fun t => c11 h h19 t)
  have h23 : ¬ p true 1 5 := fun t => c493 h h13 h10 t h21 h1 h12
  have h24 : ¬ p true 4 5 := fun t => c459 h h10 h20 h12 h22 h21 t
  have h25 : ¬ p true 3 6 := fun t => c169 h _x24 h14 h21 h1 h12 t
  have h26 : ¬ p true 2 5 := fun t => c497 h h13 h10 t h1 h21 h22
  have h27 : ¬ p true 2 3 := fun t => c239 h h13 _x24 t h1 h21 h22
  exact c1687 h _x29 h27 _x37 h25 h23 h26 h24 h7
theorem c14327 (_x20 : p false 4 6) (_x25 : ¬ p true 0 4) (_x5 : ¬ p false 0 5) (_x24 : p true 0 3) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h2 : p false 5 6 := Classical.byContradiction (fun t => c14315 h t _x37 _x29 _x7)
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c14110 h t _x37 _x29 _x7)
  have h4 : ¬ p false 2 6 := fun t => c13889 h t _x37 _x29 _x7
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c15 h h4 t)
  have h6 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h7 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h9 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h10 : ¬ p false 2 4 := fun t => c14325 h t _x20 _x25 _x5 _x24 _x37 _x29 _x7
  have h11 : p true 2 4 := Classical.byContradiction (fun t => c13 h h10 t)
  have h12 : p false 0 1 := Classical.byContradiction (fun t => c14326 h t _x20 _x25 _x5 _x24 _x37 _x29 _x7)
  have h13 : ¬ p false 3 6 := fun t => c534 h h0 h12 h3 h2 t h7
  have h14 : ¬ p false 3 5 := fun t => c508 h h0 h12 h8 t h2 _x20
  have h15 : p true 3 6 := Classical.byContradiction (fun t => c18 h h13 t)
  have h16 : p true 3 5 := Classical.byContradiction (fun t => c17 h h14 t)
  have h17 : ¬ p true 1 5 := fun t => c369 h h1 _x24 h15 h5 h9 t
  have h18 : ¬ p true 4 5 := fun t => c699 h h1 _x24 h15 h5 h11 t
  have h19 : ¬ p true 0 1 := fun t => c271 h h1 t h9 h5 h15 h16
  have h20 : ¬ p true 2 5 := fun t => c14138 h h16 h19 t _x24 h11 _x25 h5 h6 _x37 _x29 h9
  have h21 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h20)
  have h22 : ¬ p false 2 3 := fun t => c58 h h0 h12 h3 h21 t h7
  have h23 : p true 2 3 := Classical.byContradiction (fun t => c12 h h22 t)
  have h24 : ¬ p true 1 6 := fun t => c381 h h6 h1 h16 h23 h9 t
  have h25 : ¬ p true 4 6 := fun t => c735 h h6 h1 h16 h23 h11 t
  exact c1293 h h19 _x29 h17 h24 _x25 _x37 h18 h25
theorem c14328 (_x18 : p false 3 6) (_x9 : p false 1 4) (_x14 : ¬ p false 2 5) (_x1 : ¬ p false 0 1) (_x13 : p false 2 4) (_x6 : ¬ p false 0 6) (_x4 : p false 0 4) (_x5 : ¬ p false 0 5) (_x21 : p false 5 6) (_x10 : p false 1 5) (_x15 : ¬ p false 2 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 2 3 := fun t => c828 h _x10 _x9 _x13 t _x18 _x21
  have h1 : ¬ p false 0 3 := fun t => c584 h _x4 t _x18 _x21 _x10 _x9
  exact c924 h _x1 h1 _x5 _x6 _x7 h0 _x14 _x15
theorem c14329 (_x14 : ¬ p false 2 5) (_x1 : ¬ p false 0 1) (_x13 : p false 2 4) (_x41 : p true 4 6) (_x4 : p false 0 4) (_x5 : ¬ p false 0 5) (_x24 : p true 0 3) (_x21 : p false 5 6) (_x10 : p false 1 5) (_x15 : ¬ p false 2 6) (_x27 : p true 0 6) (_x16 : p false 3 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h4 : ¬ p true 4 5 := fun t => c391 h h2 h3 h1 h0 _x41 t
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h4)
  have h6 : ¬ p false 0 6 := fun t => c594 h t _x4 _x16 _x8 _x10 _x21
  have h7 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h8 : ¬ p true 1 4 := fun t => c495 h _x27 h2 h7 h1 t _x41
  have h9 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h8)
  have h10 : ¬ p false 3 6 := fun t => c14328 h t h9 _x14 _x1 _x13 h6 _x4 _x5 _x21 _x10 _x15 _x7
  have h11 : p true 3 6 := Classical.byContradiction (fun t => c18 h h10 t)
  have h12 : ¬ p true 3 5 := fun t => c271 h h2 h3 h1 h0 h11 t
  have h13 : ¬ p true 1 6 := fun t => c367 h h2 _x24 h11 t h1 h7
  have h14 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h12)
  have h15 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h13)
  have h16 : ¬ p false 0 3 := fun t => c560 h _x4 t _x8 h15 _x21 h5
  have h17 : ¬ p false 2 3 := fun t => c790 h h15 _x8 t _x13 h5 _x21
  exact c13963 h _x4 h16 _x14 h17 _x21 h14 h5 h15 _x5 _x15 _x16 _x8 _x7
theorem c14330 (_x1 : ¬ p false 0 1) (_x13 : p false 2 4) (_x25 : ¬ p true 0 4) (_x5 : ¬ p false 0 5) (_x24 : p true 0 3) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 4 6 := fun t => c14327 h t _x25 _x5 _x24 _x37 _x29 _x7
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c20 h h0 t)
  have h2 : ¬ p true 5 6 := fun t => c14322 h t _x25 _x5 _x24 _x37 _x29 _x7
  have h3 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h4 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h5 : p false 5 6 := Classical.byContradiction (fun t => c14315 h t _x37 _x29 _x7)
  have h6 : p false 1 5 := Classical.byContradiction (fun t => c14110 h t _x37 _x29 _x7)
  have h7 : ¬ p false 2 6 := fun t => c13889 h t _x37 _x29 _x7
  have h8 : p true 2 6 := Classical.byContradiction (fun t => c15 h h7 t)
  have h9 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h10 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h11 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h12 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h13 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h14 : ¬ p true 4 5 := fun t => c391 h h4 h13 h12 h8 h1 t
  have h15 : p false 2 5 := Classical.byContradiction (fun t => c14329 h t _x1 _x13 h1 h3 _x5 _x24 h5 h6 h7 h9 h10 h11 _x7)
  have h16 : ¬ p false 1 6 := fun t => c802 h t h11 h10 _x13 h15 h5
  have h17 : ¬ p false 0 2 := fun t => c98 h h3 t h15 h6 h11 h10
  have h18 : ¬ p false 0 3 := fun t => c112 h h3 t h11 h6 h15 _x13
  have h19 : p true 0 2 := Classical.byContradiction (fun t => c2 h h17 t)
  have h20 : p false 3 6 := Classical.byContradiction (fun t => c1131 h _x1 h17 h18 _x5 h16 h7 t h0)
  have h21 : ¬ p false 1 4 := fun t => c824 h t h11 h20 h5 h15 _x13
  have h22 : p true 1 4 := Classical.byContradiction (fun t => c9 h h21 t)
  have h23 : ¬ p true 1 5 := fun t => c463 h h4 h19 h8 h1 h22 t
  have h24 : ¬ p true 3 6 := fun t => c197 h _x24 h19 h12 h22 h1 t
  have h25 : ¬ p true 2 3 := fun t => c235 h h9 _x24 t h12 h22 h1
  have h26 : ¬ p true 2 5 := fun t => c495 h h9 h4 t h12 h22 h1
  exact c1687 h _x29 h25 _x37 h24 h23 h26 h14 h2
theorem c14331 (_x14 : ¬ p false 2 5) (_x18 : ¬ p false 3 6) (_x1 : p false 0 1) (_x13 : p false 2 4) (_x20 : ¬ p false 4 6) (_x6 : ¬ p false 0 6) (_x25 : ¬ p true 0 4) (_x5 : ¬ p false 0 5) (_x24 : p true 0 3) (_x21 : p false 5 6) (_x15 : ¬ p false 2 6) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h2 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h3 : ¬ p true 1 5 := fun t => c369 h h0 _x24 h2 h1 _x28 t
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h5 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h6 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h8 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h9 : ¬ p true 1 6 := fun t => c367 h h0 _x24 h2 t _x28 h8
  have h10 : ¬ p true 2 4 := fun t => c703 h h0 _x24 h2 h4 t h8
  have h11 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h9)
  have h12 : ¬ p false 3 5 := fun t => c546 h h5 _x1 h11 _x21 t h6
  have h13 : p true 3 5 := Classical.byContradiction (fun t => c17 h h12 t)
  have h14 : p false 4 5 := Classical.byContradiction (fun t => c1868 h _x5 _x14 h12 t _x6 _x15 _x18 _x20)
  have h15 : ¬ p true 0 1 := fun t => c271 h h0 t _x28 h1 h2 h13
  have h16 : ¬ p false 2 3 := fun t => c790 h h11 h7 t _x13 h14 _x21
  have h17 : p true 4 5 := Classical.byContradiction (fun t => c1296 h h15 _x29 h3 h9 _x25 h10 _x37 t)
  have h18 : p true 2 3 := Classical.byContradiction (fun t => c12 h h16 t)
  exact c675 h _x27 _x24 h18 h8 h17 h4
theorem c14332 (_x13 : p false 2 4) (_x25 : ¬ p true 0 4) (_x5 : ¬ p false 0 5) (_x24 : p true 0 3) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 4 6 := fun t => c14327 h t _x25 _x5 _x24 _x37 _x29 _x7
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c14110 h t _x37 _x29 _x7)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : p false 5 6 := Classical.byContradiction (fun t => c14315 h t _x37 _x29 _x7)
  have h4 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h5 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h6 : ¬ p false 0 6 := fun t => c594 h t h5 h4 h2 h1 h3
  have h7 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h8 : ¬ p false 2 6 := fun t => c13889 h t _x37 _x29 _x7
  have h9 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h10 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h11 : p false 0 1 := Classical.byContradiction (fun t => c14330 h t _x13 _x25 _x5 _x24 _x37 _x29 _x7)
  have h12 : ¬ p false 3 6 := fun t => c534 h h5 h11 h1 h3 t h4
  have h13 : p false 2 5 := Classical.byContradiction (fun t => c14331 h t h12 h11 _x13 h0 h6 _x25 _x5 _x24 h3 h8 h9 _x37 _x29 h10)
  have h14 : ¬ p false 1 6 := fun t => c426 h h5 h11 t h3 h13 _x13
  have h15 : ¬ p false 2 3 := fun t => c58 h h5 h11 h1 h13 t h4
  have h16 : ¬ p false 3 5 := fun t => c42 h h5 h11 h2 t h13 _x13
  have h17 : p true 1 6 := Classical.byContradiction (fun t => c11 h h14 t)
  have h18 : p true 2 3 := Classical.byContradiction (fun t => c12 h h15 t)
  have h19 : p true 3 5 := Classical.byContradiction (fun t => c17 h h16 t)
  exact c381 h h9 h7 h19 h18 h10 h17
theorem c14333 (_x1 : ¬ p false 0 1) (_x25 : ¬ p true 0 4) (_x5 : ¬ p false 0 5) (_x24 : p true 0 3) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 4 6 := fun t => c14327 h t _x25 _x5 _x24 _x37 _x29 _x7
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c20 h h0 t)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h4 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h5 : ¬ p false 2 4 := fun t => c14332 h t _x25 _x5 _x24 _x37 _x29 _x7
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c13 h h5 t)
  have h7 : ¬ p true 1 5 := fun t => c491 h h3 h4 t h2 h6 h1
  have h8 : ¬ p true 5 6 := fun t => c14322 h t _x25 _x5 _x24 _x37 _x29 _x7
  have h9 : p false 1 5 := Classical.byContradiction (fun t => c14110 h t _x37 _x29 _x7)
  have h10 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h11 : p false 5 6 := Classical.byContradiction (fun t => c14315 h t _x37 _x29 _x7)
  have h12 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h13 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h14 : ¬ p false 0 6 := fun t => c594 h t h13 h12 h10 h9 h11
  have h15 : ¬ p false 2 6 := fun t => c13889 h t _x37 _x29 _x7
  have h16 : p true 2 6 := Classical.byContradiction (fun t => c15 h h15 t)
  have h17 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h18 : ¬ p true 4 5 := fun t => c391 h h4 h17 h2 h16 h1 t
  have h19 : ¬ p true 3 6 := fun t => c149 h _x24 h17 h2 h6 h1 t
  have h20 : ¬ p true 1 6 := fun t => c13615 h h1 h6 h8 h4 _x24 h17 t h3 _x37 _x29 h2
  have h21 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h18)
  have h22 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h20)
  have h23 : ¬ p false 0 3 := fun t => c560 h h13 t h10 h22 h11 h21
  have h24 : p false 2 5 := Classical.byContradiction (fun t => c923 h _x1 h23 _x5 h14 _x7 h5 t h15)
  have h25 : p false 2 3 := Classical.byContradiction (fun t => c925 h _x1 h23 _x5 h14 _x7 t h5 h15)
  have h26 : ¬ p false 1 4 := fun t => c834 h h22 t h12 h25 h24 h11
  have h27 : p true 1 4 := Classical.byContradiction (fun t => c9 h h26 t)
  have h28 : ¬ p true 2 3 := fun t => c235 h h3 _x24 t h2 h27 h1
  have h29 : ¬ p true 2 5 := fun t => c495 h h3 h4 t h2 h27 h1
  exact c1687 h _x29 h28 _x37 h19 h7 h29 h18 h8
theorem c14334 (_x25 : ¬ p true 0 4) (_x5 : ¬ p false 0 5) (_x24 : p true 0 3) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c14315 h t _x37 _x29 _x7)
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c14110 h t _x37 _x29 _x7)
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h4 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h6 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h7 : ¬ p false 0 6 := fun t => c594 h t h6 h4 h5 h2 h1
  have h8 : ¬ p false 4 6 := fun t => c14327 h t _x25 _x5 _x24 _x37 _x29 _x7
  have h9 : p true 4 6 := Classical.byContradiction (fun t => c20 h h8 t)
  have h10 : ¬ p false 2 4 := fun t => c14332 h t _x25 _x5 _x24 _x37 _x29 _x7
  have h11 : p true 2 4 := Classical.byContradiction (fun t => c13 h h10 t)
  have h12 : p false 0 1 := Classical.byContradiction (fun t => c14333 h t _x25 _x5 _x24 _x37 _x29 _x7)
  have h13 : ¬ p false 3 6 := fun t => c534 h h6 h12 h2 h1 t h4
  have h14 : p true 3 6 := Classical.byContradiction (fun t => c18 h h13 t)
  have h15 : ¬ p true 2 5 := fun t => c703 h h0 _x24 h14 h9 h11 t
  have h16 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h15)
  have h17 : ¬ p false 2 3 := fun t => c58 h h6 h12 h2 h16 t h4
  have h18 : ¬ p false 0 2 := fun t => c98 h h6 t h16 h2 h5 h4
  have h19 : p true 2 3 := Classical.byContradiction (fun t => c12 h h17 t)
  have h20 : p false 1 6 := Classical.byContradiction (fun t => c1586 h h18 _x7 h17 h10 h7 t h13 h8)
  have h21 : ¬ p true 3 5 := fun t => c735 h h3 h0 t h19 h11 h9
  have h22 : ¬ p false 3 5 := fun t => c546 h h6 h12 h20 h1 t h4
  exact c17 h h22 h21
theorem c14336 (_x4 : p false 0 4) (_x14 : ¬ p false 2 5) (_x12 : ¬ p false 2 3) (_x20 : p false 4 6) (_x1 : ¬ p false 0 1) (_x5 : ¬ p false 0 5) (_x21 : p false 5 6) (_x10 : p false 1 5) (_x15 : ¬ p false 2 6) (_x16 : p false 3 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 0 6 := fun t => c594 h t _x4 _x16 _x8 _x10 _x21
  have h1 : ¬ p false 0 3 := fun t => c556 h _x4 t _x8 _x10 _x21 _x20
  exact c924 h _x1 h1 _x5 h0 _x7 _x12 _x14 _x15
theorem c14337 (_x14 : ¬ p false 2 5) (_x12 : ¬ p false 2 3) (_x20 : p false 4 6) (_x1 : ¬ p false 0 1) (_x5 : ¬ p false 0 5) (_x24 : p true 0 3) (_x21 : p false 5 6) (_x10 : p false 1 5) (_x15 : ¬ p false 2 6) (_x16 : p false 3 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : ¬ p false 0 4 := fun t => c14336 h t _x14 _x12 _x20 _x1 _x5 _x21 _x10 _x15 _x16 _x8 _x7
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c919 h _x1 h3 _x5 t _x7 _x12 _x14 _x15)
  have h5 : p false 0 3 := Classical.byContradiction (fun t => c934 h _x1 t h3 _x5 _x7 _x12 _x14 _x15)
  have h6 : ¬ p false 4 5 := fun t => c14230 h _x1 _x12 _x14 t _x20 h3 _x5 _x10 _x15 _x8 _x7
  have h7 : ¬ p false 1 4 := fun t => c562 h h4 h5 _x16 t _x10 _x21
  have h8 : p true 4 5 := Classical.byContradiction (fun t => c19 h h6 t)
  have h9 : p true 1 4 := Classical.byContradiction (fun t => c9 h h7 t)
  exact c55 h _x24 h1 h9 h8 h2 h0
theorem c14338 (_x20 : p false 4 6) (_x1 : ¬ p false 0 1) (_x13 : p false 2 4) (_x25 : p true 0 4) (_x5 : ¬ p false 0 5) (_x24 : p true 0 3) (_x21 : p false 5 6) (_x10 : p false 1 5) (_x15 : ¬ p false 2 6) (_x37 : ¬ p true 3 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : ¬ p false 2 3 := fun t => c792 h _x10 _x8 t _x13 _x20 _x21
  have h6 : p true 2 3 := Classical.byContradiction (fun t => c12 h h5 t)
  have h7 : p false 2 5 := Classical.byContradiction (fun t => c14337 h t h5 _x20 _x1 _x5 _x24 _x21 _x10 _x15 h3 _x8 _x7)
  have h8 : ¬ p false 3 6 := fun t => c822 h _x10 _x8 t _x20 _x13 h7
  have h9 : ¬ p false 1 6 := fun t => c802 h t _x8 h3 _x13 h7 _x21
  have h10 : p true 3 6 := Classical.byContradiction (fun t => c18 h h8 t)
  have h11 : p true 1 6 := Classical.byContradiction (fun t => c11 h h9 t)
  have h12 : ¬ p true 1 4 := fun t => c249 h _x25 _x24 h10 h2 h4 t
  have h13 : ¬ p true 2 4 := fun t => c247 h _x25 _x24 h10 h11 h4 t
  have h14 : ¬ p true 4 6 := fun t => c145 h _x25 h0 h4 h6 h10 t
  have h15 : ¬ p true 5 6 := fun t => c265 h h1 h0 h4 h6 h10 t
  have h16 : ¬ p true 1 5 := fun t => c369 h h1 _x24 h10 h2 h4 t
  have h17 : ¬ p true 3 5 := fun t => c271 h h1 h0 h4 h2 h10 t
  have h18 : ¬ p true 2 5 := fun t => c367 h h1 _x24 h10 h11 h4 t
  exact c1787 h h12 h13 _x37 h14 h16 h18 h17 h15
theorem c14339 (_x14 : ¬ p false 2 5) (_x1 : ¬ p false 0 1) (_x13 : p false 2 4) (_x5 : ¬ p false 0 5) (_x24 : p true 0 3) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 2 6 := fun t => c13889 h t _x37 _x29 _x7
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c15 h h0 t)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h4 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h6 : p false 1 5 := Classical.byContradiction (fun t => c14110 h t _x37 _x29 _x7)
  have h7 : p false 5 6 := Classical.byContradiction (fun t => c14315 h t _x37 _x29 _x7)
  have h8 : p true 0 4 := Classical.byContradiction (fun t => c14334 h t _x5 _x24 _x37 _x29 _x7)
  have h9 : ¬ p false 4 6 := fun t => c14338 h t _x1 _x13 h8 _x5 _x24 h7 h6 h0 _x37 h5 _x7
  have h10 : p true 4 6 := Classical.byContradiction (fun t => c20 h h9 t)
  have h11 : ¬ p true 4 5 := fun t => c391 h h4 h3 h2 h1 h10 t
  have h12 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h11)
  have h13 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h14 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h15 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h16 : ¬ p false 0 4 := fun t => c14329 h _x14 _x1 _x13 h10 t _x5 _x24 h7 h6 h0 h13 h14 h5 _x7
  have h17 : ¬ p false 0 6 := fun t => c12308 h h14 _x14 _x5 h1 h6 _x1 h10 _x7 _x29 t
  have h18 : ¬ p true 1 6 := fun t => c487 h h4 h8 h10 t h2 h15
  have h19 : p false 2 3 := Classical.byContradiction (fun t => c919 h _x1 h16 _x5 h17 _x7 t _x14 h0)
  have h20 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h18)
  exact c790 h h20 h5 h19 _x13 h12 h7
theorem c14340 (_x4 : p false 0 4) (_x18 : ¬ p false 3 6) (_x11 : ¬ p false 1 6) (_x14 : p false 2 5) (_x20 : ¬ p false 4 6) (_x1 : ¬ p false 0 1) (_x13 : p false 2 4) (_x5 : ¬ p false 0 5) (_x10 : p false 1 5) (_x15 : ¬ p false 2 6) (_x16 : p false 3 4) (_x8 : p false 1 3) : False := by
  have h0 : ¬ p false 0 2 := fun t => c98 h _x4 t _x14 _x10 _x8 _x16
  have h1 : ¬ p false 0 3 := fun t => c112 h _x4 t _x8 _x10 _x14 _x13
  exact c1131 h _x1 h0 h1 _x5 _x11 _x15 _x18 _x20
theorem c14341 (_x1 : ¬ p false 0 1) (_x13 : p false 2 4) (_x5 : ¬ p false 0 5) (_x24 : p true 0 3) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c14334 h t _x5 _x24 _x37 _x29 _x7)
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h2 : p false 5 6 := Classical.byContradiction (fun t => c14315 h t _x37 _x29 _x7)
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c14110 h t _x37 _x29 _x7)
  have h4 : ¬ p false 2 6 := fun t => c13889 h t _x37 _x29 _x7
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c15 h h4 t)
  have h6 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h8 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h9 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h10 : ¬ p false 4 6 := fun t => c14338 h t _x1 _x13 h0 _x5 _x24 h2 h3 h4 _x37 h7 _x7
  have h11 : p true 4 6 := Classical.byContradiction (fun t => c20 h h10 t)
  have h12 : ¬ p true 1 4 := fun t => c12310 h h1 t h0 _x37 h5 h9 h11 h8 _x29
  have h13 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h12)
  have h14 : p false 2 5 := Classical.byContradiction (fun t => c14339 h t _x1 _x13 _x5 _x24 _x37 _x29 _x7)
  have h15 : ¬ p false 1 6 := fun t => c802 h t h7 h6 _x13 h14 h2
  have h16 : ¬ p false 3 6 := fun t => c824 h h13 h7 t h2 h14 _x13
  have h17 : ¬ p false 0 4 := fun t => c14340 h t h16 h15 h14 h10 _x1 _x13 _x5 h3 h4 h6 h7
  have h18 : p false 0 2 := Classical.byContradiction (fun t => c1126 h _x1 t h17 _x5 h15 h4 h16 h10)
  have h19 : p false 0 3 := Classical.byContradiction (fun t => c1121 h _x1 t h17 _x5 h15 h4 h16 h10)
  exact c100 h h19 h18 h14 h3 h13 h6
theorem c14342 (_x32 : p true 1 6) (_x3 : ¬ p false 0 3) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x1 : p false 0 1) (_x25 : p true 0 4) (_x5 : ¬ p false 0 5) (_x24 : p true 0 3) (_x21 : p false 5 6) (_x10 : p false 1 5) (_x15 : ¬ p false 2 6) (_x27 : p true 0 6) (_x16 : p false 3 4) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : ¬ p true 1 4 := fun t => c241 h _x25 _x24 h0 h3 _x32 t
  have h6 : ¬ p true 3 6 := fun t => c367 h h2 _x24 t _x32 h4 h1
  have h7 : ¬ p true 4 5 := fun t => c485 h _x27 _x25 t h1 h4 _x32
  have h8 : ¬ p true 3 5 := fun t => c381 h _x27 h2 t h0 h4 _x32
  have h9 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h5)
  have h10 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h6)
  have h11 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h7)
  have h12 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h8)
  have h13 : ¬ p false 0 6 := fun t => c518 h t _x1 h9 h11 h12 h10
  have h14 : ¬ p false 0 4 := fun t => c534 h t _x1 _x10 _x21 h10 _x16
  exact c914 h _x3 h14 _x5 h13 _x7 _x12 _x14 _x15
theorem c14343 (_x4 : p false 0 4) (_x32 : ¬ p true 1 6) (_x33 : p true 2 3) (_x20 : p false 4 6) (_x35 : p true 2 5) (_x1 : p false 0 1) (_x25 : p true 0 4) (_x26 : p true 0 5) (_x24 : p true 0 3) (_x21 : p false 5 6) (_x10 : p false 1 5) (_x36 : p true 2 6) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : ¬ p false 3 6 := fun t => c534 h _x4 _x1 _x10 _x21 t h0
  have h3 : ¬ p false 3 5 := fun t => c508 h _x4 _x1 h1 t _x21 _x20
  have h4 : p true 3 6 := Classical.byContradiction (fun t => c18 h h2 t)
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17 h h3 t)
  have h6 : ¬ p true 1 5 := fun t => c369 h _x26 _x24 h4 _x36 _x28 t
  have h7 : ¬ p true 4 6 := fun t => c729 h _x26 _x25 t h4 _x33 _x35
  have h8 : ¬ p true 4 5 := fun t => c701 h _x25 _x24 h4 _x36 _x35 t
  have h9 : ¬ p true 0 1 := fun t => c271 h _x26 t _x28 _x36 h4 h5
  have h10 : ¬ p true 2 4 := fun t => c711 h _x27 _x25 t _x35 h5 h4
  exact c1292 h h9 _x29 h6 _x32 h10 _x37 h8 h7
theorem c14344 (_x20 : p false 4 6) (_x14 : ¬ p false 2 5) (_x13 : p false 2 4) (_x5 : ¬ p false 0 5) (_x24 : p true 0 3) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c14341 h t _x13 _x5 _x24 _x37 _x29 _x7)
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c14334 h t _x5 _x24 _x37 _x29 _x7)
  have h3 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h4 : p false 5 6 := Classical.byContradiction (fun t => c14315 h t _x37 _x29 _x7)
  have h5 : p false 1 5 := Classical.byContradiction (fun t => c14110 h t _x37 _x29 _x7)
  have h6 : ¬ p false 2 6 := fun t => c13889 h t _x37 _x29 _x7
  have h7 : p true 2 6 := Classical.byContradiction (fun t => c15 h h6 t)
  have h8 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h9 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h10 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h11 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h12 : ¬ p false 2 3 := fun t => c792 h h5 h10 t _x13 _x20 h4
  have h13 : ¬ p false 0 3 := fun t => c536 h t h1 h5 h4 _x20 h9
  have h14 : p true 2 3 := Classical.byContradiction (fun t => c12 h h12 t)
  have h15 : ¬ p true 1 6 := fun t => c14342 h t h13 h12 _x14 h1 h2 _x5 _x24 h4 h5 h6 h8 h9 _x7
  have h16 : ¬ p false 0 4 := fun t => c14343 h t h15 h14 _x20 h0 h1 h2 h3 _x24 h4 h5 h7 h8 _x37 _x29 h11
  have h17 : p false 0 6 := Classical.byContradiction (fun t => c914 h h13 h16 _x5 t _x7 h12 _x14 h6)
  have h18 : ¬ p false 4 5 := fun t => c502 h h17 h1 h10 h9 t h4
  have h19 : ¬ p false 3 5 := fun t => c526 h h17 h1 h5 t h9 _x20
  have h20 : p true 4 5 := Classical.byContradiction (fun t => c19 h h18 t)
  have h21 : p true 3 5 := Classical.byContradiction (fun t => c17 h h19 t)
  exact c725 h h8 h2 h20 h21 h14 h7
theorem c14345 (_x14 : ¬ p false 2 5) (_x13 : p false 2 4) (_x5 : ¬ p false 0 5) (_x24 : p true 0 3) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c14341 h t _x13 _x5 _x24 _x37 _x29 _x7)
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c14334 h t _x5 _x24 _x37 _x29 _x7)
  have h2 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h3 : p false 5 6 := Classical.byContradiction (fun t => c14315 h t _x37 _x29 _x7)
  have h4 : p false 1 5 := Classical.byContradiction (fun t => c14110 h t _x37 _x29 _x7)
  have h5 : ¬ p false 2 6 := fun t => c13889 h t _x37 _x29 _x7
  have h6 : p true 2 6 := Classical.byContradiction (fun t => c15 h h5 t)
  have h7 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h8 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h9 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h10 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h11 : ¬ p false 4 6 := fun t => c14344 h t _x14 _x13 _x5 _x24 _x37 _x29 _x7
  have h12 : p true 4 6 := Classical.byContradiction (fun t => c20 h h11 t)
  have h13 : ¬ p true 1 4 := fun t => c495 h h7 h2 h10 h9 t h12
  have h14 : ¬ p true 3 5 := fun t => c693 h h1 _x24 t h10 h6 h12
  have h15 : ¬ p true 1 6 := fun t => c487 h h2 h1 h12 t h9 h10
  have h16 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h13)
  have h17 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h14)
  have h18 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h15)
  have h19 : ¬ p false 0 6 := fun t => c12626 h h8 h6 h3 h10 h16 h1 h4 h0 h12 t
  have h20 : ¬ p false 0 4 := fun t => c546 h t h0 h18 h3 h17 h8
  have h21 : ¬ p false 2 3 := fun t => c826 h h18 h16 _x13 t h17 h3
  have h22 : p false 0 3 := Classical.byContradiction (fun t => c914 h t h20 _x5 h19 _x7 h21 _x14 h5)
  have h23 : p true 2 3 := Classical.byContradiction (fun t => c12 h h21 t)
  have h24 : ¬ p false 4 5 := fun t => c548 h h22 h0 h18 h3 t h8
  have h25 : ¬ p true 4 5 := fun t => c679 h h2 _x24 h23 h6 h12 t
  exact c19 h h24 h25
theorem c14346 (_x20 : p false 4 6) (_x14 : p false 2 5) (_x13 : p false 2 4) (_x25 : p true 0 4) (_x26 : p true 0 5) (_x24 : p true 0 3) (_x21 : p false 5 6) (_x10 : p false 1 5) (_x36 : p true 2 6) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x8 : p false 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h1 : ¬ p false 1 6 := fun t => c802 h t _x8 h0 _x13 _x14 _x21
  have h2 : p true 1 6 := Classical.byContradiction (fun t => c11 h h1 t)
  have h3 : ¬ p false 2 3 := fun t => c792 h _x10 _x8 t _x13 _x20 _x21
  have h4 : ¬ p false 3 6 := fun t => c822 h _x10 _x8 t _x20 _x13 _x14
  have h5 : p true 2 3 := Classical.byContradiction (fun t => c12 h h3 t)
  have h6 : p true 3 6 := Classical.byContradiction (fun t => c18 h h4 t)
  have h7 : ¬ p true 4 6 := fun t => c237 h _x25 _x24 h5 _x28 h2 t
  have h8 : ¬ p true 5 6 := fun t => c357 h _x26 _x24 h5 _x28 h2 t
  have h9 : ¬ p true 1 4 := fun t => c241 h _x25 _x24 h5 _x36 h2 t
  have h10 : ¬ p true 3 5 := fun t => c381 h _x27 _x26 t h5 _x28 h2
  have h11 : ¬ p true 1 5 := fun t => c361 h _x26 _x24 h5 _x36 h2 t
  have h12 : ¬ p true 2 4 := fun t => c247 h _x25 _x24 h6 h2 _x28 t
  have h13 : ¬ p true 2 5 := fun t => c367 h _x26 _x24 h6 h2 _x28 t
  exact c1787 h h9 h12 _x37 h7 h11 h13 h10 h8
theorem c14347 (_x18 : p false 3 6) (_x41 : p true 4 6) (_x14 : p false 2 5) (_x1 : p false 0 1) (_x13 : p false 2 4) (_x25 : p true 0 4) (_x26 : p true 0 5) (_x24 : p true 0 3) (_x21 : p false 5 6) (_x10 : p false 1 5) (_x36 : p true 2 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : ¬ p false 1 6 := fun t => c802 h t h1 h0 _x13 _x14 _x21
  have h3 : p true 1 6 := Classical.byContradiction (fun t => c11 h h2 t)
  have h4 : ¬ p true 2 3 := fun t => c237 h _x25 _x24 t _x28 h3 _x41
  have h5 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h4)
  have h6 : ¬ p true 1 5 := fun t => c489 h _x26 _x25 _x41 _x36 _x28 t
  have h7 : ¬ p false 0 2 := fun t => c296 h t _x1 _x10 _x21 _x18 h5
  have h8 : ¬ p false 1 4 := fun t => c824 h t h1 _x18 _x21 _x14 _x13
  have h9 : p true 0 2 := Classical.byContradiction (fun t => c2 h h7 t)
  have h10 : p true 1 4 := Classical.byContradiction (fun t => c9 h h8 t)
  have h11 : ¬ p true 4 5 := fun t => c439 h _x26 h9 _x28 h3 _x41 t
  have h12 : ¬ p true 3 6 := fun t => c249 h _x25 _x24 t _x36 _x28 h10
  have h13 : ¬ p true 5 6 := fun t => c469 h _x26 _x25 h10 _x28 _x36 t
  exact c13689 h _x41 h6 h12 h13 h11 _x25 _x26 _x24 h3 _x37 _x29 _x28
theorem c14348 (_x13 : p false 2 4) (_x5 : ¬ p false 0 5) (_x24 : p true 0 3) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c14334 h t _x5 _x24 _x37 _x29 _x7)
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h2 : p false 5 6 := Classical.byContradiction (fun t => c14315 h t _x37 _x29 _x7)
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c14110 h t _x37 _x29 _x7)
  have h4 : ¬ p false 2 6 := fun t => c13889 h t _x37 _x29 _x7
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c15 h h4 t)
  have h6 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h7 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h9 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h10 : p false 0 1 := Classical.byContradiction (fun t => c14341 h t _x13 _x5 _x24 _x37 _x29 _x7)
  have h11 : p false 2 5 := Classical.byContradiction (fun t => c14345 h t _x13 _x5 _x24 _x37 _x29 _x7)
  have h12 : ¬ p false 1 6 := fun t => c802 h t h8 h7 _x13 h11 h2
  have h13 : ¬ p false 0 3 := fun t => c60 h t h10 h3 h11 _x13 h7
  have h14 : p true 1 6 := Classical.byContradiction (fun t => c11 h h12 t)
  have h15 : ¬ p false 4 6 := fun t => c14346 h t h11 _x13 h0 h1 _x24 h2 h3 h5 h6 _x37 h8 h9
  have h16 : p true 4 6 := Classical.byContradiction (fun t => c20 h h15 t)
  have h17 : ¬ p true 1 5 := fun t => c489 h h1 h0 h16 h5 h9 t
  have h18 : ¬ p true 2 5 := fun t => c487 h h1 h0 h16 h14 h9 t
  have h19 : ¬ p true 2 3 := fun t => c237 h h0 _x24 t h9 h14 h16
  have h20 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h19)
  have h21 : ¬ p false 0 4 := fun t => c58 h t h10 h3 h11 h20 h7
  have h22 : ¬ p false 3 6 := fun t => c14347 h t h16 h11 h10 _x13 h0 h1 _x24 h2 h3 h5 _x37 _x29 h9
  have h23 : p true 3 6 := Classical.byContradiction (fun t => c18 h h22 t)
  have h24 : p false 0 2 := Classical.byContradiction (fun t => c1116 h t h13 h21 _x5 h12 h4 h22 h15)
  have h25 : ¬ p true 1 4 := fun t => c249 h h0 _x24 h23 h5 h9 t
  have h26 : ¬ p true 2 4 := fun t => c247 h h0 _x24 h23 h14 h9 t
  have h27 : ¬ p false 3 5 := fun t => c64 h h24 h10 h3 t h7 _x13
  have h28 : p true 3 5 := Classical.byContradiction (fun t => c17 h h27 t)
  have h29 : ¬ p true 0 1 := fun t => c271 h h1 t h9 h5 h23 h28
  have h30 : ¬ p true 0 2 := fun t => c319 h h1 t h9 h14 h23 h28
  exact c1211 h h29 _x29 h25 h17 h30 h19 h26 h18
theorem c14349 (_x4 : p false 0 4) (_x20 : p false 4 6) (_x1 : ¬ p false 0 1) (_x14 : ¬ p false 2 5) (_x13 : ¬ p false 2 4) (_x5 : ¬ p false 0 5) (_x21 : p false 5 6) (_x10 : p false 1 5) (_x15 : ¬ p false 2 6) (_x16 : p false 3 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 0 6 := fun t => c594 h t _x4 _x16 _x8 _x10 _x21
  have h1 : ¬ p false 0 3 := fun t => c556 h _x4 t _x8 _x10 _x21 _x20
  exact c923 h _x1 h1 _x5 h0 _x7 _x13 _x14 _x15
theorem c14350 (_x20 : p false 4 6) (_x1 : ¬ p false 0 1) (_x14 : ¬ p false 2 5) (_x13 : ¬ p false 2 4) (_x5 : ¬ p false 0 5) (_x21 : p false 5 6) (_x10 : p false 1 5) (_x15 : ¬ p false 2 6) (_x27 : p true 0 6) (_x16 : p false 3 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : ¬ p false 0 4 := fun t => c14349 h t _x20 _x1 _x14 _x13 _x5 _x21 _x10 _x15 _x16 _x8 _x7
  have h4 : p false 0 3 := Classical.byContradiction (fun t => c933 h _x1 t h3 _x5 _x7 _x13 _x14 _x15)
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c918 h _x1 h3 _x5 t _x7 _x13 _x14 _x15)
  have h6 : ¬ p false 4 5 := fun t => c554 h h5 h4 _x8 _x10 t _x20
  have h7 : ¬ p false 1 4 := fun t => c562 h h5 h4 _x16 t _x10 _x21
  have h8 : p true 4 5 := Classical.byContradiction (fun t => c19 h h6 t)
  have h9 : p true 1 4 := Classical.byContradiction (fun t => c9 h h7 t)
  exact c499 h _x27 h0 h8 h9 h2 h1
theorem c14351 (_x1 : ¬ p false 0 1) (_x14 : ¬ p false 2 5) (_x5 : ¬ p false 0 5) (_x24 : p true 0 3) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : ¬ p false 2 4 := fun t => c14348 h t _x5 _x24 _x37 _x29 _x7
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c13 h h1 t)
  have h3 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h4 : p false 5 6 := Classical.byContradiction (fun t => c14315 h t _x37 _x29 _x7)
  have h5 : p false 1 5 := Classical.byContradiction (fun t => c14110 h t _x37 _x29 _x7)
  have h6 : ¬ p false 2 6 := fun t => c13889 h t _x37 _x29 _x7
  have h7 : p true 2 6 := Classical.byContradiction (fun t => c15 h h6 t)
  have h8 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h9 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h10 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h11 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h12 : ¬ p false 4 6 := fun t => c14350 h t _x1 _x14 h1 _x5 h4 h5 h6 h8 h9 h10 _x7
  have h13 : p true 4 6 := Classical.byContradiction (fun t => c20 h h12 t)
  have h14 : ¬ p false 0 6 := fun t => c12308 h h9 _x14 _x5 h7 h5 _x1 h13 _x7 _x29 t
  have h15 : ¬ p true 3 6 := fun t => c703 h h3 _x24 t h13 h2 h0
  have h16 : ¬ p true 1 4 := fun t => c495 h h8 h3 h0 h11 t h13
  have h17 : p false 0 4 := Classical.byContradiction (fun t => c918 h _x1 t _x5 h14 _x7 h1 _x14 h6)
  have h18 : p false 0 3 := Classical.byContradiction (fun t => c923 h _x1 t _x5 h14 _x7 h1 _x14 h6)
  have h19 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h15)
  have h20 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h16)
  exact c584 h h17 h18 h19 h4 h5 h20
theorem c14352 (_x4 : p false 0 4) (_x20 : p false 4 6) (_x1 : p false 0 1) (_x34 : p true 2 4) (_x25 : p true 0 4) (_x26 : p true 0 5) (_x21 : p false 5 6) (_x10 : p false 1 5) (_x36 : p true 2 6) (_x16 : p false 3 4) (_x8 : p false 1 3) : False := by
  have h0 : ¬ p false 3 6 := fun t => c534 h _x4 _x1 _x10 _x21 t _x16
  have h1 : ¬ p false 3 5 := fun t => c508 h _x4 _x1 _x8 t _x21 _x20
  have h2 : p true 3 6 := Classical.byContradiction (fun t => c18 h h0 t)
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h h1 t)
  exact c713 h _x26 _x25 _x34 _x36 h2 h3
theorem c14353 (_x20 : p false 4 6) (_x1 : p false 0 1) (_x14 : ¬ p false 2 5) (_x13 : ¬ p false 2 4) (_x25 : p true 0 4) (_x5 : ¬ p false 0 5) (_x24 : p true 0 3) (_x21 : p false 5 6) (_x10 : p false 1 5) (_x15 : ¬ p false 2 6) (_x27 : p true 0 6) (_x16 : p false 3 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h3 : ¬ p false 0 3 := fun t => c536 h t _x1 _x10 _x21 _x20 _x16
  have h4 : ¬ p false 0 4 := fun t => c14352 h t _x20 _x1 h0 _x25 h1 _x21 _x10 h2 _x16 _x8
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c913 h h3 h4 _x5 t _x7 _x13 _x14 _x15)
  have h6 : ¬ p false 4 5 := fun t => c502 h h5 _x1 _x8 _x16 t _x21
  have h7 : ¬ p false 3 5 := fun t => c526 h h5 _x1 _x10 t _x16 _x20
  have h8 : p true 4 5 := Classical.byContradiction (fun t => c19 h h6 t)
  have h9 : p true 3 5 := Classical.byContradiction (fun t => c17 h h7 t)
  exact c695 h _x27 _x24 h9 h8 h0 h2
theorem c14354 (_x14 : ¬ p false 2 5) (_x5 : ¬ p false 0 5) (_x24 : p true 0 3) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 2 4 := fun t => c14348 h t _x5 _x24 _x37 _x29 _x7
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c13 h h0 t)
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c14334 h t _x5 _x24 _x37 _x29 _x7)
  have h3 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h4 : p false 5 6 := Classical.byContradiction (fun t => c14315 h t _x37 _x29 _x7)
  have h5 : p false 1 5 := Classical.byContradiction (fun t => c14110 h t _x37 _x29 _x7)
  have h6 : ¬ p false 2 6 := fun t => c13889 h t _x37 _x29 _x7
  have h7 : p true 2 6 := Classical.byContradiction (fun t => c15 h h6 t)
  have h8 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h9 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h10 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h11 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h12 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h13 : p false 0 1 := Classical.byContradiction (fun t => c14351 h t _x14 _x5 _x24 _x37 _x29 _x7)
  have h14 : ¬ p false 4 6 := fun t => c14353 h t h13 _x14 h0 h2 _x5 _x24 h4 h5 h6 h8 h9 h10 _x7
  have h15 : p true 4 6 := Classical.byContradiction (fun t => c20 h h14 t)
  have h16 : ¬ p true 1 5 := fun t => c489 h h3 h2 h15 h7 h11 t
  have h17 : ¬ p true 1 6 := fun t => c487 h h3 h2 h15 t h11 h12
  have h18 : ¬ p true 3 6 := fun t => c703 h h3 _x24 t h15 h1 h12
  have h19 : ¬ p true 1 4 := fun t => c495 h h8 h3 h12 h11 t h15
  have h20 : ¬ p true 3 5 := fun t => c693 h h2 _x24 t h12 h7 h15
  have h21 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h17)
  have h22 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h18)
  have h23 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h19)
  have h24 : ¬ p false 0 4 := fun t => c534 h t h13 h5 h4 h22 h9
  have h25 : ¬ p false 0 6 := fun t => c12626 h h9 h7 h4 h12 h23 h2 h5 h13 h15 t
  have h26 : p false 0 3 := Classical.byContradiction (fun t => c913 h t h24 _x5 h25 _x7 h0 _x14 h6)
  have h27 : ¬ p false 4 5 := fun t => c13956 h h26 h0 h4 h23 h22 _x14 t h21 _x5 h6 h10 _x7
  have h28 : p true 4 5 := Classical.byContradiction (fun t => c19 h h27 t)
  have h29 : ¬ p true 0 1 := fun t => c391 h h3 t h11 h7 h15 h28
  have h30 : ¬ p true 2 3 := fun t => c675 h h8 _x24 t h12 h28 h15
  exact c1242 h h29 h19 h16 h17 h30 _x37 h20 h18
theorem c14355 (_x30 : p true 1 4) (_x32 : p true 1 6) (_x37 : ¬ p true 3 4) (_x20 : p false 4 6) (_x24 : p true 0 3) (_x36 : p true 2 6) (_x29 : ¬ p true 1 3) (_x10 : p false 1 5) (_x23 : p true 0 2) (_x25 : p true 0 4) (_x26 : p true 0 5) (_x28 : p true 1 2) : False := by
  have h0 : p true 2 3 := Classical.byContradiction (fun t => c13002 h _x30 _x24 _x26 _x10 t _x32 _x36 _x25 _x23 _x37 _x20 _x28 _x29)
  exact c241 h _x25 _x24 h0 _x36 _x32 _x30
theorem c14356 (_x4 : p false 0 4) (_x20 : p false 4 6) (_x1 : ¬ p false 0 1) (_x5 : ¬ p false 0 5) (_x24 : p true 0 3) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 2 5 := Classical.byContradiction (fun t => c14354 h t _x5 _x24 _x37 _x29 _x7)
  have h1 : ¬ p false 2 4 := fun t => c14348 h t _x5 _x24 _x37 _x29 _x7
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c14334 h t _x5 _x24 _x37 _x29 _x7)
  have h3 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h4 : p false 5 6 := Classical.byContradiction (fun t => c14315 h t _x37 _x29 _x7)
  have h5 : p false 1 5 := Classical.byContradiction (fun t => c14110 h t _x37 _x29 _x7)
  have h6 : ¬ p false 2 6 := fun t => c13889 h t _x37 _x29 _x7
  have h7 : p true 2 6 := Classical.byContradiction (fun t => c15 h h6 t)
  have h8 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h9 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h10 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h11 : ¬ p false 0 6 := fun t => c594 h t _x4 h8 h9 h5 h4
  have h12 : ¬ p false 0 3 := fun t => c556 h _x4 t h9 h5 h4 _x20
  have h13 : ¬ p false 0 2 := fun t => c98 h _x4 t h0 h5 h9 h8
  have h14 : p false 2 3 := Classical.byContradiction (fun t => c925 h _x1 h12 _x5 h11 _x7 t h1 h6)
  have h15 : p true 0 2 := Classical.byContradiction (fun t => c2 h h13 t)
  have h16 : ¬ p false 1 4 := fun t => c796 h t h9 h14 h0 h4 _x20
  have h17 : ¬ p false 1 6 := fun t => c850 h t h5 h0 h14 h8 _x20
  have h18 : p true 1 4 := Classical.byContradiction (fun t => c9 h h16 t)
  have h19 : p true 1 6 := Classical.byContradiction (fun t => c11 h h17 t)
  exact c14355 h h18 h19 _x37 _x20 _x24 h7 _x29 h5 h15 h2 h3 h10
theorem c14357 (_x9 : p false 1 4) (_x3 : p false 0 3) (_x4 : ¬ p false 0 4) (_x20 : p false 4 6) (_x1 : ¬ p false 0 1) (_x14 : p false 2 5) (_x13 : ¬ p false 2 4) (_x5 : ¬ p false 0 5) (_x21 : p false 5 6) (_x10 : p false 1 5) (_x15 : ¬ p false 2 6) (_x16 : p false 3 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 2 3 := fun t => c796 h _x9 _x8 t _x14 _x21 _x20
  have h1 : ¬ p false 0 6 := fun t => c562 h t _x3 _x16 _x9 _x10 _x21
  exact c920 h _x1 _x4 _x5 h1 _x7 h0 _x13 _x15
theorem c14358 (_x3 : p false 0 3) (_x20 : p false 4 6) (_x1 : ¬ p false 0 1) (_x5 : ¬ p false 0 5) (_x24 : p true 0 3) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 0 4 := fun t => c14356 h t _x20 _x1 _x5 _x24 _x37 _x29 _x7
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c14354 h t _x5 _x24 _x37 _x29 _x7)
  have h2 : ¬ p false 2 4 := fun t => c14348 h t _x5 _x24 _x37 _x29 _x7
  have h3 : p true 0 4 := Classical.byContradiction (fun t => c14334 h t _x5 _x24 _x37 _x29 _x7)
  have h4 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h5 : p false 5 6 := Classical.byContradiction (fun t => c14315 h t _x37 _x29 _x7)
  have h6 : p false 1 5 := Classical.byContradiction (fun t => c14110 h t _x37 _x29 _x7)
  have h7 : ¬ p false 2 6 := fun t => c13889 h t _x37 _x29 _x7
  have h8 : p true 2 6 := Classical.byContradiction (fun t => c15 h h7 t)
  have h9 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h10 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h11 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h12 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h13 : ¬ p false 0 2 := fun t => c656 h _x3 t h1 h5 _x20 h10
  have h14 : p true 0 2 := Classical.byContradiction (fun t => c2 h h13 t)
  have h15 : ¬ p false 1 4 := fun t => c14357 h t _x3 h0 _x20 _x1 h1 h2 _x5 h5 h6 h7 h10 h11 _x7
  have h16 : p true 1 4 := Classical.byContradiction (fun t => c9 h h15 t)
  have h17 : ¬ p true 1 6 := fun t => c14355 h h16 t _x37 _x20 _x24 h8 _x29 h6 h14 h3 h4 h12
  have h18 : ¬ p true 4 5 := fun t => c499 h h9 h4 t h16 h12 h8
  have h19 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h17)
  have h20 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h18)
  have h21 : ¬ p false 2 3 := fun t => c850 h h19 h6 h1 t h10 _x20
  exact c14259 h _x1 h20 h21 _x20 h2 h0 _x5 h6 h7 h11 _x7
theorem c14359 (_x20 : p false 4 6) (_x1 : ¬ p false 0 1) (_x5 : ¬ p false 0 5) (_x24 : p true 0 3) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 2 5 := Classical.byContradiction (fun t => c14354 h t _x5 _x24 _x37 _x29 _x7)
  have h1 : ¬ p false 2 4 := fun t => c14348 h t _x5 _x24 _x37 _x29 _x7
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c13 h h1 t)
  have h3 : p true 0 4 := Classical.byContradiction (fun t => c14334 h t _x5 _x24 _x37 _x29 _x7)
  have h4 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h5 : p false 5 6 := Classical.byContradiction (fun t => c14315 h t _x37 _x29 _x7)
  have h6 : p false 1 5 := Classical.byContradiction (fun t => c14110 h t _x37 _x29 _x7)
  have h7 : ¬ p false 2 6 := fun t => c13889 h t _x37 _x29 _x7
  have h8 : p true 2 6 := Classical.byContradiction (fun t => c15 h h7 t)
  have h9 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h10 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h11 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h12 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h13 : ¬ p false 0 4 := fun t => c14356 h t _x20 _x1 _x5 _x24 _x37 _x29 _x7
  have h14 : ¬ p true 5 6 := fun t => c14266 h _x20 h1 h13 _x5 h3 t h6 h7 h9 _x37 h11 _x7
  have h15 : ¬ p false 0 3 := fun t => c14358 h t _x20 _x1 _x5 _x24 _x37 _x29 _x7
  have h16 : p false 2 3 := Classical.byContradiction (fun t => c935 h _x1 h15 h13 _x5 _x7 t h1 h7)
  have h17 : ¬ p false 1 4 := fun t => c796 h t h11 h16 h0 h5 _x20
  have h18 : ¬ p false 1 6 := fun t => c850 h t h6 h0 h16 h10 _x20
  have h19 : p true 1 4 := Classical.byContradiction (fun t => c9 h h17 t)
  have h20 : p true 1 6 := Classical.byContradiction (fun t => c11 h h18 t)
  have h21 : ¬ p true 3 6 := fun t => c249 h h3 _x24 t h8 h12 h19
  have h22 : ¬ p true 1 5 := fun t => c493 h h9 h4 t h19 h2 h8
  have h23 : ¬ p true 4 5 := fun t => c499 h h9 h4 t h19 h12 h8
  have h24 : ¬ p true 2 3 := fun t => c241 h h3 _x24 t h8 h20 h19
  have h25 : ¬ p true 2 5 := fun t => c473 h h4 h3 h19 h20 h8 t
  exact c1687 h _x29 h24 _x37 h21 h22 h25 h23 h14
theorem c14360 (_x1 : ¬ p false 0 1) (_x5 : ¬ p false 0 5) (_x24 : p true 0 3) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 2 5 := Classical.byContradiction (fun t => c14354 h t _x5 _x24 _x37 _x29 _x7)
  have h1 : ¬ p false 2 4 := fun t => c14348 h t _x5 _x24 _x37 _x29 _x7
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c13 h h1 t)
  have h3 : p true 0 4 := Classical.byContradiction (fun t => c14334 h t _x5 _x24 _x37 _x29 _x7)
  have h4 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h5 : p false 5 6 := Classical.byContradiction (fun t => c14315 h t _x37 _x29 _x7)
  have h6 : p false 1 5 := Classical.byContradiction (fun t => c14110 h t _x37 _x29 _x7)
  have h7 : ¬ p false 2 6 := fun t => c13889 h t _x37 _x29 _x7
  have h8 : p true 2 6 := Classical.byContradiction (fun t => c15 h h7 t)
  have h9 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h10 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h11 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h12 : ¬ p false 4 6 := fun t => c14359 h t _x1 _x5 _x24 _x37 _x29 _x7
  have h13 : p true 4 6 := Classical.byContradiction (fun t => c20 h h12 t)
  have h14 : ¬ p false 0 6 := fun t => c12302 h _x37 h0 _x5 h8 h6 _x1 h12 _x7 _x29 t
  have h15 : ¬ p true 3 6 := fun t => c149 h _x24 h11 h10 h2 h13 t
  have h16 : ¬ p true 1 4 := fun t => c12310 h h4 t h3 _x37 h8 h11 h13 h10 _x29
  have h17 : ¬ p true 5 6 := fun t => c385 h h4 h11 h10 h2 h13 t
  have h18 : ¬ p true 4 5 := fun t => c391 h h4 h11 h10 h8 h13 t
  have h19 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h15)
  have h20 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h16)
  have h21 : ¬ p true 1 6 := fun t => c13615 h h13 h2 h17 h4 _x24 h11 t h9 _x37 _x29 h10
  have h22 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h18)
  have h23 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h21)
  have h24 : ¬ p false 2 3 := fun t => c842 h h23 h20 h22 h0 t h19
  have h25 : p false 0 4 := Classical.byContradiction (fun t => c920 h _x1 t _x5 h14 _x7 h24 h1 h7)
  have h26 : p false 0 3 := Classical.byContradiction (fun t => c925 h _x1 t _x5 h14 _x7 h24 h1 h7)
  exact c584 h h25 h26 h19 h5 h6 h20
theorem c14361 (_x6 : p false 0 6) (_x20 : p false 4 6) (_x1 : p false 0 1) (_x34 : p true 2 4) (_x24 : p true 0 3) (_x21 : p false 5 6) (_x10 : p false 1 5) (_x36 : p true 2 6) (_x27 : p true 0 6) (_x16 : p false 3 4) (_x8 : p false 1 3) : False := by
  have h0 : ¬ p false 4 5 := fun t => c502 h _x6 _x1 _x8 _x16 t _x21
  have h1 : ¬ p false 3 5 := fun t => c526 h _x6 _x1 _x10 t _x16 _x20
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c19 h h0 t)
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h h1 t)
  exact c695 h _x27 _x24 h3 h2 _x34 _x36
theorem c14362 (_x20 : p false 4 6) (_x5 : ¬ p false 0 5) (_x24 : p true 0 3) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c14360 h t _x5 _x24 _x37 _x29 _x7)
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c14354 h t _x5 _x24 _x37 _x29 _x7)
  have h2 : ¬ p false 2 4 := fun t => c14348 h t _x5 _x24 _x37 _x29 _x7
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c13 h h2 t)
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c14334 h t _x5 _x24 _x37 _x29 _x7)
  have h5 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h6 : p false 5 6 := Classical.byContradiction (fun t => c14315 h t _x37 _x29 _x7)
  have h7 : p false 1 5 := Classical.byContradiction (fun t => c14110 h t _x37 _x29 _x7)
  have h8 : ¬ p false 2 6 := fun t => c13889 h t _x37 _x29 _x7
  have h9 : p true 2 6 := Classical.byContradiction (fun t => c15 h h8 t)
  have h10 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h11 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h12 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h13 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h14 : ¬ p false 0 3 := fun t => c536 h t h0 h7 h6 _x20 h11
  have h15 : ¬ p false 0 4 := fun t => c14352 h t _x20 h0 h3 h4 h5 h6 h7 h9 h11 h12
  have h16 : ¬ p true 5 6 := fun t => c14266 h _x20 h2 h15 _x5 h4 t h7 h8 h10 _x37 h12 _x7
  have h17 : ¬ p false 0 6 := fun t => c14361 h t _x20 h0 h3 _x24 h6 h7 h9 h10 h11 h12
  have h18 : p false 2 3 := Classical.byContradiction (fun t => c915 h h14 h15 _x5 h17 _x7 t h2 h8)
  have h19 : ¬ p false 1 4 := fun t => c796 h t h12 h18 h1 h6 _x20
  have h20 : ¬ p false 1 6 := fun t => c850 h t h7 h1 h18 h11 _x20
  have h21 : p true 1 4 := Classical.byContradiction (fun t => c9 h h19 t)
  have h22 : p true 1 6 := Classical.byContradiction (fun t => c11 h h20 t)
  have h23 : ¬ p true 3 6 := fun t => c249 h h4 _x24 t h9 h13 h21
  have h24 : ¬ p true 1 5 := fun t => c493 h h10 h5 t h21 h3 h9
  have h25 : ¬ p true 4 5 := fun t => c499 h h10 h5 t h21 h13 h9
  have h26 : ¬ p true 2 3 := fun t => c241 h h4 _x24 t h9 h22 h21
  have h27 : ¬ p true 2 5 := fun t => c473 h h5 h4 h21 h22 h9 t
  exact c1687 h _x29 h26 _x37 h23 h24 h27 h25 h16
theorem c14363 (_x4 : p false 0 4) (_x41 : p true 4 6) (_x1 : p false 0 1) (_x14 : p false 2 5) (_x34 : p true 2 4) (_x25 : p true 0 4) (_x26 : p true 0 5) (_x24 : p true 0 3) (_x21 : p false 5 6) (_x10 : p false 1 5) (_x36 : p true 2 6) (_x16 : p false 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : ¬ p false 0 2 := fun t => c98 h _x4 t _x14 _x10 h0 _x16
  have h2 : ¬ p false 3 6 := fun t => c534 h _x4 _x1 _x10 _x21 t _x16
  have h3 : ¬ p false 2 3 := fun t => c58 h _x4 _x1 _x10 _x14 t _x16
  have h4 : p true 0 2 := Classical.byContradiction (fun t => c2 h h1 t)
  have h5 : p true 3 6 := Classical.byContradiction (fun t => c18 h h2 t)
  have h6 : p true 2 3 := Classical.byContradiction (fun t => c12 h h3 t)
  have h7 : ¬ p true 3 5 := fun t => c643 h _x26 h4 _x34 _x41 h5 t
  have h8 : ¬ p true 1 4 := fun t => c249 h _x25 _x24 h5 _x36 _x28 t
  have h9 : ¬ p true 1 6 := fun t => c247 h _x25 _x24 h5 t _x28 _x34
  have h10 : ¬ p true 5 6 := fun t => c709 h _x26 _x25 _x34 h6 h5 t
  have h11 : ¬ p true 0 1 := fun t => c149 h _x24 t _x28 _x34 _x41 h5
  exact c12646 h _x34 h10 _x29 h8 _x24 h7 h11 h9 h5 h6 h4 _x41
theorem c14364 (_x32 : p true 1 6) (_x31 : ¬ p true 1 5) (_x41 : p true 4 6) (_x34 : p true 2 4) (_x25 : p true 0 4) (_x26 : p true 0 5) (_x24 : p true 0 3) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 5 6 := fun t => c477 h _x26 _x25 _x34 _x28 _x32 t
  have h1 : ¬ p true 3 6 := fun t => c247 h _x25 _x24 t _x32 _x28 _x34
  have h2 : ¬ p true 4 5 := fun t => c501 h _x27 _x26 t _x34 _x28 _x32
  exact c13689 h _x41 _x31 h1 h0 h2 _x25 _x26 _x24 _x32 _x37 _x29 _x28
theorem c14365 (_x30 : p true 1 4) (_x41 : p true 4 6) (_x25 : p true 0 4) (_x26 : p true 0 5) (_x24 : p true 0 3) (_x36 : p true 2 6) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 1 5 := fun t => c489 h _x26 _x25 _x41 _x36 _x28 t
  have h1 : ¬ p true 3 6 := fun t => c249 h _x25 _x24 t _x36 _x28 _x30
  have h2 : ¬ p true 5 6 := fun t => c469 h _x26 _x25 _x30 _x28 _x36 t
  have h3 : ¬ p true 4 5 := fun t => c499 h _x27 _x26 t _x30 _x28 _x36
  have h4 : ¬ p true 2 3 := fun t => c235 h _x27 _x24 t _x28 _x30 _x41
  have h5 : ¬ p true 2 5 := fun t => c495 h _x27 _x26 t _x28 _x30 _x41
  exact c1687 h _x29 h4 _x37 h1 h0 h5 h3 h2
theorem c14366 (_x5 : ¬ p false 0 5) (_x24 : p true 0 3) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c14315 h t _x37 _x29 _x7)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c14110 h t _x37 _x29 _x7)
  have h2 : ¬ p false 2 6 := fun t => c13889 h t _x37 _x29 _x7
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c15 h h2 t)
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h5 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h7 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h8 : p true 0 4 := Classical.byContradiction (fun t => c14334 h t _x5 _x24 _x37 _x29 _x7)
  have h9 : ¬ p false 2 4 := fun t => c14348 h t _x5 _x24 _x37 _x29 _x7
  have h10 : p true 2 4 := Classical.byContradiction (fun t => c13 h h9 t)
  have h11 : p false 2 5 := Classical.byContradiction (fun t => c14354 h t _x5 _x24 _x37 _x29 _x7)
  have h12 : p false 0 1 := Classical.byContradiction (fun t => c14360 h t _x5 _x24 _x37 _x29 _x7)
  have h13 : ¬ p false 4 6 := fun t => c14362 h t _x5 _x24 _x37 _x29 _x7
  have h14 : p true 4 6 := Classical.byContradiction (fun t => c20 h h13 t)
  have h15 : ¬ p true 1 5 := fun t => c489 h h7 h8 h14 h3 h6 t
  have h16 : ¬ p false 0 4 := fun t => c14363 h t h14 h12 h11 h10 h8 h7 _x24 h0 h1 h3 h5 _x29 h6
  have h17 : ¬ p true 1 6 := fun t => c14364 h t h15 h14 h10 h8 h7 _x24 h4 _x37 _x29 h6
  have h18 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h17)
  have h19 : ¬ p true 1 4 := fun t => c14365 h t h14 h8 h7 _x24 h3 h4 _x37 _x29 h6
  have h20 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h19)
  have h21 : ¬ p false 2 3 := fun t => c834 h h18 h20 h5 t h11 h0
  have h22 : p true 2 3 := Classical.byContradiction (fun t => c12 h h21 t)
  have h23 : ¬ p true 3 5 := fun t => c727 h h7 h8 h14 h3 h22 t
  have h24 : ¬ p true 4 5 := fun t => c679 h h7 _x24 h22 h3 h14 t
  have h25 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h23)
  have h26 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h24)
  have h27 : ¬ p false 0 6 := fun t => c514 h t h12 h20 h5 h25 h0
  have h28 : ¬ p false 0 3 := fun t => c548 h t h12 h18 h0 h26 h5
  exact c915 h h28 h16 _x5 h27 _x7 h21 h9 h2
theorem c14367 (_x30 : ¬ p true 1 4) (_x26 : ¬ p true 0 5) (_x38 : ¬ p true 3 5) (_x31 : ¬ p true 1 5) (_x32 : p true 1 6) (_x42 : ¬ p true 5 6) (_x25 : ¬ p true 0 4) (_x33 : p true 2 3) (_x22 : p true 0 1) (_x24 : p true 0 3) (_x37 : ¬ p true 3 4) : False := by
  have h0 : p true 2 4 := Classical.byContradiction (fun t => c1809 h _x25 _x30 t _x37 _x26 _x31 _x38 _x42)
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c1799 h _x25 _x30 _x37 t _x26 _x31 _x38 _x42)
  exact c187 h _x24 _x22 _x32 h1 h0 _x33
theorem c14368 (_x25 : ¬ p true 0 4) (_x13 : p false 2 4) (_x35 : p true 2 5) (_x20 : p false 4 6) (_x5 : p false 0 5) (_x24 : p true 0 3) (_x21 : p false 5 6) (_x10 : p false 1 5) (_x36 : p true 2 6) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x8 : p false 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p false 2 3 := fun t => c792 h _x10 _x8 t _x13 _x20 _x21
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c12 h h0 t)
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h3 : ¬ p false 0 2 := fun t => c94 h _x5 t _x13 h2 _x8 _x10
  have h4 : p true 0 2 := Classical.byContradiction (fun t => c2 h h3 t)
  have h5 : ¬ p false 0 1 := fun t => c504 h _x5 t _x8 h2 _x20 _x21
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h h5 t)
  have h7 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h8 : ¬ p true 5 6 := fun t => c14168 h _x20 _x24 h6 _x5 _x25 t _x10 _x36 _x37 _x8 _x28
  have h9 : ¬ p false 1 6 := fun t => c596 h _x5 h7 h2 _x8 t _x21
  have h10 : ¬ p false 3 6 := fun t => c608 h _x5 h7 _x20 t _x8 _x10
  have h11 : p true 1 6 := Classical.byContradiction (fun t => c11 h h9 t)
  have h12 : p true 3 6 := Classical.byContradiction (fun t => c18 h h10 t)
  have h13 : ¬ p true 1 5 := fun t => c359 h _x27 _x24 h1 _x35 t h11
  have h14 : ¬ p true 3 5 := fun t => c365 h _x27 _x24 t _x35 _x28 h11
  have h15 : ¬ p true 0 5 := fun t => c367 h t _x24 h12 h11 _x28 _x35
  have h16 : p true 1 4 := Classical.byContradiction (fun t => c14367 h t h15 h14 h13 h11 h8 _x25 h1 h6 _x24 _x37)
  have h17 : p true 2 4 := Classical.byContradiction (fun t => c10369 h h16 h13 _x24 h14 h11 _x36 h8 h4 h12 _x28 h1 t h15)
  exact c169 h _x24 h6 h16 h17 _x36 h12
theorem c14369 (_x4 : p false 0 4) (_x26 : p true 0 5) (_x35 : p true 2 5) (_x20 : p false 4 6) (_x5 : p false 0 5) (_x24 : p true 0 3) (_x21 : p false 5 6) (_x10 : p false 1 5) (_x16 : p false 3 4) (_x8 : p false 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p false 1 6 := fun t => c596 h _x5 _x4 _x16 _x8 t _x21
  have h1 : ¬ p false 3 6 := fun t => c608 h _x5 _x4 _x20 t _x8 _x10
  have h2 : p true 1 6 := Classical.byContradiction (fun t => c11 h h0 t)
  have h3 : p true 3 6 := Classical.byContradiction (fun t => c18 h h1 t)
  exact c367 h _x26 _x24 h3 h2 _x28 _x35
theorem c14370 (_x26 : p true 0 5) (_x13 : p false 2 4) (_x14 : ¬ p false 2 5) (_x20 : p false 4 6) (_x24 : p true 0 3) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h3 : ¬ p false 2 6 := fun t => c13889 h t _x37 _x29 _x7
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c15 h h3 t)
  have h5 : p false 1 5 := Classical.byContradiction (fun t => c14110 h t _x37 _x29 _x7)
  have h6 : p false 5 6 := Classical.byContradiction (fun t => c14315 h t _x37 _x29 _x7)
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c14366 h t _x24 _x37 _x29 _x7)
  have h8 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h9 : p true 0 4 := Classical.byContradiction (fun t => c14368 h t _x13 h8 _x20 h7 _x24 h6 h5 h4 h2 _x37 h1 h0)
  have h10 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h11 : ¬ p false 0 2 := fun t => c94 h h7 t _x13 h10 h1 h5
  have h12 : p true 0 2 := Classical.byContradiction (fun t => c2 h h11 t)
  have h13 : ¬ p false 2 3 := fun t => c792 h h5 h1 t _x13 _x20 h6
  have h14 : ¬ p false 0 1 := fun t => c504 h h7 t h1 h10 _x20 h6
  have h15 : ¬ p false 0 6 := fun t => c610 h t h7 h5 h1 h10 _x20
  have h16 : ¬ p false 0 4 := fun t => c14369 h t _x26 h8 _x20 h7 _x24 h6 h5 h10 h1 h0
  have h17 : p false 0 3 := Classical.byContradiction (fun t => c929 h h14 t h16 h15 _x7 h13 _x14 h3)
  have h18 : ¬ p false 1 6 := fun t => c568 h h7 h17 h10 _x20 t h5
  have h19 : ¬ p false 1 4 := fun t => c552 h h7 h17 h1 t _x20 h6
  have h20 : p true 1 6 := Classical.byContradiction (fun t => c11 h h18 t)
  have h21 : p true 1 4 := Classical.byContradiction (fun t => c9 h h19 t)
  exact c14355 h h21 h20 _x37 _x20 _x24 h4 _x29 h5 h12 h9 _x26 h0
theorem c14371 (_x4 : p false 0 4) (_x26 : ¬ p true 0 5) (_x25 : p true 0 4) (_x33 : p true 2 3) (_x35 : p true 2 5) (_x20 : p false 4 6) (_x5 : p false 0 5) (_x24 : p true 0 3) (_x21 : p false 5 6) (_x10 : p false 1 5) (_x36 : p true 2 6) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x8 : p false 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h1 : ¬ p false 0 1 := fun t => c504 h _x5 t _x8 h0 _x20 _x21
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h h1 t)
  have h3 : ¬ p false 1 6 := fun t => c596 h _x5 _x4 h0 _x8 t _x21
  have h4 : ¬ p false 3 6 := fun t => c608 h _x5 _x4 _x20 t _x8 _x10
  have h5 : p true 1 6 := Classical.byContradiction (fun t => c11 h h3 t)
  have h6 : p true 3 6 := Classical.byContradiction (fun t => c18 h h4 t)
  have h7 : ¬ p true 5 6 := fun t => c307 h _x24 h2 h5 t _x35 _x33
  have h8 : ¬ p true 4 6 := fun t => c237 h _x25 _x24 _x33 _x28 h5 t
  have h9 : ¬ p true 1 5 := fun t => c359 h _x27 _x24 _x33 _x35 t h5
  have h10 : ¬ p true 3 5 := fun t => c365 h _x27 _x24 t _x35 _x28 h5
  have h11 : ¬ p true 1 4 := fun t => c241 h _x25 _x24 _x33 _x36 h5 t
  have h12 : ¬ p true 2 4 := fun t => c247 h _x25 _x24 h6 h5 _x28 t
  exact c1789 h h11 h12 _x37 h8 _x26 h9 h10 h7
theorem c14372 (_x13 : p false 2 4) (_x14 : ¬ p false 2 5) (_x20 : p false 4 6) (_x24 : p true 0 3) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : p false 5 6 := Classical.byContradiction (fun t => c14315 h t _x37 _x29 _x7)
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c14366 h t _x24 _x37 _x29 _x7)
  have h5 : ¬ p false 0 1 := fun t => c504 h h4 t h2 h1 _x20 h3
  have h6 : p false 1 5 := Classical.byContradiction (fun t => c14110 h t _x37 _x29 _x7)
  have h7 : ¬ p false 0 6 := fun t => c610 h t h4 h6 h2 h1 _x20
  have h8 : ¬ p false 2 6 := fun t => c13889 h t _x37 _x29 _x7
  have h9 : p true 2 6 := Classical.byContradiction (fun t => c15 h h8 t)
  have h10 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h11 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h12 : ¬ p false 2 3 := fun t => c792 h h6 h2 t _x13 _x20 h3
  have h13 : p true 2 3 := Classical.byContradiction (fun t => c12 h h12 t)
  have h14 : p true 0 4 := Classical.byContradiction (fun t => c14368 h t _x13 h0 _x20 h4 _x24 h3 h6 h9 h10 _x37 h2 h11)
  have h15 : ¬ p true 0 5 := fun t => c14370 h t _x13 _x14 _x20 _x24 _x37 _x29 _x7
  have h16 : ¬ p false 0 4 := fun t => c14371 h t h15 h14 h13 h0 _x20 h4 _x24 h3 h6 h9 h10 _x37 h2 h11
  have h17 : p false 0 3 := Classical.byContradiction (fun t => c929 h h5 t h16 h7 _x7 h12 _x14 h8)
  have h18 : ¬ p false 1 6 := fun t => c568 h h4 h17 h1 _x20 t h6
  have h19 : ¬ p false 1 4 := fun t => c552 h h4 h17 h2 t _x20 h3
  have h20 : p true 1 6 := Classical.byContradiction (fun t => c11 h h18 t)
  have h21 : p true 1 4 := Classical.byContradiction (fun t => c9 h h19 t)
  exact c241 h h14 _x24 h13 h9 h20 h21
theorem c14373 (_x26 : p true 0 5) (_x13 : ¬ p false 2 4) (_x14 : ¬ p false 2 5) (_x20 : p false 4 6) (_x5 : p false 0 5) (_x24 : p true 0 3) (_x21 : p false 5 6) (_x10 : p false 1 5) (_x15 : ¬ p false 2 6) (_x16 : p false 3 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : ¬ p false 0 1 := fun t => c504 h _x5 t _x8 _x16 _x20 _x21
  have h2 : ¬ p false 0 6 := fun t => c610 h t _x5 _x10 _x8 _x16 _x20
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : ¬ p false 0 4 := fun t => c14369 h t _x26 h0 _x20 _x5 _x24 _x21 _x10 _x16 _x8 h4
  have h6 : p true 0 4 := Classical.byContradiction (fun t => c4 h h5 t)
  have h7 : p false 0 3 := Classical.byContradiction (fun t => c928 h h1 t h5 h2 _x7 _x13 _x14 _x15)
  have h8 : ¬ p false 1 6 := fun t => c9126 h _x7 h5 _x13 _x16 h2 h1 _x14 _x15 t _x10 _x20
  have h9 : ¬ p false 1 4 := fun t => c552 h _x5 h7 _x8 t _x20 _x21
  have h10 : p true 1 6 := Classical.byContradiction (fun t => c11 h h8 t)
  have h11 : p true 1 4 := Classical.byContradiction (fun t => c9 h h9 t)
  exact c473 h _x26 h6 h11 h10 h3 h0
theorem c14374 (_x25 : ¬ p true 0 4) (_x26 : ¬ p true 0 5) (_x34 : p true 2 4) (_x35 : p true 2 5) (_x20 : p false 4 6) (_x5 : p false 0 5) (_x24 : p true 0 3) (_x21 : p false 5 6) (_x10 : p false 1 5) (_x36 : p true 2 6) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x8 : p false 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h1 : ¬ p false 0 1 := fun t => c504 h _x5 t _x8 h0 _x20 _x21
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h h1 t)
  have h3 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h4 : ¬ p true 5 6 := fun t => c14168 h _x20 _x24 h2 _x5 _x25 t _x10 _x36 _x37 _x8 _x28
  have h5 : ¬ p false 1 6 := fun t => c596 h _x5 h3 h0 _x8 t _x21
  have h6 : ¬ p false 3 6 := fun t => c608 h _x5 h3 _x20 t _x8 _x10
  have h7 : p true 1 6 := Classical.byContradiction (fun t => c11 h h5 t)
  have h8 : p true 3 6 := Classical.byContradiction (fun t => c18 h h6 t)
  have h9 : ¬ p true 3 5 := fun t => c365 h _x27 _x24 t _x35 _x28 h7
  have h10 : ¬ p true 1 5 := fun t => c289 h _x24 h2 t _x35 _x36 h8
  have h11 : ¬ p true 1 4 := fun t => c169 h _x24 h2 t _x34 _x36 h8
  have h12 : ¬ p true 4 6 := fun t => c149 h _x24 h2 _x28 _x34 t h8
  exact c1799 h _x25 h11 _x37 h12 _x26 h10 h9 h4
theorem c14375 (_x4 : p false 0 4) (_x25 : p true 0 4) (_x34 : p true 2 4) (_x20 : p false 4 6) (_x5 : p false 0 5) (_x24 : p true 0 3) (_x21 : p false 5 6) (_x10 : p false 1 5) (_x16 : p false 3 4) (_x8 : p false 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p false 1 6 := fun t => c596 h _x5 _x4 _x16 _x8 t _x21
  have h1 : ¬ p false 3 6 := fun t => c608 h _x5 _x4 _x20 t _x8 _x10
  have h2 : p true 1 6 := Classical.byContradiction (fun t => c11 h h0 t)
  have h3 : p true 3 6 := Classical.byContradiction (fun t => c18 h h1 t)
  exact c247 h _x25 _x24 h3 h2 _x28 _x34
theorem c14376 (_x14 : ¬ p false 2 5) (_x20 : p false 4 6) (_x24 : p true 0 3) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : p false 5 6 := Classical.byContradiction (fun t => c14315 h t _x37 _x29 _x7)
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c14366 h t _x24 _x37 _x29 _x7)
  have h4 : ¬ p false 0 1 := fun t => c504 h h3 t h1 h0 _x20 h2
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h h4 t)
  have h6 : p false 1 5 := Classical.byContradiction (fun t => c14110 h t _x37 _x29 _x7)
  have h7 : ¬ p false 0 6 := fun t => c610 h t h3 h6 h1 h0 _x20
  have h8 : ¬ p false 2 6 := fun t => c13889 h t _x37 _x29 _x7
  have h9 : p true 2 6 := Classical.byContradiction (fun t => c15 h h8 t)
  have h10 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h11 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h12 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h13 : ¬ p false 2 4 := fun t => c14372 h t _x14 _x20 _x24 _x37 _x29 _x7
  have h14 : p true 2 4 := Classical.byContradiction (fun t => c13 h h13 t)
  have h15 : ¬ p true 0 5 := fun t => c14373 h t h13 _x14 _x20 h3 _x24 h2 h6 h8 h0 h1 _x7
  have h16 : p true 0 4 := Classical.byContradiction (fun t => c14374 h t h15 h14 h12 _x20 h3 _x24 h2 h6 h9 h10 _x37 h1 h11)
  have h17 : ¬ p false 0 4 := fun t => c14375 h t h16 h14 _x20 h3 _x24 h2 h6 h0 h1 h11
  have h18 : p false 0 3 := Classical.byContradiction (fun t => c928 h h4 t h17 h7 _x7 h13 _x14 h8)
  have h19 : ¬ p false 1 6 := fun t => c9126 h _x7 h17 h13 h0 h7 h4 _x14 h8 t h6 _x20
  have h20 : ¬ p false 1 4 := fun t => c552 h h3 h18 h1 t _x20 h2
  have h21 : p true 1 6 := Classical.byContradiction (fun t => c11 h h19 t)
  have h22 : p true 1 4 := Classical.byContradiction (fun t => c9 h h20 t)
  have h23 : ¬ p true 4 5 := fun t => c485 h h10 h16 t h12 h11 h21
  have h24 : ¬ p true 1 5 := fun t => c479 h h10 h16 h14 h12 t h21
  have h25 : ¬ p true 5 6 := fun t => c427 h h16 h5 h21 t h12 h14
  have h26 : ¬ p true 3 6 := fun t => c247 h h16 _x24 t h21 h11 h14
  have h27 : ¬ p true 2 3 := fun t => c241 h h16 _x24 t h9 h21 h22
  exact c1689 h _x29 h27 _x37 h26 h15 h24 h23 h25
theorem c14377 (_x13 : p false 2 4) (_x26 : p true 0 5) (_x14 : p false 2 5) (_x20 : p false 4 6) (_x5 : p false 0 5) (_x24 : p true 0 3) (_x21 : p false 5 6) (_x10 : p false 1 5) (_x36 : p true 2 6) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x8 : p false 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h1 : ¬ p false 0 1 := fun t => c504 h _x5 t _x8 h0 _x20 _x21
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h h1 t)
  have h3 : ¬ p false 2 3 := fun t => c792 h _x10 _x8 t _x13 _x20 _x21
  have h4 : ¬ p false 3 6 := fun t => c822 h _x10 _x8 t _x20 _x13 _x14
  have h5 : ¬ p true 0 4 := fun t => c14346 h _x20 _x14 _x13 t _x26 _x24 _x21 _x10 _x36 _x27 _x37 _x8 _x28
  have h6 : ¬ p false 1 6 := fun t => c802 h t _x8 h0 _x13 _x14 _x21
  have h7 : p true 2 3 := Classical.byContradiction (fun t => c12 h h3 t)
  have h8 : p true 3 6 := Classical.byContradiction (fun t => c18 h h4 t)
  have h9 : ¬ p true 5 6 := fun t => c14168 h _x20 _x24 h2 _x5 h5 t _x10 _x36 _x37 _x8 _x28
  have h10 : ¬ p true 2 5 := fun t => c14368 h h5 _x13 t _x20 _x5 _x24 _x21 _x10 _x36 _x27 _x37 _x8 _x28
  have h11 : p true 1 6 := Classical.byContradiction (fun t => c11 h h6 t)
  have h12 : ¬ p true 1 5 := fun t => c361 h _x26 _x24 h7 _x36 h11 t
  have h13 : ¬ p true 3 5 := fun t => c271 h _x26 h2 _x28 _x36 h8 t
  have h14 : p true 2 4 := Classical.byContradiction (fun t => c14323 h t h10 h12 h13 h7 h9 h5 _x24 _x27 _x37 _x28)
  have h15 : ¬ p true 1 4 := fun t => c167 h _x27 h2 t h14 h7 h8
  have h16 : ¬ p true 4 6 := fun t => c187 h _x24 h2 h11 t h14 h7
  exact c1797 h h5 h15 _x37 h16 h12 h10 h13 h9
theorem c14378 (_x25 : ¬ p true 0 4) (_x34 : p true 2 4) (_x26 : p true 0 5) (_x20 : p false 4 6) (_x5 : p false 0 5) (_x24 : p true 0 3) (_x21 : p false 5 6) (_x10 : p false 1 5) (_x36 : p true 2 6) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : ¬ p false 0 1 := fun t => c504 h _x5 t h1 h0 _x20 _x21
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h h2 t)
  have h4 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h5 : ¬ p true 5 6 := fun t => c14168 h _x20 _x24 h3 _x5 _x25 t _x10 _x36 _x37 h1 _x28
  have h6 : ¬ p false 1 6 := fun t => c596 h _x5 h4 h0 h1 t _x21
  have h7 : ¬ p false 3 6 := fun t => c608 h _x5 h4 _x20 t h1 _x10
  have h8 : ¬ p true 2 5 := fun t => c14369 h h4 _x26 t _x20 _x5 _x24 _x21 _x10 h0 h1 _x28
  have h9 : p true 1 6 := Classical.byContradiction (fun t => c11 h h6 t)
  have h10 : p true 3 6 := Classical.byContradiction (fun t => c18 h h7 t)
  have h11 : ¬ p true 4 6 := fun t => c13615 h t _x34 h5 _x26 _x24 h3 h9 _x27 _x37 _x29 _x28
  have h12 : ¬ p true 1 5 := fun t => c369 h _x26 _x24 h10 _x36 _x28 t
  have h13 : ¬ p true 3 5 := fun t => c271 h _x26 h3 _x28 _x36 h10 t
  have h14 : ¬ p true 1 4 := fun t => c169 h _x24 h3 t _x34 _x36 h10
  exact c1797 h _x25 h14 _x37 h11 h12 h8 h13 h5
theorem c14379 (_x9 : p false 1 4) (_x18 : p false 3 6) (_x13 : ¬ p false 2 4) (_x14 : p false 2 5) (_x1 : ¬ p false 0 1) (_x6 : ¬ p false 0 6) (_x20 : p false 4 6) (_x5 : p false 0 5) (_x21 : p false 5 6) (_x10 : p false 1 5) (_x15 : ¬ p false 2 6) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 0 3 := fun t => c552 h _x5 t _x8 _x9 _x20 _x21
  exact c14284 h _x18 _x9 _x1 h0 _x14 _x6 _x20 _x13 _x5 _x10 _x15 _x8 _x7
theorem c14380 (_x32 : p true 1 6) (_x26 : p true 0 5) (_x20 : p false 4 6) (_x24 : p true 0 3) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h2 : ¬ p false 2 6 := fun t => c13889 h t _x37 _x29 _x7
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c15 h h2 t)
  have h4 : p false 1 5 := Classical.byContradiction (fun t => c14110 h t _x37 _x29 _x7)
  have h5 : p false 5 6 := Classical.byContradiction (fun t => c14315 h t _x37 _x29 _x7)
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c14366 h t _x24 _x37 _x29 _x7)
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h8 : p false 2 5 := Classical.byContradiction (fun t => c14376 h t _x20 _x24 _x37 _x29 _x7)
  have h9 : ¬ p false 2 4 := fun t => c14377 h t _x26 h8 _x20 h6 _x24 h5 h4 h3 h1 _x37 h7 h0
  have h10 : p true 2 4 := Classical.byContradiction (fun t => c13 h h9 t)
  have h11 : p true 0 4 := Classical.byContradiction (fun t => c14378 h t h10 _x26 _x20 h6 _x24 h5 h4 h3 h1 _x37 _x29 h0)
  have h12 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h13 : ¬ p false 0 1 := fun t => c504 h h6 t h7 h12 _x20 h5
  have h14 : ¬ p false 0 6 := fun t => c610 h t h6 h4 h7 h12 _x20
  have h15 : ¬ p true 1 5 := fun t => c481 h _x26 h11 h10 h3 _x32 t
  have h16 : ¬ p true 5 6 := fun t => c477 h _x26 h11 h10 h0 _x32 t
  have h17 : ¬ p true 3 6 := fun t => c247 h h11 _x24 t _x32 h0 h10
  have h18 : ¬ p true 4 5 := fun t => c501 h h1 _x26 t h10 h0 _x32
  have h19 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h17)
  have h20 : ¬ p false 1 4 := fun t => c14379 h t h19 h9 h8 h13 h14 _x20 h6 h5 h4 h2 h7 _x7
  have h21 : p true 1 4 := Classical.byContradiction (fun t => c9 h h20 t)
  have h22 : ¬ p true 2 3 := fun t => c241 h h11 _x24 t h3 _x32 h21
  have h23 : ¬ p true 2 5 := fun t => c473 h _x26 h11 h21 _x32 h3 t
  exact c1687 h _x29 h22 _x37 h17 h15 h23 h18 h16
theorem c14381 (_x26 : p true 0 5) (_x20 : p false 4 6) (_x24 : p true 0 3) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 2 5 := Classical.byContradiction (fun t => c14376 h t _x20 _x24 _x37 _x29 _x7)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : p false 5 6 := Classical.byContradiction (fun t => c14315 h t _x37 _x29 _x7)
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c14366 h t _x24 _x37 _x29 _x7)
  have h5 : ¬ p false 0 1 := fun t => c504 h h4 t h2 h1 _x20 h3
  have h6 : p false 1 5 := Classical.byContradiction (fun t => c14110 h t _x37 _x29 _x7)
  have h7 : ¬ p false 0 6 := fun t => c610 h t h4 h6 h2 h1 _x20
  have h8 : ¬ p false 2 6 := fun t => c13889 h t _x37 _x29 _x7
  have h9 : p true 2 6 := Classical.byContradiction (fun t => c15 h h8 t)
  have h10 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h11 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h12 : ¬ p false 2 4 := fun t => c14377 h t _x26 h0 _x20 h4 _x24 h3 h6 h9 h10 _x37 h2 h11
  have h13 : p true 2 4 := Classical.byContradiction (fun t => c13 h h12 t)
  have h14 : p true 0 4 := Classical.byContradiction (fun t => c14378 h t h13 _x26 _x20 h4 _x24 h3 h6 h9 h10 _x37 _x29 h11)
  have h15 : ¬ p false 0 4 := fun t => c14375 h t h14 h13 _x20 h4 _x24 h3 h6 h1 h2 h11
  have h16 : ¬ p true 1 6 := fun t => c14380 h t _x26 _x20 _x24 _x37 _x29 _x7
  have h17 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h16)
  have h18 : ¬ p false 0 3 := fun t => c568 h h4 t h1 _x20 h17 h6
  have h19 : ¬ p false 2 3 := fun t => c850 h h17 h6 h0 t h1 _x20
  exact c930 h h5 h18 h15 h7 _x7 h19 h12 h8
theorem c14382 (_x34 : ¬ p true 2 4) (_x30 : ¬ p true 1 4) (_x35 : ¬ p true 2 5) (_x42 : ¬ p true 5 6) (_x25 : ¬ p true 0 4) (_x26 : ¬ p true 0 5) (_x24 : p true 0 3) (_x36 : p true 2 6) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x28 : p true 1 2) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c1808 h _x25 _x30 _x34 _x37 _x26 _x35 t _x42)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c1810 h _x25 _x30 _x34 _x37 _x26 t _x35 _x42)
  exact c363 h _x27 _x24 h0 h1 _x28 _x36
theorem c14383 (_x30 : ¬ p true 1 4) (_x35 : ¬ p true 2 5) (_x42 : ¬ p true 5 6) (_x25 : ¬ p true 0 4) (_x32 : p true 1 6) (_x33 : p true 2 3) (_x26 : ¬ p true 0 5) (_x22 : p true 0 1) (_x24 : p true 0 3) (_x36 : p true 2 6) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x28 : p true 1 2) : False := by
  have h0 : p true 2 4 := Classical.byContradiction (fun t => c14382 h t _x30 _x35 _x42 _x25 _x26 _x24 _x36 _x27 _x37 _x28)
  have h1 : ¬ p true 4 6 := fun t => c187 h _x24 _x22 _x32 t h0 _x33
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c1798 h _x25 _x30 _x37 h1 _x26 _x35 t _x42)
  have h3 : p true 1 5 := Classical.byContradiction (fun t => c1800 h _x25 _x30 _x37 h1 _x26 t _x35 _x42)
  exact c363 h _x27 _x24 h2 h3 _x28 _x36
theorem c14384 (_x34 : ¬ p true 2 4) (_x30 : p true 1 4) (_x36 : p true 2 6) (_x39 : p true 3 6) (_x26 : ¬ p true 0 5) (_x23 : p true 0 2) (_x25 : ¬ p true 0 4) (_x41 : ¬ p true 4 6) (_x22 : p true 0 1) (_x42 : ¬ p true 5 6) (_x35 : ¬ p true 2 5) : False := by
  have h0 : ¬ p true 3 5 := fun t => c10641 h _x36 _x25 _x30 _x35 _x23 _x42 _x41 _x22 _x39 t _x34 _x26
  exact c10696 h _x25 _x35 h0 _x23 _x42 _x36 _x39 _x41 _x22 _x34 _x26
theorem c14385 (_x25 : ¬ p true 0 4) (_x32 : p true 1 6) (_x39 : p true 3 6) (_x13 : p false 2 4) (_x26 : ¬ p true 0 5) (_x20 : p false 4 6) (_x5 : p false 0 5) (_x24 : p true 0 3) (_x21 : p false 5 6) (_x10 : p false 1 5) (_x36 : p true 2 6) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x8 : p false 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p false 2 3 := fun t => c792 h _x10 _x8 t _x13 _x20 _x21
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c12 h h0 t)
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h3 : ¬ p false 0 2 := fun t => c94 h _x5 t _x13 h2 _x8 _x10
  have h4 : p true 0 2 := Classical.byContradiction (fun t => c2 h h3 t)
  have h5 : ¬ p false 0 1 := fun t => c504 h _x5 t _x8 h2 _x20 _x21
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h h5 t)
  have h7 : ¬ p true 5 6 := fun t => c14168 h _x20 _x24 h6 _x5 _x25 t _x10 _x36 _x37 _x8 _x28
  have h8 : ¬ p true 2 5 := fun t => c14368 h _x25 _x13 t _x20 _x5 _x24 _x21 _x10 _x36 _x27 _x37 _x8 _x28
  have h9 : p true 1 4 := Classical.byContradiction (fun t => c14383 h t h8 h7 _x25 _x32 h1 _x26 h6 _x24 _x36 _x27 _x37 _x28)
  have h10 : ¬ p true 2 4 := fun t => c169 h _x24 h6 h9 t _x36 _x39
  have h11 : ¬ p true 4 6 := fun t => c197 h _x24 h4 _x28 h9 t _x39
  exact c14384 h h10 h9 _x36 _x39 _x26 h4 _x25 h11 h6 h7 h8
theorem c14386 (_x35 : p true 2 5) (_x30 : ¬ p true 1 4) (_x41 : ¬ p true 4 6) (_x34 : ¬ p true 2 4) (_x32 : p true 1 6) (_x33 : p true 2 3) (_x26 : ¬ p true 0 5) (_x22 : p true 0 1) (_x24 : p true 0 3) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 3 5 := fun t => c365 h _x27 _x24 t _x35 _x28 _x32
  have h1 : ¬ p true 5 6 := fun t => c307 h _x24 _x22 _x32 t _x35 _x33
  have h2 : ¬ p true 1 5 := fun t => c359 h _x27 _x24 _x33 _x35 t _x32
  exact c1789 h _x30 _x34 _x37 _x41 _x26 h2 h0 h1
theorem c14387 (_x42 : p true 5 6) (_x35 : ¬ p true 2 5) (_x30 : ¬ p true 1 4) (_x41 : ¬ p true 4 6) (_x34 : ¬ p true 2 4) (_x33 : p true 2 3) (_x26 : ¬ p true 0 5) (_x22 : p true 0 1) (_x24 : p true 0 3) (_x36 : p true 2 6) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 3 5 := fun t => c273 h _x24 _x22 _x28 _x36 _x42 t
  have h1 : ¬ p true 1 5 := fun t => c355 h _x27 _x24 _x33 _x28 t _x42
  exact c1791 h _x30 _x34 _x37 _x41 _x26 h1 _x35 h0
theorem c14388 (_x13 : p false 2 4) (_x26 : ¬ p true 0 5) (_x14 : p false 2 5) (_x20 : p false 4 6) (_x5 : p false 0 5) (_x24 : p true 0 3) (_x21 : p false 5 6) (_x10 : p false 1 5) (_x15 : ¬ p false 2 6) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h1 : ¬ p false 0 1 := fun t => c504 h _x5 t _x8 h0 _x20 _x21
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h h1 t)
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : ¬ p false 2 3 := fun t => c792 h _x10 _x8 t _x13 _x20 _x21
  have h6 : ¬ p false 3 6 := fun t => c822 h _x10 _x8 t _x20 _x13 _x14
  have h7 : ¬ p false 1 6 := fun t => c802 h t _x8 h0 _x13 _x14 _x21
  have h8 : p true 2 3 := Classical.byContradiction (fun t => c12 h h5 t)
  have h9 : p true 3 6 := Classical.byContradiction (fun t => c18 h h6 t)
  have h10 : p true 1 6 := Classical.byContradiction (fun t => c11 h h7 t)
  have h11 : p true 0 4 := Classical.byContradiction (fun t => c14385 h t h10 h9 _x13 _x26 _x20 _x5 _x24 _x21 _x10 h3 _x27 _x37 _x8 h4)
  have h12 : ¬ p true 2 4 := fun t => c183 h h11 h2 h10 h9 h8 t
  have h13 : ¬ p true 4 6 := fun t => c237 h h11 _x24 h8 h4 h10 t
  have h14 : ¬ p true 1 4 := fun t => c241 h h11 _x24 h8 h3 h10 t
  have h15 : ¬ p true 2 5 := fun t => c14386 h t h14 h13 h12 h10 h8 _x26 h2 _x24 _x27 _x37 h4
  have h16 : ¬ p true 5 6 := fun t => c14387 h t h15 h14 h13 h12 h8 _x26 h2 _x24 h3 _x27 _x37 h4
  have h17 : p true 1 5 := Classical.byContradiction (fun t => c1790 h h14 h12 _x37 h13 _x26 t h15 h16)
  have h18 : p true 3 5 := Classical.byContradiction (fun t => c14019 h h13 h16 h15 _x26 h8 h10 t _x24 _x5 _x15 _x27 _x37 _x8 _x7)
  exact c291 h _x27 h2 h17 h18 h8 h3
theorem c14389 (_x25 : ¬ p true 0 4) (_x34 : p true 2 4) (_x26 : ¬ p true 0 5) (_x20 : p false 4 6) (_x5 : p false 0 5) (_x24 : p true 0 3) (_x21 : p false 5 6) (_x10 : p false 1 5) (_x36 : p true 2 6) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x8 : p false 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h1 : ¬ p false 0 1 := fun t => c504 h _x5 t _x8 h0 _x20 _x21
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h h1 t)
  have h3 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h4 : ¬ p true 5 6 := fun t => c14168 h _x20 _x24 h2 _x5 _x25 t _x10 _x36 _x37 _x8 _x28
  have h5 : ¬ p true 2 5 := fun t => c14374 h _x25 _x26 _x34 t _x20 _x5 _x24 _x21 _x10 _x36 _x27 _x37 _x8 _x28
  have h6 : ¬ p false 3 6 := fun t => c608 h _x5 h3 _x20 t _x8 _x10
  have h7 : p true 3 6 := Classical.byContradiction (fun t => c18 h h6 t)
  have h8 : ¬ p true 1 4 := fun t => c169 h _x24 h2 t _x34 _x36 h7
  have h9 : ¬ p true 4 6 := fun t => c149 h _x24 h2 _x28 _x34 t h7
  have h10 : p true 3 5 := Classical.byContradiction (fun t => c1798 h _x25 h8 _x37 h9 _x26 h5 t h4)
  have h11 : p true 1 5 := Classical.byContradiction (fun t => c1800 h _x25 h8 _x37 h9 _x26 t h5 h4)
  exact c363 h _x27 _x24 h10 h11 _x28 _x36
theorem c14390 (_x9 : p false 1 4) (_x4 : ¬ p false 0 4) (_x13 : ¬ p false 2 4) (_x14 : p false 2 5) (_x1 : ¬ p false 0 1) (_x6 : ¬ p false 0 6) (_x20 : p false 4 6) (_x5 : p false 0 5) (_x21 : p false 5 6) (_x15 : ¬ p false 2 6) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 2 3 := fun t => c796 h _x9 _x8 t _x14 _x21 _x20
  have h1 : ¬ p false 0 3 := fun t => c552 h _x5 t _x8 _x9 _x20 _x21
  exact c930 h _x1 h1 _x4 _x6 _x7 h0 _x13 _x15
theorem c14391 (_x35 : p true 2 5) (_x33 : ¬ p true 2 3) (_x32 : p true 1 6) (_x39 : ¬ p true 3 6) (_x25 : p true 0 4) (_x34 : p true 2 4) (_x26 : ¬ p true 0 5) (_x14 : p false 2 5) (_x1 : ¬ p false 0 1) (_x6 : ¬ p false 0 6) (_x20 : p false 4 6) (_x24 : p true 0 3) (_x10 : p false 1 5) (_x15 : ¬ p false 2 6) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h2 : ¬ p true 5 6 := fun t => c14283 h _x35 _x1 h0 _x14 _x24 _x6 _x20 _x34 _x25 t _x10 _x15 h1 _x28
  have h3 : ¬ p true 4 5 := fun t => c485 h _x27 _x25 t _x35 _x28 _x32
  have h4 : ¬ p true 1 5 := fun t => c479 h _x27 _x25 _x34 _x35 t _x32
  exact c1689 h _x29 _x33 _x37 _x39 _x26 h4 h3 h2
theorem c14392 (_x42 : p true 5 6) (_x35 : ¬ p true 2 5) (_x33 : ¬ p true 2 3) (_x39 : ¬ p true 3 6) (_x25 : p true 0 4) (_x34 : p true 2 4) (_x26 : ¬ p true 0 5) (_x22 : p true 0 1) (_x36 : p true 2 6) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 4 5 := fun t => c393 h _x25 _x22 _x28 _x36 _x42 t
  have h1 : ¬ p true 1 5 := fun t => c475 h _x27 _x25 _x34 _x28 t _x42
  exact c1691 h _x29 _x33 _x37 _x39 _x26 h1 _x35 h0
theorem c14393 (_x35 : ¬ p true 2 5) (_x33 : ¬ p true 2 3) (_x28 : p true 1 2) (_x39 : ¬ p true 3 6) (_x25 : p true 0 4) (_x34 : p true 2 4) (_x26 : ¬ p true 0 5) (_x22 : p true 0 1) (_x36 : p true 2 6) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) : False := by
  have h0 : ¬ p true 5 6 := fun t => c14392 h t _x35 _x33 _x39 _x25 _x34 _x26 _x22 _x36 _x27 _x37 _x29 _x28
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c1688 h _x29 _x33 _x37 _x39 _x26 _x35 t h0)
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c1690 h _x29 _x33 _x37 _x39 _x26 t _x35 h0)
  exact c483 h _x27 _x25 h1 h2 _x28 _x36
theorem c14394 (_x32 : p true 1 6) (_x30 : p true 1 4) (_x25 : p true 0 4) (_x34 : p true 2 4) (_x26 : ¬ p true 0 5) (_x14 : p false 2 5) (_x1 : ¬ p false 0 1) (_x6 : ¬ p false 0 6) (_x20 : p false 4 6) (_x24 : p true 0 3) (_x10 : p false 1 5) (_x15 : ¬ p false 2 6) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h1 : ¬ p true 3 6 := fun t => c249 h _x25 _x24 t h0 _x28 _x30
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : ¬ p true 2 3 := fun t => c241 h _x25 _x24 t h0 _x32 _x30
  have h4 : ¬ p true 2 5 := fun t => c14391 h t h3 _x32 h1 _x25 _x34 _x26 _x14 _x1 _x6 _x20 _x24 _x10 _x15 _x27 _x37 _x29 _x28
  exact c14393 h h4 h3 _x28 h1 _x25 _x34 _x26 h2 h0 _x27 _x37 _x29
theorem c14395 (_x20 : p false 4 6) (_x24 : p true 0 3) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 0 5 := Classical.byContradiction (fun t => c14366 h t _x24 _x37 _x29 _x7)
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c14315 h t _x37 _x29 _x7)
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c14110 h t _x37 _x29 _x7)
  have h3 : ¬ p false 2 6 := fun t => c13889 h t _x37 _x29 _x7
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c15 h h3 t)
  have h5 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h6 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h8 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h9 : ¬ p false 0 6 := fun t => c610 h t h0 h2 h7 h6 _x20
  have h10 : ¬ p false 0 1 := fun t => c504 h h0 t h7 h6 _x20 h1
  have h11 : p false 2 5 := Classical.byContradiction (fun t => c14376 h t _x20 _x24 _x37 _x29 _x7)
  have h12 : ¬ p true 0 5 := fun t => c14381 h t _x20 _x24 _x37 _x29 _x7
  have h13 : ¬ p false 2 4 := fun t => c14388 h t h12 h11 _x20 h0 _x24 h1 h2 h3 h5 _x37 h7 _x7
  have h14 : p true 2 4 := Classical.byContradiction (fun t => c13 h h13 t)
  have h15 : p true 0 4 := Classical.byContradiction (fun t => c14389 h t h14 h12 _x20 h0 _x24 h1 h2 h4 h5 _x37 h7 h8)
  have h16 : ¬ p false 0 4 := fun t => c14375 h t h15 h14 _x20 h0 _x24 h1 h2 h6 h7 h8
  have h17 : ¬ p false 1 4 := fun t => c14390 h t h16 h13 h11 h10 h9 _x20 h0 h1 h3 h7 _x7
  have h18 : p true 1 4 := Classical.byContradiction (fun t => c9 h h17 t)
  have h19 : ¬ p true 1 6 := fun t => c14394 h t h18 h15 h14 h12 h11 h10 h9 _x20 _x24 h2 h3 h5 _x37 _x29 h8
  have h20 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h19)
  have h21 : ¬ p false 0 3 := fun t => c568 h h0 t h6 _x20 h20 h2
  have h22 : ¬ p false 2 3 := fun t => c850 h h20 h2 h11 t h6 _x20
  exact c930 h h10 h21 h16 h9 _x7 h22 h13 h3
theorem c14396 (_x25 : ¬ p true 0 4) (_x13 : p false 2 4) (_x26 : p true 0 5) (_x20 : ¬ p false 4 6) (_x5 : p false 0 5) (_x24 : p true 0 3) (_x21 : p false 5 6) (_x10 : p false 1 5) (_x36 : p true 2 6) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h1 : ¬ p false 0 2 := fun t => c94 h _x5 t _x13 h0 _x8 _x10
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h h1 t)
  have h3 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h6 : ¬ p false 1 6 := fun t => c596 h _x5 h5 h0 _x8 t _x21
  have h7 : ¬ p false 0 6 := fun t => c594 h t h5 h0 _x8 _x10 _x21
  have h8 : ¬ p false 2 3 := fun t => c136 h _x5 h5 _x13 t _x8 _x10
  have h9 : p true 1 6 := Classical.byContradiction (fun t => c11 h h6 t)
  have h10 : p true 2 3 := Classical.byContradiction (fun t => c12 h h8 t)
  have h11 : ¬ p true 4 5 := fun t => c439 h _x26 h2 h4 h9 h3 t
  have h12 : ¬ p true 5 6 := fun t => c357 h _x26 _x24 h10 h4 h9 t
  have h13 : ¬ p true 1 5 := fun t => c361 h _x26 _x24 h10 _x36 h9 t
  have h14 : ¬ p true 3 5 := fun t => c381 h _x27 _x26 t h10 h4 h9
  have h15 : ¬ p true 1 4 := fun t => c235 h _x27 _x24 h10 h4 t h3
  have h16 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h11)
  have h17 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h15)
  have h18 : ¬ p false 3 6 := fun t => c588 h _x5 h5 h17 _x8 t _x21
  have h19 : p true 3 6 := Classical.byContradiction (fun t => c18 h h18 t)
  have h20 : ¬ p false 0 1 := fun t => c14105 h _x13 h18 h7 h16 h1 t _x20 h6 _x5 h0 _x8 _x7
  have h21 : ¬ p true 2 5 := fun t => c367 h _x26 _x24 h19 h9 h4 t
  have h22 : p true 0 1 := Classical.byContradiction (fun t => c1 h h20 t)
  have h23 : p true 2 4 := Classical.byContradiction (fun t => c14323 h t h21 h13 h14 h10 h12 _x25 _x24 _x27 _x37 h4)
  exact c187 h _x24 h22 h9 h3 h23 h10
theorem c14397 (_x14 : ¬ p false 2 5) (_x9 : p false 1 4) (_x25 : p true 0 4) (_x13 : p false 2 4) (_x26 : p true 0 5) (_x41 : p true 4 6) (_x5 : p false 0 5) (_x24 : p true 0 3) (_x21 : p false 5 6) (_x15 : ¬ p false 2 6) (_x16 : p false 3 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : ¬ p true 1 6 := fun t => c487 h _x26 _x25 _x41 t h1 h2
  have h4 : ¬ p true 3 5 := fun t => c693 h _x25 _x24 t h2 h0 _x41
  have h5 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h3)
  have h6 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h4)
  have h7 : ¬ p false 0 4 := fun t => c596 h _x5 t _x16 _x8 h5 _x21
  have h8 : ¬ p false 0 3 := fun t => c564 h _x5 t _x16 _x9 h5 _x21
  have h9 : ¬ p false 0 6 := fun t => c616 h t _x5 h6 _x16 _x9 h5
  have h10 : ¬ p false 2 3 := fun t => c826 h h5 _x9 _x13 t h6 _x21
  have h11 : p true 2 3 := Classical.byContradiction (fun t => c12 h h10 t)
  have h12 : p false 0 1 := Classical.byContradiction (fun t => c929 h t h8 h7 h9 _x7 h10 _x14 _x15)
  have h13 : ¬ p true 3 6 := fun t => c729 h _x26 _x25 _x41 t h11 h2
  have h14 : ¬ p false 3 6 := fun t => c516 h _x5 h12 _x9 _x16 t _x21
  exact c18 h h14 h13
theorem c14398 (_x13 : p false 2 4) (_x26 : p true 0 5) (_x24 : p true 0 3) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 4 6 := fun t => c14395 h t _x24 _x37 _x29 _x7
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c20 h h0 t)
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c14366 h t _x24 _x37 _x29 _x7)
  have h3 : p false 5 6 := Classical.byContradiction (fun t => c14315 h t _x37 _x29 _x7)
  have h4 : p false 1 5 := Classical.byContradiction (fun t => c14110 h t _x37 _x29 _x7)
  have h5 : ¬ p false 2 6 := fun t => c13889 h t _x37 _x29 _x7
  have h6 : p true 2 6 := Classical.byContradiction (fun t => c15 h h5 t)
  have h7 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h8 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h9 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h10 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h11 : ¬ p false 0 2 := fun t => c94 h h2 t _x13 h8 h9 h4
  have h12 : p true 0 4 := Classical.byContradiction (fun t => c14396 h t _x13 _x26 h0 h2 _x24 h3 h4 h6 h7 _x37 h9 _x7)
  have h13 : ¬ p true 1 4 := fun t => c14365 h t h1 h12 _x26 _x24 h6 h7 _x37 _x29 h10
  have h14 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h13)
  have h15 : p false 2 5 := Classical.byContradiction (fun t => c14397 h t h14 h12 _x13 _x26 h1 h2 _x24 h3 h5 h8 h9 _x7)
  have h16 : ¬ p false 0 1 := fun t => c38 h h2 t h9 h8 _x13 h15
  have h17 : ¬ p false 1 6 := fun t => c802 h t h9 h8 _x13 h15 h3
  have h18 : ¬ p false 0 3 := fun t => c110 h h2 t h9 h14 _x13 h15
  have h19 : ¬ p false 3 6 := fun t => c824 h h14 h9 t h3 h15 _x13
  have h20 : p true 1 6 := Classical.byContradiction (fun t => c11 h h17 t)
  have h21 : p false 0 4 := Classical.byContradiction (fun t => c1136 h h16 h11 h18 t h17 h5 h19 h0)
  have h22 : ¬ p true 2 3 := fun t => c237 h h12 _x24 t h10 h20 h1
  have h23 : ¬ p false 2 3 := fun t => c136 h h2 h21 _x13 t h9 h4
  exact c12 h h23 h22
theorem c14399 (_x9 : p false 1 4) (_x4 : p false 0 4) (_x13 : ¬ p false 2 4) (_x26 : p true 0 5) (_x20 : ¬ p false 4 6) (_x5 : p false 0 5) (_x24 : p true 0 3) (_x21 : p false 5 6) (_x10 : p false 1 5) (_x16 : p false 3 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 1 6 := fun t => c596 h _x5 _x4 _x16 _x8 t _x21
  have h1 : p true 1 6 := Classical.byContradiction (fun t => c11 h h0 t)
  have h2 : ¬ p false 0 6 := fun t => c594 h t _x4 _x16 _x8 _x10 _x21
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h6 : ¬ p false 3 6 := fun t => c588 h _x5 _x4 _x9 _x8 t _x21
  have h7 : p true 3 6 := Classical.byContradiction (fun t => c18 h h6 t)
  have h8 : ¬ p true 2 5 := fun t => c367 h _x26 _x24 h7 h1 h5 t
  have h9 : ¬ p true 0 1 := fun t => c149 h _x24 t h5 h3 h4 h7
  have h10 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h8)
  have h11 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h9)
  have h12 : ¬ p false 2 3 := fun t => c50 h _x5 h11 _x9 _x16 t h10
  have h13 : ¬ p false 0 2 := fun t => c98 h _x4 t h10 _x10 _x8 _x16
  exact c1586 h h13 _x7 h12 _x13 h2 h0 h6 _x20
theorem c14400 (_x4 : p false 0 4) (_x26 : p true 0 5) (_x24 : p true 0 3) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 2 4 := fun t => c14398 h t _x26 _x24 _x37 _x29 _x7
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c13 h h0 t)
  have h2 : ¬ p false 4 6 := fun t => c14395 h t _x24 _x37 _x29 _x7
  have h3 : p true 4 6 := Classical.byContradiction (fun t => c20 h h2 t)
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c14366 h t _x24 _x37 _x29 _x7)
  have h5 : p false 5 6 := Classical.byContradiction (fun t => c14315 h t _x37 _x29 _x7)
  have h6 : p false 1 5 := Classical.byContradiction (fun t => c14110 h t _x37 _x29 _x7)
  have h7 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h8 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h9 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h10 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h11 : ¬ p false 1 6 := fun t => c596 h h4 _x4 h8 h9 t h5
  have h12 : p true 1 6 := Classical.byContradiction (fun t => c11 h h11 t)
  have h13 : ¬ p false 1 4 := fun t => c14399 h t _x4 h0 _x26 h2 h4 _x24 h5 h6 h8 h9 _x7
  have h14 : p true 1 4 := Classical.byContradiction (fun t => c9 h h13 t)
  have h15 : ¬ p true 2 5 := fun t => c495 h h7 _x26 t h10 h14 h3
  have h16 : ¬ p true 2 3 := fun t => c235 h h7 _x24 t h10 h14 h3
  have h17 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h15)
  have h18 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h16)
  have h19 : ¬ p false 0 2 := fun t => c98 h _x4 t h17 h6 h9 h8
  have h20 : ¬ p false 0 1 := fun t => c58 h _x4 t h6 h17 h18 h8
  have h21 : p true 0 2 := Classical.byContradiction (fun t => c2 h h19 t)
  have h22 : p true 0 1 := Classical.byContradiction (fun t => c1 h h20 t)
  have h23 : ¬ p true 5 6 := fun t => c433 h _x26 h21 h10 h14 h3 t
  exact c13615 h h3 h1 h23 _x26 _x24 h22 h12 h7 _x37 _x29 h10
theorem c14401 (_x14 : ¬ p false 2 5) (_x11 : p false 1 6) (_x9 : p false 1 4) (_x4 : ¬ p false 0 4) (_x13 : ¬ p false 2 4) (_x26 : p true 0 5) (_x41 : p true 4 6) (_x5 : p false 0 5) (_x24 : p true 0 3) (_x21 : p false 5 6) (_x15 : ¬ p false 2 6) (_x16 : p false 3 4) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 0 3 := fun t => c564 h _x5 t _x16 _x9 _x11 _x21
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h5 : ¬ p true 3 5 := fun t => c693 h h1 _x24 t h4 h3 _x41
  have h6 : ¬ p true 3 6 := fun t => c703 h _x26 _x24 t _x41 h2 h4
  have h7 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h5)
  have h8 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h6)
  have h9 : ¬ p false 0 6 := fun t => c616 h t _x5 h7 _x16 _x9 _x11
  have h10 : ¬ p false 0 1 := fun t => c516 h _x5 t _x9 _x16 h8 _x21
  exact c928 h h10 h0 _x4 h9 _x7 _x13 _x14 _x15
theorem c14402 (_x26 : p true 0 5) (_x24 : p true 0 3) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 4 6 := fun t => c14395 h t _x24 _x37 _x29 _x7
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c20 h h0 t)
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c14366 h t _x24 _x37 _x29 _x7)
  have h3 : p false 5 6 := Classical.byContradiction (fun t => c14315 h t _x37 _x29 _x7)
  have h4 : ¬ p false 2 6 := fun t => c13889 h t _x37 _x29 _x7
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c15 h h4 t)
  have h6 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h7 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h9 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h10 : ¬ p false 2 4 := fun t => c14398 h t _x26 _x24 _x37 _x29 _x7
  have h11 : p true 2 4 := Classical.byContradiction (fun t => c13 h h10 t)
  have h12 : ¬ p true 1 5 := fun t => c491 h h6 _x26 t h9 h11 h1
  have h13 : ¬ p false 0 4 := fun t => c14400 h t _x26 _x24 _x37 _x29 _x7
  have h14 : p true 0 4 := Classical.byContradiction (fun t => c4 h h13 t)
  have h15 : ¬ p true 1 4 := fun t => c14365 h t h1 h14 _x26 _x24 h5 h6 _x37 _x29 h9
  have h16 : ¬ p true 1 6 := fun t => c14364 h t h12 h1 h11 h14 _x26 _x24 h6 _x37 _x29 h9
  have h17 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h15)
  have h18 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h16)
  have h19 : ¬ p false 0 3 := fun t => c564 h h2 t h7 h17 h18 h3
  have h20 : p false 2 5 := Classical.byContradiction (fun t => c14401 h t h18 h17 h13 h10 _x26 h1 h2 _x24 h3 h4 h7 _x7)
  have h21 : ¬ p false 2 3 := fun t => c834 h h18 h17 h7 t h20 h3
  have h22 : p true 2 3 := Classical.byContradiction (fun t => c12 h h21 t)
  have h23 : ¬ p true 5 6 := fun t => c673 h _x26 _x24 h22 h11 h1 t
  have h24 : ¬ p true 3 5 := fun t => c727 h _x26 h14 h1 h5 h22 t
  have h25 : ¬ p true 4 5 := fun t => c679 h _x26 _x24 h22 h5 h1 t
  have h26 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h24)
  have h27 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h25)
  have h28 : ¬ p false 0 6 := fun t => c616 h t h2 h26 h7 h17 h18
  have h29 : p false 0 1 := Classical.byContradiction (fun t => c930 h t h19 h13 h28 _x7 h21 h10 h4)
  have h30 : ¬ p false 3 6 := fun t => c516 h h2 h29 h17 h7 t h3
  have h31 : ¬ p false 0 2 := fun t => c40 h t h29 h8 h7 h27 h20
  have h32 : p true 3 6 := Classical.byContradiction (fun t => c18 h h30 t)
  have h33 : p true 0 2 := Classical.byContradiction (fun t => c2 h h31 t)
  have h34 : p true 0 1 := Classical.byContradiction (fun t => c12646 h h11 h23 _x29 h15 _x24 h24 t h16 h32 h22 h33 h1)
  exact c149 h _x24 h34 h9 h11 h1 h32
theorem c14403 (_x35 : p true 2 5) (_x34 : ¬ p true 2 4) (_x22 : p true 0 1) (_x30 : ¬ p true 1 4) (_x33 : p true 2 3) (_x32 : p true 1 6) (_x25 : ¬ p true 0 4) (_x26 : ¬ p true 0 5) (_x24 : p true 0 3) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 1 5 := fun t => c359 h _x27 _x24 _x33 _x35 t _x32
  have h1 : ¬ p true 3 5 := fun t => c365 h _x27 _x24 t _x35 _x28 _x32
  have h2 : ¬ p true 5 6 := fun t => c307 h _x24 _x22 _x32 t _x35 _x33
  exact c1809 h _x25 _x30 _x34 _x37 _x26 h0 h1 h2
theorem c14404 (_x25 : ¬ p true 0 4) (_x13 : p false 2 4) (_x26 : ¬ p true 0 5) (_x20 : ¬ p false 4 6) (_x5 : p false 0 5) (_x24 : p true 0 3) (_x21 : p false 5 6) (_x10 : p false 1 5) (_x36 : p true 2 6) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h1 : ¬ p false 0 2 := fun t => c94 h _x5 t _x13 h0 _x8 _x10
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h5 : ¬ p false 1 6 := fun t => c596 h _x5 h4 h0 _x8 t _x21
  have h6 : ¬ p false 0 6 := fun t => c594 h t h4 h0 _x8 _x10 _x21
  have h7 : ¬ p false 2 3 := fun t => c136 h _x5 h4 _x13 t _x8 _x10
  have h8 : p true 1 6 := Classical.byContradiction (fun t => c11 h h5 t)
  have h9 : p true 2 3 := Classical.byContradiction (fun t => c12 h h7 t)
  have h10 : ¬ p true 1 4 := fun t => c235 h _x27 _x24 h9 h3 t h2
  have h11 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h10)
  have h12 : ¬ p false 3 6 := fun t => c588 h _x5 h4 h11 _x8 t _x21
  have h13 : p true 3 6 := Classical.byContradiction (fun t => c18 h h12 t)
  have h14 : p false 2 5 := Classical.byContradiction (fun t => c1581 h h1 _x7 h7 t h6 h5 h12 _x20)
  have h15 : ¬ p false 0 1 := fun t => c38 h _x5 t _x8 h0 _x13 h14
  have h16 : p true 0 1 := Classical.byContradiction (fun t => c1 h h15 t)
  have h17 : ¬ p true 2 4 := fun t => c149 h _x24 h16 h3 t h2 h13
  have h18 : ¬ p true 2 5 := fun t => c14403 h t h17 h16 h10 h9 h8 _x25 _x26 _x24 _x27 _x37 h3
  have h19 : p true 5 6 := Classical.byContradiction (fun t => c14382 h h17 h10 h18 t _x25 _x26 _x24 _x36 _x27 _x37 h3)
  have h20 : ¬ p true 3 5 := fun t => c273 h _x24 h16 h3 _x36 h19 t
  exact c14167 h h17 h18 h8 h13 h20 _x24 _x5 _x25 h19 _x10 _x37 _x8 h3
theorem c14405 (_x12 : p false 2 3) (_x19 : p false 4 5) (_x1 : ¬ p false 0 1) (_x9 : p false 1 4) (_x2 : ¬ p false 0 2) (_x13 : p false 2 4) (_x20 : ¬ p false 4 6) (_x5 : p false 0 5) (_x21 : p false 5 6) (_x10 : p false 1 5) (_x15 : ¬ p false 2 6) (_x8 : p false 1 3) : False := by
  have h0 : ¬ p false 0 4 := fun t => c136 h _x5 t _x13 _x12 _x8 _x10
  have h1 : ¬ p false 0 3 := fun t => c118 h _x5 t _x12 _x13 _x9 _x10
  have h2 : ¬ p false 1 6 := fun t => c790 h t _x8 _x12 _x13 _x19 _x21
  have h3 : ¬ p false 3 6 := fun t => c828 h _x10 _x9 _x13 _x12 t _x21
  exact c1136 h _x1 _x2 h1 h0 h2 _x15 h3 _x20
theorem c14406 (_x1 : ¬ p false 0 1) (_x14 : ¬ p false 2 5) (_x9 : p false 1 4) (_x25 : p true 0 4) (_x13 : p false 2 4) (_x20 : ¬ p false 4 6) (_x5 : p false 0 5) (_x24 : p true 0 3) (_x21 : p false 5 6) (_x10 : p false 1 5) (_x15 : ¬ p false 2 6) (_x27 : p true 0 6) (_x16 : p false 3 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : ¬ p true 3 5 := fun t => c693 h _x25 _x24 t h2 h1 h0
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h3)
  have h5 : ¬ p false 0 2 := fun t => c94 h _x5 t _x13 _x16 _x8 _x10
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h8 : ¬ p true 4 5 := fun t => c387 h _x27 h7 h6 h2 t h0
  have h9 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h8)
  have h10 : ¬ p false 2 3 := fun t => c14405 h t h9 _x1 _x9 h5 _x13 _x20 _x5 _x21 _x10 _x15 _x8
  have h11 : p true 2 3 := Classical.byContradiction (fun t => c12 h h10 t)
  have h12 : ¬ p true 1 6 := fun t => c237 h _x25 _x24 h11 h6 t h0
  have h13 : ¬ p true 3 6 := fun t => c145 h _x25 h7 h6 h11 t h0
  have h14 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h12)
  have h15 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h13)
  have h16 : ¬ p false 0 4 := fun t => c596 h _x5 t _x16 _x8 h14 _x21
  have h17 : ¬ p false 0 3 := fun t => c564 h _x5 t _x16 _x9 h14 _x21
  have h18 : ¬ p false 0 6 := fun t => c616 h t _x5 h4 _x16 _x9 h14
  exact c8909 h _x7 h16 _x1 _x14 h17 h15 h14 _x15 h18 _x10 h9
theorem c14407 (_x14 : ¬ p false 2 5) (_x30 : ¬ p true 1 4) (_x13 : p false 2 4) (_x24 : p true 0 3) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h3 : ¬ p false 2 6 := fun t => c13889 h t _x37 _x29 _x7
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c15 h h3 t)
  have h5 : p false 1 5 := Classical.byContradiction (fun t => c14110 h t _x37 _x29 _x7)
  have h6 : p false 5 6 := Classical.byContradiction (fun t => c14315 h t _x37 _x29 _x7)
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c14366 h t _x24 _x37 _x29 _x7)
  have h8 : ¬ p false 4 6 := fun t => c14395 h t _x24 _x37 _x29 _x7
  have h9 : ¬ p true 0 5 := fun t => c14402 h t _x24 _x37 _x29 _x7
  have h10 : p true 0 4 := Classical.byContradiction (fun t => c14404 h t _x13 h9 h8 h7 _x24 h6 h5 h4 h2 _x37 h1 _x7)
  have h11 : p true 4 6 := Classical.byContradiction (fun t => c20 h h8 t)
  have h12 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h13 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h14 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h15 : ¬ p true 3 5 := fun t => c693 h h10 _x24 t h14 h4 h11
  have h16 : ¬ p true 5 6 := fun t => c14276 h h14 _x24 h11 _x13 h7 h10 t h4 h2 h13
  have h17 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h15)
  have h18 : p false 0 1 := Classical.byContradiction (fun t => c14406 h t _x14 h0 h10 _x13 h8 h7 _x24 h6 h5 h3 h2 h12 h1 _x7)
  have h19 : ¬ p false 2 3 := fun t => c46 h h7 h18 h0 _x13 t h17
  have h20 : ¬ p false 3 6 := fun t => c516 h h7 h18 h0 h12 t h6
  have h21 : p true 2 3 := Classical.byContradiction (fun t => c12 h h19 t)
  have h22 : p true 3 6 := Classical.byContradiction (fun t => c18 h h20 t)
  have h23 : ¬ p true 1 6 := fun t => c237 h h10 _x24 h21 h13 t h11
  have h24 : ¬ p true 4 5 := fun t => c675 h h2 _x24 h21 h14 t h11
  have h25 : ¬ p true 0 1 := fun t => c145 h h10 t h13 h21 h22 h11
  exact c1343 h h25 _x29 _x30 h23 h9 h15 h24 h16
theorem c14408 (_x30 : ¬ p true 1 4) (_x13 : p false 2 4) (_x24 : p true 0 3) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h2 : ¬ p false 2 6 := fun t => c13889 h t _x37 _x29 _x7
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c15 h h2 t)
  have h4 : p false 1 5 := Classical.byContradiction (fun t => c14110 h t _x37 _x29 _x7)
  have h5 : p false 5 6 := Classical.byContradiction (fun t => c14315 h t _x37 _x29 _x7)
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c14366 h t _x24 _x37 _x29 _x7)
  have h7 : ¬ p false 4 6 := fun t => c14395 h t _x24 _x37 _x29 _x7
  have h8 : ¬ p true 0 5 := fun t => c14402 h t _x24 _x37 _x29 _x7
  have h9 : p true 0 4 := Classical.byContradiction (fun t => c14404 h t _x13 h8 h7 h6 _x24 h5 h4 h3 h1 _x37 h0 _x7)
  have h10 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h11 : ¬ p false 0 2 := fun t => c94 h h6 t _x13 h10 h0 h4
  have h12 : p true 4 6 := Classical.byContradiction (fun t => c20 h h7 t)
  have h13 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h14 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h15 : p false 2 5 := Classical.byContradiction (fun t => c14407 h t _x30 _x13 _x24 _x37 _x29 _x7)
  have h16 : ¬ p false 0 1 := fun t => c38 h h6 t h0 h10 _x13 h15
  have h17 : ¬ p false 1 6 := fun t => c802 h t h0 h10 _x13 h15 h5
  have h18 : ¬ p false 0 3 := fun t => c110 h h6 t h0 h14 _x13 h15
  have h19 : ¬ p false 3 6 := fun t => c824 h h14 h0 t h5 h15 _x13
  have h20 : p true 1 6 := Classical.byContradiction (fun t => c11 h h17 t)
  have h21 : p false 0 4 := Classical.byContradiction (fun t => c1136 h h16 h11 h18 t h17 h2 h19 h7)
  have h22 : ¬ p true 2 3 := fun t => c237 h h9 _x24 t h13 h20 h12
  have h23 : ¬ p false 2 3 := fun t => c136 h h6 h21 _x13 t h0 h4
  exact c12 h h23 h22
theorem c14409 (_x14 : ¬ p false 2 5) (_x13 : p false 2 4) (_x24 : p true 0 3) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c14110 h t _x37 _x29 _x7)
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c14315 h t _x37 _x29 _x7)
  have h2 : ¬ p false 2 6 := fun t => c13889 h t _x37 _x29 _x7
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c15 h h2 t)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h6 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c14366 h t _x24 _x37 _x29 _x7)
  have h8 : ¬ p false 4 6 := fun t => c14395 h t _x24 _x37 _x29 _x7
  have h9 : ¬ p true 0 5 := fun t => c14402 h t _x24 _x37 _x29 _x7
  have h10 : p true 0 4 := Classical.byContradiction (fun t => c14404 h t _x13 h9 h8 h7 _x24 h1 h0 h3 h6 _x37 h5 _x7)
  have h11 : p true 1 4 := Classical.byContradiction (fun t => c14408 h t _x13 _x24 _x37 _x29 _x7)
  have h12 : ¬ p true 3 6 := fun t => c249 h h10 _x24 t h3 h4 h11
  have h13 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h12)
  have h14 : p true 4 6 := Classical.byContradiction (fun t => c20 h h8 t)
  have h15 : ¬ p true 2 3 := fun t => c235 h h6 _x24 t h4 h11 h14
  have h16 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h15)
  have h17 : ¬ p false 1 4 := fun t => c828 h h0 t _x13 h16 h13 h1
  have h18 : ¬ p false 0 4 := fun t => c136 h h7 t _x13 h16 h5 h0
  have h19 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h20 : ¬ p false 0 2 := fun t => c94 h h7 t _x13 h19 h5 h0
  have h21 : p true 0 2 := Classical.byContradiction (fun t => c2 h h20 t)
  have h22 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h23 : p false 4 5 := Classical.byContradiction (fun t => c1474 h h20 _x7 _x14 h2 h18 h17 t h8)
  have h24 : ¬ p true 1 5 := fun t => c451 h h6 h21 h22 t h11 h14
  have h25 : ¬ p true 5 6 := fun t => c467 h h6 h10 h11 h4 h22 t
  have h26 : ¬ p false 1 6 := fun t => c790 h t h5 h16 _x13 h23 h1
  have h27 : p true 4 5 := Classical.byContradiction (fun t => c1689 h _x29 h15 _x37 h12 h9 h24 t h25)
  have h28 : p true 1 6 := Classical.byContradiction (fun t => c11 h h26 t)
  exact c455 h h6 h21 h22 h27 h11 h28
theorem c14410 (_x13 : p false 2 4) (_x24 : p true 0 3) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p true 0 5 := fun t => c14402 h t _x24 _x37 _x29 _x7
  have h1 : ¬ p false 4 6 := fun t => c14395 h t _x24 _x37 _x29 _x7
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c20 h h1 t)
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c14366 h t _x24 _x37 _x29 _x7)
  have h4 : p false 5 6 := Classical.byContradiction (fun t => c14315 h t _x37 _x29 _x7)
  have h5 : p false 1 5 := Classical.byContradiction (fun t => c14110 h t _x37 _x29 _x7)
  have h6 : ¬ p false 2 6 := fun t => c13889 h t _x37 _x29 _x7
  have h7 : p true 2 6 := Classical.byContradiction (fun t => c15 h h6 t)
  have h8 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h9 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h10 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h11 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h12 : ¬ p false 0 2 := fun t => c94 h h3 t _x13 h9 h10 h5
  have h13 : p true 0 2 := Classical.byContradiction (fun t => c2 h h12 t)
  have h14 : p true 0 4 := Classical.byContradiction (fun t => c14404 h t _x13 h0 h1 h3 _x24 h4 h5 h7 h8 _x37 h10 _x7)
  have h15 : p true 1 4 := Classical.byContradiction (fun t => c14408 h t _x13 _x24 _x37 _x29 _x7)
  have h16 : ¬ p true 3 6 := fun t => c249 h h14 _x24 t h7 h11 h15
  have h17 : ¬ p true 2 3 := fun t => c235 h h8 _x24 t h11 h15 h2
  have h18 : p false 2 5 := Classical.byContradiction (fun t => c14409 h t _x13 _x24 _x37 _x29 _x7)
  have h19 : ¬ p false 0 1 := fun t => c38 h h3 t h10 h9 _x13 h18
  have h20 : ¬ p false 1 6 := fun t => c802 h t h10 h9 _x13 h18 h4
  have h21 : p true 0 1 := Classical.byContradiction (fun t => c1 h h19 t)
  have h22 : p true 1 6 := Classical.byContradiction (fun t => c11 h h20 t)
  have h23 : ¬ p true 5 6 := fun t => c12317 h t h13 h16 h17 h15 h14 _x37 h3 h7 h5 h21 h2 h11 _x29
  exact c12319 h h23 h13 _x29 h22 h16 h17 h0 h14 _x37 h7 h21 h2
theorem c14411 (_x14 : ¬ p false 2 5) (_x18 : ¬ p false 3 6) (_x9 : p false 1 4) (_x6 : ¬ p false 0 6) (_x11 : ¬ p false 1 6) (_x13 : ¬ p false 2 4) (_x20 : ¬ p false 4 6) (_x5 : p false 0 5) (_x10 : p false 1 5) (_x16 : p false 3 4) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 0 2 := Classical.byContradiction (fun t => c1576 h t _x7 _x13 _x14 _x6 _x11 _x18 _x20)
  have h1 : p false 2 3 := Classical.byContradiction (fun t => c1566 h _x7 t _x13 _x14 _x6 _x11 _x18 _x20)
  exact c86 h _x5 h0 h1 _x16 _x9 _x10
theorem c14412 (_x9 : p false 1 4) (_x4 : p false 0 4) (_x13 : ¬ p false 2 4) (_x20 : ¬ p false 4 6) (_x5 : p false 0 5) (_x24 : p true 0 3) (_x21 : p false 5 6) (_x10 : p false 1 5) (_x16 : p false 3 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 0 6 := fun t => c594 h t _x4 _x16 _x8 _x10 _x21
  have h1 : ¬ p false 1 6 := fun t => c596 h _x5 _x4 _x16 _x8 t _x21
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h3 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : ¬ p false 3 6 := fun t => c588 h _x5 _x4 _x9 _x8 t _x21
  have h6 : p true 3 6 := Classical.byContradiction (fun t => c18 h h5 t)
  have h7 : ¬ p true 0 1 := fun t => c149 h _x24 t h4 h2 h3 h6
  have h8 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h7)
  have h9 : p false 2 5 := Classical.byContradiction (fun t => c14411 h t h5 _x9 h0 h1 _x13 _x20 _x5 _x10 _x16 _x7)
  have h10 : ¬ p false 0 2 := fun t => c98 h _x4 t h9 _x10 _x8 _x16
  have h11 : ¬ p false 2 3 := fun t => c50 h _x5 h8 _x9 _x16 t h9
  exact c1586 h h10 _x7 h11 _x13 h0 h1 h5 _x20
theorem c14413 (_x22 : p true 0 1) (_x35 : p true 2 5) (_x33 : ¬ p true 2 3) (_x30 : p true 1 4) (_x34 : p true 2 4) (_x26 : ¬ p true 0 5) (_x41 : p true 4 6) (_x24 : p true 0 3) (_x36 : p true 2 6) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) : False := by
  have h0 : ¬ p true 3 6 := fun t => c169 h _x24 _x22 _x30 _x34 _x36 t
  have h1 : ¬ p true 5 6 := fun t => c395 h _x27 _x22 _x30 _x34 _x35 t
  have h2 : ¬ p true 1 5 := fun t => c407 h _x27 _x22 t _x35 _x34 _x41
  have h3 : ¬ p true 4 5 := fun t => c399 h _x27 _x22 _x30 t _x35 _x36
  exact c1689 h _x29 _x33 _x37 h0 _x26 h2 h3 h1
theorem c14414 (_x35 : p true 2 5) (_x33 : ¬ p true 2 3) (_x30 : p true 1 4) (_x32 : p true 1 6) (_x25 : ¬ p true 0 4) (_x34 : p true 2 4) (_x26 : ¬ p true 0 5) (_x41 : p true 4 6) (_x24 : p true 0 3) (_x21 : p false 5 6) (_x10 : p false 1 5) (_x36 : p true 2 6) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) : False := by
  have h0 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h2 : ¬ p true 3 5 := fun t => c691 h _x27 _x24 t _x35 _x34 _x41
  have h3 : ¬ p true 0 1 := fun t => c14413 h t _x35 _x33 _x30 _x34 _x26 _x41 _x24 _x36 _x27 _x37 _x29
  have h4 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h3)
  have h5 : p true 0 2 := Classical.byContradiction (fun t => c1011 h h3 t _x25 _x26 _x29 _x33 _x37 h2)
  have h6 : ¬ p false 3 6 := fun t => c534 h h0 h4 _x10 _x21 t h1
  have h7 : ¬ p true 3 6 := fun t => c213 h _x24 h5 _x34 _x30 _x32 t
  exact c18 h h6 h7
theorem c14415 (_x42 : p true 5 6) (_x39 : ¬ p true 3 6) (_x22 : p true 0 1) (_x23 : p true 0 2) (_x35 : ¬ p true 2 5) (_x33 : ¬ p true 2 3) (_x30 : p true 1 4) (_x34 : p true 2 4) (_x26 : ¬ p true 0 5) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 4 5 := fun t => c383 h _x27 _x22 _x28 _x34 t _x42
  have h1 : ¬ p true 1 5 := fun t => c443 h _x27 _x23 _x34 _x30 t _x42
  exact c1691 h _x29 _x33 _x37 _x39 _x26 h1 _x35 h0
theorem c14416 (_x25 : ¬ p true 0 4) (_x24 : p true 0 3) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 2 4 := fun t => c14410 h t _x24 _x37 _x29 _x7
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c13 h h0 t)
  have h2 : ¬ p true 0 5 := fun t => c14402 h t _x24 _x37 _x29 _x7
  have h3 : ¬ p false 4 6 := fun t => c14395 h t _x24 _x37 _x29 _x7
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c20 h h3 t)
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c14366 h t _x24 _x37 _x29 _x7)
  have h6 : p false 5 6 := Classical.byContradiction (fun t => c14315 h t _x37 _x29 _x7)
  have h7 : p false 1 5 := Classical.byContradiction (fun t => c14110 h t _x37 _x29 _x7)
  have h8 : ¬ p false 2 6 := fun t => c13889 h t _x37 _x29 _x7
  have h9 : p true 2 6 := Classical.byContradiction (fun t => c15 h h8 t)
  have h10 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h11 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h12 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h13 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h14 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h15 : ¬ p false 1 6 := fun t => c596 h h5 h14 h11 h12 t h6
  have h16 : p true 1 6 := Classical.byContradiction (fun t => c11 h h15 t)
  have h17 : ¬ p false 1 4 := fun t => c14412 h t h14 h0 h3 h5 _x24 h6 h7 h11 h12 _x7
  have h18 : p true 1 4 := Classical.byContradiction (fun t => c9 h h17 t)
  have h19 : ¬ p true 2 3 := fun t => c235 h h10 _x24 t h13 h18 h4
  have h20 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h19)
  have h21 : ¬ p true 2 5 := fun t => c14414 h t h19 h18 h16 _x25 h1 h2 h4 _x24 h6 h7 h9 h10 _x37 _x29
  have h22 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h21)
  have h23 : ¬ p false 0 2 := fun t => c98 h h14 t h22 h7 h12 h11
  have h24 : ¬ p false 0 1 := fun t => c58 h h14 t h7 h22 h20 h11
  have h25 : p true 0 2 := Classical.byContradiction (fun t => c2 h h23 t)
  have h26 : p true 0 1 := Classical.byContradiction (fun t => c1 h h24 t)
  have h27 : ¬ p true 3 6 := fun t => c213 h _x24 h25 h1 h18 h16 t
  have h28 : ¬ p true 5 6 := fun t => c14415 h t h27 h26 h25 h21 h19 h18 h1 h2 h10 _x37 _x29 h13
  have h29 : p true 4 5 := Classical.byContradiction (fun t => c1688 h _x29 h19 _x37 h27 h2 h21 t h28)
  have h30 : p true 1 5 := Classical.byContradiction (fun t => c1690 h _x29 h19 _x37 h27 h2 t h21 h28)
  exact c413 h h25 h26 h30 h29 h4 h9
theorem c14417 (_x1 : ¬ p false 0 1) (_x14 : ¬ p false 2 5) (_x9 : p false 1 4) (_x24 : p true 0 3) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c14110 h t _x37 _x29 _x7)
  have h4 : p false 5 6 := Classical.byContradiction (fun t => c14315 h t _x37 _x29 _x7)
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c14366 h t _x24 _x37 _x29 _x7)
  have h6 : ¬ p false 4 6 := fun t => c14395 h t _x24 _x37 _x29 _x7
  have h7 : ¬ p false 2 4 := fun t => c14410 h t _x24 _x37 _x29 _x7
  have h8 : ¬ p false 0 4 := fun t => c14412 h _x9 t h7 h6 h5 _x24 h4 h3 h2 h1 _x7
  have h9 : p true 0 4 := Classical.byContradiction (fun t => c14416 h t _x24 _x37 _x29 _x7)
  have h10 : p true 2 4 := Classical.byContradiction (fun t => c13 h h7 t)
  have h11 : ¬ p true 0 5 := fun t => c14402 h t _x24 _x37 _x29 _x7
  have h12 : p true 4 6 := Classical.byContradiction (fun t => c20 h h6 t)
  have h13 : ¬ p false 2 6 := fun t => c13889 h t _x37 _x29 _x7
  have h14 : p true 2 6 := Classical.byContradiction (fun t => c15 h h13 t)
  have h15 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h16 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h17 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h18 : ¬ p false 0 6 := fun t => c12325 h h8 _x37 h5 h14 h3 _x1 h6 _x7 _x29 t
  have h19 : p false 0 3 := Classical.byContradiction (fun t => c928 h _x1 t h8 h18 _x7 h7 _x14 h13)
  have h20 : ¬ p true 3 6 := fun t => c149 h _x24 h17 h16 h10 h12 t
  have h21 : ¬ p true 1 5 := fun t => c407 h h15 h17 t h0 h10 h12
  have h22 : ¬ p true 5 6 := fun t => c389 h h9 h17 h16 h0 t h12
  have h23 : ¬ p true 4 5 := fun t => c387 h h15 h17 h16 h0 t h12
  have h24 : ¬ p false 1 6 := fun t => c564 h h5 h19 h2 _x9 t h4
  have h25 : p true 2 3 := Classical.byContradiction (fun t => c1689 h _x29 t _x37 h20 h11 h21 h23 h22)
  have h26 : p true 1 6 := Classical.byContradiction (fun t => c11 h h24 t)
  exact c237 h h9 _x24 h25 h16 h26 h12
theorem c14418 (_x14 : ¬ p false 2 5) (_x30 : ¬ p true 1 4) (_x24 : p true 0 3) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c14416 h t _x24 _x37 _x29 _x7)
  have h2 : ¬ p false 2 4 := fun t => c14410 h t _x24 _x37 _x29 _x7
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c13 h h2 t)
  have h4 : ¬ p true 0 5 := fun t => c14402 h t _x24 _x37 _x29 _x7
  have h5 : ¬ p false 4 6 := fun t => c14395 h t _x24 _x37 _x29 _x7
  have h6 : p true 4 6 := Classical.byContradiction (fun t => c20 h h5 t)
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c14366 h t _x24 _x37 _x29 _x7)
  have h8 : p false 5 6 := Classical.byContradiction (fun t => c14315 h t _x37 _x29 _x7)
  have h9 : ¬ p false 2 6 := fun t => c13889 h t _x37 _x29 _x7
  have h10 : p true 2 6 := Classical.byContradiction (fun t => c15 h h9 t)
  have h11 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h12 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h13 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h14 : ¬ p true 3 5 := fun t => c693 h h1 _x24 t h13 h10 h6
  have h15 : p false 0 1 := Classical.byContradiction (fun t => c14417 h t _x14 h0 _x24 _x37 _x29 _x7)
  have h16 : ¬ p false 3 6 := fun t => c516 h h7 h15 h0 h11 t h8
  have h17 : p true 3 6 := Classical.byContradiction (fun t => c18 h h16 t)
  have h18 : ¬ p true 1 6 := fun t => c247 h h1 _x24 h17 t h12 h3
  have h19 : ¬ p true 0 1 := fun t => c149 h _x24 t h12 h3 h6 h17
  have h20 : ¬ p true 5 6 := fun t => c705 h h1 _x24 h17 t h13 h3
  have h21 : ¬ p true 4 5 := fun t => c701 h h1 _x24 h17 h10 h13 t
  exact c1343 h h19 _x29 _x30 h18 h4 h14 h21 h20
theorem c14419 (_x32 : p true 1 6) (_x22 : p true 0 1) (_x9 : p false 1 4) (_x25 : p true 0 4) (_x34 : p true 2 4) (_x26 : ¬ p true 0 5) (_x41 : p true 4 6) (_x5 : p false 0 5) (_x24 : p true 0 3) (_x10 : p false 1 5) (_x36 : p true 2 6) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 3 6 := fun t => c149 h _x24 _x22 _x28 _x34 _x41 t
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h2 : ¬ p true 2 3 := fun t => c237 h _x25 _x24 t _x28 _x32 _x41
  have h3 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h2)
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c14393 h t h2 _x28 h0 _x25 _x34 _x26 _x22 _x36 _x27 _x37 _x29)
  have h5 : ¬ p false 0 2 := fun t => c86 h _x5 t h3 h1 _x9 _x10
  have h6 : ¬ p true 5 6 := fun t => c389 h _x25 _x22 _x28 h4 t _x41
  have h7 : p true 0 2 := Classical.byContradiction (fun t => c2 h h5 t)
  exact c12319 h h6 h7 _x29 _x32 h0 h2 _x26 _x25 _x37 _x36 _x22 _x41
theorem c14420 (_x1 : ¬ p false 0 1) (_x30 : ¬ p true 1 4) (_x24 : p true 0 3) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 2 5 := Classical.byContradiction (fun t => c14418 h t _x30 _x24 _x37 _x29 _x7)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c14110 h t _x37 _x29 _x7)
  have h4 : p false 5 6 := Classical.byContradiction (fun t => c14315 h t _x37 _x29 _x7)
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c14366 h t _x24 _x37 _x29 _x7)
  have h6 : ¬ p false 4 6 := fun t => c14395 h t _x24 _x37 _x29 _x7
  have h7 : ¬ p false 2 4 := fun t => c14410 h t _x24 _x37 _x29 _x7
  have h8 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h9 : ¬ p false 0 4 := fun t => c14412 h h8 t h7 h6 h5 _x24 h4 h3 h2 h1 _x7
  have h10 : p true 0 4 := Classical.byContradiction (fun t => c14416 h t _x24 _x37 _x29 _x7)
  have h11 : p true 2 4 := Classical.byContradiction (fun t => c13 h h7 t)
  have h12 : ¬ p true 0 5 := fun t => c14402 h t _x24 _x37 _x29 _x7
  have h13 : p true 4 6 := Classical.byContradiction (fun t => c20 h h6 t)
  have h14 : ¬ p false 2 6 := fun t => c13889 h t _x37 _x29 _x7
  have h15 : p true 2 6 := Classical.byContradiction (fun t => c15 h h14 t)
  have h16 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h17 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h18 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h19 : ¬ p false 0 6 := fun t => c12325 h h9 _x37 h5 h15 h3 _x1 h6 _x7 _x29 t
  have h20 : ¬ p true 1 6 := fun t => c14419 h t h18 h8 h10 h11 h12 h13 h5 _x24 h3 h15 h16 _x37 _x29 h17
  have h21 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h20)
  have h22 : ¬ p false 0 3 := fun t => c564 h h5 t h2 h8 h21 h4
  have h23 : ¬ p false 2 3 := fun t => c834 h h21 h8 h2 t h0 h4
  exact c930 h _x1 h22 h9 h19 _x7 h23 h7 h14
theorem c14421 (_x35 : p true 2 5) (_x22 : ¬ p true 0 1) (_x32 : ¬ p true 1 6) (_x39 : p true 3 6) (_x30 : ¬ p true 1 4) (_x25 : p true 0 4) (_x34 : p true 2 4) (_x26 : ¬ p true 0 5) (_x41 : p true 4 6) (_x24 : p true 0 3) (_x36 : p true 2 6) (_x29 : ¬ p true 1 3) : False := by
  have h0 : ¬ p true 3 5 := fun t => c693 h _x25 _x24 t _x35 _x36 _x41
  have h1 : ¬ p true 5 6 := fun t => c705 h _x25 _x24 _x39 t _x35 _x34
  have h2 : ¬ p true 4 5 := fun t => c701 h _x25 _x24 _x39 _x36 _x35 t
  exact c1343 h _x22 _x29 _x30 _x32 _x26 h0 h2 h1
theorem c14422 (_x42 : p true 5 6) (_x35 : ¬ p true 2 5) (_x22 : ¬ p true 0 1) (_x32 : ¬ p true 1 6) (_x33 : p true 2 3) (_x30 : ¬ p true 1 4) (_x25 : p true 0 4) (_x34 : p true 2 4) (_x26 : ¬ p true 0 5) (_x24 : p true 0 3) (_x36 : p true 2 6) (_x29 : ¬ p true 1 3) : False := by
  have h0 : ¬ p true 4 5 := fun t => c681 h _x25 _x24 _x33 _x36 _x42 t
  have h1 : ¬ p true 3 5 := fun t => c697 h _x25 _x24 t _x42 _x36 _x34
  exact c1346 h _x22 _x29 _x30 _x32 _x26 _x35 h1 h0
theorem c14423 (_x30 : ¬ p true 1 4) (_x24 : p true 0 3) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c14416 h t _x24 _x37 _x29 _x7)
  have h1 : ¬ p false 2 4 := fun t => c14410 h t _x24 _x37 _x29 _x7
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c13 h h1 t)
  have h3 : ¬ p true 0 5 := fun t => c14402 h t _x24 _x37 _x29 _x7
  have h4 : ¬ p false 4 6 := fun t => c14395 h t _x24 _x37 _x29 _x7
  have h5 : p true 4 6 := Classical.byContradiction (fun t => c20 h h4 t)
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c14366 h t _x24 _x37 _x29 _x7)
  have h7 : p false 5 6 := Classical.byContradiction (fun t => c14315 h t _x37 _x29 _x7)
  have h8 : ¬ p false 2 6 := fun t => c13889 h t _x37 _x29 _x7
  have h9 : p true 2 6 := Classical.byContradiction (fun t => c15 h h8 t)
  have h10 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h11 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h12 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h13 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h14 : p false 2 5 := Classical.byContradiction (fun t => c14418 h t _x30 _x24 _x37 _x29 _x7)
  have h15 : p false 0 1 := Classical.byContradiction (fun t => c14420 h t _x30 _x24 _x37 _x29 _x7)
  have h16 : ¬ p false 3 6 := fun t => c516 h h6 h15 h13 h11 t h7
  have h17 : ¬ p false 2 3 := fun t => c50 h h6 h15 h13 h11 t h14
  have h18 : p true 3 6 := Classical.byContradiction (fun t => c18 h h16 t)
  have h19 : p true 2 3 := Classical.byContradiction (fun t => c12 h h17 t)
  have h20 : ¬ p true 1 6 := fun t => c247 h h0 _x24 h18 t h12 h2
  have h21 : ¬ p true 0 1 := fun t => c149 h _x24 t h12 h2 h5 h18
  have h22 : ¬ p true 2 5 := fun t => c14421 h t h21 h20 h18 _x30 h0 h2 h3 h5 _x24 h9 _x29
  have h23 : ¬ p true 5 6 := fun t => c14422 h t h22 h21 h20 h19 _x30 h0 h2 h3 _x24 h9 _x29
  have h24 : p true 3 5 := Classical.byContradiction (fun t => c1345 h h21 _x29 _x30 h20 h3 h22 t h23)
  have h25 : p true 4 5 := Classical.byContradiction (fun t => c1344 h h21 _x29 _x30 h20 h3 h22 t h23)
  exact c725 h h10 h0 h25 h24 h19 h9
theorem c14424 (_x22 : p true 0 1) (_x30 : p true 1 4) (_x25 : p true 0 4) (_x34 : p true 2 4) (_x26 : ¬ p true 0 5) (_x41 : p true 4 6) (_x24 : p true 0 3) (_x36 : p true 2 6) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 2 3 := fun t => c235 h _x27 _x24 t _x28 _x30 _x41
  have h1 : ¬ p true 3 6 := fun t => c249 h _x25 _x24 t _x36 _x28 _x30
  have h2 : ¬ p true 2 5 := fun t => c14413 h _x22 t h0 _x30 _x34 _x26 _x41 _x24 _x36 _x27 _x37 _x29
  exact c14393 h h2 h0 _x28 h1 _x25 _x34 _x26 _x22 _x36 _x27 _x37 _x29
theorem c14425 (_x14 : ¬ p false 2 5) (_x24 : p true 0 3) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 2 6 := fun t => c13889 h t _x37 _x29 _x7
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c15 h h0 t)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : p true 0 4 := Classical.byContradiction (fun t => c14416 h t _x24 _x37 _x29 _x7)
  have h4 : p true 1 4 := Classical.byContradiction (fun t => c14423 h t _x24 _x37 _x29 _x7)
  have h5 : ¬ p true 3 6 := fun t => c249 h h3 _x24 t h1 h2 h4
  have h6 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h5)
  have h7 : ¬ p false 4 6 := fun t => c14395 h t _x24 _x37 _x29 _x7
  have h8 : p true 4 6 := Classical.byContradiction (fun t => c20 h h7 t)
  have h9 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h10 : ¬ p true 2 3 := fun t => c235 h h9 _x24 t h2 h4 h8
  have h11 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h10)
  have h12 : p false 5 6 := Classical.byContradiction (fun t => c14315 h t _x37 _x29 _x7)
  have h13 : p false 1 5 := Classical.byContradiction (fun t => c14110 h t _x37 _x29 _x7)
  have h14 : ¬ p true 0 5 := fun t => c14402 h t _x24 _x37 _x29 _x7
  have h15 : ¬ p false 2 4 := fun t => c14410 h t _x24 _x37 _x29 _x7
  have h16 : p true 2 4 := Classical.byContradiction (fun t => c13 h h15 t)
  have h17 : ¬ p true 0 1 := fun t => c14424 h t h4 h3 h16 h14 h8 _x24 h1 h9 _x37 _x29 h2
  have h18 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h17)
  have h19 : ¬ p false 0 2 := fun t => c296 h t h18 h13 h12 h6 h11
  have h20 : p true 0 2 := Classical.byContradiction (fun t => c2 h h19 t)
  have h21 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h22 : ¬ p false 0 4 := fun t => c534 h t h18 h13 h12 h6 h21
  have h23 : p false 0 5 := Classical.byContradiction (fun t => c14366 h t _x24 _x37 _x29 _x7)
  have h24 : ¬ p false 1 4 := fun t => c516 h h23 h18 t h21 h6 h12
  have h25 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h26 : p false 4 5 := Classical.byContradiction (fun t => c1474 h h19 _x7 _x14 h0 h22 h24 t h7)
  have h27 : ¬ p true 1 5 := fun t => c471 h h9 h3 h4 t h25 h1
  have h28 : ¬ p true 5 6 := fun t => c467 h h9 h3 h4 h2 h25 t
  have h29 : ¬ p false 1 6 := fun t => c538 h h23 h18 t h6 h21 h26
  have h30 : p true 4 5 := Classical.byContradiction (fun t => c1689 h _x29 h10 _x37 h5 h14 h27 t h28)
  have h31 : p true 1 6 := Classical.byContradiction (fun t => c11 h h29 t)
  exact c455 h h9 h20 h25 h30 h4 h31
theorem c14426 (_x35 : p true 2 5) (_x32 : p true 1 6) (_x33 : ¬ p true 2 3) (_x39 : ¬ p true 3 6) (_x30 : p true 1 4) (_x25 : p true 0 4) (_x26 : ¬ p true 0 5) (_x36 : p true 2 6) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 1 5 := fun t => c471 h _x27 _x25 _x30 t _x35 _x36
  have h1 : ¬ p true 5 6 := fun t => c467 h _x27 _x25 _x30 _x28 _x35 t
  have h2 : ¬ p true 4 5 := fun t => c485 h _x27 _x25 t _x35 _x28 _x32
  exact c1689 h _x29 _x33 _x37 _x39 _x26 h0 h2 h1
theorem c14427 (_x42 : p true 5 6) (_x35 : ¬ p true 2 5) (_x32 : p true 1 6) (_x23 : p true 0 2) (_x33 : ¬ p true 2 3) (_x39 : ¬ p true 3 6) (_x25 : p true 0 4) (_x34 : p true 2 4) (_x26 : ¬ p true 0 5) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 4 5 := fun t => c441 h _x25 _x23 _x28 _x32 _x42 t
  have h1 : ¬ p true 1 5 := fun t => c475 h _x27 _x25 _x34 _x28 t _x42
  exact c1691 h _x29 _x33 _x37 _x39 _x26 h1 _x35 h0
theorem c14428 (_x24 : p true 0 3) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c14315 h t _x37 _x29 _x7)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c14110 h t _x37 _x29 _x7)
  have h2 : ¬ p false 2 6 := fun t => c13889 h t _x37 _x29 _x7
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c15 h h2 t)
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c14366 h t _x24 _x37 _x29 _x7)
  have h7 : ¬ p false 4 6 := fun t => c14395 h t _x24 _x37 _x29 _x7
  have h8 : p true 4 6 := Classical.byContradiction (fun t => c20 h h7 t)
  have h9 : ¬ p true 0 5 := fun t => c14402 h t _x24 _x37 _x29 _x7
  have h10 : ¬ p false 2 4 := fun t => c14410 h t _x24 _x37 _x29 _x7
  have h11 : p true 2 4 := Classical.byContradiction (fun t => c13 h h10 t)
  have h12 : p true 0 4 := Classical.byContradiction (fun t => c14416 h t _x24 _x37 _x29 _x7)
  have h13 : p true 1 4 := Classical.byContradiction (fun t => c14423 h t _x24 _x37 _x29 _x7)
  have h14 : ¬ p true 3 6 := fun t => c249 h h12 _x24 t h3 h5 h13
  have h15 : ¬ p true 2 3 := fun t => c235 h h4 _x24 t h5 h13 h8
  have h16 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h14)
  have h17 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h15)
  have h18 : ¬ p true 0 1 := fun t => c14424 h t h13 h12 h11 h9 h8 _x24 h3 h4 _x37 _x29 h5
  have h19 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h18)
  have h20 : ¬ p false 0 2 := fun t => c296 h t h19 h1 h0 h16 h17
  have h21 : p true 0 2 := Classical.byContradiction (fun t => c2 h h20 t)
  have h22 : p false 2 5 := Classical.byContradiction (fun t => c14425 h t _x24 _x37 _x29 _x7)
  have h23 : ¬ p false 1 6 := fun t => c302 h h6 h19 t h16 h17 h22
  have h24 : p true 1 6 := Classical.byContradiction (fun t => c11 h h23 t)
  have h25 : ¬ p true 2 5 := fun t => c14426 h t h24 h15 h14 h13 h12 h9 h3 h4 _x37 _x29 h5
  have h26 : ¬ p true 5 6 := fun t => c14427 h t h25 h24 h21 h15 h14 h12 h11 h9 h4 _x37 _x29 h5
  have h27 : p true 4 5 := Classical.byContradiction (fun t => c1688 h _x29 h15 _x37 h14 h9 h25 t h26)
  have h28 : p true 1 5 := Classical.byContradiction (fun t => c1690 h _x29 h15 _x37 h14 h9 t h25 h26)
  exact c483 h h4 h12 h27 h28 h5 h3
theorem c14429 (_x35 : p true 2 5) (_x32 : p true 1 6) (_x22 : p true 0 1) (_x26 : p true 0 5) (_x41 : p true 4 6) (_x25 : ¬ p true 0 4) (_x30 : ¬ p true 1 4) (_x24 : ¬ p true 0 3) (_x36 : p true 2 6) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 4 5 := fun t => c391 h _x26 _x22 _x28 _x36 _x41 t
  have h1 : ¬ p true 2 3 := fun t => c12101 h _x35 _x24 _x25 h0 _x36 _x32 _x26 t _x22 _x41 _x29
  have h2 : ¬ p true 2 4 := fun t => c423 h _x26 _x22 _x32 _x41 t _x35
  exact c13943 h _x30 _x24 h1 h0 _x25 h2 _x32 _x26 _x36 _x29 _x28
end A5.SevenCert
