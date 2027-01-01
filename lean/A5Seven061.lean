import A5Seven060
namespace A5.SevenCert
variable {p : Coloring} (h : Bad p)
include h
theorem c13386 (_x38 : ¬ p true 3 5) (_x41 : p true 4 6) (_x39 : p true 3 6) (_x28 : p true 1 2) (_x37 : p true 3 4) (_x36 : p true 2 6) (_x34 : p true 2 4) (_x32 : p true 1 6) (_x35 : ¬ p true 2 5) (_x29 : p true 1 3) (_x30 : p true 1 4) : False := by
  have h0 : p true 5 6 := Classical.byContradiction (fun t => c3845 h _x36 _x34 _x28 _x35 _x38 _x39 _x37 _x30 _x29 _x32 _x41 t)
  exact c13330 h _x38 _x39 _x28 _x34 h0 _x41 _x29 _x37
theorem c13387 (_x2 : ¬ p false 0 2) (_x13 : ¬ p false 2 4) (_x3 : p false 0 3) (_x17 : ¬ p false 3 5) (_x4 : p false 0 4) (_x6 : p false 0 6) (_x14 : ¬ p false 2 5) (_x19 : p false 4 5) (_x10 : p false 1 5) (_x21 : p false 5 6) (_x11 : p false 1 6) : False := by
  have h0 : p false 3 6 := Classical.byContradiction (fun t => c13252 h _x17 _x4 _x10 _x14 _x21 _x13 _x11 t _x2 _x19 _x6 _x3)
  exact c580 h _x4 _x3 h0 _x11 _x10 _x19
theorem c13388 (_x25 : p true 0 4) (_x39 : p true 3 6) (_x38 : p true 3 5) (_x40 : p true 4 5) (_x27 : ¬ p true 0 6) (_x37 : p true 3 4) (_x31 : p true 1 5) (_x34 : p true 2 4) (_x32 : p true 1 6) (_x35 : ¬ p true 2 5) (_x36 : ¬ p true 2 6) : False := by
  have h0 : p true 0 3 := Classical.byContradiction (fun t => c13253 h _x39 _x34 _x40 _x35 t _x38 _x36 _x27 _x25 _x31 _x37 _x32)
  exact c581 h _x25 h0 _x39 _x32 _x31 _x40
theorem c13391 (_x23 : p true 0 2) (_x21 : p false 5 6) (_x15 : p false 2 6) (_x31 : p true 1 5) (_x14 : p false 2 5) (_x29 : p true 1 3) (_x16 : p false 3 4) (_x11 : p false 1 6) (_x7 : p false 1 2) (_x18 : p false 3 6) (_x17 : p false 3 5) : False := by
  have h0 : p false 1 4 := Classical.byContradiction (fun t => c13258 h _x16 _x21 _x31 _x23 _x11 _x7 _x17 t _x18 _x14 _x29 _x15)
  exact c786 h h0 _x7 _x15 _x21 _x17 _x16
theorem c13393 (_x17 : p false 3 5) (_x1 : p false 0 1) (_x26 : p true 0 5) (_x14 : p false 2 5) (_x11 : p false 1 6) (_x18 : p false 3 6) (_x31 : p true 1 5) (_x33 : p true 2 3) (_x13 : p false 2 4) (_x19 : p false 4 5) (_x20 : p false 4 6) : False := by
  have h0 : p false 0 4 := Classical.byContradiction (fun t => c13261 h _x14 _x17 _x26 _x18 _x19 _x11 _x33 _x1 t _x13 _x31 _x20)
  exact c540 h h0 _x1 _x11 _x18 _x17 _x19
theorem c13397 (_x17 : p false 3 5) (_x9 : p false 1 4) (_x6 : ¬ p false 0 6) (_x3 : ¬ p false 0 3) (_x13 : p false 2 4) (_x20 : p false 4 6) (_x14 : p false 2 5) (_x15 : p false 2 6) (_x18 : p false 3 6) (_x4 : ¬ p false 0 4) (_x5 : ¬ p false 0 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c13271 h _x17 _x5 _x4 _x6 _x18 _x13 _x9 _x3 _x15 t _x14 _x20)
  exact c768 h _x9 h0 _x14 _x17 _x18 _x20
theorem c13399 (_x25 : ¬ p true 0 4) (_x30 : ¬ p true 1 4) (_x23 : p true 0 2) (_x42 : p true 5 6) (_x41 : p true 4 6) (_x37 : p true 3 4) (_x34 : p true 2 4) (_x22 : p true 0 1) (_x27 : ¬ p true 0 6) (_x39 : p true 3 6) (_x24 : ¬ p true 0 3) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c13277 h _x23 _x39 _x22 _x34 _x24 _x42 t _x30 _x37 _x25 _x41 _x27)
  exact c637 h h0 _x23 _x34 _x37 _x39 _x42
theorem c13408 (_x17 : p false 3 5) (_x18 : p false 3 6) (_x13 : ¬ p false 2 4) (_x3 : p false 0 3) (_x20 : p false 4 6) (_x14 : p false 2 5) (_x1 : ¬ p false 0 1) (_x40 : p true 4 5) (_x21 : p false 5 6) (_x2 : p false 0 2) (_x7 : ¬ p false 1 2) (_x10 : ¬ p false 1 5) : False := by
  have h0 : ¬ p true 2 4 := fun t => c13297 h _x14 _x21 _x18 _x10 _x1 _x20 _x2 _x7 _x13 _x3 _x40 _x17 t
  exact c13 h _x13 h0
theorem c13413 (_x25 : p true 0 4) (_x35 : p true 2 5) (_x31 : p true 1 5) (_x32 : p true 1 6) (_x38 : p true 3 5) (_x34 : p true 2 4) (_x42 : p true 5 6) (_x23 : p true 0 2) (_x27 : ¬ p true 0 6) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 4 6 := fun t => c437 h _x25 _x23 _x28 _x31 _x42 t
  have h1 : ¬ p true 0 1 := fun t => c427 h _x25 t _x32 _x42 _x35 _x34
  have h2 : ¬ p true 4 5 := fun t => c441 h _x25 _x23 _x28 _x32 _x42 t
  have h3 : ¬ p true 0 5 := fun t => c477 h t _x25 _x34 _x28 _x32 _x42
  have h4 : ¬ p true 1 4 := fun t => c457 h _x25 _x23 _x35 _x42 _x32 t
  exact c11336 h _x32 h0 h2 h1 h4 _x42 _x28 _x23 _x38 _x34 _x27 h3
theorem c13414 (_x32 : p true 1 6) (_x1 : p false 0 1) (_x15 : p false 2 6) (_x19 : p false 4 5) (_x2 : ¬ p false 0 2) (_x20 : p false 4 6) (_x27 : ¬ p true 0 6) (_x16 : p false 3 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h1 : ¬ p false 3 5 := fun t => c506 h h0 _x1 _x8 t _x19 _x20
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h h1 t)
  have h3 : ¬ p false 2 4 := fun t => c158 h h0 _x1 _x8 _x16 t _x15
  have h4 : p true 2 4 := Classical.byContradiction (fun t => c13 h h3 t)
  have h5 : ¬ p false 5 6 := fun t => c502 h h0 _x1 _x8 _x16 _x19 t
  have h6 : p true 5 6 := Classical.byContradiction (fun t => c21 h h5 t)
  have h7 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h8 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h9 : ¬ p true 0 3 := fun t => c321 h t h7 h8 _x32 h6 h2
  have h10 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h9)
  have h11 : ¬ p false 1 5 := fun t => c554 h h0 h10 _x8 t _x19 _x20
  have h12 : ¬ p false 2 5 := fun t => c686 h h0 h10 _x16 _x19 t _x15
  have h13 : p true 1 5 := Classical.byContradiction (fun t => c10 h h11 t)
  have h14 : p true 2 5 := Classical.byContradiction (fun t => c14 h h12 t)
  have h15 : ¬ p true 0 4 := fun t => c13413 h t h14 h13 _x32 h2 h4 h6 h7 _x27 h8
  have h16 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h15)
  have h17 : ¬ p false 2 3 := fun t => c13325 h _x15 _x20 h3 h16 t _x1 _x7
  have h18 : p false 0 5 := Classical.byContradiction (fun t => c1535 h _x2 _x7 h17 h3 t h11 h1 h5)
  have h19 : ¬ p false 3 6 := fun t => c510 h h18 _x1 _x8 t _x20 _x19
  have h20 : p true 3 6 := Classical.byContradiction (fun t => c18 h h19 t)
  have h21 : ¬ p true 0 5 := fun t => c319 h t h7 h8 _x32 h20 h2
  exact c11235 h _x32 h13 h20 h7 h14 h8 h2 h4 _x27 h21
theorem c13415 (_x10 : ¬ p false 1 5) (_x15 : p false 2 6) (_x27 : ¬ p true 0 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c12959 h t _x37 _x7 _x29 _x27)
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 _x27)
  have h5 : ¬ p false 0 2 := fun t => c12823 h t _x37 _x7 _x29 _x27
  have h6 : p false 0 1 := Classical.byContradiction (fun t => c13053 h _x15 t _x37 _x7 _x29 _x27)
  have h7 : ¬ p true 1 6 := fun t => c13414 h t h6 _x15 h3 h5 h4 _x27 h1 h2 _x7
  have h8 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h7)
  have h9 : ¬ p false 0 5 := fun t => c620 h h0 t h3 h1 h2 h8
  have h10 : p true 0 5 := Classical.byContradiction (fun t => c5 h h9 t)
  have h11 : ¬ p false 3 5 := fun t => c506 h h0 h6 h2 t h3 h4
  have h12 : p true 3 5 := Classical.byContradiction (fun t => c17 h h11 t)
  have h13 : ¬ p false 2 4 := fun t => c158 h h0 h6 h2 h1 t _x15
  have h14 : p true 2 4 := Classical.byContradiction (fun t => c13 h h13 t)
  have h15 : ¬ p false 5 6 := fun t => c502 h h0 h6 h2 h1 h3 t
  have h16 : p true 5 6 := Classical.byContradiction (fun t => c21 h h15 t)
  have h17 : p true 0 2 := Classical.byContradiction (fun t => c2 h h5 t)
  have h18 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h19 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h20 : p false 2 3 := Classical.byContradiction (fun t => c1535 h h5 _x7 t h13 h9 _x10 h11 h15)
  have h21 : ¬ p false 0 4 := fun t => c156 h t h6 h2 h20 _x15 h4
  have h22 : ¬ p false 1 4 := fun t => c170 h h0 h6 t h1 h20 _x15
  have h23 : p true 0 4 := Classical.byContradiction (fun t => c4 h h21 t)
  have h24 : p true 1 4 := Classical.byContradiction (fun t => c9 h h22 t)
  have h25 : ¬ p true 0 3 := fun t => c127 h h23 t h12 h19 h18 h14
  have h26 : ¬ p true 4 6 := fun t => c437 h h23 h17 h18 h19 h16 t
  have h27 : ¬ p true 2 6 := fun t => c469 h h10 h23 h24 h18 t h16
  have h28 : ¬ p true 2 3 := fun t => c131 h h10 h23 h24 h18 t h12
  exact c1761 h h25 _x29 h28 _x37 _x27 h7 h27 h26
theorem c13416 (_x15 : p false 2 6) (_x27 : ¬ p true 0 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 0 2 := fun t => c12823 h t _x37 _x7 _x29 _x27
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c2 h h0 t)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c12959 h t _x37 _x7 _x29 _x27)
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 _x27)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h5 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h8 : p false 0 1 := Classical.byContradiction (fun t => c13053 h _x15 t _x37 _x7 _x29 _x27)
  have h9 : ¬ p false 5 6 := fun t => c502 h h4 h8 h6 h5 h2 t
  have h10 : ¬ p false 2 4 := fun t => c158 h h4 h8 h6 h5 t _x15
  have h11 : p true 5 6 := Classical.byContradiction (fun t => c21 h h9 t)
  have h12 : p true 2 4 := Classical.byContradiction (fun t => c13 h h10 t)
  have h13 : ¬ p true 1 6 := fun t => c13414 h t h8 _x15 h2 h0 h3 _x27 h5 h6 _x7
  have h14 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h13)
  have h15 : ¬ p false 0 5 := fun t => c620 h h4 t h2 h5 h6 h14
  have h16 : ¬ p false 2 5 := fun t => c806 h h14 h6 h5 h2 t _x15
  have h17 : p true 0 5 := Classical.byContradiction (fun t => c5 h h15 t)
  have h18 : p true 2 5 := Classical.byContradiction (fun t => c14 h h16 t)
  have h19 : p false 1 5 := Classical.byContradiction (fun t => c13415 h t _x15 _x27 _x37 _x29 _x7)
  have h20 : ¬ p false 2 3 := fun t => c860 h h14 h19 h2 h5 t _x15
  have h21 : ¬ p false 0 3 := fun t => c554 h h4 t h6 h19 h2 h3
  have h22 : ¬ p false 3 6 := fun t => c530 h h4 h8 h19 h2 h5 t
  have h23 : p true 2 3 := Classical.byContradiction (fun t => c12 h h20 t)
  have h24 : p true 0 3 := Classical.byContradiction (fun t => c3 h h21 t)
  have h25 : p true 3 6 := Classical.byContradiction (fun t => c18 h h22 t)
  have h26 : ¬ p true 4 6 := fun t => c673 h h17 h24 h23 h12 t h11
  have h27 : ¬ p true 4 5 := fun t => c13328 h h24 h17 h12 _x37 h18 t h11 h25
  have h28 : ¬ p true 0 4 := fun t => c705 h t h24 h25 h11 h18 h12
  have h29 : ¬ p true 0 1 := fun t => c269 h h24 t h7 h18 h11 h25
  have h30 : ¬ p true 1 5 := fun t => c317 h h24 h1 h7 t h11 h25
  exact c1293 h h29 _x29 h30 h13 h28 _x37 h27 h26
theorem c13417 (_x38 : p true 3 5) (_x3 : p false 0 3) (_x26 : p true 0 5) (_x42 : p true 5 6) (_x31 : p true 1 5) (_x25 : ¬ p true 0 4) (_x22 : p true 0 1) (_x32 : p true 1 6) (_x36 : p true 2 6) (_x23 : p true 0 2) (_x19 : p false 4 5) (_x20 : p false 4 6) (_x27 : ¬ p true 0 6) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h1 : ¬ p true 1 4 := fun t => c13056 h _x26 t _x42 _x3 _x31 _x32 _x36 _x25 _x22 _x23 _x20 _x28 _x29 h0
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h3 : ¬ p true 0 3 := fun t => c341 h t _x23 _x36 _x32 _x31 _x38
  have h4 : ¬ p true 2 3 := fun t => c309 h _x23 _x22 _x32 _x42 _x38 t
  have h5 : ¬ p true 3 6 := fun t => c271 h _x26 _x22 _x28 _x36 t _x38
  have h6 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h4)
  have h7 : ¬ p false 2 5 := fun t => c674 h h0 _x3 h6 t _x19 _x20
  have h8 : p true 2 5 := Classical.byContradiction (fun t => c14 h h7 t)
  have h9 : ¬ p true 4 6 := fun t => c12048 h _x36 _x26 h8 h6 h2 _x38 _x31 _x22 t _x28 _x29 _x27
  have h10 : p true 2 4 := Classical.byContradiction (fun t => c12827 h h4 _x26 h1 _x36 h3 h9 t _x22 _x25 _x28 _x29)
  have h11 : p true 4 5 := Classical.byContradiction (fun t => c1654 h h3 _x29 h4 h5 _x25 h1 t h9)
  exact c429 h _x23 _x22 _x32 _x42 h11 h10
theorem c13418 (_x33 : ¬ p true 2 3) (_x24 : ¬ p true 0 3) (_x3 : p false 0 3) (_x5 : ¬ p false 0 5) (_x42 : p true 5 6) (_x31 : p true 1 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) (_x32 : p true 1 6) (_x36 : p true 2 6) (_x23 : p true 0 2) (_x19 : p false 4 5) (_x27 : ¬ p true 0 6) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 _x27)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h4 : ¬ p true 3 5 := fun t => c13417 h t _x3 h3 _x42 _x31 _x25 h2 _x32 _x36 _x23 _x19 h1 _x27 _x29 h0
  have h5 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h4)
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h7 : ¬ p true 1 4 := fun t => c13056 h h3 t _x42 _x3 _x31 _x32 _x36 _x25 h2 _x23 h1 h0 _x29 h6
  have h8 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h9 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h10 : ¬ p false 2 5 := fun t => c674 h h6 _x3 h9 t _x19 h1
  have h11 : ¬ p true 4 6 := fun t => c12145 h _x5 h8 h10 h9 h5 _x31 _x1 t _x7 _x29 _x27
  have h12 : p true 2 4 := Classical.byContradiction (fun t => c12827 h _x33 h3 h7 _x36 _x24 h11 t h2 _x25 h0 _x29)
  have h13 : p true 4 5 := Classical.byContradiction (fun t => c1659 h _x24 _x29 _x33 h4 _x25 h7 t h11)
  exact c429 h _x23 h2 _x32 _x42 h13 h12
theorem c13419 (_x24 : ¬ p true 0 3) (_x3 : p false 0 3) (_x5 : ¬ p false 0 5) (_x42 : p true 5 6) (_x31 : p true 1 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) (_x32 : p true 1 6) (_x36 : p true 2 6) (_x23 : p true 0 2) (_x19 : p false 4 5) (_x27 : ¬ p true 0 6) (_x16 : p false 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 _x27)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h4 : ¬ p true 3 5 := fun t => c13417 h t _x3 h3 _x42 _x31 _x25 h2 _x32 _x36 _x23 _x19 h1 _x27 _x29 h0
  have h5 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h4)
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h8 : ¬ p true 1 4 := fun t => c13056 h h3 t _x42 _x3 _x31 _x32 _x36 _x25 h2 _x23 h1 h0 _x29 h6
  have h9 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h8)
  have h10 : ¬ p false 5 6 := fun t => c550 h h6 _x3 h7 h9 _x19 t
  have h11 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h12 : p true 2 3 := Classical.byContradiction (fun t => c13418 h t _x24 _x3 _x5 _x42 _x31 _x25 _x1 _x32 _x36 _x23 _x19 _x27 _x29 _x7)
  have h13 : ¬ p true 4 6 := fun t => c12103 h h11 _x5 h12 h5 _x31 _x1 t _x7 _x29 _x27
  have h14 : ¬ p true 4 5 := fun t => c12835 h _x1 h12 _x32 h10 t _x23 _x16 h1 _x7 _x29 h6
  have h15 : ¬ p true 3 6 := fun t => c297 h _x23 h2 _x31 _x42 t h12
  exact c1649 h _x24 _x29 h4 h15 _x25 h8 h14 h13
theorem c13420 (_x3 : p false 0 3) (_x5 : ¬ p false 0 5) (_x42 : p true 5 6) (_x31 : p true 1 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) (_x32 : p true 1 6) (_x36 : p true 2 6) (_x23 : p true 0 2) (_x19 : p false 4 5) (_x27 : ¬ p true 0 6) (_x16 : p false 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 _x27)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h6 : ¬ p true 1 4 := fun t => c13056 h h0 t _x42 _x3 _x31 _x32 _x36 _x25 h2 _x23 h3 h5 _x29 h4
  have h7 : ¬ p true 3 5 := fun t => c13417 h t _x3 h0 _x42 _x31 _x25 h2 _x32 _x36 _x23 _x19 h3 _x27 _x29 h5
  have h8 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h7)
  have h9 : p true 0 3 := Classical.byContradiction (fun t => c13419 h t _x3 _x5 _x42 _x31 _x25 _x1 _x32 _x36 _x23 _x19 _x27 _x16 _x29 _x7)
  have h10 : ¬ p true 2 3 := fun t => c357 h h0 h9 t h5 _x32 _x42
  have h11 : ¬ p true 3 6 := fun t => c317 h h9 _x23 h5 _x31 _x42 t
  have h12 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h10)
  have h13 : ¬ p false 2 5 := fun t => c674 h h4 _x3 h12 t _x19 h3
  have h14 : ¬ p true 4 6 := fun t => c12145 h _x5 h1 h13 h12 h8 _x31 _x1 t _x7 _x29 _x27
  have h15 : p true 4 5 := Classical.byContradiction (fun t => c1639 h _x29 h10 h7 h11 _x25 h6 t h14)
  have h16 : p true 2 4 := Classical.byContradiction (fun t => c1640 h _x29 h10 h7 h11 _x25 h6 t h14)
  exact c429 h _x23 h2 _x32 _x42 h15 h16
theorem c13421 (_x30 : p true 1 4) (_x41 : ¬ p true 4 6) (_x39 : ¬ p true 3 6) (_x33 : ¬ p true 2 3) (_x38 : ¬ p true 3 5) (_x26 : p true 0 5) (_x42 : p true 5 6) (_x25 : ¬ p true 0 4) (_x32 : p true 1 6) (_x36 : p true 2 6) (_x23 : p true 0 2) (_x29 : ¬ p true 1 3) : False := by
  have h0 : ¬ p true 2 4 := fun t => c445 h _x26 _x23 t _x30 _x32 _x42
  have h1 : ¬ p true 4 5 := fun t => c459 h _x26 _x23 _x36 _x32 _x30 t
  exact c1638 h _x29 _x33 _x38 _x39 _x25 h0 h1 _x41
theorem c13422 (_x5 : ¬ p false 0 5) (_x42 : p true 5 6) (_x31 : p true 1 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) (_x32 : p true 1 6) (_x36 : p true 2 6) (_x23 : p true 0 2) (_x19 : p false 4 5) (_x27 : ¬ p true 0 6) (_x16 : p false 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h5 : ¬ p false 0 3 := fun t => c13420 h t _x5 _x42 _x31 _x25 _x1 _x32 _x36 _x23 _x19 _x27 _x16 _x29 _x7
  have h6 : p true 0 3 := Classical.byContradiction (fun t => c3 h h5 t)
  have h7 : ¬ p true 3 5 := fun t => c341 h h6 _x23 _x36 _x32 _x31 t
  have h8 : ¬ p true 2 3 := fun t => c357 h h4 h6 t h3 _x32 _x42
  have h9 : ¬ p true 3 6 := fun t => c317 h h6 _x23 h3 _x31 _x42 t
  have h10 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h7)
  have h11 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h8)
  have h12 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h9)
  have h13 : ¬ p false 2 5 := fun t => c722 h h2 h0 _x19 t h11 h12
  have h14 : ¬ p true 4 6 := fun t => c12225 h _x5 h0 h10 h13 _x31 _x1 t _x7 _x29 _x27
  have h15 : ¬ p true 1 4 := fun t => c13421 h t h14 h9 h8 h7 h4 _x42 _x25 _x32 _x36 _x23 _x29
  have h16 : p true 4 5 := Classical.byContradiction (fun t => c1639 h _x29 h8 h7 h9 _x25 h15 t h14)
  have h17 : p true 2 4 := Classical.byContradiction (fun t => c1640 h _x29 h8 h7 h9 _x25 h15 t h14)
  exact c429 h _x23 h1 _x32 _x42 h16 h17
theorem c13423 (_x12 : p false 2 3) (_x17 : p false 3 5) (_x11 : ¬ p false 1 6) (_x5 : p false 0 5) (_x10 : ¬ p false 1 5) (_x1 : ¬ p false 0 1) (_x15 : ¬ p false 2 6) (_x2 : ¬ p false 0 2) (_x20 : p false 4 6) (_x6 : p false 0 6) (_x16 : p false 3 4) : False := by
  have h0 : ¬ p false 2 5 := fun t => c730 h _x6 _x5 t _x12 _x16 _x20
  have h1 : ¬ p false 2 4 := fun t => c734 h _x6 _x5 _x17 _x12 t _x20
  exact c11952 h _x11 _x2 _x10 _x20 _x15 _x1 h0 _x17 h1 _x6 _x5
theorem c13424 (_x3 : p false 0 3) (_x5 : p false 0 5) (_x42 : p true 5 6) (_x10 : ¬ p false 1 5) (_x4 : p false 0 4) (_x1 : ¬ p false 0 1) (_x32 : p true 1 6) (_x15 : ¬ p false 2 6) (_x19 : p false 4 5) (_x2 : ¬ p false 0 2) (_x20 : p false 4 6) (_x6 : p false 0 6) (_x16 : p false 3 4) (_x8 : p false 1 3) : False := by
  have h0 : ¬ p false 1 6 := fun t => c620 h _x6 _x5 _x19 _x16 _x8 t
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h4 : ¬ p true 3 5 := fun t => c13057 h t _x5 _x42 _x3 h1 _x32 h3 _x4 h2 _x19 _x2 _x16 _x20 _x8 _x6
  have h5 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h4)
  have h6 : ¬ p false 1 4 := fun t => c614 h _x6 _x5 h5 _x8 t _x20
  have h7 : ¬ p false 2 3 := fun t => c13423 h t h5 h0 _x5 _x10 _x1 _x15 _x2 _x20 _x6 _x16
  have h8 : p false 2 5 := Classical.byContradiction (fun t => c1169 h _x1 h6 _x10 h0 _x2 h7 t _x15)
  have h9 : p false 2 4 := Classical.byContradiction (fun t => c1170 h _x1 h6 _x10 h0 _x2 h7 t _x15)
  exact c690 h _x6 _x3 h5 h8 h9 _x20
theorem c13425 (_x42 : p true 5 6) (_x10 : ¬ p false 1 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) (_x32 : p true 1 6) (_x15 : ¬ p false 2 6) (_x19 : p false 4 5) (_x2 : ¬ p false 0 2) (_x27 : ¬ p true 0 6) (_x16 : p false 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h4 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 _x27)
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c13422 h t _x42 h0 _x25 _x1 _x32 h3 h4 _x19 _x27 _x16 _x29 _x7)
  have h9 : ¬ p false 1 6 := fun t => c620 h h6 h8 _x19 _x16 h7 t
  have h10 : ¬ p false 0 3 := fun t => c13424 h t h8 _x42 _x10 h1 _x1 _x32 _x15 _x19 _x2 h5 h6 _x16 h7
  have h11 : p true 0 3 := Classical.byContradiction (fun t => c3 h h10 t)
  have h12 : ¬ p true 3 5 := fun t => c341 h h11 h4 h3 _x32 h0 t
  have h13 : ¬ p true 2 3 := fun t => c295 h h11 h2 h0 _x42 h3 t
  have h14 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h12)
  have h15 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h13)
  exact c13423 h h15 h14 h9 h8 _x10 _x1 _x15 _x2 h5 h6 _x16
theorem c13426 (_x38 : p true 3 5) (_x9 : ¬ p false 1 4) (_x11 : ¬ p false 1 6) (_x3 : p false 0 3) (_x26 : p true 0 5) (_x21 : p false 5 6) (_x10 : ¬ p false 1 5) (_x4 : p false 0 4) (_x1 : ¬ p false 0 1) (_x32 : p true 1 6) (_x15 : ¬ p false 2 6) (_x19 : p false 4 5) (_x2 : ¬ p false 0 2) (_x6 : p false 0 6) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h2 : ¬ p true 3 6 := fun t => c271 h _x26 h0 _x28 h1 t _x38
  have h3 : ¬ p true 2 3 := fun t => c299 h _x26 h0 _x32 h1 t _x38
  have h4 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h2)
  have h5 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h3)
  have h6 : ¬ p false 2 5 := fun t => c722 h _x6 _x4 _x19 t h5 h4
  have h7 : ¬ p false 2 4 := fun t => c670 h _x6 _x3 h5 t _x19 _x21
  exact c1168 h _x1 _x9 _x10 _x11 _x2 h7 h6 _x15
theorem c13427 (_x12 : p false 2 3) (_x9 : ¬ p false 1 4) (_x11 : ¬ p false 1 6) (_x3 : p false 0 3) (_x21 : p false 5 6) (_x10 : ¬ p false 1 5) (_x1 : ¬ p false 0 1) (_x15 : ¬ p false 2 6) (_x19 : p false 4 5) (_x2 : ¬ p false 0 2) (_x20 : p false 4 6) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p false 2 5 := fun t => c674 h _x6 _x3 _x12 t _x19 _x20
  have h1 : ¬ p false 2 4 := fun t => c670 h _x6 _x3 _x12 t _x19 _x21
  exact c1168 h _x1 _x9 _x10 _x11 _x2 h1 h0 _x15
theorem c13428 (_x3 : p false 0 3) (_x26 : p true 0 5) (_x21 : p false 5 6) (_x10 : ¬ p false 1 5) (_x4 : p false 0 4) (_x1 : ¬ p false 0 1) (_x32 : p true 1 6) (_x15 : ¬ p false 2 6) (_x19 : p false 4 5) (_x2 : ¬ p false 0 2) (_x20 : p false 4 6) (_x6 : p false 0 6) (_x8 : p false 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p false 1 6 := fun t => c560 h _x4 _x3 _x8 t _x21 _x19
  have h1 : ¬ p false 1 4 := fun t => c550 h _x6 _x3 _x8 t _x19 _x21
  have h2 : ¬ p true 3 5 := fun t => c13426 h t h1 h0 _x3 _x26 _x21 _x10 _x4 _x1 _x32 _x15 _x19 _x2 _x6 _x28
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h2)
  have h4 : ¬ p false 2 3 := fun t => c13427 h t h1 h0 _x3 _x21 _x10 _x1 _x15 _x19 _x2 _x20 _x6
  have h5 : p false 2 5 := Classical.byContradiction (fun t => c1169 h _x1 h1 _x10 h0 _x2 h4 t _x15)
  have h6 : p false 2 4 := Classical.byContradiction (fun t => c1170 h _x1 h1 _x10 h0 _x2 h4 t _x15)
  exact c690 h _x6 _x3 h3 h5 h6 _x20
theorem c13429 (_x26 : p true 0 5) (_x21 : p false 5 6) (_x10 : ¬ p false 1 5) (_x4 : p false 0 4) (_x1 : ¬ p false 0 1) (_x32 : p true 1 6) (_x15 : ¬ p false 2 6) (_x19 : p false 4 5) (_x2 : ¬ p false 0 2) (_x20 : p false 4 6) (_x6 : p false 0 6) (_x8 : p false 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h3 : ¬ p false 0 3 := fun t => c13428 h t _x26 _x21 _x10 _x4 _x1 _x32 _x15 _x19 _x2 _x20 _x6 _x8 _x28
  have h4 : p true 0 3 := Classical.byContradiction (fun t => c3 h h3 t)
  have h5 : ¬ p true 3 5 := fun t => c341 h h4 h2 h1 _x32 h0 t
  have h6 : ¬ p true 3 6 := fun t => c369 h _x26 h4 t h1 _x28 h0
  have h7 : ¬ p true 2 3 := fun t => c361 h _x26 h4 t h1 _x32 h0
  have h8 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h5)
  have h9 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h6)
  have h10 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h7)
  have h11 : ¬ p false 1 6 := fun t => c604 h _x6 _x4 _x19 h8 _x8 t
  have h12 : ¬ p false 1 4 := fun t => c586 h _x6 _x4 t _x8 h8 _x21
  have h13 : ¬ p false 2 5 := fun t => c722 h _x6 _x4 _x19 t h10 h9
  have h14 : ¬ p false 2 4 := fun t => c706 h _x6 _x4 t h10 h8 _x21
  exact c1168 h _x1 h12 _x10 h11 _x2 h14 h13 _x15
theorem c13430 (_x3 : p false 0 3) (_x11 : ¬ p false 1 6) (_x21 : p false 5 6) (_x10 : ¬ p false 1 5) (_x1 : ¬ p false 0 1) (_x15 : ¬ p false 2 6) (_x19 : p false 4 5) (_x2 : ¬ p false 0 2) (_x20 : p false 4 6) (_x6 : p false 0 6) (_x16 : p false 3 4) (_x8 : p false 1 3) : False := by
  have h0 : ¬ p false 1 4 := fun t => c550 h _x6 _x3 _x8 t _x19 _x21
  have h1 : ¬ p false 2 3 := fun t => c13427 h t h0 _x11 _x3 _x21 _x10 _x1 _x15 _x19 _x2 _x20 _x6
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c1169 h _x1 h0 _x10 _x11 _x2 h1 t _x15)
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c1170 h _x1 h0 _x10 _x11 _x2 h1 t _x15)
  exact c682 h _x6 _x3 _x16 h3 h2 _x21
theorem c13431 (_x10 : ¬ p false 1 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) (_x32 : p true 1 6) (_x15 : ¬ p false 2 6) (_x19 : p false 4 5) (_x2 : ¬ p false 0 2) (_x27 : ¬ p true 0 6) (_x16 : p false 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 _x27)
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h8 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h9 : ¬ p true 5 6 := fun t => c13425 h t _x10 _x25 _x1 _x32 _x15 _x19 _x2 _x27 _x16 _x29 _x7
  have h10 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h9)
  have h11 : ¬ p true 0 5 := fun t => c13429 h t h10 _x10 h0 _x1 _x32 _x15 _x19 _x2 h4 h5 h6 h7
  have h12 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h11)
  have h13 : ¬ p false 1 6 := fun t => c620 h h5 h12 _x19 _x16 h6 t
  have h14 : ¬ p false 0 3 := fun t => c13430 h t h13 h10 _x10 _x1 _x15 _x19 _x2 h4 h5 _x16 h6
  have h15 : p true 0 3 := Classical.byContradiction (fun t => c3 h h14 t)
  have h16 : ¬ p true 3 5 := fun t => c341 h h15 h3 h2 _x32 h8 t
  have h17 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h16)
  have h18 : ¬ p false 1 4 := fun t => c614 h h5 h12 h17 h6 t h4
  have h19 : ¬ p false 2 3 := fun t => c13423 h t h17 h13 h12 _x10 _x1 _x15 _x2 h4 h5 _x16
  have h20 : p true 1 4 := Classical.byContradiction (fun t => c9 h h18 t)
  have h21 : p true 2 3 := Classical.byContradiction (fun t => c12 h h19 t)
  have h22 : p false 2 5 := Classical.byContradiction (fun t => c1169 h _x1 h18 _x10 h13 _x2 h19 t _x15)
  have h23 : p false 2 4 := Classical.byContradiction (fun t => c1170 h _x1 h18 _x10 h13 _x2 h19 t _x15)
  have h24 : ¬ p true 4 6 := fun t => c175 h h15 h1 h20 t h2 h21
  have h25 : ¬ p false 3 6 := fun t => c732 h h5 h12 h22 h23 _x16 t
  have h26 : p true 3 6 := Classical.byContradiction (fun t => c18 h h25 t)
  have h27 : ¬ p true 2 4 := fun t => c213 h h15 h3 t h20 _x32 h26
  have h28 : ¬ p true 2 5 := fun t => c333 h h15 h3 t h8 _x32 h26
  exact c10696 h _x25 h28 h16 h3 h9 h2 h26 h24 h1 h27 h11
theorem c13432 (_x1 : ¬ p false 0 1) (_x32 : p true 1 6) (_x27 : ¬ p true 0 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 2 6 := fun t => c13416 h t _x27 _x37 _x29 _x7
  have h1 : ¬ p false 0 2 := fun t => c12823 h t _x37 _x7 _x29 _x27
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h h1 t)
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c12959 h t _x37 _x7 _x29 _x27)
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 _x27)
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h6 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h8 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h9 : ¬ p true 0 4 := fun t => c13024 h t _x1 _x37 _x7 _x29 _x27
  have h10 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h9)
  have h11 : p false 1 5 := Classical.byContradiction (fun t => c13431 h t h9 _x1 _x32 h0 h3 h1 _x27 h6 _x29 _x7)
  have h12 : ¬ p false 0 3 := fun t => c554 h h5 t h7 h11 h3 h4
  have h13 : ¬ p false 5 6 := fun t => c594 h h5 h10 h6 h7 h11 t
  have h14 : ¬ p false 0 5 := fun t => c610 h h5 t h11 h7 h6 h4
  have h15 : ¬ p false 3 6 := fun t => c602 h h5 h10 h3 h11 h7 t
  have h16 : p true 0 3 := Classical.byContradiction (fun t => c3 h h12 t)
  have h17 : p true 5 6 := Classical.byContradiction (fun t => c21 h h13 t)
  have h18 : p false 1 6 := Classical.byContradiction (fun t => c1130 h _x1 h1 h12 h14 t h0 h15 h13)
  have h19 : ¬ p true 3 5 := fun t => c321 h h16 h2 h8 _x32 h17 t
  have h20 : ¬ p false 3 5 := fun t => c604 h h5 h10 h3 t h7 h18
  exact c17 h h20 h19
theorem c13433 (_x5 : ¬ p false 0 5) (_x10 : ¬ p false 1 5) (_x17 : ¬ p false 3 5) (_x21 : ¬ p false 5 6) (_x1 : p false 0 1) (_x15 : ¬ p false 2 6) (_x2 : ¬ p false 0 2) (_x20 : p false 4 6) (_x6 : p false 0 6) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 2 3 := Classical.byContradiction (fun t => c1530 h _x2 _x7 t _x15 _x5 _x10 _x17 _x21)
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c1525 h _x2 _x7 t _x15 _x5 _x10 _x17 _x21)
  exact c154 h _x6 _x1 _x8 h0 h1 _x20
theorem c13435 (_x12 : p false 2 3) (_x39 : p true 3 6) (_x5 : p false 0 5) (_x31 : p true 1 5) (_x38 : p true 3 5) (_x1 : p false 0 1) (_x32 : p true 1 6) (_x23 : p true 0 2) (_x20 : p false 4 6) (_x27 : ¬ p true 0 6) (_x16 : p false 3 4) (_x8 : p false 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 0 5 := fun t => c319 h t _x23 _x28 _x32 _x39 _x38
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h2 : ¬ p false 2 5 := fun t => c730 h h1 _x5 t _x12 _x16 _x20
  have h3 : ¬ p false 2 4 := fun t => c154 h h1 _x1 _x8 _x12 t _x20
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c14 h h2 t)
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c13 h h3 t)
  exact c11235 h _x32 _x31 _x39 _x23 h4 _x28 _x38 h5 _x27 h0
theorem c13436 (_x34 : p true 2 4) (_x33 : p true 2 3) (_x22 : ¬ p true 0 1) (_x39 : p true 3 6) (_x31 : p true 1 5) (_x38 : p true 3 5) (_x42 : p true 5 6) (_x32 : p true 1 6) (_x23 : p true 0 2) (_x27 : ¬ p true 0 6) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 0 5 := fun t => c319 h t _x23 _x28 _x32 _x39 _x38
  have h1 : ¬ p true 1 4 := fun t => c827 h _x32 t _x34 _x33 _x38 _x42
  have h2 : ¬ p true 4 6 := fun t => c855 h _x32 _x31 _x38 _x33 _x34 t
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c11336 h _x32 h2 t _x22 h1 _x42 _x28 _x23 _x38 _x34 _x27 h0)
  exact c759 h _x32 _x28 _x34 h3 _x38 _x39
theorem c13437 (_x32 : p true 1 6) (_x27 : ¬ p true 0 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 2 6 := fun t => c13416 h t _x27 _x37 _x29 _x7
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c15 h h0 t)
  have h2 : ¬ p false 0 2 := fun t => c12823 h t _x37 _x7 _x29 _x27
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c2 h h2 t)
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c12959 h t _x37 _x7 _x29 _x27)
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 _x27)
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h7 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h9 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h10 : p false 0 1 := Classical.byContradiction (fun t => c13432 h t _x32 _x27 _x37 _x29 _x7)
  have h11 : ¬ p false 5 6 := fun t => c502 h h6 h10 h8 h7 h4 t
  have h12 : ¬ p false 3 5 := fun t => c506 h h6 h10 h8 t h4 h5
  have h13 : p true 5 6 := Classical.byContradiction (fun t => c21 h h11 t)
  have h14 : p true 3 5 := Classical.byContradiction (fun t => c17 h h12 t)
  have h15 : ¬ p true 0 3 := fun t => c321 h t h3 h9 _x32 h13 h14
  have h16 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h15)
  have h17 : ¬ p false 1 5 := fun t => c554 h h6 h16 h8 t h4 h5
  have h18 : p true 1 5 := Classical.byContradiction (fun t => c10 h h17 t)
  have h19 : p false 0 5 := Classical.byContradiction (fun t => c13433 h t h17 h12 h11 h10 h0 h2 h5 h6 h8 _x7)
  have h20 : ¬ p false 3 6 := fun t => c510 h h19 h10 h8 t h5 h4
  have h21 : p true 3 6 := Classical.byContradiction (fun t => c18 h h20 t)
  have h22 : ¬ p true 0 5 := fun t => c319 h t h3 h9 _x32 h21 h14
  have h23 : ¬ p true 0 1 := fun t => c293 h h3 t h18 h14 h21 h1
  have h24 : ¬ p false 2 3 := fun t => c13435 h t h21 h19 h18 h14 h10 _x32 h3 h5 _x27 h7 h8 h9
  have h25 : p true 2 3 := Classical.byContradiction (fun t => c12 h h24 t)
  have h26 : ¬ p true 2 4 := fun t => c13436 h t h25 h23 h21 h18 h14 h13 _x32 h3 _x27 h9
  have h27 : p true 1 4 := Classical.byContradiction (fun t => c12794 h h26 h22 h15 t h23 _x32 h14 h25 _x37 h9 _x27)
  have h28 : ¬ p true 4 5 := fun t => c753 h h27 h9 h25 h21 h13 t
  have h29 : ¬ p true 4 6 := fun t => c847 h h18 h27 t h1 h25 h14
  exact c1042 h h23 h15 h22 _x27 h26 _x37 h28 h29
theorem c13438 (_x21 : ¬ p false 5 6) (_x10 : ¬ p false 1 5) (_x17 : ¬ p false 3 5) (_x4 : p false 0 4) (_x5 : ¬ p false 0 5) (_x11 : p false 1 6) (_x15 : ¬ p false 2 6) (_x2 : ¬ p false 0 2) (_x6 : p false 0 6) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 2 3 := Classical.byContradiction (fun t => c1530 h _x2 _x7 t _x15 _x5 _x10 _x17 _x21)
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c1525 h _x2 _x7 t _x15 _x5 _x10 _x17 _x21)
  exact c256 h _x6 _x4 h1 h0 _x8 _x11
theorem c13439 (_x1 : ¬ p false 0 1) (_x27 : ¬ p true 0 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c12959 h t _x37 _x7 _x29 _x27)
  have h4 : ¬ p true 1 6 := fun t => c13437 h t _x27 _x37 _x29 _x7
  have h5 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h4)
  have h6 : ¬ p false 0 5 := fun t => c620 h h0 t h3 h1 h2 h5
  have h7 : p true 0 5 := Classical.byContradiction (fun t => c5 h h6 t)
  have h8 : ¬ p false 2 6 := fun t => c13416 h t _x27 _x37 _x29 _x7
  have h9 : p true 2 6 := Classical.byContradiction (fun t => c15 h h8 t)
  have h10 : ¬ p false 0 2 := fun t => c12823 h t _x37 _x7 _x29 _x27
  have h11 : p true 0 2 := Classical.byContradiction (fun t => c2 h h10 t)
  have h12 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h13 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h14 : ¬ p true 0 4 := fun t => c13024 h t _x1 _x37 _x7 _x29 _x27
  have h15 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h14)
  have h16 : ¬ p false 3 5 := fun t => c604 h h0 h15 h3 t h2 h5
  have h17 : p true 3 5 := Classical.byContradiction (fun t => c17 h h16 t)
  have h18 : ¬ p true 3 6 := fun t => c271 h h7 h13 h12 h9 t h17
  have h19 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h18)
  have h20 : ¬ p false 1 5 := fun t => c602 h h0 h15 h3 t h2 h19
  have h21 : p true 1 5 := Classical.byContradiction (fun t => c10 h h20 t)
  have h22 : p false 5 6 := Classical.byContradiction (fun t => c13438 h t h20 h16 h15 h6 h5 h8 h10 h0 h2 _x7)
  have h23 : ¬ p false 0 3 := fun t => c560 h h15 t h2 h5 h22 h3
  have h24 : p true 0 3 := Classical.byContradiction (fun t => c3 h h23 t)
  have h25 : ¬ p true 5 6 := fun t => c273 h h24 h13 h12 h9 t h17
  have h26 : ¬ p true 2 5 := fun t => c13051 h h25 h24 _x27 h18 h17 t h4 h14 h13 h11 _x37 h12
  have h27 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h26)
  have h28 : ¬ p false 2 4 := fun t => c802 h h5 h2 h1 t h27 h22
  have h29 : ¬ p false 2 3 := fun t => c714 h h0 h15 h1 t h27 h22
  have h30 : p true 2 4 := Classical.byContradiction (fun t => c13 h h28 t)
  have h31 : p true 2 3 := Classical.byContradiction (fun t => c12 h h29 t)
  have h32 : ¬ p true 1 4 := fun t => c93 h h24 h11 h30 t h21 h17
  have h33 : ¬ p true 4 5 := fun t => c67 h h24 h13 h21 t h30 h31
  exact c1849 h h14 h32 _x37 h33 _x27 h4 h18 h25
theorem c13440 (_x25 : p true 0 4) (_x31 : ¬ p true 1 5) (_x22 : ¬ p true 0 1) (_x39 : p true 3 6) (_x24 : p true 0 3) (_x38 : p true 3 5) (_x42 : p true 5 6) (_x1 : p false 0 1) (_x32 : ¬ p true 1 6) (_x36 : p true 2 6) (_x23 : p true 0 2) (_x20 : p false 4 6) (_x6 : p false 0 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : ¬ p true 2 4 := fun t => c697 h _x25 _x24 _x38 _x42 _x36 t
  have h2 : ¬ p true 4 5 := fun t => c661 h _x25 _x23 _x36 _x39 _x38 t
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h1)
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c1292 h _x22 _x29 _x31 _x32 h1 _x37 h2 t)
  have h5 : ¬ p false 2 3 := fun t => c154 h _x6 _x1 h0 t h3 _x20
  have h6 : ¬ p true 2 3 := fun t => c629 h _x25 _x23 t _x38 _x42 h4
  exact c12 h h5 h6
theorem c13441 (_x12 : p false 2 3) (_x25 : ¬ p true 0 4) (_x22 : ¬ p true 0 1) (_x39 : p true 3 6) (_x24 : p true 0 3) (_x38 : p true 3 5) (_x42 : p true 5 6) (_x1 : p false 0 1) (_x26 : p true 0 5) (_x32 : ¬ p true 1 6) (_x23 : p true 0 2) (_x20 : p false 4 6) (_x6 : p false 0 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h1 : ¬ p true 1 5 := fun t => c317 h _x24 _x23 _x28 t _x42 _x39
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : ¬ p false 2 4 := fun t => c154 h _x6 _x1 h2 _x12 t _x20
  have h4 : ¬ p true 4 6 := fun t => c12657 h _x26 _x38 _x39 _x12 h0 _x23 t _x28 h2 _x6
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c13 h h3 t)
  have h6 : p true 4 5 := Classical.byContradiction (fun t => c1293 h _x22 _x29 h1 _x32 _x25 _x37 t h4)
  exact c641 h _x24 _x23 h5 h6 _x42 _x39
theorem c13442 (_x34 : ¬ p true 2 4) (_x33 : p true 2 3) (_x25 : ¬ p true 0 4) (_x31 : ¬ p true 1 5) (_x22 : ¬ p true 0 1) (_x39 : p true 3 6) (_x26 : p true 0 5) (_x32 : ¬ p true 1 6) (_x23 : p true 0 2) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) : False := by
  have h0 : p true 4 6 := Classical.byContradiction (fun t => c1295 h _x22 _x29 _x31 _x32 _x25 _x34 _x37 t)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c1296 h _x22 _x29 _x31 _x32 _x25 _x34 _x37 t)
  exact c631 h _x26 _x23 _x33 _x39 h0 h1
theorem c13443 (_x27 : ¬ p true 0 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 _x27)
  have h5 : ¬ p false 0 2 := fun t => c12823 h t _x37 _x7 _x29 _x27
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c12959 h t _x37 _x7 _x29 _x27)
  have h7 : p true 0 2 := Classical.byContradiction (fun t => c2 h h5 t)
  have h8 : ¬ p false 2 6 := fun t => c13416 h t _x27 _x37 _x29 _x7
  have h9 : p true 2 6 := Classical.byContradiction (fun t => c15 h h8 t)
  have h10 : ¬ p true 1 6 := fun t => c13437 h t _x27 _x37 _x29 _x7
  have h11 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h10)
  have h12 : ¬ p false 0 5 := fun t => c620 h h3 t h6 h0 h1 h11
  have h13 : p true 0 5 := Classical.byContradiction (fun t => c5 h h12 t)
  have h14 : p false 0 1 := Classical.byContradiction (fun t => c13439 h t _x27 _x37 _x29 _x7)
  have h15 : ¬ p false 5 6 := fun t => c502 h h3 h14 h1 h0 h6 t
  have h16 : ¬ p false 3 5 := fun t => c506 h h3 h14 h1 t h6 h4
  have h17 : p true 5 6 := Classical.byContradiction (fun t => c21 h h15 t)
  have h18 : p false 1 5 := Classical.byContradiction (fun t => c13433 h h12 t h16 h15 h14 h8 h5 h4 h3 h1 _x7)
  have h19 : p true 3 5 := Classical.byContradiction (fun t => c17 h h16 t)
  have h20 : ¬ p false 0 3 := fun t => c554 h h3 t h1 h18 h6 h4
  have h21 : ¬ p false 3 6 := fun t => c530 h h3 h14 h18 h6 h0 t
  have h22 : p true 0 3 := Classical.byContradiction (fun t => c3 h h20 t)
  have h23 : p true 3 6 := Classical.byContradiction (fun t => c18 h h21 t)
  have h24 : ¬ p true 0 1 := fun t => c273 h h22 t h2 h9 h17 h19
  have h25 : ¬ p true 1 5 := fun t => c317 h h22 h7 h2 t h17 h23
  have h26 : ¬ p true 0 4 := fun t => c13440 h t h25 h24 h23 h22 h19 h17 h14 h10 h9 h7 h4 h3 _x37 _x29
  have h27 : ¬ p false 2 3 := fun t => c13441 h t h26 h24 h23 h22 h19 h17 h14 h13 h10 h7 h4 h3 _x37 _x29 h2
  have h28 : p true 2 3 := Classical.byContradiction (fun t => c12 h h27 t)
  have h29 : p true 2 4 := Classical.byContradiction (fun t => c13442 h t h28 h26 h25 h24 h23 h13 h10 h7 _x37 _x29)
  have h30 : ¬ p true 4 5 := fun t => c641 h h22 h7 h29 t h17 h23
  have h31 : p true 4 6 := Classical.byContradiction (fun t => c1293 h h24 _x29 h25 h10 h26 _x37 h30 t)
  exact c645 h h22 h7 h29 h31 h17 h19
theorem c13444 (_x25 : p true 0 4) (_x42 : p true 5 6) (_x9 : ¬ p false 1 4) (_x5 : ¬ p false 0 5) (_x3 : p false 0 3) (_x19 : ¬ p false 4 5) (_x6 : p false 0 6) (_x2 : p false 0 2) (_x31 : p true 1 5) (_x1 : ¬ p false 0 1) (_x32 : p true 1 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h4 : ¬ p true 0 2 := fun t => c431 h h0 t h1 h2 h3 _x42
  have h5 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h6 : ¬ p true 2 6 := fun t => c499 h h0 h5 h3 h2 h1 t
  have h7 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h9 : ¬ p true 2 4 := fun t => c501 h h0 h5 h3 t h1 _x32
  have h10 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h9)
  have h11 : ¬ p false 1 6 := fun t => c214 h _x6 _x2 h10 h7 h8 t
  have h12 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h13 : ¬ p true 2 5 := fun t => c467 h h0 _x25 h2 h1 t _x42
  have h14 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h13)
  have h15 : ¬ p true 4 6 := fun t => c12194 h _x32 h4 _x29 h13 h9 h3 _x37 h6 _x25 _x31 h12 t
  have h16 : ¬ p false 5 6 := fun t => c682 h _x6 _x3 h7 h10 h14 t
  have h17 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h15)
  have h18 : p false 3 5 := Classical.byContradiction (fun t => c1323 h _x1 _x7 _x9 h11 _x5 t _x19 h16)
  exact c646 h _x6 _x2 h14 h18 h7 h17
theorem c13445 (_x14 : p false 2 5) (_x4 : p false 0 4) (_x11 : ¬ p false 1 6) (_x9 : ¬ p false 1 4) (_x13 : p false 2 4) (_x5 : ¬ p false 0 5) (_x3 : p false 0 3) (_x19 : ¬ p false 4 5) (_x6 : p false 0 6) (_x1 : ¬ p false 0 1) (_x15 : p false 2 6) (_x16 : p false 3 4) : False := by
  have h0 : ¬ p false 5 6 := fun t => c682 h _x6 _x3 _x16 _x13 _x14 t
  exact c13200 h _x9 h0 _x5 _x19 _x16 _x4 _x1 _x14 _x15 _x11 _x6
theorem c13446 (_x4 : p false 0 4) (_x13 : p false 2 4) (_x5 : ¬ p false 0 5) (_x3 : p false 0 3) (_x19 : ¬ p false 4 5) (_x6 : p false 0 6) (_x2 : p false 0 2) (_x1 : ¬ p false 0 1) (_x15 : p false 2 6) (_x16 : p false 3 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 1 6 := fun t => c214 h _x6 _x2 _x13 _x16 _x8 t
  have h1 : ¬ p false 1 4 := fun t => c230 h _x6 _x3 _x8 t _x13 _x15
  have h2 : ¬ p false 2 5 := fun t => c13445 h t _x4 h0 h1 _x13 _x5 _x3 _x19 _x6 _x1 _x15 _x16
  have h3 : ¬ p false 3 5 := fun t => c6893 h _x4 _x7 h2 h1 _x8 _x19 t _x5 _x15 _x2 _x1 _x16
  exact c1326 h _x1 _x7 h1 h0 _x5 h2 h3 _x19
theorem c13447 (_x5 : ¬ p false 0 5) (_x3 : p false 0 3) (_x19 : ¬ p false 4 5) (_x6 : p false 0 6) (_x2 : p false 0 2) (_x31 : p true 1 5) (_x1 : ¬ p false 0 1) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h6 : ¬ p true 2 4 := fun t => c501 h h1 h5 h0 t h4 _x32
  have h7 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h6)
  have h8 : ¬ p false 1 4 := fun t => c230 h _x6 _x3 h3 t h7 _x15
  have h9 : ¬ p false 0 4 := fun t => c13446 h t h7 _x5 _x3 _x19 _x6 _x2 _x1 _x15 h2 h3 _x7
  have h10 : p true 0 4 := Classical.byContradiction (fun t => c4 h h9 t)
  have h11 : ¬ p true 2 5 := fun t => c485 h h1 h10 h0 t h4 _x32
  have h12 : ¬ p true 5 6 := fun t => c13444 h h10 t h8 _x5 _x3 _x19 _x6 _x2 _x31 _x1 _x32 _x37 _x29 _x7
  have h13 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h11)
  have h14 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h12)
  exact c682 h _x6 _x3 h2 h7 h13 h14
theorem c13448 (_x13 : p false 2 4) (_x5 : p false 0 5) (_x3 : p false 0 3) (_x19 : ¬ p false 4 5) (_x6 : p false 0 6) (_x2 : p false 0 2) (_x1 : ¬ p false 0 1) (_x15 : p false 2 6) (_x27 : p true 0 6) (_x16 : p false 3 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : ¬ p false 3 5 := fun t => c736 h _x6 _x5 t _x16 _x13 _x15
  have h3 : ¬ p false 1 4 := fun t => c230 h _x6 _x3 _x8 t _x13 _x15
  have h4 : ¬ p false 1 6 := fun t => c214 h _x6 _x2 _x13 _x16 _x8 t
  have h5 : ¬ p false 5 6 := fun t => c684 h _x5 _x3 _x16 _x13 _x15 t
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h h2 t)
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c9 h h3 t)
  have h8 : p false 2 5 := Classical.byContradiction (fun t => c1322 h _x1 _x7 h3 h4 t h2 _x19 h5)
  have h9 : ¬ p true 3 6 := fun t => c519 h _x27 h1 h7 h0 h6 t
  have h10 : ¬ p false 3 6 := fun t => c732 h _x6 _x5 h8 _x13 _x16 t
  exact c18 h h10 h9
theorem c13449 (_x25 : p true 0 4) (_x13 : ¬ p false 2 4) (_x5 : p false 0 5) (_x3 : p false 0 3) (_x19 : ¬ p false 4 5) (_x2 : p false 0 2) (_x10 : ¬ p false 1 5) (_x1 : ¬ p false 0 1) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x27 : p true 0 6) (_x16 : p false 3 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h4 : ¬ p true 5 6 := fun t => c383 h _x27 h0 h1 h3 h2 t
  have h5 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h4)
  have h6 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h7 : ¬ p true 2 5 := fun t => c479 h _x27 _x25 h3 t h6 _x32
  have h8 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h7)
  have h9 : ¬ p false 1 6 := fun t => c352 h _x5 _x3 _x8 t _x15 h8
  have h10 : ¬ p false 4 6 := fun t => c688 h _x5 _x3 _x16 t _x15 h8
  have h11 : p false 0 4 := Classical.byContradiction (fun t => c1274 h _x1 _x7 _x10 h9 t _x13 _x19 h10)
  have h12 : ¬ p false 2 3 := fun t => c11945 h h5 _x2 _x10 _x19 t h10 _x15 h11 _x1 _x7 _x13 _x5
  have h13 : ¬ p false 3 5 := fun t => c666 h h11 _x2 _x15 h5 t _x16
  have h14 : p true 2 3 := Classical.byContradiction (fun t => c12 h h12 t)
  have h15 : p true 3 5 := Classical.byContradiction (fun t => c17 h h13 t)
  exact c25 h _x25 h0 h1 h14 h15 h2
theorem c13450 (_x3 : p false 0 3) (_x19 : ¬ p false 4 5) (_x6 : p false 0 6) (_x2 : p false 0 2) (_x10 : ¬ p false 1 5) (_x1 : ¬ p false 0 1) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h4 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c13447 h t _x3 _x19 _x6 _x2 h1 _x1 _x32 _x15 _x37 _x29 _x7)
  have h8 : ¬ p false 2 4 := fun t => c13448 h t h7 _x3 _x19 _x6 _x2 _x1 _x15 h3 h4 h5 _x7
  have h9 : p true 2 4 := Classical.byContradiction (fun t => c13 h h8 t)
  have h10 : ¬ p true 5 6 := fun t => c383 h h3 h2 h6 h9 h0 t
  have h11 : ¬ p true 2 6 := fun t => c411 h h3 h2 h1 h0 h9 t
  have h12 : ¬ p true 0 5 := fun t => c501 h h3 t h0 h9 h6 _x32
  have h13 : ¬ p true 0 2 := fun t => c447 h h3 t h9 h0 h1 _x32
  have h14 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h10)
  have h15 : ¬ p true 0 4 := fun t => c13449 h t h8 h7 _x3 _x19 _x2 _x10 _x1 _x32 _x15 h3 h4 h5 _x7
  have h16 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h15)
  have h17 : ¬ p false 3 5 := fun t => c666 h h16 _x2 _x15 h14 t h4
  have h18 : ¬ p false 2 3 := fun t => c716 h h7 h16 h4 t _x15 h14
  have h19 : p true 3 5 := Classical.byContradiction (fun t => c17 h h17 t)
  have h20 : p true 2 3 := Classical.byContradiction (fun t => c12 h h18 t)
  have h21 : ¬ p true 3 6 := fun t => c759 h _x32 h6 h9 h0 h19 t
  have h22 : ¬ p true 0 3 := fun t => c29 h t h2 h6 h9 h0 h19
  have h23 : ¬ p true 4 6 := fun t => c747 h _x32 h6 h20 h19 h0 t
  exact c1137 h h13 h22 h15 h12 h11 h21 h23 h10
theorem c13451 (_x25 : p true 0 4) (_x42 : p true 5 6) (_x34 : ¬ p true 2 4) (_x24 : p true 0 3) (_x40 : p true 4 5) (_x6 : p false 0 6) (_x2 : p false 0 2) (_x31 : p true 1 5) (_x22 : p true 0 1) (_x32 : p true 1 6) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : ¬ p true 2 6 := fun t => c393 h _x25 _x22 _x28 t _x42 _x40
  have h3 : ¬ p true 2 5 := fun t => c485 h _x27 _x25 _x40 t _x28 _x32
  have h4 : ¬ p true 0 2 := fun t => c441 h _x25 t _x28 _x32 _x42 _x40
  have h5 : ¬ p true 3 6 := fun t => c581 h _x25 _x24 t _x32 _x31 _x40
  have h6 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h5)
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c1442 h h4 _x34 h3 h2 _x29 _x37 t h5)
  have h8 : ¬ p false 1 4 := fun t => c210 h _x6 _x2 h0 t h1 h6
  have h9 : ¬ p true 1 4 := fun t => c577 h _x25 _x24 h7 _x42 _x32 t
  exact c9 h h8 h9
theorem c13452 (_x42 : p true 5 6) (_x5 : ¬ p false 0 5) (_x24 : p true 0 3) (_x19 : ¬ p false 4 5) (_x6 : p false 0 6) (_x2 : p false 0 2) (_x31 : p true 1 5) (_x1 : ¬ p false 0 1) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h3 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h4 : ¬ p true 2 4 := fun t => c501 h h2 h3 h1 t h0 _x32
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h6 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h8 : ¬ p true 2 3 := fun t => c355 h h2 _x24 t h0 _x31 _x42
  have h9 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h8)
  have h10 : ¬ p true 0 4 := fun t => c13451 h t _x42 h4 _x24 h1 _x6 _x2 _x31 h5 _x32 h2 _x37 _x29 h0
  have h11 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h10)
  have h12 : ¬ p false 1 4 := fun t => c252 h _x6 h11 t h7 h9 _x15
  have h13 : p true 1 4 := Classical.byContradiction (fun t => c9 h h12 t)
  have h14 : ¬ p true 3 5 := fun t => c575 h h2 _x24 t h1 h13 _x32
  have h15 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h14)
  have h16 : p false 2 5 := Classical.byContradiction (fun t => c6893 h h11 _x7 t h12 h7 _x19 h15 _x5 _x15 _x2 _x1 h6)
  exact c718 h _x6 h11 h6 h15 h16 _x15
theorem c13453 (_x5 : ¬ p false 0 5) (_x24 : p true 0 3) (_x19 : ¬ p false 4 5) (_x6 : p false 0 6) (_x2 : p false 0 2) (_x31 : p true 1 5) (_x1 : ¬ p false 0 1) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h6 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h7 : ¬ p true 2 4 := fun t => c501 h h2 h6 h0 t h5 _x32
  have h8 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h7)
  have h9 : ¬ p true 5 6 := fun t => c13452 h t _x5 _x24 _x19 _x6 _x2 _x31 _x1 _x32 _x15 _x37 _x29 _x7
  have h10 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h9)
  have h11 : ¬ p false 3 5 := fun t => c634 h _x6 _x2 h8 h3 t h10
  have h12 : p true 3 5 := Classical.byContradiction (fun t => c17 h h11 t)
  have h13 : ¬ p true 1 4 := fun t => c575 h h2 _x24 h12 h0 t _x32
  have h14 : ¬ p true 4 6 := fun t => c545 h _x24 h1 _x32 t h0 h12
  have h15 : ¬ p true 2 3 := fun t => c381 h h2 h6 h12 t h5 _x32
  have h16 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h13)
  have h17 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h14)
  have h18 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h15)
  exact c202 h _x6 _x2 h18 h4 h16 h17
theorem c13454 (_x42 : p true 5 6) (_x5 : p false 0 5) (_x24 : p true 0 3) (_x40 : p true 4 5) (_x6 : p false 0 6) (_x2 : p false 0 2) (_x31 : p true 1 5) (_x22 : p true 0 1) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : ¬ p true 2 4 := fun t => c383 h _x27 _x22 _x28 t _x40 _x42
  have h3 : ¬ p true 2 3 := fun t => c355 h _x27 _x24 t _x28 _x31 _x42
  have h4 : ¬ p true 0 4 := fun t => c13451 h t _x42 h2 _x24 _x40 _x6 _x2 _x31 _x22 _x32 _x27 _x37 _x29 _x28
  have h5 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h2)
  have h6 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h3)
  have h7 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h4)
  have h8 : ¬ p false 3 5 := fun t => c736 h _x6 _x5 t h0 h5 _x15
  have h9 : ¬ p false 1 4 := fun t => c252 h _x6 h7 t h1 h6 _x15
  have h10 : p true 3 5 := Classical.byContradiction (fun t => c17 h h8 t)
  have h11 : p true 1 4 := Classical.byContradiction (fun t => c9 h h9 t)
  exact c575 h _x27 _x24 h10 _x40 h11 _x32
theorem c13455 (_x25 : p true 0 4) (_x21 : p false 5 6) (_x5 : p false 0 5) (_x24 : p true 0 3) (_x19 : ¬ p false 4 5) (_x6 : p false 0 6) (_x2 : p false 0 2) (_x10 : ¬ p false 1 5) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x27 : p true 0 6) (_x16 : p false 3 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : ¬ p true 2 5 := fun t => c485 h _x27 _x25 h0 t h2 _x32
  have h4 : ¬ p true 2 3 := fun t => c117 h _x25 _x24 t h2 h1 h0
  have h5 : ¬ p true 3 6 := fun t => c581 h _x25 _x24 t _x32 h1 h0
  have h6 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h3)
  have h7 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h4)
  have h8 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h5)
  have h9 : ¬ p false 0 4 := fun t => c714 h _x6 t _x16 h7 h6 _x21
  have h10 : ¬ p false 2 4 := fun t => c732 h _x6 _x5 h6 t _x16 h8
  exact c6874 h h7 _x2 h9 _x7 _x8 h10 _x5 _x10 _x16 _x15 _x19 _x21
theorem c13456 (_x19 : ¬ p false 4 5) (_x6 : p false 0 6) (_x2 : p false 0 2) (_x10 : ¬ p false 1 5) (_x1 : ¬ p false 0 1) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h6 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h7 : ¬ p false 0 3 := fun t => c13450 h t _x19 _x6 _x2 _x10 _x1 _x32 _x15 _x37 _x29 _x7
  have h8 : p true 0 3 := Classical.byContradiction (fun t => c3 h h7 t)
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c13453 h t h8 _x19 _x6 _x2 h0 _x1 _x32 _x15 _x37 _x29 _x7)
  have h10 : ¬ p true 5 6 := fun t => c13454 h t h9 h8 h6 _x6 _x2 h0 h1 _x32 _x15 h2 _x37 _x29 h5
  have h11 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h10)
  have h12 : ¬ p true 0 4 := fun t => c13455 h t h11 h9 h8 _x19 _x6 _x2 _x10 _x32 _x15 h2 h3 h4 _x7
  have h13 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h12)
  have h14 : ¬ p false 1 6 := fun t => c218 h h13 _x2 _x15 t h4 h3
  have h15 : ¬ p false 2 3 := fun t => c716 h h9 h13 h3 t _x15 h11
  have h16 : ¬ p false 3 5 := fun t => c666 h h13 _x2 _x15 h11 t h3
  have h17 : p true 2 3 := Classical.byContradiction (fun t => c12 h h15 t)
  have h18 : p false 3 6 := Classical.byContradiction (fun t => c1224 h _x1 _x7 _x10 h14 h7 h15 h16 t)
  have h19 : ¬ p true 2 5 := fun t => c359 h h2 h8 h17 t h0 _x32
  have h20 : ¬ p false 2 5 := fun t => c720 h h9 h13 h3 h18 _x15 t
  exact c14 h h20 h19
theorem c13457 (_x25 : p true 0 4) (_x35 : p true 2 5) (_x42 : p true 5 6) (_x3 : p false 0 3) (_x6 : p false 0 6) (_x31 : p true 1 5) (_x15 : p false 2 6) (_x27 : p true 0 6) (_x8 : p false 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 2 4 := fun t => c475 h _x27 _x25 t _x28 _x31 _x42
  have h1 : ¬ p true 1 4 := fun t => c467 h _x27 _x25 t _x28 _x35 _x42
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h0)
  have h3 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h1)
  exact c230 h _x6 _x3 _x8 h3 h2 _x15
theorem c13458 (_x5 : ¬ p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x19 : p false 4 5) (_x6 : p false 0 6) (_x2 : p false 0 2) (_x1 : ¬ p false 0 1) (_x15 : p false 2 6) (_x16 : p false 3 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 5 6 := fun t => c668 h _x3 _x2 _x15 t _x19 _x16
  have h1 : p true 5 6 := Classical.byContradiction (fun t => c21 h h0 t)
  have h2 : ¬ p false 2 5 := fun t => c686 h _x6 _x3 _x16 _x19 t _x15
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h6 : ¬ p false 4 6 := fun t => c13349 h _x19 _x6 _x16 _x4 _x2 _x5 _x3 t _x15
  have h7 : ¬ p false 2 4 := fun t => c12267 h _x3 t h0 _x4 _x16 _x5 h2 _x15 _x1 _x7 _x8 _x6
  have h8 : p true 4 6 := Classical.byContradiction (fun t => c20 h h6 t)
  have h9 : p true 2 4 := Classical.byContradiction (fun t => c13 h h7 t)
  exact c385 h h5 h3 h4 h9 h8 h1
theorem c13459 (_x3 : p false 0 3) (_x19 : p false 4 5) (_x6 : p false 0 6) (_x2 : p false 0 2) (_x31 : p true 1 5) (_x1 : ¬ p false 0 1) (_x15 : p false 2 6) (_x27 : p true 0 6) (_x16 : p false 3 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : ¬ p false 5 6 := fun t => c668 h _x3 _x2 _x15 t _x19 _x16
  have h3 : ¬ p false 2 5 := fun t => c686 h _x6 _x3 _x16 _x19 t _x15
  have h4 : p true 5 6 := Classical.byContradiction (fun t => c21 h h2 t)
  have h5 : p true 2 5 := Classical.byContradiction (fun t => c14 h h3 t)
  have h6 : ¬ p true 0 4 := fun t => c13457 h t h5 h4 _x3 _x6 _x31 _x15 _x27 _x8 h1
  have h7 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h6)
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c13458 h t h7 _x3 _x19 _x6 _x2 _x1 _x15 _x16 _x8 _x7)
  have h9 : ¬ p false 3 6 := fun t => c658 h h8 _x2 _x15 t _x16 _x19
  have h10 : ¬ p false 2 3 := fun t => c740 h _x6 h8 _x19 _x16 t _x15
  have h11 : p true 3 6 := Classical.byContradiction (fun t => c18 h h9 t)
  have h12 : p true 2 3 := Classical.byContradiction (fun t => c12 h h10 t)
  exact c287 h _x27 h0 _x31 h5 h12 h11
theorem c13460 (_x18 : ¬ p false 3 6) (_x4 : ¬ p false 0 4) (_x11 : ¬ p false 1 6) (_x25 : p true 0 4) (_x21 : ¬ p false 5 6) (_x5 : ¬ p false 0 5) (_x12 : p false 2 3) (_x42 : p true 5 6) (_x3 : ¬ p false 0 3) (_x6 : p false 0 6) (_x2 : p false 0 2) (_x31 : p true 1 5) (_x1 : ¬ p false 0 1) (_x8 : p false 1 3) : False := by
  have h0 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h1 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c1118 h _x1 _x3 _x4 _x5 _x11 _x18 t _x21)
  have h3 : ¬ p true 1 4 := fun t => c585 h _x25 h0 h1 _x42 _x31 t
  have h4 : ¬ p false 1 4 := fun t => c202 h _x6 _x2 _x12 _x8 t h2
  exact c9 h h4 h3
theorem c13461 (_x18 : p false 3 6) (_x13 : p false 2 4) (_x21 : ¬ p false 5 6) (_x5 : ¬ p false 0 5) (_x19 : p false 4 5) (_x6 : p false 0 6) (_x2 : p false 0 2) (_x1 : ¬ p false 0 1) (_x16 : p false 3 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 1 6 := fun t => c214 h _x6 _x2 _x13 _x16 _x8 t
  have h1 : ¬ p false 3 5 := fun t => c638 h _x6 _x2 _x13 _x19 t _x18
  have h2 : ¬ p false 2 5 := fun t => c650 h _x6 _x2 t _x19 _x16 _x18
  have h3 : ¬ p false 1 4 := fun t => c210 h _x6 _x2 _x13 t _x8 _x18
  exact c1325 h _x1 _x7 h3 h0 _x5 h2 h1 _x21
theorem c13462 (_x25 : p true 0 4) (_x42 : p true 5 6) (_x19 : p false 4 5) (_x6 : p false 0 6) (_x2 : p false 0 2) (_x31 : p true 1 5) (_x1 : ¬ p false 0 1) (_x15 : p false 2 6) (_x27 : p true 0 6) (_x16 : p false 3 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 0 3 := fun t => c13459 h t _x19 _x6 _x2 _x31 _x1 _x15 _x27 _x16 _x8 _x7
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c3 h h0 t)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : ¬ p true 2 3 := fun t => c355 h _x27 h1 t h2 _x31 _x42
  have h4 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h3)
  have h5 : ¬ p false 5 6 := fun t => c622 h _x6 _x2 h4 _x16 _x19 t
  have h6 : ¬ p false 0 5 := fun t => c740 h _x6 t _x19 _x16 h4 _x15
  have h7 : ¬ p true 2 4 := fun t => c475 h _x27 _x25 t h2 _x31 _x42
  have h8 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h7)
  have h9 : ¬ p false 1 6 := fun t => c214 h _x6 _x2 h8 _x16 _x8 t
  have h10 : ¬ p false 3 6 := fun t => c13461 h t h8 h5 h6 _x19 _x6 _x2 _x1 _x16 _x8 _x7
  have h11 : p true 3 6 := Classical.byContradiction (fun t => c18 h h10 t)
  have h12 : p false 0 4 := Classical.byContradiction (fun t => c13460 h h10 t h9 _x25 h5 h6 h4 _x42 h0 _x6 _x2 _x31 _x1 _x8)
  have h13 : ¬ p true 1 4 := fun t => c585 h _x25 h1 h11 _x42 _x31 t
  have h14 : ¬ p false 1 4 := fun t => c252 h _x6 h12 t _x8 h4 _x15
  exact c9 h h14 h13
theorem c13463 (_x42 : p true 5 6) (_x19 : p false 4 5) (_x6 : p false 0 6) (_x2 : p false 0 2) (_x31 : p true 1 5) (_x1 : ¬ p false 0 1) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h1 : ¬ p false 0 3 := fun t => c13459 h t _x19 _x6 _x2 _x31 _x1 _x15 _x27 h0 _x8 _x7
  have h2 : p true 0 3 := Classical.byContradiction (fun t => c3 h h1 t)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : ¬ p true 2 3 := fun t => c355 h _x27 h2 t h4 _x31 _x42
  have h6 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h5)
  have h7 : ¬ p false 0 5 := fun t => c740 h _x6 t _x19 h0 h6 _x15
  have h8 : ¬ p false 5 6 := fun t => c622 h _x6 _x2 h6 h0 _x19 t
  have h9 : ¬ p true 0 4 := fun t => c13462 h t _x42 _x19 _x6 _x2 _x31 _x1 _x15 _x27 h0 _x8 _x7
  have h10 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h9)
  have h11 : ¬ p false 1 4 := fun t => c252 h _x6 h10 t _x8 h6 _x15
  have h12 : ¬ p false 3 5 := fun t => c724 h _x6 h10 _x19 t h6 _x15
  have h13 : p true 1 4 := Classical.byContradiction (fun t => c9 h h11 t)
  have h14 : p true 3 5 := Classical.byContradiction (fun t => c17 h h12 t)
  have h15 : ¬ p true 4 6 := fun t => c12057 h _x15 h8 h0 h7 h6 h10 h12 _x1 t _x7 _x8 _x6
  have h16 : ¬ p true 0 2 := fun t => c321 h h2 t h4 _x32 _x42 h14
  have h17 : ¬ p true 2 6 := fun t => c273 h h2 h3 h4 t _x42 h14
  have h18 : ¬ p true 4 5 := fun t => c575 h _x27 h2 h14 t h13 _x32
  have h19 : ¬ p true 2 5 := fun t => c365 h _x27 h2 h14 t h4 _x32
  exact c6686 h h19 h17 _x37 h9 h18 h15 _x31 h2 _x42 h16 _x27
theorem c13464 (_x6 : p false 0 6) (_x2 : p false 0 2) (_x10 : ¬ p false 1 5) (_x1 : ¬ p false 0 1) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c13456 h t _x6 _x2 _x10 _x1 _x32 _x15 _x37 _x29 _x7)
  have h6 : ¬ p false 0 3 := fun t => c13459 h t h5 _x6 _x2 h0 _x1 _x15 h2 h3 h4 _x7
  have h7 : p true 0 3 := Classical.byContradiction (fun t => c3 h h6 t)
  have h8 : ¬ p true 5 6 := fun t => c13463 h t h5 _x6 _x2 h0 _x1 _x32 _x15 h2 _x37 h4 _x7
  have h9 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h8)
  have h10 : ¬ p false 2 3 := fun t => c622 h _x6 _x2 t h3 h5 h9
  have h11 : p true 2 3 := Classical.byContradiction (fun t => c12 h h10 t)
  have h12 : ¬ p true 2 5 := fun t => c359 h h2 h7 h11 t h0 _x32
  have h13 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h12)
  have h14 : ¬ p false 1 6 := fun t => c806 h t h4 h3 h5 h13 _x15
  have h15 : ¬ p false 3 6 := fun t => c650 h _x6 _x2 h13 h5 h3 t
  have h16 : p true 3 6 := Classical.byContradiction (fun t => c18 h h15 t)
  have h17 : p false 3 5 := Classical.byContradiction (fun t => c1224 h _x1 _x7 _x10 h14 h6 h10 t h15)
  have h18 : ¬ p false 0 4 := fun t => c666 h t _x2 _x15 h9 h17 h3
  have h19 : ¬ p false 2 4 := fun t => c634 h _x6 _x2 t h3 h17 h9
  have h20 : p true 0 4 := Classical.byContradiction (fun t => c4 h h18 t)
  have h21 : p true 2 4 := Classical.byContradiction (fun t => c13 h h19 t)
  exact c183 h h20 h1 _x32 h16 h11 h21
theorem c13465 (_x24 : ¬ p true 0 3) (_x30 : p true 1 4) (_x23 : ¬ p true 0 2) (_x36 : ¬ p true 2 6) (_x35 : ¬ p true 2 5) (_x34 : ¬ p true 2 4) (_x40 : p true 4 5) (_x22 : p true 0 1) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c1446 h _x23 _x34 _x35 _x36 _x24 _x29 _x37 t)
  have h1 : p true 3 6 := Classical.byContradiction (fun t => c1445 h _x23 _x34 _x35 _x36 _x24 _x29 _x37 t)
  exact c519 h _x27 _x22 _x30 _x40 h0 h1
theorem c13466 (_x25 : p true 0 4) (_x3 : p false 0 3) (_x42 : p true 5 6) (_x40 : p true 4 5) (_x2 : p false 0 2) (_x31 : p true 1 5) (_x22 : p true 0 1) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 2 4 := fun t => c383 h _x27 _x22 _x28 t _x40 _x42
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : ¬ p true 2 5 := fun t => c485 h _x27 _x25 _x40 t _x28 _x32
  have h3 : ¬ p true 2 6 := fun t => c393 h _x25 _x22 _x28 t _x42 _x40
  have h4 : ¬ p true 0 2 := fun t => c441 h _x25 t _x28 _x32 _x42 _x40
  have h5 : ¬ p true 4 6 := fun t => c12194 h _x32 h4 _x29 h2 h0 _x40 _x37 h3 _x25 _x31 _x22 t
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h5)
  have h7 : ¬ p false 1 4 := fun t => c224 h _x3 _x2 _x15 h6 t h1
  have h8 : p true 1 4 := Classical.byContradiction (fun t => c9 h h7 t)
  have h9 : p true 0 3 := Classical.byContradiction (fun t => c13465 h t h8 h4 h3 h2 h0 _x40 _x22 _x27 _x37 _x29)
  have h10 : ¬ p true 3 6 := fun t => c581 h _x25 h9 t _x32 _x31 _x40
  have h11 : ¬ p true 3 5 := fun t => c577 h _x25 h9 t _x42 _x32 h8
  exact c1442 h h4 h0 h2 h3 _x29 _x37 h11 h10
theorem c13467 (_x9 : ¬ p false 1 4) (_x14 : p false 2 5) (_x24 : ¬ p true 0 3) (_x21 : ¬ p false 5 6) (_x5 : ¬ p false 0 5) (_x11 : ¬ p false 1 6) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x42 : p true 5 6) (_x19 : ¬ p false 4 5) (_x1 : ¬ p false 0 1) (_x15 : p false 2 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h4 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h5 : ¬ p true 2 4 := fun t => c383 h h3 h1 h2 t h4 _x42
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h7 : p false 3 5 := Classical.byContradiction (fun t => c1323 h _x1 _x7 _x9 _x11 _x5 t _x19 _x21)
  have h8 : ¬ p true 0 2 := fun t => c431 h h3 t h2 h6 h4 _x42
  have h9 : ¬ p true 2 6 := fun t => c499 h h3 h0 h4 h6 h2 t
  have h10 : ¬ p false 4 6 := fun t => c692 h _x4 _x3 h7 _x14 _x15 t
  have h11 : p true 2 5 := Classical.byContradiction (fun t => c13465 h _x24 h6 h8 h9 t h5 h4 h1 h3 _x37 _x29)
  have h12 : p true 4 6 := Classical.byContradiction (fun t => c20 h h10 t)
  exact c387 h h3 h1 h2 h11 h4 h12
theorem c13468 (_x14 : p false 2 5) (_x24 : ¬ p true 0 3) (_x21 : ¬ p false 5 6) (_x5 : ¬ p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x42 : p true 5 6) (_x19 : ¬ p false 4 5) (_x6 : ¬ p false 0 6) (_x2 : p false 0 2) (_x10 : ¬ p false 1 5) (_x1 : ¬ p false 0 1) (_x15 : p false 2 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h2 : ¬ p false 1 6 := fun t => c218 h _x4 _x2 _x15 t h0 h1
  have h3 : p false 1 4 := Classical.byContradiction (fun t => c13467 h t _x14 _x24 _x21 _x5 h2 _x4 _x3 _x42 _x19 _x1 _x15 _x37 _x29 _x7)
  have h4 : ¬ p false 3 6 := fun t => c222 h _x4 _x2 _x15 t h0 h3
  have h5 : ¬ p false 4 6 := fun t => c224 h _x3 _x2 _x15 t h3 h0
  have h6 : ¬ p false 3 5 := fun t => c102 h _x4 _x2 _x14 t h0 h3
  exact c1874 h _x5 _x10 h6 _x19 _x6 h2 h4 h5
theorem c13469 (_x14 : ¬ p false 2 5) (_x21 : ¬ p false 5 6) (_x5 : ¬ p false 0 5) (_x11 : ¬ p false 1 6) (_x3 : p false 0 3) (_x19 : ¬ p false 4 5) (_x2 : p false 0 2) (_x1 : ¬ p false 0 1) (_x15 : p false 2 6) (_x27 : p true 0 6) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h4 : p false 1 4 := Classical.byContradiction (fun t => c1324 h _x1 _x7 t _x11 _x5 _x14 _x19 _x21)
  have h5 : ¬ p true 4 6 := fun t => c387 h _x27 h1 h2 h3 h0 t
  have h6 : ¬ p false 4 6 := fun t => c224 h _x3 _x2 _x15 t h4 _x8
  exact c20 h h6 h5
theorem c13470 (_x9 : ¬ p false 1 4) (_x24 : p true 0 3) (_x14 : p false 2 5) (_x21 : ¬ p false 5 6) (_x5 : ¬ p false 0 5) (_x11 : ¬ p false 1 6) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x42 : p true 5 6) (_x19 : ¬ p false 4 5) (_x1 : ¬ p false 0 1) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h4 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h5 : ¬ p true 2 4 := fun t => c383 h h3 h1 h2 t h4 _x42
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h7 : p false 3 5 := Classical.byContradiction (fun t => c1323 h _x1 _x7 _x9 _x11 _x5 t _x19 _x21)
  have h8 : ¬ p true 0 2 := fun t => c431 h h3 t h2 h6 h4 _x42
  have h9 : ¬ p true 2 6 := fun t => c499 h h3 h0 h4 h6 h2 t
  have h10 : ¬ p true 3 6 := fun t => c579 h h0 _x24 t _x32 h6 h4
  have h11 : ¬ p true 3 5 := fun t => c575 h h3 _x24 t h4 h6 _x32
  have h12 : ¬ p false 4 6 := fun t => c692 h _x4 _x3 h7 _x14 _x15 t
  have h13 : p true 2 5 := Classical.byContradiction (fun t => c1442 h h8 h5 t h9 _x29 _x37 h11 h10)
  have h14 : p true 4 6 := Classical.byContradiction (fun t => c20 h h12 t)
  exact c387 h h3 h1 h2 h13 h4 h14
theorem c13471 (_x21 : ¬ p false 5 6) (_x5 : ¬ p false 0 5) (_x3 : p false 0 3) (_x42 : p true 5 6) (_x19 : ¬ p false 4 5) (_x2 : p false 0 2) (_x10 : ¬ p false 1 5) (_x1 : ¬ p false 0 1) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h5 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h6 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h7 : ¬ p true 0 4 := fun t => c13466 h t _x3 _x42 h6 _x2 h5 h4 _x32 _x15 h3 _x37 _x29 h2
  have h8 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h7)
  have h9 : ¬ p false 1 6 := fun t => c218 h h8 _x2 _x15 t h0 h1
  have h10 : ¬ p false 0 6 := fun t => c13464 h t _x2 _x10 _x1 _x32 _x15 _x37 _x29 _x7
  have h11 : p false 2 5 := Classical.byContradiction (fun t => c13469 h t _x21 _x5 h9 _x3 _x19 _x2 _x1 _x15 h3 h0 _x7)
  have h12 : p true 0 3 := Classical.byContradiction (fun t => c13468 h h11 t _x21 _x5 h8 _x3 _x42 _x19 h10 _x2 _x10 _x1 _x15 _x37 _x29 _x7)
  have h13 : p false 1 4 := Classical.byContradiction (fun t => c13470 h t h12 h11 _x21 _x5 h9 h8 _x3 _x42 _x19 _x1 _x32 _x15 _x37 _x29 _x7)
  have h14 : ¬ p false 3 6 := fun t => c222 h h8 _x2 _x15 t h0 h13
  have h15 : ¬ p false 4 6 := fun t => c224 h _x3 _x2 _x15 t h13 h0
  have h16 : ¬ p false 3 5 := fun t => c102 h h8 _x2 h11 t h0 h13
  exact c1874 h _x5 _x10 h16 _x19 h10 h9 h14 h15
theorem c13472 (_x14 : p false 2 5) (_x17 : ¬ p false 3 5) (_x21 : p false 5 6) (_x5 : ¬ p false 0 5) (_x11 : ¬ p false 1 6) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x13 : p false 2 4) (_x19 : ¬ p false 4 5) (_x6 : ¬ p false 0 6) (_x2 : p false 0 2) (_x10 : ¬ p false 1 5) (_x16 : p false 3 4) : False := by
  have h0 : ¬ p false 3 6 := fun t => c704 h _x4 _x3 t _x21 _x14 _x13
  have h1 : ¬ p false 4 6 := fun t => c656 h _x3 _x2 _x14 _x21 t _x16
  exact c1874 h _x5 _x10 _x17 _x19 _x6 _x11 h0 h1
theorem c13473 (_x5 : ¬ p false 0 5) (_x3 : p false 0 3) (_x42 : p true 5 6) (_x19 : ¬ p false 4 5) (_x2 : p false 0 2) (_x10 : ¬ p false 1 5) (_x1 : ¬ p false 0 1) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h5 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h6 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h7 : ¬ p true 0 4 := fun t => c13466 h t _x3 _x42 h6 _x2 h5 h4 _x32 _x15 h3 _x37 _x29 h2
  have h8 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h7)
  have h9 : ¬ p false 1 6 := fun t => c218 h h8 _x2 _x15 t h0 h1
  have h10 : ¬ p true 2 4 := fun t => c383 h h3 h4 h2 t h6 _x42
  have h11 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h10)
  have h12 : ¬ p false 0 6 := fun t => c13464 h t _x2 _x10 _x1 _x32 _x15 _x37 _x29 _x7
  have h13 : p false 5 6 := Classical.byContradiction (fun t => c13471 h t _x5 _x3 _x42 _x19 _x2 _x10 _x1 _x32 _x15 _x37 _x29 _x7)
  have h14 : ¬ p false 3 5 := fun t => c696 h h8 _x3 t h13 _x15 h11
  have h15 : ¬ p false 2 5 := fun t => c13472 h t h14 h13 _x5 h9 h8 _x3 h11 _x19 h12 _x2 _x10 h1
  have h16 : p false 1 4 := Classical.byContradiction (fun t => c1326 h _x1 _x7 t h9 _x5 h15 h14 _x19)
  have h17 : ¬ p false 3 6 := fun t => c6479 h _x7 h9 _x5 h15 _x1 h8 _x15 t _x19 _x2 h14
  have h18 : p false 4 6 := Classical.byContradiction (fun t => c1869 h _x5 h15 h14 _x19 h12 h9 h17 t)
  exact c224 h _x3 _x2 _x15 h18 h16 h0
theorem c13474 (_x14 : p false 2 5) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x13 : p false 2 4) (_x6 : ¬ p false 0 6) (_x10 : ¬ p false 1 5) (_x1 : ¬ p false 0 1) (_x15 : p false 2 6) (_x16 : p false 3 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 5 6 := fun t => c684 h _x5 _x3 _x16 _x13 _x15 t
  have h1 : ¬ p false 3 6 := fun t => c720 h _x5 _x4 _x16 t _x15 _x14
  have h2 : ¬ p false 4 6 := fun t => c688 h _x5 _x3 _x16 t _x15 _x14
  have h3 : ¬ p false 1 4 := fun t => c110 h _x5 _x3 _x8 t _x13 _x14
  exact c1373 h _x1 _x7 h3 _x10 _x6 h1 h2 h0
theorem c13475 (_x3 : p false 0 3) (_x42 : p true 5 6) (_x19 : ¬ p false 4 5) (_x2 : p false 0 2) (_x10 : ¬ p false 1 5) (_x1 : ¬ p false 0 1) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h4 : ¬ p true 2 4 := fun t => c383 h h2 h0 h1 t h3 _x42
  have h5 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h4)
  have h6 : ¬ p false 0 6 := fun t => c13464 h t _x2 _x10 _x1 _x32 _x15 _x37 _x29 _x7
  have h7 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h8 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h9 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h10 : ¬ p true 0 4 := fun t => c13466 h t _x3 _x42 h3 _x2 h7 h0 _x32 _x15 h2 _x37 _x29 h1
  have h11 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h10)
  have h12 : ¬ p false 1 6 := fun t => c218 h h11 _x2 _x15 t h9 h8
  have h13 : p false 0 5 := Classical.byContradiction (fun t => c13473 h t _x3 _x42 _x19 _x2 _x10 _x1 _x32 _x15 _x37 _x29 _x7)
  have h14 : ¬ p false 5 6 := fun t => c684 h h13 _x3 h8 h5 _x15 t
  have h15 : ¬ p false 2 5 := fun t => c13474 h t h13 h11 _x3 h5 h6 _x10 _x1 _x15 h8 h9 _x7
  have h16 : p true 2 5 := Classical.byContradiction (fun t => c14 h h15 t)
  have h17 : ¬ p true 4 6 := fun t => c387 h h2 h0 h1 h16 h3 t
  have h18 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h17)
  have h19 : ¬ p false 1 4 := fun t => c224 h _x3 _x2 _x15 h18 t h9
  exact c12741 h h14 _x15 _x19 _x1 h12 h19 h15 _x2 h8 h18 _x7
theorem c13476 (_x25 : p true 0 4) (_x5 : ¬ p false 0 5) (_x3 : ¬ p false 0 3) (_x42 : p true 5 6) (_x19 : ¬ p false 4 5) (_x6 : ¬ p false 0 6) (_x2 : p false 0 2) (_x10 : ¬ p false 1 5) (_x1 : ¬ p false 0 1) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h3 : ¬ p true 2 4 := fun t => c383 h _x27 h1 _x28 t h2 _x42
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h3)
  have h5 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h7 : ¬ p true 2 5 := fun t => c485 h _x27 _x25 h2 t _x28 _x32
  have h8 : ¬ p true 2 6 := fun t => c393 h _x25 h1 _x28 t _x42 h2
  have h9 : ¬ p true 0 2 := fun t => c441 h _x25 t _x28 _x32 _x42 h2
  have h10 : ¬ p true 3 6 := fun t => c581 h _x25 h0 t _x32 h5 h2
  have h11 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h7)
  have h12 : ¬ p true 4 6 := fun t => c12194 h _x32 h9 _x29 h7 h3 h2 _x37 h8 _x25 h5 h1 t
  have h13 : p true 3 5 := Classical.byContradiction (fun t => c1442 h h9 h3 h7 h8 _x29 _x37 t h10)
  have h14 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h10)
  have h15 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h12)
  have h16 : ¬ p true 1 4 := fun t => c577 h _x25 h0 h13 _x42 _x32 t
  have h17 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h16)
  have h18 : ¬ p false 0 4 := fun t => c222 h t _x2 _x15 h14 h6 h17
  have h19 : ¬ p false 5 6 := fun t => c824 h h17 h6 h14 t h11 h4
  have h20 : ¬ p false 3 5 := fun t => c13397 h t h17 _x6 _x3 h4 h15 h11 _x15 h14 h18 _x5
  exact c1068 h _x1 _x3 h18 _x6 _x10 h20 _x19 h19
theorem c13477 (_x9 : ¬ p false 1 4) (_x14 : p false 2 5) (_x21 : ¬ p false 5 6) (_x11 : ¬ p false 1 6) (_x4 : p false 0 4) (_x5 : ¬ p false 0 5) (_x24 : p true 0 3) (_x42 : p true 5 6) (_x19 : ¬ p false 4 5) (_x2 : p false 0 2) (_x1 : ¬ p false 0 1) (_x32 : p true 1 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h4 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h5 : ¬ p true 2 4 := fun t => c383 h h3 h1 h2 t h4 _x42
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h7 : p false 3 5 := Classical.byContradiction (fun t => c1323 h _x1 _x7 _x9 _x11 _x5 t _x19 _x21)
  have h8 : ¬ p true 0 2 := fun t => c431 h h3 t h2 h6 h4 _x42
  have h9 : ¬ p true 2 6 := fun t => c499 h h3 h0 h4 h6 h2 t
  have h10 : ¬ p true 3 6 := fun t => c579 h h0 _x24 t _x32 h6 h4
  have h11 : ¬ p true 3 5 := fun t => c575 h h3 _x24 t h4 h6 _x32
  have h12 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h10)
  have h13 : p true 2 5 := Classical.byContradiction (fun t => c1442 h h8 h5 t h9 _x29 _x37 h11 h10)
  have h14 : ¬ p false 4 6 := fun t => c648 h _x4 _x2 _x14 h7 h12 t
  have h15 : ¬ p true 4 6 := fun t => c387 h h3 h1 h2 h13 h4 t
  exact c20 h h14 h15
theorem c13478 (_x14 : p false 2 5) (_x21 : ¬ p false 5 6) (_x25 : ¬ p true 0 4) (_x5 : ¬ p false 0 5) (_x24 : p true 0 3) (_x42 : p true 5 6) (_x19 : ¬ p false 4 5) (_x2 : p false 0 2) (_x31 : p true 1 5) (_x1 : ¬ p false 0 1) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h3 : ¬ p false 1 6 := fun t => c218 h h2 _x2 _x15 t h0 h1
  have h4 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h5 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h8 : p false 1 4 := Classical.byContradiction (fun t => c13477 h t _x14 _x21 h3 h2 _x5 _x24 _x42 _x19 _x2 _x1 _x32 _x37 _x29 _x7)
  have h9 : ¬ p false 3 6 := fun t => c222 h h2 _x2 _x15 t h0 h8
  have h10 : ¬ p false 3 5 := fun t => c102 h h2 _x2 _x14 t h0 h8
  have h11 : p true 3 6 := Classical.byContradiction (fun t => c18 h h9 t)
  have h12 : p true 3 5 := Classical.byContradiction (fun t => c17 h h10 t)
  have h13 : ¬ p true 2 5 := fun t => c269 h _x24 h6 h7 t _x42 h11
  have h14 : ¬ p true 0 2 := fun t => c317 h _x24 t h7 _x31 _x42 h11
  have h15 : ¬ p true 1 4 := fun t => c579 h h4 _x24 h11 _x32 t h5
  have h16 : ¬ p true 4 6 := fun t => c533 h _x24 h6 _x31 h5 t h11
  exact c10171 h h7 h15 h13 _x37 h14 h12 _x25 _x42 h6 h11 h16 h4
theorem c13479 (_x21 : ¬ p false 5 6) (_x25 : ¬ p true 0 4) (_x5 : ¬ p false 0 5) (_x24 : p true 0 3) (_x42 : p true 5 6) (_x19 : ¬ p false 4 5) (_x2 : p false 0 2) (_x31 : p true 1 5) (_x1 : ¬ p false 0 1) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h3 : ¬ p false 1 6 := fun t => c218 h h2 _x2 _x15 t h0 h1
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h6 : ¬ p false 2 5 := fun t => c13478 h t _x21 _x25 _x5 _x24 _x42 _x19 _x2 _x31 _x1 _x32 _x15 _x37 _x29 _x7
  have h7 : p true 2 5 := Classical.byContradiction (fun t => c14 h h6 t)
  have h8 : p false 1 4 := Classical.byContradiction (fun t => c1324 h _x1 _x7 t h3 _x5 h6 _x19 _x21)
  have h9 : ¬ p true 3 6 := fun t => c269 h _x24 h4 h5 h7 _x42 t
  have h10 : ¬ p false 3 6 := fun t => c222 h h2 _x2 _x15 t h0 h8
  exact c18 h h10 h9
theorem c13480 (_x5 : ¬ p false 0 5) (_x42 : p true 5 6) (_x19 : ¬ p false 4 5) (_x2 : p false 0 2) (_x10 : ¬ p false 1 5) (_x1 : ¬ p false 0 1) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h3 : ¬ p false 0 3 := fun t => c13475 h t _x42 _x19 _x2 _x10 _x1 _x32 _x15 _x37 _x29 _x7
  have h4 : p true 0 3 := Classical.byContradiction (fun t => c3 h h3 t)
  have h5 : ¬ p true 2 3 := fun t => c355 h h2 h4 t h0 h1 _x42
  have h6 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h7 : ¬ p false 0 6 := fun t => c13464 h t _x2 _x10 _x1 _x32 _x15 _x37 _x29 _x7
  have h8 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h9 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h10 : ¬ p true 0 4 := fun t => c13476 h t _x5 h3 _x42 _x19 h7 _x2 _x10 _x1 _x32 _x15 h2 _x37 _x29 h0
  have h11 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h10)
  have h12 : p false 5 6 := Classical.byContradiction (fun t => c13479 h t h10 _x5 h4 _x42 _x19 _x2 h1 _x1 _x32 _x15 _x37 _x29 _x7)
  have h13 : ¬ p false 3 5 := fun t => c666 h h11 _x2 _x15 h12 t h9
  have h14 : p true 3 5 := Classical.byContradiction (fun t => c17 h h13 t)
  have h15 : ¬ p true 2 5 := fun t => c365 h h2 h4 h14 t h0 _x32
  have h16 : ¬ p true 0 2 := fun t => c321 h h4 t h0 _x32 _x42 h14
  have h17 : ¬ p true 2 6 := fun t => c273 h h4 h8 h0 t _x42 h14
  have h18 : ¬ p true 1 4 := fun t => c575 h h2 h4 h14 h6 t _x32
  have h19 : ¬ p true 4 6 := fun t => c545 h h4 h8 _x32 t h6 h14
  exact c1495 h h16 h5 h15 h17 h10 h18 _x37 h19
theorem c13481 (_x25 : p true 0 4) (_x5 : p false 0 5) (_x3 : ¬ p false 0 3) (_x42 : p true 5 6) (_x19 : ¬ p false 4 5) (_x6 : ¬ p false 0 6) (_x2 : p false 0 2) (_x10 : ¬ p false 1 5) (_x1 : ¬ p false 0 1) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h3 : ¬ p true 2 4 := fun t => c383 h _x27 h1 _x28 t h2 _x42
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h3)
  have h5 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h6 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h7 : ¬ p true 2 5 := fun t => c485 h _x27 _x25 h2 t _x28 _x32
  have h8 : ¬ p true 2 6 := fun t => c393 h _x25 h1 _x28 t _x42 h2
  have h9 : ¬ p true 0 2 := fun t => c441 h _x25 t _x28 _x32 _x42 h2
  have h10 : ¬ p true 3 6 := fun t => c581 h _x25 h0 t _x32 h5 h2
  have h11 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h7)
  have h12 : ¬ p true 4 6 := fun t => c12194 h _x32 h9 _x29 h7 h3 h2 _x37 h8 _x25 h5 h1 t
  have h13 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h10)
  have h14 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h12)
  have h15 : ¬ p false 0 4 := fun t => c720 h _x5 t h6 h13 _x15 h11
  have h16 : ¬ p false 3 5 := fun t => c642 h _x5 _x2 h4 h14 h13 t
  have h17 : ¬ p false 5 6 := fun t => c636 h _x5 _x2 h4 h6 h13 t
  exact c1068 h _x1 _x3 h15 _x6 _x10 h16 _x19 h17
theorem c13482 (_x14 : p false 2 5) (_x4 : p false 0 4) (_x5 : p false 0 5) (_x12 : p false 2 3) (_x24 : p true 0 3) (_x42 : p true 5 6) (_x40 : p true 4 5) (_x22 : p true 0 1) (_x15 : p false 2 6) (_x16 : p false 3 4) (_x8 : p false 1 3) : False := by
  have h0 : ¬ p false 3 6 := fun t => c720 h _x5 _x4 _x16 t _x15 _x14
  have h1 : ¬ p false 1 4 := fun t => c132 h _x5 _x4 t _x8 _x12 _x14
  have h2 : p true 3 6 := Classical.byContradiction (fun t => c18 h h0 t)
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c9 h h1 t)
  exact c521 h _x24 _x22 h3 _x40 _x42 h2
theorem c13483 (_x42 : p true 5 6) (_x19 : ¬ p false 4 5) (_x2 : p false 0 2) (_x10 : ¬ p false 1 5) (_x1 : ¬ p false 0 1) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h1 : ¬ p false 0 6 := fun t => c13464 h t _x2 _x10 _x1 _x32 _x15 _x37 _x29 _x7
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h5 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h8 : ¬ p false 0 3 := fun t => c13475 h t _x42 _x19 _x2 _x10 _x1 _x32 _x15 _x37 _x29 _x7
  have h9 : p true 0 3 := Classical.byContradiction (fun t => c3 h h8 t)
  have h10 : ¬ p true 2 3 := fun t => c355 h h4 h9 t h7 h2 _x42
  have h11 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h10)
  have h12 : p false 0 5 := Classical.byContradiction (fun t => c13480 h t _x42 _x19 _x2 _x10 _x1 _x32 _x15 _x37 _x29 _x7)
  have h13 : ¬ p true 0 4 := fun t => c13481 h t h12 h8 _x42 _x19 h1 _x2 _x10 _x1 _x32 _x15 h4 _x37 _x29 h7
  have h14 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h13)
  have h15 : ¬ p false 2 5 := fun t => c13482 h t h14 h12 h11 h9 _x42 h0 h3 _x15 h5 h6
  have h16 : p true 2 5 := Classical.byContradiction (fun t => c14 h h15 t)
  have h17 : ¬ p true 4 6 := fun t => c387 h h4 h3 h7 h16 h0 t
  have h18 : ¬ p true 3 5 := fun t => c365 h h4 h9 t h16 h7 _x32
  have h19 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h17)
  have h20 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h18)
  exact c726 h h12 h14 h19 _x15 h11 h20
theorem c13484 (_x25 : p true 0 4) (_x26 : p true 0 5) (_x3 : p false 0 3) (_x21 : p false 5 6) (_x40 : p true 4 5) (_x2 : p false 0 2) (_x31 : p true 1 5) (_x22 : p true 0 1) (_x32 : p true 1 6) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 2 4 := fun t => c501 h _x27 _x26 _x40 t _x28 _x32
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h2 : ¬ p true 2 5 := fun t => c485 h _x27 _x25 _x40 t _x28 _x32
  have h3 : ¬ p true 2 6 := fun t => c483 h _x27 _x25 _x40 _x31 _x28 t
  have h4 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h2)
  have h5 : ¬ p false 4 6 := fun t => c656 h _x3 _x2 h4 _x21 t h1
  have h6 : p true 4 6 := Classical.byContradiction (fun t => c20 h h5 t)
  have h7 : p true 0 2 := Classical.byContradiction (fun t => c12194 h _x32 t _x29 h2 h0 _x40 _x37 h3 _x25 _x31 _x22 h6)
  exact c439 h _x26 h7 _x28 _x32 h6 _x40
theorem c13485 (_x5 : ¬ p false 0 5) (_x3 : p false 0 3) (_x19 : ¬ p false 4 5) (_x2 : p false 0 2) (_x10 : ¬ p false 1 5) (_x1 : ¬ p false 0 1) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p true 5 6 := fun t => c13483 h t _x19 _x2 _x10 _x1 _x32 _x15 _x37 _x29 _x7
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h0)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h3 : ¬ p false 0 6 := fun t => c13464 h t _x2 _x10 _x1 _x32 _x15 _x37 _x29 _x7
  have h4 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h6 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h7 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h9 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h10 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h11 : ¬ p true 2 4 := fun t => c501 h h6 h10 h2 t h9 _x32
  have h12 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h11)
  have h13 : ¬ p true 0 4 := fun t => c13484 h t h10 _x3 h1 h2 _x2 h4 h5 _x32 h6 _x37 _x29 h9
  have h14 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h13)
  have h15 : ¬ p false 1 6 := fun t => c218 h h14 _x2 _x15 t h8 h7
  have h16 : ¬ p false 3 5 := fun t => c666 h h14 _x2 _x15 h1 t h7
  have h17 : ¬ p false 2 5 := fun t => c13472 h t h16 h1 _x5 h15 h14 _x3 h12 _x19 h3 _x2 _x10 h7
  have h18 : p false 1 4 := Classical.byContradiction (fun t => c1326 h _x1 _x7 t h15 _x5 h17 h16 _x19)
  have h19 : ¬ p false 3 6 := fun t => c6479 h _x7 h15 _x5 h17 _x1 h14 _x15 t _x19 _x2 h16
  have h20 : p false 4 6 := Classical.byContradiction (fun t => c1869 h _x5 h17 h16 _x19 h3 h15 h19 t)
  exact c224 h _x3 _x2 _x15 h20 h18 h8
theorem c13486 (_x3 : p false 0 3) (_x19 : ¬ p false 4 5) (_x2 : p false 0 2) (_x10 : ¬ p false 1 5) (_x1 : ¬ p false 0 1) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p true 5 6 := fun t => c13483 h t _x19 _x2 _x10 _x1 _x32 _x15 _x37 _x29 _x7
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h0)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h3 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h5 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h6 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h8 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c13485 h t _x3 _x19 _x2 _x10 _x1 _x32 _x15 _x37 _x29 _x7)
  have h10 : ¬ p false 2 4 := fun t => c684 h h9 _x3 h6 t _x15 h1
  have h11 : p true 2 4 := Classical.byContradiction (fun t => c13 h h10 t)
  have h12 : ¬ p true 0 4 := fun t => c13449 h t h10 h9 _x3 _x19 _x2 _x10 _x1 _x32 _x15 h5 h6 h7 _x7
  have h13 : ¬ p true 2 6 := fun t => c411 h h5 h4 h3 h2 h11 t
  have h14 : ¬ p true 0 5 := fun t => c501 h h5 t h2 h11 h8 _x32
  have h15 : ¬ p true 0 2 := fun t => c447 h h5 t h11 h2 h3 _x32
  have h16 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h12)
  have h17 : ¬ p false 2 3 := fun t => c716 h h9 h16 h6 t _x15 h1
  have h18 : ¬ p false 3 5 := fun t => c666 h h16 _x2 _x15 h1 t h6
  have h19 : p true 2 3 := Classical.byContradiction (fun t => c12 h h17 t)
  have h20 : p true 3 5 := Classical.byContradiction (fun t => c17 h h18 t)
  have h21 : ¬ p true 0 3 := fun t => c67 h t h4 h3 h2 h11 h19
  have h22 : ¬ p true 3 6 := fun t => c859 h _x32 h3 h2 h11 h19 t
  have h23 : ¬ p true 4 6 := fun t => c747 h _x32 h8 h19 h20 h2 t
  exact c1137 h h15 h21 h12 h14 h13 h22 h23 h0
theorem c13487 (_x25 : p true 0 4) (_x5 : ¬ p false 0 5) (_x3 : ¬ p false 0 3) (_x21 : p false 5 6) (_x40 : p true 4 5) (_x6 : ¬ p false 0 6) (_x2 : p false 0 2) (_x10 : ¬ p false 1 5) (_x32 : p true 1 6) (_x27 : p true 0 6) (_x16 : p false 3 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h2 : ¬ p true 2 4 := fun t => c501 h _x27 h1 _x40 t h0 _x32
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h2)
  have h4 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h5 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h6 : ¬ p true 2 5 := fun t => c485 h _x27 _x25 _x40 t h0 _x32
  have h7 : ¬ p true 3 6 := fun t => c581 h _x25 h4 t _x32 h5 _x40
  have h8 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h6)
  have h9 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h7)
  have h10 : ¬ p false 1 6 := fun t => c802 h t _x8 _x16 h3 h8 _x21
  have h11 : ¬ p false 0 4 := fun t => c654 h t _x2 h8 _x21 h9 _x16
  have h12 : ¬ p false 1 4 := fun t => c824 h t _x8 h9 _x21 h8 h3
  exact c863 h _x3 h11 _x5 _x6 _x7 h12 _x10 h10
theorem c13488 (_x5 : ¬ p false 0 5) (_x3 : ¬ p false 0 3) (_x21 : p false 5 6) (_x40 : p true 4 5) (_x6 : ¬ p false 0 6) (_x2 : p false 0 2) (_x10 : ¬ p false 1 5) (_x22 : p true 0 1) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x27 : p true 0 6) (_x16 : p false 3 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h3 : ¬ p true 0 4 := fun t => c13487 h t _x5 _x3 _x21 _x40 _x6 _x2 _x10 _x32 _x27 _x16 _x8 _x7
  have h4 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h3)
  have h5 : ¬ p false 3 5 := fun t => c666 h h4 _x2 _x15 _x21 t _x16
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h h5 t)
  have h7 : ¬ p true 2 3 := fun t => c381 h _x27 h2 h6 t h1 _x32
  have h8 : ¬ p true 2 5 := fun t => c365 h _x27 h0 h6 t h1 _x32
  have h9 : ¬ p true 1 4 := fun t => c575 h _x27 h0 h6 _x40 t _x32
  have h10 : ¬ p true 4 6 := fun t => c545 h h0 _x22 _x32 t _x40 h6
  have h11 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h7)
  have h12 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h8)
  have h13 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h9)
  have h14 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h10)
  exact c796 h h13 _x8 h11 h12 _x21 h14
theorem c13489 (_x25 : p true 0 4) (_x5 : p false 0 5) (_x24 : p true 0 3) (_x21 : p false 5 6) (_x19 : ¬ p false 4 5) (_x2 : p false 0 2) (_x10 : ¬ p false 1 5) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x16 : p false 3 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : ¬ p true 2 3 := fun t => c117 h _x25 _x24 t h2 h1 h0
  have h4 : ¬ p true 3 6 := fun t => c581 h _x25 _x24 t _x32 h1 h0
  have h5 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h3)
  have h6 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h4)
  have h7 : ¬ p false 0 4 := fun t => c716 h _x5 t _x16 h5 _x15 _x21
  have h8 : ¬ p false 2 4 := fun t => c636 h _x5 _x2 t _x16 h6 _x21
  exact c6874 h h5 _x2 h7 _x7 _x8 h8 _x5 _x10 _x16 _x15 _x19 _x21
theorem c13490 (_x19 : ¬ p false 4 5) (_x2 : p false 0 2) (_x10 : ¬ p false 1 5) (_x1 : ¬ p false 0 1) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 0 6 := fun t => c13464 h t _x2 _x10 _x1 _x32 _x15 _x37 _x29 _x7
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h4 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h6 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h7 : ¬ p true 5 6 := fun t => c13483 h t _x19 _x2 _x10 _x1 _x32 _x15 _x37 _x29 _x7
  have h8 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h7)
  have h9 : ¬ p false 0 3 := fun t => c13486 h t _x19 _x2 _x10 _x1 _x32 _x15 _x37 _x29 _x7
  have h10 : p true 0 3 := Classical.byContradiction (fun t => c3 h h9 t)
  have h11 : p false 0 5 := Classical.byContradiction (fun t => c13488 h t h9 h8 h6 h0 _x2 _x10 h2 _x32 _x15 h3 h4 h5 _x7)
  have h12 : ¬ p true 0 4 := fun t => c13489 h t h11 h10 h8 _x19 _x2 _x10 _x32 _x15 h4 h5 _x7
  have h13 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h12)
  have h14 : ¬ p false 1 6 := fun t => c218 h h13 _x2 _x15 t h5 h4
  have h15 : ¬ p false 2 3 := fun t => c716 h h11 h13 h4 t _x15 h8
  have h16 : ¬ p false 3 5 := fun t => c666 h h13 _x2 _x15 h8 t h4
  have h17 : p true 2 3 := Classical.byContradiction (fun t => c12 h h15 t)
  have h18 : p false 3 6 := Classical.byContradiction (fun t => c1224 h _x1 _x7 _x10 h14 h9 h15 h16 t)
  have h19 : ¬ p true 2 4 := fun t => c67 h h10 h2 h1 h6 t h17
  have h20 : ¬ p false 2 4 := fun t => c636 h h11 _x2 t h4 h18 h8
  exact c13 h h20 h19
theorem c13491 (_x23 : ¬ p true 0 2) (_x36 : ¬ p true 2 6) (_x35 : ¬ p true 2 5) (_x30 : p true 1 4) (_x24 : ¬ p true 0 3) (_x34 : ¬ p true 2 4) (_x25 : p true 0 4) (_x26 : p true 0 5) (_x32 : p true 1 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) : False := by
  have h0 : p true 3 6 := Classical.byContradiction (fun t => c1445 h _x23 _x34 _x35 _x36 _x24 _x29 _x37 t)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c1446 h _x23 _x34 _x35 _x36 _x24 _x29 _x37 t)
  exact c593 h _x26 _x25 _x30 _x32 h0 h1
theorem c13492 (_x14 : p false 2 5) (_x24 : ¬ p true 0 3) (_x34 : ¬ p true 2 4) (_x25 : p true 0 4) (_x26 : p true 0 5) (_x3 : p false 0 3) (_x19 : p false 4 5) (_x2 : p false 0 2) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h1 : ¬ p false 5 6 := fun t => c668 h _x3 _x2 _x15 t _x19 h0
  have h2 : p true 5 6 := Classical.byContradiction (fun t => c21 h h1 t)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : ¬ p false 1 4 := fun t => c104 h _x3 _x2 _x14 _x19 t h3
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c9 h h4 t)
  have h6 : ¬ p true 2 5 := fun t => c467 h _x27 _x25 h5 _x28 t h2
  have h7 : ¬ p true 2 6 := fun t => c469 h _x26 _x25 h5 _x28 t h2
  have h8 : p true 0 2 := Classical.byContradiction (fun t => c13491 h t h7 h6 h5 _x24 _x34 _x25 _x26 _x32 _x37 _x29)
  have h9 : ¬ p true 4 6 := fun t => c433 h _x26 h8 _x28 h5 t h2
  have h10 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h9)
  have h11 : ¬ p false 3 6 := fun t => c652 h _x3 _x2 _x14 _x19 h10 t
  have h12 : ¬ p false 3 5 := fun t => c664 h _x3 _x2 _x15 h10 _x19 t
  have h13 : p true 3 6 := Classical.byContradiction (fun t => c18 h h11 t)
  have h14 : p true 3 5 := Classical.byContradiction (fun t => c17 h h12 t)
  exact c593 h _x26 _x25 h5 _x32 h13 h14
theorem c13493 (_x35 : p true 2 5) (_x25 : p true 0 4) (_x26 : p true 0 5) (_x42 : p true 5 6) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x27 : p true 0 6) (_x8 : p false 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 1 4 := fun t => c467 h _x27 _x25 t _x28 _x35 _x42
  have h1 : ¬ p true 4 6 := fun t => c487 h _x26 _x25 t _x32 _x28 _x35
  have h2 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h0)
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h1)
  exact c224 h _x3 _x2 _x15 h3 h2 _x8
theorem c13494 (_x25 : p true 0 4) (_x26 : p true 0 5) (_x3 : p false 0 3) (_x19 : p false 4 5) (_x2 : p false 0 2) (_x31 : p true 1 5) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h1 : ¬ p false 5 6 := fun t => c668 h _x3 _x2 _x15 t _x19 h0
  have h2 : p true 5 6 := Classical.byContradiction (fun t => c21 h h1 t)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : ¬ p true 2 4 := fun t => c475 h _x27 _x25 t _x28 _x31 h2
  have h5 : ¬ p true 2 5 := fun t => c13493 h t _x25 _x26 h2 _x3 _x2 _x32 _x15 _x27 h3 _x28
  have h6 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h5)
  have h7 : ¬ p false 1 4 := fun t => c104 h _x3 _x2 h6 _x19 t h3
  have h8 : p true 0 3 := Classical.byContradiction (fun t => c13492 h h6 t h4 _x25 _x26 _x3 _x19 _x2 _x32 _x15 _x27 _x37 _x29 _x28)
  have h9 : p true 1 4 := Classical.byContradiction (fun t => c9 h h7 t)
  have h10 : ¬ p true 2 6 := fun t => c469 h _x26 _x25 h9 _x28 t h2
  have h11 : ¬ p true 3 5 := fun t => c577 h _x25 h8 t h2 _x32 h9
  have h12 : ¬ p true 3 6 := fun t => c585 h _x25 h8 t h2 _x31 h9
  have h13 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h11)
  have h14 : p true 0 2 := Classical.byContradiction (fun t => c1442 h t h4 h5 h10 _x29 _x37 h11 h12)
  have h15 : ¬ p false 4 6 := fun t => c664 h _x3 _x2 _x15 t _x19 h13
  have h16 : ¬ p true 4 6 := fun t => c433 h _x26 h14 _x28 h9 t h2
  exact c20 h h15 h16
theorem c13495 (_x14 : p false 2 5) (_x25 : ¬ p true 0 4) (_x26 : p true 0 5) (_x3 : p false 0 3) (_x19 : p false 4 5) (_x6 : ¬ p false 0 6) (_x2 : p false 0 2) (_x10 : ¬ p false 1 5) (_x1 : ¬ p false 0 1) (_x15 : p false 2 6) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h2 : ¬ p false 5 6 := fun t => c668 h _x3 _x2 _x15 t _x19 h1
  have h3 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h6 : ¬ p false 1 4 := fun t => c104 h _x3 _x2 _x14 _x19 t _x8
  have h7 : ¬ p false 3 6 := fun t => c700 h h0 _x3 t _x15 _x14 _x19
  have h8 : p true 1 4 := Classical.byContradiction (fun t => c9 h h6 t)
  have h9 : p true 3 6 := Classical.byContradiction (fun t => c18 h h7 t)
  have h10 : p false 4 6 := Classical.byContradiction (fun t => c1373 h _x1 _x7 h6 _x10 _x6 h7 t h2)
  have h11 : ¬ p true 2 3 := fun t => c371 h _x27 _x26 h3 h5 t h9
  have h12 : ¬ p false 3 5 := fun t => c664 h _x3 _x2 _x15 h10 _x19 t
  have h13 : p true 3 5 := Classical.byContradiction (fun t => c17 h h12 t)
  have h14 : ¬ p true 4 5 := fun t => c519 h _x27 h4 h8 t h13 h9
  have h15 : ¬ p true 4 6 := fun t => c523 h _x26 h4 h8 t h9 h13
  have h16 : ¬ p true 0 2 := fun t => c315 h _x27 t h5 h3 h13 h9
  have h17 : ¬ p true 2 5 := fun t => c267 h _x27 h4 h5 t h13 h9
  have h18 : ¬ p true 2 6 := fun t => c271 h _x26 h4 h5 t h9 h13
  exact c1493 h h16 h11 h17 h18 _x25 _x37 h14 h15
theorem c13496 (_x20 : p false 4 6) (_x14 : ¬ p false 2 5) (_x11 : ¬ p false 1 6) (_x5 : ¬ p false 0 5) (_x21 : ¬ p false 5 6) (_x3 : p false 0 3) (_x19 : p false 4 5) (_x2 : p false 0 2) (_x1 : ¬ p false 0 1) (_x15 : p false 2 6) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 1 4 := fun t => c224 h _x3 _x2 _x15 _x20 t _x8
  have h1 : ¬ p false 3 5 := fun t => c664 h _x3 _x2 _x15 _x20 _x19 t
  exact c1325 h _x1 _x7 h0 _x11 _x5 _x14 h1 _x21
theorem c13497 (_x5 : ¬ p false 0 5) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x10 : ¬ p false 1 5) (_x1 : ¬ p false 0 1) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c13490 h t _x2 _x10 _x1 _x32 _x15 _x37 _x29 _x7)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h2 : ¬ p false 5 6 := fun t => c668 h _x3 _x2 _x15 t h0 h1
  have h3 : p true 5 6 := Classical.byContradiction (fun t => c21 h h2 t)
  have h4 : ¬ p false 0 6 := fun t => c13464 h t _x2 _x10 _x1 _x32 _x15 _x37 _x29 _x7
  have h5 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h7 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h9 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h10 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h11 : ¬ p true 0 4 := fun t => c13494 h t h10 _x3 h0 _x2 h5 _x32 _x15 h7 _x37 _x29 h9
  have h12 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h11)
  have h13 : ¬ p false 1 6 := fun t => c218 h h12 _x2 _x15 t h8 h1
  have h14 : ¬ p false 2 5 := fun t => c13495 h t h11 h10 _x3 h0 h4 _x2 _x10 _x1 _x15 h7 _x37 h8 _x7
  have h15 : p true 2 5 := Classical.byContradiction (fun t => c14 h h14 t)
  have h16 : ¬ p false 4 6 := fun t => c13496 h t h14 h13 _x5 h2 _x3 h0 _x2 _x1 _x15 h8 _x7
  have h17 : p true 4 6 := Classical.byContradiction (fun t => c20 h h16 t)
  have h18 : ¬ p true 4 5 := fun t => c387 h h7 h6 h9 h15 t h17
  have h19 : ¬ p true 2 4 := fun t => c385 h h10 h6 h9 t h17 h3
  have h20 : ¬ p true 1 4 := fun t => c495 h h7 h10 h15 h9 t h17
  have h21 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h20)
  have h22 : ¬ p false 3 6 := fun t => c222 h h12 _x2 _x15 t h8 h21
  have h23 : p true 3 6 := Classical.byContradiction (fun t => c18 h h22 t)
  have h24 : ¬ p true 2 3 := fun t => c371 h h7 h10 h5 h9 t h23
  have h25 : ¬ p true 3 5 := fun t => c267 h h7 h6 h9 h15 t h23
  have h26 : p true 0 3 := Classical.byContradiction (fun t => c1661 h t _x29 h24 h25 h11 h20 h19 h18)
  exact c269 h h26 h6 h9 h15 h3 h23
theorem c13498 (_x14 : p false 2 5) (_x5 : p false 0 5) (_x3 : p false 0 3) (_x19 : p false 4 5) (_x6 : ¬ p false 0 6) (_x2 : p false 0 2) (_x10 : ¬ p false 1 5) (_x1 : ¬ p false 0 1) (_x15 : p false 2 6) (_x16 : p false 3 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 3 6 := fun t => c658 h _x5 _x2 _x15 t _x16 _x19
  have h1 : ¬ p false 5 6 := fun t => c668 h _x3 _x2 _x15 t _x19 _x16
  have h2 : ¬ p false 1 4 := fun t => c104 h _x3 _x2 _x14 _x19 t _x8
  have h3 : ¬ p false 4 6 := fun t => c688 h _x5 _x3 _x16 t _x15 _x14
  exact c1373 h _x1 _x7 h2 _x10 _x6 h0 h3 h1
theorem c13500 (_x3 : p false 0 3) (_x2 : p false 0 2) (_x10 : ¬ p false 1 5) (_x1 : ¬ p false 0 1) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c13490 h t _x2 _x10 _x1 _x32 _x15 _x37 _x29 _x7)
  have h1 : ¬ p false 0 6 := fun t => c13464 h t _x2 _x10 _x1 _x32 _x15 _x37 _x29 _x7
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h5 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h7 : ¬ p false 5 6 := fun t => c668 h _x3 _x2 _x15 t h0 h5
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c13497 h t _x3 _x2 _x10 _x1 _x32 _x15 _x37 _x29 _x7)
  have h9 : ¬ p false 3 6 := fun t => c658 h h8 _x2 _x15 t h5 h0
  have h10 : p true 3 6 := Classical.byContradiction (fun t => c18 h h9 t)
  have h11 : ¬ p false 2 5 := fun t => c13498 h t h8 _x3 h0 h1 _x2 _x10 _x1 _x15 h5 h6 _x7
  have h12 : p true 2 5 := Classical.byContradiction (fun t => c14 h h11 t)
  have h13 : ¬ p true 2 3 := fun t => c287 h h4 h3 h2 h12 t h10
  have h14 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h13)
  have h15 : ¬ p false 4 6 := fun t => c678 h h8 _x3 h14 _x15 t h0
  have h16 : ¬ p false 1 4 := fun t => c82 h h8 _x2 h14 h6 t h0
  exact c1373 h _x1 _x7 h16 _x10 h1 h9 h15 h7
theorem c13501 (_x9 : ¬ p false 1 4) (_x11 : ¬ p false 1 6) (_x42 : p true 5 6) (_x25 : p true 0 4) (_x5 : ¬ p false 0 5) (_x3 : ¬ p false 0 3) (_x19 : p false 4 5) (_x6 : ¬ p false 0 6) (_x2 : p false 0 2) (_x10 : ¬ p false 1 5) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h3 : p false 0 4 := Classical.byContradiction (fun t => c863 h _x3 t _x5 _x6 _x7 _x9 _x10 _x11)
  have h4 : ¬ p true 3 5 := fun t => c577 h _x25 h0 t _x42 _x32 h2
  have h5 : ¬ p true 3 6 := fun t => c585 h _x25 h0 t _x42 h1 h2
  have h6 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h4)
  have h7 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h5)
  exact c660 h h3 _x2 _x15 h7 h6 _x19
theorem c13502 (_x14 : p false 2 5) (_x33 : ¬ p true 2 3) (_x21 : ¬ p false 5 6) (_x25 : p true 0 4) (_x5 : ¬ p false 0 5) (_x3 : ¬ p false 0 3) (_x19 : p false 4 5) (_x6 : ¬ p false 0 6) (_x2 : p false 0 2) (_x10 : ¬ p false 1 5) (_x1 : ¬ p false 0 1) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x37 : ¬ p true 3 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h2 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h3 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h5 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h7 : ¬ p false 1 6 := fun t => c806 h t _x8 h5 _x19 _x14 _x15
  have h8 : p false 1 4 := Classical.byContradiction (fun t => c13501 h t h7 h0 _x25 _x5 _x3 _x19 _x6 _x2 _x10 _x32 _x15 _x7)
  have h9 : ¬ p false 3 6 := fun t => c820 h h8 _x8 t _x15 _x14 _x19
  have h10 : p true 3 6 := Classical.byContradiction (fun t => c18 h h9 t)
  have h11 : ¬ p true 4 5 := fun t => c581 h _x25 h2 h10 _x32 h3 t
  have h12 : ¬ p true 2 5 := fun t => c269 h h2 h4 h6 t h0 h10
  have h13 : ¬ p true 0 2 := fun t => c317 h h2 t h6 h3 h0 h10
  have h14 : ¬ p true 1 4 := fun t => c585 h _x25 h2 h10 h0 h3 t
  have h15 : ¬ p true 2 6 := fun t => c369 h h1 h2 h10 t h6 h3
  have h16 : p true 4 6 := Classical.byContradiction (fun t => c1492 h h13 _x33 h12 h15 h14 _x37 h11 t)
  have h17 : ¬ p true 3 5 := fun t => c573 h _x25 h2 t h3 _x32 h16
  have h18 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h17)
  have h19 : ¬ p false 0 4 := fun t => c102 h t _x2 _x14 h18 _x8 h8
  have h20 : ¬ p false 4 6 := fun t => c812 h h8 _x8 h18 _x14 _x15 t
  exact c1118 h _x1 _x3 h19 _x5 h7 h9 h20 _x21
theorem c13503 (_x21 : ¬ p false 5 6) (_x25 : p true 0 4) (_x5 : ¬ p false 0 5) (_x2 : p false 0 2) (_x10 : ¬ p false 1 5) (_x1 : ¬ p false 0 1) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 0 3 := fun t => c13500 h t _x2 _x10 _x1 _x32 _x15 _x37 _x29 _x7
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c3 h h0 t)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c13490 h t _x2 _x10 _x1 _x32 _x15 _x37 _x29 _x7)
  have h3 : ¬ p false 0 6 := fun t => c13464 h t _x2 _x10 _x1 _x32 _x15 _x37 _x29 _x7
  have h4 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h6 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h8 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h9 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h10 : ¬ p true 2 3 := fun t => c355 h h6 h1 t h8 h4 h9
  have h11 : ¬ p true 2 4 := fun t => c475 h h6 _x25 t h8 h4 h9
  have h12 : ¬ p false 2 5 := fun t => c13502 h t h10 _x21 _x25 _x5 h0 h2 h3 _x2 _x10 _x1 _x32 _x15 _x37 h7 _x7
  have h13 : p true 2 5 := Classical.byContradiction (fun t => c14 h h12 t)
  have h14 : ¬ p true 4 5 := fun t => c485 h h6 _x25 t h13 h8 _x32
  have h15 : ¬ p true 1 4 := fun t => c467 h h6 _x25 t h8 h13 h9
  have h16 : ¬ p true 4 6 := fun t => c389 h _x25 h5 h8 h13 h9 t
  have h17 : ¬ p true 3 6 := fun t => c269 h h1 h5 h8 h13 h9 t
  have h18 : ¬ p true 3 5 := fun t => c365 h h6 h1 t h13 h8 _x32
  exact c1637 h _x29 h10 h18 h17 h15 h11 h14 h16
theorem c13504 (_x14 : p false 2 5) (_x21 : p false 5 6) (_x25 : p true 0 4) (_x5 : ¬ p false 0 5) (_x3 : ¬ p false 0 3) (_x19 : p false 4 5) (_x6 : ¬ p false 0 6) (_x2 : p false 0 2) (_x10 : ¬ p false 1 5) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x27 : p true 0 6) (_x16 : p false 3 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : ¬ p false 1 6 := fun t => c806 h t _x8 _x16 _x19 _x14 _x15
  have h4 : ¬ p false 3 6 := fun t => c13324 h t _x21 _x16 _x19 _x14 _x15 _x2 _x7
  have h5 : p true 3 6 := Classical.byContradiction (fun t => c18 h h4 t)
  have h6 : ¬ p true 2 3 := fun t => c371 h _x27 h0 h1 h2 t h5
  have h7 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h6)
  have h8 : ¬ p false 1 4 := fun t => c800 h t _x8 h7 _x15 _x21 _x19
  have h9 : p true 1 4 := Classical.byContradiction (fun t => c9 h h8 t)
  have h10 : p false 0 4 := Classical.byContradiction (fun t => c863 h _x3 t _x5 _x6 _x7 h8 _x10 h3)
  have h11 : ¬ p true 3 5 := fun t => c593 h h0 _x25 h9 _x32 h5 t
  have h12 : ¬ p false 3 5 := fun t => c666 h h10 _x2 _x15 _x21 t _x16
  exact c17 h h12 h11
theorem c13505 (_x25 : p true 0 4) (_x5 : ¬ p false 0 5) (_x2 : p false 0 2) (_x10 : ¬ p false 1 5) (_x1 : ¬ p false 0 1) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h1 : ¬ p false 0 3 := fun t => c13500 h t _x2 _x10 _x1 _x32 _x15 _x37 _x29 _x7
  have h2 : p true 0 3 := Classical.byContradiction (fun t => c3 h h1 t)
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c13490 h t _x2 _x10 _x1 _x32 _x15 _x37 _x29 _x7)
  have h4 : ¬ p false 0 6 := fun t => c13464 h t _x2 _x10 _x1 _x32 _x15 _x37 _x29 _x7
  have h5 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h6 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h7 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h9 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h10 : p false 5 6 := Classical.byContradiction (fun t => c13503 h t _x25 _x5 _x2 _x10 _x1 _x32 _x15 _x37 _x29 _x7)
  have h11 : ¬ p false 2 5 := fun t => c13504 h t h10 _x25 _x5 h1 h3 h4 _x2 _x10 _x32 _x15 h6 h7 h8 _x7
  have h12 : p true 2 5 := Classical.byContradiction (fun t => c14 h h11 t)
  have h13 : ¬ p true 3 6 := fun t => c367 h h0 h2 t _x32 h9 h12
  have h14 : ¬ p true 2 3 := fun t => c359 h h6 h2 t h12 h5 _x32
  have h15 : ¬ p true 2 4 := fun t => c479 h h6 _x25 t h12 h5 _x32
  have h16 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h13)
  have h17 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h14)
  have h18 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h15)
  have h19 : ¬ p false 0 4 := fun t => c632 h t _x2 h17 h16 h10 h3
  have h20 : ¬ p false 1 4 := fun t => c800 h t h8 h17 _x15 h10 h3
  have h21 : ¬ p false 1 6 := fun t => c790 h t h8 h17 h18 h3 h10
  exact c863 h h1 h19 _x5 h4 _x7 h20 _x10 h21
theorem c13506 (_x38 : p true 3 5) (_x30 : p true 1 4) (_x42 : p true 5 6) (_x25 : ¬ p true 0 4) (_x24 : p true 0 3) (_x31 : p true 1 5) (_x22 : p true 0 1) (_x32 : p true 1 6) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 2 5 := fun t => c365 h _x27 _x24 _x38 t _x28 _x32
  have h1 : ¬ p true 0 2 := fun t => c321 h _x24 t _x28 _x32 _x42 _x38
  have h2 : ¬ p true 2 6 := fun t => c273 h _x24 _x22 _x28 t _x42 _x38
  have h3 : ¬ p true 4 5 := fun t => c575 h _x27 _x24 _x38 t _x30 _x32
  have h4 : ¬ p true 4 6 := fun t => c525 h _x24 _x22 _x30 t _x42 _x38
  exact c6686 h h0 h2 _x37 _x25 h3 h4 _x31 _x24 _x42 h1 _x27
theorem c13507 (_x30 : p true 1 4) (_x42 : p true 5 6) (_x25 : ¬ p true 0 4) (_x26 : p true 0 5) (_x24 : p true 0 3) (_x19 : p false 4 5) (_x2 : p false 0 2) (_x31 : p true 1 5) (_x22 : p true 0 1) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x28 : p true 1 2) : False := by
  have h0 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h1 : ¬ p true 3 5 := fun t => c13506 h t _x30 _x42 _x25 _x24 _x31 _x22 _x32 _x27 _x37 _x28
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h1)
  have h3 : ¬ p false 3 6 := fun t => c660 h h0 _x2 _x15 t h2 _x19
  have h4 : p true 3 6 := Classical.byContradiction (fun t => c18 h h3 t)
  have h5 : ¬ p true 2 5 := fun t => c367 h _x26 _x24 h4 _x32 _x28 t
  have h6 : ¬ p true 4 5 := fun t => c521 h _x24 _x22 _x30 t _x42 h4
  have h7 : ¬ p true 2 6 := fun t => c369 h _x26 _x24 h4 t _x28 _x31
  have h8 : ¬ p true 0 2 := fun t => c317 h _x24 t _x28 _x31 _x42 h4
  have h9 : ¬ p true 4 6 := fun t => c583 h _x26 _x24 h4 t _x30 _x31
  exact c6686 h h5 h7 _x37 _x25 h6 h9 _x31 _x24 _x42 h8 _x27
theorem c13508 (_x14 : p false 2 5) (_x30 : ¬ p true 1 4) (_x33 : ¬ p true 2 3) (_x42 : p true 5 6) (_x25 : ¬ p true 0 4) (_x26 : p true 0 5) (_x24 : p true 0 3) (_x19 : p false 4 5) (_x2 : p false 0 2) (_x31 : p true 1 5) (_x22 : p true 0 1) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x37 : ¬ p true 3 4) (_x8 : p false 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h2 : ¬ p false 3 6 := fun t => c820 h h0 _x8 t _x15 _x14 _x19
  have h3 : ¬ p false 3 5 := fun t => c102 h h1 _x2 _x14 t _x8 h0
  have h4 : p true 3 6 := Classical.byContradiction (fun t => c18 h h2 t)
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17 h h3 t)
  have h6 : ¬ p true 2 5 := fun t => c367 h _x26 _x24 h4 _x32 _x28 t
  have h7 : ¬ p true 2 6 := fun t => c369 h _x26 _x24 h4 t _x28 _x31
  have h8 : ¬ p true 0 2 := fun t => c317 h _x24 t _x28 _x31 _x42 h4
  have h9 : p true 4 5 := Classical.byContradiction (fun t => c1496 h h8 _x33 h6 h7 _x25 _x30 _x37 t)
  have h10 : p true 4 6 := Classical.byContradiction (fun t => c10171 h _x28 _x30 h6 _x37 h8 h5 _x25 _x42 _x22 h4 t _x26)
  exact c533 h _x24 _x22 _x31 h9 h10 h4
theorem c13509 (_x42 : p true 5 6) (_x25 : ¬ p true 0 4) (_x26 : p true 0 5) (_x24 : p true 0 3) (_x19 : p false 4 5) (_x2 : p false 0 2) (_x31 : p true 1 5) (_x22 : p true 0 1) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x8 : p false 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h1 : ¬ p true 2 3 := fun t => c355 h _x27 _x24 t _x28 _x31 _x42
  have h2 : ¬ p true 1 4 := fun t => c13507 h t _x42 _x25 _x26 _x24 _x19 _x2 _x31 _x22 _x32 _x15 _x27 _x37 _x28
  have h3 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h2)
  have h4 : ¬ p false 2 5 := fun t => c13508 h t h2 h1 _x42 _x25 _x26 _x24 _x19 _x2 _x31 _x22 _x32 _x15 _x37 _x8 _x28
  have h5 : ¬ p false 3 6 := fun t => c222 h h0 _x2 _x15 t _x8 h3
  have h6 : p true 2 5 := Classical.byContradiction (fun t => c14 h h4 t)
  have h7 : p true 3 6 := Classical.byContradiction (fun t => c18 h h5 t)
  exact c367 h _x26 _x24 h7 _x32 _x28 h6
theorem c13510 (_x5 : ¬ p false 0 5) (_x2 : p false 0 2) (_x10 : ¬ p false 1 5) (_x1 : ¬ p false 0 1) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 0 3 := fun t => c13500 h t _x2 _x10 _x1 _x32 _x15 _x37 _x29 _x7
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c3 h h0 t)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c13490 h t _x2 _x10 _x1 _x32 _x15 _x37 _x29 _x7)
  have h3 : ¬ p false 0 6 := fun t => c13464 h t _x2 _x10 _x1 _x32 _x15 _x37 _x29 _x7
  have h4 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h6 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h7 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h9 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h10 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h11 : ¬ p true 0 4 := fun t => c13505 h t _x5 _x2 _x10 _x1 _x32 _x15 _x37 _x29 _x7
  have h12 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h11)
  have h13 : ¬ p true 5 6 := fun t => c13509 h t h11 h10 h1 h2 _x2 h4 h5 _x32 _x15 h6 _x37 h8 h9
  have h14 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h13)
  have h15 : ¬ p true 4 5 := fun t => c13488 h _x5 h0 h14 t h3 _x2 _x10 h5 _x32 _x15 h6 h7 h8 _x7
  have h16 : ¬ p false 3 5 := fun t => c666 h h12 _x2 _x15 h14 t h7
  have h17 : p true 3 5 := Classical.byContradiction (fun t => c17 h h16 t)
  have h18 : ¬ p true 2 3 := fun t => c381 h h6 h10 h17 t h9 _x32
  have h19 : ¬ p true 2 5 := fun t => c365 h h6 h1 h17 t h9 _x32
  have h20 : ¬ p true 2 6 := fun t => c363 h h6 h1 h17 h4 h9 t
  have h21 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h18)
  have h22 : ¬ p false 1 4 := fun t => c800 h t h8 h21 _x15 h14 h2
  have h23 : ¬ p false 3 6 := fun t => c632 h h12 _x2 h21 t h14 h2
  have h24 : p true 1 4 := Classical.byContradiction (fun t => c9 h h22 t)
  have h25 : p true 3 6 := Classical.byContradiction (fun t => c18 h h23 t)
  have h26 : ¬ p true 4 6 := fun t => c571 h h6 h1 h17 h4 h24 t
  have h27 : ¬ p true 0 2 := fun t => c315 h h6 t h9 h4 h17 h25
  exact c1493 h h27 h18 h19 h20 h11 _x37 h15 h26
theorem c13511 (_x42 : p true 5 6) (_x25 : p true 0 4) (_x39 : p true 3 6) (_x5 : p false 0 5) (_x24 : p true 0 3) (_x19 : p false 4 5) (_x2 : p false 0 2) (_x31 : p true 1 5) (_x27 : p true 0 6) (_x8 : p false 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 2 3 := fun t => c355 h _x27 _x24 t _x28 _x31 _x42
  have h1 : ¬ p true 1 4 := fun t => c585 h _x25 _x24 _x39 _x42 _x31 t
  have h2 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h0)
  have h3 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h1)
  exact c82 h _x5 _x2 h2 _x8 h3 _x19
theorem c13512 (_x30 : p true 1 4) (_x42 : ¬ p true 5 6) (_x34 : ¬ p true 2 4) (_x40 : ¬ p true 4 5) (_x25 : p true 0 4) (_x39 : p true 3 6) (_x5 : p false 0 5) (_x24 : p true 0 3) (_x2 : p false 0 2) (_x31 : p true 1 5) (_x27 : p true 0 6) (_x16 : p false 3 4) (_x28 : p true 1 2) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h1 : ¬ p true 2 3 := fun t => c251 h _x27 _x25 _x30 _x28 t _x39
  have h2 : ¬ p true 3 5 := fun t => c591 h _x27 _x25 _x30 _x31 t _x39
  have h3 : ¬ p true 2 6 := fun t => c249 h _x25 _x24 _x39 t _x28 _x30
  have h4 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h1)
  have h5 : ¬ p false 4 6 := fun t => c624 h _x5 _x2 h4 _x16 t h0
  have h6 : p true 4 6 := Classical.byContradiction (fun t => c20 h h5 t)
  have h7 : ¬ p true 0 5 := fun t => c583 h t _x24 _x39 h6 _x30 _x31
  have h8 : ¬ p true 0 2 := fun t => c197 h _x24 t _x28 _x30 h6 _x39
  exact c1543 h h8 h1 _x34 h3 h7 h2 _x40 _x42
theorem c13513 (_x25 : p true 0 4) (_x5 : p false 0 5) (_x3 : ¬ p false 0 3) (_x19 : p false 4 5) (_x2 : p false 0 2) (_x10 : ¬ p false 1 5) (_x1 : ¬ p false 0 1) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x27 : p true 0 6) (_x16 : p false 3 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 3 6 := fun t => c658 h _x5 _x2 _x15 t _x16 _x19
  have h1 : p true 3 6 := Classical.byContradiction (fun t => c18 h h0 t)
  have h2 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h3 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : ¬ p true 4 5 := fun t => c581 h _x25 h2 h1 _x32 h3 t
  have h6 : ¬ p true 2 4 := fun t => c247 h _x25 h2 h1 _x32 h4 t
  have h7 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h6)
  have h8 : ¬ p true 5 6 := fun t => c13511 h t _x25 h1 _x5 h2 _x19 _x2 h3 _x27 _x8 h4
  have h9 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h8)
  have h10 : ¬ p true 1 4 := fun t => c13512 h t h8 h6 h5 _x25 h1 _x5 h2 _x2 h3 _x27 _x16 h4
  have h11 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h10)
  have h12 : ¬ p false 3 5 := fun t => c90 h _x5 _x2 h7 h11 _x8 t
  have h13 : ¬ p false 2 3 := fun t => c800 h h11 _x8 t _x15 h9 _x19
  exact c10885 h _x2 _x3 _x16 h9 _x7 _x10 h11 h12 _x1 h13 h7 _x5
theorem c13514 (_x21 : ¬ p false 5 6) (_x25 : ¬ p true 0 4) (_x5 : p false 0 5) (_x24 : p true 0 3) (_x19 : p false 4 5) (_x6 : ¬ p false 0 6) (_x2 : p false 0 2) (_x10 : ¬ p false 1 5) (_x1 : ¬ p false 0 1) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h2 : ¬ p false 3 6 := fun t => c658 h _x5 _x2 _x15 t h1 _x19
  have h3 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h6 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h7 : ¬ p true 2 3 := fun t => c355 h _x27 _x24 t h5 h3 h6
  have h8 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h7)
  have h9 : ¬ p false 1 4 := fun t => c82 h _x5 _x2 h8 _x8 t _x19
  have h10 : p true 1 4 := Classical.byContradiction (fun t => c9 h h9 t)
  have h11 : p false 4 6 := Classical.byContradiction (fun t => c1373 h _x1 _x7 h9 _x10 _x6 h2 t _x21)
  have h12 : ¬ p true 3 5 := fun t => c13506 h t h10 h6 _x25 _x24 h3 h4 _x32 _x27 _x37 h5
  have h13 : ¬ p false 3 5 := fun t => c726 h _x5 h0 h11 _x15 h8 t
  exact c17 h h13 h12
theorem c13515 (_x2 : p false 0 2) (_x10 : ¬ p false 1 5) (_x1 : ¬ p false 0 1) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : ¬ p false 0 6 := fun t => c13464 h t _x2 _x10 _x1 _x32 _x15 _x37 _x29 _x7
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c13490 h t _x2 _x10 _x1 _x32 _x15 _x37 _x29 _x7)
  have h5 : ¬ p false 0 3 := fun t => c13500 h t _x2 _x10 _x1 _x32 _x15 _x37 _x29 _x7
  have h6 : p true 0 3 := Classical.byContradiction (fun t => c3 h h5 t)
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c13510 h t _x2 _x10 _x1 _x32 _x15 _x37 _x29 _x7)
  have h8 : ¬ p false 3 6 := fun t => c658 h h7 _x2 _x15 t h1 h4
  have h9 : ¬ p true 0 4 := fun t => c13513 h t h7 h5 h4 _x2 _x10 _x1 _x32 _x15 h0 h1 h2 _x7
  have h10 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h9)
  have h11 : ¬ p false 1 6 := fun t => c218 h h10 _x2 _x15 t h2 h1
  have h12 : p false 5 6 := Classical.byContradiction (fun t => c13514 h t h9 h7 h6 h4 h3 _x2 _x10 _x1 _x32 _x15 h0 _x37 h2 _x7)
  have h13 : ¬ p false 2 3 := fun t => c716 h h7 h10 h1 t _x15 h12
  have h14 : ¬ p false 3 5 := fun t => c666 h h10 _x2 _x15 h12 t h1
  exact c1224 h _x1 _x7 _x10 h11 h5 h13 h14 h8
theorem c13516 (_x4 : p false 0 4) (_x14 : p false 2 5) (_x21 : p false 5 6) (_x26 : p true 0 5) (_x3 : p false 0 3) (_x20 : p false 4 6) (_x13 : p false 2 4) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x27 : p true 0 6) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p false 3 5 := fun t => c696 h _x4 _x3 t _x21 _x15 _x13
  have h1 : ¬ p false 2 3 := fun t => c676 h _x4 _x3 t _x14 _x21 _x20
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h h0 t)
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c12 h h1 t)
  exact c381 h _x27 _x26 h2 h3 _x28 _x32
theorem c13517 (_x25 : p true 0 4) (_x5 : ¬ p false 0 5) (_x3 : p false 0 3) (_x40 : p true 4 5) (_x2 : ¬ p false 0 2) (_x10 : ¬ p false 1 5) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x27 : p true 0 6) (_x16 : p false 3 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h4 : ¬ p true 4 6 := fun t => c435 h _x27 h3 h2 h1 _x40 t
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h4)
  have h6 : ¬ p true 2 4 := fun t => c447 h _x27 h3 t _x40 h1 _x32
  have h7 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h6)
  have h8 : ¬ p true 5 6 := fun t => c441 h _x25 h3 h2 _x32 t _x40
  have h9 : ¬ p true 2 5 := fun t => c485 h _x27 _x25 _x40 t h2 _x32
  have h10 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h8)
  have h11 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h9)
  have h12 : ¬ p false 0 6 := fun t => c682 h t _x3 _x16 h7 h11 h10
  have h13 : ¬ p false 1 6 := fun t => c802 h t _x8 _x16 h7 h11 h10
  have h14 : ¬ p false 0 4 := fun t => c13516 h t h11 h10 h0 _x3 h5 h7 _x32 _x15 _x27 h2
  have h15 : p false 1 4 := Classical.byContradiction (fun t => c868 h _x2 h14 _x5 h12 _x7 t _x10 h13)
  have h16 : ¬ p false 3 6 := fun t => c824 h h15 _x8 t h10 h11 h7
  have h17 : ¬ p false 3 5 := fun t => c816 h h15 _x8 t h10 _x15 h7
  have h18 : p true 3 6 := Classical.byContradiction (fun t => c18 h h16 t)
  have h19 : p true 3 5 := Classical.byContradiction (fun t => c17 h h17 t)
  exact c319 h h0 h3 h2 _x32 h18 h19
theorem c13518 (_x39 : ¬ p true 3 6) (_x24 : ¬ p true 0 3) (_x30 : ¬ p true 1 4) (_x42 : p true 5 6) (_x25 : ¬ p true 0 4) (_x41 : ¬ p true 4 6) (_x34 : ¬ p true 2 4) (_x23 : p true 0 2) (_x22 : p true 0 1) (_x32 : p true 1 6) (_x29 : ¬ p true 1 3) : False := by
  have h0 : p true 2 3 := Classical.byContradiction (fun t => c1655 h _x24 _x29 t _x39 _x25 _x30 _x34 _x41)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c1650 h _x24 _x29 t _x39 _x25 _x30 _x34 _x41)
  exact c309 h _x23 _x22 _x32 _x42 h1 h0
theorem c13519 (_x24 : ¬ p true 0 3) (_x30 : ¬ p true 1 4) (_x42 : p true 5 6) (_x25 : ¬ p true 0 4) (_x26 : p true 0 5) (_x41 : ¬ p true 4 6) (_x34 : ¬ p true 2 4) (_x23 : p true 0 2) (_x31 : p true 1 5) (_x22 : p true 0 1) (_x32 : p true 1 6) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p true 3 6 := Classical.byContradiction (fun t => c13518 h t _x24 _x30 _x42 _x25 _x41 _x34 _x23 _x22 _x32 _x29)
  have h1 : ¬ p true 2 3 := fun t => c297 h _x23 _x22 _x31 _x42 h0 t
  have h2 : ¬ p true 3 5 := fun t => c319 h _x26 _x23 _x28 _x32 h0 t
  exact c1660 h _x24 _x29 h1 h2 _x25 _x30 _x34 _x41
theorem c13520 (_x42 : p true 5 6) (_x25 : ¬ p true 0 4) (_x26 : p true 0 5) (_x40 : p true 4 5) (_x23 : p true 0 2) (_x31 : p true 1 5) (_x22 : p true 0 1) (_x32 : p true 1 6) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 4 6 := fun t => c435 h _x27 _x23 _x28 _x31 _x40 t
  have h1 : ¬ p true 2 4 := fun t => c447 h _x27 _x23 t _x40 _x31 _x32
  have h2 : ¬ p true 1 4 := fun t => c431 h _x27 _x23 _x28 t _x40 _x42
  have h3 : p true 0 3 := Classical.byContradiction (fun t => c13519 h t h2 _x42 _x25 _x26 h0 h1 _x23 _x31 _x22 _x32 _x29 _x28)
  have h4 : ¬ p true 2 3 := fun t => c355 h _x27 h3 t _x28 _x31 _x42
  have h5 : ¬ p true 3 6 := fun t => c317 h h3 _x23 _x28 _x31 _x42 t
  have h6 : ¬ p true 3 5 := fun t => c321 h h3 _x23 _x28 _x32 _x42 t
  exact c1640 h _x29 h4 h6 h5 _x25 h2 h1 h0
theorem c13521 (_x5 : ¬ p false 0 5) (_x3 : p false 0 3) (_x40 : p true 4 5) (_x2 : ¬ p false 0 2) (_x10 : ¬ p false 1 5) (_x22 : p true 0 1) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h4 : ¬ p true 4 6 := fun t => c435 h h1 h3 h2 h0 _x40 t
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h4)
  have h6 : ¬ p true 2 4 := fun t => c447 h h1 h3 t _x40 h0 _x32
  have h7 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h6)
  have h8 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h9 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h10 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h11 : ¬ p true 0 4 := fun t => c13517 h t _x5 _x3 _x40 _x2 _x10 _x32 _x15 h1 h8 h9 _x7
  have h12 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h11)
  have h13 : ¬ p true 5 6 := fun t => c13520 h t h11 h10 _x40 h3 h0 _x22 _x32 h1 _x29 h2
  have h14 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h13)
  have h15 : ¬ p false 3 5 := fun t => c696 h h12 _x3 t h14 _x15 h7
  have h16 : ¬ p false 2 5 := fun t => c13516 h h12 t h14 h10 _x3 h5 h7 _x32 _x15 h1 h2
  have h17 : p true 3 5 := Classical.byContradiction (fun t => c17 h h15 t)
  have h18 : p true 2 5 := Classical.byContradiction (fun t => c14 h h16 t)
  have h19 : ¬ p true 2 3 := fun t => c381 h h1 h10 h17 t h2 _x32
  have h20 : ¬ p true 3 6 := fun t => c315 h h1 h3 h2 h0 h17 t
  have h21 : ¬ p true 0 3 := fun t => c365 h h1 t h17 h18 h2 _x32
  have h22 : ¬ p true 1 4 := fun t => c455 h h1 h3 h18 _x40 t _x32
  exact c1655 h h21 _x29 h19 h20 h11 h22 h6 h4
theorem c13522 (_x24 : ¬ p true 0 3) (_x42 : p true 5 6) (_x40 : p true 4 5) (_x23 : p true 0 2) (_x31 : p true 1 5) (_x22 : p true 0 1) (_x32 : p true 1 6) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 1 4 := fun t => c431 h _x27 _x23 _x28 t _x40 _x42
  have h1 : ¬ p true 0 4 := fun t => c441 h t _x23 _x28 _x32 _x42 _x40
  have h2 : ¬ p true 4 6 := fun t => c435 h _x27 _x23 _x28 _x31 _x40 t
  have h3 : ¬ p true 2 4 := fun t => c447 h _x27 _x23 t _x40 _x31 _x32
  have h4 : p true 3 6 := Classical.byContradiction (fun t => c13518 h t _x24 h0 _x42 h1 h2 h3 _x23 _x22 _x32 _x29)
  have h5 : ¬ p true 2 3 := fun t => c297 h _x23 _x22 _x31 _x42 h4 t
  have h6 : ¬ p true 3 5 := fun t => c315 h _x27 _x23 _x28 _x31 t h4
  exact c1660 h _x24 _x29 h5 h6 h1 h0 h3 h2
theorem c13523 (_x42 : p true 5 6) (_x40 : p true 4 5) (_x23 : p true 0 2) (_x31 : p true 1 5) (_x22 : p true 0 1) (_x32 : p true 1 6) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 4 6 := fun t => c435 h _x27 _x23 _x28 _x31 _x40 t
  have h1 : ¬ p true 2 4 := fun t => c447 h _x27 _x23 t _x40 _x31 _x32
  have h2 : ¬ p true 0 4 := fun t => c441 h t _x23 _x28 _x32 _x42 _x40
  have h3 : ¬ p true 1 4 := fun t => c431 h _x27 _x23 _x28 t _x40 _x42
  have h4 : p true 0 3 := Classical.byContradiction (fun t => c13522 h t _x42 _x40 _x23 _x31 _x22 _x32 _x27 _x29 _x28)
  have h5 : ¬ p true 2 3 := fun t => c355 h _x27 h4 t _x28 _x31 _x42
  have h6 : ¬ p true 3 6 := fun t => c317 h h4 _x23 _x28 _x31 _x42 t
  have h7 : ¬ p true 3 5 := fun t => c321 h h4 _x23 _x28 _x32 _x42 t
  exact c1640 h _x29 h5 h7 h6 h2 h3 h1 h0
theorem c13524 (_x3 : p false 0 3) (_x40 : p true 4 5) (_x2 : ¬ p false 0 2) (_x10 : ¬ p false 1 5) (_x22 : p true 0 1) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h4 : ¬ p true 5 6 := fun t => c13523 h t _x40 h3 h2 _x22 _x32 h1 _x29 h0
  have h5 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h4)
  have h6 : ¬ p true 2 4 := fun t => c447 h h1 h3 t _x40 h2 _x32
  have h7 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h6)
  have h8 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c13521 h t _x3 _x40 _x2 _x10 _x22 _x32 _x15 _x37 _x29 _x7)
  exact c684 h h9 _x3 h8 h7 _x15 h5
theorem c13525 (_x25 : p true 0 4) (_x5 : ¬ p false 0 5) (_x3 : ¬ p false 0 3) (_x21 : p false 5 6) (_x19 : ¬ p false 4 5) (_x2 : ¬ p false 0 2) (_x10 : ¬ p false 1 5) (_x1 : ¬ p false 0 1) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x27 : p true 0 6) (_x16 : p false 3 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h5 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h6 : ¬ p true 4 6 := fun t => c435 h _x27 h4 h3 h2 h5 t
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h6)
  have h8 : ¬ p true 2 4 := fun t => c447 h _x27 h4 t h5 h2 _x32
  have h9 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h8)
  have h10 : ¬ p true 2 5 := fun t => c485 h _x27 _x25 h5 t h3 _x32
  have h11 : ¬ p true 3 6 := fun t => c581 h _x25 h1 t _x32 h2 h5
  have h12 : ¬ p true 2 3 := fun t => c117 h _x25 h1 t h3 h2 h5
  have h13 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h10)
  have h14 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h11)
  have h15 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h12)
  have h16 : ¬ p false 1 6 := fun t => c802 h t _x8 _x16 h9 h13 _x21
  have h17 : ¬ p false 1 4 := fun t => c824 h t _x8 h14 _x21 h13 h9
  have h18 : p false 0 4 := Classical.byContradiction (fun t => c883 h _x2 _x3 t _x5 _x7 h17 _x10 h16)
  have h19 : p false 0 6 := Classical.byContradiction (fun t => c873 h _x2 _x3 _x5 t _x7 h17 _x10 h16)
  have h20 : ¬ p false 3 5 := fun t => c9823 h _x21 _x16 h9 _x7 h15 h13 h17 _x2 _x3 t h14 h5 h7 h0
  exact c12880 h h18 _x5 h16 h20 _x15 _x1 h15 _x21 _x19 _x16 _x7 h19
theorem c13526 (_x30 : p true 1 4) (_x12 : p false 2 3) (_x18 : p false 3 6) (_x26 : p true 0 5) (_x3 : ¬ p false 0 3) (_x21 : p false 5 6) (_x20 : p false 4 6) (_x13 : p false 2 4) (_x40 : p true 4 5) (_x2 : ¬ p false 0 2) (_x32 : p true 1 6) (_x27 : p true 0 6) (_x16 : p false 3 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : ¬ p true 2 5 := fun t => c455 h _x27 h1 t _x40 _x30 _x32
  have h4 : ¬ p true 3 5 := fun t => c77 h h0 h1 h2 _x30 _x40 t
  have h5 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h3)
  have h6 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h4)
  have h7 : ¬ p false 1 4 := fun t => c824 h t _x8 _x18 _x21 h5 _x13
  exact c9823 h _x21 _x16 _x13 _x7 _x12 h5 h7 _x2 _x3 h6 _x18 _x40 _x20 _x26
theorem c13527 (_x12 : p false 2 3) (_x18 : p false 3 6) (_x5 : ¬ p false 0 5) (_x3 : ¬ p false 0 3) (_x21 : p false 5 6) (_x19 : ¬ p false 4 5) (_x2 : ¬ p false 0 2) (_x10 : ¬ p false 1 5) (_x1 : ¬ p false 0 1) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x27 : p true 0 6) (_x16 : p false 3 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p true 0 4 := fun t => c13525 h t _x5 _x3 _x21 _x19 _x2 _x10 _x1 _x32 _x15 _x27 _x16 _x8 _x7
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h0)
  have h2 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h3 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h6 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h7 : ¬ p true 4 6 := fun t => c435 h _x27 h5 h4 h3 h6 t
  have h8 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h7)
  have h9 : ¬ p true 2 4 := fun t => c447 h _x27 h5 t h6 h3 _x32
  have h10 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h9)
  have h11 : ¬ p true 1 4 := fun t => c13526 h t _x12 _x18 h2 _x3 _x21 h8 h10 h6 _x2 _x32 _x27 _x16 _x8 _x7
  have h12 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h11)
  have h13 : ¬ p false 0 6 := fun t => c252 h t h1 h12 _x8 _x12 _x15
  have h14 : ¬ p false 2 5 := fun t => c796 h h12 _x8 _x12 t _x21 h8
  have h15 : ¬ p false 3 5 := fun t => c816 h h12 _x8 t _x21 _x15 h10
  exact c1081 h _x1 _x2 _x3 h13 _x10 h14 h15 _x19
theorem c13528 (_x18 : p false 3 6) (_x5 : ¬ p false 0 5) (_x3 : ¬ p false 0 3) (_x21 : p false 5 6) (_x19 : ¬ p false 4 5) (_x2 : ¬ p false 0 2) (_x10 : ¬ p false 1 5) (_x1 : ¬ p false 0 1) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x27 : p true 0 6) (_x16 : p false 3 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h4 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h5 : ¬ p true 2 4 := fun t => c447 h _x27 h3 t h4 h2 _x32
  have h6 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h5)
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h8 : ¬ p false 2 3 := fun t => c13527 h t _x18 _x5 _x3 _x21 _x19 _x2 _x10 _x1 _x32 _x15 _x27 _x16 _x8 _x7
  have h9 : p true 2 3 := Classical.byContradiction (fun t => c12 h h8 t)
  have h10 : ¬ p true 2 5 := fun t => c359 h _x27 h1 h9 t h2 _x32
  have h11 : ¬ p true 1 4 := fun t => c115 h h0 h1 h9 h7 t h4
  have h12 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h10)
  have h13 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h11)
  exact c824 h h13 _x8 _x18 _x21 h12 h6
theorem c13529 (_x5 : ¬ p false 0 5) (_x3 : ¬ p false 0 3) (_x21 : p false 5 6) (_x19 : ¬ p false 4 5) (_x2 : ¬ p false 0 2) (_x10 : ¬ p false 1 5) (_x1 : ¬ p false 0 1) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x27 : p true 0 6) (_x16 : p false 3 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h4 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h5 : ¬ p true 4 6 := fun t => c435 h _x27 h3 h2 h1 h4 t
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h5)
  have h7 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h8 : ¬ p false 3 6 := fun t => c13528 h t _x5 _x3 _x21 _x19 _x2 _x10 _x1 _x32 _x15 _x27 _x16 _x8 _x7
  have h9 : p true 3 6 := Classical.byContradiction (fun t => c18 h h8 t)
  have h10 : ¬ p true 2 5 := fun t => c333 h h0 h3 t h1 _x32 h9
  have h11 : ¬ p true 1 4 := fun t => c579 h h7 h0 h9 _x32 t h4
  have h12 : ¬ p true 2 3 := fun t => c371 h _x27 h7 h1 h2 t h9
  have h13 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h10)
  have h14 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h11)
  have h15 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h12)
  exact c796 h h14 _x8 h15 h13 _x21 h6
theorem c13530 (_x25 : p true 0 4) (_x18 : p false 3 6) (_x5 : p false 0 5) (_x3 : ¬ p false 0 3) (_x21 : p false 5 6) (_x40 : p true 4 5) (_x2 : ¬ p false 0 2) (_x10 : ¬ p false 1 5) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x27 : p true 0 6) (_x16 : p false 3 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h4 : ¬ p true 4 6 := fun t => c435 h _x27 h3 h2 h1 _x40 t
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h4)
  have h6 : ¬ p true 2 4 := fun t => c447 h _x27 h3 t _x40 h1 _x32
  have h7 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h6)
  have h8 : ¬ p true 2 5 := fun t => c485 h _x27 _x25 _x40 t h2 _x32
  have h9 : ¬ p true 2 3 := fun t => c117 h _x25 h0 t h2 h1 _x40
  have h10 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h8)
  have h11 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h9)
  have h12 : ¬ p false 0 6 := fun t => c730 h t _x5 h10 h11 _x16 h5
  have h13 : ¬ p false 1 6 := fun t => c802 h t _x8 _x16 h7 h10 _x21
  have h14 : ¬ p false 0 4 := fun t => c728 h _x5 t h5 _x18 h11 h10
  exact c9488 h _x3 _x10 _x16 h13 h7 h12 h11 h14 _x21 _x15 _x7 _x2 h10 h5
theorem c13531 (_x18 : p false 3 6) (_x5 : p false 0 5) (_x3 : ¬ p false 0 3) (_x21 : p false 5 6) (_x40 : p true 4 5) (_x2 : ¬ p false 0 2) (_x10 : ¬ p false 1 5) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x27 : p true 0 6) (_x16 : p false 3 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h3 : ¬ p true 2 4 := fun t => c447 h _x27 h2 t _x40 h1 _x32
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h3)
  have h5 : ¬ p true 0 4 := fun t => c13530 h t _x18 _x5 _x3 _x21 _x40 _x2 _x10 _x32 _x15 _x27 _x16 _x8 _x7
  have h6 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h5)
  have h7 : ¬ p false 2 3 := fun t => c708 h _x5 h6 h4 t _x18 _x21
  have h8 : ¬ p false 2 5 := fun t => c720 h _x5 h6 _x16 _x18 _x15 t
  have h9 : p true 2 3 := Classical.byContradiction (fun t => c12 h h7 t)
  have h10 : p true 2 5 := Classical.byContradiction (fun t => c14 h h8 t)
  exact c359 h _x27 h0 h9 h10 h1 _x32
theorem c13532 (_x19 : ¬ p false 4 5) (_x10 : ¬ p false 1 5) (_x1 : ¬ p false 0 1) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 0 2 := fun t => c13515 h t _x10 _x1 _x32 _x15 _x37 _x29 _x7
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c2 h h0 t)
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h5 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h8 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h9 : ¬ p true 2 4 := fun t => c447 h h4 h1 t h8 h2 _x32
  have h10 : ¬ p true 4 6 := fun t => c435 h h4 h1 h7 h2 h8 t
  have h11 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h9)
  have h12 : ¬ p true 5 6 := fun t => c13523 h t h8 h1 h2 h3 _x32 h4 _x29 h7
  have h13 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h12)
  have h14 : ¬ p false 0 3 := fun t => c13524 h t h8 h0 _x10 h3 _x32 _x15 _x37 _x29 _x7
  have h15 : p true 0 3 := Classical.byContradiction (fun t => c3 h h14 t)
  have h16 : p false 0 5 := Classical.byContradiction (fun t => c13529 h t h14 h13 _x19 h0 _x10 _x1 _x32 _x15 h4 h5 h6 _x7)
  have h17 : ¬ p false 3 6 := fun t => c13531 h t h16 h14 h13 h8 h0 _x10 _x32 _x15 h4 h5 h6 _x7
  have h18 : p true 3 6 := Classical.byContradiction (fun t => c18 h h17 t)
  have h19 : ¬ p true 2 5 := fun t => c333 h h15 h1 t h2 _x32 h18
  have h20 : ¬ p true 3 5 := fun t => c315 h h4 h1 h7 h2 t h18
  have h21 : ¬ p true 0 4 := fun t => c581 h t h15 h18 _x32 h2 h8
  have h22 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h20)
  have h23 : p true 0 5 := Classical.byContradiction (fun t => c1793 h h21 h9 _x37 h10 t h19 h20 h12)
  have h24 : ¬ p false 1 4 := fun t => c816 h t h6 h22 h13 _x15 h11
  have h25 : ¬ p true 1 4 := fun t => c579 h h23 h15 h18 _x32 t h8
  exact c9 h h24 h25
theorem c13533 (_x33 : ¬ p true 2 3) (_x25 : p true 0 4) (_x24 : ¬ p true 0 3) (_x39 : ¬ p true 3 6) (_x42 : p true 5 6) (_x5 : ¬ p false 0 5) (_x40 : ¬ p true 4 5) (_x3 : p false 0 3) (_x19 : p false 4 5) (_x2 : ¬ p false 0 2) (_x10 : ¬ p false 1 5) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h3 : ¬ p true 4 6 := fun t => c437 h _x25 h2 h1 h0 _x42 t
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h3)
  have h5 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h6 : ¬ p true 2 4 := fun t => c475 h h5 _x25 t h1 h0 _x42
  have h7 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h8 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h9 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h10 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h11 : p true 1 4 := Classical.byContradiction (fun t => c1652 h _x24 _x29 _x33 _x39 t h6 _x40 h3)
  have h12 : ¬ p true 2 5 := fun t => c467 h h5 _x25 h11 h1 t _x42
  have h13 : ¬ p false 0 6 := fun t => c12963 h _x42 h10 h11 _x10 _x32 _x15 _x25 _x19 _x2 h8 h4 _x7 h9 t
  have h14 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h12)
  have h15 : ¬ p false 1 6 := fun t => c806 h t h9 h8 _x19 h14 _x15
  have h16 : ¬ p false 0 4 := fun t => c700 h t _x3 h7 _x15 h14 _x19
  have h17 : ¬ p false 1 4 := fun t => c820 h t h9 h7 _x15 h14 _x19
  exact c868 h _x2 h16 _x5 h13 _x7 h17 _x10 h15
theorem c13534 (_x25 : p true 0 4) (_x24 : ¬ p true 0 3) (_x39 : ¬ p true 3 6) (_x42 : p true 5 6) (_x5 : ¬ p false 0 5) (_x3 : p false 0 3) (_x19 : p false 4 5) (_x2 : ¬ p false 0 2) (_x10 : ¬ p false 1 5) (_x22 : p true 0 1) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h2 : ¬ p true 4 5 := fun t => c13524 h _x3 t _x2 _x10 _x22 _x32 _x15 _x37 _x29 _x7
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h4 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h5 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h8 : ¬ p true 2 4 := fun t => c475 h h5 _x25 t h7 h4 _x42
  have h9 : ¬ p true 4 6 := fun t => c437 h _x25 h3 h7 h4 _x42 t
  have h10 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h8)
  have h11 : p true 2 3 := Classical.byContradiction (fun t => c13533 h t _x25 _x24 _x39 _x42 _x5 h2 _x3 _x19 _x2 _x10 _x32 _x15 _x37 _x29 _x7)
  have h12 : ¬ p true 3 5 := fun t => c309 h h3 _x22 _x32 _x42 t h11
  have h13 : p true 1 4 := Classical.byContradiction (fun t => c12974 h _x42 h9 _x39 h1 h11 t h2 _x32 _x25 _x22 h3 h7 _x29)
  have h14 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h12)
  have h15 : ¬ p true 2 5 := fun t => c467 h h5 _x25 h13 h7 t _x42
  have h16 : ¬ p false 0 6 := fun t => c13027 h _x42 _x3 h11 h13 h1 _x32 _x15 _x22 _x19 h3 t
  have h17 : ¬ p false 1 6 := fun t => c814 h t h6 h14 _x19 h10 _x15
  have h18 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h15)
  have h19 : ¬ p false 0 4 := fun t => c700 h t _x3 h0 _x15 h18 _x19
  have h20 : ¬ p false 1 4 := fun t => c820 h t h6 h0 _x15 h18 _x19
  exact c868 h _x2 h19 _x5 h16 _x7 h20 _x10 h17
theorem c13535 (_x30 : p true 1 4) (_x33 : ¬ p true 2 3) (_x35 : p true 2 5) (_x25 : ¬ p true 0 4) (_x24 : ¬ p true 0 3) (_x39 : ¬ p true 3 6) (_x42 : p true 5 6) (_x26 : p true 0 5) (_x40 : ¬ p true 4 5) (_x23 : p true 0 2) (_x31 : p true 1 5) (_x32 : p true 1 6) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) : False := by
  have h0 : ¬ p true 4 6 := fun t => c451 h _x27 _x23 _x35 _x31 _x30 t
  have h1 : ¬ p true 2 4 := fun t => c445 h _x26 _x23 t _x30 _x32 _x42
  exact c1653 h _x24 _x29 _x33 _x39 _x25 h1 _x40 h0
theorem c13536 (_x33 : ¬ p true 2 3) (_x35 : p true 2 5) (_x25 : ¬ p true 0 4) (_x24 : ¬ p true 0 3) (_x39 : ¬ p true 3 6) (_x42 : p true 5 6) (_x26 : p true 0 5) (_x40 : ¬ p true 4 5) (_x23 : p true 0 2) (_x31 : p true 1 5) (_x32 : p true 1 6) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 1 4 := fun t => c13535 h t _x33 _x35 _x25 _x24 _x39 _x42 _x26 _x40 _x23 _x31 _x32 _x27 _x29
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c1656 h _x24 _x29 _x33 _x39 _x25 h0 t _x40)
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c1654 h _x24 _x29 _x33 _x39 _x25 h0 _x40 t)
  exact c491 h _x27 _x26 _x31 _x28 h1 h2
theorem c13537 (_x24 : ¬ p true 0 3) (_x39 : ¬ p true 3 6) (_x42 : p true 5 6) (_x5 : ¬ p false 0 5) (_x3 : p false 0 3) (_x19 : p false 4 5) (_x2 : ¬ p false 0 2) (_x10 : ¬ p false 1 5) (_x22 : p true 0 1) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h2 : ¬ p true 4 5 := fun t => c13524 h _x3 t _x2 _x10 _x22 _x32 _x15 _x37 _x29 _x7
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h4 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h5 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h7 : ¬ p true 0 4 := fun t => c13534 h t _x24 _x39 _x42 _x5 _x3 _x19 _x2 _x10 _x22 _x32 _x15 _x37 _x29 _x7
  have h8 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h7)
  have h9 : ¬ p false 2 5 := fun t => c700 h h8 _x3 h0 _x15 t _x19
  have h10 : p true 2 5 := Classical.byContradiction (fun t => c14 h h9 t)
  have h11 : p true 2 3 := Classical.byContradiction (fun t => c13536 h t h10 h7 _x24 _x39 _x42 h1 h2 h3 h4 _x32 h5 _x29 h6)
  have h12 : ¬ p true 3 5 := fun t => c309 h h3 _x22 _x32 _x42 t h11
  have h13 : ¬ p true 4 6 := fun t => c12118 h _x42 h3 h12 h2 _x32 h7 h10 h11 h4 _x22 t _x29
  have h14 : p true 2 4 := Classical.byContradiction (fun t => c1648 h _x24 _x29 h12 _x39 h7 t h2 h13)
  have h15 : p true 1 4 := Classical.byContradiction (fun t => c1649 h _x24 _x29 h12 _x39 h7 t h2 h13)
  exact c395 h h5 _x22 h15 h14 h10 _x42
theorem c13538 (_x25 : p true 0 4) (_x38 : ¬ p true 3 5) (_x33 : ¬ p true 2 3) (_x39 : ¬ p true 3 6) (_x42 : p true 5 6) (_x5 : ¬ p false 0 5) (_x40 : ¬ p true 4 5) (_x3 : p false 0 3) (_x19 : p false 4 5) (_x2 : ¬ p false 0 2) (_x10 : ¬ p false 1 5) (_x15 : p false 2 6) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h1 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h3 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h6 : ¬ p true 2 4 := fun t => c475 h _x27 _x25 t h5 h3 _x42
  have h7 : ¬ p true 4 6 := fun t => c437 h _x25 h2 h5 h3 _x42 t
  have h8 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h6)
  have h9 : p true 1 4 := Classical.byContradiction (fun t => c1637 h _x29 _x33 _x38 _x39 t h6 _x40 h7)
  have h10 : ¬ p false 0 6 := fun t => c694 h t _x3 h0 _x19 h8 _x15
  have h11 : ¬ p false 1 6 := fun t => c814 h t h4 h0 _x19 h8 _x15
  have h12 : ¬ p true 2 5 := fun t => c467 h _x27 _x25 h9 h5 t _x42
  have h13 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h12)
  have h14 : ¬ p false 0 4 := fun t => c700 h t _x3 h1 _x15 h13 _x19
  have h15 : ¬ p false 1 4 := fun t => c820 h t h4 h1 _x15 h13 _x19
  exact c868 h _x2 h14 _x5 h10 _x7 h15 _x10 h11
theorem c13539 (_x30 : p true 1 4) (_x35 : p true 2 5) (_x25 : ¬ p true 0 4) (_x38 : ¬ p true 3 5) (_x33 : ¬ p true 2 3) (_x39 : ¬ p true 3 6) (_x42 : p true 5 6) (_x26 : p true 0 5) (_x40 : ¬ p true 4 5) (_x23 : p true 0 2) (_x31 : p true 1 5) (_x32 : p true 1 6) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) : False := by
  have h0 : ¬ p true 4 6 := fun t => c451 h _x27 _x23 _x35 _x31 _x30 t
  have h1 : ¬ p true 2 4 := fun t => c445 h _x26 _x23 t _x30 _x32 _x42
  exact c1638 h _x29 _x33 _x38 _x39 _x25 h1 _x40 h0
theorem c13540 (_x39 : ¬ p true 3 6) (_x42 : p true 5 6) (_x5 : ¬ p false 0 5) (_x3 : p false 0 3) (_x19 : p false 4 5) (_x2 : ¬ p false 0 2) (_x10 : ¬ p false 1 5) (_x22 : p true 0 1) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h1 : ¬ p true 4 5 := fun t => c13524 h _x3 t _x2 _x10 _x22 _x32 _x15 _x37 _x29 _x7
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h3 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h6 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h7 : p true 0 3 := Classical.byContradiction (fun t => c13537 h t _x39 _x42 _x5 _x3 _x19 _x2 _x10 _x22 _x32 _x15 _x37 _x29 _x7)
  have h8 : ¬ p true 2 3 := fun t => c355 h h4 h7 t h5 h3 _x42
  have h9 : ¬ p true 3 5 := fun t => c321 h h7 h2 h5 _x32 _x42 t
  have h10 : ¬ p true 0 4 := fun t => c13538 h t h9 h8 _x39 _x42 _x5 h1 _x3 _x19 _x2 _x10 _x15 h4 _x29 _x7
  have h11 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h10)
  have h12 : ¬ p false 2 5 := fun t => c700 h h11 _x3 h6 _x15 t _x19
  have h13 : p true 2 5 := Classical.byContradiction (fun t => c14 h h12 t)
  have h14 : ¬ p true 1 4 := fun t => c13539 h t h13 h10 h9 h8 _x39 _x42 h0 h1 h2 h3 _x32 h4 _x29
  have h15 : p true 2 4 := Classical.byContradiction (fun t => c1641 h _x29 h8 h9 _x39 h10 h14 t h1)
  have h16 : p true 4 6 := Classical.byContradiction (fun t => c1639 h _x29 h8 h9 _x39 h10 h14 h1 t)
  exact c491 h h4 h0 h3 h5 h15 h16
theorem c13541 (_x25 : p true 0 4) (_x38 : ¬ p true 3 5) (_x33 : ¬ p true 2 3) (_x24 : ¬ p true 0 3) (_x42 : p true 5 6) (_x5 : ¬ p false 0 5) (_x40 : ¬ p true 4 5) (_x3 : p false 0 3) (_x19 : p false 4 5) (_x2 : ¬ p false 0 2) (_x10 : ¬ p false 1 5) (_x15 : p false 2 6) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : ¬ p true 2 4 := fun t => c475 h _x27 _x25 t h4 h2 _x42
  have h6 : ¬ p true 4 6 := fun t => c437 h _x25 h1 h4 h2 _x42 t
  have h7 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h5)
  have h8 : p true 1 4 := Classical.byContradiction (fun t => c1657 h _x24 _x29 _x33 _x38 t h5 _x40 h6)
  have h9 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h6)
  have h10 : ¬ p false 0 6 := fun t => c694 h t _x3 h0 _x19 h7 _x15
  have h11 : ¬ p false 1 6 := fun t => c814 h t h3 h0 _x19 h7 _x15
  have h12 : ¬ p true 2 5 := fun t => c467 h _x27 _x25 h8 h4 t _x42
  have h13 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h12)
  have h14 : ¬ p false 0 4 := fun t => c692 h t _x3 h0 h13 _x15 h9
  have h15 : ¬ p false 1 4 := fun t => c812 h t h3 h0 h13 _x15 h9
  exact c868 h _x2 h14 _x5 h10 _x7 h15 _x10 h11
theorem c13542 (_x30 : p true 1 4) (_x25 : ¬ p true 0 4) (_x38 : ¬ p true 3 5) (_x24 : ¬ p true 0 3) (_x42 : p true 5 6) (_x26 : p true 0 5) (_x40 : ¬ p true 4 5) (_x23 : p true 0 2) (_x31 : p true 1 5) (_x32 : p true 1 6) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 4 6 := fun t => c433 h _x26 _x23 _x28 _x30 t _x42
  have h1 : ¬ p true 2 4 := fun t => c445 h _x26 _x23 t _x30 _x32 _x42
  exact c13055 h _x24 _x38 h1 h0 _x26 _x40 _x31 _x32 _x25 _x23 _x29
theorem c13543 (_x42 : p true 5 6) (_x5 : ¬ p false 0 5) (_x3 : p false 0 3) (_x19 : p false 4 5) (_x2 : ¬ p false 0 2) (_x10 : ¬ p false 1 5) (_x22 : p true 0 1) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h1 : ¬ p true 4 5 := fun t => c13524 h _x3 t _x2 _x10 _x22 _x32 _x15 _x37 _x29 _x7
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h3 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h6 : p true 3 6 := Classical.byContradiction (fun t => c13540 h t _x42 _x5 _x3 _x19 _x2 _x10 _x22 _x32 _x15 _x37 _x29 _x7)
  have h7 : ¬ p true 0 3 := fun t => c317 h t h2 h5 h3 _x42 h6
  have h8 : ¬ p true 2 3 := fun t => c297 h h2 _x22 h3 _x42 h6 t
  have h9 : ¬ p true 3 5 := fun t => c315 h h4 h2 h5 h3 t h6
  have h10 : ¬ p true 0 4 := fun t => c13541 h t h9 h8 h7 _x42 _x5 h1 _x3 _x19 _x2 _x10 _x15 h4 _x29 _x7
  have h11 : ¬ p true 1 4 := fun t => c13542 h t h10 h9 h7 _x42 h0 h1 h2 h3 _x32 _x29 h5
  have h12 : ¬ p true 4 6 := fun t => c12455 h _x32 h11 h7 h0 h6 h10 h2 h3 t h5 _x29
  exact c1659 h h7 _x29 h8 h9 h10 h11 h1 h12
theorem c13544 (_x13 : p false 2 4) (_x4 : ¬ p false 0 4) (_x9 : ¬ p false 1 4) (_x12 : p false 2 3) (_x21 : p false 5 6) (_x5 : ¬ p false 0 5) (_x3 : p false 0 3) (_x19 : p false 4 5) (_x2 : ¬ p false 0 2) (_x10 : ¬ p false 1 5) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 0 6 := fun t => c670 h t _x3 _x12 _x13 _x19 _x21
  have h1 : ¬ p false 1 6 := fun t => c790 h t _x8 _x12 _x13 _x19 _x21
  exact c868 h _x2 _x4 _x5 h0 _x7 _x9 _x10 h1
theorem c13545 (_x12 : p false 2 3) (_x25 : p true 0 4) (_x18 : p false 3 6) (_x21 : p false 5 6) (_x5 : ¬ p false 0 5) (_x3 : p false 0 3) (_x19 : p false 4 5) (_x2 : ¬ p false 0 2) (_x10 : ¬ p false 1 5) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x27 : p true 0 6) (_x16 : p false 3 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : ¬ p false 1 4 := fun t => c800 h t _x8 _x12 _x15 _x21 _x19
  have h4 : ¬ p false 0 4 := fun t => c680 h t _x3 _x12 _x15 _x21 _x19
  have h5 : ¬ p false 2 4 := fun t => c13544 h t h4 h3 _x12 _x21 _x5 _x3 _x19 _x2 _x10 _x8 _x7
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c13 h h5 t)
  have h7 : ¬ p true 2 5 := fun t => c479 h _x27 _x25 h6 t h1 _x32
  have h8 : ¬ p true 4 6 := fun t => c491 h _x27 h0 h1 h2 h6 t
  have h9 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h7)
  have h10 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h8)
  have h11 : ¬ p false 1 6 := fun t => c806 h t _x8 _x16 _x19 h9 _x15
  have h12 : ¬ p false 0 6 := fun t => c686 h t _x3 _x16 _x19 h9 _x15
  exact c9478 h _x21 h11 _x18 h9 _x2 h10 h4 _x7 _x19 _x15 h12 _x12
theorem c13546 (_x41 : p true 4 6) (_x17 : p false 3 5) (_x25 : p true 0 4) (_x18 : p false 3 6) (_x21 : p false 5 6) (_x5 : ¬ p false 0 5) (_x3 : p false 0 3) (_x19 : p false 4 5) (_x2 : ¬ p false 0 2) (_x10 : ¬ p false 1 5) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x27 : p true 0 6) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : ¬ p true 2 4 := fun t => c491 h _x27 h0 h2 h3 t _x41
  have h5 : ¬ p true 2 5 := fun t => c453 h _x25 h1 t h2 _x32 _x41
  have h6 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h4)
  have h7 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h5)
  have h8 : ¬ p false 0 4 := fun t => c704 h t _x3 _x18 _x21 h7 h6
  have h9 : ¬ p false 1 4 := fun t => c816 h t _x8 _x17 _x21 _x15 h6
  have h10 : ¬ p false 0 6 := fun t => c694 h t _x3 _x17 _x19 h6 _x15
  have h11 : ¬ p false 1 6 := fun t => c814 h t _x8 _x17 _x19 h6 _x15
  exact c868 h _x2 h8 _x5 h10 _x7 h9 _x10 h11
theorem c13547 (_x13 : p false 2 4) (_x17 : p false 3 5) (_x21 : p false 5 6) (_x5 : ¬ p false 0 5) (_x3 : p false 0 3) (_x19 : p false 4 5) (_x2 : ¬ p false 0 2) (_x10 : ¬ p false 1 5) (_x15 : p false 2 6) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 0 4 := fun t => c696 h t _x3 _x17 _x21 _x15 _x13
  have h1 : ¬ p false 1 4 := fun t => c816 h t _x8 _x17 _x21 _x15 _x13
  have h2 : ¬ p false 0 6 := fun t => c694 h t _x3 _x17 _x19 _x13 _x15
  have h3 : ¬ p false 1 6 := fun t => c814 h t _x8 _x17 _x19 _x13 _x15
  exact c868 h _x2 h0 _x5 h2 _x7 h1 _x10 h3
theorem c13548 (_x25 : p true 0 4) (_x18 : p false 3 6) (_x21 : p false 5 6) (_x5 : ¬ p false 0 5) (_x3 : p false 0 3) (_x19 : p false 4 5) (_x2 : ¬ p false 0 2) (_x10 : ¬ p false 1 5) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x27 : p true 0 6) (_x16 : p false 3 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : ¬ p false 2 3 := fun t => c13545 h t _x25 _x18 _x21 _x5 _x3 _x19 _x2 _x10 _x32 _x15 _x27 _x16 _x8 _x7
  have h4 : p true 2 3 := Classical.byContradiction (fun t => c12 h h3 t)
  have h5 : ¬ p true 3 5 := fun t => c381 h _x27 h0 t h4 h2 _x32
  have h6 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h5)
  have h7 : ¬ p true 4 6 := fun t => c13546 h t h6 _x25 _x18 _x21 _x5 _x3 _x19 _x2 _x10 _x32 _x15 _x27 _x8 _x7
  have h8 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h7)
  have h9 : ¬ p false 2 4 := fun t => c13547 h t h6 _x21 _x5 _x3 _x19 _x2 _x10 _x15 _x8 _x7
  have h10 : p true 2 4 := Classical.byContradiction (fun t => c13 h h9 t)
  have h11 : ¬ p true 2 5 := fun t => c479 h _x27 _x25 h10 t h1 _x32
  have h12 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h11)
  have h13 : ¬ p false 1 6 := fun t => c806 h t _x8 _x16 _x19 h12 _x15
  have h14 : ¬ p false 0 6 := fun t => c686 h t _x3 _x16 _x19 h12 _x15
  have h15 : ¬ p false 0 4 := fun t => c692 h t _x3 h6 h12 _x15 h8
  have h16 : ¬ p false 1 4 := fun t => c812 h t _x8 h6 h12 _x15 h8
  exact c868 h _x2 h15 _x5 h14 _x7 h16 _x10 h13
theorem c13549 (_x39 : ¬ p true 3 6) (_x21 : p false 5 6) (_x5 : ¬ p false 0 5) (_x40 : ¬ p true 4 5) (_x3 : p false 0 3) (_x19 : p false 4 5) (_x2 : ¬ p false 0 2) (_x10 : ¬ p false 1 5) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h6 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h7 : ¬ p true 0 4 := fun t => c13548 h t h6 _x21 _x5 _x3 _x19 _x2 _x10 _x32 _x15 h2 h3 h4 _x7
  have h8 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h7)
  have h9 : ¬ p false 2 3 := fun t => c680 h h8 _x3 t _x15 _x21 _x19
  have h10 : ¬ p false 2 5 := fun t => c700 h h8 _x3 h6 _x15 t _x19
  have h11 : p true 2 3 := Classical.byContradiction (fun t => c12 h h9 t)
  have h12 : p true 2 5 := Classical.byContradiction (fun t => c14 h h10 t)
  have h13 : ¬ p true 3 5 := fun t => c381 h h2 h0 t h11 h5 _x32
  have h14 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h13)
  have h15 : ¬ p false 2 4 := fun t => c13547 h t h14 _x21 _x5 _x3 _x19 _x2 _x10 _x15 h4 _x7
  have h16 : p true 2 4 := Classical.byContradiction (fun t => c13 h h15 t)
  have h17 : ¬ p true 4 6 := fun t => c491 h h2 h0 h1 h5 h16 t
  have h18 : ¬ p true 1 4 := fun t => c497 h h2 h0 h12 h16 t _x32
  have h19 : p true 0 3 := Classical.byContradiction (fun t => c1649 h t _x29 h13 _x39 h7 h18 _x40 h17)
  exact c359 h h2 h19 h11 h12 h1 _x32
theorem c13550 (_x5 : ¬ p false 0 5) (_x3 : p false 0 3) (_x19 : p false 4 5) (_x2 : ¬ p false 0 2) (_x10 : ¬ p false 1 5) (_x22 : p true 0 1) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p true 4 5 := fun t => c13524 h _x3 t _x2 _x10 _x22 _x32 _x15 _x37 _x29 _x7
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h4 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h7 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h8 : ¬ p true 5 6 := fun t => c13543 h t _x5 _x3 _x19 _x2 _x10 _x22 _x32 _x15 _x37 _x29 _x7
  have h9 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h8)
  have h10 : p true 3 6 := Classical.byContradiction (fun t => c13549 h t h9 _x5 h0 _x3 _x19 _x2 _x10 _x32 _x15 _x37 _x29 _x7)
  have h11 : ¬ p true 3 5 := fun t => c315 h h3 h1 h6 h2 t h10
  have h12 : ¬ p true 2 3 := fun t => c371 h h3 h7 h2 h6 t h10
  have h13 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h11)
  have h14 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h12)
  have h15 : ¬ p false 2 4 := fun t => c13547 h t h13 h9 _x5 _x3 _x19 _x2 _x10 _x15 h5 _x7
  have h16 : ¬ p false 1 4 := fun t => c800 h t h5 h14 _x15 h9 _x19
  have h17 : ¬ p false 0 4 := fun t => c680 h t _x3 h14 _x15 h9 _x19
  have h18 : p true 2 4 := Classical.byContradiction (fun t => c13 h h15 t)
  have h19 : p true 0 4 := Classical.byContradiction (fun t => c4 h h17 t)
  have h20 : ¬ p true 2 5 := fun t => c479 h h3 h19 h18 t h2 _x32
  have h21 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h20)
  have h22 : ¬ p false 1 6 := fun t => c806 h t h5 h4 _x19 h21 _x15
  have h23 : ¬ p false 0 6 := fun t => c686 h t _x3 h4 _x19 h21 _x15
  exact c868 h _x2 h17 _x5 h23 _x7 h16 _x10 h22
theorem c13551 (_x33 : ¬ p true 2 3) (_x42 : p true 5 6) (_x5 : p false 0 5) (_x40 : ¬ p true 4 5) (_x3 : p false 0 3) (_x19 : p false 4 5) (_x23 : p true 0 2) (_x10 : ¬ p false 1 5) (_x1 : ¬ p false 0 1) (_x15 : p false 2 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h6 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h7 : ¬ p false 0 6 := fun t => c740 h t _x5 _x19 h3 h6 _x15
  have h8 : ¬ p false 4 6 := fun t => c678 h _x5 _x3 h6 _x15 t _x19
  have h9 : p true 4 6 := Classical.byContradiction (fun t => c20 h h8 t)
  have h10 : ¬ p true 2 4 := fun t => c417 h _x23 h1 h0 _x42 h9 t
  have h11 : ¬ p true 0 4 := fun t => c437 h t _x23 h5 h0 _x42 h9
  have h12 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h10)
  have h13 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h11)
  have h14 : ¬ p false 3 6 := fun t => c698 h _x5 _x3 t _x15 h12 _x19
  have h15 : ¬ p false 2 5 := fun t => c13474 h t _x5 h13 _x3 h12 h7 _x10 _x1 _x15 h3 h4 _x7
  have h16 : p true 3 6 := Classical.byContradiction (fun t => c18 h h14 t)
  have h17 : p true 2 5 := Classical.byContradiction (fun t => c14 h h15 t)
  have h18 : ¬ p true 0 3 := fun t => c317 h t _x23 h5 h0 _x42 h16
  have h19 : ¬ p true 3 5 := fun t => c315 h h2 _x23 h5 h0 t h16
  exact c12152 h _x42 h19 _x23 h18 h11 _x40 _x33 h17 h0 h1 h9 _x29
theorem c13552 (_x42 : p true 5 6) (_x3 : p false 0 3) (_x10 : ¬ p false 1 5) (_x1 : ¬ p false 0 1) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : ¬ p false 0 2 := fun t => c13515 h t _x10 _x1 _x32 _x15 _x37 _x29 _x7
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c13532 h t _x10 _x1 _x32 _x15 _x37 _x29 _x7)
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c13550 h t _x3 h2 h1 _x10 h0 _x32 _x15 _x37 _x29 _x7)
  have h4 : ¬ p true 4 5 := fun t => c13524 h _x3 t h1 _x10 h0 _x32 _x15 _x37 _x29 _x7
  have h5 : p true 0 2 := Classical.byContradiction (fun t => c2 h h1 t)
  have h6 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h7 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h8 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h9 : p true 2 3 := Classical.byContradiction (fun t => c13551 h t _x42 h3 h4 _x3 h2 h5 _x10 _x1 _x15 _x37 _x29 _x7)
  have h10 : ¬ p true 0 3 := fun t => c355 h h7 t h9 h8 h6 _x42
  have h11 : ¬ p true 3 5 := fun t => c309 h h5 h0 _x32 _x42 t h9
  have h12 : ¬ p true 3 6 := fun t => c297 h h5 h0 h6 _x42 t h9
  have h13 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h12)
  have h14 : ¬ p false 2 4 := fun t => c698 h h3 _x3 h13 _x15 t h2
  have h15 : p true 2 4 := Classical.byContradiction (fun t => c13 h h14 t)
  have h16 : ¬ p true 0 4 := fun t => c475 h h7 t h15 h8 h6 _x42
  have h17 : ¬ p true 1 4 := fun t => c443 h h7 h5 h15 t h6 _x42
  have h18 : ¬ p true 4 6 := fun t => c417 h h5 h0 h6 _x42 t h15
  exact c1649 h h10 _x29 h11 h12 h16 h17 h4 h18
theorem c13553 (_x33 : ¬ p true 2 3) (_x42 : ¬ p true 5 6) (_x5 : p false 0 5) (_x40 : ¬ p true 4 5) (_x3 : p false 0 3) (_x19 : p false 4 5) (_x23 : p true 0 2) (_x31 : p true 1 5) (_x22 : p true 0 1) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h2 : ¬ p false 2 4 := fun t => c684 h _x5 _x3 h0 t _x15 h1
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c13 h h2 t)
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h5 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h6 : ¬ p false 1 4 := fun t => c800 h t h4 h5 _x15 h1 _x19
  have h7 : ¬ p false 0 4 := fun t => c680 h t _x3 h5 _x15 h1 _x19
  have h8 : ¬ p false 4 6 := fun t => c678 h _x5 _x3 h5 _x15 t _x19
  have h9 : p true 1 4 := Classical.byContradiction (fun t => c9 h h6 t)
  have h10 : p true 0 4 := Classical.byContradiction (fun t => c4 h h7 t)
  have h11 : p true 4 6 := Classical.byContradiction (fun t => c20 h h8 t)
  have h12 : ¬ p true 2 5 := fun t => c451 h _x27 _x23 t _x31 h9 h11
  have h13 : ¬ p true 0 5 := fun t => c491 h _x27 t _x31 _x28 h3 h11
  have h14 : p true 0 3 := Classical.byContradiction (fun t => c12207 h t _x40 _x42 _x37 h13 h12 h10 _x22 h11 _x28 _x29)
  have h15 : p true 3 6 := Classical.byContradiction (fun t => c1688 h _x29 _x33 _x37 t h13 h12 _x40 _x42)
  exact c247 h h10 h14 h15 _x32 _x28 h3
theorem c13554 (_x25 : p true 0 4) (_x33 : p true 2 3) (_x42 : ¬ p true 5 6) (_x5 : p false 0 5) (_x40 : ¬ p true 4 5) (_x3 : p false 0 3) (_x31 : p true 1 5) (_x22 : p true 0 1) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h2 : ¬ p false 2 4 := fun t => c684 h _x5 _x3 h0 t _x15 h1
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c13 h h2 t)
  have h4 : ¬ p true 2 5 := fun t => c479 h _x27 _x25 h3 t _x31 _x32
  have h5 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h4)
  have h6 : ¬ p false 4 6 := fun t => c688 h _x5 _x3 h0 t _x15 h5
  have h7 : p true 4 6 := Classical.byContradiction (fun t => c20 h h6 t)
  have h8 : ¬ p true 0 5 := fun t => c491 h _x27 t _x31 _x28 h3 h7
  have h9 : ¬ p true 0 3 := fun t => c187 h t _x22 _x32 h7 h3 _x33
  exact c12207 h h9 _x40 _x42 _x37 h8 h4 _x25 _x22 h7 _x28 _x29
theorem c13555 (_x18 : p false 3 6) (_x12 : ¬ p false 2 3) (_x4 : p false 0 4) (_x13 : ¬ p false 2 4) (_x21 : p false 5 6) (_x5 : p false 0 5) (_x2 : ¬ p false 0 2) (_x10 : ¬ p false 1 5) (_x1 : ¬ p false 0 1) (_x15 : p false 2 6) (_x16 : p false 3 4) (_x8 : p false 1 3) : False := by
  have h0 : ¬ p false 1 6 := fun t => c596 h _x5 _x4 _x16 _x8 t _x21
  have h1 : ¬ p false 2 5 := fun t => c720 h _x5 _x4 _x16 _x18 _x15 t
  have h2 : ¬ p false 1 4 := fun t => c588 h _x5 _x4 t _x8 _x18 _x21
  exact c1171 h _x1 h2 _x10 h0 _x2 _x12 _x13 h1
theorem c13556 (_x3 : p false 0 3) (_x10 : ¬ p false 1 5) (_x1 : ¬ p false 0 1) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c13532 h t _x10 _x1 _x32 _x15 _x37 _x29 _x7)
  have h1 : ¬ p false 0 2 := fun t => c13515 h t _x10 _x1 _x32 _x15 _x37 _x29 _x7
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h h1 t)
  have h3 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h5 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h6 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h8 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h9 : ¬ p true 4 5 := fun t => c13524 h _x3 t h1 _x10 h4 _x32 _x15 _x37 _x29 _x7
  have h10 : p false 0 5 := Classical.byContradiction (fun t => c13550 h t _x3 h0 h1 _x10 h4 _x32 _x15 _x37 _x29 _x7)
  have h11 : ¬ p true 5 6 := fun t => c13552 h t _x3 _x10 _x1 _x32 _x15 _x37 _x29 _x7
  have h12 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h11)
  have h13 : ¬ p false 2 4 := fun t => c684 h h10 _x3 h6 t _x15 h12
  have h14 : p true 2 4 := Classical.byContradiction (fun t => c13 h h13 t)
  have h15 : p true 2 3 := Classical.byContradiction (fun t => c13553 h t h11 h10 h9 _x3 h0 h2 h3 h4 _x32 _x15 h5 _x37 _x29 h8)
  have h16 : ¬ p true 0 4 := fun t => c13554 h t h15 h11 h10 h9 _x3 h3 h4 _x32 _x15 h5 _x37 _x29 h8
  have h17 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h16)
  have h18 : ¬ p false 1 6 := fun t => c596 h h10 h17 h6 h7 t h12
  have h19 : ¬ p false 2 3 := fun t => c680 h h17 _x3 t _x15 h12 h0
  have h20 : ¬ p false 3 6 := fun t => c13555 h t h19 h17 h13 h12 h10 h1 _x10 _x1 _x15 h6 h7
  have h21 : p true 3 6 := Classical.byContradiction (fun t => c18 h h20 t)
  have h22 : ¬ p true 1 4 := fun t => c167 h h5 h4 t h14 h15 h21
  have h23 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h22)
  have h24 : ¬ p false 0 6 := fun t => c550 h t _x3 h7 h23 h0 h12
  have h25 : ¬ p false 4 6 := fun t => c552 h h10 _x3 h7 h23 t h12
  exact c1586 h h1 _x7 h19 h13 h24 h18 h20 h25
theorem c13557 (_x25 : p true 0 4) (_x40 : ¬ p true 4 5) (_x42 : p true 5 6) (_x5 : ¬ p false 0 5) (_x3 : ¬ p false 0 3) (_x19 : p false 4 5) (_x2 : ¬ p false 0 2) (_x10 : ¬ p false 1 5) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : ¬ p true 3 5 := fun t => c321 h h0 h1 h2 _x32 _x42 t
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h3)
  have h5 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h6 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h7 : ¬ p true 2 3 := fun t => c355 h h6 h0 t h2 h5 _x42
  have h8 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h7)
  have h9 : ¬ p true 3 6 := fun t => c317 h h0 h1 h2 h5 _x42 t
  have h10 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h11 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h12 : ¬ p true 2 4 := fun t => c475 h h6 _x25 t h2 h5 _x42
  have h13 : ¬ p true 4 6 := fun t => c437 h _x25 h1 h2 h5 _x42 t
  have h14 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h12)
  have h15 : p true 1 4 := Classical.byContradiction (fun t => c1637 h _x29 h7 h3 h9 t h12 _x40 h13)
  have h16 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h13)
  have h17 : ¬ p false 1 6 := fun t => c814 h t h11 h4 _x19 h14 _x15
  have h18 : ¬ p true 2 5 := fun t => c467 h h6 _x25 h15 h2 t _x42
  have h19 : ¬ p false 0 6 := fun t => c12963 h _x42 h8 h15 _x10 _x32 _x15 _x25 _x19 _x2 h10 h16 _x7 h11 t
  have h20 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h18)
  exact c9421 h h17 _x7 _x5 h19 _x3 h8 _x15 h4 _x2 h20 _x19 h16
theorem c13558 (_x34 : ¬ p true 2 4) (_x25 : ¬ p true 0 4) (_x38 : ¬ p true 3 5) (_x39 : ¬ p true 3 6) (_x33 : ¬ p true 2 3) (_x40 : ¬ p true 4 5) (_x42 : p true 5 6) (_x26 : p true 0 5) (_x23 : p true 0 2) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p true 4 6 := Classical.byContradiction (fun t => c1638 h _x29 _x33 _x38 _x39 _x25 _x34 _x40 t)
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c1641 h _x29 _x33 _x38 _x39 _x25 t _x34 _x40)
  exact c433 h _x26 _x23 _x28 h1 h0 _x42
theorem c13559 (_x42 : p true 5 6) (_x5 : ¬ p false 0 5) (_x3 : ¬ p false 0 3) (_x19 : p false 4 5) (_x2 : ¬ p false 0 2) (_x10 : ¬ p false 1 5) (_x22 : p true 0 1) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h3 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h6 : ¬ p true 4 5 := fun t => c13523 h _x42 t h2 h3 _x22 _x32 h4 _x29 h5
  have h7 : ¬ p true 2 3 := fun t => c355 h h4 h1 t h5 h3 _x42
  have h8 : ¬ p true 3 6 := fun t => c317 h h1 h2 h5 h3 _x42 t
  have h9 : ¬ p true 3 5 := fun t => c321 h h1 h2 h5 _x32 _x42 t
  have h10 : ¬ p true 0 4 := fun t => c13557 h t h6 _x42 _x5 _x3 _x19 _x2 _x10 _x32 _x15 _x37 _x29 _x7
  have h11 : p true 2 4 := Classical.byContradiction (fun t => c13558 h t h10 h9 h8 h7 h6 _x42 h0 h2 _x29 h5)
  have h12 : ¬ p true 1 4 := fun t => c443 h h4 h2 h11 t h3 _x42
  have h13 : ¬ p true 4 6 := fun t => c417 h h2 _x22 h3 _x42 t h11
  exact c1639 h _x29 h7 h9 h8 h10 h12 h6 h13
theorem c13561 (_x11 : ¬ p false 1 6) (_x18 : p false 3 6) (_x25 : p true 0 4) (_x9 : ¬ p false 1 4) (_x12 : p false 2 3) (_x5 : ¬ p false 0 5) (_x3 : ¬ p false 0 3) (_x19 : p false 4 5) (_x2 : ¬ p false 0 2) (_x10 : ¬ p false 1 5) (_x15 : p false 2 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c873 h _x2 _x3 _x5 t _x7 _x9 _x10 _x11)
  have h4 : p false 0 4 := Classical.byContradiction (fun t => c883 h _x2 _x3 t _x5 _x7 _x9 _x10 _x11)
  have h5 : ¬ p false 2 5 := fun t => c722 h h3 h4 _x19 t _x12 _x18
  have h6 : ¬ p false 3 5 := fun t => c724 h h3 h4 _x19 t _x12 _x15
  have h7 : p true 2 5 := Classical.byContradiction (fun t => c14 h h5 t)
  have h8 : p true 3 5 := Classical.byContradiction (fun t => c17 h h6 t)
  exact c129 h _x25 h1 h8 h7 h2 h0
theorem c13562 (_x11 : p false 1 6) (_x25 : p true 0 4) (_x12 : p false 2 3) (_x21 : p false 5 6) (_x19 : p false 4 5) (_x31 : p true 1 5) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x27 : p true 0 6) (_x16 : p false 3 4) (_x8 : p false 1 3) : False := by
  have h0 : ¬ p false 2 5 := fun t => c806 h _x11 _x8 _x16 _x19 t _x15
  have h1 : ¬ p false 2 4 := fun t => c790 h _x11 _x8 _x12 t _x19 _x21
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h h0 t)
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c13 h h1 t)
  exact c479 h _x27 _x25 h3 h2 _x31 _x32
theorem c13563 (_x25 : p true 0 4) (_x12 : p false 2 3) (_x21 : p false 5 6) (_x5 : ¬ p false 0 5) (_x3 : ¬ p false 0 3) (_x19 : p false 4 5) (_x2 : ¬ p false 0 2) (_x10 : ¬ p false 1 5) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x27 : p true 0 6) (_x16 : p false 3 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 1 4 := fun t => c800 h t _x8 _x12 _x15 _x21 _x19
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : ¬ p false 1 6 := fun t => c13562 h t _x25 _x12 _x21 _x19 h2 _x32 _x15 _x27 _x16 _x8
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c873 h _x2 _x3 _x5 t _x7 h0 _x10 h4)
  have h6 : p false 0 4 := Classical.byContradiction (fun t => c883 h _x2 _x3 t _x5 _x7 h0 _x10 h4)
  have h7 : ¬ p false 3 6 := fun t => c13561 h h4 t _x25 h0 _x12 _x5 _x3 _x19 _x2 _x10 _x15 _x7
  have h8 : ¬ p false 3 5 := fun t => c724 h h5 h6 _x19 t _x12 _x15
  have h9 : p true 3 6 := Classical.byContradiction (fun t => c18 h h7 t)
  have h10 : p true 3 5 := Classical.byContradiction (fun t => c17 h h8 t)
  exact c315 h _x27 h1 h3 h2 h10 h9
theorem c13565 (_x11 : p false 1 6) (_x12 : p false 2 3) (_x21 : p false 5 6) (_x26 : p true 0 5) (_x19 : p false 4 5) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x27 : p true 0 6) (_x16 : p false 3 4) (_x8 : p false 1 3) : False := by
  have h0 : ¬ p false 1 4 := fun t => c800 h t _x8 _x12 _x15 _x21 _x19
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c9 h h0 t)
  have h2 : ¬ p false 2 5 := fun t => c806 h _x11 _x8 _x16 _x19 t _x15
  have h3 : ¬ p false 2 4 := fun t => c790 h _x11 _x8 _x12 t _x19 _x21
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c14 h h2 t)
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c13 h h3 t)
  exact c497 h _x27 _x26 h4 h5 h1 _x32
theorem c13566 (_x12 : p false 2 3) (_x21 : p false 5 6) (_x5 : ¬ p false 0 5) (_x3 : ¬ p false 0 3) (_x19 : p false 4 5) (_x2 : ¬ p false 0 2) (_x10 : ¬ p false 1 5) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x27 : p true 0 6) (_x16 : p false 3 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : ¬ p false 1 4 := fun t => c800 h t _x8 _x12 _x15 _x21 _x19
  have h4 : ¬ p true 0 4 := fun t => c13563 h t _x12 _x21 _x5 _x3 _x19 _x2 _x10 _x32 _x15 _x27 _x16 _x8 _x7
  have h5 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h4)
  have h6 : ¬ p false 1 6 := fun t => c13565 h t _x12 _x21 h0 _x19 _x32 _x15 _x27 _x16 _x8
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c873 h _x2 _x3 _x5 t _x7 h3 _x10 h6)
  have h8 : ¬ p false 2 5 := fun t => c714 h h7 h5 _x16 _x12 t _x21
  have h9 : ¬ p false 3 5 := fun t => c724 h h7 h5 _x19 t _x12 _x15
  have h10 : p true 2 5 := Classical.byContradiction (fun t => c14 h h8 t)
  have h11 : p true 3 5 := Classical.byContradiction (fun t => c17 h h9 t)
  exact c365 h _x27 h1 h11 h10 h2 _x32
theorem c13567 (_x5 : ¬ p false 0 5) (_x3 : ¬ p false 0 3) (_x19 : p false 4 5) (_x2 : ¬ p false 0 2) (_x10 : ¬ p false 1 5) (_x22 : p true 0 1) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h4 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h7 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h8 : ¬ p true 5 6 := fun t => c13559 h t _x5 _x3 _x19 _x2 _x10 _x22 _x32 _x15 _x37 _x29 _x7
  have h9 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h8)
  have h10 : ¬ p false 2 3 := fun t => c13566 h t h9 _x5 _x3 _x19 _x2 _x10 _x32 _x15 h3 h4 h5 _x7
  have h11 : p true 2 3 := Classical.byContradiction (fun t => c12 h h10 t)
  have h12 : ¬ p true 3 5 := fun t => c327 h h3 h1 h11 t h2 _x32
  have h13 : ¬ p true 2 5 := fun t => c359 h h3 h0 h11 t h2 _x32
  have h14 : ¬ p true 3 6 := fun t => c371 h h3 h7 h2 h6 h11 t
  have h15 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h12)
  have h16 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h13)
  have h17 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h14)
  have h18 : ¬ p false 1 6 := fun t => c806 h t h5 h4 _x19 h16 _x15
  have h19 : ¬ p false 1 4 := fun t => c820 h t h5 h17 _x15 h16 _x19
  have h20 : p false 0 6 := Classical.byContradiction (fun t => c873 h _x2 _x3 _x5 t _x7 h19 _x10 h18)
  have h21 : p false 0 4 := Classical.byContradiction (fun t => c883 h _x2 _x3 t _x5 _x7 h19 _x10 h18)
  exact c718 h h20 h21 h4 h15 h16 _x15
theorem c13568 (_x25 : p true 0 4) (_x38 : ¬ p true 3 5) (_x40 : ¬ p true 4 5) (_x42 : p true 5 6) (_x6 : ¬ p false 0 6) (_x33 : ¬ p true 2 3) (_x5 : p false 0 5) (_x3 : ¬ p false 0 3) (_x19 : p false 4 5) (_x2 : ¬ p false 0 2) (_x10 : ¬ p false 1 5) (_x15 : p false 2 6) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h4 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h5 : ¬ p true 3 6 := fun t => c317 h h4 h3 h1 h2 _x42 t
  have h6 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h5)
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h8 : ¬ p true 2 4 := fun t => c475 h _x27 _x25 t h1 h2 _x42
  have h9 : ¬ p true 4 6 := fun t => c437 h _x25 h3 h1 h2 _x42 t
  have h10 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h8)
  have h11 : p true 1 4 := Classical.byContradiction (fun t => c1637 h _x29 _x33 _x38 h5 t h8 _x40 h9)
  have h12 : ¬ p false 0 4 := fun t => c712 h _x5 t h10 _x15 h6 h0
  have h13 : ¬ p false 1 6 := fun t => c814 h t h7 h0 _x19 h10 _x15
  have h14 : ¬ p true 2 5 := fun t => c467 h _x27 _x25 h11 h1 t _x42
  have h15 : p false 1 4 := Classical.byContradiction (fun t => c878 h _x2 _x3 h12 _x6 _x7 t _x10 h13)
  have h16 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h14)
  exact c820 h h15 h7 h6 _x15 h16 _x19
theorem c13569 (_x42 : p true 5 6) (_x33 : ¬ p true 2 3) (_x3 : ¬ p false 0 3) (_x19 : p false 4 5) (_x2 : ¬ p false 0 2) (_x10 : ¬ p false 1 5) (_x22 : p true 0 1) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c13567 h t _x3 _x19 _x2 _x10 _x22 _x32 _x15 _x37 _x29 _x7)
  have h2 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h3 : ¬ p false 0 6 := fun t => c740 h t h1 _x19 h0 h2 _x15
  have h4 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h5 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h6 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h7 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h8 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h9 : ¬ p true 4 5 := fun t => c13523 h _x42 t h5 h6 _x22 _x32 h7 _x29 h8
  have h10 : ¬ p true 3 6 := fun t => c317 h h4 h5 h8 h6 _x42 t
  have h11 : ¬ p true 3 5 := fun t => c321 h h4 h5 h8 _x32 _x42 t
  have h12 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h10)
  have h13 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h11)
  have h14 : ¬ p true 0 4 := fun t => c13568 h t h11 h9 _x42 h3 _x33 h1 _x3 _x19 _x2 _x10 _x15 h7 _x29 _x7
  have h15 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h14)
  have h16 : ¬ p false 2 5 := fun t => c720 h h1 h15 h0 h12 _x15 t
  have h17 : ¬ p false 2 4 := fun t => c712 h h1 h15 t _x15 h12 h13
  have h18 : ¬ p false 4 6 := fun t => c726 h h1 h15 t _x15 h2 h13
  have h19 : p true 2 5 := Classical.byContradiction (fun t => c14 h h16 t)
  have h20 : p true 2 4 := Classical.byContradiction (fun t => c13 h h17 t)
  have h21 : p true 4 6 := Classical.byContradiction (fun t => c20 h h18 t)
  exact c407 h h7 _x22 h6 h19 h20 h21
theorem c13570 (_x33 : ¬ p true 2 3) (_x3 : ¬ p false 0 3) (_x19 : p false 4 5) (_x2 : ¬ p false 0 2) (_x10 : ¬ p false 1 5) (_x22 : p true 0 1) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 0 5 := Classical.byContradiction (fun t => c13567 h t _x3 _x19 _x2 _x10 _x22 _x32 _x15 _x37 _x29 _x7)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h5 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h6 : ¬ p false 0 6 := fun t => c740 h t h0 _x19 h3 h5 _x15
  have h7 : ¬ p true 5 6 := fun t => c13569 h t _x33 _x3 _x19 _x2 _x10 _x22 _x32 _x15 _x37 _x29 _x7
  have h8 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h7)
  have h9 : ¬ p false 1 4 := fun t => c800 h t h4 h5 _x15 h8 _x19
  have h10 : ¬ p false 0 4 := fun t => c716 h h0 t h3 h5 _x15 h8
  have h11 : p false 1 6 := Classical.byContradiction (fun t => c878 h _x2 _x3 h10 h6 _x7 h9 _x10 t)
  have h12 : p true 0 4 := Classical.byContradiction (fun t => c4 h h10 t)
  exact c13562 h h11 h12 h5 h8 _x19 h1 _x32 _x15 h2 h3 h4
theorem c13571 (_x25 : p true 0 4) (_x14 : p false 2 5) (_x17 : p false 3 5) (_x21 : p false 5 6) (_x33 : p true 2 3) (_x5 : p false 0 5) (_x24 : p true 0 3) (_x19 : p false 4 5) (_x2 : ¬ p false 0 2) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x27 : p true 0 6) (_x16 : p false 3 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 1 6 := fun t => c806 h t _x8 _x16 _x19 _x14 _x15
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : ¬ p true 4 6 := fun t => c237 h _x25 _x24 _x33 h2 _x32 t
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h3)
  have h5 : ¬ p false 1 4 := fun t => c812 h t _x8 _x17 _x14 _x15 h4
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c9 h h5 t)
  have h7 : ¬ p true 3 6 := fun t => c209 h _x25 h1 _x33 t _x32 h6
  have h8 : ¬ p true 2 4 := fun t => c239 h _x27 _x24 _x33 t h6 _x32
  have h9 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h7)
  have h10 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h8)
  have h11 : ¬ p false 0 6 := fun t => c732 h t _x5 _x14 h10 _x16 h9
  have h12 : p false 0 4 := Classical.byContradiction (fun t => c9473 h h0 _x21 h11 _x16 h10 t h9 _x15 _x7 _x17 _x2 _x14 _x19 h4)
  exact c720 h _x5 h12 _x16 h9 _x15 _x14
theorem c13572 (_x34 : ¬ p true 2 4) (_x26 : ¬ p true 0 5) (_x39 : p true 3 6) (_x25 : ¬ p true 0 4) (_x35 : ¬ p true 2 5) (_x38 : ¬ p true 3 5) (_x42 : ¬ p true 5 6) (_x24 : p true 0 3) (_x23 : p true 0 2) (_x37 : ¬ p true 3 4) (_x28 : p true 1 2) : False := by
  have h0 : p true 4 6 := Classical.byContradiction (fun t => c1793 h _x25 _x34 _x37 t _x26 _x35 _x38 _x42)
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c1808 h _x25 t _x34 _x37 _x26 _x35 _x38 _x42)
  exact c197 h _x24 _x23 _x28 h1 h0 _x39
theorem c13573 (_x10 : ¬ p false 1 5) (_x1 : ¬ p false 0 1) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h6 : ¬ p false 0 2 := fun t => c13515 h t _x10 _x1 _x32 _x15 _x37 _x29 _x7
  have h7 : p true 0 2 := Classical.byContradiction (fun t => c2 h h6 t)
  have h8 : p false 4 5 := Classical.byContradiction (fun t => c13532 h t _x10 _x1 _x32 _x15 _x37 _x29 _x7)
  have h9 : ¬ p false 0 3 := fun t => c13556 h t _x10 _x1 _x32 _x15 _x37 _x29 _x7
  have h10 : p true 0 3 := Classical.byContradiction (fun t => c3 h h9 t)
  have h11 : p false 0 5 := Classical.byContradiction (fun t => c13567 h t h9 h8 h6 _x10 h0 _x32 _x15 _x37 _x29 _x7)
  have h12 : p true 2 3 := Classical.byContradiction (fun t => c13570 h t h9 h8 h6 _x10 h0 _x32 _x15 _x37 _x29 _x7)
  have h13 : ¬ p true 5 6 := fun t => c355 h h1 h10 h12 h4 h5 t
  have h14 : ¬ p true 3 5 := fun t => c327 h h1 h7 h12 t h5 _x32
  have h15 : ¬ p true 2 5 := fun t => c359 h h1 h10 h12 t h5 _x32
  have h16 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h13)
  have h17 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h14)
  have h18 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h15)
  have h19 : ¬ p true 0 4 := fun t => c13571 h t h18 h17 h16 h12 h11 h10 h8 h6 _x32 _x15 h1 h2 h3 _x7
  have h20 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h19)
  have h21 : ¬ p false 3 6 := fun t => c720 h h11 h20 h2 t _x15 h18
  have h22 : p true 3 6 := Classical.byContradiction (fun t => c18 h h21 t)
  have h23 : ¬ p true 0 5 := fun t => c371 h h1 t h5 h4 h12 h22
  have h24 : p true 2 4 := Classical.byContradiction (fun t => c13572 h t h23 h22 h19 h15 h14 h13 h10 h7 _x37 h4)
  have h25 : ¬ p true 1 4 := fun t => c213 h h10 h7 h24 t _x32 h22
  have h26 : ¬ p true 4 6 := fun t => c187 h h10 h0 _x32 t h24 h12
  exact c1798 h h19 h25 _x37 h26 h23 h15 h14 h13
theorem c13574 (_x25 : p true 0 4) (_x2 : p false 0 2) (_x42 : p true 5 6) (_x40 : p true 4 5) (_x26 : p true 0 5) (_x3 : p false 0 3) (_x10 : p false 1 5) (_x22 : p true 0 1) (_x32 : p true 1 6) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 2 4 := fun t => c501 h _x27 _x26 _x40 t _x28 _x32
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h2 : ¬ p true 0 2 := fun t => c441 h _x25 t _x28 _x32 _x42 _x40
  have h3 : ¬ p true 2 5 := fun t => c485 h _x27 _x25 _x40 t _x28 _x32
  have h4 : ¬ p true 2 6 := fun t => c393 h _x25 _x22 _x28 t _x42 _x40
  have h5 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h3)
  have h6 : ¬ p false 1 4 := fun t => c100 h _x3 _x2 h5 _x10 t h1
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c9 h h6 t)
  have h8 : p true 0 3 := Classical.byContradiction (fun t => c13465 h t h7 h2 h4 h3 h0 _x40 _x22 _x27 _x37 _x29)
  have h9 : ¬ p true 3 5 := fun t => c577 h _x25 h8 t _x42 _x32 h7
  have h10 : ¬ p true 3 6 := fun t => c579 h _x26 h8 t _x32 h7 _x40
  exact c1442 h h2 h0 h3 h4 _x29 _x37 h9 h10
theorem c13575 (_x2 : p false 0 2) (_x19 : ¬ p false 4 5) (_x5 : ¬ p false 0 5) (_x3 : p false 0 3) (_x1 : ¬ p false 0 1) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c13573 h t _x1 _x32 _x15 _x37 _x29 _x7)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h5 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h6 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h7 : ¬ p true 2 4 := fun t => c501 h h5 h4 h6 t h3 _x32
  have h8 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h7)
  have h9 : ¬ p false 5 6 := fun t => c804 h h0 h1 h2 h8 _x15 t
  have h10 : p true 5 6 := Classical.byContradiction (fun t => c21 h h9 t)
  have h11 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h12 : ¬ p true 0 4 := fun t => c13574 h t _x2 h10 h6 h4 _x3 h0 h11 _x32 h5 _x37 _x29 h3
  have h13 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h12)
  have h14 : ¬ p false 1 6 := fun t => c218 h h13 _x2 _x15 t h1 h2
  have h15 : ¬ p false 2 5 := fun t => c112 h h13 _x3 h1 h0 t h8
  exact c13469 h h15 h9 _x5 h14 _x3 _x19 _x2 _x1 _x15 h5 h1 _x7
theorem c13576 (_x33 : ¬ p true 2 3) (_x30 : ¬ p true 1 4) (_x25 : ¬ p true 0 4) (_x41 : ¬ p true 4 6) (_x23 : p true 0 2) (_x42 : p true 5 6) (_x34 : ¬ p true 2 4) (_x26 : p true 0 5) (_x10 : p false 1 5) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h2 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h3 : ¬ p false 3 5 := fun t => c846 h _x10 h0 h1 _x15 h2 t
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h h3 t)
  have h5 : ¬ p true 0 3 := fun t => c321 h t _x23 _x28 _x32 _x42 h4
  have h6 : ¬ p true 3 6 := fun t => c319 h _x26 _x23 _x28 _x32 t h4
  exact c1655 h h5 _x29 _x33 h6 _x25 _x30 _x34 _x41
theorem c13577 (_x19 : ¬ p false 4 5) (_x5 : ¬ p false 0 5) (_x3 : p false 0 3) (_x1 : ¬ p false 0 1) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c13573 h t _x1 _x32 _x15 _x37 _x29 _x7)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h4 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h7 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h8 : ¬ p true 2 4 := fun t => c501 h h3 h0 h7 t h6 _x32
  have h9 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h8)
  have h10 : ¬ p false 5 6 := fun t => c804 h h1 h5 h4 h9 _x15 t
  have h11 : p true 5 6 := Classical.byContradiction (fun t => c21 h h10 t)
  have h12 : ¬ p false 0 2 := fun t => c13575 h t _x19 _x5 _x3 _x1 _x32 _x15 _x37 _x29 _x7
  have h13 : p true 0 2 := Classical.byContradiction (fun t => c2 h h12 t)
  have h14 : ¬ p true 4 6 := fun t => c439 h h0 h13 h6 _x32 t h7
  have h15 : ¬ p true 0 4 := fun t => c441 h t h13 h6 _x32 h11 h7
  have h16 : ¬ p true 1 4 := fun t => c431 h h3 h13 h6 t h7 h11
  have h17 : p true 2 3 := Classical.byContradiction (fun t => c13576 h t h16 h15 h14 h13 h11 h8 h0 h1 _x32 _x15 _x29 h6)
  have h18 : ¬ p true 3 5 := fun t => c309 h h13 h2 _x32 h11 t h17
  have h19 : ¬ p true 0 3 := fun t => c357 h h0 t h17 h6 _x32 h11
  have h20 : ¬ p true 3 6 := fun t => c265 h h0 h2 h6 h17 t h11
  exact c1650 h h19 _x29 h18 h20 h15 h16 h8 h14
theorem c13578 (_x2 : p false 0 2) (_x19 : p false 4 5) (_x5 : ¬ p false 0 5) (_x3 : p false 0 3) (_x10 : p false 1 5) (_x1 : ¬ p false 0 1) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x16 : p false 3 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : ¬ p false 2 4 := fun t => c96 h _x3 _x2 t _x19 _x10 _x8
  have h4 : ¬ p false 5 6 := fun t => c344 h _x3 _x2 _x15 t _x10 _x8
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c13 h h3 t)
  have h6 : p true 5 6 := Classical.byContradiction (fun t => c21 h h4 t)
  have h7 : ¬ p true 0 4 := fun t => c477 h h0 t h5 h2 _x32 h6
  have h8 : ¬ p true 4 6 := fun t => c385 h h0 h1 h2 h5 t h6
  have h9 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h7)
  have h10 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h8)
  have h11 : ¬ p false 1 6 := fun t => c218 h h9 _x2 _x15 t _x8 _x16
  have h12 : ¬ p false 2 5 := fun t => c98 h h9 _x2 t _x10 _x8 _x16
  exact c13496 h h10 h12 h11 _x5 h4 _x3 _x19 _x2 _x1 _x15 _x8 _x7
theorem c13579 (_x25 : p true 0 4) (_x42 : p true 5 6) (_x2 : ¬ p false 0 2) (_x19 : p false 4 5) (_x5 : ¬ p false 0 5) (_x3 : p false 0 3) (_x10 : p false 1 5) (_x1 : ¬ p false 0 1) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x16 : p false 3 4) (_x8 : p false 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : ¬ p true 2 4 := fun t => c477 h h1 _x25 t _x28 _x32 _x42
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h3)
  have h5 : ¬ p false 5 6 := fun t => c804 h _x10 _x8 _x16 h4 _x15 t
  have h6 : ¬ p false 3 6 := fun t => c818 h _x10 _x8 t _x15 h4 _x19
  have h7 : p true 3 6 := Classical.byContradiction (fun t => c18 h h6 t)
  have h8 : ¬ p true 3 5 := fun t => c319 h h1 h0 _x28 _x32 h7 t
  have h9 : ¬ p true 2 3 := fun t => c265 h h1 h2 _x28 t h7 _x42
  have h10 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h8)
  have h11 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h9)
  have h12 : ¬ p false 1 6 := fun t => c856 h t _x10 h10 _x16 h4 _x15
  have h13 : ¬ p false 4 6 := fun t => c798 h _x10 _x8 h11 _x15 t _x19
  have h14 : p true 4 6 := Classical.byContradiction (fun t => c20 h h13 t)
  have h15 : p false 0 4 := Classical.byContradiction (fun t => c1123 h _x1 _x2 t _x5 h12 h6 h13 h5)
  have h16 : ¬ p true 2 5 := fun t => c389 h _x25 h2 _x28 t _x42 h14
  have h17 : ¬ p false 2 5 := fun t => c112 h h15 _x3 _x8 _x10 t h4
  exact c14 h h17 h16
theorem c13580 (_x33 : ¬ p true 2 3) (_x25 : ¬ p true 0 4) (_x42 : p true 5 6) (_x23 : p true 0 2) (_x19 : p false 4 5) (_x26 : p true 0 5) (_x3 : p false 0 3) (_x10 : p false 1 5) (_x22 : p true 0 1) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h3 : ¬ p false 4 6 := fun t => c798 h _x10 h1 h2 _x15 t _x19
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c20 h h3 t)
  have h5 : ¬ p true 4 5 := fun t => c439 h _x26 _x23 _x28 _x32 h4 t
  have h6 : ¬ p true 2 4 := fun t => c385 h _x26 _x22 _x28 t h4 _x42
  have h7 : ¬ p true 1 4 := fun t => c433 h _x26 _x23 _x28 t h4 _x42
  have h8 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h6)
  have h9 : ¬ p false 3 6 := fun t => c818 h _x10 h1 t _x15 h8 _x19
  have h10 : ¬ p false 2 5 := fun t => c112 h h0 _x3 h1 _x10 t h8
  have h11 : p true 3 6 := Classical.byContradiction (fun t => c18 h h9 t)
  have h12 : p true 2 5 := Classical.byContradiction (fun t => c14 h h10 t)
  have h13 : ¬ p true 3 5 := fun t => c319 h _x26 _x23 _x28 _x32 h11 t
  have h14 : ¬ p true 0 3 := fun t => c367 h _x26 t h11 _x32 _x28 h12
  exact c1661 h h14 _x29 _x33 h13 _x25 h7 h6 h5
theorem c13581 (_x42 : p true 5 6) (_x2 : ¬ p false 0 2) (_x19 : p false 4 5) (_x5 : ¬ p false 0 5) (_x3 : p false 0 3) (_x10 : p false 1 5) (_x1 : ¬ p false 0 1) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x27 : p true 0 6) (_x16 : p false 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : ¬ p true 0 4 := fun t => c13579 h t _x42 _x2 _x19 _x5 _x3 _x10 _x1 _x32 _x15 _x16 h3 _x28
  have h5 : p true 2 3 := Classical.byContradiction (fun t => c13580 h t h4 _x42 h0 _x19 h1 _x3 _x10 h2 _x32 _x15 _x29 _x28)
  have h6 : ¬ p true 3 5 := fun t => c309 h h0 h2 _x32 _x42 t h5
  have h7 : ¬ p true 0 3 := fun t => c357 h h1 t h5 _x28 _x32 _x42
  have h8 : ¬ p true 3 6 := fun t => c265 h h1 h2 _x28 h5 t _x42
  have h9 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h8)
  have h10 : ¬ p false 2 4 := fun t => c818 h _x10 h3 h9 _x15 t _x19
  have h11 : p true 2 4 := Classical.byContradiction (fun t => c13 h h10 t)
  have h12 : ¬ p true 4 5 := fun t => c383 h _x27 h2 _x28 h11 t _x42
  have h13 : ¬ p true 4 6 := fun t => c385 h h1 h2 _x28 h11 t _x42
  have h14 : ¬ p true 1 4 := fun t => c445 h h1 h0 h11 t _x32 _x42
  exact c1649 h h7 _x29 h6 h8 h4 h14 h12 h13
theorem c13582 (_x33 : ¬ p true 2 3) (_x25 : p true 0 4) (_x42 : ¬ p true 5 6) (_x19 : p false 4 5) (_x26 : p true 0 5) (_x10 : p false 1 5) (_x22 : p true 0 1) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h2 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h3 : ¬ p false 2 4 := fun t => c804 h _x10 h0 h1 t _x15 h2
  have h4 : p true 2 4 := Classical.byContradiction (fun t => c13 h h3 t)
  have h5 : ¬ p true 4 5 := fun t => c501 h _x27 _x26 t h4 _x28 _x32
  have h6 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h7 : ¬ p false 4 6 := fun t => c798 h _x10 h0 h6 _x15 t _x19
  have h8 : p true 4 6 := Classical.byContradiction (fun t => c20 h h7 t)
  have h9 : ¬ p true 2 5 := fun t => c487 h _x26 _x25 h8 _x32 _x28 t
  have h10 : ¬ p true 1 5 := fun t => c491 h _x27 _x26 t _x28 h4 h8
  have h11 : p true 3 6 := Classical.byContradiction (fun t => c1687 h _x29 _x33 _x37 t h10 h9 h5 _x42)
  have h12 : p true 0 3 := Classical.byContradiction (fun t => c12295 h t _x42 h9 h10 _x25 _x37 h5 _x22 h8 _x28 _x29)
  exact c247 h _x25 h12 h11 _x32 _x28 h4
theorem c13583 (_x41 : p true 4 6) (_x24 : ¬ p true 0 3) (_x25 : p true 0 4) (_x34 : p true 2 4) (_x42 : ¬ p true 5 6) (_x26 : p true 0 5) (_x22 : p true 0 1) (_x32 : p true 1 6) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 4 5 := fun t => c501 h _x27 _x26 t _x34 _x28 _x32
  have h1 : ¬ p true 2 5 := fun t => c487 h _x26 _x25 _x41 _x32 _x28 t
  have h2 : ¬ p true 1 5 := fun t => c491 h _x27 _x26 t _x28 _x34 _x41
  exact c12295 h _x24 _x42 h1 h2 _x25 _x37 h0 _x22 _x41 _x28 _x29
theorem c13584 (_x20 : p false 4 6) (_x21 : p false 5 6) (_x19 : p false 4 5) (_x5 : ¬ p false 0 5) (_x3 : p false 0 3) (_x10 : p false 1 5) (_x1 : ¬ p false 0 1) (_x15 : p false 2 6) (_x16 : p false 3 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 2 4 := fun t => c804 h _x10 _x8 _x16 t _x15 _x21
  have h1 : ¬ p false 2 5 := fun t => c808 h _x10 _x8 _x16 _x20 _x15 t
  have h2 : ¬ p false 2 3 := fun t => c798 h _x10 _x8 t _x15 _x20 _x19
  have h3 : ¬ p false 0 4 := fun t => c556 h t _x3 _x8 _x10 _x21 _x20
  have h4 : ¬ p false 0 6 := fun t => c554 h t _x3 _x8 _x10 _x19 _x20
  exact c921 h _x1 h3 _x5 h4 _x7 h2 h0 h1
theorem c13585 (_x25 : p true 0 4) (_x41 : p true 4 6) (_x42 : ¬ p true 5 6) (_x19 : p false 4 5) (_x26 : p true 0 5) (_x10 : p false 1 5) (_x22 : p true 0 1) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h2 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h3 : ¬ p false 2 4 := fun t => c804 h _x10 h0 h1 t _x15 h2
  have h4 : p true 2 4 := Classical.byContradiction (fun t => c13 h h3 t)
  have h5 : ¬ p true 1 5 := fun t => c491 h _x27 _x26 t _x28 h4 _x41
  have h6 : ¬ p true 4 5 := fun t => c501 h _x27 _x26 t h4 _x28 _x32
  have h7 : p true 2 3 := Classical.byContradiction (fun t => c13582 h t _x25 _x42 _x19 _x26 _x10 _x22 _x32 _x15 _x27 _x37 _x29 _x28)
  have h8 : ¬ p true 0 3 := fun t => c187 h t _x22 _x32 _x41 h4 h7
  have h9 : ¬ p true 2 5 := fun t => c487 h _x26 _x25 _x41 _x32 _x28 t
  exact c12295 h h8 _x42 h9 h5 _x25 _x37 h6 _x22 _x41 _x28 _x29
theorem c13586 (_x5 : ¬ p false 0 5) (_x3 : p false 0 3) (_x1 : ¬ p false 0 1) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c13573 h t _x1 _x32 _x15 _x37 _x29 _x7)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h6 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h7 : p false 4 5 := Classical.byContradiction (fun t => c13577 h t _x5 _x3 _x1 _x32 _x15 _x37 _x29 _x7)
  have h8 : ¬ p false 0 2 := fun t => c13578 h t h7 _x5 _x3 h0 _x1 _x32 _x15 h3 h4 _x7
  have h9 : ¬ p true 5 6 := fun t => c13581 h t h8 h7 _x5 _x3 h0 _x1 _x32 _x15 h2 h3 _x29 h5
  have h10 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h9)
  have h11 : ¬ p false 2 4 := fun t => c804 h h0 h4 h3 t _x15 h10
  have h12 : p true 2 4 := Classical.byContradiction (fun t => c13 h h11 t)
  have h13 : ¬ p false 4 6 := fun t => c13584 h t h10 h7 _x5 _x3 h0 _x1 _x15 h3 h4 _x7
  have h14 : p true 4 6 := Classical.byContradiction (fun t => c20 h h13 t)
  have h15 : ¬ p true 0 4 := fun t => c13585 h t h14 h9 h7 h6 h0 h1 _x32 _x15 h2 _x37 _x29 h5
  have h16 : ¬ p true 2 5 := fun t => c423 h h6 h1 _x32 h14 h12 t
  have h17 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h15)
  have h18 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h16)
  have h19 : ¬ p false 0 6 := fun t => c594 h t h17 h3 h4 h0 h10
  have h20 : ¬ p false 1 6 := fun t => c560 h h17 _x3 h4 t h10 h7
  have h21 : ¬ p false 2 3 := fun t => c680 h h17 _x3 t _x15 h10 h7
  have h22 : ¬ p false 3 6 := fun t => c700 h h17 _x3 t _x15 h18 h7
  exact c1586 h h8 _x7 h21 h11 h19 h20 h22 h13
theorem c13587 (_x42 : p true 5 6) (_x40 : p true 4 5) (_x5 : p false 0 5) (_x3 : p false 0 3) (_x10 : p false 1 5) (_x22 : p true 0 1) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x27 : p true 0 6) (_x16 : p false 3 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : ¬ p true 2 4 := fun t => c383 h _x27 _x22 h0 t _x40 _x42
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h1)
  have h3 : ¬ p false 0 2 := fun t => c94 h _x5 t h2 _x16 _x8 _x10
  have h4 : ¬ p false 5 6 := fun t => c804 h _x10 _x8 _x16 h2 _x15 t
  have h5 : p true 0 2 := Classical.byContradiction (fun t => c2 h h3 t)
  have h6 : ¬ p true 0 4 := fun t => c441 h t h5 h0 _x32 _x42 _x40
  have h7 : ¬ p true 1 4 := fun t => c431 h _x27 h5 h0 t _x40 _x42
  have h8 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h6)
  have h9 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h7)
  have h10 : ¬ p false 1 6 := fun t => c480 h _x5 h8 h2 _x15 t _x10
  have h11 : ¬ p false 2 3 := fun t => c136 h _x5 h8 h2 t _x8 _x10
  have h12 : ¬ p false 2 5 := fun t => c112 h h8 _x3 _x8 _x10 t h2
  have h13 : ¬ p false 0 6 := fun t => c492 h t _x5 _x10 h9 h2 _x15
  have h14 : p false 4 6 := Classical.byContradiction (fun t => c1579 h h3 _x7 h11 h12 h13 h10 t h4)
  have h15 : p false 3 6 := Classical.byContradiction (fun t => c1580 h h3 _x7 h11 h12 h13 h10 t h4)
  exact c582 h _x5 _x3 h15 h14 h9 _x10
theorem c13588 (_x33 : ¬ p true 2 3) (_x35 : ¬ p true 2 5) (_x25 : p true 0 4) (_x31 : ¬ p true 1 5) (_x26 : ¬ p true 0 5) (_x34 : p true 2 4) (_x42 : ¬ p true 5 6) (_x32 : p true 1 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 3 := Classical.byContradiction (fun t => c1710 h t _x29 _x33 _x37 _x26 _x31 _x35 _x42)
  have h1 : p true 3 6 := Classical.byContradiction (fun t => c1690 h _x29 _x33 _x37 t _x26 _x31 _x35 _x42)
  exact c247 h _x25 h0 h1 _x32 _x28 _x34
theorem c13589 (_x25 : p true 0 4) (_x31 : ¬ p true 1 5) (_x42 : ¬ p true 5 6) (_x40 : p true 4 5) (_x10 : p false 1 5) (_x22 : p true 0 1) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h2 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h3 : ¬ p false 2 4 := fun t => c804 h _x10 h0 h1 t _x15 h2
  have h4 : p true 2 4 := Classical.byContradiction (fun t => c13 h h3 t)
  have h5 : ¬ p true 0 5 := fun t => c501 h _x27 t _x40 h4 _x28 _x32
  have h6 : ¬ p true 2 5 := fun t => c485 h _x27 _x25 _x40 t _x28 _x32
  have h7 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h6)
  have h8 : ¬ p false 4 6 := fun t => c808 h _x10 h0 h1 t _x15 h7
  have h9 : p true 4 6 := Classical.byContradiction (fun t => c20 h h8 t)
  have h10 : p true 2 3 := Classical.byContradiction (fun t => c13588 h t h6 _x25 _x31 h5 h4 _x42 _x32 _x37 _x29 _x28)
  have h11 : ¬ p true 3 6 := fun t => c183 h _x25 _x22 _x32 t h10 h4
  have h12 : ¬ p true 0 3 := fun t => c187 h t _x22 _x32 h9 h4 h10
  exact c1700 h h12 _x29 _x37 h11 h5 _x31 h6 _x42
theorem c13590 (_x40 : p true 4 5) (_x3 : p false 0 3) (_x1 : ¬ p false 0 1) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 0 5 := Classical.byContradiction (fun t => c13586 h t _x3 _x1 _x32 _x15 _x37 _x29 _x7)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c13573 h t _x1 _x32 _x15 _x37 _x29 _x7)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h4 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h7 : ¬ p true 5 6 := fun t => c13587 h t _x40 h0 _x3 h1 h2 _x32 _x15 h3 h4 h5 _x7
  have h8 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h7)
  have h9 : ¬ p false 2 4 := fun t => c804 h h1 h5 h4 t _x15 h8
  have h10 : ¬ p false 0 2 := fun t => c344 h _x3 t _x15 h8 h1 h5
  have h11 : p true 2 4 := Classical.byContradiction (fun t => c13 h h9 t)
  have h12 : p true 0 2 := Classical.byContradiction (fun t => c2 h h10 t)
  have h13 : ¬ p true 1 5 := fun t => c447 h h3 h12 h11 _x40 t _x32
  have h14 : ¬ p true 0 4 := fun t => c13589 h t h13 h7 _x40 h1 h2 _x32 _x15 h3 _x37 _x29 h6
  have h15 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h14)
  have h16 : ¬ p false 4 6 := fun t => c556 h h15 _x3 h5 h1 h8 t
  have h17 : ¬ p false 0 6 := fun t => c594 h t h15 h4 h5 h1 h8
  have h18 : ¬ p false 1 6 := fun t => c596 h h0 h15 h4 h5 t h8
  have h19 : ¬ p false 2 3 := fun t => c716 h h0 h15 h4 t _x15 h8
  have h20 : p true 4 6 := Classical.byContradiction (fun t => c20 h h16 t)
  have h21 : p false 3 6 := Classical.byContradiction (fun t => c1586 h h10 _x7 h19 h9 h17 h18 t h16)
  have h22 : ¬ p true 2 5 := fun t => c387 h h3 h2 h6 t _x40 h20
  have h23 : ¬ p false 2 5 := fun t => c720 h h0 h15 h4 h21 _x15 t
  exact c14 h h23 h22
theorem c13591 (_x25 : p true 0 4) (_x39 : p true 3 6) (_x34 : p true 2 4) (_x42 : p true 5 6) (_x40 : ¬ p true 4 5) (_x22 : p true 0 1) (_x32 : p true 1 6) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 0 5 := fun t => c477 h t _x25 _x34 _x28 _x32 _x42
  have h1 : ¬ p true 2 5 := fun t => c427 h _x25 _x22 _x32 _x42 t _x34
  have h2 : ¬ p true 1 5 := fun t => c475 h _x27 _x25 _x34 _x28 t _x42
  have h3 : ¬ p true 2 3 := fun t => c183 h _x25 _x22 _x32 _x39 t _x34
  have h4 : ¬ p true 0 3 := fun t => c247 h _x25 t _x39 _x32 _x28 _x34
  exact c1711 h h4 _x29 h3 _x37 h0 h2 h1 _x40
theorem c13592 (_x2 : p false 0 2) (_x42 : p true 5 6) (_x3 : p false 0 3) (_x1 : ¬ p false 0 1) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p true 4 5 := fun t => c13590 h t _x3 _x1 _x32 _x15 _x37 _x29 _x7
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h0)
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c13586 h t _x3 _x1 _x32 _x15 _x37 _x29 _x7)
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c13573 h t _x1 _x32 _x15 _x37 _x29 _x7)
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h5 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h6 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h8 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h9 : ¬ p false 2 4 := fun t => c96 h _x3 _x2 t h1 h3 h7
  have h10 : ¬ p false 5 6 := fun t => c344 h _x3 _x2 _x15 t h3 h7
  have h11 : ¬ p false 3 6 := fun t => c342 h h2 _x2 _x15 t h7 h3
  have h12 : p true 2 4 := Classical.byContradiction (fun t => c13 h h9 t)
  have h13 : p true 3 6 := Classical.byContradiction (fun t => c18 h h11 t)
  have h14 : ¬ p true 0 4 := fun t => c13591 h t h13 h12 _x42 h0 h4 _x32 h5 _x37 _x29 h8
  have h15 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h14)
  have h16 : ¬ p false 2 3 := fun t => c84 h h15 _x2 t h7 h3 h1
  have h17 : ¬ p false 1 6 := fun t => c218 h h15 _x2 _x15 t h7 h6
  have h18 : ¬ p false 2 5 := fun t => c98 h h15 _x2 t h3 h7 h6
  have h19 : p false 4 6 := Classical.byContradiction (fun t => c1562 h _x7 h16 h9 h18 h17 h11 t h10)
  have h20 : p false 0 6 := Classical.byContradiction (fun t => c1565 h _x7 h16 h9 h18 t h17 h11 h10)
  exact c554 h h20 _x3 h7 h3 h1 h19
theorem c13593 (_x26 : p true 0 5) (_x13 : p false 2 4) (_x23 : p true 0 2) (_x42 : p true 5 6) (_x19 : p false 4 5) (_x5 : p false 0 5) (_x3 : p false 0 3) (_x10 : p false 1 5) (_x22 : p true 0 1) (_x15 : p false 2 6) (_x8 : p false 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p false 3 6 := fun t => c818 h _x10 _x8 t _x15 _x13 _x19
  have h1 : p true 3 6 := Classical.byContradiction (fun t => c18 h h0 t)
  have h2 : ¬ p true 2 3 := fun t => c265 h _x26 _x22 _x28 t h1 _x42
  have h3 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h2)
  have h4 : ¬ p false 4 6 := fun t => c798 h _x10 _x8 h3 _x15 t _x19
  have h5 : ¬ p false 1 4 := fun t => c118 h _x5 _x3 h3 _x13 t _x10
  have h6 : p true 4 6 := Classical.byContradiction (fun t => c20 h h4 t)
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c9 h h5 t)
  exact c433 h _x26 _x23 _x28 h7 h6 _x42
theorem c13594 (_x33 : ¬ p true 2 3) (_x13 : p false 2 4) (_x25 : p true 0 4) (_x23 : p true 0 2) (_x42 : p true 5 6) (_x40 : ¬ p true 4 5) (_x5 : p false 0 5) (_x3 : p false 0 3) (_x10 : p false 1 5) (_x22 : p true 0 1) (_x15 : p false 2 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h2 : ¬ p true 0 5 := fun t => c13593 h t _x13 _x23 _x42 h1 _x5 _x3 _x10 _x22 _x15 h0 _x28
  have h3 : ¬ p false 3 6 := fun t => c818 h _x10 h0 t _x15 _x13 h1
  have h4 : p true 3 6 := Classical.byContradiction (fun t => c18 h h3 t)
  have h5 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h6 : ¬ p false 4 6 := fun t => c798 h _x10 h0 h5 _x15 t h1
  have h7 : ¬ p false 1 4 := fun t => c118 h _x5 _x3 h5 _x13 t _x10
  have h8 : p true 4 6 := Classical.byContradiction (fun t => c20 h h6 t)
  have h9 : p true 1 4 := Classical.byContradiction (fun t => c9 h h7 t)
  have h10 : ¬ p true 1 5 := fun t => c437 h _x25 _x23 _x28 t _x42 h8
  have h11 : ¬ p true 2 5 := fun t => c389 h _x25 _x22 _x28 t _x42 h8
  have h12 : ¬ p true 0 3 := fun t => c197 h t _x23 _x28 h9 h8 h4
  exact c1711 h h12 _x29 _x33 _x37 h2 h10 h11 _x40
theorem c13595 (_x13 : p false 2 4) (_x25 : p true 0 4) (_x2 : ¬ p false 0 2) (_x42 : p true 5 6) (_x40 : ¬ p true 4 5) (_x5 : p false 0 5) (_x3 : p false 0 3) (_x10 : p false 1 5) (_x22 : p true 0 1) (_x15 : p false 2 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h6 : ¬ p false 5 6 := fun t => c804 h _x10 h4 h3 _x13 _x15 t
  have h7 : ¬ p false 3 6 := fun t => c818 h _x10 h4 t _x15 _x13 h1
  have h8 : p true 3 6 := Classical.byContradiction (fun t => c18 h h7 t)
  have h9 : p true 2 3 := Classical.byContradiction (fun t => c13594 h t _x13 _x25 h0 _x42 _x40 _x5 _x3 _x10 _x22 _x15 _x37 _x29 h5)
  have h10 : ¬ p true 3 5 := fun t => c263 h h2 _x22 h5 h9 t _x42
  have h11 : ¬ p true 4 6 := fun t => c145 h _x25 _x22 h5 h9 h8 t
  have h12 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h10)
  have h13 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h11)
  have h14 : ¬ p false 0 6 := fun t => c736 h t _x5 h12 h3 _x13 _x15
  have h15 : ¬ p false 1 6 := fun t => c856 h t _x10 h12 h3 _x13 _x15
  have h16 : ¬ p false 2 5 := fun t => c688 h _x5 _x3 h3 h13 _x15 t
  have h17 : ¬ p false 2 3 := fun t => c678 h _x5 _x3 t _x15 h13 h1
  exact c1580 h _x2 _x7 h17 h16 h14 h15 h7 h6
theorem c13596 (_x25 : p true 0 4) (_x42 : p true 5 6) (_x3 : p false 0 3) (_x1 : ¬ p false 0 1) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 0 2 := fun t => c13592 h t _x42 _x3 _x1 _x32 _x15 _x37 _x29 _x7
  have h1 : ¬ p true 4 5 := fun t => c13590 h t _x3 _x1 _x32 _x15 _x37 _x29 _x7
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c13586 h t _x3 _x1 _x32 _x15 _x37 _x29 _x7)
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c13573 h t _x1 _x32 _x15 _x37 _x29 _x7)
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h5 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h6 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h8 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h9 : ¬ p false 2 4 := fun t => c13595 h t _x25 h0 _x42 h1 h2 _x3 h3 h4 _x15 _x37 _x29 _x7
  have h10 : p true 2 4 := Classical.byContradiction (fun t => c13 h h9 t)
  have h11 : ¬ p true 0 5 := fun t => c477 h t _x25 h10 h8 _x32 _x42
  have h12 : ¬ p true 2 5 := fun t => c427 h _x25 h4 _x32 _x42 t h10
  have h13 : ¬ p true 1 5 := fun t => c475 h h5 _x25 h10 h8 t _x42
  have h14 : ¬ p true 3 6 := fun t => c13591 h _x25 t h10 _x42 h1 h4 _x32 h5 _x37 _x29 h8
  have h15 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h12)
  have h16 : p true 0 3 := Classical.byContradiction (fun t => c1701 h t _x29 _x37 h14 h11 h13 h12 h1)
  have h17 : p true 2 3 := Classical.byContradiction (fun t => c1691 h _x29 t _x37 h14 h11 h13 h12 h1)
  have h18 : ¬ p false 4 6 := fun t => c808 h h3 h7 h6 t _x15 h15
  have h19 : ¬ p true 4 6 := fun t => c237 h _x25 h16 h17 h8 _x32 t
  exact c20 h h18 h19
theorem c13597 (_x13 : p false 2 4) (_x4 : p false 0 4) (_x2 : ¬ p false 0 2) (_x19 : p false 4 5) (_x5 : p false 0 5) (_x3 : p false 0 3) (_x10 : p false 1 5) (_x15 : p false 2 6) (_x16 : p false 3 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 5 6 := fun t => c804 h _x10 _x8 _x16 _x13 _x15 t
  have h1 : ¬ p false 3 6 := fun t => c818 h _x10 _x8 t _x15 _x13 _x19
  have h2 : ¬ p false 1 6 := fun t => c480 h _x5 _x4 _x13 _x15 t _x10
  have h3 : ¬ p false 2 3 := fun t => c136 h _x5 _x4 _x13 t _x8 _x10
  have h4 : ¬ p false 2 5 := fun t => c112 h _x4 _x3 _x8 _x10 t _x13
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c1577 h _x2 _x7 h3 h4 h2 h1 t h0)
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c1580 h _x2 _x7 h3 h4 t h2 h1 h0)
  exact c554 h h6 _x3 _x8 _x10 _x19 h5
theorem c13598 (_x33 : ¬ p true 2 3) (_x42 : p true 5 6) (_x3 : p false 0 3) (_x1 : ¬ p false 0 1) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c13573 h t _x1 _x32 _x15 _x37 _x29 _x7)
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c13586 h t _x3 _x1 _x32 _x15 _x37 _x29 _x7)
  have h4 : ¬ p true 4 5 := fun t => c13590 h t _x3 _x1 _x32 _x15 _x37 _x29 _x7
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h4)
  have h6 : ¬ p false 0 2 := fun t => c13592 h t _x42 _x3 _x1 _x32 _x15 _x37 _x29 _x7
  have h7 : ¬ p true 0 4 := fun t => c13596 h t _x42 _x3 _x1 _x32 _x15 _x37 _x29 _x7
  have h8 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h7)
  have h9 : ¬ p false 2 4 := fun t => c13597 h t h8 h6 h5 h3 _x3 h2 _x15 h1 h0 _x7
  have h10 : p true 2 4 := Classical.byContradiction (fun t => c13 h h9 t)
  have h11 : p true 0 2 := Classical.byContradiction (fun t => c2 h h6 t)
  have h12 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h13 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h14 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h15 : ¬ p true 0 5 := fun t => c13580 h _x33 h7 _x42 h11 h5 t _x3 h2 h12 _x32 _x15 _x29 h13
  have h16 : ¬ p false 0 6 := fun t => c372 h t h3 h2 h0 h14 _x15
  have h17 : ¬ p false 4 6 := fun t => c798 h h2 h0 h14 _x15 t h5
  have h18 : ¬ p false 1 6 := fun t => c860 h t h2 h5 h1 h14 _x15
  have h19 : ¬ p false 5 6 := fun t => c680 h h8 _x3 h14 _x15 t h5
  have h20 : p true 4 6 := Classical.byContradiction (fun t => c20 h h17 t)
  have h21 : p false 2 5 := Classical.byContradiction (fun t => c1574 h h6 _x7 h9 t h16 h18 h17 h19)
  have h22 : ¬ p false 3 6 := fun t => c700 h h8 _x3 t _x15 h21 h5
  have h23 : p true 3 6 := Classical.byContradiction (fun t => c18 h h22 t)
  have h24 : p true 0 3 := Classical.byContradiction (fun t => c12332 h h21 h22 h18 h4 t h15 h19 h8 _x37 h3 h2 h12 h17 _x7 _x29)
  exact c149 h h24 h12 h13 h10 h20 h23
theorem c13599 (_x18 : p false 3 6) (_x4 : p false 0 4) (_x2 : ¬ p false 0 2) (_x42 : p true 5 6) (_x19 : p false 4 5) (_x5 : p false 0 5) (_x3 : p false 0 3) (_x10 : p false 1 5) (_x22 : p true 0 1) (_x15 : p false 2 6) (_x27 : p true 0 6) (_x16 : p false 3 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 2 4 := fun t => c13597 h t _x4 _x2 _x19 _x5 _x3 _x10 _x15 _x16 _x8 _x7
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c13 h h0 t)
  have h2 : ¬ p false 1 6 := fun t => c600 h _x5 _x4 _x16 _x18 t _x10
  have h3 : ¬ p false 4 6 := fun t => c608 h _x5 _x4 t _x18 _x8 _x10
  have h4 : ¬ p false 2 5 := fun t => c700 h _x4 _x3 _x18 _x15 t _x19
  have h5 : ¬ p false 0 6 := fun t => c602 h t _x4 _x19 _x10 _x8 _x18
  have h6 : p true 2 5 := Classical.byContradiction (fun t => c14 h h4 t)
  have h7 : p false 5 6 := Classical.byContradiction (fun t => c1574 h _x2 _x7 h0 h4 h5 h2 h3 t)
  have h8 : ¬ p true 1 4 := fun t => c395 h _x27 _x22 t h1 h6 _x42
  have h9 : ¬ p false 1 4 := fun t => c588 h _x5 _x4 t _x8 _x18 h7
  exact c9 h h9 h8
theorem c13600 (_x14 : p false 2 5) (_x24 : ¬ p true 0 3) (_x20 : ¬ p false 4 6) (_x21 : ¬ p false 5 6) (_x26 : ¬ p true 0 5) (_x18 : ¬ p false 3 6) (_x4 : p false 0 4) (_x40 : ¬ p true 4 5) (_x5 : p false 0 5) (_x10 : p false 1 5) (_x22 : p true 0 1) (_x15 : p false 2 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : ¬ p false 1 6 := fun t => c806 h t h2 h1 h0 _x14 _x15
  exact c12332 h _x14 _x18 h3 _x40 _x24 _x26 _x21 _x4 _x37 _x5 _x10 _x22 _x20 _x7 _x29
theorem c13601 (_x20 : ¬ p false 4 6) (_x21 : ¬ p false 5 6) (_x42 : p true 5 6) (_x3 : p false 0 3) (_x1 : ¬ p false 0 1) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 2 3 := Classical.byContradiction (fun t => c13598 h t _x42 _x3 _x1 _x32 _x15 _x37 _x29 _x7)
  have h1 : ¬ p false 0 2 := fun t => c13592 h t _x42 _x3 _x1 _x32 _x15 _x37 _x29 _x7
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h h1 t)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h5 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h6 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h7 : p false 1 5 := Classical.byContradiction (fun t => c13573 h t _x1 _x32 _x15 _x37 _x29 _x7)
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c13586 h t _x3 _x1 _x32 _x15 _x37 _x29 _x7)
  have h9 : ¬ p true 4 5 := fun t => c13590 h t _x3 _x1 _x32 _x15 _x37 _x29 _x7
  have h10 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h9)
  have h11 : ¬ p true 0 4 := fun t => c13596 h t _x42 _x3 _x1 _x32 _x15 _x37 _x29 _x7
  have h12 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h11)
  have h13 : ¬ p false 3 6 := fun t => c13599 h t h12 h1 _x42 h10 h8 _x3 h7 h3 _x15 h6 h5 h4 _x7
  have h14 : p true 3 6 := Classical.byContradiction (fun t => c18 h h13 t)
  have h15 : ¬ p true 1 5 := fun t => c297 h h2 h3 t _x42 h14 h0
  have h16 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h17 : ¬ p true 0 5 := fun t => c265 h t h3 h16 h0 h14 _x42
  have h18 : ¬ p false 2 4 := fun t => c13597 h t h12 h1 h10 h8 _x3 h7 _x15 h5 h4 _x7
  have h19 : p true 2 4 := Classical.byContradiction (fun t => c13 h h18 t)
  have h20 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h21 : ¬ p true 0 3 := fun t => c187 h t h3 _x32 h20 h19 h0
  have h22 : ¬ p false 2 5 := fun t => c13600 h t h21 _x20 _x21 h17 h13 h12 h9 h8 h7 h3 _x15 _x37 _x29 _x7
  have h23 : p false 0 6 := Classical.byContradiction (fun t => c1573 h h1 _x7 h18 h22 t h13 _x20 _x21)
  exact c12280 h _x37 h8 h22 h15 _x15 h7 h3 _x20 _x7 _x29 h23
theorem c13602 (_x21 : ¬ p false 5 6) (_x42 : p true 5 6) (_x3 : p false 0 3) (_x1 : ¬ p false 0 1) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h4 : p false 1 5 := Classical.byContradiction (fun t => c13573 h t _x1 _x32 _x15 _x37 _x29 _x7)
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c13586 h t _x3 _x1 _x32 _x15 _x37 _x29 _x7)
  have h6 : ¬ p true 4 5 := fun t => c13590 h t _x3 _x1 _x32 _x15 _x37 _x29 _x7
  have h7 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h6)
  have h8 : ¬ p false 0 2 := fun t => c13592 h t _x42 _x3 _x1 _x32 _x15 _x37 _x29 _x7
  have h9 : ¬ p true 0 4 := fun t => c13596 h t _x42 _x3 _x1 _x32 _x15 _x37 _x29 _x7
  have h10 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h9)
  have h11 : ¬ p false 3 6 := fun t => c13599 h t h10 h8 _x42 h7 h5 _x3 h4 h3 _x15 h2 h1 h0 _x7
  have h12 : ¬ p false 2 4 := fun t => c13597 h t h10 h8 h7 h5 _x3 h4 _x15 h1 h0 _x7
  have h13 : p false 4 6 := Classical.byContradiction (fun t => c13601 h t _x21 _x42 _x3 _x1 _x32 _x15 _x37 _x29 _x7)
  have h14 : ¬ p false 1 6 := fun t => c558 h h5 _x3 h0 t h13 h7
  have h15 : ¬ p false 2 3 := fun t => c678 h h5 _x3 t _x15 h13 h7
  have h16 : ¬ p false 0 6 := fun t => c554 h t _x3 h0 h4 h7 h13
  exact c1585 h h8 _x7 h15 h12 h16 h14 h11 _x21
theorem c13603 (_x42 : p true 5 6) (_x3 : p false 0 3) (_x1 : ¬ p false 0 1) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p true 4 5 := fun t => c13590 h t _x3 _x1 _x32 _x15 _x37 _x29 _x7
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h0)
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c13586 h t _x3 _x1 _x32 _x15 _x37 _x29 _x7)
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c13573 h t _x1 _x32 _x15 _x37 _x29 _x7)
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h5 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h6 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h8 : ¬ p false 0 2 := fun t => c13592 h t _x42 _x3 _x1 _x32 _x15 _x37 _x29 _x7
  have h9 : ¬ p true 0 4 := fun t => c13596 h t _x42 _x3 _x1 _x32 _x15 _x37 _x29 _x7
  have h10 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h9)
  have h11 : ¬ p false 2 4 := fun t => c13597 h t h10 h8 h1 h2 _x3 h3 _x15 h6 h7 _x7
  have h12 : ¬ p false 3 6 := fun t => c13599 h t h10 h8 _x42 h1 h2 _x3 h3 h4 _x15 h5 h6 h7 _x7
  have h13 : p false 5 6 := Classical.byContradiction (fun t => c13602 h t _x42 _x3 _x1 _x32 _x15 _x37 _x29 _x7)
  have h14 : ¬ p false 4 6 := fun t => c556 h h10 _x3 h7 h3 h13 t
  have h15 : ¬ p false 0 6 := fun t => c594 h t h10 h6 h7 h3 h13
  have h16 : ¬ p false 1 6 := fun t => c596 h h2 h10 h6 h7 t h13
  have h17 : ¬ p false 2 3 := fun t => c680 h h10 _x3 t _x15 h13 h1
  exact c1586 h h8 _x7 h17 h11 h15 h16 h12 h14
theorem c13604 (_x33 : ¬ p true 2 3) (_x26 : ¬ p true 0 5) (_x25 : p true 0 4) (_x34 : p true 2 4) (_x42 : ¬ p true 5 6) (_x40 : ¬ p true 4 5) (_x5 : p false 0 5) (_x3 : p false 0 3) (_x22 : p true 0 1) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h2 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h3 : ¬ p false 0 2 := fun t => c668 h _x3 t _x15 h2 h0 h1
  have h4 : p true 0 2 := Classical.byContradiction (fun t => c2 h h3 t)
  have h5 : ¬ p true 1 5 := fun t => c13553 h _x33 _x42 _x5 _x40 _x3 h0 h4 t _x22 _x32 _x15 _x27 _x37 _x29 _x28
  have h6 : p true 3 6 := Classical.byContradiction (fun t => c1689 h _x29 _x33 _x37 t _x26 h5 _x40 _x42)
  have h7 : p true 0 3 := Classical.byContradiction (fun t => c1709 h t _x29 _x33 _x37 _x26 h5 _x40 _x42)
  exact c247 h _x25 h7 h6 _x32 _x28 _x34
theorem c13605 (_x41 : p true 4 6) (_x25 : p true 0 4) (_x42 : ¬ p true 5 6) (_x40 : ¬ p true 4 5) (_x5 : p false 0 5) (_x3 : p false 0 3) (_x10 : p false 1 5) (_x22 : p true 0 1) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h2 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h3 : ¬ p false 2 4 := fun t => c804 h _x10 h0 h1 t _x15 h2
  have h4 : p true 2 4 := Classical.byContradiction (fun t => c13 h h3 t)
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h6 : ¬ p true 0 5 := fun t => c13585 h _x25 _x41 _x42 h5 t _x10 _x22 _x32 _x15 _x27 _x37 _x29 _x28
  have h7 : p true 2 3 := Classical.byContradiction (fun t => c13604 h t h6 _x25 h4 _x42 _x40 _x5 _x3 _x22 _x32 _x15 _x27 _x37 _x29 _x28)
  have h8 : ¬ p true 3 6 := fun t => c183 h _x25 _x22 _x32 t h7 h4
  have h9 : ¬ p true 1 5 := fun t => c13554 h _x25 h7 _x42 _x5 _x40 _x3 t _x22 _x32 _x15 _x27 _x37 _x29 _x28
  have h10 : ¬ p true 0 3 := fun t => c187 h t _x22 _x32 _x41 h4 h7
  exact c1699 h h10 _x29 _x37 h8 h6 h9 _x40 _x42
theorem c13606 (_x25 : p true 0 4) (_x42 : ¬ p true 5 6) (_x40 : ¬ p true 4 5) (_x5 : p false 0 5) (_x3 : p false 0 3) (_x10 : p false 1 5) (_x22 : p true 0 1) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h2 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h3 : ¬ p false 2 4 := fun t => c804 h _x10 h0 h1 t _x15 h2
  have h4 : p true 2 4 := Classical.byContradiction (fun t => c13 h h3 t)
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h6 : ¬ p true 4 6 := fun t => c13605 h t _x25 _x42 _x40 _x5 _x3 _x10 _x22 _x32 _x15 _x27 _x37 _x29 _x28
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h6)
  have h8 : ¬ p false 2 5 := fun t => c688 h _x5 _x3 h1 h7 _x15 t
  have h9 : ¬ p false 2 3 := fun t => c678 h _x5 _x3 t _x15 h7 h5
  have h10 : ¬ p false 1 4 := fun t => c552 h _x5 _x3 h0 t h7 h2
  have h11 : p true 2 5 := Classical.byContradiction (fun t => c14 h h8 t)
  have h12 : p true 2 3 := Classical.byContradiction (fun t => c12 h h9 t)
  have h13 : p true 1 4 := Classical.byContradiction (fun t => c9 h h10 t)
  have h14 : ¬ p true 1 5 := fun t => c479 h _x27 _x25 h4 h11 t _x32
  have h15 : ¬ p true 3 6 := fun t => c183 h _x25 _x22 _x32 t h12 h4
  have h16 : ¬ p true 0 3 := fun t => c239 h _x27 t h12 h4 h13 _x32
  have h17 : ¬ p true 0 5 := fun t => c497 h _x27 t h11 h4 h13 _x32
  exact c1699 h h16 _x29 _x37 h15 h17 h14 _x40 _x42
theorem c13607 (_x3 : p false 0 3) (_x1 : ¬ p false 0 1) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c13573 h t _x1 _x32 _x15 _x37 _x29 _x7)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c13586 h t _x3 _x1 _x32 _x15 _x37 _x29 _x7)
  have h7 : ¬ p true 4 5 := fun t => c13590 h t _x3 _x1 _x32 _x15 _x37 _x29 _x7
  have h8 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h7)
  have h9 : ¬ p true 5 6 := fun t => c13603 h t _x3 _x1 _x32 _x15 _x37 _x29 _x7
  have h10 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h9)
  have h11 : ¬ p false 2 4 := fun t => c804 h h0 h4 h3 t _x15 h10
  have h12 : ¬ p false 0 2 := fun t => c668 h _x3 t _x15 h10 h8 h3
  have h13 : p true 2 4 := Classical.byContradiction (fun t => c13 h h11 t)
  have h14 : p true 0 2 := Classical.byContradiction (fun t => c2 h h12 t)
  have h15 : ¬ p true 0 4 := fun t => c13606 h t h9 h7 h6 _x3 h0 h1 _x32 _x15 h2 _x37 _x29 h5
  have h16 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h15)
  have h17 : ¬ p false 4 6 := fun t => c556 h h16 _x3 h4 h0 h10 t
  have h18 : ¬ p false 0 6 := fun t => c594 h t h16 h3 h4 h0 h10
  have h19 : ¬ p false 1 6 := fun t => c596 h h6 h16 h3 h4 t h10
  have h20 : ¬ p false 2 3 := fun t => c680 h h16 _x3 t _x15 h10 h8
  have h21 : p true 4 6 := Classical.byContradiction (fun t => c20 h h17 t)
  have h22 : p true 2 3 := Classical.byContradiction (fun t => c12 h h20 t)
  have h23 : p false 3 6 := Classical.byContradiction (fun t => c1586 h h12 _x7 h20 h11 h18 h19 t h17)
  have h24 : ¬ p true 0 3 := fun t => c187 h t h1 _x32 h21 h13 h22
  have h25 : ¬ p false 2 5 := fun t => c700 h h16 _x3 h23 _x15 t h8
  have h26 : ¬ p false 1 4 := fun t => c588 h h6 h16 t h4 h23 h10
  have h27 : p true 2 5 := Classical.byContradiction (fun t => c14 h h25 t)
  have h28 : p true 1 4 := Classical.byContradiction (fun t => c9 h h26 t)
  have h29 : ¬ p true 1 5 := fun t => c407 h h2 h1 t h27 h13 h21
  have h30 : ¬ p true 0 5 := fun t => c423 h t h1 _x32 h21 h13 h27
  have h31 : ¬ p true 3 6 := fun t => c177 h h14 h1 h28 h21 t h22
  exact c1699 h h24 _x29 _x37 h31 h30 h29 h7 h9
theorem c13608 (_x25 : p true 0 4) (_x40 : p true 4 5) (_x42 : p true 5 6) (_x5 : ¬ p false 0 5) (_x3 : ¬ p false 0 3) (_x10 : p false 1 5) (_x1 : ¬ p false 0 1) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h2 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h3 : ¬ p true 2 4 := fun t => c501 h _x27 h2 _x40 t _x28 _x32
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h3)
  have h5 : ¬ p false 5 6 := fun t => c804 h _x10 h0 h1 h4 _x15 t
  have h6 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h8 : ¬ p true 0 2 := fun t => c441 h _x25 t _x28 _x32 _x42 _x40
  have h9 : ¬ p true 2 5 := fun t => c485 h _x27 _x25 _x40 t _x28 _x32
  have h10 : ¬ p true 2 6 := fun t => c393 h _x25 h7 _x28 t _x42 _x40
  have h11 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h8)
  have h12 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h9)
  have h13 : ¬ p false 0 4 := fun t => c98 h t h11 h12 _x10 h0 h1
  have h14 : ¬ p false 4 6 := fun t => c808 h _x10 h0 h1 t _x15 h12
  have h15 : p true 4 6 := Classical.byContradiction (fun t => c20 h h14 t)
  have h16 : ¬ p true 3 5 := fun t => c545 h h6 h7 _x32 h15 _x40 t
  have h17 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h16)
  have h18 : p true 3 6 := Classical.byContradiction (fun t => c1442 h h8 h3 h9 h10 _x29 _x37 h16 t)
  have h19 : ¬ p false 1 6 := fun t => c856 h t _x10 h17 h1 h4 _x15
  have h20 : ¬ p true 1 4 := fun t => c579 h h2 h6 h18 _x32 t _x40
  have h21 : p false 3 6 := Classical.byContradiction (fun t => c1118 h _x1 _x3 h13 _x5 h19 t h14 h5)
  have h22 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h20)
  exact c832 h _x10 h22 h4 _x15 h21 h17
end A5.SevenCert
