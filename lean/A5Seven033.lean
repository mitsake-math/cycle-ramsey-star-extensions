import A5Seven032
namespace A5.SevenCert
variable {p : Coloring} (h : Bad p)
include h
theorem c7500 (_x39 : ¬ p true 3 6) (_x33 : p true 2 3) (_x22 : ¬ p true 0 1) (_x31 : p true 1 5) (_x25 : p true 0 4) (_x40 : p true 4 5) (_x42 : ¬ p true 5 6) (_x28 : p true 1 2) (_x34 : p true 2 4) (_x29 : p true 1 3) (_x30 : p true 1 4) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 0 3 := fun t => c127 h _x25 t _x38 _x31 _x28 _x34
  have h1 : ¬ p true 0 2 := fun t => c73 h _x25 t _x28 _x29 _x38 _x40
  have h2 : ¬ p true 0 5 := fun t => c135 h t _x25 _x34 _x28 _x29 _x38
  have h3 : p true 4 6 := Classical.byContradiction (fun t => c7499 h t _x39 _x33 _x22 h0 _x31 h2 _x40 _x42 _x34 _x29 _x30 _x38)
  have h4 : ¬ p true 2 6 := fun t => c785 h _x29 _x28 t h3 _x40 _x38
  exact c7402 h _x33 _x39 h3 h1 h0 _x25 _x31 h4 _x42 _x34 _x29 _x38
theorem c7501 (_x22 : ¬ p true 0 1) (_x10 : ¬ p false 1 5) (_x25 : p true 0 4) (_x14 : p false 2 5) (_x2 : p false 0 2) (_x19 : ¬ p false 4 5) (_x40 : p true 4 5) (_x42 : ¬ p true 5 6) (_x18 : p false 3 6) (_x28 : p true 1 2) (_x13 : ¬ p false 2 4) (_x29 : p true 1 3) (_x30 : p true 1 4) (_x38 : p true 3 5) : False := by
  have h0 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h2 : ¬ p true 0 3 := fun t => c127 h _x25 t _x38 h1 _x28 h0
  have h3 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h2)
  have h4 : ¬ p true 0 5 := fun t => c135 h t _x25 h0 _x28 _x29 _x38
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h4)
  have h6 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h7 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h8 : ¬ p false 0 4 := fun t => c4853 h h0 t h3 _x2 h7
  have h9 : ¬ p false 1 3 := fun t => c284 h _x2 h7 t _x18 h6 _x14
  have h10 : ¬ p false 1 2 := fun t => c268 h h3 h7 t _x14 h6 _x18
  have h11 : p false 1 6 := Classical.byContradiction (fun t => c7498 h t h10 h9 h8 h3 _x10 _x14 _x2 _x19 h6 _x13)
  have h12 : ¬ p false 2 3 := fun t => c302 h h5 h7 h11 _x18 t _x14
  have h13 : p true 2 3 := Classical.byContradiction (fun t => c12 h h12 t)
  have h14 : p true 3 6 := Classical.byContradiction (fun t => c7500 h t h13 _x22 h1 _x25 _x40 _x42 _x28 h0 _x29 _x30 _x38)
  have h15 : ¬ p true 4 6 := fun t => c763 h h1 _x28 h0 t h14 _x38
  have h16 : ¬ p true 2 6 := fun t => c833 h h1 _x30 h0 t h14 _x38
  have h17 : ¬ p true 1 6 := fun t => c759 h t _x28 h0 _x40 _x38 h14
  exact c3156 h h4 h2 _x22 _x42 h13 h17 h1 _x40 h16 h15 _x29
theorem c7503 (_x8 : ¬ p false 1 3) (_x1 : ¬ p false 0 1) (_x16 : ¬ p false 3 4) (_x4 : ¬ p false 0 4) (_x12 : p false 2 3) (_x3 : p false 0 3) (_x10 : ¬ p false 1 5) (_x5 : p false 0 5) (_x19 : ¬ p false 4 5) (_x21 : p false 5 6) (_x13 : ¬ p false 2 4) : False := by
  have h0 : p false 1 6 := Classical.byContradiction (fun t => c1271 h _x1 _x8 _x10 t _x4 _x13 _x16 _x19)
  have h1 : p false 1 2 := Classical.byContradiction (fun t => c1286 h _x1 t _x8 _x10 _x4 _x13 _x16 _x19)
  exact c356 h _x5 _x3 _x12 h1 h0 _x21
theorem c7504 (_x1 : ¬ p false 0 1) (_x20 : p false 4 6) (_x12 : p false 2 3) (_x3 : p false 0 3) (_x10 : ¬ p false 1 5) (_x5 : p false 0 5) (_x14 : p false 2 5) (_x19 : ¬ p false 4 5) (_x21 : p false 5 6) (_x13 : ¬ p false 2 4) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p false 3 4 := fun t => c730 h _x6 _x5 _x14 _x12 t _x20
  have h1 : ¬ p false 0 4 := fun t => c676 h t _x3 _x12 _x14 _x21 _x20
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c7503 h t _x1 h0 h1 _x12 _x3 _x10 _x5 _x19 _x21 _x13)
  have h3 : ¬ p false 1 6 := fun t => c376 h _x6 _x5 _x14 _x12 h2 t
  have h4 : ¬ p false 1 2 := fun t => c346 h _x6 _x3 h2 t _x14 _x21
  exact c1276 h _x1 h4 _x10 h3 h1 _x13 h0 _x19
theorem c7505 (_x20 : p false 4 6) (_x12 : p false 2 3) (_x3 : p false 0 3) (_x10 : ¬ p false 1 5) (_x5 : p false 0 5) (_x14 : p false 2 5) (_x2 : p false 0 2) (_x19 : ¬ p false 4 5) (_x21 : p false 5 6) (_x18 : p false 3 6) (_x13 : ¬ p false 2 4) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p false 0 4 := fun t => c676 h t _x3 _x12 _x14 _x21 _x20
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c7504 h t _x20 _x12 _x3 _x10 _x5 _x14 _x19 _x21 _x13 _x6)
  have h2 : ¬ p false 1 3 := fun t => c284 h _x2 h1 t _x18 _x21 _x14
  have h3 : ¬ p false 1 2 := fun t => c268 h _x3 h1 t _x14 _x21 _x18
  have h4 : ¬ p false 1 6 := fun t => c306 h _x3 h1 t _x21 _x14 _x12
  exact c7498 h h4 h3 h2 h0 _x3 _x10 _x14 _x2 _x19 _x21 _x13
theorem c7506 (_x1 : p false 0 1) (_x4 : ¬ p false 0 4) (_x12 : p false 2 3) (_x3 : p false 0 3) (_x10 : ¬ p false 1 5) (_x14 : p false 2 5) (_x2 : p false 0 2) (_x19 : ¬ p false 4 5) (_x21 : p false 5 6) (_x18 : p false 3 6) (_x13 : ¬ p false 2 4) : False := by
  have h0 : ¬ p false 1 3 := fun t => c284 h _x2 _x1 t _x18 _x21 _x14
  have h1 : ¬ p false 1 2 := fun t => c268 h _x3 _x1 t _x14 _x21 _x18
  have h2 : ¬ p false 1 6 := fun t => c306 h _x3 _x1 t _x21 _x14 _x12
  exact c7498 h h2 h1 h0 _x4 _x3 _x10 _x14 _x2 _x19 _x21 _x13
theorem c7507 (_x8 : ¬ p false 1 3) (_x1 : ¬ p false 0 1) (_x4 : ¬ p false 0 4) (_x20 : ¬ p false 4 6) (_x12 : p false 2 3) (_x3 : p false 0 3) (_x10 : ¬ p false 1 5) (_x5 : p false 0 5) (_x19 : ¬ p false 4 5) (_x21 : p false 5 6) (_x13 : ¬ p false 2 4) : False := by
  have h0 : p false 1 6 := Classical.byContradiction (fun t => c1269 h _x1 _x8 _x10 t _x4 _x13 _x19 _x20)
  have h1 : p false 1 2 := Classical.byContradiction (fun t => c1284 h _x1 t _x8 _x10 _x4 _x13 _x19 _x20)
  exact c356 h _x5 _x3 _x12 h1 h0 _x21
theorem c7508 (_x4 : ¬ p false 0 4) (_x12 : p false 2 3) (_x3 : p false 0 3) (_x10 : ¬ p false 1 5) (_x5 : p false 0 5) (_x14 : p false 2 5) (_x15 : p false 2 6) (_x2 : p false 0 2) (_x19 : ¬ p false 4 5) (_x21 : p false 5 6) (_x18 : p false 3 6) (_x13 : ¬ p false 2 4) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p false 4 6 := fun t => c7505 h t _x12 _x3 _x10 _x5 _x14 _x2 _x19 _x21 _x18 _x13 _x6
  have h1 : ¬ p false 0 1 := fun t => c7506 h t _x4 _x12 _x3 _x10 _x14 _x2 _x19 _x21 _x18 _x13
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c7507 h t h1 _x4 h0 _x12 _x3 _x10 _x5 _x19 _x21 _x13)
  have h3 : ¬ p false 1 6 := fun t => c376 h _x6 _x5 _x14 _x12 h2 t
  have h4 : ¬ p false 1 2 := fun t => c346 h _x6 _x3 h2 t _x14 _x21
  have h5 : ¬ p false 3 4 := fun t => c6874 h _x12 _x2 _x4 h4 h2 _x13 _x5 _x10 t _x15 _x19 _x21
  exact c1273 h h1 h4 _x10 h3 _x4 h5 _x19 h0
theorem c7509 (_x16 : ¬ p false 3 4) (_x12 : p false 2 3) (_x13 : ¬ p false 2 4) (_x10 : ¬ p false 1 5) (_x20 : ¬ p false 4 6) (_x3 : p false 0 3) (_x5 : p false 0 5) (_x1 : ¬ p false 0 1) (_x14 : p false 2 5) (_x15 : p false 2 6) (_x19 : ¬ p false 4 5) (_x21 : p false 5 6) : False := by
  have h0 : ¬ p false 1 6 := fun t => c7490 h t _x20 _x12 _x10 _x1 _x3 _x5 _x16 _x14 _x15 _x19 _x21 _x13
  have h1 : p false 1 2 := Classical.byContradiction (fun t => c1272 h _x1 t _x10 h0 _x13 _x16 _x19 _x20)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c1267 h _x1 t _x10 h0 _x13 _x16 _x19 _x20)
  exact c348 h _x5 _x3 h2 h1 _x15 _x21
theorem c7510 (_x10 : ¬ p false 1 5) (_x25 : p true 0 4) (_x14 : p false 2 5) (_x15 : p false 2 6) (_x2 : p false 0 2) (_x19 : ¬ p false 4 5) (_x40 : p true 4 5) (_x42 : ¬ p true 5 6) (_x18 : p false 3 6) (_x28 : p true 1 2) (_x13 : ¬ p false 2 4) (_x6 : p false 0 6) (_x29 : p true 1 3) (_x30 : p true 1 4) (_x38 : p true 3 5) : False := by
  have h0 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h1 : ¬ p true 0 5 := fun t => c135 h t _x25 h0 _x28 _x29 _x38
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h3 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h4 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h5 : ¬ p true 0 3 := fun t => c127 h _x25 t _x38 h4 _x28 h0
  have h6 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h5)
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c7501 h t _x10 _x25 _x14 _x2 _x19 _x40 _x42 _x18 _x28 _x13 _x29 _x30 _x38)
  have h8 : ¬ p true 2 3 := fun t => c25 h _x25 h7 _x28 t _x38 _x40
  have h9 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h8)
  have h10 : ¬ p false 4 6 := fun t => c7505 h t h9 h6 _x10 h2 _x14 _x2 _x19 h3 _x18 _x13 _x6
  have h11 : p false 0 4 := Classical.byContradiction (fun t => c7508 h t h9 h6 _x10 h2 _x14 _x15 _x2 _x19 h3 _x18 _x13 _x6)
  have h12 : ¬ p false 3 4 := fun t => c654 h h11 _x2 _x14 h3 _x18 t
  have h13 : ¬ p false 0 1 := fun t => c4822 h _x19 h11 h6 _x2 t
  exact c7509 h h12 h9 _x13 _x10 h10 h6 h2 h13 _x14 _x15 _x19 h3
theorem c7511 (_x20 : ¬ p false 4 6) (_x11 : ¬ p false 1 6) (_x7 : ¬ p false 1 2) (_x1 : ¬ p false 0 1) (_x8 : ¬ p false 1 3) (_x14 : p false 2 5) (_x2 : p false 0 2) (_x19 : ¬ p false 4 5) (_x21 : p false 5 6) (_x18 : p false 3 6) (_x13 : ¬ p false 2 4) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c1277 h _x1 _x7 _x8 _x11 _x13 t _x19 _x20)
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c1279 h _x1 _x7 _x8 _x11 t _x13 _x19 _x20)
  exact c654 h h1 _x2 _x14 _x21 _x18 h0
theorem c7512 (_x12 : p false 2 3) (_x10 : p false 1 5) (_x5 : p false 0 5) (_x14 : p false 2 5) (_x2 : p false 0 2) (_x19 : ¬ p false 4 5) (_x40 : p true 4 5) (_x21 : p false 5 6) (_x18 : p false 3 6) (_x28 : p true 1 2) (_x13 : ¬ p false 2 4) (_x6 : p false 0 6) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p false 1 3 := fun t => c330 h _x6 _x2 _x14 _x10 t _x18
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h2 : ¬ p false 0 1 := fun t => c296 h _x2 t _x10 _x21 _x18 _x12
  have h3 : ¬ p false 1 2 := fun t => c370 h _x6 _x5 _x10 t _x12 _x18
  have h4 : ¬ p false 1 6 := fun t => c328 h _x5 _x2 _x12 _x18 t _x10
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h h2 t)
  have h6 : ¬ p true 0 3 := fun t => c29 h t h5 _x28 h1 _x40 _x38
  have h7 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h6)
  have h8 : p false 4 6 := Classical.byContradiction (fun t => c7511 h t h4 h3 h2 h0 _x14 _x2 _x19 _x21 _x18 _x13)
  have h9 : ¬ p false 0 4 := fun t => c676 h t h7 _x12 _x14 _x21 h8
  have h10 : ¬ p false 3 4 := fun t => c730 h _x6 _x5 _x14 _x12 t h8
  exact c1281 h h2 h3 h0 h4 h9 _x13 h10 _x19
theorem c7513 (_x15 : p false 2 6) (_x2 : p false 0 2) (_x42 : ¬ p true 5 6) (_x13 : ¬ p false 2 4) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : ¬ p false 4 5 := fun t => c7466 h t _x42 _x13 _x29 _x9 _x17
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c7455 h t _x42 _x13 _x29 _x9 _x17)
  have h2 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c7399 h t _x13 _x29 _x9 _x17)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7343 h t _x13 _x29 _x9 _x17)
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h8 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h9 : p false 2 5 := Classical.byContradiction (fun t => c7484 h t _x15 _x2 _x42 _x13 _x29 _x9 _x17)
  have h10 : p true 0 4 := Classical.byContradiction (fun t => c7497 h t _x15 _x2 _x42 _x13 _x29 _x9 _x17)
  have h11 : ¬ p true 0 5 := fun t => c135 h t h10 h5 h4 _x29 h8
  have h12 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h11)
  have h13 : p false 1 5 := Classical.byContradiction (fun t => c7510 h t h10 h9 _x15 _x2 h0 h1 _x42 h3 h4 _x13 h6 _x29 h7 h8)
  have h14 : ¬ p false 1 3 := fun t => c330 h h6 _x2 h9 h13 t h3
  have h15 : ¬ p false 2 3 := fun t => c7512 h t h13 h12 h9 _x2 h0 h1 h2 h3 h4 _x13 h6 h8
  have h16 : p true 2 3 := Classical.byContradiction (fun t => c12 h h15 t)
  have h17 : ¬ p true 0 1 := fun t => c25 h h10 t h4 h16 h8 h1
  have h18 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h17)
  have h19 : ¬ p false 0 3 := fun t => c288 h t h18 h13 h9 _x15 h3
  have h20 : ¬ p false 0 4 := fun t => c7493 h h13 h18 t h9 _x15 _x2 h0 h2 h3 _x13 _x9 _x17
  exact c1636 h h19 h14 h15 _x17 h20 _x9 _x13 h0
theorem c7514 (_x14 : p false 2 5) (_x12 : ¬ p false 2 3) (_x10 : p false 1 5) (_x11 : p false 1 6) (_x20 : p false 4 6) (_x2 : p false 0 2) (_x19 : ¬ p false 4 5) (_x18 : p false 3 6) (_x13 : ¬ p false 2 4) (_x6 : p false 0 6) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : ¬ p false 0 4 := fun t => c452 h t _x2 _x14 _x10 _x11 _x20
  have h1 : ¬ p false 1 3 := fun t => c330 h _x6 _x2 _x14 _x10 t _x18
  have h2 : ¬ p false 0 3 := fun t => c332 h t _x2 _x14 _x10 _x11 _x18
  exact c1636 h h2 h1 _x12 _x17 h0 _x9 _x13 _x19
theorem c7515 (_x12 : ¬ p false 2 3) (_x10 : p false 1 5) (_x2 : p false 0 2) (_x42 : ¬ p true 5 6) (_x13 : ¬ p false 2 4) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c7455 h t _x42 _x13 _x29 _x9 _x17)
  have h3 : ¬ p false 2 6 := fun t => c7513 h t _x2 _x42 _x13 _x29 _x9 _x17
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c15 h h3 t)
  have h5 : ¬ p true 1 6 := fun t => c815 h t _x29 h1 h2 h0 h4
  have h6 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h5)
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c7343 h t _x13 _x29 _x9 _x17)
  have h8 : ¬ p true 4 6 := fun t => c785 h _x29 h7 h4 t h2 h1
  have h9 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h8)
  have h10 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h11 : ¬ p true 3 6 := fun t => c781 h h10 h7 h4 t h1 h2
  have h12 : ¬ p false 4 5 := fun t => c7466 h t _x42 _x13 _x29 _x9 _x17
  have h13 : p false 3 6 := Classical.byContradiction (fun t => c7399 h t _x13 _x29 _x9 _x17)
  have h14 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h15 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h16 : ¬ p false 2 5 := fun t => c7514 h t _x12 _x10 h6 h9 _x2 h12 h13 _x13 h14 _x9 _x17
  have h17 : p true 2 5 := Classical.byContradiction (fun t => c14 h h16 t)
  have h18 : p true 0 5 := Classical.byContradiction (fun t => c7471 h h5 h8 h1 h11 t h17 h2 _x42 h7 h0 _x29 h10)
  have h19 : ¬ p true 0 2 := fun t => c91 h h18 t h0 h10 _x29 h1
  have h20 : ¬ p true 0 3 := fun t => c111 h h18 t _x29 h10 h0 h17
  have h21 : ¬ p true 0 4 := fun t => c135 h h18 t h0 h7 _x29 h1
  have h22 : ¬ p true 0 1 := fun t => c47 h h18 t h10 h0 h15 h1
  exact c1158 h h22 h19 h20 h21 h5 h11 h8 _x42
theorem c7516 (_x10 : p false 1 5) (_x2 : p false 0 2) (_x42 : ¬ p true 5 6) (_x13 : ¬ p false 2 4) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c7455 h t _x42 _x13 _x29 _x9 _x17)
  have h3 : ¬ p false 2 6 := fun t => c7513 h t _x2 _x42 _x13 _x29 _x9 _x17
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c15 h h3 t)
  have h5 : ¬ p true 1 6 := fun t => c815 h t _x29 h1 h2 h0 h4
  have h6 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h5)
  have h7 : ¬ p false 4 5 := fun t => c7466 h t _x42 _x13 _x29 _x9 _x17
  have h8 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h9 : p false 3 6 := Classical.byContradiction (fun t => c7399 h t _x13 _x29 _x9 _x17)
  have h10 : p true 1 2 := Classical.byContradiction (fun t => c7343 h t _x13 _x29 _x9 _x17)
  have h11 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h12 : p false 2 3 := Classical.byContradiction (fun t => c7515 h t _x10 _x2 _x42 _x13 _x29 _x9 _x17)
  have h13 : ¬ p false 0 1 := fun t => c296 h _x2 t _x10 h8 h9 h12
  have h14 : ¬ p false 1 3 := fun t => c322 h h11 _x2 h12 t _x10 h8
  have h15 : ¬ p false 0 5 := fun t => c328 h t _x2 h12 h9 h6 _x10
  have h16 : p true 0 1 := Classical.byContradiction (fun t => c1 h h13 t)
  have h17 : ¬ p true 0 3 := fun t => c29 h t h16 h10 h0 h2 h1
  have h18 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h17)
  have h19 : ¬ p false 2 5 := fun t => c332 h h18 _x2 t _x10 h6 h9
  have h20 : ¬ p false 1 2 := fun t => c316 h h18 _x2 t _x10 h8 h9
  exact c1336 h h13 h20 h14 _x9 h15 h19 _x17 h7
theorem c7517 (_x14 : ¬ p false 2 5) (_x12 : p false 2 3) (_x2 : p false 0 2) (_x42 : ¬ p true 5 6) (_x13 : ¬ p false 2 4) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c7455 h t _x42 _x13 _x29 _x9 _x17)
  have h3 : ¬ p false 2 6 := fun t => c7513 h t _x2 _x42 _x13 _x29 _x9 _x17
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c15 h h3 t)
  have h5 : ¬ p true 1 6 := fun t => c815 h t _x29 h1 h2 h0 h4
  have h6 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h5)
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c7343 h t _x13 _x29 _x9 _x17)
  have h8 : ¬ p true 4 6 := fun t => c785 h _x29 h7 h4 t h2 h1
  have h9 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h8)
  have h10 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h11 : ¬ p true 3 6 := fun t => c781 h h10 h7 h4 t h1 h2
  have h12 : ¬ p false 4 5 := fun t => c7466 h t _x42 _x13 _x29 _x9 _x17
  have h13 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h14 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h15 : p true 0 5 := Classical.byContradiction (fun t => c7471 h h5 h8 h1 h11 t h14 h2 _x42 h7 h0 _x29 h10)
  have h16 : ¬ p true 0 3 := fun t => c111 h h15 t _x29 h10 h0 h14
  have h17 : ¬ p true 0 4 := fun t => c135 h h15 t h0 h7 _x29 h1
  have h18 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h16)
  have h19 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h17)
  have h20 : ¬ p false 0 1 := fun t => c4822 h h12 h19 h18 _x2 t
  have h21 : ¬ p false 1 2 := fun t => c236 h h19 h18 _x12 t h6 h9
  have h22 : ¬ p false 1 3 := fun t => c204 h h19 _x2 _x12 t h6 h9
  have h23 : ¬ p true 3 4 := fun t => c7488 h h15 t h19 _x2 h12 h2 h7 h0 _x29 h1
  have h24 : p false 0 5 := Classical.byContradiction (fun t => c1336 h h20 h21 h22 _x9 t _x14 _x17 h12)
  have h25 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h23)
  exact c624 h h24 _x2 _x12 h25 h9 h13
theorem c7518 (_x3 : p false 0 3) (_x14 : p false 2 5) (_x12 : p false 2 3) (_x10 : ¬ p false 1 5) (_x20 : p false 4 6) (_x2 : p false 0 2) (_x19 : ¬ p false 4 5) (_x21 : p false 5 6) (_x18 : p false 3 6) (_x28 : p true 1 2) (_x13 : ¬ p false 2 4) (_x6 : p false 0 6) (_x29 : p true 1 3) (_x38 : p true 3 5) : False := by
  have h0 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h1 : ¬ p false 0 5 := fun t => c7505 h _x20 _x12 _x3 _x10 t _x14 _x2 _x19 _x21 _x18 _x13 _x6
  have h2 : ¬ p false 0 4 := fun t => c676 h t _x3 _x12 _x14 _x21 _x20
  have h3 : p true 0 5 := Classical.byContradiction (fun t => c5 h h1 t)
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c4 h h2 t)
  exact c135 h h3 h4 h0 _x28 _x29 _x38
theorem c7519 (_x24 : p true 0 3) (_x31 : p true 1 5) (_x32 : ¬ p true 1 6) (_x41 : ¬ p true 4 6) (_x39 : ¬ p true 3 6) (_x40 : p true 4 5) (_x42 : ¬ p true 5 6) (_x28 : p true 1 2) (_x34 : p true 2 4) (_x29 : p true 1 3) (_x30 : p true 1 4) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 0 1 := fun t => c29 h _x24 t _x28 _x34 _x40 _x38
  have h1 : ¬ p true 0 5 := fun t => c107 h t _x24 _x29 _x28 _x34 _x40
  have h2 : ¬ p true 0 4 := fun t => c127 h t _x24 _x38 _x31 _x28 _x34
  exact c3325 h h1 h2 h0 _x39 _x40 _x41 _x30 _x42 _x38 _x32 _x28
theorem c7520 (_x25 : ¬ p true 0 4) (_x2 : p false 0 2) (_x42 : ¬ p true 5 6) (_x13 : ¬ p false 2 4) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7343 h t _x13 _x29 _x9 _x17)
  have h4 : p true 4 5 := Classical.byContradiction (fun t => c7455 h t _x42 _x13 _x29 _x9 _x17)
  have h5 : ¬ p false 2 6 := fun t => c7513 h t _x2 _x42 _x13 _x29 _x9 _x17
  have h6 : p true 2 6 := Classical.byContradiction (fun t => c15 h h5 t)
  have h7 : ¬ p true 3 6 := fun t => c781 h h1 h3 h6 t h0 h4
  have h8 : ¬ p true 4 6 := fun t => c785 h _x29 h3 h6 t h4 h0
  have h9 : ¬ p true 1 6 := fun t => c815 h t _x29 h0 h4 h2 h6
  have h10 : ¬ p false 1 5 := fun t => c7516 h t _x2 _x42 _x13 _x29 _x9 _x17
  have h11 : p true 1 5 := Classical.byContradiction (fun t => c10 h h10 t)
  have h12 : ¬ p true 0 3 := fun t => c7519 h t h11 h9 h8 h7 h4 _x42 h3 h2 _x29 h1 h0
  have h13 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h12)
  have h14 : ¬ p false 4 5 := fun t => c7466 h t _x42 _x13 _x29 _x9 _x17
  have h15 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h16 : p false 3 6 := Classical.byContradiction (fun t => c7399 h t _x13 _x29 _x9 _x17)
  have h17 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h18 : ¬ p false 0 1 := fun t => c4822 h h14 h17 h13 _x2 t
  have h19 : p true 0 1 := Classical.byContradiction (fun t => c1 h h18 t)
  have h20 : ¬ p true 0 2 := fun t => c45 h t h19 _x29 h0 h4 h2
  have h21 : p true 0 5 := Classical.byContradiction (fun t => c7476 h h7 h9 h20 h12 _x25 t h4 _x42 h3 _x29 h0)
  have h22 : ¬ p true 3 4 := fun t => c7488 h h21 t h17 _x2 h14 h4 h3 h2 _x29 h0
  have h23 : ¬ p true 2 3 := fun t => c47 h h21 h19 h1 h2 t h0
  have h24 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h22)
  have h25 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h23)
  have h26 : ¬ p false 2 5 := fun t => c654 h h17 _x2 t h15 h16 h24
  exact c7517 h h26 h25 _x2 _x42 _x13 _x29 _x9 _x17
theorem c7521 (_x2 : p false 0 2) (_x42 : ¬ p true 5 6) (_x13 : ¬ p false 2 4) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : ¬ p false 4 5 := fun t => c7466 h t _x42 _x13 _x29 _x9 _x17
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c7455 h t _x42 _x13 _x29 _x9 _x17)
  have h2 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c7399 h t _x13 _x29 _x9 _x17)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7343 h t _x13 _x29 _x9 _x17)
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h8 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h9 : ¬ p false 2 6 := fun t => c7513 h t _x2 _x42 _x13 _x29 _x9 _x17
  have h10 : p true 2 6 := Classical.byContradiction (fun t => c15 h h9 t)
  have h11 : ¬ p true 3 6 := fun t => c781 h h7 h4 h10 t h8 h1
  have h12 : ¬ p true 4 6 := fun t => c785 h _x29 h4 h10 t h1 h8
  have h13 : ¬ p true 1 6 := fun t => c815 h t _x29 h8 h1 h5 h10
  have h14 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h12)
  have h15 : ¬ p false 1 5 := fun t => c7516 h t _x2 _x42 _x13 _x29 _x9 _x17
  have h16 : p true 1 5 := Classical.byContradiction (fun t => c10 h h15 t)
  have h17 : ¬ p true 0 3 := fun t => c7519 h t h16 h13 h12 h11 h1 _x42 h4 h5 _x29 h7 h8
  have h18 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h17)
  have h19 : p true 0 4 := Classical.byContradiction (fun t => c7520 h t _x2 _x42 _x13 _x29 _x9 _x17)
  have h20 : ¬ p true 0 5 := fun t => c135 h t h19 h5 h4 _x29 h8
  have h21 : ¬ p true 0 2 := fun t => c73 h h19 t h4 _x29 h8 h1
  have h22 : ¬ p true 2 5 := fun t => c7472 h h20 h16 t _x2 _x42 _x13 _x29 _x9 _x17
  have h23 : p true 0 1 := Classical.byContradiction (fun t => c1153 h t h21 h17 h20 h13 h11 h12 _x42)
  have h24 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h22)
  have h25 : ¬ p true 2 3 := fun t => c25 h h19 h23 h4 t h8 h1
  have h26 : ¬ p false 2 3 := fun t => c7518 h h18 h24 t h15 h14 _x2 h0 h2 h3 h4 _x13 h6 _x29 h8
  exact c12 h h26 h25
theorem c7522 (_x39 : ¬ p true 3 6) (_x32 : ¬ p true 1 6) (_x22 : ¬ p true 0 1) (_x24 : ¬ p true 0 3) (_x25 : ¬ p true 0 4) (_x26 : ¬ p true 0 5) (_x40 : p true 4 5) (_x42 : ¬ p true 5 6) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x30 : p true 1 4) (_x38 : p true 3 5) : False := by
  have h0 : p true 4 6 := Classical.byContradiction (fun t => c3325 h _x26 _x25 _x22 _x39 _x40 t _x30 _x42 _x38 _x32 _x28)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c1145 h _x22 _x24 _x25 _x26 _x32 t _x39 _x42)
  exact c785 h _x29 _x28 h1 h0 _x40 _x38
theorem c7523 (_x32 : ¬ p true 1 6) (_x22 : ¬ p true 0 1) (_x24 : ¬ p true 0 3) (_x25 : ¬ p true 0 4) (_x26 : ¬ p true 0 5) (_x40 : p true 4 5) (_x42 : ¬ p true 5 6) (_x18 : p false 3 6) (_x28 : p true 1 2) (_x34 : p true 2 4) (_x29 : p true 1 3) (_x30 : p true 1 4) (_x38 : p true 3 5) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h1 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h2 : p true 3 6 := Classical.byContradiction (fun t => c7522 h t _x32 _x22 _x24 _x25 _x26 _x40 _x42 _x28 _x29 _x30 _x38)
  have h3 : ¬ p true 2 6 := fun t => c781 h _x30 _x28 t h2 _x38 _x40
  have h4 : ¬ p true 1 5 := fun t => c5074 h h2 _x42 _x22 _x25 _x40 _x24 t _x28 _x26 _x30 _x38 _x34
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h3)
  have h6 : p true 4 6 := Classical.byContradiction (fun t => c7345 h _x22 _x25 h3 _x24 t _x32 _x42 _x34 _x29 _x30 _x38)
  have h7 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h4)
  have h8 : ¬ p true 2 5 := fun t => c769 h _x30 _x28 t _x38 h2 h6
  have h9 : ¬ p false 2 5 := fun t => c288 h h1 h0 h7 t h5 _x18
  exact c14 h h9 h8
theorem c7524 (_x42 : ¬ p true 5 6) (_x13 : ¬ p false 2 4) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 3 6 := Classical.byContradiction (fun t => c7399 h t _x13 _x29 _x9 _x17)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7343 h t _x13 _x29 _x9 _x17)
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h5 : p true 4 5 := Classical.byContradiction (fun t => c7455 h t _x42 _x13 _x29 _x9 _x17)
  have h6 : ¬ p false 0 2 := fun t => c7521 h t _x42 _x13 _x29 _x9 _x17
  have h7 : p true 0 2 := Classical.byContradiction (fun t => c2 h h6 t)
  have h8 : ¬ p false 2 3 := fun t => c5792 h t _x29 h4 h7
  have h9 : ¬ p true 0 5 := fun t => c91 h t h7 h2 h3 _x29 h4
  have h10 : ¬ p true 0 4 := fun t => c73 h t h7 h1 _x29 h4 h5
  have h11 : ¬ p true 0 3 := fun t => c77 h t h7 h1 h3 h5 h4
  have h12 : ¬ p true 0 1 := fun t => c45 h h7 t _x29 h4 h5 h2
  have h13 : p true 2 3 := Classical.byContradiction (fun t => c12 h h8 t)
  have h14 : p true 1 6 := Classical.byContradiction (fun t => c7523 h t h12 h11 h10 h9 h5 _x42 h0 h1 h2 _x29 h3 h4)
  have h15 : ¬ p true 3 6 := fun t => c759 h h14 h1 h2 h5 h4 t
  have h16 : ¬ p true 2 6 := fun t => c815 h h14 _x29 h4 h5 h2 t
  have h17 : ¬ p true 4 6 := fun t => c747 h h14 h1 h13 h4 h5 t
  exact c1142 h h12 h11 h10 h9 h16 h15 h17 _x42
theorem c7525 (_x32 : p true 1 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x42 : p true 5 6) (_x18 : p false 3 6) (_x28 : p true 1 2) (_x34 : p true 2 4) (_x29 : p true 1 3) (_x30 : p true 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : ¬ p true 4 6 := fun t => c765 h _x29 _x28 _x34 t _x42 h0
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h1)
  have h3 : ¬ p true 2 6 := fun t => c817 h _x30 _x29 h0 _x42 t _x34
  have h4 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h3)
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h6 : ¬ p true 3 4 := fun t => c755 h _x32 _x28 _x34 t h0 _x42
  have h7 : ¬ p true 2 3 := fun t => c827 h _x32 _x30 _x34 t h0 _x42
  have h8 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h6)
  have h9 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h7)
  have h10 : ¬ p false 2 5 := fun t => c720 h _x5 _x4 h8 _x18 h4 t
  have h11 : ¬ p true 0 2 := fun t => c5792 h h9 _x29 h0 t
  have h12 : ¬ p false 4 5 := fun t => c740 h h5 _x5 t h8 h9 h4
  have h13 : ¬ p false 5 6 := fun t => c716 h _x5 _x4 h8 h9 h4 t
  have h14 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h11)
  exact c6484 h h10 h8 _x4 h13 h4 _x18 h2 h12 _x3 h9 h14 _x17
theorem c7526 (_x40 : p true 4 5) (_x32 : ¬ p true 1 6) (_x26 : ¬ p true 0 5) (_x25 : ¬ p true 0 4) (_x24 : ¬ p true 0 3) (_x36 : ¬ p true 2 6) (_x42 : p true 5 6) (_x28 : p true 1 2) (_x34 : p true 2 4) (_x29 : p true 1 3) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 4 6 := fun t => c765 h _x29 _x28 _x34 t _x42 _x38
  have h1 : ¬ p true 3 6 := fun t => c761 h _x29 _x28 _x34 _x40 _x42 t
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1146 h t _x24 _x25 _x26 _x32 _x36 h1 h0)
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c1141 h t _x24 _x25 _x26 _x32 _x36 h1 h0)
  exact c45 h h3 h2 _x29 _x38 _x40 _x34
theorem c7527 (_x26 : ¬ p true 0 5) (_x25 : ¬ p true 0 4) (_x24 : ¬ p true 0 3) (_x13 : ¬ p false 2 4) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h1 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7343 h t _x13 _x29 _x9 _x17)
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h5 : p true 5 6 := Classical.byContradiction (fun t => c7524 h t _x13 _x29 _x9 _x17)
  have h6 : ¬ p true 4 6 := fun t => c765 h _x29 h2 h3 t h5 h4
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h6)
  have h8 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h9 : ¬ p true 2 6 := fun t => c817 h h8 _x29 h4 h5 t h3
  have h10 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h9)
  have h11 : p false 3 6 := Classical.byContradiction (fun t => c7399 h t _x13 _x29 _x9 _x17)
  have h12 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h13 : ¬ p true 1 6 := fun t => c7525 h t h12 h0 h1 h5 h11 h2 h3 _x29 h8 _x17
  have h14 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h13)
  have h15 : ¬ p true 4 5 := fun t => c7526 h t h13 _x26 _x25 _x24 h9 h5 h2 h3 _x29 h4
  have h16 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h15)
  have h17 : ¬ p false 1 3 := fun t => c558 h h12 h1 t h14 h7 h16
  have h18 : ¬ p false 2 3 := fun t => c678 h h12 h1 t h10 h7 h16
  have h19 : ¬ p false 2 5 := fun t => c700 h h0 h1 h11 h10 t h16
  have h20 : ¬ p false 1 5 := fun t => c580 h h0 h1 h11 h14 t h16
  have h21 : p true 2 5 := Classical.byContradiction (fun t => c14 h h19 t)
  have h22 : ¬ p true 3 6 := fun t => c825 h h8 _x29 t h5 h21 h3
  have h23 : p true 0 1 := Classical.byContradiction (fun t => c1146 h t _x24 _x25 _x26 h13 h9 h22 h6)
  have h24 : p true 0 2 := Classical.byContradiction (fun t => c1141 h t _x24 _x25 _x26 h13 h9 h22 h6)
  have h25 : ¬ p true 3 4 := fun t => c53 h h24 h23 h8 t h4 h21
  have h26 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h25)
  have h27 : ¬ p false 0 1 := fun t => c538 h h12 t h14 h11 h26 h16
  have h28 : ¬ p false 0 2 := fun t => c658 h h12 t h10 h11 h26 h16
  exact c1186 h h27 h17 _x9 h20 h28 h18 _x13 h19
theorem c7528 (_x5 : p false 0 5) (_x12 : p false 2 3) (_x16 : p false 3 4) (_x2 : p false 0 2) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x20 : p false 4 6) (_x15 : p false 2 6) (_x18 : p false 3 6) (_x17 : ¬ p false 3 5) : False := by
  have h0 : ¬ p false 2 5 := fun t => c720 h _x5 _x4 _x16 _x18 _x15 t
  have h1 : ¬ p false 4 5 := fun t => c658 h _x5 _x2 _x15 _x18 _x16 t
  have h2 : ¬ p false 5 6 := fun t => c716 h _x5 _x4 _x16 _x12 _x15 t
  exact c6484 h h0 _x16 _x4 h2 _x15 _x18 _x20 h1 _x3 _x12 _x2 _x17
theorem c7529 (_x11 : p false 1 6) (_x12 : p false 2 3) (_x16 : p false 3 4) (_x2 : p false 0 2) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x20 : p false 4 6) (_x15 : p false 2 6) (_x18 : p false 3 6) (_x28 : p true 1 2) (_x13 : ¬ p false 2 4) (_x29 : p true 1 3) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h2 : ¬ p false 0 1 := fun t => c4853 h h1 _x4 _x3 _x2 t
  have h3 : ¬ p false 0 5 := fun t => c7528 h t _x12 _x16 _x2 _x4 _x3 _x20 _x15 _x18 _x17
  have h4 : ¬ p false 4 5 := fun t => c6891 h h0 t _x17 _x3 h3 _x4 _x2 _x20 _x15 h2 _x16
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h6 : ¬ p false 1 2 := fun t => c260 h h0 _x4 _x16 _x12 t _x11
  have h7 : p false 2 5 := Classical.byContradiction (fun t => c6478 h _x11 h3 t _x4 _x15 _x20 h4 _x3 _x12 _x2 _x17)
  have h8 : p false 5 6 := Classical.byContradiction (fun t => c6486 h h6 h3 _x4 t _x15 _x18 _x20 h4 _x3 _x12 _x2 _x17)
  have h9 : ¬ p false 1 5 := fun t => c452 h _x4 _x2 h7 t _x11 _x20
  exact c7518 h _x3 h7 _x12 h9 _x20 _x2 h4 h8 _x18 _x28 _x13 h0 _x29 h5
theorem c7530 (_x25 : ¬ p true 0 4) (_x24 : ¬ p true 0 3) (_x13 : ¬ p false 2 4) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7343 h t _x13 _x29 _x9 _x17)
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h4 : p true 5 6 := Classical.byContradiction (fun t => c7524 h t _x13 _x29 _x9 _x17)
  have h5 : ¬ p true 4 6 := fun t => c765 h _x29 h1 h2 t h4 h3
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h5)
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h8 : ¬ p true 2 6 := fun t => c817 h h7 _x29 h3 h4 t h2
  have h9 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h8)
  have h10 : p false 3 6 := Classical.byContradiction (fun t => c7399 h t _x13 _x29 _x9 _x17)
  have h11 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h12 : p true 0 5 := Classical.byContradiction (fun t => c7527 h t _x25 _x24 _x13 _x29 _x9 _x17)
  have h13 : ¬ p true 0 2 := fun t => c91 h h12 t h2 h7 _x29 h3
  have h14 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h13)
  have h15 : ¬ p false 0 1 := fun t => c4853 h h2 h11 h0 h14 t
  have h16 : p true 0 1 := Classical.byContradiction (fun t => c1 h h15 t)
  have h17 : ¬ p true 3 4 := fun t => c27 h h12 h16 h1 h2 t h3
  have h18 : ¬ p true 2 3 := fun t => c47 h h12 h16 h7 h2 t h3
  have h19 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h17)
  have h20 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h18)
  have h21 : ¬ p false 0 5 := fun t => c7528 h t h20 h19 h14 h11 h0 h6 h9 h10 _x17
  have h22 : ¬ p false 1 6 := fun t => c7529 h t h20 h19 h14 h11 h0 h6 h9 h10 h1 _x13 _x29 _x17
  have h23 : ¬ p true 1 6 := fun t => c6892 h _x17 h0 h3 h21 h1 _x25 t h13 h4 h5 h8 h15 h2 h17
  exact c11 h h22 h23
theorem c7531 (_x4 : p false 0 4) (_x2 : p false 0 2) (_x25 : p true 0 4) (_x3 : p false 0 3) (_x42 : p true 5 6) (_x18 : p false 3 6) (_x28 : p true 1 2) (_x34 : p true 2 4) (_x29 : p true 1 3) (_x30 : p true 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : ¬ p true 0 5 := fun t => c135 h t _x25 _x34 _x28 _x29 h0
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h3 : ¬ p true 4 6 := fun t => c765 h _x29 _x28 _x34 t _x42 h0
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h3)
  have h5 : ¬ p true 1 6 := fun t => c7525 h t h2 _x4 _x3 _x42 _x18 _x28 _x34 _x29 _x30 _x17
  have h6 : ¬ p false 0 1 := fun t => c4853 h _x34 _x4 _x3 _x2 t
  have h7 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h5)
  have h8 : p true 0 1 := Classical.byContradiction (fun t => c1 h h6 t)
  have h9 : ¬ p true 2 5 := fun t => c43 h _x25 h8 _x29 h0 t _x34
  have h10 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h9)
  have h11 : ¬ p false 1 5 := fun t => c452 h _x4 _x2 h10 t h7 h4
  have h12 : ¬ p false 2 3 := fun t => c728 h h2 _x4 h4 _x18 t h10
  have h13 : p true 1 5 := Classical.byContradiction (fun t => c10 h h11 t)
  have h14 : p true 2 3 := Classical.byContradiction (fun t => c12 h h12 t)
  exact c63 h _x25 h8 h13 h0 h14 _x34
theorem c7532 (_x22 : p true 0 1) (_x33 : p true 2 3) (_x25 : p true 0 4) (_x42 : p true 5 6) (_x28 : p true 1 2) (_x34 : p true 2 4) (_x29 : p true 1 3) (_x30 : p true 1 4) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 0 6 := fun t => c587 h t _x25 _x30 _x29 _x38 _x42
  have h1 : ¬ p true 0 5 := fun t => c135 h t _x25 _x34 _x28 _x29 _x38
  have h2 : ¬ p true 4 6 := fun t => c765 h _x29 _x28 _x34 t _x42 _x38
  have h3 : ¬ p true 2 6 := fun t => c817 h _x30 _x29 _x38 _x42 t _x34
  have h4 : ¬ p true 2 5 := fun t => c43 h _x25 _x22 _x29 _x38 t _x34
  have h5 : ¬ p true 4 5 := fun t => c25 h _x25 _x22 _x28 _x33 _x38 t
  have h6 : ¬ p true 1 5 := fun t => c63 h _x25 _x22 t _x38 _x33 _x34
  have h7 : ¬ p true 3 6 := fun t => c7368 h _x42 h0 h1 h4 t _x28 _x34 _x29 _x30 _x38
  exact c1903 h h1 h6 h4 h5 h0 h3 h7 h2
theorem c7533 (_x39 : p true 3 6) (_x25 : p true 0 4) (_x42 : p true 5 6) (_x28 : p true 1 2) (_x34 : p true 2 4) (_x29 : p true 1 3) (_x30 : p true 1 4) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 0 6 := fun t => c587 h t _x25 _x30 _x29 _x38 _x42
  have h1 : ¬ p true 0 5 := fun t => c135 h t _x25 _x34 _x28 _x29 _x38
  have h2 : ¬ p true 2 5 := fun t => c825 h _x30 _x29 _x39 _x42 t _x34
  exact c7368 h _x42 h0 h1 h2 _x39 _x28 _x34 _x29 _x30 _x38
theorem c7534 (_x22 : ¬ p true 0 1) (_x23 : ¬ p true 0 2) (_x39 : ¬ p true 3 6) (_x26 : ¬ p true 0 5) (_x24 : ¬ p true 0 3) (_x41 : ¬ p true 4 6) (_x36 : ¬ p true 2 6) (_x42 : p true 5 6) (_x18 : p false 3 6) (_x28 : p true 1 2) (_x34 : p true 2 4) (_x6 : p false 0 6) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h2 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h4 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h7 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h8 : p true 1 6 := Classical.byContradiction (fun t => c1156 h _x22 _x23 _x24 _x26 t _x36 _x39 _x41)
  have h9 : ¬ p true 3 4 := fun t => c755 h h8 _x28 _x34 t h6 _x42
  have h10 : ¬ p true 2 3 := fun t => c827 h h8 h5 _x34 t h6 _x42
  have h11 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h9)
  have h12 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h10)
  have h13 : ¬ p false 1 6 := fun t => c188 h h0 h7 t h3 h11 h12
  have h14 : ¬ p false 2 5 := fun t => c688 h h1 h2 h11 h3 h4 t
  have h15 : ¬ p false 4 5 := fun t => c658 h h1 h0 h4 _x18 h11 t
  have h16 : ¬ p false 1 2 := fun t => c142 h _x6 h7 t h12 h11 h3
  have h17 : ¬ p false 1 3 := fun t => c160 h h0 h7 t h11 h3 h4
  have h18 : ¬ p false 5 6 := fun t => c624 h h1 h0 h12 h11 h3 t
  exact c1312 h h16 h17 _x9 h13 h14 _x17 h15 h18
theorem c7535 (_x23 : ¬ p true 0 2) (_x24 : ¬ p true 0 3) (_x13 : ¬ p false 2 4) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7343 h t _x13 _x29 _x9 _x17)
  have h4 : p true 5 6 := Classical.byContradiction (fun t => c7524 h t _x13 _x29 _x9 _x17)
  have h5 : p true 0 4 := Classical.byContradiction (fun t => c7530 h t _x24 _x13 _x29 _x9 _x17)
  have h6 : ¬ p true 3 6 := fun t => c7533 h t h5 h4 h3 h2 _x29 h1 h0
  have h7 : ¬ p true 0 5 := fun t => c135 h t h5 h2 h3 _x29 h0
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h7)
  have h9 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h10 : ¬ p true 4 6 := fun t => c765 h _x29 h3 h2 t h4 h0
  have h11 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h10)
  have h12 : ¬ p true 2 6 := fun t => c817 h h1 _x29 h0 h4 t h2
  have h13 : p false 3 6 := Classical.byContradiction (fun t => c7399 h t _x13 _x29 _x9 _x17)
  have h14 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h15 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h16 : ¬ p false 0 4 := fun t => c7531 h t h15 h5 h9 h4 h13 h3 h2 _x29 h1 _x17
  have h17 : p true 0 1 := Classical.byContradiction (fun t => c7534 h t _x23 h6 h7 _x24 h10 h12 h4 h13 h3 h2 h14 _x9 _x17)
  have h18 : ¬ p true 2 5 := fun t => c43 h h5 h17 _x29 h0 t h2
  have h19 : ¬ p true 2 3 := fun t => c7532 h h17 t h5 h4 h3 h2 _x29 h1 h0
  have h20 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h18)
  have h21 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h19)
  have h22 : ¬ p false 3 4 := fun t => c730 h h14 h8 h20 h21 t h11
  have h23 : ¬ p false 4 5 := fun t => c652 h h9 h15 h20 t h11 h13
  have h24 : p true 3 4 := Classical.byContradiction (fun t => c16 h h22 t)
  have h25 : ¬ p true 1 6 := fun t => c755 h t h3 h2 h24 h0 h4
  have h26 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h25)
  have h27 : ¬ p false 1 5 := fun t => c332 h h9 h15 h20 t h26 h13
  have h28 : ¬ p false 1 3 := fun t => c376 h h14 h8 h20 h21 t h26
  have h29 : ¬ p false 1 2 := fun t => c366 h h8 h9 h13 h26 t h20
  have h30 : ¬ p false 0 1 := fun t => c302 h h8 t h26 h13 h21 h20
  exact c1286 h h30 h29 h28 h27 h16 _x13 h22 h23
theorem c7536 (_x23 : p true 0 2) (_x25 : p true 0 4) (_x36 : ¬ p true 2 6) (_x38 : p true 3 5) (_x40 : ¬ p true 4 5) (_x28 : p true 1 2) (_x34 : p true 2 4) (_x29 : p true 1 3) (_x30 : p true 1 4) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c7411 h _x23 _x25 _x36 t _x40 _x28 _x34 _x29 _x30 _x38)
  exact c103 h _x25 _x23 h0 _x38 _x29 _x30
theorem c7537 (_x24 : ¬ p true 0 3) (_x13 : ¬ p false 2 4) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h3 : p true 5 6 := Classical.byContradiction (fun t => c7524 h t _x13 _x29 _x9 _x17)
  have h4 : ¬ p true 2 6 := fun t => c817 h h0 _x29 h1 h3 t h2
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7343 h t _x13 _x29 _x9 _x17)
  have h6 : p true 0 4 := Classical.byContradiction (fun t => c7530 h t _x24 _x13 _x29 _x9 _x17)
  have h7 : p true 0 2 := Classical.byContradiction (fun t => c7535 h t _x24 _x13 _x29 _x9 _x17)
  have h8 : ¬ p true 4 5 := fun t => c73 h h6 h7 h5 _x29 h1 t
  exact c7536 h h7 h6 h4 h1 h8 h5 h2 _x29 h0
theorem c7538 (_x25 : p true 0 4) (_x13 : ¬ p false 2 4) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 0 3 := Classical.byContradiction (fun t => c7537 h t _x13 _x29 _x9 _x17)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7343 h t _x13 _x29 _x9 _x17)
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h4 : p true 5 6 := Classical.byContradiction (fun t => c7524 h t _x13 _x29 _x9 _x17)
  have h5 : ¬ p true 4 6 := fun t => c765 h _x29 h1 h2 t h4 h3
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h5)
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h8 : ¬ p true 2 6 := fun t => c817 h h7 _x29 h3 h4 t h2
  have h9 : p false 3 6 := Classical.byContradiction (fun t => c7399 h t _x13 _x29 _x9 _x17)
  have h10 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h11 : ¬ p true 0 5 := fun t => c135 h t _x25 h2 h1 _x29 h3
  have h12 : ¬ p true 2 5 := fun t => c129 h _x25 h0 h3 t h1 h7
  have h13 : ¬ p true 1 5 := fun t => c127 h _x25 h0 h3 t h1 h2
  have h14 : ¬ p true 0 6 := fun t => c587 h t _x25 h7 _x29 h3 h4
  have h15 : ¬ p true 1 6 := fun t => c577 h _x25 h0 h3 h4 t h7
  have h16 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h11)
  have h17 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h12)
  have h18 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h13)
  have h19 : p true 4 5 := Classical.byContradiction (fun t => c1905 h h11 h13 h12 t h14 h15 h8 h5)
  have h20 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h15)
  have h21 : ¬ p true 0 2 := fun t => c73 h _x25 t h1 _x29 h3 h19
  have h22 : ¬ p true 0 1 := fun t => c29 h h0 t h1 h2 h19 h3
  have h23 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h21)
  have h24 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h22)
  have h25 : ¬ p false 4 5 := fun t => c424 h h23 h24 h20 h6 t h17
  have h26 : ¬ p false 2 3 := fun t => c328 h h16 h23 t h9 h20 h18
  exact c7514 h h17 h26 h18 h20 h6 h23 h25 h9 _x13 h10 _x9 _x17
theorem c7539 (_x40 : p true 4 5) (_x23 : ¬ p true 0 2) (_x25 : ¬ p true 0 4) (_x24 : p true 0 3) (_x42 : p true 5 6) (_x18 : p false 3 6) (_x28 : p true 1 2) (_x34 : p true 2 4) (_x6 : p false 0 6) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x38 : p true 3 5) : False := by
  have h0 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h2 : ¬ p true 4 6 := fun t => c765 h _x29 _x28 _x34 t _x42 _x38
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h2)
  have h4 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h5 : ¬ p true 2 6 := fun t => c817 h h4 _x29 _x38 _x42 t _x34
  have h6 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h5)
  have h7 : ¬ p true 3 6 := fun t => c761 h _x29 _x28 _x34 _x40 _x42 t
  have h8 : ¬ p true 0 1 := fun t => c29 h _x24 t _x28 _x34 _x40 _x38
  have h9 : ¬ p true 0 5 := fun t => c107 h t _x24 _x29 _x28 _x34 _x40
  have h10 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h8)
  have h11 : p true 1 6 := Classical.byContradiction (fun t => c1151 h h8 _x23 _x25 h9 t h5 h7 h2)
  have h12 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h9)
  have h13 : ¬ p true 3 4 := fun t => c755 h h11 _x28 _x34 t _x38 _x42
  have h14 : ¬ p true 2 3 := fun t => c827 h h11 h4 _x34 t _x38 _x42
  have h15 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h13)
  have h16 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h14)
  have h17 : ¬ p false 2 5 := fun t => c720 h h12 h1 h15 _x18 h6 t
  have h18 : ¬ p false 4 5 := fun t => c658 h h12 h0 h6 _x18 h15 t
  have h19 : ¬ p false 1 2 := fun t => c142 h _x6 h10 t h16 h15 h3
  have h20 : ¬ p false 1 3 := fun t => c160 h h0 h10 t h15 h3 h6
  exact c3754 h h16 h18 h17 h15 _x9 h20 h3 h6 h19 h12 h1 h0 h10
theorem c7540 (_x5 : p false 0 5) (_x3 : ¬ p false 0 3) (_x22 : ¬ p true 0 1) (_x19 : p false 4 5) (_x23 : ¬ p true 0 2) (_x41 : ¬ p true 4 6) (_x36 : ¬ p true 2 6) (_x42 : p true 5 6) (_x18 : p false 3 6) (_x28 : p true 1 2) (_x34 : p true 2 4) (_x6 : p false 0 6) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h4 : ¬ p false 1 5 := fun t => c412 h h0 h3 t _x19 h1 h2
  have h5 : p true 1 5 := Classical.byContradiction (fun t => c10 h h4 t)
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h8 : ¬ p false 3 4 := fun t => c658 h _x5 h0 h2 _x18 t _x19
  have h9 : ¬ p false 2 3 := fun t => c630 h _x5 h0 t _x18 h1 _x19
  have h10 : ¬ p false 1 2 := fun t => c390 h _x5 h3 t h2 h1 _x19
  have h11 : p true 3 4 := Classical.byContradiction (fun t => c16 h h8 t)
  have h12 : p false 1 6 := Classical.byContradiction (fun t => c1216 h h10 _x9 h4 t _x3 h9 h8 _x17)
  have h13 : p true 2 3 := Classical.byContradiction (fun t => c12 h h9 t)
  have h14 : ¬ p false 2 5 := fun t => c7421 h h0 h1 h4 h10 h12 h9 t _x19 _x18 _x6 _x9 _x17
  have h15 : ¬ p true 1 6 := fun t => c755 h t _x28 _x34 h11 h7 _x42
  have h16 : ¬ p true 3 6 := fun t => c757 h h5 _x28 _x34 h11 t _x42
  have h17 : ¬ p true 2 5 := fun t => c3719 h _x23 _x22 h5 _x34 h15 h16 h6 h13 h11 _x41 _x36 t _x28
  exact c14 h h14 h17
theorem c7541 (_x22 : ¬ p true 0 1) (_x23 : ¬ p true 0 2) (_x13 : ¬ p false 2 4) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7343 h t _x13 _x29 _x9 _x17)
  have h4 : p false 3 6 := Classical.byContradiction (fun t => c7399 h t _x13 _x29 _x9 _x17)
  have h5 : p true 5 6 := Classical.byContradiction (fun t => c7524 h t _x13 _x29 _x9 _x17)
  have h6 : p true 0 3 := Classical.byContradiction (fun t => c7537 h t _x13 _x29 _x9 _x17)
  have h7 : ¬ p true 0 4 := fun t => c7538 h t _x13 _x29 _x9 _x17
  have h8 : ¬ p true 4 5 := fun t => c7539 h t _x23 h7 h6 h5 h4 h3 h2 h1 _x29 _x9 h0
  have h9 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h8)
  have h10 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h11 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h7)
  have h12 : ¬ p true 4 6 := fun t => c765 h _x29 h3 h2 t h5 h0
  have h13 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h12)
  have h14 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h15 : ¬ p true 2 6 := fun t => c817 h h14 _x29 h0 h5 t h2
  have h16 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h15)
  have h17 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h18 : ¬ p false 0 3 := fun t => c4853 h h2 h11 t h10 h17
  have h19 : ¬ p false 1 5 := fun t => c412 h h10 h17 t h9 h13 h16
  have h20 : p true 1 5 := Classical.byContradiction (fun t => c10 h h19 t)
  have h21 : ¬ p false 0 5 := fun t => c7540 h t h18 _x22 h9 _x23 h12 h15 h5 h4 h3 h2 h1 _x9 _x17
  have h22 : p true 0 5 := Classical.byContradiction (fun t => c5 h h21 t)
  have h23 : ¬ p true 2 5 := fun t => c111 h h22 h6 _x29 h14 h2 t
  exact c7385 h h22 h23 _x23 h15 h7 h20 h12 h6 h3 h2 _x29 h14
theorem c7542 (_x23 : ¬ p true 0 2) (_x13 : ¬ p false 2 4) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : ¬ p true 0 4 := fun t => c7538 h t _x13 _x29 _x9 _x17
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h0)
  have h2 : p true 0 3 := Classical.byContradiction (fun t => c7537 h t _x13 _x29 _x9 _x17)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7343 h t _x13 _x29 _x9 _x17)
  have h4 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h6 : p true 5 6 := Classical.byContradiction (fun t => c7524 h t _x13 _x29 _x9 _x17)
  have h7 : ¬ p true 4 6 := fun t => c765 h _x29 h3 h4 t h6 h5
  have h8 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h7)
  have h9 : p false 3 6 := Classical.byContradiction (fun t => c7399 h t _x13 _x29 _x9 _x17)
  have h10 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h11 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h12 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h13 : ¬ p true 4 5 := fun t => c7539 h t _x23 h0 h2 h6 h9 h3 h4 h10 _x29 _x9 h5
  have h14 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h13)
  have h15 : p true 0 1 := Classical.byContradiction (fun t => c7541 h t _x23 _x13 _x29 _x9 _x17)
  have h16 : ¬ p true 2 5 := fun t => c49 h h2 h15 h11 h4 t h5
  have h17 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h16)
  have h18 : ¬ p true 1 6 := fun t => c7397 h h6 _x23 h16 h0 h13 t h7 h3 h4 _x29 h11 h5
  have h19 : ¬ p false 2 3 := fun t => c722 h h10 h1 h14 h17 t h9
  have h20 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h18)
  have h21 : ¬ p false 1 5 := fun t => c452 h h1 h12 h17 t h20 h8
  have h22 : ¬ p false 1 2 := fun t => c484 h h10 h1 h14 h17 t h20
  exact c7421 h h12 h8 h21 h22 h20 h19 h17 h14 h9 h10 _x9 _x17
theorem c7543 (_x13 : ¬ p false 2 4) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7343 h t _x13 _x29 _x9 _x17)
  have h4 : p false 3 6 := Classical.byContradiction (fun t => c7399 h t _x13 _x29 _x9 _x17)
  have h5 : p true 5 6 := Classical.byContradiction (fun t => c7524 h t _x13 _x29 _x9 _x17)
  have h6 : ¬ p true 2 6 := fun t => c817 h h0 _x29 h1 h5 t h2
  have h7 : ¬ p true 4 6 := fun t => c765 h _x29 h3 h2 t h5 h1
  have h8 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h6)
  have h9 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h7)
  have h10 : p true 0 3 := Classical.byContradiction (fun t => c7537 h t _x13 _x29 _x9 _x17)
  have h11 : ¬ p true 0 4 := fun t => c7538 h t _x13 _x29 _x9 _x17
  have h12 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h11)
  have h13 : p true 0 2 := Classical.byContradiction (fun t => c7542 h t _x13 _x29 _x9 _x17)
  have h14 : ¬ p true 0 5 := fun t => c91 h t h13 h2 h0 _x29 h1
  have h15 : ¬ p true 0 6 := fun t => c311 h t h13 h3 _x29 h1 h5
  have h16 : ¬ p true 4 5 := fun t => c77 h h10 h13 h3 h0 t h1
  have h17 : ¬ p true 1 6 := fun t => c321 h h10 h13 h3 t h5 h1
  have h18 : ¬ p true 1 5 := fun t => c93 h h10 h13 h2 h0 t h1
  have h19 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h14)
  have h20 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h16)
  have h21 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h17)
  have h22 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h18)
  have h23 : p true 2 5 := Classical.byContradiction (fun t => c1905 h h14 h18 t h16 h15 h17 h6 h7)
  have h24 : ¬ p false 3 4 := fun t => c600 h h19 h12 t h4 h21 h22
  have h25 : ¬ p false 1 3 := fun t => c608 h h19 h12 h9 h4 t h22
  have h26 : ¬ p false 1 2 := fun t => c488 h h19 h12 h9 h8 t h22
  have h27 : ¬ p false 0 2 := fun t => c460 h h12 t h8 h21 h22 h20
  have h28 : ¬ p false 0 3 := fun t => c580 h h12 t h4 h21 h22 h20
  have h29 : ¬ p true 0 1 := fun t => c49 h h10 t h0 h2 h23 h1
  have h30 : p false 2 5 := Classical.byContradiction (fun t => c1436 h h27 h26 _x13 t h28 h25 h24 _x17)
  have h31 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h29)
  exact c420 h h12 h31 h21 h8 h30 h20
theorem c7544 (_x1 : p false 0 1) (_x42 : p true 5 6) (_x23 : p true 0 2) (_x34 : p true 2 4) (_x28 : p true 1 2) (_x13 : p false 2 4) (_x29 : p true 1 3) (_x30 : p true 1 4) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p false 2 3 := fun t => c5792 h t _x29 _x38 _x23
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c12 h h0 t)
  have h2 : ¬ p true 1 6 := fun t => c827 h t _x30 _x34 h1 _x38 _x42
  have h3 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h2)
  have h4 : ¬ p true 4 6 := fun t => c765 h _x29 _x28 _x34 t _x42 _x38
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h4)
  have h6 : ¬ p true 2 6 := fun t => c817 h _x30 _x29 _x38 _x42 t _x34
  have h7 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h6)
  have h8 : ¬ p true 0 5 := fun t => c91 h t _x23 _x34 _x30 _x29 _x38
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h8)
  have h10 : ¬ p false 2 5 := fun t => c422 h h9 _x1 h3 h5 _x13 t
  have h11 : ¬ p false 4 5 := fun t => c418 h h9 _x1 h3 h7 _x13 t
  have h12 : p true 2 5 := Classical.byContradiction (fun t => c14 h h10 t)
  have h13 : p true 4 5 := Classical.byContradiction (fun t => c19 h h11 t)
  have h14 : ¬ p true 0 4 := fun t => c103 h t _x23 h12 _x38 _x29 _x30
  have h15 : p true 0 3 := Classical.byContradiction (fun t => c7526 h h13 h2 h8 h14 t h6 _x42 _x28 _x34 _x29 _x38)
  exact c77 h h15 _x23 _x28 _x30 h13 _x38
theorem c7545 (_x42 : p true 5 6) (_x23 : p true 0 2) (_x34 : p true 2 4) (_x28 : p true 1 2) (_x13 : p false 2 4) (_x29 : p true 1 3) (_x30 : p true 1 4) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 0 5 := fun t => c91 h t _x23 _x34 _x30 _x29 _x38
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h0)
  have h2 : ¬ p false 2 3 := fun t => c5792 h t _x29 _x38 _x23
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c12 h h2 t)
  have h4 : ¬ p true 2 6 := fun t => c817 h _x30 _x29 _x38 _x42 t _x34
  have h5 : ¬ p true 1 6 := fun t => c827 h t _x30 _x34 h3 _x38 _x42
  have h6 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h4)
  have h7 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h5)
  have h8 : ¬ p false 0 1 := fun t => c7544 h t _x42 _x23 _x34 _x28 _x13 _x29 _x30 _x38
  have h9 : p true 0 1 := Classical.byContradiction (fun t => c1 h h8 t)
  have h10 : ¬ p true 4 5 := fun t => c45 h _x23 h9 _x29 _x38 t _x34
  have h11 : ¬ p true 0 4 := fun t => c7532 h h9 h3 t _x42 _x28 _x34 _x29 _x30 _x38
  have h12 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h10)
  have h13 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h11)
  have h14 : ¬ p false 1 5 := fun t => c480 h h1 h13 _x13 h6 h7 t
  have h15 : p true 1 5 := Classical.byContradiction (fun t => c10 h h14 t)
  have h16 : ¬ p true 3 6 := fun t => c297 h _x23 h9 h15 _x42 t h3
  have h17 : ¬ p true 0 3 := fun t => c93 h t _x23 _x34 _x30 h15 _x38
  have h18 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h16)
  have h19 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h17)
  exact c698 h h1 h19 h18 h6 _x13 h12
theorem c7546 (_x15 : p false 2 6) (_x11 : p false 1 6) (_x3 : p false 0 3) (_x4 : p false 0 4) (_x19 : p false 4 5) (_x21 : p false 5 6) (_x5 : p false 0 5) (_x12 : ¬ p false 2 3) (_x13 : p false 2 4) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : ¬ p false 1 2 := fun t => c476 h _x5 _x4 _x13 t _x11 _x21
  have h1 : ¬ p false 3 4 := fun t => c684 h _x5 _x3 t _x13 _x15 _x21
  have h2 : ¬ p false 3 6 := fun t => c698 h _x5 _x3 t _x15 _x13 _x19
  have h3 : ¬ p false 0 1 := fun t => c418 h _x5 t _x11 _x15 _x13 _x19
  have h4 : ¬ p false 1 5 := fun t => c480 h _x5 _x4 _x13 _x15 _x11 t
  exact c1232 h h3 h0 _x9 h4 _x12 h1 _x17 h2
theorem c7547 (_x39 : p true 3 6) (_x36 : p true 2 6) (_x11 : p false 1 6) (_x3 : p false 0 3) (_x19 : p false 4 5) (_x22 : p true 0 1) (_x23 : p true 0 2) (_x6 : p false 0 6) (_x30 : p true 1 4) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 1 5 := fun t => c293 h _x23 _x22 t _x38 _x39 _x36
  have h1 : ¬ p true 3 4 := fun t => c173 h _x23 _x22 _x30 t _x39 _x36
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h0)
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h1)
  exact c566 h _x6 _x3 h3 _x19 h2 _x11
theorem c7548 (_x11 : p false 1 6) (_x3 : p false 0 3) (_x4 : p false 0 4) (_x22 : p true 0 1) (_x21 : p false 5 6) (_x23 : p true 0 2) (_x34 : p true 2 4) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : ¬ p true 4 5 := fun t => c45 h _x23 _x22 _x29 h0 t _x34
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h1)
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h4 : ¬ p true 0 5 := fun t => c91 h t _x23 _x34 h3 _x29 h0
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h4)
  have h6 : ¬ p false 2 3 := fun t => c5792 h t _x29 h0 _x23
  have h7 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h9 : ¬ p false 1 3 := fun t => c560 h _x4 _x3 t _x11 _x21 h2
  have h10 : ¬ p false 2 6 := fun t => c7546 h t _x11 _x3 _x4 h2 _x21 h5 h6 h7 _x9 _x17
  have h11 : p true 2 6 := Classical.byContradiction (fun t => c15 h h10 t)
  have h12 : ¬ p true 3 6 := fun t => c7547 h t h11 _x11 _x3 h2 _x22 _x23 h8 h3 h0
  have h13 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h12)
  have h14 : ¬ p false 0 2 := fun t => c640 h _x3 t h7 h2 _x21 h13
  have h15 : ¬ p false 1 5 := fun t => c580 h _x4 _x3 h13 _x11 t h2
  have h16 : ¬ p false 2 5 := fun t => c704 h _x4 _x3 h13 _x21 t h7
  have h17 : p false 0 1 := Classical.byContradiction (fun t => c1184 h t h9 _x9 h15 h14 h6 h16 h10)
  have h18 : ¬ p false 3 4 := fun t => c538 h h5 h17 _x11 h13 t h2
  have h19 : p true 1 5 := Classical.byContradiction (fun t => c10 h h15 t)
  have h20 : p true 3 4 := Classical.byContradiction (fun t => c16 h h18 t)
  exact c65 h _x23 _x22 h19 h0 h20 _x34
theorem c7549 (_x10 : ¬ p false 1 5) (_x14 : ¬ p false 2 5) (_x2 : ¬ p false 0 2) (_x18 : p false 3 6) (_x15 : ¬ p false 2 6) (_x11 : ¬ p false 1 6) (_x4 : p false 0 4) (_x19 : p false 4 5) (_x21 : p false 5 6) (_x12 : ¬ p false 2 3) (_x9 : ¬ p false 1 4) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c1164 h t _x9 _x10 _x11 _x2 _x12 _x14 _x15)
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c1169 h t _x9 _x10 _x11 _x2 _x12 _x14 _x15)
  exact c512 h _x4 h1 h0 _x18 _x21 _x19
theorem c7550 (_x18 : p false 3 6) (_x15 : ¬ p false 2 6) (_x11 : ¬ p false 1 6) (_x3 : p false 0 3) (_x25 : ¬ p true 0 4) (_x19 : p false 4 5) (_x22 : p true 0 1) (_x42 : ¬ p true 5 6) (_x26 : ¬ p true 0 5) (_x12 : ¬ p false 2 3) (_x34 : p true 2 4) (_x13 : p false 2 4) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x38 : p true 3 5) : False := by
  have h0 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h2 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h4 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h5 : ¬ p false 0 2 := fun t => c640 h _x3 t _x13 _x19 h2 _x18
  have h6 : ¬ p false 2 5 := fun t => c704 h h1 _x3 _x18 h2 t _x13
  have h7 : p true 2 5 := Classical.byContradiction (fun t => c14 h h6 t)
  have h8 : ¬ p true 4 6 := fun t => c811 h h0 _x29 _x38 h7 _x34 t
  have h9 : ¬ p true 3 4 := fun t => c7205 h h7 t h0 _x26 _x25 _x42 _x22 _x34 _x29 h4 _x38
  have h10 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h8)
  have h11 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h9)
  have h12 : p false 1 5 := Classical.byContradiction (fun t => c7549 h t h6 h5 _x18 _x15 _x11 h1 _x19 h2 _x12 _x9)
  have h13 : ¬ p false 1 3 := fun t => c608 h h3 h1 h10 _x18 t h12
  have h14 : ¬ p false 0 1 := fun t => c534 h h1 t h12 h2 _x18 h11
  exact c1179 h h14 h13 _x9 _x11 h5 _x12 h6 _x15
theorem c7551 (_x39 : p true 3 6) (_x32 : p true 1 6) (_x3 : p false 0 3) (_x22 : p true 0 1) (_x21 : p false 5 6) (_x23 : p true 0 2) (_x34 : p true 2 4) (_x13 : p false 2 4) (_x6 : p false 0 6) (_x30 : p true 1 4) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 3 4 := fun t => c185 h _x23 _x22 _x32 _x39 t _x34
  have h1 : ¬ p true 2 5 := fun t => c831 h _x32 _x30 _x34 t _x38 _x39
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h0)
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h1)
  exact c682 h _x6 _x3 h2 _x13 h3 _x21
theorem c7552 (_x3 : p false 0 3) (_x25 : ¬ p true 0 4) (_x22 : p true 0 1) (_x42 : ¬ p true 5 6) (_x23 : p true 0 2) (_x34 : p true 2 4) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : ¬ p true 4 5 := fun t => c45 h _x23 _x22 _x29 h1 t _x34
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h2)
  have h4 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h6 : ¬ p true 0 5 := fun t => c91 h t _x23 _x34 h5 _x29 h1
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h6)
  have h8 : ¬ p false 2 3 := fun t => c5792 h t _x29 h1 _x23
  have h9 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h10 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h11 : ¬ p false 1 6 := fun t => c7548 h t _x3 h0 _x22 h4 _x23 _x34 _x29 _x9 _x17
  have h12 : p true 1 6 := Classical.byContradiction (fun t => c11 h h11 t)
  have h13 : ¬ p true 3 6 := fun t => c7551 h t h12 _x3 _x22 h4 _x23 _x34 h9 h10 h5 h1
  have h14 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h13)
  have h15 : ¬ p false 2 6 := fun t => c698 h h7 _x3 h14 t h9 h3
  exact c7550 h h14 h15 h11 _x3 _x25 h3 _x22 _x42 h6 h8 _x34 h9 _x29 _x9 h1
theorem c7553 (_x25 : ¬ p true 0 4) (_x22 : p true 0 1) (_x42 : ¬ p true 5 6) (_x23 : p true 0 2) (_x34 : p true 2 4) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : ¬ p true 0 5 := fun t => c91 h t _x23 _x34 h1 _x29 h2
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h5 : ¬ p false 2 3 := fun t => c5792 h t _x29 h2 _x23
  have h6 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h8 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h9 : ¬ p false 0 3 := fun t => c7552 h t _x25 _x22 _x42 _x23 _x34 _x29 _x9 _x17
  have h10 : p true 0 3 := Classical.byContradiction (fun t => c3 h h9 t)
  have h11 : ¬ p true 1 5 := fun t => c93 h h10 _x23 _x34 h1 t h2
  have h12 : ¬ p true 2 5 := fun t => c49 h h10 _x22 h1 _x34 t h2
  have h13 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h11)
  have h14 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h12)
  have h15 : ¬ p false 1 2 := fun t => c474 h h7 h8 h6 t h13 h0
  have h16 : ¬ p false 1 6 := fun t => c478 h h7 h8 h6 h14 h13 t
  have h17 : p true 1 6 := Classical.byContradiction (fun t => c11 h h16 t)
  have h18 : ¬ p true 4 6 := fun t => c217 h h10 _x23 _x34 t h17 _x29
  have h19 : ¬ p true 3 6 := fun t => c213 h h10 _x23 _x34 h1 h17 t
  have h20 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h18)
  have h21 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h19)
  have h22 : ¬ p false 0 1 := fun t => c406 h h7 t h13 h14 h6 h20
  have h23 : ¬ p false 3 4 := fun t => c732 h h7 h4 h14 h6 t h21
  exact c1231 h h22 h15 _x9 h16 h9 h5 h23 _x17
theorem c7554 (_x22 : p true 0 1) (_x23 : p true 0 2) (_x34 : p true 2 4) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h3 : ¬ p true 5 6 := fun t => c7545 h t _x23 _x34 _x28 h2 _x29 h1 h0
  have h4 : ¬ p true 0 5 := fun t => c91 h t _x23 _x34 h1 _x29 h0
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h4)
  have h6 : ¬ p false 2 3 := fun t => c5792 h t _x29 h0 _x23
  have h7 : p true 2 3 := Classical.byContradiction (fun t => c12 h h6 t)
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h9 : ¬ p true 4 5 := fun t => c45 h _x23 _x22 _x29 h0 t _x34
  have h10 : p true 0 4 := Classical.byContradiction (fun t => c7553 h t _x22 h3 _x23 _x34 _x29 _x9 _x17)
  have h11 : p true 2 6 := Classical.byContradiction (fun t => c7536 h _x23 h10 t h0 h9 _x28 _x34 _x29 h1)
  have h12 : ¬ p true 3 6 := fun t => c223 h h10 _x23 h11 t _x29 h1
  have h13 : ¬ p true 2 5 := fun t => c103 h h10 _x23 t h0 _x29 h1
  have h14 : ¬ p true 0 6 := fun t => c253 h t h10 h1 _x29 h7 h11
  have h15 : ¬ p true 1 5 := fun t => c63 h h10 _x22 t h0 h7 _x34
  have h16 : ¬ p true 4 6 := fun t => c157 h h10 _x22 _x29 h7 h11 t
  have h17 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h12)
  have h18 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h13)
  have h19 : p true 1 6 := Classical.byContradiction (fun t => c1904 h h4 h15 h13 h9 h14 t h12 h16)
  have h20 : ¬ p false 3 4 := fun t => c732 h h8 h5 h18 h2 t h17
  have h21 : ¬ p true 3 4 := fun t => c219 h h10 _x23 h11 h19 _x29 t
  exact c16 h h20 h21
theorem c7555 (_x25 : p true 0 4) (_x32 : p true 1 6) (_x23 : p true 0 2) (_x34 : p true 2 4) (_x28 : p true 1 2) (_x13 : p false 2 4) (_x6 : p false 0 6) (_x29 : p true 1 3) (_x30 : p true 1 4) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 5 6 := fun t => c7545 h t _x23 _x34 _x28 _x13 _x29 _x30 _x38
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h0)
  have h2 : ¬ p true 4 5 := fun t => c73 h _x25 _x23 _x28 _x29 _x38 t
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c7536 h _x23 _x25 t _x38 h2 _x28 _x34 _x29 _x30)
  have h4 : ¬ p true 2 5 := fun t => c103 h _x25 _x23 t _x38 _x29 _x30
  have h5 : ¬ p true 0 3 := fun t => c233 h _x25 t _x29 _x32 h3 _x34
  have h6 : ¬ p true 3 4 := fun t => c219 h _x25 _x23 h3 _x32 _x29 t
  have h7 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h4)
  have h8 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h5)
  have h9 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h6)
  exact c682 h _x6 h8 h9 _x13 h7 h1
theorem c7556 (_x14 : p false 2 5) (_x4 : p false 0 4) (_x32 : p true 1 6) (_x18 : p false 3 6) (_x1 : p false 0 1) (_x21 : p false 5 6) (_x5 : p false 0 5) (_x23 : p true 0 2) (_x34 : p true 2 4) (_x28 : p true 1 2) (_x13 : p false 2 4) (_x6 : p false 0 6) (_x30 : p true 1 4) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p false 3 4 := fun t => c732 h _x6 _x5 _x14 _x13 t _x18
  have h1 : ¬ p false 0 3 := fun t => c704 h _x4 t _x18 _x21 _x14 _x13
  have h2 : p true 3 4 := Classical.byContradiction (fun t => c16 h h0 t)
  have h3 : p true 0 3 := Classical.byContradiction (fun t => c3 h h1 t)
  have h4 : ¬ p true 4 5 := fun t => c77 h h3 _x23 _x28 _x30 t _x38
  have h5 : ¬ p true 1 5 := fun t => c93 h h3 _x23 _x34 _x30 t _x38
  have h6 : ¬ p true 2 6 := fun t => c221 h h3 _x23 t _x32 _x30 h2
  have h7 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h4)
  have h8 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h5)
  have h9 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h6)
  exact c410 h _x6 _x1 h8 h7 _x13 h9
theorem c7557 (_x37 : p true 3 4) (_x39 : ¬ p true 3 6) (_x41 : ¬ p true 4 6) (_x35 : p true 2 5) (_x4 : p false 0 4) (_x32 : p true 1 6) (_x22 : ¬ p true 0 1) (_x42 : ¬ p true 5 6) (_x33 : p true 2 3) (_x34 : p true 2 4) (_x28 : p true 1 2) (_x13 : p false 2 4) (_x30 : p true 1 4) (_x38 : p true 3 5) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h2 : ¬ p true 2 6 := fun t => c839 h _x32 _x30 _x37 _x38 _x35 t
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h2)
  have h4 : ¬ p true 1 5 := fun t => c3621 h _x22 _x39 _x34 _x30 _x37 _x41 t _x33 _x38 _x42 h2 _x35 _x28
  have h5 : ¬ p false 1 5 := fun t => c414 h _x4 h0 t h1 h3 _x13
  exact c10 h h5 h4
theorem c7558 (_x39 : ¬ p true 3 6) (_x14 : ¬ p false 2 5) (_x25 : ¬ p true 0 4) (_x32 : p true 1 6) (_x18 : p false 3 6) (_x22 : ¬ p true 0 1) (_x23 : p true 0 2) (_x34 : p true 2 4) (_x28 : p true 1 2) (_x13 : p false 2 4) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x38 : p true 3 5) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : ¬ p true 4 6 := fun t => c811 h _x32 _x29 _x38 h0 _x34 t
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h4 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h5 : ¬ p true 5 6 := fun t => c7545 h t _x23 _x34 _x28 _x13 _x29 h4 _x38
  have h6 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h5)
  have h7 : ¬ p true 0 5 := fun t => c91 h t _x23 _x34 h4 _x29 _x38
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h7)
  have h9 : ¬ p false 2 3 := fun t => c5792 h t _x29 _x38 _x23
  have h10 : p true 2 3 := Classical.byContradiction (fun t => c12 h h9 t)
  have h11 : ¬ p true 3 4 := fun t => c7557 h t _x39 h1 h0 h2 _x32 _x22 h5 h10 _x34 _x28 _x13 h4 _x38
  have h12 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h11)
  have h13 : ¬ p false 0 2 := fun t => c636 h h8 t _x13 h12 _x18 h6
  have h14 : ¬ p false 1 5 := fun t => c534 h h2 h3 t h6 _x18 h12
  have h15 : p true 1 5 := Classical.byContradiction (fun t => c10 h h14 t)
  have h16 : ¬ p true 0 3 := fun t => c93 h t _x23 _x34 h4 h15 _x38
  have h17 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h16)
  have h18 : ¬ p true 4 5 := fun t => c7499 h h1 _x39 h10 _x22 h16 h15 h7 t h5 _x34 _x29 h4 _x38
  have h19 : p true 2 6 := Classical.byContradiction (fun t => c1142 h _x22 h16 _x25 h7 t _x39 h1 h5)
  have h20 : ¬ p false 2 6 := fun t => c684 h h8 h17 h12 _x13 t h6
  have h21 : ¬ p false 1 6 := fun t => c7261 h h19 h17 h15 h6 _x32 t h3 _x34 _x29 _x38
  have h22 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h18)
  exact c7549 h h14 _x14 h13 _x18 h20 h21 h2 h22 h6 h9 _x9
theorem c7559 (_x32 : p true 1 6) (_x18 : p false 3 6) (_x22 : ¬ p true 0 1) (_x23 : p true 0 2) (_x34 : p true 2 4) (_x28 : p true 1 2) (_x13 : p false 2 4) (_x6 : p false 0 6) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x38 : p true 3 5) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h2 : ¬ p true 5 6 := fun t => c7545 h t _x23 _x34 _x28 _x13 _x29 h1 _x38
  have h3 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h2)
  have h4 : ¬ p true 0 5 := fun t => c91 h t _x23 _x34 h1 _x29 _x38
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h4)
  have h6 : ¬ p true 0 4 := fun t => c7555 h t _x32 _x23 _x34 _x28 _x13 _x6 _x29 h1 _x38
  have h7 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h6)
  have h8 : ¬ p false 2 5 := fun t => c7556 h t h7 _x32 _x18 h0 h3 h5 _x23 _x34 _x28 _x13 _x6 h1 _x38
  have h9 : p true 2 5 := Classical.byContradiction (fun t => c14 h h8 t)
  have h10 : p true 3 6 := Classical.byContradiction (fun t => c7558 h t h8 h6 _x32 _x18 _x22 _x23 _x34 _x28 _x13 _x29 _x9 _x38)
  exact c831 h _x32 h1 _x34 h9 _x38 h10
theorem c7560 (_x16 : p false 3 4) (_x39 : p true 3 6) (_x25 : ¬ p true 0 4) (_x11 : p false 1 6) (_x18 : p false 3 6) (_x22 : ¬ p true 0 1) (_x42 : ¬ p true 5 6) (_x26 : ¬ p true 0 5) (_x23 : p true 0 2) (_x34 : p true 2 4) (_x28 : p true 1 2) (_x30 : p true 1 4) (_x38 : p true 3 5) : False := by
  have h0 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h2 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h4 : ¬ p false 1 5 := fun t => c534 h h0 h1 t h2 _x18 _x16
  have h5 : ¬ p false 4 5 := fun t => c538 h h3 h1 _x11 _x18 _x16 t
  have h6 : p true 1 5 := Classical.byContradiction (fun t => c10 h h4 t)
  have h7 : p true 4 5 := Classical.byContradiction (fun t => c19 h h5 t)
  have h8 : p true 0 3 := Classical.byContradiction (fun t => c5074 h _x39 _x42 _x22 _x25 h7 t h6 _x28 _x26 _x30 _x38 _x34)
  exact c93 h h8 _x23 _x34 _x30 h6 _x38
theorem c7561 (_x31 : p true 1 5) (_x37 : p true 3 4) (_x39 : p true 3 6) (_x35 : p true 2 5) (_x32 : ¬ p true 1 6) (_x42 : ¬ p true 5 6) (_x34 : p true 2 4) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x30 : p true 1 4) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 4 6 := fun t => c769 h _x30 _x28 _x35 _x38 _x39 t
  have h1 : ¬ p true 2 6 := fun t => c833 h _x31 _x30 _x34 t _x39 _x38
  exact c3656 h _x30 _x31 _x28 _x37 _x34 h0 _x38 _x32 _x29 _x42 h1 _x35
theorem c7562 (_x39 : p true 3 6) (_x25 : ¬ p true 0 4) (_x32 : ¬ p true 1 6) (_x18 : p false 3 6) (_x22 : ¬ p true 0 1) (_x23 : p true 0 2) (_x34 : p true 2 4) (_x28 : p true 1 2) (_x13 : p false 2 4) (_x29 : p true 1 3) (_x30 : p true 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h1 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : ¬ p true 5 6 := fun t => c7545 h t _x23 _x34 _x28 _x13 _x29 _x30 h2
  have h4 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h3)
  have h5 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h6 : ¬ p false 2 5 := fun t => c426 h h5 h0 h1 h4 t _x13
  have h7 : p true 2 5 := Classical.byContradiction (fun t => c14 h h6 t)
  have h8 : ¬ p true 0 5 := fun t => c91 h t _x23 _x34 _x30 _x29 h2
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h8)
  have h10 : ¬ p false 1 2 := fun t => c476 h h9 h5 _x13 t h1 h4
  have h11 : ¬ p true 4 6 := fun t => c769 h _x30 _x28 h7 h2 _x39 t
  have h12 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h11)
  have h13 : ¬ p false 3 4 := fun t => c7560 h t _x39 _x25 h1 _x18 _x22 h3 h8 _x23 _x34 _x28 _x30 h2
  have h14 : p true 3 4 := Classical.byContradiction (fun t => c16 h h13 t)
  have h15 : ¬ p true 1 5 := fun t => c7561 h t h14 _x39 h7 _x32 h3 _x34 _x28 _x29 _x30 h2
  have h16 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h15)
  have h17 : ¬ p false 0 2 := fun t => c416 h t h0 h16 h4 h12 _x13
  have h18 : ¬ p false 2 6 := fun t => c414 h h5 h0 h16 h4 t _x13
  have h19 : ¬ p false 1 3 := fun t => c608 h h9 h5 h12 _x18 t h16
  have h20 : p true 2 6 := Classical.byContradiction (fun t => c15 h h18 t)
  have h21 : p false 0 3 := Classical.byContradiction (fun t => c1426 h h17 h10 h6 h18 t h19 h13 _x17)
  have h22 : ¬ p true 4 5 := fun t => c781 h _x30 _x28 h20 _x39 h2 t
  have h23 : ¬ p false 4 5 := fun t => c580 h h5 h21 _x18 h1 h16 t
  exact c19 h h23 h22
theorem c7563 (_x10 : p false 1 5) (_x16 : ¬ p false 3 4) (_x39 : ¬ p true 3 6) (_x4 : p false 0 4) (_x32 : ¬ p true 1 6) (_x18 : p false 3 6) (_x1 : p false 0 1) (_x42 : ¬ p true 5 6) (_x26 : ¬ p true 0 5) (_x34 : p true 2 4) (_x28 : p true 1 2) (_x13 : p false 2 4) (_x29 : p true 1 3) (_x30 : p true 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h2 : ¬ p false 2 5 := fun t => c426 h _x4 _x1 h0 h1 t _x13
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h h2 t)
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h5 : ¬ p false 1 2 := fun t => c476 h h4 _x4 _x13 t h0 h1
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h7 : ¬ p false 2 6 := fun t => c414 h _x4 _x1 _x10 h1 t _x13
  have h8 : p true 2 6 := Classical.byContradiction (fun t => c15 h h7 t)
  have h9 : ¬ p true 4 6 := fun t => c813 h _x30 _x29 h6 h3 h8 t
  have h10 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h9)
  have h11 : ¬ p true 4 5 := fun t => c7471 h _x32 h9 h6 _x39 _x26 h3 t _x42 _x28 _x34 _x29 _x30
  have h12 : ¬ p false 0 2 := fun t => c416 h t _x1 _x10 h1 h10 _x13
  have h13 : ¬ p false 1 3 := fun t => c608 h h4 _x4 h10 _x18 t _x10
  have h14 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h11)
  have h15 : p false 0 3 := Classical.byContradiction (fun t => c1426 h h12 h5 h2 h7 t h13 _x16 _x17)
  exact c532 h h15 _x1 _x10 h14 h10 _x18
theorem c7564 (_x16 : ¬ p false 3 4) (_x25 : ¬ p true 0 4) (_x32 : ¬ p true 1 6) (_x18 : p false 3 6) (_x22 : ¬ p true 0 1) (_x23 : p true 0 2) (_x34 : p true 2 4) (_x28 : p true 1 2) (_x13 : p false 2 4) (_x29 : p true 1 3) (_x30 : p true 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : ¬ p true 3 6 := fun t => c7562 h t _x25 _x32 _x18 _x22 _x23 _x34 _x28 _x13 _x29 _x30 _x17
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h2 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h4 : ¬ p true 5 6 := fun t => c7545 h t _x23 _x34 _x28 _x13 _x29 _x30 h3
  have h5 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h4)
  have h6 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h7 : ¬ p false 2 5 := fun t => c426 h h6 h1 h2 h5 t _x13
  have h8 : p true 2 5 := Classical.byContradiction (fun t => c14 h h7 t)
  have h9 : ¬ p false 2 3 := fun t => c5792 h t _x29 h3 _x23
  have h10 : p true 2 3 := Classical.byContradiction (fun t => c12 h h9 t)
  have h11 : ¬ p true 0 5 := fun t => c91 h t _x23 _x34 _x30 _x29 h3
  have h12 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h13 : ¬ p false 1 5 := fun t => c7563 h t _x16 h0 h6 _x32 _x18 h1 h4 h11 _x34 _x28 _x13 _x29 _x30 _x17
  have h14 : p true 1 5 := Classical.byContradiction (fun t => c10 h h13 t)
  have h15 : p true 2 6 := Classical.byContradiction (fun t => c6974 h h14 _x32 h8 t h11 _x22 h0 h4 h12 h10 _x23 h3 _x30)
  have h16 : p true 4 6 := Classical.byContradiction (fun t => c3293 h _x22 t h14 h0 h10 h4 _x30 h12 h3 _x32 _x34 h8 _x28)
  exact c813 h _x30 _x29 h3 h8 h15 h16
theorem c7565 (_x25 : ¬ p true 0 4) (_x32 : ¬ p true 1 6) (_x18 : p false 3 6) (_x22 : ¬ p true 0 1) (_x23 : p true 0 2) (_x34 : p true 2 4) (_x28 : p true 1 2) (_x13 : p false 2 4) (_x29 : p true 1 3) (_x30 : p true 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : ¬ p true 5 6 := fun t => c7545 h t _x23 _x34 _x28 _x13 _x29 _x30 h2
  have h4 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h3)
  have h5 : ¬ p true 0 5 := fun t => c91 h t _x23 _x34 _x30 _x29 h2
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h5)
  have h7 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h8 : p false 3 4 := Classical.byContradiction (fun t => c7564 h t _x25 _x32 _x18 _x22 _x23 _x34 _x28 _x13 _x29 _x30 _x17)
  have h9 : ¬ p false 1 5 := fun t => c534 h h7 h1 t h4 _x18 h8
  have h10 : ¬ p false 4 5 := fun t => c538 h h6 h1 h0 _x18 h8 t
  have h11 : p true 1 5 := Classical.byContradiction (fun t => c10 h h9 t)
  have h12 : p true 4 5 := Classical.byContradiction (fun t => c19 h h10 t)
  have h13 : ¬ p true 0 3 := fun t => c93 h t _x23 _x34 _x30 h11 h2
  exact c7523 h _x32 _x22 h13 _x25 h5 h12 h3 _x18 _x28 _x34 _x29 _x30 h2
theorem c7566 (_x18 : p false 3 6) (_x23 : p true 0 2) (_x34 : p true 2 4) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : ¬ p true 0 1 := fun t => c7554 h t _x23 _x34 _x28 _x29 _x9 _x17
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h0)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h5 : ¬ p true 5 6 := fun t => c7545 h t _x23 _x34 _x28 h4 _x29 h3 h2
  have h6 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h5)
  have h7 : ¬ p true 0 5 := fun t => c91 h t _x23 _x34 h3 _x29 h2
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h7)
  have h9 : ¬ p false 2 3 := fun t => c5792 h t _x29 h2 _x23
  have h10 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h11 : ¬ p true 1 6 := fun t => c7559 h t _x18 h0 _x23 _x34 _x28 h4 h10 _x29 _x9 h2
  have h12 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h11)
  have h13 : p true 0 4 := Classical.byContradiction (fun t => c7565 h t h11 _x18 h0 _x23 _x34 _x28 h4 _x29 h3 _x17)
  have h14 : ¬ p true 4 5 := fun t => c73 h h13 _x23 _x28 _x29 h2 t
  have h15 : ¬ p true 2 5 := fun t => c103 h h13 _x23 t h2 _x29 h3
  have h16 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h14)
  have h17 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h15)
  have h18 : ¬ p false 1 2 := fun t => c382 h h10 h1 t h4 h16 h6
  have h19 : ¬ p false 2 6 := fun t => c418 h h8 h1 h12 t h4 h16
  have h20 : ¬ p false 3 4 := fun t => c538 h h8 h1 h12 _x18 t h16
  have h21 : ¬ p false 0 2 := fun t => c428 h t h1 h12 h6 h16 h4
  have h22 : ¬ p false 0 4 := fun t => c426 h t h1 h12 h6 h17 h4
  have h23 : ¬ p false 4 6 := fun t => c422 h h8 h1 h12 t h4 h17
  exact c1480 h h21 h18 h9 h19 h22 _x9 h20 h23
theorem c7567 (_x25 : p true 0 4) (_x39 : p true 3 6) (_x23 : p true 0 2) (_x34 : p true 2 4) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x30 : p true 1 4) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 4 5 := fun t => c73 h _x25 _x23 _x28 _x29 _x38 t
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c7536 h _x23 _x25 t _x38 h0 _x28 _x34 _x29 _x30)
  exact c223 h _x25 _x23 h1 _x39 _x29 _x30
theorem c7568 (_x16 : ¬ p false 3 4) (_x7 : ¬ p false 1 2) (_x32 : ¬ p true 1 6) (_x4 : p false 0 4) (_x18 : ¬ p false 3 6) (_x1 : p false 0 1) (_x42 : ¬ p true 5 6) (_x34 : p true 2 4) (_x28 : p true 1 2) (_x13 : p false 2 4) (_x29 : p true 1 3) (_x30 : p true 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h3 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h4 : ¬ p false 2 5 := fun t => c426 h _x4 _x1 h2 h3 t _x13
  have h5 : p true 2 5 := Classical.byContradiction (fun t => c14 h h4 t)
  have h6 : ¬ p true 4 6 := fun t => c769 h _x30 _x28 h5 h1 h0 t
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h6)
  have h8 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h9 : ¬ p true 1 5 := fun t => c7561 h t h8 h0 h5 _x32 _x42 _x34 _x28 _x29 _x30 h1
  have h10 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h9)
  have h11 : ¬ p false 0 2 := fun t => c416 h t _x1 h10 h3 h7 _x13
  have h12 : ¬ p false 2 6 := fun t => c414 h _x4 _x1 h10 h3 t _x13
  have h13 : p false 1 3 := Classical.byContradiction (fun t => c1422 h h11 _x7 h4 h12 t _x16 _x17 _x18)
  have h14 : p false 0 3 := Classical.byContradiction (fun t => c1423 h h11 _x7 h4 h12 t _x16 _x17 _x18)
  exact c556 h _x4 h14 h13 h10 h3 h7
theorem c7569 (_x15 : ¬ p false 2 6) (_x8 : ¬ p false 1 3) (_x16 : p false 3 4) (_x14 : ¬ p false 2 5) (_x7 : ¬ p false 1 2) (_x11 : p false 1 6) (_x18 : ¬ p false 3 6) (_x1 : p false 0 1) (_x21 : p false 5 6) (_x28 : p true 1 2) (_x13 : p false 2 4) (_x30 : p true 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h3 : ¬ p true 4 5 := fun t => c781 h _x30 _x28 h2 h0 h1 t
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h3)
  have h5 : ¬ p false 0 3 := fun t => c548 h t _x1 _x11 _x21 h4 _x16
  have h6 : ¬ p false 0 2 := fun t => c428 h t _x1 _x11 _x21 h4 _x13
  exact c1424 h h6 _x7 _x14 _x15 h5 _x8 _x17 _x18
theorem c7570 (_x32 : ¬ p true 1 6) (_x18 : ¬ p false 3 6) (_x1 : p false 0 1) (_x23 : p true 0 2) (_x34 : p true 2 4) (_x28 : p true 1 2) (_x13 : p false 2 4) (_x29 : p true 1 3) (_x30 : p true 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h2 : ¬ p true 0 4 := fun t => c7567 h t h1 _x23 _x34 _x28 _x29 _x30 h0
  have h3 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h2)
  have h4 : ¬ p true 5 6 := fun t => c7545 h t _x23 _x34 _x28 _x13 _x29 _x30 h0
  have h5 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h4)
  have h6 : ¬ p true 0 5 := fun t => c91 h t _x23 _x34 _x30 _x29 h0
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h6)
  have h8 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h9 : ¬ p false 1 2 := fun t => c476 h h7 h3 _x13 t h8 h5
  have h10 : ¬ p false 2 5 := fun t => c426 h h3 _x1 h8 h5 t _x13
  have h11 : p true 2 5 := Classical.byContradiction (fun t => c14 h h10 t)
  have h12 : ¬ p true 4 6 := fun t => c769 h _x30 _x28 h11 h0 h1 t
  have h13 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h12)
  have h14 : p false 3 4 := Classical.byContradiction (fun t => c7568 h t h9 _x32 h3 _x18 _x1 h4 _x34 _x28 _x13 _x29 _x30 _x17)
  have h15 : ¬ p false 1 3 := fun t => c504 h h7 _x1 t h14 h13 h5
  have h16 : p false 2 6 := Classical.byContradiction (fun t => c7569 h t h15 h14 h10 h9 h8 _x18 _x1 h5 _x28 _x13 _x30 _x17)
  have h17 : ¬ p false 0 3 := fun t => c684 h h7 t h14 _x13 h16 h5
  have h18 : ¬ p false 4 5 := fun t => c418 h h7 _x1 h8 h16 _x13 t
  have h19 : p true 0 3 := Classical.byContradiction (fun t => c3 h h17 t)
  have h20 : p true 4 5 := Classical.byContradiction (fun t => c19 h h18 t)
  exact c77 h h19 _x23 _x28 _x30 h20 h0
theorem c7571 (_x23 : p true 0 2) (_x34 : p true 2 4) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h4 : ¬ p false 2 3 := fun t => c5792 h t _x29 h3 _x23
  have h5 : p true 2 3 := Classical.byContradiction (fun t => c12 h h4 t)
  have h6 : ¬ p true 5 6 := fun t => c7545 h t _x23 _x34 _x28 h0 _x29 h2 h3
  have h7 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h6)
  have h8 : ¬ p true 0 1 := fun t => c7554 h t _x23 _x34 _x28 _x29 _x9 _x17
  have h9 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h8)
  have h10 : ¬ p false 3 6 := fun t => c7566 h t _x23 _x34 _x28 _x29 _x9 _x17
  have h11 : p true 3 6 := Classical.byContradiction (fun t => c18 h h10 t)
  have h12 : ¬ p true 0 4 := fun t => c7567 h t h11 _x23 _x34 _x28 _x29 h2 h3
  have h13 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h12)
  have h14 : p true 1 6 := Classical.byContradiction (fun t => c7570 h t h10 h9 _x23 _x34 _x28 h0 _x29 h2 _x17)
  have h15 : ¬ p true 0 3 := fun t => c213 h t _x23 _x34 h2 h14 h11
  have h16 : ¬ p true 2 5 := fun t => c831 h h14 h2 _x34 t h3 h11
  have h17 : ¬ p true 4 6 := fun t => c3814 h h3 h11 _x34 h5 h2 _x29 h14 t h6 h16 _x28
  have h18 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h15)
  have h19 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h16)
  have h20 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h17)
  have h21 : ¬ p false 3 4 := fun t => c682 h h1 h18 t h0 h19 h7
  have h22 : ¬ p false 1 5 := fun t => c406 h h1 h9 t h19 h0 h20
  exact c7365 h _x23 h21 h22 h4 h20 h14 h13 h19 h10 _x28 _x34 _x9 _x17
theorem c7572 (_x3 : ¬ p false 0 3) (_x16 : ¬ p false 3 4) (_x22 : ¬ p true 0 1) (_x32 : p true 1 6) (_x18 : ¬ p false 3 6) (_x34 : p true 2 4) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h2 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h4 : ¬ p true 4 5 := fun t => c759 h _x32 _x28 _x34 t h3 h2
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h4)
  have h6 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h7 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h8 : ¬ p true 5 6 := fun t => c755 h _x32 _x28 _x34 h7 h3 t
  have h9 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h8)
  have h10 : ¬ p false 1 2 := fun t => c382 h h1 h6 t h0 h5 h9
  have h11 : ¬ p true 0 2 := fun t => c7571 h t _x34 _x28 _x29 _x9 _x17
  have h12 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h11)
  have h13 : ¬ p false 1 6 := fun t => c428 h h12 h6 t h9 h5 h0
  have h14 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h15 : ¬ p true 2 5 := fun t => c831 h _x32 h14 _x34 t h3 h2
  have h16 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h17 : ¬ p false 2 6 := fun t => c5089 h _x9 h13 _x16 t _x18 _x17 h1 _x3 h0 h5 h10
  have h18 : ¬ p true 0 6 := fun t => c245 h t h16 h7 _x34 _x28 _x32
  have h19 : ¬ p true 0 4 := fun t => c247 h t h16 h2 _x32 _x28 _x34
  have h20 : p true 2 6 := Classical.byContradiction (fun t => c15 h h17 t)
  have h21 : p true 1 5 := Classical.byContradiction (fun t => c1099 h _x22 h11 h19 h18 t h15 h4 h8)
  exact c857 h _x32 h21 h3 h7 _x34 h20
theorem c7573 (_x16 : ¬ p false 3 4) (_x22 : ¬ p true 0 1) (_x32 : p true 1 6) (_x18 : ¬ p false 3 6) (_x34 : p true 2 4) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h1 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : ¬ p true 4 5 := fun t => c759 h _x32 _x28 _x34 t h2 h1
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h3)
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h6 : ¬ p true 2 5 := fun t => c831 h _x32 h5 _x34 t h2 h1
  have h7 : ¬ p true 0 2 := fun t => c7571 h t _x34 _x28 _x29 _x9 _x17
  have h8 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h7)
  have h9 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h10 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h11 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h12 : ¬ p true 5 6 := fun t => c755 h _x32 _x28 _x34 h11 h2 t
  have h13 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h12)
  have h14 : ¬ p false 1 6 := fun t => c428 h h8 h0 t h13 h4 h9
  have h15 : ¬ p false 1 2 := fun t => c382 h h10 h0 t h9 h4 h13
  have h16 : p false 0 3 := Classical.byContradiction (fun t => c7572 h t _x16 _x22 _x32 _x18 _x34 _x28 _x29 _x9 _x17)
  have h17 : ¬ p false 2 3 := fun t => c670 h h10 h16 t h9 h4 h13
  have h18 : p true 2 3 := Classical.byContradiction (fun t => c12 h h17 t)
  have h19 : p false 1 5 := Classical.byContradiction (fun t => c1212 h h15 _x9 t h14 h17 _x16 _x17 _x18)
  have h20 : ¬ p true 2 6 := fun t => c3854 h _x34 t h2 h1 _x32 h11 h18 h5 h12 h6 _x28
  have h21 : ¬ p false 2 6 := fun t => c410 h h10 h0 h19 h4 h9 t
  exact c15 h h21 h20
theorem c7574 (_x42 : ¬ p true 5 6) (_x22 : ¬ p true 0 1) (_x32 : p true 1 6) (_x18 : ¬ p false 3 6) (_x34 : p true 2 4) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c7573 h t _x22 _x32 _x18 _x34 _x28 _x29 _x9 _x17)
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h2 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h4 : ¬ p true 4 5 := fun t => c759 h _x32 _x28 _x34 t h3 h2
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h4)
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h7 : ¬ p true 2 5 := fun t => c831 h _x32 h6 _x34 t h3 h2
  have h8 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h7)
  have h9 : ¬ p true 0 2 := fun t => c7571 h t _x34 _x28 _x29 _x9 _x17
  have h10 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h9)
  have h11 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h12 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h13 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h14 : ¬ p false 2 3 := fun t => c622 h h12 h10 t h0 h5 h13
  have h15 : ¬ p false 1 6 := fun t => c428 h h10 h1 t h13 h5 h11
  have h16 : ¬ p false 1 2 := fun t => c382 h h12 h1 t h11 h5 h13
  have h17 : ¬ p false 0 3 := fun t => c682 h h12 t h0 h11 h8 h13
  have h18 : p true 2 3 := Classical.byContradiction (fun t => c12 h h14 t)
  have h19 : p false 1 5 := Classical.byContradiction (fun t => c1214 h h16 _x9 t h15 h17 h14 _x17 _x18)
  have h20 : p true 0 3 := Classical.byContradiction (fun t => c3 h h17 t)
  have h21 : ¬ p true 4 6 := fun t => c3816 h h20 h2 _x34 h18 h6 _x29 _x32 t _x42 h7 _x28
  have h22 : ¬ p false 4 6 := fun t => c406 h h12 h1 h19 h8 h11 t
  exact c20 h h22 h21
theorem c7575 (_x42 : p true 5 6) (_x32 : p true 1 6) (_x39 : p true 3 6) (_x23 : ¬ p true 0 2) (_x34 : p true 2 4) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x30 : p true 1 4) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 4 5 := fun t => c759 h _x32 _x28 _x34 t _x38 _x39
  have h1 : ¬ p true 2 5 := fun t => c831 h _x32 _x30 _x34 t _x38 _x39
  have h2 : ¬ p true 4 6 := fun t => c765 h _x29 _x28 _x34 t _x42 _x38
  have h3 : ¬ p true 0 4 := fun t => c7533 h _x39 t _x42 _x28 _x34 _x29 _x30 _x38
  exact c7397 h _x42 _x23 h1 h3 h0 _x32 h2 _x28 _x34 _x29 _x30 _x38
theorem c7576 (_x16 : p false 3 4) (_x4 : p false 0 4) (_x20 : p false 4 6) (_x22 : p true 0 1) (_x21 : p false 5 6) (_x19 : p false 4 5) (_x14 : p false 2 5) (_x18 : ¬ p false 3 6) (_x2 : p false 0 2) (_x34 : p true 2 4) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h4 : ¬ p false 2 3 := fun t => c622 h h2 _x2 t _x16 _x19 _x21
  have h5 : ¬ p false 0 3 := fun t => c682 h h2 t _x16 h1 _x14 _x21
  have h6 : p true 0 3 := Classical.byContradiction (fun t => c3 h h5 t)
  have h7 : ¬ p true 2 6 := fun t => c169 h h6 _x22 h3 _x34 t h0
  have h8 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h7)
  have h9 : p false 0 1 := Classical.byContradiction (fun t => c6261 h _x19 _x9 _x17 h4 _x2 _x4 h8 _x20 _x21 t _x14)
  have h10 : ¬ p false 1 5 := fun t => c7395 h h8 _x21 t _x2 _x14 _x4 _x19 _x20 h5 _x18 h2 _x9 _x17
  exact c6149 h _x19 _x4 _x21 h8 h10 _x18 h9 _x14 h4 _x2 _x17
theorem c7577 (_x1 : p false 0 1) (_x16 : ¬ p false 3 4) (_x4 : p false 0 4) (_x20 : p false 4 6) (_x21 : p false 5 6) (_x19 : p false 4 5) (_x14 : p false 2 5) (_x18 : ¬ p false 3 6) (_x2 : p false 0 2) (_x34 : p true 2 4) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h2 : ¬ p false 1 6 := fun t => c428 h _x2 _x1 t _x21 _x19 h0
  have h3 : ¬ p false 1 2 := fun t => c382 h h1 _x1 t h0 _x19 _x21
  have h4 : ¬ p false 1 5 := fun t => c406 h h1 _x1 t _x14 h0 _x20
  have h5 : ¬ p false 0 3 := fun t => c4853 h _x34 _x4 t _x2 _x1
  exact c1213 h h3 _x9 h4 h2 h5 _x16 _x17 _x18
theorem c7578 (_x3 : ¬ p false 0 3) (_x5 : p false 0 5) (_x16 : ¬ p false 3 4) (_x4 : p false 0 4) (_x20 : p false 4 6) (_x22 : p true 0 1) (_x21 : p false 5 6) (_x19 : p false 4 5) (_x14 : p false 2 5) (_x18 : ¬ p false 3 6) (_x2 : p false 0 2) (_x34 : p true 2 4) (_x6 : p false 0 6) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h2 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h3 : ¬ p true 2 6 := fun t => c169 h h2 _x22 h1 _x34 t h0
  have h4 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h3)
  have h5 : ¬ p false 1 5 := fun t => c7395 h h4 _x21 t _x2 _x14 _x4 _x19 _x20 _x3 _x18 _x6 _x9 _x17
  have h6 : p false 1 6 := Classical.byContradiction (fun t => c6597 h _x4 t _x17 _x14 h4 _x16 _x21 _x18 _x20 _x19 _x5 _x3 _x2)
  exact c7398 h h6 _x5 h4 h5 _x14 _x4 _x19 _x20 _x3 _x18 _x6 _x9 _x17
theorem c7579 (_x4 : p false 0 4) (_x20 : p false 4 6) (_x32 : p true 1 6) (_x18 : ¬ p false 3 6) (_x34 : p true 2 4) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h2 : ¬ p true 0 2 := fun t => c7571 h t _x34 _x28 _x29 _x9 _x17
  have h3 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h4 : ¬ p true 5 6 := fun t => c7575 h t _x32 h3 h2 _x34 _x28 _x29 h1 h0
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c7574 h h4 t _x32 _x18 _x34 _x28 _x29 _x9 _x17)
  have h6 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h4)
  have h7 : ¬ p true 4 5 := fun t => c759 h _x32 _x28 _x34 t h0 h3
  have h8 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h7)
  have h9 : ¬ p true 2 5 := fun t => c831 h _x32 h1 _x34 t h0 h3
  have h10 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h9)
  have h11 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h2)
  have h12 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h13 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h14 : ¬ p false 3 4 := fun t => c7576 h t _x4 _x20 h5 h6 h8 h10 _x18 h11 _x34 _x29 _x9 _x17
  have h15 : p true 3 4 := Classical.byContradiction (fun t => c16 h h14 t)
  have h16 : ¬ p true 0 5 := fun t => c27 h t h5 _x28 _x34 h15 h0
  have h17 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h16)
  have h18 : ¬ p false 0 1 := fun t => c7577 h t h14 _x4 _x20 h6 h8 h10 _x18 h11 _x34 _x29 _x9 _x17
  have h19 : p false 0 3 := Classical.byContradiction (fun t => c7578 h t h17 h14 _x4 _x20 h5 h6 h8 h10 _x18 h11 _x34 h13 _x9 _x17)
  have h20 : ¬ p false 2 3 := fun t => c670 h h13 h19 t h12 h8 h6
  have h21 : p true 2 3 := Classical.byContradiction (fun t => c12 h h20 t)
  have h22 : ¬ p false 2 6 := fun t => c6261 h h8 _x9 _x17 h20 h11 _x4 t _x20 h6 h18 h10
  have h23 : ¬ p true 2 6 := fun t => c3854 h _x34 t h0 h3 _x32 h15 h21 h1 h4 h9 _x28
  exact c15 h h22 h23
theorem c7580 (_x25 : p true 0 4) (_x22 : p true 0 1) (_x21 : p false 5 6) (_x19 : p false 4 5) (_x32 : p true 1 6) (_x39 : p true 3 6) (_x34 : p true 2 4) (_x28 : p true 1 2) (_x13 : p false 2 4) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p true 0 3 := fun t => c247 h _x25 t _x39 _x32 _x28 _x34
  have h1 : ¬ p true 2 3 := fun t => c183 h _x25 _x22 _x32 _x39 t _x34
  have h2 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h0)
  have h3 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h1)
  exact c670 h _x6 h2 h3 _x13 _x19 _x21
theorem c7581 (_x32 : p true 1 6) (_x18 : ¬ p false 3 6) (_x34 : p true 2 4) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h1 : ¬ p true 0 2 := fun t => c7571 h t _x34 _x28 _x29 _x9 _x17
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h4 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h6 : ¬ p true 2 5 := fun t => c831 h _x32 h4 _x34 t h5 h0
  have h7 : ¬ p true 4 5 := fun t => c759 h _x32 _x28 _x34 t h5 h0
  have h8 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h7)
  have h9 : ¬ p true 5 6 := fun t => c7575 h t _x32 h0 h1 _x34 _x28 _x29 h4 h5
  have h10 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h9)
  have h11 : p true 0 1 := Classical.byContradiction (fun t => c7574 h h9 t _x32 _x18 _x34 _x28 _x29 _x9 _x17)
  have h12 : ¬ p true 0 4 := fun t => c7580 h t h11 h10 h8 _x32 h0 _x34 _x28 h2 h3
  have h13 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h12)
  have h14 : ¬ p false 4 6 := fun t => c7579 h h13 t _x32 _x18 _x34 _x28 _x29 _x9 _x17
  have h15 : p true 4 6 := Classical.byContradiction (fun t => c20 h h14 t)
  have h16 : ¬ p false 0 3 := fun t => c7362 h h15 _x32 h9 h13 h6 t h0 _x28 _x34 h3 _x29 h4 h5
  have h17 : ¬ p true 0 3 := fun t => c149 h t h11 _x28 _x34 h15 h0
  exact c3 h h16 h17
theorem c7582 (_x3 : ¬ p false 0 3) (_x4 : p false 0 4) (_x21 : p false 5 6) (_x22 : p true 0 1) (_x18 : ¬ p false 3 6) (_x34 : p true 2 4) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : ¬ p true 1 6 := fun t => c7581 h t _x18 _x34 _x28 _x29 _x9 _x17
  have h1 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h0)
  have h2 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h3 : ¬ p true 0 2 := fun t => c7571 h t _x34 _x28 _x29 _x9 _x17
  have h4 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h3)
  have h5 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h8 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h9 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h10 : ¬ p true 2 5 := fun t => c49 h h9 _x22 h7 _x34 t h8
  have h11 : ¬ p true 4 6 := fun t => c149 h h9 _x22 _x28 _x34 t h2
  have h12 : ¬ p true 4 5 := fun t => c29 h h9 _x22 _x28 _x34 t h8
  have h13 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h10)
  have h14 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h11)
  have h15 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h12)
  have h16 : ¬ p false 1 5 := fun t => c478 h h6 _x4 h5 h13 t h1
  have h17 : ¬ p false 1 2 := fun t => c484 h h6 _x4 h15 h13 t h1
  have h18 : ¬ p false 0 1 := fun t => c426 h _x4 t h1 _x21 h13 h5
  have h19 : ¬ p false 3 4 := fun t => c7576 h t _x4 h14 _x22 _x21 h15 h13 _x18 h4 _x34 _x29 _x9 _x17
  exact c1233 h h18 h17 _x9 h16 _x3 h19 _x17 _x18
theorem c7583 (_x19 : p false 4 5) (_x3 : p false 0 3) (_x4 : p false 0 4) (_x21 : p false 5 6) (_x11 : p false 1 6) (_x18 : ¬ p false 3 6) (_x2 : p false 0 2) (_x34 : p true 2 4) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : ¬ p false 0 1 := fun t => c4853 h _x34 _x4 _x3 _x2 t
  have h1 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h4 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h6 : ¬ p false 1 5 := fun t => c446 h h3 _x2 h2 _x19 t _x11
  have h7 : ¬ p false 1 2 := fun t => c440 h _x4 _x2 t _x11 _x21 _x19
  have h8 : ¬ p false 2 3 := fun t => c670 h h3 _x3 t h2 _x19 _x21
  have h9 : p true 1 5 := Classical.byContradiction (fun t => c10 h h6 t)
  have h10 : p false 3 4 := Classical.byContradiction (fun t => c1232 h h0 h7 _x9 h6 h8 t _x17 _x18)
  have h11 : ¬ p true 2 6 := fun t => c833 h h9 h4 _x34 t h1 h5
  have h12 : ¬ p false 2 6 := fun t => c668 h _x3 _x2 t _x21 _x19 h10
  exact c15 h h12 h11
theorem c7584 (_x16 : p false 3 4) (_x8 : ¬ p false 1 3) (_x15 : p false 2 6) (_x19 : ¬ p false 4 5) (_x1 : ¬ p false 0 1) (_x3 : p false 0 3) (_x21 : p false 5 6) (_x11 : p false 1 6) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h2 : ¬ p false 2 5 := fun t => c682 h h1 _x3 _x16 h0 t _x21
  have h3 : ¬ p false 1 2 := fun t => c244 h h1 _x3 _x16 h0 t _x11
  have h4 : ¬ p false 0 5 := fun t => c684 h t _x3 _x16 h0 _x15 _x21
  exact c1336 h _x1 h3 _x8 _x9 h4 h2 _x17 _x19
theorem c7585 (_x25 : ¬ p true 0 4) (_x42 : ¬ p true 5 6) (_x22 : p true 0 1) (_x18 : ¬ p false 3 6) (_x34 : p true 2 4) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h1 : ¬ p true 1 6 := fun t => c7581 h t _x18 _x34 _x28 _x29 _x9 _x17
  have h2 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h1)
  have h3 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h4 : ¬ p true 0 2 := fun t => c7571 h t _x34 _x28 _x29 _x9 _x17
  have h5 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h4)
  have h6 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h8 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h9 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h10 : p false 0 3 := Classical.byContradiction (fun t => c7582 h t h9 h0 _x22 _x18 _x34 _x28 _x29 _x9 _x17)
  have h11 : ¬ p false 0 1 := fun t => c4853 h _x34 h9 h10 h5 t
  have h12 : ¬ p false 4 5 := fun t => c7583 h t h10 h9 h0 h2 _x18 h5 _x34 _x29 _x9 _x17
  have h13 : p true 4 5 := Classical.byContradiction (fun t => c19 h h12 t)
  have h14 : ¬ p true 0 3 := fun t => c29 h t _x22 _x28 _x34 h13 h8
  have h15 : ¬ p true 2 6 := fun t => c781 h h7 _x28 t h3 h8 h13
  have h16 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h15)
  have h17 : ¬ p false 1 3 := fun t => c232 h h9 h10 t h2 h16 h6
  have h18 : ¬ p false 3 4 := fun t => c7584 h t h17 h16 h12 h11 h10 h0 h2 _x29 _x9 _x17
  have h19 : p true 3 4 := Classical.byContradiction (fun t => c16 h h18 t)
  have h20 : ¬ p true 0 5 := fun t => c7488 h t h19 h9 h5 h12 h13 _x28 _x34 _x29 h8
  have h21 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h20)
  have h22 : ¬ p true 1 5 := fun t => c7489 h h3 t h4 h14 h20 _x25 h13 _x42 _x28 _x34 h7 h8
  have h23 : ¬ p false 1 5 := fun t => c480 h h21 h9 h6 h16 h2 t
  exact c10 h h23 h22
theorem c7586 (_x12 : p false 2 3) (_x3 : p false 0 3) (_x15 : p false 2 6) (_x5 : p false 0 5) (_x21 : p false 5 6) (_x11 : p false 1 6) (_x39 : p true 3 6) (_x34 : p true 2 4) (_x28 : p true 1 2) (_x13 : p false 2 4) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p false 1 5 := fun t => c360 h _x5 _x3 _x12 _x15 _x11 t
  have h1 : ¬ p false 4 6 := fun t => c672 h _x5 _x3 _x12 _x13 t _x21
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c10 h h0 t)
  have h3 : p true 4 6 := Classical.byContradiction (fun t => c20 h h1 t)
  exact c763 h h2 _x28 _x34 h3 _x39 _x38
theorem c7587 (_x33 : p true 2 3) (_x36 : ¬ p true 2 6) (_x27 : ¬ p true 0 6) (_x35 : ¬ p true 2 5) (_x26 : ¬ p true 0 5) (_x25 : p true 0 4) (_x22 : p true 0 1) (_x32 : ¬ p true 1 6) (_x39 : p true 3 6) (_x34 : p true 2 4) (_x28 : p true 1 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 1 5 := fun t => c63 h _x25 _x22 t _x38 _x33 _x34
  have h1 : ¬ p true 4 5 := fun t => c25 h _x25 _x22 _x28 _x33 _x38 t
  have h2 : ¬ p true 4 6 := fun t => c145 h _x25 _x22 _x28 _x33 _x39 t
  exact c1905 h _x26 h0 _x35 h1 _x27 _x32 _x36 h2
theorem c7588 (_x42 : ¬ p true 5 6) (_x22 : p true 0 1) (_x18 : ¬ p false 3 6) (_x34 : p true 2 4) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : ¬ p true 1 6 := fun t => c7581 h t _x18 _x34 _x28 _x29 _x9 _x17
  have h1 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h0)
  have h2 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h5 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h6 : p true 0 4 := Classical.byContradiction (fun t => c7585 h t _x42 _x22 _x18 _x34 _x28 _x29 _x9 _x17)
  have h7 : ¬ p true 0 5 := fun t => c135 h t h6 _x34 _x28 _x29 h4
  have h8 : ¬ p true 2 5 := fun t => c43 h h6 _x22 _x29 h4 t _x34
  have h9 : ¬ p true 0 6 := fun t => c255 h t h6 _x34 _x28 _x29 h2
  have h10 : ¬ p true 2 6 := fun t => c163 h h6 _x22 _x29 h2 t _x34
  have h11 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h7)
  have h12 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h10)
  have h13 : ¬ p true 2 3 := fun t => c7587 h t h10 h9 h8 h7 h6 _x22 h0 h2 _x34 _x28 h4
  have h14 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h13)
  have h15 : ¬ p false 0 3 := fun t => c7586 h h14 t h12 h11 h5 h1 h2 _x34 _x28 h3 h4
  have h16 : p true 0 3 := Classical.byContradiction (fun t => c3 h h15 t)
  have h17 : ¬ p true 4 6 := fun t => c149 h h16 _x22 _x28 _x34 t h2
  have h18 : ¬ p true 4 5 := fun t => c29 h h16 _x22 _x28 _x34 t h4
  have h19 : ¬ p true 1 5 := fun t => c127 h h6 h16 h4 t _x28 _x34
  exact c1905 h h7 h19 h8 h18 h9 h0 h10 h17
theorem c7589 (_x42 : p true 5 6) (_x11 : p false 1 6) (_x39 : p true 3 6) (_x23 : ¬ p true 0 2) (_x34 : p true 2 4) (_x28 : p true 1 2) (_x13 : p false 2 4) (_x6 : p false 0 6) (_x29 : p true 1 3) (_x30 : p true 1 4) (_x38 : p true 3 5) : False := by
  have h0 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h1 : ¬ p true 2 6 := fun t => c817 h _x30 _x29 _x38 _x42 t _x34
  have h2 : ¬ p true 4 6 := fun t => c765 h _x29 _x28 _x34 t _x42 _x38
  have h3 : ¬ p true 2 5 := fun t => c825 h _x30 _x29 _x39 _x42 t _x34
  have h4 : ¬ p true 4 5 := fun t => c761 h _x29 _x28 _x34 t _x42 _x39
  have h5 : ¬ p true 0 4 := fun t => c7533 h _x39 t _x42 _x28 _x34 _x29 _x30 _x38
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h4)
  have h7 : ¬ p false 1 5 := fun t => c446 h _x6 h0 _x13 h6 t _x11
  have h8 : p true 1 5 := Classical.byContradiction (fun t => c10 h h7 t)
  have h9 : ¬ p true 2 3 := fun t => c829 h h8 _x30 _x34 t _x39 _x42
  have h10 : ¬ p true 3 4 := fun t => c757 h h8 _x28 _x34 t _x39 _x42
  exact c1493 h _x23 h9 h3 h1 h5 h10 h4 h2
theorem c7590 (_x24 : p true 0 3) (_x41 : ¬ p true 4 6) (_x31 : p true 1 5) (_x36 : ¬ p true 2 6) (_x22 : ¬ p true 0 1) (_x42 : ¬ p true 5 6) (_x32 : ¬ p true 1 6) (_x23 : ¬ p true 0 2) (_x34 : p true 2 4) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x30 : p true 1 4) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 2 5 := fun t => c3155 h _x24 _x22 _x42 _x38 _x30 _x32 _x34 _x31 _x36 _x41 t _x29
  have h1 : ¬ p true 0 4 := fun t => c127 h t _x24 _x38 _x31 _x28 _x34
  have h2 : ¬ p true 0 5 := fun t => c7385 h t h0 _x23 _x36 h1 _x31 _x41 _x24 _x28 _x34 _x29 _x30
  exact c1149 h _x22 _x23 h1 h2 _x32 _x36 _x41 _x42
theorem c7591 (_x41 : ¬ p true 4 6) (_x31 : p true 1 5) (_x38 : p true 3 5) (_x36 : ¬ p true 2 6) (_x22 : ¬ p true 0 1) (_x42 : ¬ p true 5 6) (_x32 : ¬ p true 1 6) (_x23 : ¬ p true 0 2) (_x34 : p true 2 4) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x30 : p true 1 4) : False := by
  have h0 : ¬ p true 0 3 := fun t => c7590 h t _x41 _x31 _x36 _x22 _x42 _x32 _x23 _x34 _x28 _x29 _x30 _x38
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c1159 h _x22 _x23 h0 t _x32 _x36 _x41 _x42)
  have h2 : p true 0 5 := Classical.byContradiction (fun t => c1154 h _x22 _x23 h0 t _x32 _x36 _x41 _x42)
  exact c135 h h2 h1 _x34 _x28 _x29 _x38
theorem c7592 (_x31 : p true 1 5) (_x36 : ¬ p true 2 6) (_x22 : ¬ p true 0 1) (_x42 : ¬ p true 5 6) (_x32 : ¬ p true 1 6) (_x39 : p true 3 6) (_x23 : ¬ p true 0 2) (_x34 : p true 2 4) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x30 : p true 1 4) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 4 6 := fun t => c763 h _x31 _x28 _x34 t _x39 _x38
  exact c7591 h h0 _x31 _x38 _x36 _x22 _x42 _x32 _x23 _x34 _x28 _x29 _x30
theorem c7593 (_x3 : p false 0 3) (_x5 : p false 0 5) (_x14 : p false 2 5) (_x10 : p false 1 5) (_x15 : p false 2 6) (_x1 : p false 0 1) (_x21 : p false 5 6) (_x11 : p false 1 6) (_x18 : ¬ p false 3 6) (_x2 : p false 0 2) (_x13 : p false 2 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : ¬ p false 4 6 := fun t => c416 h _x2 _x1 _x10 _x21 t _x13
  have h1 : ¬ p false 2 3 := fun t => c360 h _x5 _x3 t _x15 _x11 _x10
  have h2 : ¬ p false 1 3 := fun t => c344 h _x3 _x2 _x15 _x21 _x10 t
  exact c6124 h _x13 _x11 _x21 h0 h2 _x5 _x18 _x1 _x14 h1 _x2 _x17
theorem c7594 (_x18 : ¬ p false 3 6) (_x34 : p true 2 4) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : ¬ p true 0 2 := fun t => c7571 h t _x34 _x28 _x29 _x9 _x17
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h0)
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h4 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h6 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h7 : ¬ p true 1 6 := fun t => c7581 h t _x18 _x34 _x28 _x29 _x9 _x17
  have h8 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h7)
  have h9 : ¬ p true 5 6 := fun t => c7589 h t h8 h6 h0 _x34 _x28 h2 h3 _x29 h4 h5
  have h10 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h9)
  have h11 : ¬ p true 0 1 := fun t => c7588 h h9 t _x18 _x34 _x28 _x29 _x9 _x17
  have h12 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h11)
  have h13 : ¬ p false 4 5 := fun t => c428 h h1 h12 h8 h10 t h2
  have h14 : p true 4 5 := Classical.byContradiction (fun t => c19 h h13 t)
  have h15 : ¬ p true 2 6 := fun t => c781 h h4 _x28 t h6 h5 h14
  have h16 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h15)
  have h17 : ¬ p true 1 5 := fun t => c7592 h t h15 h11 h9 h7 h6 h0 _x34 _x28 _x29 h4 h5
  have h18 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h17)
  have h19 : ¬ p false 4 6 := fun t => c416 h h1 h12 h18 h10 t h2
  have h20 : ¬ p false 0 4 := fun t => c414 h t h12 h18 h10 h16 h2
  have h21 : p true 4 6 := Classical.byContradiction (fun t => c20 h h19 t)
  have h22 : p true 0 4 := Classical.byContradiction (fun t => c4 h h20 t)
  have h23 : ¬ p true 2 5 := fun t => c769 h h4 _x28 t h5 h6 h21
  have h24 : ¬ p true 0 5 := fun t => c135 h t h22 _x34 _x28 _x29 h5
  have h25 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h23)
  have h26 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h24)
  have h27 : ¬ p false 0 3 := fun t => c7593 h t h26 h25 h18 h16 h12 h10 h8 _x18 h1 h2 _x17
  have h28 : ¬ p false 2 3 := fun t => c5454 h h10 h27 h19 h20 h2 _x17 _x18 h13 h3 h25 h12 t
  exact c1619 h h27 h28 _x17 _x18 h20 _x9 h13 h19
theorem c7595 (_x22 : ¬ p true 0 1) (_x32 : ¬ p true 1 6) (_x10 : p false 1 5) (_x36 : ¬ p true 2 6) (_x42 : ¬ p true 5 6) (_x34 : p true 2 4) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : ¬ p true 0 2 := fun t => c7571 h t _x34 _x28 _x29 _x9 _x17
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h0)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h4 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h5 : ¬ p false 4 5 := fun t => c446 h h2 h1 h3 t _x10 h4
  have h6 : p true 4 5 := Classical.byContradiction (fun t => c19 h h5 t)
  have h7 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h8 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h9 : p false 3 6 := Classical.byContradiction (fun t => c7594 h t _x34 _x28 _x29 _x9 _x17)
  have h10 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h11 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h12 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h13 : ¬ p false 4 6 := fun t => c416 h h1 h12 _x10 h8 t h3
  have h14 : ¬ p false 2 3 := fun t => c296 h h1 h12 _x10 h8 h9 t
  have h15 : ¬ p false 0 4 := fun t => c414 h t h12 _x10 h8 h7 h3
  have h16 : p true 2 3 := Classical.byContradiction (fun t => c12 h h14 t)
  have h17 : p true 0 4 := Classical.byContradiction (fun t => c4 h h15 t)
  have h18 : ¬ p true 0 5 := fun t => c135 h t h17 _x34 _x28 _x29 h11
  have h19 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h18)
  have h20 : ¬ p false 1 3 := fun t => c342 h h19 h1 h7 h9 t _x10
  have h21 : p false 0 3 := Classical.byContradiction (fun t => c1634 h t h20 h14 _x17 h15 _x9 h5 h13)
  have h22 : ¬ p false 2 5 := fun t => c288 h h21 h12 _x10 t h7 h9
  have h23 : p true 2 5 := Classical.byContradiction (fun t => c14 h h22 t)
  have h24 : ¬ p true 3 6 := fun t => c7482 h t h16 _x22 h0 h23 h6 _x42 _x28 _x34 _x29 h10 h11
  exact c3630 h h0 _x22 h24 h10 h16 _x34 h11 _x32 _x29 _x42 _x36 h23 _x28
theorem c7596 (_x32 : ¬ p true 1 6) (_x10 : p false 1 5) (_x36 : ¬ p true 2 6) (_x42 : ¬ p true 5 6) (_x34 : p true 2 4) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h2 : p false 3 6 := Classical.byContradiction (fun t => c7594 h t _x34 _x28 _x29 _x9 _x17)
  have h3 : ¬ p true 0 2 := fun t => c7571 h t _x34 _x28 _x29 _x9 _x17
  have h4 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h3)
  have h5 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h8 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h9 : ¬ p false 4 5 := fun t => c446 h h6 h4 h5 t _x10 h8
  have h10 : p true 4 5 := Classical.byContradiction (fun t => c19 h h9 t)
  have h11 : p true 0 1 := Classical.byContradiction (fun t => c7595 h t _x32 _x10 _x36 _x42 _x34 _x28 _x29 _x9 _x17)
  have h12 : ¬ p true 0 3 := fun t => c29 h t h11 _x28 _x34 h10 h7
  have h13 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h12)
  have h14 : ¬ p false 1 2 := fun t => c316 h h13 h4 t _x10 h1 h2
  have h15 : ¬ p false 1 3 := fun t => c344 h h13 h4 h0 h1 _x10 t
  have h16 : ¬ p false 2 5 := fun t => c332 h h13 h4 t _x10 h8 h2
  have h17 : p true 2 5 := Classical.byContradiction (fun t => c14 h h16 t)
  have h18 : ¬ p true 0 4 := fun t => c43 h t h11 _x29 h7 h17 _x34
  have h19 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h18)
  have h20 : ¬ p false 0 5 := fun t => c480 h t h19 h5 h0 h8 _x10
  have h21 : ¬ p false 0 1 := fun t => c4853 h _x34 h19 h13 h4 t
  exact c1336 h h21 h14 h15 _x9 h20 h16 _x17 h9
theorem c7597 (_x35 : p true 2 5) (_x22 : p true 0 1) (_x10 : p false 1 5) (_x36 : ¬ p true 2 6) (_x42 : ¬ p true 5 6) (_x34 : p true 2 4) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 1 6 := Classical.byContradiction (fun t => c7596 h t _x10 _x36 _x42 _x34 _x28 _x29 _x9 _x17)
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h2 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c7594 h t _x34 _x28 _x29 _x9 _x17)
  have h4 : ¬ p true 0 2 := fun t => c7571 h t _x34 _x28 _x29 _x9 _x17
  have h5 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h4)
  have h6 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h8 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h9 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h10 : ¬ p true 0 4 := fun t => c43 h t _x22 _x29 h9 _x35 _x34
  have h11 : ¬ p true 4 6 := fun t => c811 h h0 _x29 h9 _x35 _x34 t
  have h12 : ¬ p true 0 3 := fun t => c49 h t _x22 h8 _x34 _x35 h9
  have h13 : ¬ p true 3 6 := fun t => c831 h h0 h8 _x34 _x35 h9 t
  have h14 : ¬ p false 4 5 := fun t => c7437 h h5 _x10 h1 h10 _x35 t _x42 h3 _x34 _x29 h8 h9
  have h15 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h10)
  have h16 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h11)
  have h17 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h12)
  have h18 : p true 0 5 := Classical.byContradiction (fun t => c1137 h h4 h12 h10 t _x36 h13 h11 _x42)
  have h19 : ¬ p false 0 1 := fun t => c4853 h _x34 h15 h17 h5 t
  have h20 : ¬ p false 1 2 := fun t => c474 h h7 h15 h6 t _x10 h2
  have h21 : ¬ p false 2 5 := fun t => c704 h h15 h17 h3 h2 t h6
  have h22 : ¬ p false 1 3 := fun t => c556 h h15 h17 t _x10 h2 h16
  have h23 : ¬ p true 3 4 := fun t => c27 h h18 _x22 _x28 _x34 t h9
  have h24 : p false 0 5 := Classical.byContradiction (fun t => c1336 h h19 h20 h22 _x9 t h21 _x17 h14)
  have h25 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h23)
  exact c636 h h24 h5 h6 h25 h3 h2
theorem c7598 (_x3 : p false 0 3) (_x14 : p false 2 5) (_x10 : p false 1 5) (_x15 : p false 2 6) (_x21 : p false 5 6) (_x18 : p false 3 6) (_x2 : p false 0 2) (_x34 : p true 2 4) (_x28 : p true 1 2) (_x13 : p false 2 4) (_x6 : p false 0 6) (_x29 : p true 1 3) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p false 1 3 := fun t => c330 h _x6 _x2 _x14 _x10 t _x18
  have h1 : ¬ p false 4 5 := fun t => c640 h _x3 _x2 _x13 t _x21 _x18
  have h2 : ¬ p false 1 2 := fun t => c316 h _x3 _x2 t _x10 _x21 _x18
  have h3 : ¬ p false 1 6 := fun t => c332 h _x3 _x2 _x14 _x10 t _x18
  have h4 : ¬ p false 0 4 := fun t => c704 h t _x3 _x18 _x21 _x14 _x13
  have h5 : ¬ p false 0 1 := fun t => c288 h _x3 t _x10 _x14 _x15 _x18
  have h6 : ¬ p false 3 4 := fun t => c682 h _x6 _x3 t _x13 _x14 _x21
  have h7 : p true 0 4 := Classical.byContradiction (fun t => c4 h h4 t)
  have h8 : p false 4 6 := Classical.byContradiction (fun t => c1278 h h5 h2 h0 h3 h4 h6 h1 t)
  have h9 : ¬ p true 0 5 := fun t => c135 h t h7 _x34 _x28 _x29 _x38
  have h10 : ¬ p false 0 5 := fun t => c702 h t _x3 _x18 h8 _x13 _x14
  exact c5 h h10 h9
theorem c7599 (_x22 : p true 0 1) (_x10 : p false 1 5) (_x36 : ¬ p true 2 6) (_x42 : ¬ p true 5 6) (_x34 : p true 2 4) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 1 6 := Classical.byContradiction (fun t => c7596 h t _x10 _x36 _x42 _x34 _x28 _x29 _x9 _x17)
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h2 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c7594 h t _x34 _x28 _x29 _x9 _x17)
  have h4 : ¬ p true 0 2 := fun t => c7571 h t _x34 _x28 _x29 _x9 _x17
  have h5 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h4)
  have h6 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h8 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h9 : ¬ p true 2 5 := fun t => c7597 h t _x22 _x10 _x36 _x42 _x34 _x28 _x29 _x9 _x17
  have h10 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h9)
  have h11 : ¬ p false 0 3 := fun t => c7598 h t h10 _x10 h1 h2 h3 h5 _x34 _x28 h6 h7 _x29 h8
  have h12 : p true 0 3 := Classical.byContradiction (fun t => c3 h h11 t)
  have h13 : ¬ p true 4 5 := fun t => c29 h h12 _x22 _x28 _x34 t h8
  have h14 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h13)
  have h15 : ¬ p false 1 6 := fun t => c446 h h7 h5 h6 h14 _x10 t
  have h16 : ¬ p false 0 1 := fun t => c410 h h7 t _x10 h14 h6 h1
  have h17 : ¬ p false 3 4 := fun t => c650 h h7 h5 h10 h14 t h3
  have h18 : p true 3 4 := Classical.byContradiction (fun t => c16 h h17 t)
  have h19 : ¬ p true 0 5 := fun t => c27 h t _x22 _x28 _x34 h18 h8
  have h20 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h19)
  have h21 : ¬ p false 2 3 := fun t => c738 h h7 h20 h14 h6 t h3
  have h22 : p true 2 3 := Classical.byContradiction (fun t => c12 h h21 t)
  have h23 : p false 1 2 := Classical.byContradiction (fun t => c1231 h h16 t _x9 h15 h11 h21 h17 _x17)
  have h24 : ¬ p true 4 6 := fun t => c187 h h12 _x22 h0 t _x34 h22
  have h25 : ¬ p false 4 6 := fun t => c434 h h7 h5 h23 _x10 h14 t
  exact c20 h h25 h24
theorem c7600 (_x10 : p false 1 5) (_x36 : ¬ p true 2 6) (_x42 : ¬ p true 5 6) (_x34 : p true 2 4) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h2 : p false 3 6 := Classical.byContradiction (fun t => c7594 h t _x34 _x28 _x29 _x9 _x17)
  have h3 : ¬ p true 0 2 := fun t => c7571 h t _x34 _x28 _x29 _x9 _x17
  have h4 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h3)
  have h5 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h8 : p true 1 6 := Classical.byContradiction (fun t => c7596 h t _x10 _x36 _x42 _x34 _x28 _x29 _x9 _x17)
  have h9 : ¬ p true 0 1 := fun t => c7599 h t _x10 _x36 _x42 _x34 _x28 _x29 _x9 _x17
  have h10 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h9)
  have h11 : ¬ p false 4 6 := fun t => c416 h h4 h10 _x10 h1 t h5
  have h12 : ¬ p false 4 5 := fun t => c410 h h6 h10 _x10 t h5 h0
  have h13 : ¬ p false 2 3 := fun t => c296 h h4 h10 _x10 h1 h2 t
  have h14 : p true 4 6 := Classical.byContradiction (fun t => c20 h h11 t)
  have h15 : p true 4 5 := Classical.byContradiction (fun t => c19 h h12 t)
  have h16 : p true 2 3 := Classical.byContradiction (fun t => c12 h h13 t)
  exact c747 h h8 _x28 h16 h7 h15 h14
theorem c7601 (_x24 : p true 0 3) (_x12 : p false 2 3) (_x40 : p true 4 5) (_x31 : p true 1 5) (_x21 : p false 5 6) (_x18 : p false 3 6) (_x34 : p true 2 4) (_x28 : p true 1 2) (_x13 : p false 2 4) (_x29 : p true 1 3) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 0 4 := fun t => c127 h t _x24 _x38 _x31 _x28 _x34
  have h1 : ¬ p true 0 5 := fun t => c107 h t _x24 _x29 _x28 _x34 _x40
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h0)
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  exact c708 h h3 h2 _x13 _x12 _x18 _x21
theorem c7602 (_x32 : p true 1 6) (_x20 : ¬ p false 4 6) (_x19 : ¬ p false 4 5) (_x1 : p false 0 1) (_x10 : ¬ p false 1 5) (_x21 : p false 5 6) (_x18 : p false 3 6) (_x34 : p true 2 4) (_x28 : p true 1 2) (_x13 : p false 2 4) (_x6 : p false 0 6) (_x29 : p true 1 3) (_x38 : p true 3 5) : False := by
  have h0 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h3 : ¬ p true 2 3 := fun t => c855 h _x32 h2 _x38 t _x34 h0
  have h4 : ¬ p true 2 5 := fun t => c811 h _x32 _x29 _x38 t _x34 h0
  have h5 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h3)
  have h6 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h4)
  have h7 : ¬ p false 1 3 := fun t => c274 h _x6 _x1 t h5 h6 _x21
  have h8 : ¬ p true 0 3 := fun t => c7601 h t h5 h1 h2 _x21 _x18 _x34 _x28 _x13 _x29 _x38
  have h9 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h8)
  have h10 : ¬ p false 0 4 := fun t => c704 h t h9 _x18 _x21 h6 _x13
  have h11 : ¬ p false 1 2 := fun t => c268 h h9 _x1 t h6 _x21 _x18
  have h12 : ¬ p false 3 4 := fun t => c682 h _x6 h9 t _x13 h6 _x21
  have h13 : ¬ p false 1 6 := fun t => c306 h h9 _x1 t _x21 h6 h5
  exact c1263 h h11 h7 _x10 h13 h10 h12 _x19 _x20
theorem c7603 (_x12 : p false 2 3) (_x32 : ¬ p true 1 6) (_x39 : ¬ p true 3 6) (_x40 : p true 4 5) (_x1 : p false 0 1) (_x31 : p true 1 5) (_x36 : ¬ p true 2 6) (_x42 : ¬ p true 5 6) (_x18 : p false 3 6) (_x23 : ¬ p true 0 2) (_x34 : p true 2 4) (_x28 : p true 1 2) (_x13 : p false 2 4) (_x29 : p true 1 3) (_x38 : p true 3 5) : False := by
  have h0 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h2 : ¬ p true 0 3 := fun t => c7601 h t _x12 _x40 _x31 h1 _x18 _x34 _x28 _x13 _x29 _x38
  have h3 : ¬ p false 0 4 := fun t => c182 h t _x1 h0 _x18 _x12 _x13
  have h4 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h2)
  have h5 : p true 0 4 := Classical.byContradiction (fun t => c4 h h3 t)
  have h6 : ¬ p false 2 5 := fun t => c306 h h4 _x1 h0 h1 t _x12
  have h7 : ¬ p true 0 5 := fun t => c135 h t h5 _x34 _x28 _x29 _x38
  have h8 : p true 2 5 := Classical.byContradiction (fun t => c14 h h6 t)
  have h9 : p true 0 1 := Classical.byContradiction (fun t => c1155 h t _x23 h2 h7 _x32 _x36 _x39 _x42)
  exact c43 h h5 h9 _x29 _x38 h8 _x34
theorem c7604 (_x20 : ¬ p false 4 6) (_x19 : ¬ p false 4 5) (_x1 : p false 0 1) (_x10 : ¬ p false 1 5) (_x36 : ¬ p true 2 6) (_x42 : ¬ p true 5 6) (_x18 : p false 3 6) (_x23 : ¬ p true 0 2) (_x34 : p true 2 4) (_x28 : p true 1 2) (_x13 : p false 2 4) (_x6 : p false 0 6) (_x29 : p true 1 3) (_x30 : p true 1 4) (_x38 : p true 3 5) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h2 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h5 : ¬ p true 3 6 := fun t => c763 h h1 _x28 _x34 h4 t _x38
  have h6 : ¬ p true 1 6 := fun t => c7602 h t _x20 _x19 _x1 _x10 h2 _x18 _x34 _x28 _x13 _x6 _x29 _x38
  have h7 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h6)
  have h8 : ¬ p false 3 4 := fun t => c184 h h3 _x1 h7 _x18 t _x13
  have h9 : p true 3 4 := Classical.byContradiction (fun t => c16 h h8 t)
  have h10 : ¬ p false 2 3 := fun t => c7603 h t h6 h5 h0 _x1 h1 _x36 _x42 _x18 _x23 _x34 _x28 _x13 _x29 _x38
  have h11 : p true 2 3 := Classical.byContradiction (fun t => c12 h h10 t)
  have h12 : p true 0 1 := Classical.byContradiction (fun t => c3772 h t h0 _x36 h1 h5 h9 h11 _x29 _x34 _x30 h6 _x42 _x28)
  have h13 : ¬ p true 0 3 := fun t => c7494 h h4 h5 h11 h1 t h0 _x42 _x28 _x34 _x29 _x30 _x38
  have h14 : ¬ p true 0 5 := fun t => c27 h t h12 _x28 _x34 h9 _x38
  have h15 : ¬ p true 0 4 := fun t => c25 h t h12 _x28 h11 _x38 h0
  exact c1140 h _x23 h13 h15 h14 h6 _x36 h5 _x42
theorem c7605 (_x25 : p true 0 4) (_x33 : p true 2 3) (_x40 : p true 4 5) (_x31 : p true 1 5) (_x36 : ¬ p true 2 6) (_x42 : ¬ p true 5 6) (_x23 : ¬ p true 0 2) (_x34 : p true 2 4) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x30 : p true 1 4) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 0 1 := fun t => c63 h _x25 t _x31 _x38 _x33 _x34
  have h1 : p true 3 6 := Classical.byContradiction (fun t => c7500 h t _x33 h0 _x31 _x25 _x40 _x42 _x28 _x34 _x29 _x30 _x38)
  have h2 : ¬ p true 1 6 := fun t => c759 h t _x28 _x34 _x40 _x38 h1
  exact c7592 h _x31 _x36 h0 _x42 h2 h1 _x23 _x34 _x28 _x29 _x30 _x38
theorem c7606 (_x33 : p true 2 3) (_x40 : p true 4 5) (_x1 : p false 0 1) (_x31 : p true 1 5) (_x36 : ¬ p true 2 6) (_x42 : ¬ p true 5 6) (_x23 : ¬ p true 0 2) (_x34 : p true 2 4) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x30 : p true 1 4) (_x38 : p true 3 5) : False := by
  have h0 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h1 : ¬ p true 0 4 := fun t => c7605 h t _x33 _x40 _x31 _x36 _x42 _x23 _x34 _x28 _x29 _x30 _x38
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h1)
  have h3 : ¬ p false 0 3 := fun t => c4853 h _x34 h2 t h0 _x1
  have h4 : p true 0 3 := Classical.byContradiction (fun t => c3 h h3 t)
  have h5 : ¬ p true 0 1 := fun t => c29 h h4 t _x28 _x34 _x40 _x38
  have h6 : ¬ p true 0 5 := fun t => c107 h t h4 _x29 _x28 _x34 _x40
  have h7 : ¬ p true 3 6 := fun t => c7496 h t _x31 _x23 h5 h6 h1 _x40 _x42 _x28 _x34 _x30 _x38
  exact c7495 h h7 _x33 _x31 h4 h6 h1 _x40 _x42 _x28 _x34 _x29 _x30 _x38
theorem c7607 (_x19 : ¬ p false 4 5) (_x1 : p false 0 1) (_x10 : ¬ p false 1 5) (_x36 : ¬ p true 2 6) (_x42 : ¬ p true 5 6) (_x18 : p false 3 6) (_x23 : ¬ p true 0 2) (_x34 : p true 2 4) (_x28 : p true 1 2) (_x13 : p false 2 4) (_x6 : p false 0 6) (_x29 : p true 1 3) (_x30 : p true 1 4) (_x38 : p true 3 5) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c7604 h t _x19 _x1 _x10 _x36 _x42 _x18 _x23 _x34 _x28 _x13 _x6 _x29 _x30 _x38)
  have h5 : ¬ p true 2 3 := fun t => c7606 h t h3 _x1 h0 _x36 _x42 _x23 _x34 _x28 _x29 _x30 _x38
  have h6 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h5)
  have h7 : ¬ p true 0 3 := fun t => c7601 h t h6 h3 h0 h1 _x18 _x34 _x28 _x13 _x29 _x38
  have h8 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h7)
  have h9 : ¬ p false 0 4 := fun t => c4853 h _x34 t h8 h2 _x1
  have h10 : ¬ p false 0 5 := fun t => c672 h t h8 h6 _x13 h4 h1
  have h11 : p true 0 4 := Classical.byContradiction (fun t => c4 h h9 t)
  have h12 : p true 0 5 := Classical.byContradiction (fun t => c5 h h10 t)
  exact c135 h h12 h11 _x34 _x28 _x29 _x38
theorem c7608 (_x1 : p false 0 1) (_x36 : ¬ p true 2 6) (_x42 : ¬ p true 5 6) (_x34 : p true 2 4) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : ¬ p false 1 5 := fun t => c7600 h t _x36 _x42 _x34 _x28 _x29 _x9 _x17
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h h0 t)
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h3 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h4 : p false 3 6 := Classical.byContradiction (fun t => c7594 h t _x34 _x28 _x29 _x9 _x17)
  have h5 : ¬ p true 0 2 := fun t => c7571 h t _x34 _x28 _x29 _x9 _x17
  have h6 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h5)
  have h7 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h9 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h10 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h11 : p false 4 5 := Classical.byContradiction (fun t => c7607 h t _x1 h0 _x36 _x42 h4 h5 _x34 _x28 h7 h8 _x29 h9 h10)
  have h12 : ¬ p false 1 6 := fun t => c428 h h6 _x1 t h3 h11 h7
  have h13 : ¬ p false 0 3 := fun t => c640 h t h6 h7 h11 h3 h4
  have h14 : p true 1 6 := Classical.byContradiction (fun t => c11 h h12 t)
  have h15 : p true 0 3 := Classical.byContradiction (fun t => c3 h h13 t)
  have h16 : ¬ p true 0 4 := fun t => c127 h t h15 h10 h1 _x28 _x34
  have h17 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h16)
  have h18 : ¬ p false 2 3 := fun t => c632 h h17 h6 t h4 h3 h11
  have h19 : ¬ p false 2 5 := fun t => c7401 h h17 h0 h2 t h11 h3 h4 _x34 h8 _x9 _x17
  have h20 : p true 2 3 := Classical.byContradiction (fun t => c12 h h18 t)
  have h21 : p true 2 5 := Classical.byContradiction (fun t => c14 h h19 t)
  have h22 : ¬ p true 4 6 := fun t => c855 h h14 h1 h10 h20 _x34 t
  have h23 : ¬ p true 0 5 := fun t => c119 h t h15 h20 _x34 h9 h1
  have h24 : ¬ p true 0 1 := fun t => c49 h h15 t h9 _x34 h21 h10
  have h25 : ¬ p true 3 6 := fun t => c831 h h14 h9 _x34 h21 h10 t
  exact c1147 h h24 h5 h16 h23 _x36 h25 h22 _x42
theorem c7609 (_x19 : p false 4 5) (_x22 : p true 0 1) (_x10 : ¬ p false 1 5) (_x15 : p false 2 6) (_x21 : p false 5 6) (_x34 : p true 2 4) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h1 : p false 3 6 := Classical.byContradiction (fun t => c7594 h t _x34 _x28 _x29 _x9 _x17)
  have h2 : ¬ p true 0 2 := fun t => c7571 h t _x34 _x28 _x29 _x9 _x17
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h2)
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h8 : ¬ p false 0 3 := fun t => c640 h t h3 h4 _x19 _x21 h1
  have h9 : p true 0 3 := Classical.byContradiction (fun t => c3 h h8 t)
  have h10 : ¬ p true 0 4 := fun t => c127 h t h9 h7 h0 _x28 _x34
  have h11 : ¬ p true 2 5 := fun t => c49 h h9 _x22 h6 _x34 t h7
  have h12 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h10)
  have h13 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h11)
  exact c7401 h h12 _x10 _x15 h13 _x19 _x21 h1 _x34 h5 _x9 _x17
theorem c7610 (_x25 : ¬ p true 0 4) (_x36 : ¬ p true 2 6) (_x42 : ¬ p true 5 6) (_x34 : p true 2 4) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : ¬ p false 0 1 := fun t => c7608 h t _x36 _x42 _x34 _x28 _x29 _x9 _x17
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h h1 t)
  have h3 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h4 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h5 : ¬ p false 1 5 := fun t => c7600 h t _x36 _x42 _x34 _x28 _x29 _x9 _x17
  have h6 : ¬ p false 4 5 := fun t => c7609 h t h2 h5 h4 h3 _x34 _x28 _x29 _x9 _x17
  have h7 : p true 4 5 := Classical.byContradiction (fun t => c19 h h6 t)
  have h8 : ¬ p true 0 3 := fun t => c29 h t h2 _x28 _x34 h7 h0
  have h9 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h8)
  have h10 : p false 3 6 := Classical.byContradiction (fun t => c7594 h t _x34 _x28 _x29 _x9 _x17)
  have h11 : ¬ p true 0 2 := fun t => c7571 h t _x34 _x28 _x29 _x9 _x17
  have h12 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h11)
  have h13 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h14 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h15 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h16 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h17 : ¬ p false 2 5 := fun t => c704 h h16 h9 h10 h3 t h13
  have h18 : p true 2 5 := Classical.byContradiction (fun t => c14 h h17 t)
  have h19 : p true 0 5 := Classical.byContradiction (fun t => c7478 h h8 _x25 t h18 h12 h6 h7 _x42 _x28 _x34 _x29 h15 h0)
  have h20 : ¬ p true 3 4 := fun t => c27 h h19 h2 _x28 _x34 t h0
  have h21 : ¬ p true 2 3 := fun t => c47 h h19 h2 h15 _x34 t h0
  have h22 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h20)
  have h23 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h21)
  have h24 : ¬ p false 0 5 := fun t => c636 h t h12 h13 h22 h10 h3
  have h25 : ¬ p false 1 2 := fun t => c7181 h h22 h23 h16 h3 h2 t _x34 _x29 h15 _x17
  have h26 : p false 1 6 := Classical.byContradiction (fun t => c1326 h h1 h25 _x9 t h24 h17 _x17 h6)
  exact c5122 h h26 h1 _x17 h17 h14 h24 h13 h6 h9 h16 h25 h23
theorem c7611 (_x11 : p false 1 6) (_x4 : ¬ p false 0 4) (_x20 : ¬ p false 4 6) (_x16 : ¬ p false 3 4) (_x14 : p false 2 5) (_x12 : p false 2 3) (_x5 : p false 0 5) (_x3 : p false 0 3) (_x19 : ¬ p false 4 5) (_x1 : ¬ p false 0 1) (_x10 : ¬ p false 1 5) (_x21 : p false 5 6) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p false 1 3 := fun t => c376 h _x6 _x5 _x14 _x12 t _x11
  have h1 : ¬ p false 1 2 := fun t => c356 h _x5 _x3 _x12 t _x11 _x21
  exact c1283 h _x1 h1 h0 _x10 _x4 _x16 _x19 _x20
theorem c7612 (_x36 : ¬ p true 2 6) (_x42 : ¬ p true 5 6) (_x34 : p true 2 4) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h1 : p false 3 6 := Classical.byContradiction (fun t => c7594 h t _x34 _x28 _x29 _x9 _x17)
  have h2 : ¬ p true 0 2 := fun t => c7571 h t _x34 _x28 _x29 _x9 _x17
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h2)
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h7 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h8 : ¬ p false 1 5 := fun t => c7600 h t _x36 _x42 _x34 _x28 _x29 _x9 _x17
  have h9 : p true 1 5 := Classical.byContradiction (fun t => c10 h h8 t)
  have h10 : ¬ p false 0 1 := fun t => c7608 h t _x36 _x42 _x34 _x28 _x29 _x9 _x17
  have h11 : p true 0 1 := Classical.byContradiction (fun t => c1 h h10 t)
  have h12 : ¬ p false 4 5 := fun t => c7609 h t h11 h8 h7 h0 _x34 _x28 _x29 _x9 _x17
  have h13 : p true 4 5 := Classical.byContradiction (fun t => c19 h h12 t)
  have h14 : ¬ p true 0 3 := fun t => c29 h t h11 _x28 _x34 h13 h6
  have h15 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h14)
  have h16 : p true 0 4 := Classical.byContradiction (fun t => c7610 h t _x36 _x42 _x34 _x28 _x29 _x9 _x17)
  have h17 : ¬ p true 0 5 := fun t => c135 h t h16 _x34 _x28 _x29 h6
  have h18 : ¬ p true 2 3 := fun t => c63 h h16 h11 h9 h6 t _x34
  have h19 : ¬ p true 2 5 := fun t => c43 h h16 h11 _x29 h6 t _x34
  have h20 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h17)
  have h21 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h18)
  have h22 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h19)
  have h23 : ¬ p false 3 4 := fun t => c636 h h20 h3 h4 t h1 h0
  have h24 : ¬ p false 4 6 := fun t => c672 h h20 h15 h21 h4 t h0
  have h25 : ¬ p false 0 4 := fun t => c708 h h20 t h4 h21 h1 h0
  have h26 : ¬ p false 1 6 := fun t => c7611 h t h25 h24 h23 h22 h21 h20 h15 h12 h10 h8 h0 h5
  have h27 : p false 1 2 := Classical.byContradiction (fun t => c1273 h h10 t h8 h26 h25 h23 h12 h24)
  have h28 : p false 1 3 := Classical.byContradiction (fun t => c1268 h h10 t h8 h26 h25 h23 h12 h24)
  exact c348 h h20 h15 h28 h27 h7 h0
theorem c7613 (_x26 : ¬ p true 0 5) (_x41 : ¬ p true 4 6) (_x39 : ¬ p true 3 6) (_x32 : ¬ p true 1 6) (_x40 : p true 4 5) (_x42 : ¬ p true 5 6) (_x18 : p false 3 6) (_x2 : p false 0 2) (_x34 : p true 2 4) (_x28 : p true 1 2) (_x13 : p false 2 4) (_x29 : p true 1 3) (_x30 : p true 1 4) (_x38 : p true 3 5) : False := by
  have h0 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h1 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h3 : ¬ p true 2 5 := fun t => c7471 h _x32 _x41 _x38 _x39 _x26 t _x40 _x42 _x28 _x34 _x29 _x30
  have h4 : ¬ p false 1 5 := fun t => c448 h h2 _x2 _x13 h0 h1 t
  have h5 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h3)
  have h6 : p true 1 5 := Classical.byContradiction (fun t => c10 h h4 t)
  have h7 : ¬ p false 0 3 := fun t => c702 h h2 t _x18 h0 _x13 h5
  have h8 : ¬ p true 0 3 := fun t => c7519 h t h6 _x32 _x41 _x39 _x40 _x42 _x28 _x34 _x29 _x30 _x38
  exact c3 h h7 h8
theorem c7614 (_x19 : ¬ p false 4 5) (_x42 : ¬ p true 5 6) (_x34 : p true 2 4) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c7612 h t _x42 _x34 _x28 _x29 _x9 _x17)
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h2 : p false 3 6 := Classical.byContradiction (fun t => c7594 h t _x34 _x28 _x29 _x9 _x17)
  have h3 : ¬ p true 0 2 := fun t => c7571 h t _x34 _x28 _x29 _x9 _x17
  have h4 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h3)
  have h5 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h8 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h9 : ¬ p true 1 6 := fun t => c815 h t _x29 h7 h8 _x34 h0
  have h10 : ¬ p true 3 6 := fun t => c781 h h6 _x28 h0 t h7 h8
  have h11 : ¬ p true 4 6 := fun t => c785 h _x29 _x28 h0 t h8 h7
  have h12 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h9)
  have h13 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h11)
  have h14 : p true 0 5 := Classical.byContradiction (fun t => c7613 h t h11 h10 h9 h8 _x42 h2 h4 _x34 _x28 h5 _x29 h6 h7)
  have h15 : ¬ p true 0 4 := fun t => c135 h h14 t _x34 _x28 _x29 h7
  have h16 : ¬ p true 0 3 := fun t => c107 h h14 t _x29 _x28 _x34 h8
  have h17 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h15)
  have h18 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h16)
  have h19 : ¬ p false 2 5 := fun t => c704 h h17 h18 h2 h1 t h5
  have h20 : ¬ p false 1 2 := fun t => c246 h h17 h18 h2 h12 t h5
  have h21 : ¬ p true 3 4 := fun t => c7488 h h14 t h17 h4 _x19 h8 _x28 _x34 _x29 h7
  have h22 : ¬ p false 0 1 := fun t => c4853 h _x34 h17 h18 h4 t
  have h23 : ¬ p false 1 3 := fun t => c216 h h18 h4 h5 h13 h12 t
  have h24 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h21)
  have h25 : p false 0 5 := Classical.byContradiction (fun t => c1336 h h22 h20 h23 _x9 t h19 _x17 _x19)
  exact c636 h h25 h4 h5 h24 h2 h1
theorem c7615 (_x35 : p true 2 5) (_x19 : p false 4 5) (_x36 : p true 2 6) (_x21 : p false 5 6) (_x18 : p false 3 6) (_x2 : p false 0 2) (_x34 : p true 2 4) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h1 : ¬ p false 0 3 := fun t => c640 h t _x2 h0 _x19 _x21 _x18
  have h2 : p true 0 3 := Classical.byContradiction (fun t => c3 h h1 t)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h4 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h6 : ¬ p true 0 1 := fun t => c49 h h2 t h4 _x34 _x35 h5
  have h7 : ¬ p true 0 5 := fun t => c111 h t h2 _x29 h4 _x34 _x35
  have h8 : ¬ p true 4 6 := fun t => c813 h h4 _x29 h5 _x35 _x36 t
  have h9 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h6)
  have h10 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h7)
  have h11 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h8)
  have h12 : ¬ p false 1 5 := fun t => c416 h _x2 h9 t _x21 h11 h0
  have h13 : ¬ p false 1 2 := fun t => c384 h h10 h9 t h0 h11 _x21
  have h14 : ¬ p false 1 6 := fun t => c428 h _x2 h9 t _x21 _x19 h0
  have h15 : ¬ p false 3 4 := fun t => c636 h h10 _x2 h0 t _x18 _x21
  have h16 : ¬ p false 2 3 := fun t => c738 h h3 h10 _x19 h0 t _x18
  exact c1216 h h13 _x9 h12 h14 h1 h16 h15 _x17
theorem c7616 (_x32 : p true 1 6) (_x37 : p true 3 4) (_x35 : ¬ p true 2 5) (_x27 : ¬ p true 0 6) (_x24 : p true 0 3) (_x36 : p true 2 6) (_x42 : ¬ p true 5 6) (_x23 : ¬ p true 0 2) (_x34 : p true 2 4) (_x29 : p true 1 3) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 4 5 := fun t => c815 h _x32 _x29 _x38 t _x34 _x36
  have h1 : ¬ p true 1 5 := fun t => c857 h _x32 t _x38 _x37 _x34 _x36
  have h2 : ¬ p true 0 4 := fun t => c233 h t _x24 _x29 _x32 _x36 _x34
  have h3 : ¬ p true 0 1 := fun t => c181 h _x24 t _x32 _x36 _x34 _x37
  exact c1099 h h3 _x23 h2 _x27 h1 _x35 h0 _x42
theorem c7617 (_x5 : p false 0 5) (_x1 : ¬ p false 0 1) (_x10 : ¬ p false 1 5) (_x11 : p false 1 6) (_x16 : ¬ p false 3 4) (_x3 : ¬ p false 0 3) (_x19 : p false 4 5) (_x18 : p false 3 6) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h2 : ¬ p false 2 3 := fun t => c738 h h1 _x5 _x19 h0 t _x18
  have h3 : ¬ p false 1 2 := fun t => c500 h h1 _x5 _x19 h0 t _x11
  exact c1236 h _x1 h3 _x9 _x10 _x3 h2 _x16 _x17
theorem c7618 (_x42 : ¬ p true 5 6) (_x34 : p true 2 4) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 3 6 := Classical.byContradiction (fun t => c7594 h t _x34 _x28 _x29 _x9 _x17)
  have h1 : ¬ p true 0 2 := fun t => c7571 h t _x34 _x28 _x29 _x9 _x17
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h1)
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h7 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h8 : p true 2 6 := Classical.byContradiction (fun t => c7612 h t _x42 _x34 _x28 _x29 _x9 _x17)
  have h9 : p false 4 5 := Classical.byContradiction (fun t => c7614 h t _x42 _x34 _x28 _x29 _x9 _x17)
  have h10 : ¬ p false 0 3 := fun t => c640 h t h2 h3 h9 h7 h0
  have h11 : p true 0 3 := Classical.byContradiction (fun t => c3 h h10 t)
  have h12 : ¬ p true 0 6 := fun t => c231 h t h11 _x29 h5 _x34 h8
  have h13 : ¬ p true 2 5 := fun t => c7615 h t h9 h8 h7 h0 h2 _x34 _x29 _x9 _x17
  have h14 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h13)
  have h15 : ¬ p false 3 4 := fun t => c650 h h4 h2 h14 h9 t h0
  have h16 : p true 3 4 := Classical.byContradiction (fun t => c16 h h15 t)
  have h17 : ¬ p true 1 6 := fun t => c7616 h t h16 h13 h12 h11 h8 _x42 h1 _x34 _x29 h6
  have h18 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h17)
  have h19 : ¬ p false 1 5 := fun t => c446 h h4 h2 h3 h9 t h18
  have h20 : ¬ p false 0 1 := fun t => c428 h h2 t h18 h7 h9 h3
  have h21 : p true 1 5 := Classical.byContradiction (fun t => c10 h h19 t)
  have h22 : ¬ p false 0 5 := fun t => c7617 h t h20 h19 h18 h15 h10 h9 h0 _x29 _x9 _x17
  have h23 : ¬ p true 0 5 := fun t => c125 h t h11 h16 _x34 _x28 h21
  exact c5 h h22 h23
theorem c7619 (_x21 : p false 5 6) (_x11 : p false 1 6) (_x19 : p false 4 5) (_x34 : p true 2 4) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : ¬ p true 0 2 := fun t => c7571 h t _x34 _x28 _x29 _x9 _x17
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h0)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h4 : ¬ p false 1 5 := fun t => c446 h h2 h1 h3 _x19 t _x11
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h7 : p true 5 6 := Classical.byContradiction (fun t => c7618 h t _x34 _x28 _x29 _x9 _x17)
  have h8 : ¬ p true 2 6 := fun t => c817 h h5 _x29 h6 h7 t _x34
  have h9 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h8)
  have h10 : ¬ p false 0 1 := fun t => c428 h h1 t _x11 _x21 _x19 h3
  have h11 : ¬ p true 0 1 := fun t => c7609 h _x19 t h4 h9 _x21 _x34 _x28 _x29 _x9 _x17
  exact c1 h h10 h11
theorem c7620 (_x1 : ¬ p false 0 1) (_x11 : p false 1 6) (_x3 : ¬ p false 0 3) (_x19 : p false 4 5) (_x34 : p true 2 4) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : ¬ p true 0 2 := fun t => c7571 h t _x34 _x28 _x29 _x9 _x17
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h2)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h5 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h6 : ¬ p false 1 5 := fun t => c446 h h4 h3 h5 _x19 t _x11
  have h7 : p true 1 5 := Classical.byContradiction (fun t => c10 h h6 t)
  have h8 : ¬ p true 0 4 := fun t => c127 h t h0 h1 h7 _x28 _x34
  have h9 : p true 5 6 := Classical.byContradiction (fun t => c7618 h t _x34 _x28 _x29 _x9 _x17)
  have h10 : ¬ p true 4 6 := fun t => c765 h _x29 _x28 _x34 t h9 h1
  have h11 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h12 : ¬ p true 2 6 := fun t => c817 h h11 _x29 h1 h9 t _x34
  have h13 : p false 3 6 := Classical.byContradiction (fun t => c7594 h t _x34 _x28 _x29 _x9 _x17)
  have h14 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h15 : ¬ p true 2 5 := fun t => c49 h h0 h14 h11 _x34 t h1
  have h16 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h15)
  have h17 : ¬ p true 0 5 := fun t => c7385 h t h15 h2 h12 h8 h7 h10 h0 _x28 _x34 _x29 h11
  have h18 : ¬ p false 3 4 := fun t => c650 h h4 h3 h16 _x19 t h13
  have h19 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h17)
  exact c7617 h h19 _x1 h6 _x11 h18 _x3 _x19 h13 _x29 _x9 _x17
theorem c7621 (_x11 : p false 1 6) (_x3 : ¬ p false 0 3) (_x19 : p false 4 5) (_x34 : p true 2 4) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : p true 5 6 := Classical.byContradiction (fun t => c7618 h t _x34 _x28 _x29 _x9 _x17)
  have h3 : ¬ p true 4 6 := fun t => c765 h _x29 _x28 _x34 t h2 h1
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h3)
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h6 : ¬ p true 2 6 := fun t => c817 h h5 _x29 h1 h2 t _x34
  have h7 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h6)
  have h8 : p false 3 6 := Classical.byContradiction (fun t => c7594 h t _x34 _x28 _x29 _x9 _x17)
  have h9 : ¬ p true 0 2 := fun t => c7571 h t _x34 _x28 _x29 _x9 _x17
  have h10 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h9)
  have h11 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h12 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h13 : ¬ p false 1 5 := fun t => c446 h h12 h10 h11 _x19 t _x11
  have h14 : p true 1 5 := Classical.byContradiction (fun t => c10 h h13 t)
  have h15 : ¬ p true 0 4 := fun t => c127 h t h0 h1 h14 _x28 _x34
  have h16 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h15)
  have h17 : ¬ p false 5 6 := fun t => c7619 h t _x11 _x19 _x34 _x28 _x29 _x9 _x17
  have h18 : p false 0 1 := Classical.byContradiction (fun t => c7620 h t _x11 _x3 _x19 _x34 _x28 _x29 _x9 _x17)
  have h19 : ¬ p false 1 3 := fun t => c164 h h10 h18 t h8 h4 h11
  have h20 : ¬ p false 2 5 := fun t => c420 h h16 h18 _x11 h7 t _x19
  have h21 : ¬ p false 0 5 := fun t => c418 h t h18 _x11 h7 h11 _x19
  have h22 : ¬ p false 3 4 := fun t => c184 h h10 h18 _x11 h8 t h11
  have h23 : ¬ p false 2 3 := fun t => c182 h h16 h18 _x11 h8 t h11
  exact c1685 h _x3 h19 h23 h22 h21 h13 h20 h17
theorem c7622 (_x3 : ¬ p false 0 3) (_x19 : p false 4 5) (_x34 : p true 2 4) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : p true 5 6 := Classical.byContradiction (fun t => c7618 h t _x34 _x28 _x29 _x9 _x17)
  have h2 : ¬ p true 4 6 := fun t => c765 h _x29 _x28 _x34 t h1 h0
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h2)
  have h4 : p false 3 6 := Classical.byContradiction (fun t => c7594 h t _x34 _x28 _x29 _x9 _x17)
  have h5 : ¬ p true 0 2 := fun t => c7571 h t _x34 _x28 _x29 _x9 _x17
  have h6 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h5)
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h8 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h9 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h10 : ¬ p false 1 6 := fun t => c7621 h t _x3 _x19 _x34 _x28 _x29 _x9 _x17
  have h11 : p true 1 6 := Classical.byContradiction (fun t => c11 h h10 t)
  have h12 : ¬ p true 2 3 := fun t => c827 h h11 h8 _x34 t h0 h1
  have h13 : ¬ p true 0 4 := fun t => c577 h t h9 h0 h1 h11 h8
  have h14 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h12)
  have h15 : ¬ p true 4 5 := fun t => c7539 h t h5 h13 h9 h1 h4 _x28 _x34 h7 _x29 _x9 h0
  have h16 : p true 2 5 := Classical.byContradiction (fun t => c7397 h h1 h5 t h13 h15 h11 h2 _x28 _x34 _x29 h8 h0)
  have h17 : ¬ p false 0 5 := fun t => c630 h t h6 h14 h4 h3 _x19
  have h18 : ¬ p true 0 5 := fun t => c111 h t h9 _x29 h8 _x34 h16
  exact c5 h h17 h18
theorem c7623 (_x19 : p false 4 5) (_x34 : p true 2 4) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : p true 5 6 := Classical.byContradiction (fun t => c7618 h t _x34 _x28 _x29 _x9 _x17)
  have h2 : ¬ p true 4 6 := fun t => c765 h _x29 _x28 _x34 t h1 h0
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h2)
  have h4 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h5 : ¬ p true 2 6 := fun t => c817 h h4 _x29 h0 h1 t _x34
  have h6 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h5)
  have h7 : p false 3 6 := Classical.byContradiction (fun t => c7594 h t _x34 _x28 _x29 _x9 _x17)
  have h8 : ¬ p true 0 2 := fun t => c7571 h t _x34 _x28 _x29 _x9 _x17
  have h9 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h8)
  have h10 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h11 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h12 : p false 0 3 := Classical.byContradiction (fun t => c7622 h t _x19 _x34 _x28 _x29 _x9 _x17)
  have h13 : ¬ p false 2 5 := fun t => c652 h h12 h9 t _x19 h3 h7
  have h14 : ¬ p false 0 5 := fun t => c698 h t h12 h7 h6 h10 _x19
  have h15 : p true 2 5 := Classical.byContradiction (fun t => c14 h h13 t)
  have h16 : p true 0 5 := Classical.byContradiction (fun t => c5 h h14 t)
  have h17 : ¬ p true 0 4 := fun t => c135 h h16 t _x34 _x28 _x29 h0
  have h18 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h17)
  have h19 : ¬ p false 0 1 := fun t => c4880 h h13 h18 h12 h9 t
  have h20 : ¬ p false 3 4 := fun t => c6891 h h11 _x19 _x17 h12 h14 h18 h9 h3 h6 h19 t
  have h21 : ¬ p true 3 4 := fun t => c4443 h h4 _x28 h1 h0 h3 h15 _x34 t h16 h18 h9
  exact c16 h h20 h21
theorem c7624 (_x5 : ¬ p false 0 5) (_x3 : p false 0 3) (_x34 : p true 2 4) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : ¬ p false 4 5 := fun t => c7623 h t _x34 _x28 _x29 _x9 _x17
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c19 h h0 t)
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h4 : p true 5 6 := Classical.byContradiction (fun t => c7618 h t _x34 _x28 _x29 _x9 _x17)
  have h5 : ¬ p true 2 6 := fun t => c817 h h2 _x29 h3 h4 t _x34
  have h6 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h5)
  have h7 : ¬ p true 4 6 := fun t => c765 h _x29 _x28 _x34 t h4 h3
  have h8 : ¬ p true 0 2 := fun t => c7571 h t _x34 _x28 _x29 _x9 _x17
  have h9 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h8)
  have h10 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h11 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h12 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h13 : ¬ p true 0 4 := fun t => c135 h h12 t _x34 _x28 _x29 h3
  have h14 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h13)
  have h15 : ¬ p false 0 1 := fun t => c4853 h _x34 h14 _x3 h9 t
  have h16 : ¬ p true 3 4 := fun t => c7488 h h12 t h14 h9 h0 h1 _x28 _x34 _x29 h3
  have h17 : ¬ p true 1 6 := fun t => c6892 h _x17 _x3 h3 _x5 _x28 h13 t h8 h4 h7 h5 h15 _x34 h16
  have h18 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h16)
  have h19 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h17)
  have h20 : ¬ p false 1 2 := fun t => c244 h h11 _x3 h18 h10 t h19
  have h21 : ¬ p false 1 3 := fun t => c214 h h11 h9 h10 h18 t h19
  have h22 : ¬ p false 5 6 := fun t => c7584 h h18 h21 h6 h0 h15 _x3 t h19 _x29 _x9 _x17
  exact c1333 h h15 h20 h21 _x9 _x5 _x17 h0 h22
theorem c7625 (_x25 : ¬ p true 0 4) (_x3 : p false 0 3) (_x34 : p true 2 4) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : p true 5 6 := Classical.byContradiction (fun t => c7618 h t _x34 _x28 _x29 _x9 _x17)
  have h2 : ¬ p true 4 6 := fun t => c765 h _x29 _x28 _x34 t h1 h0
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h2)
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h5 : p false 3 6 := Classical.byContradiction (fun t => c7594 h t _x34 _x28 _x29 _x9 _x17)
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c7624 h t _x3 _x34 _x28 _x29 _x9 _x17)
  have h7 : ¬ p false 2 5 := fun t => c702 h h6 _x3 h5 h3 h4 t
  have h8 : ¬ p false 4 5 := fun t => c7623 h t _x34 _x28 _x29 _x9 _x17
  have h9 : p true 4 5 := Classical.byContradiction (fun t => c19 h h8 t)
  have h10 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h11 : ¬ p true 2 6 := fun t => c817 h h10 _x29 h0 h1 t _x34
  have h12 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h11)
  have h13 : ¬ p true 0 2 := fun t => c7571 h t _x34 _x28 _x29 _x9 _x17
  have h14 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h13)
  have h15 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h16 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h17 : ¬ p true 0 3 := fun t => c7539 h h9 h13 _x25 t h1 h5 _x28 _x34 h15 _x29 _x9 h0
  have h18 : ¬ p true 1 6 := fun t => c7525 h t h6 h16 _x3 h1 h5 _x28 _x34 _x29 h10 _x17
  have h19 : ¬ p false 0 1 := fun t => c4853 h _x34 h16 _x3 h14 t
  have h20 : p true 0 5 := Classical.byContradiction (fun t => c7526 h h9 h18 t _x25 h17 h11 h1 _x28 _x34 _x29 h0)
  have h21 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h18)
  have h22 : ¬ p true 3 4 := fun t => c7488 h h20 t h16 h14 h8 h9 _x28 _x34 _x29 h0
  have h23 : ¬ p false 1 3 := fun t => c216 h _x3 h14 h4 h3 h21 t
  have h24 : ¬ p false 1 2 := fun t => c246 h h16 _x3 h5 h21 t h4
  have h25 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h22)
  have h26 : ¬ p false 5 6 := fun t => c7584 h h25 h23 h12 h8 h19 _x3 t h21 _x29 _x9 _x17
  exact c1332 h h19 h24 h23 _x9 h7 _x17 h8 h26
theorem c7626 (_x3 : p false 0 3) (_x34 : p true 2 4) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 5 6 := Classical.byContradiction (fun t => c7618 h t _x34 _x28 _x29 _x9 _x17)
  have h1 : ¬ p false 4 5 := fun t => c7623 h t _x34 _x28 _x29 _x9 _x17
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c19 h h1 t)
  have h3 : ¬ p true 3 6 := fun t => c761 h _x29 _x28 _x34 h2 h0 t
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h5 : ¬ p true 4 6 := fun t => c765 h _x29 _x28 _x34 t h0 h4
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h5)
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h8 : ¬ p true 2 6 := fun t => c817 h h7 _x29 h4 h0 t _x34
  have h9 : p false 3 6 := Classical.byContradiction (fun t => c7594 h t _x34 _x28 _x29 _x9 _x17)
  have h10 : ¬ p true 0 2 := fun t => c7571 h t _x34 _x28 _x29 _x9 _x17
  have h11 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h12 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h13 : p false 0 5 := Classical.byContradiction (fun t => c7624 h t _x3 _x34 _x28 _x29 _x9 _x17)
  have h14 : ¬ p false 2 5 := fun t => c702 h h13 _x3 h9 h6 h11 t
  have h15 : p true 2 5 := Classical.byContradiction (fun t => c14 h h14 t)
  have h16 : p true 0 4 := Classical.byContradiction (fun t => c7625 h t _x3 _x34 _x28 _x29 _x9 _x17)
  have h17 : ¬ p true 0 5 := fun t => c135 h t h16 _x34 _x28 _x29 h4
  have h18 : ¬ p true 0 3 := fun t => c109 h h16 t _x29 _x28 h15 h2
  have h19 : ¬ p true 0 1 := fun t => c43 h h16 t _x29 h4 h15 _x34
  exact c7534 h h19 h10 h3 h17 h18 h5 h8 h0 h9 _x28 _x34 h12 _x9 _x17
theorem c7627 (_x34 : p true 2 4) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : ¬ p true 0 2 := fun t => c7571 h t _x34 _x28 _x29 _x9 _x17
  have h4 : p false 3 6 := Classical.byContradiction (fun t => c7594 h t _x34 _x28 _x29 _x9 _x17)
  have h5 : p true 5 6 := Classical.byContradiction (fun t => c7618 h t _x34 _x28 _x29 _x9 _x17)
  have h6 : ¬ p true 4 6 := fun t => c765 h _x29 _x28 _x34 t h5 h2
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h6)
  have h8 : ¬ p false 4 5 := fun t => c7623 h t _x34 _x28 _x29 _x9 _x17
  have h9 : p true 4 5 := Classical.byContradiction (fun t => c19 h h8 t)
  have h10 : ¬ p false 0 3 := fun t => c7626 h t _x34 _x28 _x29 _x9 _x17
  have h11 : p true 0 3 := Classical.byContradiction (fun t => c3 h h10 t)
  have h12 : ¬ p true 0 5 := fun t => c107 h t h11 _x29 _x28 _x34 h9
  have h13 : ¬ p true 0 1 := fun t => c29 h h11 t _x28 _x34 h9 h2
  have h14 : p true 0 4 := Classical.byContradiction (fun t => c7539 h h9 h3 t h11 h5 h4 _x28 _x34 h1 _x29 _x9 h2)
  have h15 : ¬ p true 1 6 := fun t => c561 h h14 h11 _x29 t h5 h9
  have h16 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h12)
  have h17 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h13)
  have h18 : ¬ p true 2 5 := fun t => c109 h h14 h11 _x29 _x28 t h9
  have h19 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h15)
  have h20 : ¬ p false 2 5 := fun t => c422 h h16 h17 h19 h7 h0 t
  exact c14 h h20 h18
theorem c7628 (_x31 : p true 1 5) (_x40 : p true 4 5) (_x23 : ¬ p true 0 2) (_x32 : ¬ p true 1 6) (_x27 : ¬ p true 0 6) (_x42 : p true 5 6) (_x35 : ¬ p true 2 5) (_x25 : p true 0 4) (_x24 : p true 0 3) (_x34 : ¬ p true 2 4) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x30 : p true 1 4) : False := by
  have h0 : ¬ p true 3 6 := fun t => c585 h _x25 _x24 t _x42 _x31 _x30
  have h1 : ¬ p true 2 3 := fun t => c117 h _x25 _x24 t _x28 _x31 _x40
  have h2 : ¬ p true 4 6 := fun t => c557 h _x25 _x24 _x29 _x31 _x42 t
  exact c1596 h _x23 h1 _x34 _x35 _x27 _x32 h0 h2
theorem c7629 (_x18 : p false 3 6) (_x10 : p false 1 5) (_x40 : p true 4 5) (_x2 : p false 0 2) (_x32 : ¬ p true 1 6) (_x42 : p true 5 6) (_x35 : ¬ p true 2 5) (_x5 : p false 0 5) (_x3 : ¬ p false 0 3) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h2 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h3 : ¬ p false 4 5 := fun t => c446 h h0 _x2 h1 t _x10 h2
  have h4 : ¬ p false 4 6 := fun t => c448 h _x5 _x2 h1 t h2 _x10
  have h5 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h6 : ¬ p false 3 4 := fun t => c732 h h0 _x5 h5 h1 t _x18
  have h7 : p true 3 4 := Classical.byContradiction (fun t => c16 h h6 t)
  have h8 : ¬ p true 2 6 := fun t => c789 h _x29 _x28 t _x42 _x40 h7
  have h9 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h8)
  have h10 : ¬ p false 0 4 := fun t => c480 h _x5 t h1 h9 h2 _x10
  have h11 : ¬ p false 1 3 := fun t => c330 h h0 _x2 h5 _x10 t _x18
  exact c6926 h _x17 _x5 _x2 _x3 h11 _x29 h4 h3 _x9 _x35 _x32 h10
theorem c7630 (_x40 : p true 4 5) (_x23 : ¬ p true 0 2) (_x42 : p true 5 6) (_x25 : p true 0 4) (_x5 : p false 0 5) (_x3 : ¬ p false 0 3) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h2 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h4 : ¬ p true 1 6 := fun t => c577 h _x25 h2 h3 _x42 t h1
  have h5 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h4)
  have h6 : ¬ p true 0 6 := fun t => c587 h t _x25 h1 _x29 h3 _x42
  have h7 : ¬ p true 2 5 := fun t => c129 h _x25 h2 h3 t _x28 h1
  have h8 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h7)
  have h9 : ¬ p true 2 4 := fun t => c7627 h t _x28 _x29 _x9 _x17
  have h10 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h11 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h12 : ¬ p true 1 5 := fun t => c7628 h t _x40 _x23 h4 h6 _x42 h7 _x25 h2 h9 _x28 _x29 h1
  have h13 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h12)
  have h14 : ¬ p false 4 6 := fun t => c448 h _x5 h0 h10 t h5 h13
  have h15 : ¬ p false 4 5 := fun t => c446 h h11 h0 h10 t h13 h5
  have h16 : p true 4 6 := Classical.byContradiction (fun t => c20 h h14 t)
  have h17 : ¬ p false 3 6 := fun t => c7629 h t h13 _x40 h0 h4 _x42 h7 _x5 _x3 _x28 _x29 _x9 _x17
  have h18 : ¬ p false 0 4 := fun t => c478 h h11 t h10 h8 h13 h5
  have h19 : ¬ p true 0 1 := fun t => c509 h _x25 t _x29 h3 _x42 h16
  have h20 : p true 3 6 := Classical.byContradiction (fun t => c18 h h17 t)
  have h21 : p false 2 3 := Classical.byContradiction (fun t => c1619 h _x3 t _x17 h17 h18 _x9 h15 h14)
  have h22 : p false 1 3 := Classical.byContradiction (fun t => c1624 h _x3 t _x17 h17 h18 _x9 h15 h14)
  have h23 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h19)
  exact c3881 h h22 h10 h20 h21 h3 h16 _x42 h8 _x5 h23
theorem c7631 (_x23 : ¬ p true 0 2) (_x42 : p true 5 6) (_x25 : p true 0 4) (_x5 : p false 0 5) (_x3 : ¬ p false 0 3) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : ¬ p true 1 6 := fun t => c577 h _x25 h1 h2 _x42 t h0
  have h4 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h3)
  have h5 : ¬ p true 2 5 := fun t => c129 h _x25 h1 h2 t _x28 h0
  have h6 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h5)
  have h7 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h9 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h10 : ¬ p true 4 5 := fun t => c7630 h t _x23 _x42 _x25 _x5 _x3 _x28 _x29 _x9 _x17
  have h11 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h10)
  have h12 : ¬ p false 1 5 := fun t => c446 h h8 h9 h7 h11 t h4
  have h13 : ¬ p false 1 2 := fun t => c500 h h8 _x5 h11 h7 t h4
  have h14 : p true 1 5 := Classical.byContradiction (fun t => c10 h h12 t)
  have h15 : ¬ p true 3 6 := fun t => c585 h _x25 h1 t _x42 h14 h0
  have h16 : ¬ p true 4 6 := fun t => c557 h _x25 h1 _x29 h14 _x42 t
  have h17 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h15)
  have h18 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h16)
  have h19 : ¬ p false 2 3 := fun t => c738 h h8 _x5 h11 h7 t h17
  exact c7421 h h9 h18 h12 h13 h4 h19 h6 h11 h17 h8 _x9 _x17
theorem c7632 (_x42 : p true 5 6) (_x26 : ¬ p true 0 5) (_x25 : p true 0 4) (_x5 : p false 0 5) (_x3 : ¬ p false 0 3) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h3 : ¬ p true 2 5 := fun t => c129 h _x25 h1 h0 t _x28 h2
  have h4 : ¬ p true 0 6 := fun t => c587 h t _x25 h2 _x29 h0 _x42
  have h5 : ¬ p true 1 6 := fun t => c577 h _x25 h1 h0 _x42 t h2
  have h6 : p true 0 2 := Classical.byContradiction (fun t => c7631 h t _x42 _x25 _x5 _x3 _x28 _x29 _x9 _x17)
  have h7 : ¬ p false 2 3 := fun t => c5792 h t _x29 h0 h6
  have h8 : ¬ p true 4 5 := fun t => c77 h h1 h6 _x28 h2 t h0
  have h9 : p true 2 3 := Classical.byContradiction (fun t => c12 h h7 t)
  have h10 : ¬ p true 4 6 := fun t => c749 h h2 _x28 h9 h0 _x42 t
  have h11 : ¬ p true 1 5 := fun t => c89 h _x25 h6 h9 h0 t h2
  have h12 : p true 3 6 := Classical.byContradiction (fun t => c1904 h _x26 h11 h3 h8 h4 h5 t h10)
  have h13 : p true 2 6 := Classical.byContradiction (fun t => c1905 h _x26 h11 h3 h8 h4 h5 t h10)
  exact c249 h _x25 h1 h12 h13 _x28 h2
theorem c7633 (_x39 : p true 3 6) (_x31 : ¬ p true 1 5) (_x33 : p true 2 3) (_x40 : ¬ p true 4 5) (_x23 : p true 0 2) (_x26 : ¬ p true 0 5) (_x35 : ¬ p true 2 5) (_x25 : p true 0 4) (_x24 : p true 0 3) (_x28 : p true 1 2) (_x30 : p true 1 4) : False := by
  have h0 : ¬ p true 0 6 := fun t => c251 h t _x25 _x30 _x28 _x33 _x39
  have h1 : ¬ p true 2 6 := fun t => c249 h _x25 _x24 _x39 t _x28 _x30
  have h2 : ¬ p true 1 6 := fun t => c209 h _x25 _x23 _x33 _x39 t _x30
  exact c5148 h h2 _x35 h0 h1 _x26 _x40 _x24 _x31 _x30 _x28 _x23
theorem c7634 (_x32 : ¬ p true 1 6) (_x2 : ¬ p false 0 2) (_x4 : ¬ p false 0 4) (_x41 : ¬ p true 4 6) (_x39 : ¬ p true 3 6) (_x31 : ¬ p true 1 5) (_x40 : ¬ p true 4 5) (_x21 : p false 5 6) (_x26 : ¬ p true 0 5) (_x35 : ¬ p true 2 5) (_x28 : p true 1 2) (_x6 : p false 0 6) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x38 : p true 3 5) : False := by
  have h0 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c1902 h _x26 _x31 _x35 _x40 _x32 t _x39 _x41)
  exact c7432 h _x2 _x31 _x32 _x26 _x4 h1 _x35 _x40 _x21 h0 _x28 _x6 _x29 _x9 _x38
theorem c7635 (_x41 : ¬ p true 4 6) (_x23 : p true 0 2) (_x26 : ¬ p true 0 5) (_x25 : p true 0 4) (_x5 : p false 0 5) (_x3 : ¬ p false 0 3) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h4 : ¬ p true 2 5 := fun t => c129 h _x25 h2 h1 t _x28 h3
  have h5 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h4)
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h7 : ¬ p true 4 5 := fun t => c77 h h2 _x23 _x28 h3 t h1
  have h8 : ¬ p false 2 3 := fun t => c5792 h t _x29 h1 _x23
  have h9 : p true 2 3 := Classical.byContradiction (fun t => c12 h h8 t)
  have h10 : ¬ p true 1 5 := fun t => c89 h _x25 _x23 h9 h1 t h3
  have h11 : ¬ p true 3 6 := fun t => c7633 h t h10 h9 h7 _x23 _x26 h4 _x25 h2 _x28 h3
  have h12 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h11)
  have h13 : ¬ p false 3 4 := fun t => c732 h h6 _x5 h5 h0 t h12
  have h14 : p true 3 4 := Classical.byContradiction (fun t => c16 h h13 t)
  have h15 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h10)
  have h16 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h7)
  have h17 : ¬ p true 5 6 := fun t => c7632 h t _x26 _x25 _x5 _x3 _x28 _x29 _x9 _x17
  have h18 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h17)
  have h19 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h20 : ¬ p false 0 1 := fun t => c406 h h6 t h15 h5 h0 h19
  have h21 : ¬ p false 1 2 := fun t => c490 h h6 _x5 h15 t h0 h19
  have h22 : p false 1 6 := Classical.byContradiction (fun t => c1231 h h20 h21 _x9 t _x3 h8 h13 _x17)
  have h23 : ¬ p false 0 4 := fun t => c5827 h t h6 h5 h0 h22 _x25 h14 _x29 _x23 h1
  have h24 : ¬ p false 0 2 := fun t => c446 h h6 t h0 h16 h15 h22
  have h25 : p true 1 6 := Classical.byContradiction (fun t => c7634 h t h24 h23 _x41 h11 h10 h7 h18 _x26 h4 _x28 h6 _x29 _x9 h1)
  have h26 : ¬ p true 2 6 := fun t => c241 h _x25 h2 h9 t h25 h3
  have h27 : ¬ p true 0 6 := fun t => c261 h t _x25 h14 h9 _x28 h25
  exact c1903 h _x26 h10 h4 h7 h27 h26 h11 _x41
theorem c7636 (_x23 : p true 0 2) (_x26 : ¬ p true 0 5) (_x25 : p true 0 4) (_x5 : p false 0 5) (_x3 : ¬ p false 0 3) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h3 : ¬ p true 2 5 := fun t => c129 h _x25 h1 h0 t _x28 h2
  have h4 : ¬ p false 2 3 := fun t => c5792 h t _x29 h0 _x23
  have h5 : ¬ p true 4 5 := fun t => c77 h h1 _x23 _x28 h2 t h0
  have h6 : p true 2 3 := Classical.byContradiction (fun t => c12 h h4 t)
  have h7 : ¬ p true 1 5 := fun t => c89 h _x25 _x23 h6 h0 t h2
  have h8 : p true 4 6 := Classical.byContradiction (fun t => c7635 h t _x23 _x26 _x25 _x5 _x3 _x28 _x29 _x9 _x17)
  have h9 : p true 2 6 := Classical.byContradiction (fun t => c7409 h h8 h7 h6 _x23 _x26 _x25 t h3 h5 _x28 _x29 h2)
  exact c229 h _x25 h1 _x29 _x28 h9 h8
theorem c7637 (_x36 : p true 2 6) (_x32 : p true 1 6) (_x19 : p false 4 5) (_x25 : p true 0 4) (_x5 : p false 0 5) (_x24 : p true 0 3) (_x28 : p true 1 2) (_x13 : p false 2 4) (_x6 : p false 0 6) (_x30 : p true 1 4) : False := by
  have h0 : ¬ p true 3 6 := fun t => c249 h _x25 _x24 t _x36 _x28 _x30
  have h1 : ¬ p true 2 3 := fun t => c241 h _x25 _x24 t _x36 _x32 _x30
  have h2 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h0)
  have h3 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h1)
  exact c738 h _x6 _x5 _x19 _x13 h3 h2
theorem c7638 (_x12 : p false 2 3) (_x7 : ¬ p false 1 2) (_x20 : p false 4 6) (_x1 : ¬ p false 0 1) (_x15 : p false 2 6) (_x11 : ¬ p false 1 6) (_x19 : p false 4 5) (_x2 : p false 0 2) (_x5 : p false 0 5) (_x3 : ¬ p false 0 3) (_x6 : p false 0 6) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : ¬ p false 3 6 := fun t => c630 h _x5 _x2 _x12 t _x20 _x19
  have h1 : ¬ p false 3 4 := fun t => c740 h _x6 _x5 _x19 t _x12 _x15
  exact c1228 h _x1 _x7 _x9 _x11 _x3 h1 _x17 h0
theorem c7639 (_x31 : ¬ p true 1 5) (_x40 : ¬ p true 4 5) (_x26 : ¬ p true 0 5) (_x25 : p true 0 4) (_x5 : p false 0 5) (_x3 : ¬ p false 0 3) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h1 : ¬ p true 0 2 := fun t => c7636 h t _x26 _x25 _x5 _x3 _x28 _x29 _x9 _x17
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h1)
  have h3 : ¬ p true 5 6 := fun t => c7632 h t _x26 _x25 _x5 _x3 _x28 _x29 _x9 _x17
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h5 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h7 : ¬ p true 2 5 := fun t => c129 h _x25 h5 h4 t _x28 h6
  have h8 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h7)
  have h9 : ¬ p true 2 4 := fun t => c7627 h t _x28 _x29 _x9 _x17
  have h10 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h11 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h12 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h13 : ¬ p false 1 6 := fun t => c446 h h11 h2 h10 h0 h12 t
  have h14 : p true 1 6 := Classical.byContradiction (fun t => c11 h h13 t)
  have h15 : ¬ p true 2 6 := fun t => c7637 h t h14 h0 _x25 _x5 h5 _x28 h10 h11 h6
  have h16 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h15)
  have h17 : p true 2 3 := Classical.byContradiction (fun t => c1544 h h1 t h9 h15 _x26 _x31 _x40 h3)
  have h18 : ¬ p false 0 1 := fun t => c410 h h11 t h12 h0 h10 h16
  have h19 : ¬ p true 4 6 := fun t => c237 h _x25 h5 h17 _x28 h14 t
  have h20 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h19)
  have h21 : ¬ p false 1 2 := fun t => c490 h h11 _x5 h12 t h10 h20
  have h22 : ¬ p false 2 3 := fun t => c7638 h t h21 h20 h18 h16 h13 h0 h2 _x5 _x3 h11 _x9 _x17
  have h23 : p false 3 4 := Classical.byContradiction (fun t => c1231 h h18 h21 _x9 h13 _x3 h22 t _x17)
  have h24 : p false 3 6 := Classical.byContradiction (fun t => c1229 h h18 h21 _x9 h13 _x3 h22 _x17 t)
  exact c650 h h11 h2 h8 h0 h23 h24
theorem c7640 (_x10 : p false 1 5) (_x16 : ¬ p false 3 4) (_x20 : p false 4 6) (_x11 : ¬ p false 1 6) (_x12 : ¬ p false 2 3) (_x15 : p false 2 6) (_x19 : p false 4 5) (_x5 : p false 0 5) (_x3 : ¬ p false 0 3) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h2 : ¬ p false 0 1 := fun t => c410 h h1 t _x10 _x19 h0 _x15
  have h3 : ¬ p false 1 2 := fun t => c490 h h1 _x5 _x10 t h0 _x20
  exact c1231 h h2 h3 _x9 _x11 _x3 _x12 _x16 _x17
theorem c7641 (_x16 : ¬ p false 3 4) (_x20 : p false 4 6) (_x11 : ¬ p false 1 6) (_x12 : ¬ p false 2 3) (_x15 : p false 2 6) (_x19 : p false 4 5) (_x21 : p false 5 6) (_x5 : p false 0 5) (_x3 : ¬ p false 0 3) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h2 : ¬ p false 1 5 := fun t => c7640 h t _x16 _x20 _x11 _x12 _x15 _x19 _x5 _x3 _x29 _x9 _x17
  have h3 : p false 1 2 := Classical.byContradiction (fun t => c1216 h t _x9 h2 _x11 _x3 _x12 _x16 _x17)
  have h4 : p false 0 1 := Classical.byContradiction (fun t => c1221 h t _x9 h2 _x11 _x3 _x12 _x16 _x17)
  exact c382 h h1 h4 h3 h0 _x19 _x21
theorem c7642 (_x10 : ¬ p false 1 5) (_x18 : ¬ p false 3 6) (_x20 : p false 4 6) (_x11 : ¬ p false 1 6) (_x12 : ¬ p false 2 3) (_x15 : p false 2 6) (_x19 : p false 4 5) (_x5 : p false 0 5) (_x3 : ¬ p false 0 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c1219 h t _x9 _x10 _x11 _x3 _x12 _x17 _x18)
  have h1 : p false 1 2 := Classical.byContradiction (fun t => c1214 h t _x9 _x10 _x11 _x3 _x12 _x17 _x18)
  exact c390 h _x5 h0 h1 _x15 _x20 _x19
theorem c7643 (_x11 : ¬ p false 1 6) (_x12 : ¬ p false 2 3) (_x15 : p false 2 6) (_x31 : p true 1 5) (_x19 : p false 4 5) (_x2 : p false 0 2) (_x21 : p false 5 6) (_x14 : p false 2 5) (_x25 : p true 0 4) (_x5 : p false 0 5) (_x3 : ¬ p false 0 3) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h4 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h5 : ¬ p true 4 6 := fun t => c573 h _x25 h0 h3 _x31 h4 t
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h5)
  have h7 : p false 3 4 := Classical.byContradiction (fun t => c7641 h t h6 _x11 _x12 _x15 _x19 _x21 _x5 _x3 _x29 _x9 _x17)
  have h8 : ¬ p false 3 6 := fun t => c650 h h2 _x2 _x14 _x19 h7 t
  have h9 : p false 1 5 := Classical.byContradiction (fun t => c7642 h t h8 h6 _x11 _x12 _x15 _x19 _x5 _x3 _x9 _x17)
  have h10 : ¬ p false 0 1 := fun t => c410 h h2 t h9 _x19 h1 _x15
  have h11 : ¬ p false 1 2 := fun t => c490 h h2 _x5 h9 t h1 h6
  exact c1229 h h10 h11 _x9 _x11 _x3 _x12 _x17 h8
theorem c7644 (_x12 : ¬ p false 2 3) (_x15 : p false 2 6) (_x31 : p true 1 5) (_x19 : p false 4 5) (_x2 : p false 0 2) (_x21 : p false 5 6) (_x14 : p false 2 5) (_x25 : p true 0 4) (_x5 : p false 0 5) (_x3 : ¬ p false 0 3) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h2 : p false 1 6 := Classical.byContradiction (fun t => c7643 h t _x12 _x15 _x31 _x19 _x2 _x21 _x14 _x25 _x5 _x3 _x29 _x9 _x17)
  have h3 : ¬ p false 1 2 := fun t => c500 h h1 _x5 _x19 h0 t h2
  have h4 : ¬ p false 1 5 := fun t => c446 h h1 _x2 h0 _x19 t h2
  have h5 : ¬ p false 0 1 := fun t => c428 h _x2 t h2 _x21 _x19 h0
  have h6 : p false 3 6 := Classical.byContradiction (fun t => c1234 h h5 h3 _x9 h4 _x3 _x12 _x17 t)
  have h7 : p false 3 4 := Classical.byContradiction (fun t => c1236 h h5 h3 _x9 h4 _x3 _x12 t _x17)
  exact c732 h h1 _x5 _x14 h0 h7 h6
theorem c7645 (_x11 : p false 1 6) (_x18 : ¬ p false 3 6) (_x16 : ¬ p false 3 4) (_x19 : p false 4 5) (_x2 : p false 0 2) (_x21 : p false 5 6) (_x5 : p false 0 5) (_x3 : ¬ p false 0 3) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h2 : ¬ p false 1 2 := fun t => c500 h h1 _x5 _x19 h0 t _x11
  have h3 : ¬ p false 1 5 := fun t => c446 h h1 _x2 h0 _x19 t _x11
  have h4 : ¬ p false 0 1 := fun t => c428 h _x2 t _x11 _x21 _x19 h0
  exact c1233 h h4 h2 _x9 h3 _x3 _x16 _x17 _x18
theorem c7646 (_x15 : p false 2 6) (_x31 : p true 1 5) (_x19 : p false 4 5) (_x2 : p false 0 2) (_x21 : p false 5 6) (_x14 : p false 2 5) (_x25 : p true 0 4) (_x5 : p false 0 5) (_x3 : ¬ p false 0 3) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h4 : p false 2 3 := Classical.byContradiction (fun t => c7644 h t _x15 _x31 _x19 _x2 _x21 _x14 _x25 _x5 _x3 _x29 _x9 _x17)
  have h5 : ¬ p false 3 4 := fun t => c740 h h2 _x5 _x19 t h4 _x15
  have h6 : ¬ p false 3 6 := fun t => c738 h h2 _x5 _x19 h1 h4 t
  have h7 : ¬ p false 1 6 := fun t => c7645 h t h6 h5 _x19 _x2 _x21 _x5 _x3 _x29 _x9 _x17
  have h8 : p true 1 6 := Classical.byContradiction (fun t => c11 h h7 t)
  have h9 : p false 1 2 := Classical.byContradiction (fun t => c5089 h _x9 h7 h5 _x15 h6 _x17 h2 _x3 h1 _x19 t)
  have h10 : ¬ p true 4 6 := fun t => c573 h _x25 h0 h3 _x31 h8 t
  have h11 : ¬ p false 0 1 := fun t => c382 h h2 t h9 h1 _x19 _x21
  have h12 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h10)
  have h13 : p false 1 5 := Classical.byContradiction (fun t => c1218 h h11 _x9 t h7 _x3 h5 _x17 h6)
  exact c434 h h2 _x2 h9 h13 _x19 h12
theorem c7647 (_x40 : ¬ p true 4 5) (_x26 : ¬ p true 0 5) (_x25 : p true 0 4) (_x5 : p false 0 5) (_x3 : ¬ p false 0 3) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : ¬ p true 0 2 := fun t => c7636 h t _x26 _x25 _x5 _x3 _x28 _x29 _x9 _x17
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h0)
  have h2 : ¬ p true 5 6 := fun t => c7632 h t _x26 _x25 _x5 _x3 _x28 _x29 _x9 _x17
  have h3 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h2)
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h5 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h7 : ¬ p true 2 5 := fun t => c129 h _x25 h5 h4 t _x28 h6
  have h8 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h7)
  have h9 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h10 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h11 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h12 : p true 1 5 := Classical.byContradiction (fun t => c7639 h t _x40 _x26 _x25 _x5 _x3 _x28 _x29 _x9 _x17)
  have h13 : ¬ p false 2 6 := fun t => c7646 h t h12 h11 h1 h3 h8 _x25 _x5 _x3 _x29 _x9 _x17
  have h14 : p true 2 6 := Classical.byContradiction (fun t => c15 h h13 t)
  have h15 : ¬ p true 3 6 := fun t => c249 h _x25 h5 t h14 _x28 h6
  have h16 : ¬ p true 4 6 := fun t => c229 h _x25 h5 _x29 _x28 h14 t
  have h17 : ¬ p true 1 6 := fun t => c7637 h h14 t h11 _x25 _x5 h5 _x28 h9 h10 h6
  have h18 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h15)
  have h19 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h16)
  have h20 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h17)
  have h21 : ¬ p false 3 4 := fun t => c732 h h10 _x5 h8 h9 t h18
  have h22 : ¬ p false 0 1 := fun t => c424 h h1 t h20 h19 h11 h8
  have h23 : ¬ p false 1 5 := fun t => c446 h h10 h1 h9 h11 t h20
  exact c7617 h _x5 h22 h23 h20 h21 _x3 h11 h18 _x29 _x9 _x17
theorem c7648 (_x11 : p false 1 6) (_x19 : p false 4 5) (_x26 : ¬ p true 0 5) (_x25 : p true 0 4) (_x5 : p false 0 5) (_x3 : ¬ p false 0 3) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c7647 h t _x26 _x25 _x5 _x3 _x28 _x29 _x9 _x17)
  have h1 : ¬ p true 0 2 := fun t => c7636 h t _x26 _x25 _x5 _x3 _x28 _x29 _x9 _x17
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h1)
  have h3 : ¬ p true 5 6 := fun t => c7632 h t _x26 _x25 _x5 _x3 _x28 _x29 _x9 _x17
  have h4 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h3)
  have h5 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h6 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h8 : ¬ p false 1 5 := fun t => c446 h h7 h2 h6 _x19 t _x11
  have h9 : p true 1 5 := Classical.byContradiction (fun t => c10 h h8 t)
  have h10 : ¬ p true 2 3 := fun t => c117 h _x25 h5 t _x28 h9 h0
  have h11 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h10)
  have h12 : ¬ p false 3 4 := fun t => c622 h h7 h2 h11 t _x19 h4
  have h13 : ¬ p false 3 6 := fun t => c738 h h7 _x5 _x19 h6 h11 t
  exact c7645 h _x11 h13 h12 _x19 h2 h4 _x5 _x3 _x29 _x9 _x17
theorem c7649 (_x19 : p false 4 5) (_x26 : ¬ p true 0 5) (_x25 : p true 0 4) (_x5 : p false 0 5) (_x3 : ¬ p false 0 3) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c7647 h t _x26 _x25 _x5 _x3 _x28 _x29 _x9 _x17)
  have h1 : ¬ p true 0 2 := fun t => c7636 h t _x26 _x25 _x5 _x3 _x28 _x29 _x9 _x17
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h1)
  have h3 : ¬ p true 5 6 := fun t => c7632 h t _x26 _x25 _x5 _x3 _x28 _x29 _x9 _x17
  have h4 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h3)
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h6 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h8 : ¬ p true 2 5 := fun t => c129 h _x25 h6 h5 t _x28 h7
  have h9 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h8)
  have h10 : ¬ p true 2 4 := fun t => c7627 h t _x28 _x29 _x9 _x17
  have h11 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h12 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h13 : ¬ p false 1 6 := fun t => c7648 h t _x19 _x26 _x25 _x5 _x3 _x28 _x29 _x9 _x17
  have h14 : p true 1 6 := Classical.byContradiction (fun t => c11 h h13 t)
  have h15 : ¬ p true 0 6 := fun t => c575 h t h6 h5 h0 h7 h14
  have h16 : ¬ p true 2 6 := fun t => c7637 h t h14 _x19 _x25 _x5 h6 _x28 h11 h12 h7
  have h17 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h16)
  have h18 : ¬ p true 1 5 := fun t => c7646 h h17 t _x19 h2 h4 h9 _x25 _x5 _x3 _x29 _x9 _x17
  have h19 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h18)
  have h20 : ¬ p false 0 1 := fun t => c410 h h12 t h19 _x19 h11 h17
  have h21 : p true 0 1 := Classical.byContradiction (fun t => c1 h h20 t)
  have h22 : ¬ p true 2 3 := fun t => c25 h _x25 h21 _x28 t h5 h0
  have h23 : ¬ p true 4 6 := fun t => c545 h h6 h21 h14 t h0 h5
  have h24 : ¬ p true 3 6 := fun t => c541 h _x25 h21 h14 t h5 h0
  exact c1593 h h1 h22 h10 h8 h15 h24 h23 h3
theorem c7650 (_x22 : p true 0 1) (_x33 : ¬ p true 2 3) (_x27 : ¬ p true 0 6) (_x32 : p true 1 6) (_x40 : p true 4 5) (_x23 : ¬ p true 0 2) (_x42 : ¬ p true 5 6) (_x35 : ¬ p true 2 5) (_x25 : p true 0 4) (_x24 : p true 0 3) (_x34 : ¬ p true 2 4) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 4 6 := fun t => c545 h _x24 _x22 _x32 t _x40 _x38
  have h1 : ¬ p true 3 6 := fun t => c541 h _x25 _x22 _x32 t _x38 _x40
  exact c1593 h _x23 _x33 _x34 _x35 _x27 h1 h0 _x42
theorem c7651 (_x33 : ¬ p true 2 3) (_x10 : p false 1 5) (_x32 : p true 1 6) (_x19 : ¬ p false 4 5) (_x40 : p true 4 5) (_x23 : ¬ p true 0 2) (_x42 : ¬ p true 5 6) (_x25 : p true 0 4) (_x3 : ¬ p false 0 3) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h2 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h3 : ¬ p true 0 6 := fun t => c575 h t h2 h0 _x40 h1 _x32
  have h4 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h5 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h6 : ¬ p true 2 5 := fun t => c129 h _x25 h2 h0 t _x28 h1
  have h7 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h6)
  have h8 : ¬ p true 2 4 := fun t => c7627 h t _x28 _x29 _x9 _x17
  have h9 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h10 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h11 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h12 : ¬ p false 1 3 := fun t => c322 h h10 h4 h11 t _x10 h5
  have h13 : ¬ p true 0 1 := fun t => c7650 h t _x33 h3 _x32 _x40 _x23 _x42 h6 _x25 h2 h8 h0
  have h14 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h13)
  have h15 : ¬ p false 4 6 := fun t => c406 h h10 h14 _x10 h7 h9 t
  have h16 : ¬ p false 3 6 := fun t => c286 h h10 h14 _x10 h7 h11 t
  have h17 : p true 4 6 := Classical.byContradiction (fun t => c20 h h15 t)
  have h18 : p false 0 4 := Classical.byContradiction (fun t => c1624 h _x3 h12 _x17 h16 t _x9 _x19 h15)
  have h19 : ¬ p true 2 6 := fun t => c785 h _x29 _x28 t h17 _x40 h0
  have h20 : ¬ p false 2 6 := fun t => c414 h h18 h14 _x10 h5 t h9
  exact c15 h h20 h19
theorem c7652 (_x10 : p false 1 5) (_x32 : p true 1 6) (_x19 : ¬ p false 4 5) (_x40 : p true 4 5) (_x23 : ¬ p true 0 2) (_x42 : ¬ p true 5 6) (_x25 : p true 0 4) (_x3 : ¬ p false 0 3) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h3 : ¬ p true 2 5 := fun t => c129 h _x25 h1 h0 t _x28 h2
  have h4 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h3)
  have h5 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h7 : p true 2 3 := Classical.byContradiction (fun t => c7651 h t _x10 _x32 _x19 _x40 _x23 _x42 _x25 _x3 _x28 _x29 _x9 _x17)
  have h8 : ¬ p true 0 1 := fun t => c25 h _x25 t _x28 h7 h0 _x40
  have h9 : ¬ p true 4 6 := fun t => c747 h _x32 _x28 h7 h0 _x40 t
  have h10 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h8)
  have h11 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h9)
  exact c406 h h6 h10 _x10 h4 h5 h11
theorem c7653 (_x32 : p true 1 6) (_x19 : ¬ p false 4 5) (_x40 : p true 4 5) (_x23 : ¬ p true 0 2) (_x42 : ¬ p true 5 6) (_x25 : p true 0 4) (_x3 : ¬ p false 0 3) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h3 : ¬ p true 2 5 := fun t => c129 h _x25 h1 h0 t _x28 h2
  have h4 : ¬ p true 2 4 := fun t => c7627 h t _x28 _x29 _x9 _x17
  have h5 : ¬ p true 0 6 := fun t => c575 h t h1 h0 _x40 h2 _x32
  have h6 : ¬ p false 1 5 := fun t => c7652 h t _x32 _x19 _x40 _x23 _x42 _x25 _x3 _x28 _x29 _x9 _x17
  have h7 : p true 1 5 := Classical.byContradiction (fun t => c10 h h6 t)
  have h8 : ¬ p true 2 3 := fun t => c117 h _x25 h1 t _x28 h7 _x40
  have h9 : ¬ p true 4 6 := fun t => c573 h _x25 h1 h0 h7 _x32 t
  have h10 : ¬ p true 3 6 := fun t => c581 h _x25 h1 t _x32 h7 _x40
  exact c1593 h _x23 h8 h4 h3 h5 h10 h9 _x42
theorem c7654 (_x41 : ¬ p true 4 6) (_x33 : ¬ p true 2 3) (_x32 : ¬ p true 1 6) (_x40 : p true 4 5) (_x23 : ¬ p true 0 2) (_x42 : ¬ p true 5 6) (_x35 : ¬ p true 2 5) (_x5 : p false 0 5) (_x34 : ¬ p true 2 4) (_x13 : p false 2 4) (_x30 : p true 1 4) (_x38 : p true 3 5) : False := by
  have h0 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c1594 h _x23 _x33 _x34 _x35 t _x32 _x41 _x42)
  have h4 : p true 3 6 := Classical.byContradiction (fun t => c1592 h _x23 _x33 _x34 _x35 _x32 t _x41 _x42)
  have h5 : ¬ p false 0 1 := fun t => c422 h _x5 t h0 h2 _x13 h1
  have h6 : ¬ p true 0 1 := fun t => c519 h h3 t _x30 _x40 _x38 h4
  exact c1 h h5 h6
theorem c7655 (_x27 : p true 0 6) (_x36 : ¬ p true 2 6) (_x41 : p true 4 6) (_x33 : ¬ p true 2 3) (_x11 : p false 1 6) (_x40 : p true 4 5) (_x35 : ¬ p true 2 5) (_x5 : p false 0 5) (_x24 : p true 0 3) (_x34 : ¬ p true 2 4) (_x29 : p true 1 3) (_x30 : p true 1 4) (_x38 : p true 3 5) : False := by
  have h0 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h1 : ¬ p true 1 5 := fun t => c571 h _x27 _x24 _x38 t _x30 _x41
  have h2 : ¬ p true 0 1 := fun t => c507 h _x27 t _x29 _x38 _x40 _x41
  exact c5460 h _x5 _x11 h1 _x33 _x34 _x27 _x35 _x36 _x40 h2 _x24 h0 _x29 _x38
theorem c7656 (_x1 : p false 0 1) (_x8 : ¬ p false 1 3) (_x32 : ¬ p true 1 6) (_x19 : ¬ p false 4 5) (_x2 : p false 0 2) (_x21 : p false 5 6) (_x35 : ¬ p true 2 5) (_x5 : p false 0 5) (_x3 : ¬ p false 0 3) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h3 : ¬ p false 4 6 := fun t => c422 h _x5 _x1 h0 t h2 h1
  have h4 : ¬ p false 0 4 := fun t => c426 h t _x1 h0 _x21 h1 h2
  exact c6926 h _x17 _x5 _x2 _x3 _x8 _x29 h3 _x19 _x9 _x35 _x32 h4
theorem c7657 (_x33 : ¬ p true 2 3) (_x26 : ¬ p true 0 5) (_x25 : p true 0 4) (_x5 : p false 0 5) (_x3 : ¬ p false 0 3) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : ¬ p true 5 6 := fun t => c7632 h t _x26 _x25 _x5 _x3 _x28 _x29 _x9 _x17
  have h1 : ¬ p true 0 2 := fun t => c7636 h t _x26 _x25 _x5 _x3 _x28 _x29 _x9 _x17
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c7647 h t _x26 _x25 _x5 _x3 _x28 _x29 _x9 _x17)
  have h3 : ¬ p false 4 5 := fun t => c7649 h t _x26 _x25 _x5 _x3 _x28 _x29 _x9 _x17
  have h4 : ¬ p true 1 6 := fun t => c7653 h t h3 h2 h1 h0 _x25 _x3 _x28 _x29 _x9 _x17
  have h5 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h4)
  have h6 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h1)
  have h7 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h0)
  have h8 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h9 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h10 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h11 : ¬ p true 2 5 := fun t => c129 h _x25 h9 h8 t _x28 h10
  have h12 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h11)
  have h13 : ¬ p true 2 4 := fun t => c7627 h t _x28 _x29 _x9 _x17
  have h14 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h15 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h16 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h17 : ¬ p false 1 3 := fun t => c324 h _x5 h6 h16 t h5 h7
  have h18 : p true 4 6 := Classical.byContradiction (fun t => c7654 h t _x33 h4 h2 h1 h0 h11 _x5 h13 h14 h10 h8)
  have h19 : ¬ p true 2 6 := fun t => c785 h _x29 _x28 t h18 h2 h8
  have h20 : ¬ p true 0 6 := fun t => c7655 h t h19 h18 _x33 h5 h2 h11 _x5 h9 h13 _x29 h10 h8
  have h21 : p true 3 6 := Classical.byContradiction (fun t => c1595 h h1 _x33 h13 h11 h20 h4 t h0)
  have h22 : ¬ p false 0 1 := fun t => c7656 h t h17 h4 h3 h6 h7 h11 _x5 _x3 _x29 _x9 _x17
  have h23 : p true 0 1 := Classical.byContradiction (fun t => c1 h h22 t)
  have h24 : ¬ p true 1 5 := fun t => c529 h _x25 h23 t h8 h21 h18
  have h25 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h24)
  have h26 : ¬ p false 4 6 := fun t => c448 h _x5 h6 h14 t h5 h25
  have h27 : ¬ p false 0 4 := fun t => c478 h h15 t h14 h12 h25 h5
  exact c6926 h _x17 _x5 h6 _x3 h17 _x29 h26 h3 _x9 h11 h4 h27
theorem c7658 (_x26 : ¬ p true 0 5) (_x25 : p true 0 4) (_x5 : p false 0 5) (_x3 : ¬ p false 0 3) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h3 : ¬ p true 2 5 := fun t => c129 h _x25 h1 h0 t _x28 h2
  have h4 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h3)
  have h5 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h7 : ¬ p true 5 6 := fun t => c7632 h t _x26 _x25 _x5 _x3 _x28 _x29 _x9 _x17
  have h8 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h7)
  have h9 : ¬ p true 0 2 := fun t => c7636 h t _x26 _x25 _x5 _x3 _x28 _x29 _x9 _x17
  have h10 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h9)
  have h11 : p true 4 5 := Classical.byContradiction (fun t => c7647 h t _x26 _x25 _x5 _x3 _x28 _x29 _x9 _x17)
  have h12 : ¬ p false 4 5 := fun t => c7649 h t _x26 _x25 _x5 _x3 _x28 _x29 _x9 _x17
  have h13 : ¬ p true 1 6 := fun t => c7653 h t h12 h11 h9 h7 _x25 _x3 _x28 _x29 _x9 _x17
  have h14 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h13)
  have h15 : p true 2 3 := Classical.byContradiction (fun t => c7657 h t _x26 _x25 _x5 _x3 _x28 _x29 _x9 _x17)
  have h16 : ¬ p true 0 1 := fun t => c25 h _x25 t _x28 h15 h0 h11
  have h17 : ¬ p true 1 5 := fun t => c117 h _x25 h1 h15 _x28 t h11
  have h18 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h16)
  have h19 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h17)
  have h20 : ¬ p false 4 6 := fun t => c422 h _x5 h18 h14 t h5 h4
  have h21 : ¬ p false 0 4 := fun t => c426 h t h18 h14 h8 h4 h5
  have h22 : p false 1 3 := Classical.byContradiction (fun t => c7656 h h18 t h13 h12 h10 h8 h3 _x5 _x3 _x29 _x9 _x17)
  have h23 : ¬ p false 2 3 := fun t => c274 h h6 h18 h22 t h4 h8
  have h24 : ¬ p false 3 6 := fun t => c330 h h6 h10 h4 h19 h22 t
  exact c1619 h _x3 h23 _x17 h24 h21 _x9 h12 h20
theorem c7659 (_x32 : ¬ p true 1 6) (_x8 : ¬ p false 1 3) (_x40 : p true 4 5) (_x25 : p true 0 4) (_x5 : p false 0 5) (_x3 : ¬ p false 0 3) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h2 : p true 0 5 := Classical.byContradiction (fun t => c7658 h t _x25 _x5 _x3 _x28 _x29 _x9 _x17)
  have h3 : ¬ p true 2 3 := fun t => c131 h h2 _x25 h1 _x28 t h0
  have h4 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h3)
  have h5 : ¬ p true 0 2 := fun t => c5792 h h4 _x29 h0 t
  have h6 : ¬ p true 5 6 := fun t => c7631 h h5 t _x25 _x5 _x3 _x28 _x29 _x9 _x17
  have h7 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h6)
  have h8 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h5)
  have h9 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h10 : ¬ p true 2 5 := fun t => c129 h _x25 h9 h0 t _x28 h1
  have h11 : ¬ p true 2 4 := fun t => c7627 h t _x28 _x29 _x9 _x17
  have h12 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h13 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h14 : p true 4 6 := Classical.byContradiction (fun t => c7654 h t h3 _x32 _x40 h5 h6 h10 _x5 h11 h12 h1 h0)
  have h15 : ¬ p true 2 6 := fun t => c785 h _x29 _x28 t h14 _x40 h0
  have h16 : ¬ p true 0 6 := fun t => c615 h t h2 h0 _x29 h1 h14
  have h17 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h15)
  have h18 : p true 3 6 := Classical.byContradiction (fun t => c1595 h h5 h3 h11 h10 h16 _x32 t h6)
  have h19 : ¬ p true 0 1 := fun t => c511 h h2 t _x29 h18 h14 _x40
  have h20 : ¬ p true 1 5 := fun t => c583 h h2 h9 h18 h14 h1 t
  have h21 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h19)
  have h22 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h20)
  have h23 : ¬ p false 4 5 := fun t => c410 h h13 h21 h22 t h12 h17
  exact c7656 h h21 _x8 _x32 h23 h8 h7 h10 _x5 _x3 _x29 _x9 _x17
theorem c7660 (_x32 : p true 1 6) (_x40 : p true 4 5) (_x42 : ¬ p true 5 6) (_x33 : ¬ p true 2 3) (_x26 : p true 0 5) (_x35 : ¬ p true 2 5) (_x25 : p true 0 4) (_x24 : p true 0 3) (_x34 : ¬ p true 2 4) (_x29 : p true 1 3) (_x30 : p true 1 4) (_x38 : p true 3 5) : False := by
  have h0 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h1 : ¬ p true 0 2 := fun t => c5792 h h0 _x29 _x38 t
  have h2 : ¬ p true 0 6 := fun t => c575 h t _x24 _x38 _x40 _x30 _x32
  have h3 : ¬ p true 3 6 := fun t => c593 h _x26 _x25 _x30 _x32 t _x38
  have h4 : ¬ p true 4 6 := fun t => c559 h _x26 _x24 _x29 _x32 t _x40
  exact c1593 h h1 _x33 _x34 _x35 h2 h3 h4 _x42
theorem c7661 (_x40 : p true 4 5) (_x25 : p true 0 4) (_x5 : p false 0 5) (_x3 : ¬ p false 0 3) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h2 : p true 0 5 := Classical.byContradiction (fun t => c7658 h t _x25 _x5 _x3 _x28 _x29 _x9 _x17)
  have h3 : ¬ p true 2 3 := fun t => c131 h h2 _x25 h1 _x28 t h0
  have h4 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h3)
  have h5 : ¬ p true 0 2 := fun t => c5792 h h4 _x29 h0 t
  have h6 : ¬ p true 5 6 := fun t => c7631 h h5 t _x25 _x5 _x3 _x28 _x29 _x9 _x17
  have h7 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h6)
  have h8 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h5)
  have h9 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h10 : ¬ p true 2 5 := fun t => c129 h _x25 h9 h0 t _x28 h1
  have h11 : ¬ p true 2 4 := fun t => c7627 h t _x28 _x29 _x9 _x17
  have h12 : ¬ p true 1 6 := fun t => c7660 h t _x40 h6 h3 h2 h10 _x25 h9 h11 _x29 h1 h0
  have h13 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h12)
  have h14 : p false 1 3 := Classical.byContradiction (fun t => c7659 h h12 t _x40 _x25 _x5 _x3 _x28 _x29 _x9 _x17)
  exact c324 h _x5 h8 h4 h14 h13 h7
theorem c7662 (_x25 : p true 0 4) (_x5 : p false 0 5) (_x3 : ¬ p false 0 3) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h4 : p true 0 5 := Classical.byContradiction (fun t => c7658 h t _x25 _x5 _x3 _x28 _x29 _x9 _x17)
  have h5 : ¬ p true 2 3 := fun t => c131 h h4 _x25 h2 _x28 t h3
  have h6 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h5)
  have h7 : ¬ p true 0 2 := fun t => c5792 h h6 _x29 h3 t
  have h8 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h7)
  have h9 : ¬ p true 5 6 := fun t => c7631 h h7 t _x25 _x5 _x3 _x28 _x29 _x9 _x17
  have h10 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h9)
  have h11 : ¬ p true 4 5 := fun t => c7661 h t _x25 _x5 _x3 _x28 _x29 _x9 _x17
  have h12 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h11)
  have h13 : ¬ p false 3 4 := fun t => c622 h h1 h8 h6 t h12 h10
  have h14 : ¬ p false 3 6 := fun t => c738 h h1 _x5 h12 h0 h6 t
  have h15 : p true 3 6 := Classical.byContradiction (fun t => c18 h h14 t)
  have h16 : ¬ p false 1 6 := fun t => c7645 h t h14 h13 h12 h8 h10 _x5 _x3 _x29 _x9 _x17
  have h17 : ¬ p true 1 6 := fun t => c593 h h4 _x25 h2 t h15 h3
  exact c11 h h16 h17
theorem c7663 (_x12 : p false 2 3) (_x21 : p false 5 6) (_x11 : p false 1 6) (_x19 : p false 4 5) (_x4 : p false 0 4) (_x5 : p false 0 5) (_x3 : ¬ p false 0 3) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : ¬ p true 0 2 := fun t => c5792 h _x12 _x29 h2 t
  have h4 : ¬ p false 3 6 := fun t => c708 h _x5 _x4 h0 _x12 t _x21
  have h5 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h3)
  have h6 : p false 3 4 := Classical.byContradiction (fun t => c7645 h _x11 h4 t _x19 h5 _x21 _x5 _x3 _x29 _x9 _x17)
  exact c622 h h1 h5 _x12 h6 _x19 _x21
theorem c7664 (_x2 : p false 0 2) (_x12 : ¬ p false 2 3) (_x21 : p false 5 6) (_x11 : p false 1 6) (_x19 : p false 4 5) (_x5 : p false 0 5) (_x3 : ¬ p false 0 3) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h2 : ¬ p false 1 2 := fun t => c500 h h0 _x5 _x19 h1 t _x11
  have h3 : ¬ p false 1 5 := fun t => c446 h h0 _x2 h1 _x19 t _x11
  have h4 : ¬ p false 0 1 := fun t => c428 h _x2 t _x11 _x21 _x19 h1
  have h5 : p false 3 4 := Classical.byContradiction (fun t => c1236 h h4 h2 _x9 h3 _x3 _x12 t _x17)
  have h6 : p false 3 6 := Classical.byContradiction (fun t => c1234 h h4 h2 _x9 h3 _x3 _x12 _x17 t)
  exact c636 h _x5 _x2 h1 h5 h6 _x21
theorem c7665 (_x31 : p true 1 5) (_x23 : p true 0 2) (_x42 : ¬ p true 5 6) (_x32 : ¬ p true 1 6) (_x26 : p true 0 5) (_x40 : ¬ p true 4 5) (_x25 : ¬ p true 0 4) (_x24 : p true 0 3) (_x34 : ¬ p true 2 4) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x30 : p true 1 4) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 3 4 := fun t => c75 h _x26 _x23 _x28 _x30 t _x38
  have h1 : ¬ p true 3 6 := fun t => c5087 h _x26 t _x24 _x34 _x25 _x42 _x40 _x31 _x30 _x28 _x23 _x38
  have h2 : ¬ p true 2 6 := fun t => c5083 h t h0 _x26 h1 _x24 _x34 _x25 _x42 _x40 _x31 _x28 _x29 _x23 _x38
  exact c1842 h _x25 _x34 h0 _x40 _x32 h2 h1 _x42
theorem c7666 (_x42 : ¬ p true 5 6) (_x32 : ¬ p true 1 6) (_x26 : p true 0 5) (_x40 : ¬ p true 4 5) (_x5 : p false 0 5) (_x3 : ¬ p false 0 3) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h3 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h4 : ¬ p false 1 2 := fun t => c500 h h0 _x5 h1 h2 t h3
  have h5 : ¬ p true 0 4 := fun t => c7662 h t _x5 _x3 _x28 _x29 _x9 _x17
  have h6 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h5)
  have h7 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h8 : ¬ p true 2 4 := fun t => c7627 h t _x28 _x29 _x9 _x17
  have h9 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h10 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h11 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h12 : ¬ p false 2 3 := fun t => c7663 h t h11 h3 h1 h6 _x5 _x3 _x29 _x9 _x17
  have h13 : ¬ p false 0 2 := fun t => c7664 h t h12 h11 h3 h1 _x5 _x3 _x29 _x9 _x17
  have h14 : p true 0 2 := Classical.byContradiction (fun t => c2 h h13 t)
  have h15 : ¬ p true 3 4 := fun t => c75 h _x26 h14 _x28 h9 t h10
  have h16 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h15)
  have h17 : ¬ p false 1 3 := fun t => c596 h _x5 h6 h16 t h3 h11
  have h18 : ¬ p true 1 5 := fun t => c7665 h t h14 _x42 _x32 _x26 _x40 h5 h7 h8 _x28 _x29 h9 h10
  have h19 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h18)
  have h20 : ¬ p false 2 5 := fun t => c478 h h0 h6 h2 t h19 h3
  have h21 : ¬ p false 2 6 := fun t => c480 h _x5 h6 h2 t h3 h19
  have h22 : ¬ p false 3 6 := fun t => c600 h _x5 h6 h16 t h3 h19
  exact c1424 h h13 h4 h20 h21 _x3 h17 _x17 h22
theorem c7667 (_x23 : p true 0 2) (_x36 : ¬ p true 2 6) (_x42 : p true 5 6) (_x32 : ¬ p true 1 6) (_x26 : p true 0 5) (_x40 : ¬ p true 4 5) (_x25 : ¬ p true 0 4) (_x34 : ¬ p true 2 4) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x30 : p true 1 4) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 3 4 := fun t => c75 h _x26 _x23 _x28 _x30 t _x38
  have h1 : ¬ p true 3 6 := fun t => c313 h _x26 _x23 _x28 _x29 t _x42
  have h2 : ¬ p true 0 6 := fun t => c311 h t _x23 _x28 _x29 _x38 _x42
  exact c1846 h _x25 _x34 h0 _x40 h2 _x32 _x36 h1
theorem c7668 (_x16 : p false 3 4) (_x2 : p false 0 2) (_x10 : ¬ p false 1 5) (_x1 : ¬ p false 0 1) (_x15 : p false 2 6) (_x7 : ¬ p false 1 2) (_x19 : p false 4 5) (_x5 : p false 0 5) (_x3 : ¬ p false 0 3) (_x6 : p false 0 6) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : ¬ p false 2 3 := fun t => c740 h _x6 _x5 _x19 _x16 t _x15
  have h1 : ¬ p false 3 6 := fun t => c658 h _x5 _x2 _x15 t _x16 _x19
  exact c1234 h _x1 _x7 _x9 _x10 _x3 h0 _x17 h1
theorem c7669 (_x32 : ¬ p true 1 6) (_x26 : p true 0 5) (_x40 : ¬ p true 4 5) (_x5 : p false 0 5) (_x3 : ¬ p false 0 3) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h1 : ¬ p true 0 4 := fun t => c7662 h t _x5 _x3 _x28 _x29 _x9 _x17
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h1)
  have h3 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h4 : ¬ p true 2 4 := fun t => c7627 h t _x28 _x29 _x9 _x17
  have h5 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h8 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h9 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h10 : ¬ p false 1 2 := fun t => c500 h h6 _x5 h0 h5 t h9
  have h11 : p true 5 6 := Classical.byContradiction (fun t => c7666 h t _x32 _x26 _x40 _x5 _x3 _x28 _x29 _x9 _x17)
  have h12 : ¬ p true 2 6 := fun t => c349 h _x26 h3 _x29 _x28 t h11
  have h13 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h12)
  have h14 : ¬ p false 0 1 := fun t => c418 h _x5 t h9 h13 h5 h0
  have h15 : ¬ p false 1 5 := fun t => c480 h _x5 h2 h5 h13 h9 t
  have h16 : ¬ p true 0 2 := fun t => c7667 h t h12 h11 _x32 _x26 _x40 h1 h4 _x28 _x29 h7 h8
  have h17 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h16)
  have h18 : ¬ p false 3 4 := fun t => c7668 h t h17 h15 h14 h13 h10 h0 _x5 _x3 h6 _x9 _x17
  have h19 : ¬ p false 3 6 := fun t => c7617 h _x5 h14 h15 h9 h18 _x3 h0 t _x29 _x9 _x17
  exact c1233 h h14 h10 _x9 h15 _x3 h18 _x17 h19
theorem c7670 (_x11 : p false 1 6) (_x10 : ¬ p false 1 5) (_x15 : p false 2 6) (_x2 : p false 0 2) (_x19 : p false 4 5) (_x5 : p false 0 5) (_x3 : ¬ p false 0 3) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h2 : ¬ p false 1 2 := fun t => c500 h h1 _x5 _x19 h0 t _x11
  have h3 : ¬ p false 0 1 := fun t => c418 h _x5 t _x11 _x15 h0 _x19
  have h4 : ¬ p false 3 4 := fun t => c7668 h t _x2 _x10 h3 _x15 h2 _x19 _x5 _x3 h1 _x9 _x17
  have h5 : ¬ p false 3 6 := fun t => c7617 h _x5 h3 _x10 _x11 h4 _x3 _x19 t _x29 _x9 _x17
  exact c1233 h h3 h2 _x9 _x10 _x3 h4 _x17 h5
theorem c7671 (_x18 : ¬ p false 3 6) (_x11 : ¬ p false 1 6) (_x10 : ¬ p false 1 5) (_x15 : p false 2 6) (_x26 : p true 0 5) (_x19 : p false 4 5) (_x5 : p false 0 5) (_x3 : ¬ p false 0 3) (_x6 : p false 0 6) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h3 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h4 : ¬ p true 4 6 := fun t => c583 h _x26 h1 h3 t h2 h0
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h4)
  have h6 : p false 2 3 := Classical.byContradiction (fun t => c7642 h _x10 _x18 h5 _x11 t _x15 _x19 _x5 _x3 _x9 _x17)
  have h7 : ¬ p false 3 4 := fun t => c740 h _x6 _x5 _x19 t h6 _x15
  have h8 : p false 0 1 := Classical.byContradiction (fun t => c1218 h t _x9 _x10 _x11 _x3 h7 _x17 _x18)
  have h9 : p false 1 2 := Classical.byContradiction (fun t => c1213 h t _x9 _x10 _x11 _x3 h7 _x17 _x18)
  exact c390 h _x5 h8 h9 _x15 h5 _x19
theorem c7672 (_x10 : ¬ p false 1 5) (_x15 : p false 2 6) (_x2 : p false 0 2) (_x32 : p true 1 6) (_x26 : p true 0 5) (_x19 : p false 4 5) (_x5 : p false 0 5) (_x3 : ¬ p false 0 3) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h3 : ¬ p false 1 6 := fun t => c7670 h t _x10 _x15 _x2 _x19 _x5 _x3 _x29 _x9 _x17
  have h4 : p false 3 6 := Classical.byContradiction (fun t => c7671 h t h3 _x10 _x15 _x26 _x19 _x5 _x3 h2 _x9 _x17)
  have h5 : ¬ p false 2 3 := fun t => c738 h h2 _x5 _x19 h1 t h4
  have h6 : ¬ p false 3 4 := fun t => c658 h _x5 _x2 _x15 h4 t _x19
  have h7 : p true 2 3 := Classical.byContradiction (fun t => c12 h h5 t)
  have h8 : p false 0 1 := Classical.byContradiction (fun t => c1221 h t _x9 _x10 h3 _x3 h5 h6 _x17)
  have h9 : p false 1 2 := Classical.byContradiction (fun t => c1216 h t _x9 _x10 h3 _x3 h5 h6 _x17)
  have h10 : ¬ p true 5 6 := fun t => c357 h _x26 h0 h7 _x28 _x32 t
  have h11 : ¬ p false 5 6 := fun t => c382 h h2 h8 h9 h1 _x19 t
  exact c21 h h11 h10
theorem c7673 (_x18 : p false 3 6) (_x1 : ¬ p false 0 1) (_x7 : ¬ p false 1 2) (_x11 : ¬ p false 1 6) (_x15 : p false 2 6) (_x2 : p false 0 2) (_x19 : p false 4 5) (_x5 : p false 0 5) (_x3 : ¬ p false 0 3) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h2 : ¬ p false 2 3 := fun t => c738 h h1 _x5 _x19 h0 t _x18
  have h3 : ¬ p false 3 4 := fun t => c658 h _x5 _x2 _x15 _x18 t _x19
  exact c1231 h _x1 _x7 _x9 _x11 _x3 h2 h3 _x17
theorem c7674 (_x15 : p false 2 6) (_x2 : p false 0 2) (_x32 : p true 1 6) (_x26 : p true 0 5) (_x19 : p false 4 5) (_x5 : p false 0 5) (_x3 : ¬ p false 0 3) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : ¬ p true 0 4 := fun t => c7662 h t _x5 _x3 _x28 _x29 _x9 _x17
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h0)
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h4 : p false 1 5 := Classical.byContradiction (fun t => c7672 h t _x15 _x2 _x32 _x26 _x19 _x5 _x3 _x28 _x29 _x9 _x17)
  have h5 : ¬ p false 1 6 := fun t => c446 h h3 _x2 h2 _x19 h4 t
  have h6 : ¬ p false 1 2 := fun t => c482 h h3 h1 _x19 h4 t _x15
  have h7 : ¬ p false 0 1 := fun t => c410 h h3 t h4 _x19 h2 _x15
  have h8 : ¬ p false 3 6 := fun t => c7673 h t h7 h6 h5 _x15 _x2 _x19 _x5 _x3 _x29 _x9 _x17
  have h9 : p false 3 4 := Classical.byContradiction (fun t => c1228 h h7 h6 _x9 h5 _x3 t _x17 h8)
  have h10 : p false 2 3 := Classical.byContradiction (fun t => c1229 h h7 h6 _x9 h5 _x3 t _x17 h8)
  exact c740 h h3 _x5 _x19 h9 h10 _x15
theorem c7675 (_x39 : p true 3 6) (_x23 : ¬ p true 0 2) (_x35 : ¬ p true 2 5) (_x27 : ¬ p true 0 6) (_x42 : ¬ p true 5 6) (_x36 : p true 2 6) (_x26 : p true 0 5) (_x40 : ¬ p true 4 5) (_x25 : ¬ p true 0 4) (_x24 : p true 0 3) (_x28 : p true 1 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 1 5 := fun t => c369 h _x26 _x24 _x39 _x36 _x28 t
  have h1 : ¬ p true 0 1 := fun t => c271 h _x26 t _x28 _x36 _x39 _x38
  exact c1099 h h1 _x23 _x25 _x27 h0 _x35 _x40 _x42
theorem c7676 (_x23 : ¬ p true 0 2) (_x35 : ¬ p true 2 5) (_x27 : ¬ p true 0 6) (_x42 : ¬ p true 5 6) (_x36 : p true 2 6) (_x32 : p true 1 6) (_x26 : p true 0 5) (_x40 : ¬ p true 4 5) (_x25 : ¬ p true 0 4) (_x5 : p false 0 5) (_x24 : p true 0 3) (_x28 : p true 1 2) (_x13 : p false 2 4) (_x6 : p false 0 6) (_x38 : p true 3 5) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h1 : ¬ p true 3 6 := fun t => c7675 h t _x23 _x35 _x27 _x42 _x36 _x26 _x40 _x25 _x24 _x28 _x38
  have h2 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h1)
  have h3 : ¬ p false 2 3 := fun t => c738 h _x6 _x5 h0 _x13 t h2
  have h4 : p true 2 3 := Classical.byContradiction (fun t => c12 h h3 t)
  have h5 : ¬ p true 0 1 := fun t => c299 h _x26 t _x32 _x36 h4 _x38
  have h6 : ¬ p true 1 5 := fun t => c361 h _x26 _x24 h4 _x36 _x32 t
  exact c1099 h h5 _x23 _x25 _x27 h6 _x35 _x40 _x42
theorem c7677 (_x36 : p true 2 6) (_x32 : p true 1 6) (_x26 : p true 0 5) (_x40 : ¬ p true 4 5) (_x25 : ¬ p true 0 4) (_x5 : p false 0 5) (_x24 : p true 0 3) (_x28 : p true 1 2) (_x13 : p false 2 4) (_x6 : p false 0 6) (_x29 : p true 1 3) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 5 6 := fun t => c349 h _x26 _x24 _x29 _x28 _x36 t
  have h1 : ¬ p true 0 6 := fun t => c379 h t _x26 _x38 _x29 _x28 _x36
  have h2 : ¬ p true 2 5 := fun t => c353 h _x26 _x24 _x29 _x32 _x36 t
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c7676 h t h2 h1 h0 _x36 _x32 _x26 _x40 _x25 _x5 _x24 _x28 _x13 _x6 _x38)
  exact c339 h _x26 h3 _x36 _x32 _x29 _x38
theorem c7678 (_x26 : p true 0 5) (_x40 : ¬ p true 4 5) (_x5 : p false 0 5) (_x3 : ¬ p false 0 3) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h1 : ¬ p true 0 4 := fun t => c7662 h t _x5 _x3 _x28 _x29 _x9 _x17
  have h2 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h3 : ¬ p true 2 4 := fun t => c7627 h t _x28 _x29 _x9 _x17
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h8 : p true 1 6 := Classical.byContradiction (fun t => c7669 h t _x26 _x40 _x5 _x3 _x28 _x29 _x9 _x17)
  have h9 : ¬ p true 2 6 := fun t => c7677 h t h8 _x26 _x40 h1 _x5 h2 _x28 h4 h5 _x29 h7
  have h10 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h9)
  have h11 : ¬ p false 0 2 := fun t => c7674 h h10 t h8 _x26 h0 _x5 _x3 _x28 _x29 _x9 _x17
  have h12 : p true 0 2 := Classical.byContradiction (fun t => c2 h h11 t)
  have h13 : ¬ p false 2 3 := fun t => c5792 h t _x29 h7 h12
  have h14 : ¬ p true 3 4 := fun t => c75 h _x26 h12 _x28 h6 t h7
  have h15 : p true 0 6 := Classical.byContradiction (fun t => c5134 h h8 _x40 h2 h1 t h14 h3 _x26 _x28 _x29 h12 h7)
  have h16 : p true 2 3 := Classical.byContradiction (fun t => c12 h h13 t)
  exact c381 h h15 _x26 h7 h16 _x28 h8
theorem c7679 (_x27 : p true 0 6) (_x42 : ¬ p true 5 6) (_x23 : p true 0 2) (_x32 : p true 1 6) (_x26 : ¬ p true 0 5) (_x25 : ¬ p true 0 4) (_x34 : ¬ p true 2 4) (_x29 : p true 1 3) (_x30 : p true 1 4) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p false 2 3 := fun t => c5792 h t _x29 _x38 _x23
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c12 h h0 t)
  have h2 : ¬ p true 4 6 := fun t => c203 h _x27 _x23 h1 _x29 _x30 t
  have h3 : ¬ p true 2 5 := fun t => c335 h _x27 _x23 t _x38 _x29 _x32
  have h4 : ¬ p true 1 5 := fun t => c327 h _x27 _x23 h1 _x38 t _x32
  have h5 : ¬ p true 3 4 := fun t => c207 h _x27 _x23 h1 t _x30 _x32
  exact c1795 h _x25 _x34 h5 h2 _x26 h4 h3 _x42
theorem c7680 (_x1 : p false 0 1) (_x18 : ¬ p false 3 6) (_x21 : p false 5 6) (_x12 : ¬ p false 2 3) (_x15 : p false 2 6) (_x19 : p false 4 5) (_x5 : p false 0 5) (_x3 : ¬ p false 0 3) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h2 : ¬ p false 1 5 := fun t => c410 h h1 _x1 t _x19 h0 _x15
  have h3 : ¬ p false 1 6 := fun t => c418 h _x5 _x1 t _x15 h0 _x19
  have h4 : ¬ p false 1 2 := fun t => c382 h h1 _x1 t h0 _x19 _x21
  exact c1214 h h4 _x9 h2 h3 _x3 _x12 _x17 _x18
theorem c7681 (_x10 : ¬ p false 1 5) (_x18 : ¬ p false 3 6) (_x14 : p false 2 5) (_x20 : p false 4 6) (_x12 : ¬ p false 2 3) (_x15 : p false 2 6) (_x19 : p false 4 5) (_x4 : p false 0 4) (_x5 : p false 0 5) (_x3 : ¬ p false 0 3) (_x6 : p false 0 6) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 1 6 := Classical.byContradiction (fun t => c7642 h _x10 _x18 _x20 t _x12 _x15 _x19 _x5 _x3 _x9 _x17)
  exact c7398 h h0 _x5 _x15 _x10 _x14 _x4 _x19 _x20 _x3 _x18 _x6 _x9 _x17
theorem c7682 (_x14 : p false 2 5) (_x20 : p false 4 6) (_x16 : p false 3 4) (_x21 : p false 5 6) (_x12 : ¬ p false 2 3) (_x15 : p false 2 6) (_x19 : p false 4 5) (_x4 : p false 0 4) (_x5 : p false 0 5) (_x3 : ¬ p false 0 3) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h2 : ¬ p false 3 6 := fun t => c732 h h1 _x5 _x14 h0 _x16 t
  have h3 : ¬ p false 0 1 := fun t => c7680 h t h2 _x21 _x12 _x15 _x19 _x5 _x3 _x29 _x9 _x17
  have h4 : p false 1 5 := Classical.byContradiction (fun t => c7681 h t h2 _x14 _x20 _x12 _x15 _x19 _x4 _x5 _x3 h1 _x9 _x17)
  have h5 : ¬ p false 1 6 := fun t => c478 h h1 _x4 h0 _x14 h4 t
  have h6 : ¬ p false 1 2 := fun t => c482 h h1 _x4 _x19 h4 t _x15
  exact c1229 h h3 h6 _x9 h5 _x3 _x12 _x17 h2
theorem c7683 (_x37 : ¬ p true 3 4) (_x23 : p true 0 2) (_x32 : p true 1 6) (_x36 : ¬ p true 2 6) (_x40 : ¬ p true 4 5) (_x5 : p false 0 5) (_x3 : ¬ p false 0 3) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h2 : ¬ p true 2 4 := fun t => c7627 h t _x28 _x29 _x9 _x17
  have h3 : ¬ p true 0 4 := fun t => c7662 h t _x5 _x3 _x28 _x29 _x9 _x17
  have h4 : ¬ p true 0 5 := fun t => c7678 h t _x40 _x5 _x3 _x28 _x29 _x9 _x17
  have h5 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h6 : ¬ p true 5 6 := fun t => c321 h h5 _x23 _x28 _x32 t h0
  have h7 : ¬ p true 0 6 := fun t => c7679 h t h6 _x23 _x32 h4 h3 h2 _x29 h1 h0
  have h8 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h6)
  have h9 : ¬ p false 2 3 := fun t => c5792 h t _x29 h0 _x23
  have h10 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h11 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h12 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h3)
  have h13 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h14 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h15 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h16 : p true 3 6 := Classical.byContradiction (fun t => c1843 h h3 h2 _x37 _x40 h7 _x36 t h6)
  have h17 : ¬ p true 4 6 := fun t => c197 h h5 _x23 _x28 h1 t h16
  have h18 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h17)
  have h19 : ¬ p false 2 5 := fun t => c7682 h t h18 h15 h8 h9 h10 h11 h12 _x5 _x3 _x29 _x9 _x17
  have h20 : p true 2 5 := Classical.byContradiction (fun t => c14 h h19 t)
  have h21 : ¬ p true 0 1 := fun t => c305 h _x23 t _x32 h16 h0 h20
  have h22 : ¬ p true 1 5 := fun t => c333 h h5 _x23 h20 t _x32 h16
  have h23 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h21)
  have h24 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h22)
  exact c410 h h14 h23 h24 h11 h13 h10
theorem c7684 (_x10 : p false 1 5) (_x20 : p false 4 6) (_x37 : p true 3 4) (_x21 : p false 5 6) (_x23 : p true 0 2) (_x15 : p false 2 6) (_x19 : p false 4 5) (_x4 : p false 0 4) (_x5 : p false 0 5) (_x3 : ¬ p false 0 3) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : ¬ p false 2 3 := fun t => c5792 h t _x29 h0 _x23
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h4 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h5 : ¬ p false 1 6 := fun t => c480 h _x5 _x4 h2 _x15 t _x10
  have h6 : ¬ p false 0 1 := fun t => c410 h h3 t _x10 _x19 h2 _x15
  have h7 : p false 3 4 := Classical.byContradiction (fun t => c7640 h _x10 t _x20 h5 h1 _x15 _x19 _x5 _x3 _x29 _x9 _x17)
  have h8 : p true 0 1 := Classical.byContradiction (fun t => c1 h h6 t)
  have h9 : ¬ p false 2 5 := fun t => c7682 h t _x20 h7 _x21 h1 _x15 _x19 _x4 _x5 _x3 _x29 _x9 _x17
  have h10 : ¬ p true 2 5 := fun t => c53 h _x23 h8 h4 _x37 h0 t
  exact c14 h h9 h10
theorem c7685 (_x23 : p true 0 2) (_x32 : p true 1 6) (_x36 : ¬ p true 2 6) (_x40 : ¬ p true 4 5) (_x5 : p false 0 5) (_x3 : ¬ p false 0 3) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h2 : ¬ p true 0 4 := fun t => c7662 h t _x5 _x3 _x28 _x29 _x9 _x17
  have h3 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h2)
  have h4 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h5 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h8 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h9 : ¬ p false 2 3 := fun t => c5792 h t _x29 h8 _x23
  have h10 : ¬ p true 5 6 := fun t => c321 h h4 _x23 _x28 _x32 t h8
  have h11 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h10)
  have h12 : p true 3 4 := Classical.byContradiction (fun t => c7683 h t _x23 _x32 _x36 _x40 _x5 _x3 _x28 _x29 _x9 _x17)
  have h13 : ¬ p true 4 6 := fun t => c201 h h4 _x23 _x28 _x32 t h12
  have h14 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h13)
  have h15 : ¬ p false 1 5 := fun t => c7684 h t h14 h12 h11 _x23 h0 h1 h3 _x5 _x3 _x29 _x9 _x17
  have h16 : p true 1 5 := Classical.byContradiction (fun t => c10 h h15 t)
  have h17 : ¬ p true 2 5 := fun t => c101 h h4 _x23 t h16 h7 h12
  have h18 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h17)
  have h19 : ¬ p false 3 4 := fun t => c7682 h h18 h14 t h11 h9 h0 h1 h3 _x5 _x3 _x29 _x9 _x17
  have h20 : p false 3 6 := Classical.byContradiction (fun t => c7681 h h15 t h18 h14 h9 h0 h1 h3 _x5 _x3 h6 _x9 _x17)
  have h21 : p false 1 6 := Classical.byContradiction (fun t => c7641 h h19 h14 t h9 h0 h1 h11 _x5 _x3 _x29 _x9 _x17)
  have h22 : ¬ p false 0 1 := fun t => c418 h _x5 t h21 h0 h5 h1
  exact c7617 h _x5 h22 h15 h21 h19 _x3 h1 h20 _x29 _x9 _x17
theorem c7686 (_x16 : ¬ p false 3 4) (_x11 : ¬ p false 1 6) (_x10 : ¬ p false 1 5) (_x12 : ¬ p false 2 3) (_x15 : p false 2 6) (_x19 : p false 4 5) (_x5 : p false 0 5) (_x3 : ¬ p false 0 3) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h5 : p false 1 2 := Classical.byContradiction (fun t => c1216 h t _x9 _x10 _x11 _x3 _x12 _x16 _x17)
  have h6 : p false 0 1 := Classical.byContradiction (fun t => c1221 h t _x9 _x10 _x11 _x3 _x12 _x16 _x17)
  have h7 : ¬ p false 5 6 := fun t => c382 h h2 h6 h5 h1 _x19 t
  have h8 : ¬ p false 4 6 := fun t => c390 h _x5 h6 h5 _x15 t _x19
  have h9 : p true 5 6 := Classical.byContradiction (fun t => c21 h h7 t)
  have h10 : p true 4 6 := Classical.byContradiction (fun t => c20 h h8 t)
  exact c749 h h3 _x28 h0 h4 h9 h10
theorem c7687 (_x10 : ¬ p false 1 5) (_x12 : ¬ p false 2 3) (_x2 : p false 0 2) (_x15 : p false 2 6) (_x19 : p false 4 5) (_x5 : p false 0 5) (_x3 : ¬ p false 0 3) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h5 : ¬ p false 1 6 := fun t => c7670 h t _x10 _x15 _x2 _x19 _x5 _x3 _x29 _x9 _x17
  have h6 : p false 3 4 := Classical.byContradiction (fun t => c7686 h t h5 _x10 _x12 _x15 _x19 _x5 _x3 _x28 _x29 _x9 _x17)
  have h7 : ¬ p false 3 6 := fun t => c658 h _x5 _x2 _x15 t h6 _x19
  have h8 : ¬ p false 4 6 := fun t => c7642 h _x10 h7 t h5 _x12 _x15 _x19 _x5 _x3 _x9 _x17
  have h9 : p false 1 2 := Classical.byContradiction (fun t => c1214 h t _x9 _x10 h5 _x3 _x12 _x17 h7)
  have h10 : p false 0 1 := Classical.byContradiction (fun t => c1219 h t _x9 _x10 h5 _x3 _x12 _x17 h7)
  have h11 : p true 4 6 := Classical.byContradiction (fun t => c20 h h8 t)
  have h12 : ¬ p false 5 6 := fun t => c382 h h2 h10 h9 h1 _x19 t
  have h13 : ¬ p true 5 6 := fun t => c749 h h3 _x28 h0 h4 t h11
  exact c21 h h12 h13
theorem c7688 (_x12 : ¬ p false 2 3) (_x2 : p false 0 2) (_x15 : p false 2 6) (_x19 : p false 4 5) (_x5 : p false 0 5) (_x3 : ¬ p false 0 3) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : ¬ p true 0 4 := fun t => c7662 h t _x5 _x3 _x28 _x29 _x9 _x17
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h0)
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h4 : p false 1 5 := Classical.byContradiction (fun t => c7687 h t _x12 _x2 _x15 _x19 _x5 _x3 _x28 _x29 _x9 _x17)
  have h5 : ¬ p false 1 6 := fun t => c480 h _x5 h1 h2 _x15 t h4
  have h6 : ¬ p false 1 2 := fun t => c482 h h3 h1 _x19 h4 t _x15
  have h7 : ¬ p false 0 1 := fun t => c410 h h3 t h4 _x19 h2 _x15
  have h8 : ¬ p false 3 6 := fun t => c7673 h t h7 h6 h5 _x15 _x2 _x19 _x5 _x3 _x29 _x9 _x17
  exact c1229 h h7 h6 _x9 h5 _x3 _x12 _x17 h8
theorem c7689 (_x10 : p false 1 5) (_x12 : p false 2 3) (_x15 : p false 2 6) (_x19 : p false 4 5) (_x4 : p false 0 4) (_x5 : p false 0 5) (_x3 : ¬ p false 0 3) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h1 : ¬ p false 3 4 := fun t => c740 h h0 _x5 _x19 t _x12 _x15
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h3 : ¬ p false 3 6 := fun t => c738 h h0 _x5 _x19 h2 _x12 t
  have h4 : ¬ p false 1 6 := fun t => c480 h _x5 _x4 h2 _x15 t _x10
  have h5 : ¬ p false 1 2 := fun t => c482 h h0 _x4 _x19 _x10 t _x15
  exact c5089 h _x9 h4 h1 _x15 h3 _x17 h0 _x3 h2 _x19 h5
theorem c7690 (_x32 : p true 1 6) (_x36 : ¬ p true 2 6) (_x40 : ¬ p true 4 5) (_x5 : p false 0 5) (_x3 : ¬ p false 0 3) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h2 : ¬ p true 0 4 := fun t => c7662 h t _x5 _x3 _x28 _x29 _x9 _x17
  have h3 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h2)
  have h4 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h5 : ¬ p true 2 4 := fun t => c7627 h t _x28 _x29 _x9 _x17
  have h6 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h8 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h9 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h10 : ¬ p true 0 2 := fun t => c7685 h t _x32 _x36 _x40 _x5 _x3 _x28 _x29 _x9 _x17
  have h11 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h10)
  have h12 : p false 2 3 := Classical.byContradiction (fun t => c7688 h t h11 h0 h1 _x5 _x3 _x28 _x29 _x9 _x17)
  have h13 : ¬ p false 3 6 := fun t => c738 h h7 _x5 h1 h6 h12 t
  have h14 : ¬ p false 3 4 := fun t => c740 h h7 _x5 h1 t h12 h0
  have h15 : p true 3 6 := Classical.byContradiction (fun t => c18 h h13 t)
  have h16 : p true 3 4 := Classical.byContradiction (fun t => c16 h h14 t)
  have h17 : ¬ p false 1 5 := fun t => c7689 h t h12 h0 h1 h3 _x5 _x3 _x29 _x9 _x17
  have h18 : p true 1 5 := Classical.byContradiction (fun t => c10 h h17 t)
  have h19 : ¬ p false 1 6 := fun t => c7670 h t h17 h0 h11 h1 _x5 _x3 _x29 _x9 _x17
  have h20 : p false 1 2 := Classical.byContradiction (fun t => c1213 h t _x9 h17 h19 _x3 h14 _x17 h13)
  have h21 : p false 0 1 := Classical.byContradiction (fun t => c1218 h t _x9 h17 h19 _x3 h14 _x17 h13)
  have h22 : ¬ p false 5 6 := fun t => c382 h h7 h21 h20 h6 h1 t
  have h23 : ¬ p false 4 6 := fun t => c390 h _x5 h21 h20 h0 t h1
  have h24 : p true 5 6 := Classical.byContradiction (fun t => c21 h h22 t)
  have h25 : p true 4 6 := Classical.byContradiction (fun t => c20 h h23 t)
  have h26 : ¬ p true 0 6 := fun t => c563 h t h4 h16 h8 h18 h24
  have h27 : ¬ p true 2 5 := fun t => c775 h h8 _x28 t h24 h15 h16
  have h28 : ¬ p true 2 3 := fun t => c749 h h8 _x28 t h9 h24 h25
  exact c3267 h h26 h28 _x28 h9 h5 h8 h24 h16 _x32 _x36 h25 h27 _x29
theorem c7692 (_x42 : ¬ p true 5 6) (_x37 : ¬ p true 3 4) (_x35 : p true 2 5) (_x33 : p true 2 3) (_x31 : p true 1 5) (_x22 : p true 0 1) (_x32 : ¬ p true 1 6) (_x36 : ¬ p true 2 6) (_x40 : ¬ p true 4 5) (_x25 : ¬ p true 0 4) (_x34 : ¬ p true 2 4) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c1845 h _x25 _x34 _x37 _x40 t _x32 _x36 _x42)
  have h1 : p true 3 6 := Classical.byContradiction (fun t => c1842 h _x25 _x34 _x37 _x40 _x32 _x36 t _x42)
  exact c287 h h0 _x22 _x31 _x35 _x33 h1
theorem c7693 (_x36 : ¬ p true 2 6) (_x40 : ¬ p true 4 5) (_x5 : p false 0 5) (_x3 : ¬ p false 0 3) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h1 : ¬ p true 0 4 := fun t => c7662 h t _x5 _x3 _x28 _x29 _x9 _x17
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h1)
  have h3 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h4 : ¬ p true 2 4 := fun t => c7627 h t _x28 _x29 _x9 _x17
  have h5 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h8 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h9 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h10 : ¬ p true 1 6 := fun t => c7690 h t _x36 _x40 _x5 _x3 _x28 _x29 _x9 _x17
  have h11 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h10)
  have h12 : ¬ p false 1 2 := fun t => c500 h h6 _x5 h0 h5 t h11
  have h13 : ¬ p false 0 1 := fun t => c418 h _x5 t h11 h9 h5 h0
  have h14 : ¬ p false 1 5 := fun t => c480 h _x5 h2 h5 h9 h11 t
  have h15 : p true 0 1 := Classical.byContradiction (fun t => c1 h h13 t)
  have h16 : p true 1 5 := Classical.byContradiction (fun t => c10 h h14 t)
  have h17 : ¬ p false 0 2 := fun t => c7670 h h11 h14 h9 t h0 _x5 _x3 _x29 _x9 _x17
  have h18 : p true 0 2 := Classical.byContradiction (fun t => c2 h h17 t)
  have h19 : ¬ p false 2 3 := fun t => c5792 h t _x29 h8 h18
  have h20 : p true 2 3 := Classical.byContradiction (fun t => c12 h h19 t)
  have h21 : p false 3 6 := Classical.byContradiction (fun t => c1234 h h13 h12 _x9 h14 _x3 h19 _x17 t)
  have h22 : p false 3 4 := Classical.byContradiction (fun t => c1236 h h13 h12 _x9 h14 _x3 h19 t _x17)
  have h23 : ¬ p false 2 5 := fun t => c720 h _x5 h2 h22 h21 h9 t
  have h24 : p true 2 5 := Classical.byContradiction (fun t => c14 h h23 t)
  have h25 : ¬ p true 3 4 := fun t => c53 h h18 h15 h7 t h8 h24
  have h26 : p true 5 6 := Classical.byContradiction (fun t => c7692 h t h25 h24 h20 h16 h15 h10 _x36 _x40 h1 h4)
  have h27 : ¬ p true 3 6 := fun t => c317 h h3 h18 _x28 h16 h26 t
  have h28 : ¬ p true 0 6 := fun t => c263 h t h15 _x28 h20 h8 h26
  exact c1846 h h1 h4 h25 _x40 h28 h10 _x36 h27
theorem c7694 (_x42 : p true 5 6) (_x23 : p true 0 2) (_x36 : p true 2 6) (_x19 : p false 4 5) (_x4 : p false 0 4) (_x5 : p false 0 5) (_x3 : ¬ p false 0 3) (_x28 : p true 1 2) (_x13 : p false 2 4) (_x29 : p true 1 3) (_x30 : p true 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h1 : ¬ p true 4 6 := fun t => c225 h h0 _x23 _x36 t _x30 _x29
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h1)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h5 : ¬ p true 1 6 := fun t => c321 h h0 _x23 _x28 t _x42 h4
  have h6 : ¬ p true 0 1 := fun t => c281 h _x23 t _x29 h4 _x42 _x36
  have h7 : ¬ p true 3 4 := fun t => c787 h _x30 _x28 _x36 _x42 h4 t
  have h8 : ¬ p true 1 5 := fun t => c345 h h0 _x23 _x36 _x42 t _x29
  have h9 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h5)
  have h10 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h6)
  have h11 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h7)
  have h12 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h8)
  have h13 : ¬ p false 1 2 := fun t => c500 h h3 _x5 _x19 _x13 t h9
  have h14 : ¬ p false 2 5 := fun t => c478 h h3 _x4 _x13 t h12 h9
  have h15 : ¬ p false 2 6 := fun t => c418 h _x5 h10 h9 t _x13 _x19
  have h16 : ¬ p false 3 6 := fun t => c538 h _x5 h10 h9 t h11 _x19
  have h17 : ¬ p false 1 3 := fun t => c610 h h3 _x5 h12 t h11 h2
  have h18 : ¬ p false 0 2 := fun t => c446 h h3 t _x13 _x19 h12 h9
  exact c1424 h h18 h13 h14 h15 _x3 h17 _x17 h16
theorem c7695 (_x1 : p false 0 1) (_x8 : ¬ p false 1 3) (_x7 : ¬ p false 1 2) (_x11 : p false 1 6) (_x16 : p false 3 4) (_x21 : p false 5 6) (_x20 : p false 4 6) (_x19 : p false 4 5) (_x5 : p false 0 5) (_x28 : p true 1 2) (_x13 : p false 2 4) (_x30 : p true 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : ¬ p false 2 6 := fun t => c418 h _x5 _x1 _x11 t _x13 _x19
  have h1 : ¬ p false 3 6 := fun t => c538 h _x5 _x1 _x11 t _x16 _x19
  have h2 : ¬ p false 2 5 := fun t => c422 h _x5 _x1 _x11 _x20 _x13 t
  exact c7569 h h0 _x8 _x16 h2 _x7 _x11 h1 _x1 _x21 _x28 _x13 _x30 _x17
theorem c7696 (_x14 : ¬ p false 2 5) (_x22 : p true 0 1) (_x2 : ¬ p false 0 2) (_x32 : ¬ p true 1 6) (_x37 : ¬ p true 3 4) (_x42 : ¬ p true 5 6) (_x23 : p true 0 2) (_x36 : p true 2 6) (_x40 : ¬ p true 4 5) (_x25 : ¬ p true 0 4) (_x5 : p false 0 5) (_x3 : ¬ p false 0 3) (_x34 : ¬ p true 2 4) (_x13 : p false 2 4) (_x29 : p true 1 3) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h3 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h4 : ¬ p false 1 3 := fun t => c620 h h1 _x5 h2 h0 t h3
  have h5 : ¬ p false 1 2 := fun t => c500 h h1 _x5 h2 _x13 t h3
  have h6 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h8 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h9 : ¬ p true 0 6 := fun t => c279 h t _x22 _x29 h7 h8 _x36
  have h10 : p true 3 6 := Classical.byContradiction (fun t => c1844 h _x25 _x34 _x37 _x40 h9 _x32 t _x42)
  have h11 : ¬ p true 1 5 := fun t => c293 h _x23 _x22 t h7 h10 _x36
  have h12 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h11)
  have h13 : ¬ p false 2 6 := fun t => c480 h _x5 h6 _x13 t h3 h12
  have h14 : ¬ p false 3 6 := fun t => c600 h _x5 h6 h0 t h3 h12
  exact c1424 h _x2 h5 _x14 h13 _x3 h4 _x17 h14
theorem c7697 (_x32 : ¬ p true 1 6) (_x37 : ¬ p true 3 4) (_x23 : p true 0 2) (_x40 : ¬ p true 4 5) (_x5 : p false 0 5) (_x3 : ¬ p false 0 3) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h3 : ¬ p true 0 4 := fun t => c7662 h t _x5 _x3 _x28 _x29 _x9 _x17
  have h4 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h3)
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h6 : p true 2 6 := Classical.byContradiction (fun t => c7693 h t _x40 _x5 _x3 _x28 _x29 _x9 _x17)
  have h7 : ¬ p true 5 6 := fun t => c7694 h t _x23 h6 h5 h4 _x5 _x3 _x28 h2 _x29 h1 _x17
  have h8 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h7)
  have h9 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h10 : ¬ p true 4 6 := fun t => c225 h h9 _x23 h6 t h1 _x29
  have h11 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h10)
  have h12 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h13 : ¬ p false 2 3 := fun t => c5792 h t _x29 h12 _x23
  have h14 : ¬ p true 2 4 := fun t => c7627 h t _x28 _x29 _x9 _x17
  have h15 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h16 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h17 : ¬ p false 1 2 := fun t => c500 h h15 _x5 h5 h2 t h16
  have h18 : ¬ p false 0 2 := fun t => c7664 h t h13 h8 h16 h5 _x5 _x3 _x29 _x9 _x17
  have h19 : ¬ p false 1 3 := fun t => c620 h h15 _x5 h5 h0 t h16
  have h20 : ¬ p false 0 1 := fun t => c7695 h t h19 h17 h16 h0 h8 h11 h5 _x5 _x28 h2 h1 _x17
  have h21 : p true 0 1 := Classical.byContradiction (fun t => c1 h h20 t)
  have h22 : p false 2 5 := Classical.byContradiction (fun t => c7696 h t h21 h18 _x32 _x37 h7 _x23 h6 _x40 h3 _x5 _x3 h14 h2 _x29 _x17)
  have h23 : ¬ p false 1 5 := fun t => c478 h h15 h4 h2 h22 t h16
  have h24 : ¬ p false 3 6 := fun t => c732 h h15 _x5 h22 h2 h0 t
  exact c7386 h h20 h17 _x5 h23 h22 h11 _x3 h24 h15 _x9 _x17
theorem c7698 (_x37 : ¬ p true 3 4) (_x23 : p true 0 2) (_x40 : ¬ p true 4 5) (_x5 : p false 0 5) (_x3 : ¬ p false 0 3) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h2 : ¬ p true 0 4 := fun t => c7662 h t _x5 _x3 _x28 _x29 _x9 _x17
  have h3 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h2)
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c7693 h t _x40 _x5 _x3 _x28 _x29 _x9 _x17)
  have h6 : ¬ p true 5 6 := fun t => c7694 h t _x23 h5 h4 h3 _x5 _x3 _x28 h1 _x29 h0 _x17
  have h7 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h6)
  have h8 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h9 : ¬ p true 4 6 := fun t => c225 h h8 _x23 h5 t h0 _x29
  have h10 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h9)
  have h11 : ¬ p true 0 5 := fun t => c7678 h t _x40 _x5 _x3 _x28 _x29 _x9 _x17
  have h12 : ¬ p true 2 4 := fun t => c7627 h t _x28 _x29 _x9 _x17
  have h13 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h14 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h15 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h16 : p true 1 6 := Classical.byContradiction (fun t => c7697 h t _x37 _x23 _x40 _x5 _x3 _x28 _x29 _x9 _x17)
  have h17 : ¬ p true 1 5 := fun t => c341 h h8 _x23 h5 h16 t h14
  have h18 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h17)
  have h19 : p true 2 5 := Classical.byContradiction (fun t => c1795 h h2 h12 _x37 h9 h11 h17 t h6)
  have h20 : ¬ p false 1 2 := fun t => c474 h h13 h3 h1 t h18 h7
  have h21 : ¬ p false 1 3 := fun t => c610 h h13 _x5 h18 t h15 h10
  have h22 : ¬ p true 0 1 := fun t => c301 h h8 t h16 h5 h19 h14
  have h23 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h22)
  have h24 : ¬ p false 2 5 := fun t => c406 h h13 h23 h18 t h1 h10
  have h25 : ¬ p false 2 6 := fun t => c414 h h3 h23 h18 h7 t h1
  have h26 : ¬ p false 3 6 := fun t => c534 h h3 h23 h18 h7 t h15
  have h27 : ¬ p false 0 2 := fun t => c416 h t h23 h18 h7 h10 h1
  exact c1424 h h27 h20 h24 h25 _x3 h21 _x17 h26
theorem c7699 (_x18 : ¬ p false 3 6) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) (_x2 : ¬ p false 0 2) (_x7 : ¬ p false 1 2) (_x11 : p false 1 6) (_x19 : p false 4 5) (_x5 : p false 0 5) (_x3 : ¬ p false 0 3) (_x6 : p false 0 6) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c1423 h _x2 _x7 _x14 _x15 _x3 t _x17 _x18)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c1424 h _x2 _x7 _x14 _x15 _x3 t _x17 _x18)
  exact c620 h _x6 _x5 _x19 h0 h1 _x11
theorem c7700 (_x1 : p false 0 1) (_x2 : ¬ p false 0 2) (_x11 : p false 1 6) (_x37 : p true 3 4) (_x20 : p false 4 6) (_x23 : p true 0 2) (_x19 : p false 4 5) (_x4 : p false 0 4) (_x5 : p false 0 5) (_x3 : ¬ p false 0 3) (_x13 : p false 2 4) (_x6 : p false 0 6) (_x30 : p true 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : ¬ p false 1 2 := fun t => c500 h _x6 _x5 _x19 _x13 t _x11
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h2 : ¬ p false 2 6 := fun t => c418 h _x5 _x1 _x11 t _x13 _x19
  have h3 : ¬ p false 2 5 := fun t => c422 h _x5 _x1 _x11 _x20 _x13 t
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c14 h h3 t)
  have h5 : ¬ p true 1 5 := fun t => c101 h h1 _x23 h4 t _x30 _x37
  have h6 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h5)
  have h7 : p false 3 6 := Classical.byContradiction (fun t => c7699 h t h3 h2 _x2 h0 _x11 _x19 _x5 _x3 _x6 _x17)
  have h8 : ¬ p false 3 4 := fun t => c600 h _x5 _x4 t h7 _x11 h6
  have h9 : ¬ p false 1 3 := fun t => c602 h _x6 _x4 _x19 h6 t h7
  exact c1426 h _x2 h0 h3 h2 _x3 h9 h8 _x17
theorem c7701 (_x23 : p true 0 2) (_x40 : ¬ p true 4 5) (_x5 : p false 0 5) (_x3 : ¬ p false 0 3) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c7693 h t _x40 _x5 _x3 _x28 _x29 _x9 _x17)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h2 : ¬ p true 0 4 := fun t => c7662 h t _x5 _x3 _x28 _x29 _x9 _x17
  have h3 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h2)
  have h4 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h5 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h8 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h9 : ¬ p false 2 3 := fun t => c5792 h t _x29 h8 _x23
  have h10 : ¬ p true 4 6 := fun t => c225 h h4 _x23 h0 t h7 _x29
  have h11 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h10)
  have h12 : ¬ p true 5 6 := fun t => c7694 h t _x23 h0 h1 h3 _x5 _x3 _x28 h5 _x29 h7 _x17
  have h13 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h12)
  have h14 : p true 3 4 := Classical.byContradiction (fun t => c7698 h t _x23 _x40 _x5 _x3 _x28 _x29 _x9 _x17)
  have h15 : ¬ p true 1 6 := fun t => c221 h h4 _x23 h0 t h7 h14
  have h16 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h15)
  have h17 : ¬ p false 1 2 := fun t => c500 h h6 _x5 h1 h5 t h16
  have h18 : ¬ p false 0 2 := fun t => c7664 h t h9 h13 h16 h1 _x5 _x3 _x29 _x9 _x17
  have h19 : ¬ p false 0 1 := fun t => c7700 h t h18 h16 h14 h11 _x23 h1 h3 _x5 _x3 h5 h6 h7 _x17
  have h20 : p true 0 1 := Classical.byContradiction (fun t => c1 h h19 t)
  have h21 : ¬ p true 3 6 := fun t => c173 h _x23 h20 h7 h14 t h0
  have h22 : ¬ p true 2 5 := fun t => c53 h _x23 h20 h7 h14 h8 t
  have h23 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h21)
  have h24 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h22)
  have h25 : ¬ p false 1 5 := fun t => c478 h h6 h3 h5 h24 t h16
  have h26 : ¬ p false 3 4 := fun t => c732 h h6 _x5 h24 h5 t h23
  exact c1236 h h19 h17 _x9 h25 _x3 h9 h26 _x17
end A5.SevenCert
