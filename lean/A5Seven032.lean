import A5Seven031
namespace A5.SevenCert
variable {p : Coloring} (h : Bad p)
include h
theorem c7296 (_x24 : p true 0 3) (_x33 : ¬ p true 2 3) (_x32 : p true 1 6) (_x42 : p true 5 6) (_x31 : p true 1 5) (_x35 : ¬ p true 2 5) (_x40 : p true 4 5) (_x18 : p false 3 6) (_x36 : ¬ p true 2 6) (_x1 : p false 0 1) (_x28 : ¬ p true 1 2) (_x29 : p true 1 3) (_x30 : p true 1 4) : False := by
  have h0 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h2 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h3 : ¬ p true 0 4 := fun t => c561 h t _x24 _x29 _x32 _x42 _x40
  have h4 : ¬ p true 0 6 := fun t => c551 h t _x24 _x29 _x30 _x40 _x42
  have h5 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h3)
  have h6 : ¬ p false 4 6 := fun t => c144 h h5 _x1 h2 h0 _x18 t
  have h7 : ¬ p false 3 4 := fun t => c150 h h5 _x1 h2 h1 _x18 t
  have h8 : p true 4 6 := Classical.byContradiction (fun t => c20 h h6 t)
  have h9 : p true 3 4 := Classical.byContradiction (fun t => c16 h h7 t)
  have h10 : ¬ p true 0 5 := fun t => c553 h t _x24 _x29 _x30 h8 _x42
  exact c2173 h h10 _x33 _x35 _x31 _x28 h3 h4 _x36 h9 h8 _x42
theorem c7297 (_x22 : p true 0 1) (_x25 : p true 0 4) (_x12 : p false 2 3) (_x32 : p true 1 6) (_x42 : p true 5 6) (_x1 : p false 0 1) (_x7 : p false 1 2) (_x6 : p false 0 6) (_x29 : p true 1 3) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 4 6 := fun t => c509 h _x25 _x22 _x29 _x38 _x42 t
  have h1 : ¬ p true 3 4 := fun t => c547 h _x25 _x22 _x32 _x42 _x38 t
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h0)
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h1)
  exact c142 h _x6 _x1 _x7 _x12 h3 h2
theorem c7298 (_x32 : p true 1 6) (_x42 : p true 5 6) (_x31 : p true 1 5) (_x35 : ¬ p true 2 5) (_x40 : p true 4 5) (_x18 : p false 3 6) (_x36 : ¬ p true 2 6) (_x2 : p false 0 2) (_x1 : p false 0 1) (_x28 : ¬ p true 1 2) (_x34 : p true 2 4) (_x6 : p false 0 6) (_x29 : p true 1 3) (_x30 : p true 1 4) (_x38 : p true 3 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h1 : ¬ p true 2 3 := fun t => c827 h _x32 _x30 _x34 t _x38 _x42
  have h2 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h1)
  have h3 : ¬ p true 0 3 := fun t => c7296 h t h1 _x32 _x42 _x31 _x35 _x40 _x18 _x36 _x1 _x28 _x29 _x30
  have h4 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h3)
  have h5 : ¬ p false 0 4 := fun t => c4853 h _x34 t h4 _x2 _x1
  have h6 : p true 0 4 := Classical.byContradiction (fun t => c4 h h5 t)
  have h7 : ¬ p true 0 6 := fun t => c587 h t h6 _x30 _x29 _x38 _x42
  have h8 : ¬ p true 0 1 := fun t => c7297 h t h6 h2 _x32 _x42 _x1 h0 _x6 _x29 _x38
  have h9 : p true 0 5 := Classical.byContradiction (fun t => c949 h h8 h3 t h7 _x28 h1 _x35 _x36)
  have h10 : ¬ p true 3 4 := fun t => c597 h h9 h6 t _x29 _x32 _x42
  have h11 : ¬ p true 4 6 := fun t => c607 h h9 h6 t _x32 _x29 _x38
  have h12 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h10)
  have h13 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h11)
  exact c142 h _x6 _x1 h0 h2 h12 h13
theorem c7299 (_x3 : p false 0 3) (_x11 : p false 1 6) (_x10 : ¬ p false 1 5) (_x14 : p false 2 5) (_x18 : p false 3 6) (_x15 : p false 2 6) (_x2 : p false 0 2) (_x1 : p false 0 1) (_x7 : p false 1 2) (_x13 : ¬ p false 2 4) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h1 : ¬ p false 5 6 := fun t => c268 h _x3 _x1 _x7 _x14 t _x18
  have h2 : ¬ p false 0 4 := fun t => c4853 h h0 t _x3 _x2 _x1
  have h3 : ¬ p false 0 5 := fun t => c366 h t _x3 _x18 _x11 _x7 _x14
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c1779 h h2 _x9 _x13 t h3 _x10 _x17 h1)
  have h5 : p false 3 4 := Classical.byContradiction (fun t => c1784 h h2 _x9 _x13 t h3 _x10 _x17 h1)
  exact c152 h _x3 _x1 _x7 _x15 h4 h5
theorem c7300 (_x26 : p true 0 5) (_x27 : ¬ p true 0 6) (_x24 : p true 0 3) (_x32 : ¬ p true 1 6) (_x42 : p true 5 6) (_x31 : p true 1 5) (_x35 : ¬ p true 2 5) (_x18 : p false 3 6) (_x23 : ¬ p true 0 2) (_x1 : p false 0 1) (_x28 : ¬ p true 1 2) (_x34 : p true 2 4) (_x29 : p true 1 3) (_x30 : p true 1 4) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h1 : ¬ p true 2 3 := fun t => c119 h _x26 _x24 t _x34 _x30 _x31
  have h2 : ¬ p true 4 6 := fun t => c553 h _x26 _x24 _x29 _x30 t _x42
  have h3 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h1)
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h2)
  have h5 : p true 3 6 := Classical.byContradiction (fun t => c1606 h _x23 _x28 h1 _x35 _x27 _x32 t h2)
  have h6 : ¬ p false 0 4 := fun t => c144 h t _x1 h0 h3 _x18 h4
  have h7 : ¬ p true 0 4 := fun t => c589 h _x26 t _x30 _x29 h5 _x42
  exact c4 h h6 h7
theorem c7301 (_x10 : ¬ p false 1 5) (_x35 : ¬ p true 2 5) (_x19 : ¬ p false 4 5) (_x18 : p false 3 6) (_x28 : ¬ p true 1 2) (_x13 : ¬ p false 2 4) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h2 : ¬ p true 2 6 := fun t => c7290 h t _x28 _x13 _x29 _x9 _x17
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h2)
  have h4 : ¬ p true 0 2 := fun t => c7271 h t _x28 _x13 _x29 _x9 _x17
  have h5 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h4)
  have h6 : p false 0 1 := Classical.byContradiction (fun t => c7246 h t _x28 _x13 _x29 _x9 _x17)
  have h7 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h8 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h9 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h10 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h11 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h12 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h13 : p true 5 6 := Classical.byContradiction (fun t => c7295 h t _x10 _x35 _x19 _x18 _x28 _x13 _x29 _x9 _x17)
  have h14 : ¬ p true 1 6 := fun t => c7298 h t h13 h12 _x35 h1 _x18 h2 h5 h6 _x28 h8 h9 _x29 h10 h11
  have h15 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h14)
  have h16 : ¬ p false 0 3 := fun t => c7299 h t h15 _x10 h0 _x18 h3 h5 h6 h7 _x13 _x9 _x17
  have h17 : p true 0 3 := Classical.byContradiction (fun t => c3 h h16 t)
  have h18 : ¬ p true 0 6 := fun t => c551 h t h17 _x29 h10 h1 h13
  have h19 : ¬ p true 0 5 := fun t => c7300 h t h18 h17 h14 h13 h12 _x35 _x18 h4 h6 _x28 h8 _x29 h10
  have h20 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h19)
  have h21 : ¬ p false 1 3 := fun t => c374 h h9 h20 h0 h7 t _x18
  exact c7291 h h20 h15 h21 h16 h0 _x18 h6 h7 _x13 h9 _x9 _x17
theorem c7302 (_x35 : ¬ p true 2 5) (_x19 : ¬ p false 4 5) (_x18 : p false 3 6) (_x28 : ¬ p true 1 2) (_x13 : ¬ p false 2 4) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : ¬ p true 2 6 := fun t => c7290 h t _x28 _x13 _x29 _x9 _x17
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h0)
  have h2 : ¬ p true 0 2 := fun t => c7271 h t _x28 _x13 _x29 _x9 _x17
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h2)
  have h4 : p false 0 1 := Classical.byContradiction (fun t => c7246 h t _x28 _x13 _x29 _x9 _x17)
  have h5 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h7 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h8 : p false 1 5 := Classical.byContradiction (fun t => c7301 h t _x35 _x19 _x18 _x28 _x13 _x29 _x9 _x17)
  have h9 : ¬ p false 2 3 := fun t => c286 h h6 h4 h8 h7 t _x18
  have h10 : ¬ p false 0 3 := fun t => c288 h t h4 h8 h7 h1 _x18
  have h11 : ¬ p false 1 3 := fun t => c330 h h6 h3 h7 h8 t _x18
  have h12 : p false 4 6 := Classical.byContradiction (fun t => c7210 h h9 h10 h8 h3 _x19 t h7 h5 _x13 h6 _x9 _x17)
  have h13 : p false 0 4 := Classical.byContradiction (fun t => c1636 h h10 h11 h9 _x17 t _x9 _x13 _x19)
  exact c408 h h13 h4 h8 h7 h1 h12
theorem c7303 (_x3 : ¬ p false 0 3) (_x10 : p false 1 5) (_x19 : ¬ p false 4 5) (_x18 : p false 3 6) (_x28 : ¬ p true 1 2) (_x13 : ¬ p false 2 4) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c7302 h t _x19 _x18 _x28 _x13 _x29 _x9 _x17)
  have h1 : ¬ p true 2 6 := fun t => c7290 h t _x28 _x13 _x29 _x9 _x17
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h1)
  have h3 : ¬ p true 0 2 := fun t => c7271 h t _x28 _x13 _x29 _x9 _x17
  have h4 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h3)
  have h5 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h8 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h9 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h10 : ¬ p true 0 5 := fun t => c111 h t h9 _x29 h8 h6 h0
  have h11 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h10)
  have h12 : ¬ p false 1 3 := fun t => c342 h h11 h4 h2 _x18 t _x10
  have h13 : ¬ p false 2 3 := fun t => c370 h h7 h11 _x10 h5 t _x18
  have h14 : p false 4 6 := Classical.byContradiction (fun t => c2235 h h12 h13 _x3 _x13 t _x19 _x9 _x10 h4 h5 h7)
  have h15 : p false 0 4 := Classical.byContradiction (fun t => c1636 h _x3 h12 h13 _x17 t _x9 _x13 _x19)
  exact c488 h h11 h15 h14 h2 h5 _x10
theorem c7304 (_x10 : p false 1 5) (_x19 : ¬ p false 4 5) (_x18 : p false 3 6) (_x28 : ¬ p true 1 2) (_x13 : ¬ p false 2 4) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : ¬ p true 2 6 := fun t => c7290 h t _x28 _x13 _x29 _x9 _x17
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h0)
  have h2 : ¬ p true 0 2 := fun t => c7271 h t _x28 _x13 _x29 _x9 _x17
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h2)
  have h4 : p false 0 1 := Classical.byContradiction (fun t => c7246 h t _x28 _x13 _x29 _x9 _x17)
  have h5 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h7 : p false 0 3 := Classical.byContradiction (fun t => c7303 h t _x10 _x19 _x18 _x28 _x13 _x29 _x9 _x17)
  have h8 : ¬ p false 5 6 := fun t => c316 h h7 h3 h5 _x10 t _x18
  have h9 : ¬ p false 0 4 := fun t => c4853 h h6 t h7 h3 h4
  have h10 : ¬ p false 2 5 := fun t => c288 h h7 h4 _x10 t h1 _x18
  have h11 : ¬ p false 0 5 := fun t => c368 h t h7 _x18 h1 h5 _x10
  have h12 : p false 4 6 := Classical.byContradiction (fun t => c1778 h h9 _x9 _x13 t h11 h10 _x17 h8)
  have h13 : p false 3 4 := Classical.byContradiction (fun t => c1783 h h9 _x9 _x13 t h11 h10 _x17 h8)
  exact c152 h h7 h4 h5 h1 h12 h13
theorem c7305 (_x5 : ¬ p false 0 5) (_x16 : ¬ p false 3 4) (_x4 : ¬ p false 0 4) (_x3 : p false 0 3) (_x10 : ¬ p false 1 5) (_x18 : p false 3 6) (_x1 : p false 0 1) (_x7 : p false 1 2) (_x13 : ¬ p false 2 4) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 2 5 := Classical.byContradiction (fun t => c1786 h _x4 _x9 _x13 _x16 _x5 _x10 t _x17)
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c1784 h _x4 _x9 _x13 _x16 _x5 _x10 _x17 t)
  exact c268 h _x3 _x1 _x7 h0 h1 _x18
theorem c7306 (_x14 : p false 2 5) (_x37 : p true 3 4) (_x3 : p false 0 3) (_x19 : ¬ p false 4 5) (_x18 : p false 3 6) (_x28 : ¬ p true 1 2) (_x13 : ¬ p false 2 4) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : ¬ p false 1 5 := fun t => c7304 h t _x19 _x18 _x28 _x13 _x29 _x9 _x17
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c7302 h t _x19 _x18 _x28 _x13 _x29 _x9 _x17)
  have h2 : ¬ p true 2 6 := fun t => c7290 h t _x28 _x13 _x29 _x9 _x17
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h2)
  have h4 : ¬ p true 0 2 := fun t => c7271 h t _x28 _x13 _x29 _x9 _x17
  have h5 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h4)
  have h6 : p false 0 1 := Classical.byContradiction (fun t => c7246 h t _x28 _x13 _x29 _x9 _x17)
  have h7 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h8 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h9 : ¬ p false 5 6 := fun t => c268 h _x3 h6 h7 _x14 t _x18
  have h10 : ¬ p false 1 6 := fun t => c7299 h _x3 t h0 _x14 _x18 h3 h5 h6 h7 _x13 _x9 _x17
  have h11 : p true 5 6 := Classical.byContradiction (fun t => c21 h h9 t)
  have h12 : p true 1 6 := Classical.byContradiction (fun t => c11 h h10 t)
  exact c803 h h12 _x29 _x37 h8 h1 h11
theorem c7307 (_x33 : p true 2 3) (_x37 : p true 3 4) (_x35 : p true 2 5) (_x38 : p true 3 5) (_x29 : p true 1 3) (_x40 : p true 4 5) (_x34 : p true 2 4) (_x30 : p true 1 4) (_x36 : ¬ p true 2 6) (_x31 : p true 1 5) : False := by
  have h0 : p true 4 6 := Classical.byContradiction (fun t => c3173 h _x38 _x34 _x29 _x30 _x33 _x37 _x31 _x40 _x36 t _x35)
  exact c3104 h _x33 _x37 _x31 _x38 _x34 _x30 _x40 h0 _x35 _x29
theorem c7308 (_x16 : ¬ p false 3 4) (_x3 : p false 0 3) (_x19 : ¬ p false 4 5) (_x18 : p false 3 6) (_x28 : ¬ p true 1 2) (_x13 : ¬ p false 2 4) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h1 : ¬ p true 0 2 := fun t => c7271 h t _x28 _x13 _x29 _x9 _x17
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h1)
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c7246 h t _x28 _x13 _x29 _x9 _x17)
  have h4 : ¬ p false 0 4 := fun t => c4853 h h0 t _x3 h2 h3
  have h5 : ¬ p false 1 5 := fun t => c7304 h t _x19 _x18 _x28 _x13 _x29 _x9 _x17
  have h6 : p true 1 5 := Classical.byContradiction (fun t => c10 h h5 t)
  have h7 : p true 2 5 := Classical.byContradiction (fun t => c7302 h t _x19 _x18 _x28 _x13 _x29 _x9 _x17)
  have h8 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h9 : ¬ p true 2 6 := fun t => c7290 h t _x28 _x13 _x29 _x9 _x17
  have h10 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h11 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h12 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h13 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h14 : p false 0 5 := Classical.byContradiction (fun t => c7305 h t _x16 h4 _x3 h5 _x18 h3 h10 _x13 _x9 _x17)
  have h15 : ¬ p false 2 5 := fun t => c7306 h t h13 _x3 _x19 _x18 _x28 _x13 _x29 _x9 _x17
  have h16 : p false 5 6 := Classical.byContradiction (fun t => c1782 h h4 _x9 _x13 _x16 h5 h15 _x17 t)
  have h17 : ¬ p false 2 3 := fun t => c264 h h14 h3 h10 t _x18 h16
  have h18 : p true 2 3 := Classical.byContradiction (fun t => c12 h h17 t)
  exact c7307 h h18 h13 h7 h12 _x29 h8 h0 h11 h9 h6
theorem c7309 (_x3 : p false 0 3) (_x19 : ¬ p false 4 5) (_x18 : p false 3 6) (_x28 : ¬ p true 1 2) (_x13 : ¬ p false 2 4) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : ¬ p false 1 5 := fun t => c7304 h t _x19 _x18 _x28 _x13 _x29 _x9 _x17
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h h0 t)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c7302 h t _x19 _x18 _x28 _x13 _x29 _x9 _x17)
  have h3 : ¬ p true 2 6 := fun t => c7290 h t _x28 _x13 _x29 _x9 _x17
  have h4 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h3)
  have h5 : ¬ p true 0 2 := fun t => c7271 h t _x28 _x13 _x29 _x9 _x17
  have h6 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h5)
  have h7 : p false 0 1 := Classical.byContradiction (fun t => c7246 h t _x28 _x13 _x29 _x9 _x17)
  have h8 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h9 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h10 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h11 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h12 : ¬ p false 0 4 := fun t => c4853 h h9 t _x3 h6 h7
  have h13 : p true 0 4 := Classical.byContradiction (fun t => c4 h h12 t)
  have h14 : ¬ p true 0 1 := fun t => c43 h h13 t _x29 h11 h2 h9
  have h15 : ¬ p true 0 3 := fun t => c113 h h13 t _x29 h1 h2 h9
  have h16 : p false 3 4 := Classical.byContradiction (fun t => c7308 h t _x3 _x19 _x18 _x28 _x13 _x29 _x9 _x17)
  have h17 : ¬ p false 4 6 := fun t => c152 h _x3 h7 h8 h4 t h16
  have h18 : p true 4 6 := Classical.byContradiction (fun t => c20 h h17 t)
  have h19 : ¬ p true 1 6 := fun t => c811 h t _x29 h11 h2 h9 h18
  have h20 : ¬ p true 3 6 := fun t => c823 h h1 _x29 t h18 h9 h2
  have h21 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h19)
  have h22 : ¬ p false 2 5 := fun t => c7299 h _x3 h21 h0 t _x18 h4 h6 h7 h8 _x13 _x9 _x17
  have h23 : p false 0 5 := Classical.byContradiction (fun t => c1781 h h12 _x9 _x13 h17 t h0 h22 _x17)
  have h24 : p false 5 6 := Classical.byContradiction (fun t => c1777 h h12 _x9 _x13 h17 h0 h22 _x17 t)
  have h25 : ¬ p false 2 3 := fun t => c264 h h23 h7 h8 t _x18 h24
  have h26 : p true 2 3 := Classical.byContradiction (fun t => c12 h h25 t)
  have h27 : ¬ p true 5 6 := fun t => c797 h h10 _x29 h26 h2 t h18
  exact c3771 h h5 h15 h14 h3 h1 h20 h26 _x29 h9 h19 h27
theorem c7310 (_x19 : ¬ p false 4 5) (_x18 : p false 3 6) (_x28 : ¬ p true 1 2) (_x13 : ¬ p false 2 4) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : ¬ p true 2 6 := fun t => c7290 h t _x28 _x13 _x29 _x9 _x17
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h0)
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c7246 h t _x28 _x13 _x29 _x9 _x17)
  have h3 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h4 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h8 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h9 : p true 2 5 := Classical.byContradiction (fun t => c7302 h t _x19 _x18 _x28 _x13 _x29 _x9 _x17)
  have h10 : ¬ p false 1 5 := fun t => c7304 h t _x19 _x18 _x28 _x13 _x29 _x9 _x17
  have h11 : p true 1 5 := Classical.byContradiction (fun t => c10 h h10 t)
  have h12 : ¬ p false 0 3 := fun t => c7309 h t _x19 _x18 _x28 _x13 _x29 _x9 _x17
  have h13 : p true 0 3 := Classical.byContradiction (fun t => c3 h h12 t)
  have h14 : ¬ p true 0 5 := fun t => c111 h t h13 _x29 h6 h4 h9
  have h15 : ¬ p true 0 4 := fun t => c113 h t h13 _x29 h11 h9 h4
  have h16 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h14)
  have h17 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h15)
  have h18 : ¬ p false 3 4 := fun t => c150 h h17 h2 h3 h1 _x18 t
  have h19 : p true 3 4 := Classical.byContradiction (fun t => c16 h h18 t)
  have h20 : ¬ p true 2 3 := fun t => c7307 h t h19 h9 h7 _x29 h8 h4 h6 h0 h11
  have h21 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h20)
  have h22 : ¬ p false 5 6 := fun t => c264 h h16 h2 h3 h21 _x18 t
  have h23 : ¬ p false 4 6 := fun t => c144 h h17 h2 h3 h21 _x18 t
  have h24 : p true 5 6 := Classical.byContradiction (fun t => c21 h h22 t)
  have h25 : p false 2 5 := Classical.byContradiction (fun t => c1762 h _x9 _x13 h18 h23 h10 t _x17 h22)
  have h26 : ¬ p true 1 6 := fun t => c803 h t _x29 h19 h4 h9 h24
  have h27 : ¬ p false 1 3 := fun t => c374 h h5 h16 h25 h3 t _x18
  have h28 : ¬ p false 1 6 := fun t => c7291 h h16 t h27 h12 h25 _x18 h2 h3 _x13 h5 _x9 _x17
  exact c11 h h28 h26
theorem c7311 (_x24 : p true 0 3) (_x12 : p false 2 3) (_x35 : p true 2 5) (_x10 : ¬ p false 1 5) (_x18 : p false 3 6) (_x28 : ¬ p true 1 2) (_x13 : ¬ p false 2 4) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c7310 h t _x18 _x28 _x13 _x29 _x9 _x17)
  have h2 : ¬ p true 2 6 := fun t => c7290 h t _x28 _x13 _x29 _x9 _x17
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h2)
  have h4 : ¬ p true 0 2 := fun t => c7271 h t _x28 _x13 _x29 _x9 _x17
  have h5 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h4)
  have h6 : p false 0 1 := Classical.byContradiction (fun t => c7246 h t _x28 _x13 _x29 _x9 _x17)
  have h7 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h8 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h9 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h10 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h11 : ¬ p true 0 5 := fun t => c111 h t _x24 _x29 h10 h8 _x35
  have h12 : ¬ p true 0 4 := fun t => c113 h t _x24 _x29 h0 _x35 h8
  have h13 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h11)
  have h14 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h12)
  have h15 : ¬ p false 4 6 := fun t => c390 h h13 h6 h7 h3 t h1
  have h16 : ¬ p false 3 4 := fun t => c658 h h13 h5 h3 _x18 t h1
  have h17 : ¬ p false 5 6 := fun t => c264 h h13 h6 h7 _x12 _x18 t
  have h18 : ¬ p false 2 5 := fun t => c722 h h9 h14 h1 t _x12 _x18
  exact c1762 h _x9 _x13 h16 h15 _x10 h18 _x17 h17
theorem c7312 (_x16 : ¬ p false 3 4) (_x14 : ¬ p false 2 5) (_x4 : ¬ p false 0 4) (_x3 : p false 0 3) (_x12 : p false 2 3) (_x10 : ¬ p false 1 5) (_x18 : p false 3 6) (_x1 : p false 0 1) (_x7 : p false 1 2) (_x13 : ¬ p false 2 4) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 0 5 := Classical.byContradiction (fun t => c7305 h t _x16 _x4 _x3 _x10 _x18 _x1 _x7 _x13 _x9 _x17)
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c1782 h _x4 _x9 _x13 _x16 _x10 _x14 _x17 t)
  exact c264 h h0 _x1 _x7 _x12 _x18 h1
theorem c7313 (_x14 : ¬ p false 2 5) (_x3 : p false 0 3) (_x12 : p false 2 3) (_x10 : ¬ p false 1 5) (_x19 : p false 4 5) (_x18 : p false 3 6) (_x15 : p false 2 6) (_x2 : p false 0 2) (_x1 : p false 0 1) (_x7 : p false 1 2) (_x13 : ¬ p false 2 4) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h1 : ¬ p false 0 4 := fun t => c4853 h h0 t _x3 _x2 _x1
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c7312 h t _x14 h1 _x3 _x12 _x10 _x18 _x1 _x7 _x13 _x9 _x17)
  have h3 : ¬ p false 4 6 := fun t => c152 h _x3 _x1 _x7 _x15 t h2
  have h4 : ¬ p false 0 5 := fun t => c658 h t _x2 _x15 _x18 h2 _x19
  exact c1781 h h1 _x9 _x13 h3 h4 _x10 _x14 _x17
theorem c7314 (_x12 : p false 2 3) (_x35 : p true 2 5) (_x10 : ¬ p false 1 5) (_x18 : p false 3 6) (_x28 : ¬ p true 1 2) (_x13 : ¬ p false 2 4) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c7310 h t _x18 _x28 _x13 _x29 _x9 _x17)
  have h1 : ¬ p true 2 6 := fun t => c7290 h t _x28 _x13 _x29 _x9 _x17
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h1)
  have h3 : ¬ p true 0 2 := fun t => c7271 h t _x28 _x13 _x29 _x9 _x17
  have h4 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h3)
  have h5 : p false 0 1 := Classical.byContradiction (fun t => c7246 h t _x28 _x13 _x29 _x9 _x17)
  have h6 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h7 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h9 : ¬ p true 0 3 := fun t => c7311 h t _x12 _x35 _x10 _x18 _x28 _x13 _x29 _x9 _x17
  have h10 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h9)
  have h11 : p false 2 5 := Classical.byContradiction (fun t => c7313 h t h10 _x12 _x10 h0 _x18 h2 h4 h5 h6 _x13 _x9 _x17)
  have h12 : ¬ p false 5 6 := fun t => c268 h h10 h5 h6 h11 t _x18
  have h13 : ¬ p false 1 6 := fun t => c7299 h h10 t _x10 h11 _x18 h2 h4 h5 h6 _x13 _x9 _x17
  have h14 : ¬ p false 3 4 := fun t => c650 h h8 h4 h11 h0 t _x18
  have h15 : p true 5 6 := Classical.byContradiction (fun t => c21 h h12 t)
  have h16 : p true 1 6 := Classical.byContradiction (fun t => c11 h h13 t)
  have h17 : p true 3 4 := Classical.byContradiction (fun t => c16 h h14 t)
  exact c803 h h16 _x29 h17 h7 _x35 h15
theorem c7315 (_x3 : p false 0 3) (_x33 : p true 2 3) (_x35 : p true 2 5) (_x31 : p true 1 5) (_x19 : p false 4 5) (_x18 : p false 3 6) (_x36 : ¬ p true 2 6) (_x23 : ¬ p true 0 2) (_x1 : p false 0 1) (_x7 : p false 1 2) (_x34 : p true 2 4) (_x29 : p true 1 3) (_x30 : p true 1 4) (_x38 : p true 3 5) : False := by
  have h0 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h2 : ¬ p false 0 4 := fun t => c4853 h _x34 t _x3 h1 _x1
  have h3 : p true 0 4 := Classical.byContradiction (fun t => c4 h h2 t)
  have h4 : ¬ p true 0 1 := fun t => c43 h h3 t _x29 _x38 _x35 _x34
  have h5 : ¬ p true 0 5 := fun t => c6381 h t _x31 h0 _x18 h3 _x1 _x3 _x35 _x33 _x29
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h5)
  have h7 : ¬ p false 4 6 := fun t => c390 h h6 _x1 _x7 h0 t _x19
  have h8 : p true 4 6 := Classical.byContradiction (fun t => c20 h h7 t)
  have h9 : ¬ p true 1 6 := fun t => c811 h t _x29 _x38 _x35 _x34 h8
  have h10 : ¬ p true 3 6 := fun t => c823 h _x31 _x29 t h8 _x34 _x35
  have h11 : ¬ p true 5 6 := fun t => c797 h _x30 _x29 _x33 _x35 t h8
  exact c3610 h h5 _x23 h4 _x30 h10 h9 _x31 _x33 h11 _x36 _x35
theorem c7316 (_x35 : p true 2 5) (_x10 : ¬ p false 1 5) (_x18 : p false 3 6) (_x28 : ¬ p true 1 2) (_x13 : ¬ p false 2 4) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c7310 h t _x18 _x28 _x13 _x29 _x9 _x17)
  have h2 : ¬ p true 2 6 := fun t => c7290 h t _x28 _x13 _x29 _x9 _x17
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h2)
  have h4 : ¬ p true 0 2 := fun t => c7271 h t _x28 _x13 _x29 _x9 _x17
  have h5 : p false 0 1 := Classical.byContradiction (fun t => c7246 h t _x28 _x13 _x29 _x9 _x17)
  have h6 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h7 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h8 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h9 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h10 : ¬ p false 2 3 := fun t => c7314 h t _x35 _x10 _x18 _x28 _x13 _x29 _x9 _x17
  have h11 : p true 2 3 := Classical.byContradiction (fun t => c12 h h10 t)
  have h12 : ¬ p false 0 3 := fun t => c7315 h t h11 _x35 h0 h1 _x18 h2 h4 h5 h6 h7 _x29 h8 h9
  have h13 : p true 0 3 := Classical.byContradiction (fun t => c3 h h12 t)
  have h14 : ¬ p true 0 5 := fun t => c111 h t h13 _x29 h8 h7 _x35
  have h15 : ¬ p true 0 4 := fun t => c113 h t h13 _x29 h0 _x35 h7
  have h16 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h14)
  have h17 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h15)
  have h18 : ¬ p false 4 6 := fun t => c390 h h16 h5 h6 h3 t h1
  have h19 : ¬ p false 5 6 := fun t => c392 h h17 h5 h6 h3 t h1
  have h20 : p true 4 6 := Classical.byContradiction (fun t => c20 h h18 t)
  have h21 : p true 5 6 := Classical.byContradiction (fun t => c21 h h19 t)
  exact c797 h h8 _x29 h11 _x35 h21 h20
theorem c7317 (_x33 : p true 2 3) (_x10 : ¬ p false 1 5) (_x18 : p false 3 6) (_x28 : ¬ p true 1 2) (_x13 : ¬ p false 2 4) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c7246 h t _x28 _x13 _x29 _x9 _x17)
  have h2 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c7310 h t _x18 _x28 _x13 _x29 _x9 _x17)
  have h4 : ¬ p true 2 5 := fun t => c7316 h t _x10 _x18 _x28 _x13 _x29 _x9 _x17
  have h5 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h4)
  have h6 : ¬ p false 4 6 := fun t => c386 h h0 h1 h2 h5 h3 t
  have h7 : p true 4 6 := Classical.byContradiction (fun t => c20 h h6 t)
  have h8 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h9 : ¬ p true 2 6 := fun t => c7290 h t _x28 _x13 _x29 _x9 _x17
  have h10 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h9)
  have h11 : ¬ p true 0 2 := fun t => c7271 h t _x28 _x13 _x29 _x9 _x17
  have h12 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h11)
  have h13 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h14 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h15 : ¬ p true 1 6 := fun t => c855 h t h8 h14 _x33 h13 h7
  have h16 : ¬ p true 5 6 := fun t => c793 h h8 _x29 _x33 h13 h7 t
  have h17 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h15)
  have h18 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h16)
  have h19 : ¬ p false 0 4 := fun t => c484 h h0 t h3 h5 h2 h17
  have h20 : ¬ p false 0 3 := fun t => c7299 h t h17 _x10 h5 _x18 h10 h12 h1 h2 _x13 _x9 _x17
  have h21 : ¬ p false 1 3 := fun t => c284 h h12 h1 t _x18 h18 h5
  have h22 : p true 0 4 := Classical.byContradiction (fun t => c4 h h19 t)
  have h23 : ¬ p false 0 5 := fun t => c7291 h t h17 h21 h20 h5 _x18 h1 h2 _x13 h0 _x9 _x17
  have h24 : ¬ p true 0 5 := fun t => c137 h t h22 h13 _x33 _x29 h8
  exact c5 h h23 h24
theorem c7318 (_x24 : p true 0 3) (_x25 : p true 0 4) (_x33 : ¬ p true 2 3) (_x41 : p true 4 6) (_x35 : ¬ p true 2 5) (_x31 : p true 1 5) (_x18 : p false 3 6) (_x23 : ¬ p true 0 2) (_x1 : p false 0 1) (_x28 : ¬ p true 1 2) (_x29 : p true 1 3) (_x30 : p true 1 4) (_x38 : p true 3 5) : False := by
  have h0 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h1 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h2 : ¬ p true 5 6 := fun t => c557 h _x25 _x24 _x29 _x31 t _x41
  have h3 : ¬ p true 0 6 := fun t => c571 h t _x24 _x38 _x31 _x30 _x41
  have h4 : ¬ p true 1 6 := fun t => c573 h _x25 _x24 _x38 _x31 t _x41
  have h5 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h2)
  have h6 : ¬ p true 0 5 := fun t => c7292 h h3 _x33 t h4 _x24 h2 _x31 _x35 _x23 _x28 _x30
  have h7 : ¬ p false 0 5 := fun t => c264 h t _x1 h1 h0 _x18 h5
  exact c5 h h7 h6
theorem c7319 (_x10 : ¬ p false 1 5) (_x18 : p false 3 6) (_x28 : ¬ p true 1 2) (_x13 : ¬ p false 2 4) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c7310 h t _x18 _x28 _x13 _x29 _x9 _x17)
  have h1 : ¬ p true 2 6 := fun t => c7290 h t _x28 _x13 _x29 _x9 _x17
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h1)
  have h3 : ¬ p true 0 2 := fun t => c7271 h t _x28 _x13 _x29 _x9 _x17
  have h4 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h3)
  have h5 : p false 0 1 := Classical.byContradiction (fun t => c7246 h t _x28 _x13 _x29 _x9 _x17)
  have h6 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h8 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h9 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h10 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h11 : ¬ p true 2 5 := fun t => c7316 h t _x10 _x18 _x28 _x13 _x29 _x9 _x17
  have h12 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h11)
  have h13 : ¬ p false 4 6 := fun t => c386 h h7 h5 h6 h12 h0 t
  have h14 : ¬ p false 3 4 := fun t => c650 h h7 h4 h12 h0 t _x18
  have h15 : p true 4 6 := Classical.byContradiction (fun t => c20 h h13 t)
  have h16 : p true 3 4 := Classical.byContradiction (fun t => c16 h h14 t)
  have h17 : ¬ p true 2 3 := fun t => c7317 h t _x10 _x18 _x28 _x13 _x29 _x9 _x17
  have h18 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h17)
  have h19 : ¬ p false 0 4 := fun t => c722 h h7 t h0 h12 h18 _x18
  have h20 : p true 0 4 := Classical.byContradiction (fun t => c4 h h19 t)
  have h21 : ¬ p true 0 3 := fun t => c7318 h t h20 h17 h15 h11 h10 _x18 h3 h5 _x28 _x29 h8 h9
  have h22 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h21)
  have h23 : ¬ p false 5 6 := fun t => c268 h h22 h5 h6 h12 t _x18
  have h24 : ¬ p false 1 6 := fun t => c7299 h h22 t _x10 h12 _x18 h2 h4 h5 h6 _x13 _x9 _x17
  have h25 : p true 5 6 := Classical.byContradiction (fun t => c21 h h23 t)
  have h26 : p true 1 6 := Classical.byContradiction (fun t => c11 h h24 t)
  have h27 : ¬ p true 0 6 := fun t => c587 h t h20 h8 _x29 h9 h25
  have h28 : ¬ p true 0 1 := fun t => c509 h h20 t _x29 h9 h25 h15
  have h29 : ¬ p true 0 5 := fun t => c597 h t h20 h16 _x29 h26 h25
  exact c949 h h28 h21 h29 h27 _x28 h17 h11 h1
theorem c7320 (_x12 : p false 2 3) (_x4 : ¬ p false 0 4) (_x20 : ¬ p false 4 6) (_x10 : p false 1 5) (_x18 : p false 3 6) (_x2 : p false 0 2) (_x1 : p false 0 1) (_x7 : p false 1 2) (_x13 : ¬ p false 2 4) (_x6 : p false 0 6) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : ¬ p false 5 6 := fun t => c296 h _x2 _x1 _x10 t _x18 _x12
  have h1 : ¬ p false 0 5 := fun t => c370 h _x6 t _x10 _x7 _x12 _x18
  have h2 : ¬ p false 2 5 := fun t => c286 h _x6 _x1 _x10 t _x12 _x18
  exact c1778 h _x4 _x9 _x13 _x20 h1 h2 _x17 h0
theorem c7321 (_x14 : p false 2 5) (_x12 : ¬ p false 2 3) (_x4 : ¬ p false 0 4) (_x20 : ¬ p false 4 6) (_x10 : p false 1 5) (_x18 : p false 3 6) (_x15 : p false 2 6) (_x2 : p false 0 2) (_x1 : p false 0 1) (_x13 : ¬ p false 2 4) (_x6 : p false 0 6) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : ¬ p false 0 3 := fun t => c288 h t _x1 _x10 _x14 _x15 _x18
  have h1 : ¬ p false 1 3 := fun t => c330 h _x6 _x2 _x14 _x10 t _x18
  exact c1635 h h0 h1 _x12 _x17 _x4 _x9 _x13 _x20
theorem c7322 (_x18 : p false 3 6) (_x28 : ¬ p true 1 2) (_x13 : ¬ p false 2 4) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : ¬ p true 2 6 := fun t => c7290 h t _x28 _x13 _x29 _x9 _x17
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h0)
  have h2 : ¬ p true 0 2 := fun t => c7271 h t _x28 _x13 _x29 _x9 _x17
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h2)
  have h4 : p false 0 1 := Classical.byContradiction (fun t => c7246 h t _x28 _x13 _x29 _x9 _x17)
  have h5 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h8 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h9 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h10 : p false 4 5 := Classical.byContradiction (fun t => c7310 h t _x18 _x28 _x13 _x29 _x9 _x17)
  have h11 : p false 1 5 := Classical.byContradiction (fun t => c7319 h t _x18 _x28 _x13 _x29 _x9 _x17)
  have h12 : ¬ p false 4 6 := fun t => c434 h h7 h3 h5 h11 h10 t
  have h13 : ¬ p false 0 4 := fun t => c482 h h7 t h10 h11 h5 h1
  have h14 : p true 4 6 := Classical.byContradiction (fun t => c20 h h12 t)
  have h15 : p true 0 4 := Classical.byContradiction (fun t => c4 h h13 t)
  have h16 : ¬ p false 2 3 := fun t => c7320 h t h13 h12 h11 _x18 h3 h4 h5 _x13 h7 _x9 _x17
  have h17 : p true 2 3 := Classical.byContradiction (fun t => c12 h h16 t)
  have h18 : ¬ p false 2 5 := fun t => c7321 h t h16 h13 h12 h11 _x18 h1 h3 h4 _x13 h7 _x9 _x17
  have h19 : p true 2 5 := Classical.byContradiction (fun t => c14 h h18 t)
  have h20 : ¬ p true 1 6 := fun t => c811 h t _x29 h9 h19 h6 h14
  have h21 : ¬ p true 0 5 := fun t => c133 h t h15 h8 _x29 h17 h19
  have h22 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h20)
  have h23 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h21)
  have h24 : ¬ p false 1 3 := fun t => c342 h h23 h3 h1 _x18 t h11
  have h25 : ¬ p false 0 3 := fun t => c368 h h23 t _x18 h1 h5 h11
  exact c6182 h _x9 h25 h1 h13 h22 h24 h23 h12 h4 h16 _x17
theorem c7323 (_x20 : ¬ p false 4 6) (_x12 : ¬ p false 2 3) (_x4 : ¬ p false 0 4) (_x10 : p false 1 5) (_x28 : ¬ p true 1 2) (_x13 : ¬ p false 2 4) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h1 : ¬ p false 3 6 := fun t => c7322 h t _x28 _x13 _x29 _x9 _x17
  have h2 : ¬ p true 2 6 := fun t => c7290 h t _x28 _x13 _x29 _x9 _x17
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h2)
  have h4 : ¬ p true 0 2 := fun t => c7271 h t _x28 _x13 _x29 _x9 _x17
  have h5 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h4)
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h8 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h9 : p false 1 3 := Classical.byContradiction (fun t => c1615 h t _x12 _x17 h1 _x4 _x9 _x13 _x20)
  have h10 : p false 0 3 := Classical.byContradiction (fun t => c1620 h t _x12 _x17 h1 _x4 _x9 _x13 _x20)
  have h11 : ¬ p false 5 6 := fun t => c344 h h10 h5 h3 t _x10 h9
  have h12 : ¬ p false 2 5 := fun t => c350 h h6 h10 h9 _x10 t h3
  have h13 : p true 5 6 := Classical.byContradiction (fun t => c21 h h11 t)
  have h14 : p true 2 5 := Classical.byContradiction (fun t => c14 h h12 t)
  exact c797 h h7 _x29 h0 h14 h13 h8
theorem c7324 (_x12 : ¬ p false 2 3) (_x4 : ¬ p false 0 4) (_x10 : p false 1 5) (_x28 : ¬ p true 1 2) (_x13 : ¬ p false 2 4) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : ¬ p false 3 6 := fun t => c7322 h t _x28 _x13 _x29 _x9 _x17
  have h1 : p true 3 6 := Classical.byContradiction (fun t => c18 h h0 t)
  have h2 : ¬ p true 2 6 := fun t => c7290 h t _x28 _x13 _x29 _x9 _x17
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h2)
  have h4 : ¬ p true 0 2 := fun t => c7271 h t _x28 _x13 _x29 _x9 _x17
  have h5 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h4)
  have h6 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h7 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h9 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h10 : p false 4 6 := Classical.byContradiction (fun t => c7323 h t _x12 _x4 _x10 _x28 _x13 _x29 _x9 _x17)
  have h11 : ¬ p false 4 5 := fun t => c434 h h8 h5 h6 _x10 t h10
  have h12 : p false 1 3 := Classical.byContradiction (fun t => c1616 h t _x12 _x17 h0 _x4 _x9 _x13 h11)
  have h13 : p false 0 3 := Classical.byContradiction (fun t => c1621 h t _x12 _x17 h0 _x4 _x9 _x13 h11)
  have h14 : ¬ p false 5 6 := fun t => c344 h h13 h5 h3 t _x10 h12
  have h15 : ¬ p false 2 5 := fun t => c350 h h8 h13 h12 _x10 t h3
  have h16 : p true 5 6 := Classical.byContradiction (fun t => c21 h h14 t)
  have h17 : p true 2 5 := Classical.byContradiction (fun t => c14 h h15 t)
  exact c825 h h9 _x29 h1 h16 h17 h7
theorem c7325 (_x21 : p false 5 6) (_x12 : p false 2 3) (_x4 : ¬ p false 0 4) (_x10 : p false 1 5) (_x18 : ¬ p false 3 6) (_x2 : p false 0 2) (_x7 : p false 1 2) (_x13 : ¬ p false 2 4) (_x6 : p false 0 6) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : ¬ p false 0 3 := fun t => c354 h _x6 t _x12 _x7 _x10 _x21
  have h1 : ¬ p false 1 3 := fun t => c322 h _x6 _x2 _x12 t _x10 _x21
  exact c7228 h _x18 h1 h0 _x10 _x2 _x4 _x7 _x13 _x6 _x9 _x17
theorem c7326 (_x20 : p false 4 6) (_x42 : p true 5 6) (_x12 : p false 2 3) (_x25 : p true 0 4) (_x10 : p false 1 5) (_x39 : p true 3 6) (_x36 : ¬ p true 2 6) (_x2 : p false 0 2) (_x1 : p false 0 1) (_x28 : ¬ p true 1 2) (_x34 : p true 2 4) (_x6 : p false 0 6) (_x29 : p true 1 3) (_x30 : p true 1 4) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 2 5 := fun t => c825 h _x30 _x29 _x39 _x42 t _x34
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h0)
  have h2 : ¬ p true 0 5 := fun t => c589 h t _x25 _x30 _x29 _x39 _x42
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : ¬ p true 0 6 := fun t => c587 h t _x25 _x30 _x29 _x38 _x42
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h6 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h7 : ¬ p false 4 5 := fun t => c434 h _x6 _x2 h6 _x10 t _x20
  have h8 : ¬ p false 3 4 := fun t => c142 h _x6 _x1 h6 _x12 t _x20
  have h9 : p true 4 5 := Classical.byContradiction (fun t => c19 h h7 t)
  have h10 : p true 3 4 := Classical.byContradiction (fun t => c16 h h8 t)
  have h11 : ¬ p true 0 1 := fun t => c513 h _x25 t _x29 _x39 _x42 h9
  have h12 : ¬ p false 1 6 := fun t => c5452 h t h3 _x10 h7 _x6 h1 h5 _x1 h6 _x12
  have h13 : p true 1 6 := Classical.byContradiction (fun t => c11 h h12 t)
  have h14 : ¬ p true 2 3 := fun t => c827 h h13 _x30 _x34 t _x38 _x42
  exact c3275 h h11 h4 _x39 _x28 h14 h10 _x36 h13 _x42 h9 _x30 h0 _x29
theorem c7327 (_x4 : ¬ p false 0 4) (_x10 : p false 1 5) (_x28 : ¬ p true 1 2) (_x13 : ¬ p false 2 4) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : ¬ p false 3 6 := fun t => c7322 h t _x28 _x13 _x29 _x9 _x17
  have h1 : p true 3 6 := Classical.byContradiction (fun t => c18 h h0 t)
  have h2 : ¬ p true 2 6 := fun t => c7290 h t _x28 _x13 _x29 _x9 _x17
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h2)
  have h4 : ¬ p true 0 2 := fun t => c7271 h t _x28 _x13 _x29 _x9 _x17
  have h5 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h4)
  have h6 : p false 0 1 := Classical.byContradiction (fun t => c7246 h t _x28 _x13 _x29 _x9 _x17)
  have h7 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h8 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h9 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h10 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h11 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h12 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h13 : p false 2 3 := Classical.byContradiction (fun t => c7324 h t _x4 _x10 _x28 _x13 _x29 _x9 _x17)
  have h14 : ¬ p false 5 6 := fun t => c7325 h t h13 _x4 _x10 h0 h5 h7 _x13 h9 _x9 _x17
  have h15 : p true 5 6 := Classical.byContradiction (fun t => c21 h h14 t)
  have h16 : ¬ p true 0 6 := fun t => c587 h t h12 h10 _x29 h11 h15
  have h17 : ¬ p true 0 5 := fun t => c589 h t h12 h10 _x29 h1 h15
  have h18 : ¬ p true 2 5 := fun t => c825 h h10 _x29 h1 h15 t h8
  have h19 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h17)
  have h20 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h18)
  have h21 : ¬ p false 1 3 := fun t => c372 h h9 h19 _x10 t h13 h3
  have h22 : p false 0 3 := Classical.byContradiction (fun t => c7228 h h0 h21 t _x10 h5 _x4 h7 _x13 h9 _x9 _x17)
  have h23 : ¬ p false 4 6 := fun t => c7326 h t h15 h13 h12 _x10 h1 h2 h5 h6 _x28 h8 h9 _x29 h10 h11
  have h24 : ¬ p false 1 6 := fun t => c358 h h9 h22 h13 h20 _x10 t
  have h25 : p true 4 6 := Classical.byContradiction (fun t => c20 h h23 t)
  have h26 : p true 1 6 := Classical.byContradiction (fun t => c11 h h24 t)
  have h27 : ¬ p true 0 1 := fun t => c509 h h12 t _x29 h11 h15 h25
  have h28 : ¬ p true 2 3 := fun t => c827 h h26 h10 h8 t h11 h15
  have h29 : ¬ p true 0 3 := fun t => c577 h h12 t h11 h15 h26 h10
  exact c949 h h27 h29 h17 h16 _x28 h28 h18 h2
theorem c7328 (_x42 : p true 5 6) (_x12 : p false 2 3) (_x40 : p true 4 5) (_x4 : p false 0 4) (_x10 : p false 1 5) (_x39 : p true 3 6) (_x15 : p false 2 6) (_x1 : p false 0 1) (_x34 : p true 2 4) (_x29 : p true 1 3) (_x30 : p true 1 4) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 2 5 := fun t => c825 h _x30 _x29 _x39 _x42 t _x34
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h0)
  have h2 : ¬ p false 4 6 := fun t => c408 h _x4 _x1 _x10 h1 _x15 t
  have h3 : ¬ p false 3 4 := fun t => c58 h _x4 _x1 _x10 h1 _x12 t
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c20 h h2 t)
  have h5 : p true 3 4 := Classical.byContradiction (fun t => c16 h h3 t)
  exact c2322 h _x34 h5 _x38 _x39 _x40 h4 _x42
theorem c7329 (_x12 : p false 2 3) (_x10 : p false 1 5) (_x28 : ¬ p true 1 2) (_x13 : ¬ p false 2 4) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h1 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h2 : ¬ p true 2 6 := fun t => c7290 h t _x28 _x13 _x29 _x9 _x17
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h2)
  have h4 : p false 0 4 := Classical.byContradiction (fun t => c7327 h t _x10 _x28 _x13 _x29 _x9 _x17)
  have h5 : ¬ p false 4 5 := fun t => c482 h h0 h4 t _x10 h1 h3
  have h6 : p true 4 5 := Classical.byContradiction (fun t => c19 h h5 t)
  have h7 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h8 : ¬ p true 0 2 := fun t => c7271 h t _x28 _x13 _x29 _x9 _x17
  have h9 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h8)
  have h10 : p false 0 1 := Classical.byContradiction (fun t => c7246 h t _x28 _x13 _x29 _x9 _x17)
  have h11 : ¬ p false 0 3 := fun t => c4853 h h7 h4 t h9 h10
  have h12 : ¬ p false 3 6 := fun t => c7322 h t _x28 _x13 _x29 _x9 _x17
  have h13 : p true 3 6 := Classical.byContradiction (fun t => c18 h h12 t)
  have h14 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h15 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h16 : ¬ p true 5 6 := fun t => c7328 h t _x12 h6 h4 _x10 h13 h3 h10 h7 _x29 h14 h15
  have h17 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h16)
  have h18 : ¬ p false 4 6 := fun t => c436 h h4 h9 h1 _x10 h17 t
  have h19 : ¬ p false 1 3 := fun t => c322 h h0 h9 _x12 t _x10 h17
  exact c1622 h h11 h19 _x17 h12 _x9 _x13 h5 h18
theorem c7330 (_x10 : p false 1 5) (_x28 : ¬ p true 1 2) (_x13 : ¬ p false 2 4) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : ¬ p false 3 6 := fun t => c7322 h t _x28 _x13 _x29 _x9 _x17
  have h1 : ¬ p true 2 6 := fun t => c7290 h t _x28 _x13 _x29 _x9 _x17
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h1)
  have h3 : ¬ p true 0 2 := fun t => c7271 h t _x28 _x13 _x29 _x9 _x17
  have h4 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h3)
  have h5 : p false 0 1 := Classical.byContradiction (fun t => c7246 h t _x28 _x13 _x29 _x9 _x17)
  have h6 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h7 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h9 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h10 : p false 0 4 := Classical.byContradiction (fun t => c7327 h t _x10 _x28 _x13 _x29 _x9 _x17)
  have h11 : ¬ p false 0 3 := fun t => c4853 h h7 h10 t h4 h5
  have h12 : ¬ p false 4 5 := fun t => c482 h h8 h10 t _x10 h6 h2
  have h13 : p true 0 3 := Classical.byContradiction (fun t => c3 h h11 t)
  have h14 : ¬ p false 2 3 := fun t => c7329 h t _x10 _x28 _x13 _x29 _x9 _x17
  have h15 : p false 4 6 := Classical.byContradiction (fun t => c1617 h h11 h14 _x17 h0 _x9 _x13 h12 t)
  have h16 : ¬ p false 0 5 := fun t => c488 h t h10 h15 h2 h6 _x10
  have h17 : ¬ p false 2 5 := fun t => c408 h h10 h5 _x10 t h2 h15
  have h18 : p true 0 5 := Classical.byContradiction (fun t => c5 h h16 t)
  have h19 : p true 2 5 := Classical.byContradiction (fun t => c14 h h17 t)
  exact c111 h h18 h13 _x29 h9 h7 h19
theorem c7331 (_x12 : ¬ p false 2 3) (_x4 : p false 0 4) (_x28 : ¬ p true 1 2) (_x13 : ¬ p false 2 4) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h1 : ¬ p true 0 2 := fun t => c7271 h t _x28 _x13 _x29 _x9 _x17
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h1)
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c7246 h t _x28 _x13 _x29 _x9 _x17)
  have h4 : ¬ p false 0 3 := fun t => c4853 h h0 _x4 t h2 h3
  have h5 : p true 0 3 := Classical.byContradiction (fun t => c3 h h4 t)
  have h6 : ¬ p false 1 5 := fun t => c7330 h t _x28 _x13 _x29 _x9 _x17
  have h7 : p true 1 5 := Classical.byContradiction (fun t => c10 h h6 t)
  have h8 : ¬ p false 3 6 := fun t => c7322 h t _x28 _x13 _x29 _x9 _x17
  have h9 : p true 3 6 := Classical.byContradiction (fun t => c18 h h8 t)
  have h10 : ¬ p true 2 6 := fun t => c7290 h t _x28 _x13 _x29 _x9 _x17
  have h11 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h10)
  have h12 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h13 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h14 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h15 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h16 : ¬ p true 5 6 := fun t => c829 h h7 h13 h0 h15 h9 t
  have h17 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h16)
  have h18 : ¬ p false 4 5 := fun t => c392 h _x4 h3 h12 h11 h17 t
  have h19 : p true 4 5 := Classical.byContradiction (fun t => c19 h h18 t)
  have h20 : p false 4 6 := Classical.byContradiction (fun t => c1617 h h4 _x12 _x17 h8 _x9 _x13 h18 t)
  have h21 : ¬ p true 1 6 := fun t => c859 h t h7 h19 h0 h15 h9
  have h22 : ¬ p true 0 1 := fun t => c67 h h5 t h7 h19 h0 h15
  have h23 : ¬ p false 2 5 := fun t => c388 h _x4 h3 h12 t h17 h20
  have h24 : p true 2 5 := Classical.byContradiction (fun t => c14 h h23 t)
  have h25 : ¬ p true 4 6 := fun t => c823 h h7 _x29 h9 t h0 h24
  exact c3155 h h5 h22 h16 h14 h13 h21 h0 h7 h10 h25 h24 _x29
theorem c7332 (_x35 : p true 2 5) (_x24 : p true 0 3) (_x31 : p true 1 5) (_x39 : p true 3 6) (_x36 : ¬ p true 2 6) (_x34 : p true 2 4) (_x29 : p true 1 3) (_x30 : p true 1 4) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 5 6 := fun t => c825 h _x30 _x29 _x39 t _x35 _x34
  have h1 : ¬ p true 1 6 := fun t => c831 h t _x30 _x34 _x35 _x38 _x39
  have h2 : ¬ p true 0 1 := fun t => c49 h _x24 t _x30 _x34 _x35 _x38
  have h3 : ¬ p true 4 6 := fun t => c823 h _x31 _x29 _x39 t _x34 _x35
  exact c3155 h _x24 h2 h0 _x38 _x30 h1 _x34 _x31 _x36 h3 _x35 _x29
theorem c7333 (_x20 : p false 4 6) (_x12 : p false 2 3) (_x3 : ¬ p false 0 3) (_x4 : p false 0 4) (_x10 : ¬ p false 1 5) (_x18 : ¬ p false 3 6) (_x36 : ¬ p true 2 6) (_x1 : p false 0 1) (_x28 : ¬ p true 1 2) (_x34 : p true 2 4) (_x6 : p false 0 6) (_x29 : p true 1 3) (_x30 : p true 1 4) (_x38 : p true 3 5) : False := by
  have h0 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h2 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h3 : ¬ p true 2 5 := fun t => c7332 h t h2 h1 h0 _x36 _x34 _x29 _x30 _x38
  have h4 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h3)
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h6 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h7 : ¬ p false 3 4 := fun t => c142 h _x6 _x1 h6 _x12 t _x20
  have h8 : ¬ p false 1 3 := fun t => c156 h _x4 _x1 t _x12 h5 _x20
  have h9 : p true 3 4 := Classical.byContradiction (fun t => c16 h h7 t)
  have h10 : ¬ p false 5 6 := fun t => c388 h _x4 _x1 h6 h4 t _x20
  have h11 : p true 5 6 := Classical.byContradiction (fun t => c21 h h10 t)
  have h12 : p false 0 5 := Classical.byContradiction (fun t => c5475 h t _x10 h10 h8 h7 _x3 _x6 _x18 _x20 _x1 h6)
  have h13 : ¬ p false 1 6 := fun t => c486 h h12 _x4 _x20 t h6 h4
  have h14 : ¬ p false 4 5 := fun t => c386 h _x6 _x1 h6 h4 t _x20
  have h15 : ¬ p true 0 6 := fun t => c563 h t h2 h9 _x30 h1 h11
  have h16 : ¬ p true 2 3 := fun t => c829 h h1 _x30 _x34 t h0 h11
  have h17 : p true 1 6 := Classical.byContradiction (fun t => c11 h h13 t)
  have h18 : p true 4 5 := Classical.byContradiction (fun t => c19 h h14 t)
  exact c3276 h h15 h0 _x28 h16 _x38 h9 _x36 h17 h11 h18 _x30 h3 _x29
theorem c7334 (_x42 : p true 5 6) (_x41 : p true 4 6) (_x35 : ¬ p true 2 5) (_x24 : p true 0 3) (_x31 : p true 1 5) (_x39 : p true 3 6) (_x36 : ¬ p true 2 6) (_x28 : ¬ p true 1 2) (_x34 : p true 2 4) (_x30 : p true 1 4) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 0 5 := fun t => c583 h t _x24 _x39 _x41 _x30 _x31
  have h1 : ¬ p true 0 6 := fun t => c571 h t _x24 _x38 _x31 _x30 _x41
  have h2 : ¬ p true 2 3 := fun t => c829 h _x31 _x30 _x34 t _x39 _x42
  have h3 : ¬ p true 0 4 := fun t => c585 h t _x24 _x39 _x42 _x31 _x30
  have h4 : ¬ p true 0 1 := fun t => c525 h _x24 t _x30 _x41 _x42 _x38
  exact c944 h h4 h3 h0 h1 _x28 h2 _x35 _x36
theorem c7335 (_x4 : p false 0 4) (_x28 : ¬ p true 1 2) (_x13 : ¬ p false 2 4) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : ¬ p false 1 5 := fun t => c7330 h t _x28 _x13 _x29 _x9 _x17
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h h0 t)
  have h2 : ¬ p false 3 6 := fun t => c7322 h t _x28 _x13 _x29 _x9 _x17
  have h3 : p true 3 6 := Classical.byContradiction (fun t => c18 h h2 t)
  have h4 : ¬ p true 2 6 := fun t => c7290 h t _x28 _x13 _x29 _x9 _x17
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h4)
  have h6 : ¬ p true 0 2 := fun t => c7271 h t _x28 _x13 _x29 _x9 _x17
  have h7 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h6)
  have h8 : p false 0 1 := Classical.byContradiction (fun t => c7246 h t _x28 _x13 _x29 _x9 _x17)
  have h9 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h10 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h11 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h12 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h13 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h14 : ¬ p false 0 3 := fun t => c4853 h h10 _x4 t h7 h8
  have h15 : p true 0 3 := Classical.byContradiction (fun t => c3 h h14 t)
  have h16 : p false 2 3 := Classical.byContradiction (fun t => c7331 h t _x4 _x28 _x13 _x29 _x9 _x17)
  have h17 : ¬ p true 2 5 := fun t => c7332 h t h15 h1 h3 h4 h10 _x29 h12 h13
  have h18 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h17)
  have h19 : ¬ p false 4 6 := fun t => c7333 h t h16 h14 _x4 h0 h2 h4 h8 _x28 h10 h11 _x29 h12 h13
  have h20 : p true 4 6 := Classical.byContradiction (fun t => c20 h h19 t)
  have h21 : ¬ p true 5 6 := fun t => c7334 h t h20 h17 h15 h1 h3 h4 _x28 h10 h12 h13
  have h22 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h21)
  have h23 : ¬ p false 4 5 := fun t => c392 h _x4 h8 h9 h5 h22 t
  have h24 : ¬ p false 1 3 := fun t => c274 h h11 h8 t h16 h18 h22
  exact c1622 h h14 h24 _x17 h2 _x9 _x13 h23 h19
theorem c7336 (_x3 : ¬ p false 0 3) (_x28 : ¬ p true 1 2) (_x13 : ¬ p false 2 4) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : ¬ p false 0 4 := fun t => c7335 h t _x28 _x13 _x29 _x9 _x17
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c4 h h0 t)
  have h2 : ¬ p false 1 5 := fun t => c7330 h t _x28 _x13 _x29 _x9 _x17
  have h3 : p true 1 5 := Classical.byContradiction (fun t => c10 h h2 t)
  have h4 : ¬ p false 3 6 := fun t => c7322 h t _x28 _x13 _x29 _x9 _x17
  have h5 : p true 3 6 := Classical.byContradiction (fun t => c18 h h4 t)
  have h6 : ¬ p true 2 6 := fun t => c7290 h t _x28 _x13 _x29 _x9 _x17
  have h7 : p false 0 1 := Classical.byContradiction (fun t => c7246 h t _x28 _x13 _x29 _x9 _x17)
  have h8 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h9 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h10 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h11 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h12 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h13 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h14 : ¬ p true 2 5 := fun t => c7332 h t h13 h3 h5 h6 h9 _x29 h11 h12
  have h15 : ¬ p true 5 6 := fun t => c585 h h1 h13 h5 t h3 h11
  have h16 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h14)
  have h17 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h15)
  have h18 : p false 4 6 := Classical.byContradiction (fun t => c7286 h _x3 h0 h4 t h16 h17 h7 _x13 h10 _x9 _x17)
  have h19 : ¬ p false 4 5 := fun t => c386 h h10 h7 h8 h16 t h18
  have h20 : p false 2 3 := Classical.byContradiction (fun t => c1621 h _x3 t _x17 h4 h0 _x9 _x13 h19)
  have h21 : p false 1 3 := Classical.byContradiction (fun t => c1626 h _x3 t _x17 h4 h0 _x9 _x13 h19)
  exact c274 h h10 h7 h21 h20 h16 h17
theorem c7337 (_x19 : ¬ p false 4 5) (_x8 : ¬ p false 1 3) (_x24 : p true 0 3) (_x14 : p false 2 5) (_x3 : p false 0 3) (_x4 : ¬ p false 0 4) (_x31 : p true 1 5) (_x18 : ¬ p false 3 6) (_x1 : p false 0 1) (_x13 : ¬ p false 2 4) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h1 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h3 : ¬ p true 5 6 := fun t => c585 h h0 _x24 h1 t _x31 h2
  have h4 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h3)
  have h5 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h6 : p false 2 3 := Classical.byContradiction (fun t => c1616 h _x8 t _x17 _x18 _x4 _x9 _x13 _x19)
  have h7 : ¬ p true 1 6 := fun t => c581 h h0 _x24 h1 t _x31 h5
  have h8 : ¬ p false 1 6 := fun t => c306 h _x3 _x1 t h4 _x14 h6
  exact c11 h h8 h7
theorem c7338 (_x24 : p true 0 3) (_x14 : p false 2 5) (_x3 : p false 0 3) (_x4 : ¬ p false 0 4) (_x31 : p true 1 5) (_x18 : ¬ p false 3 6) (_x1 : p false 0 1) (_x7 : p false 1 2) (_x13 : ¬ p false 2 4) (_x6 : p false 0 6) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h1 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h4 : ¬ p true 5 6 := fun t => c585 h h0 _x24 h1 t _x31 h2
  have h5 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h4)
  have h6 : ¬ p false 1 3 := fun t => c346 h _x6 _x3 t _x7 _x14 h5
  have h7 : p false 4 5 := Classical.byContradiction (fun t => c7337 h t h6 _x24 _x14 _x3 _x4 _x31 _x18 _x1 _x13 _x9 _x17)
  have h8 : ¬ p false 4 6 := fun t => c386 h _x6 _x1 _x7 _x14 h7 t
  have h9 : p true 4 6 := Classical.byContradiction (fun t => c20 h h8 t)
  have h10 : p false 2 3 := Classical.byContradiction (fun t => c1615 h h6 t _x17 _x18 _x4 _x9 _x13 h8)
  have h11 : ¬ p true 1 6 := fun t => c573 h h0 _x24 h3 _x31 t h9
  have h12 : ¬ p false 1 6 := fun t => c306 h _x3 _x1 t h5 _x14 h10
  exact c11 h h12 h11
theorem c7339 (_x20 : ¬ p false 4 6) (_x35 : ¬ p true 2 5) (_x28 : ¬ p true 1 2) (_x13 : ¬ p false 2 4) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h1 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c7246 h t _x28 _x13 _x29 _x9 _x17)
  have h3 : ¬ p false 3 6 := fun t => c7322 h t _x28 _x13 _x29 _x9 _x17
  have h4 : ¬ p false 1 5 := fun t => c7330 h t _x28 _x13 _x29 _x9 _x17
  have h5 : p true 1 5 := Classical.byContradiction (fun t => c10 h h4 t)
  have h6 : ¬ p false 0 4 := fun t => c7335 h t _x28 _x13 _x29 _x9 _x17
  have h7 : p false 0 3 := Classical.byContradiction (fun t => c7336 h t _x28 _x13 _x29 _x9 _x17)
  have h8 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h9 : ¬ p true 0 3 := fun t => c7338 h t h8 h7 h6 h5 h3 h2 h1 _x13 h0 _x9 _x17
  have h10 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h11 : p true 3 6 := Classical.byContradiction (fun t => c18 h h3 t)
  have h12 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h13 : p true 0 4 := Classical.byContradiction (fun t => c4 h h6 t)
  have h14 : ¬ p true 0 6 := fun t => c591 h t h13 h12 h5 h10 h11
  have h15 : ¬ p true 2 6 := fun t => c7290 h t _x28 _x13 _x29 _x9 _x17
  have h16 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h17 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h18 : ¬ p true 0 5 := fun t => c609 h t h13 h17 h11 _x29 h5
  have h19 : ¬ p true 0 1 := fun t => c529 h h13 t h5 h10 h11 h17
  have h20 : ¬ p true 5 6 := fun t => c2253 h h5 h18 h13 _x29 h16 h14 h15 h10 h11 h17 t
  have h21 : p true 2 3 := Classical.byContradiction (fun t => c949 h h19 h9 h18 h14 _x28 t _x35 h15)
  have h22 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h20)
  have h23 : ¬ p true 1 6 := fun t => c855 h t h5 h10 h21 h16 h17
  have h24 : ¬ p false 1 3 := fun t => c346 h h0 h7 t h1 h8 h22
  have h25 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h23)
  have h26 : p false 2 3 := Classical.byContradiction (fun t => c1615 h h24 t _x17 h3 h6 _x9 _x13 _x20)
  exact c306 h h7 h2 h25 h22 h8 h26
theorem c7340 (_x32 : p true 1 6) (_x37 : p true 3 4) (_x40 : p true 4 5) (_x24 : ¬ p true 0 3) (_x35 : ¬ p true 2 5) (_x27 : ¬ p true 0 6) (_x25 : p true 0 4) (_x31 : p true 1 5) (_x39 : p true 3 6) (_x36 : ¬ p true 2 6) (_x28 : ¬ p true 1 2) (_x34 : p true 2 4) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 2 3 := fun t => c859 h _x32 _x31 _x40 _x34 t _x39
  have h1 : ¬ p true 0 5 := fun t => c601 h t _x25 _x37 _x39 _x32 _x31
  have h2 : ¬ p true 0 1 := fun t => c541 h _x25 t _x32 _x39 _x38 _x40
  exact c949 h h2 _x24 h1 _x27 _x28 h0 _x35 _x36
theorem c7341 (_x42 : p true 5 6) (_x37 : p true 3 4) (_x24 : ¬ p true 0 3) (_x35 : ¬ p true 2 5) (_x27 : ¬ p true 0 6) (_x25 : p true 0 4) (_x31 : p true 1 5) (_x39 : p true 3 6) (_x36 : ¬ p true 2 6) (_x28 : ¬ p true 1 2) (_x34 : p true 2 4) (_x29 : p true 1 3) (_x30 : p true 1 4) : False := by
  have h0 : ¬ p true 2 3 := fun t => c829 h _x31 _x30 _x34 t _x39 _x42
  have h1 : ¬ p true 0 5 := fun t => c589 h t _x25 _x30 _x29 _x39 _x42
  have h2 : ¬ p true 0 1 := fun t => c535 h _x25 t _x31 _x42 _x39 _x37
  exact c949 h h2 _x24 h1 _x27 _x28 h0 _x35 _x36
theorem c7342 (_x35 : ¬ p true 2 5) (_x28 : ¬ p true 1 2) (_x13 : ¬ p false 2 4) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 0 3 := Classical.byContradiction (fun t => c7336 h t _x28 _x13 _x29 _x9 _x17)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : ¬ p false 3 6 := fun t => c7322 h t _x28 _x13 _x29 _x9 _x17
  have h3 : p true 3 6 := Classical.byContradiction (fun t => c18 h h2 t)
  have h4 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h5 : ¬ p false 1 5 := fun t => c7330 h t _x28 _x13 _x29 _x9 _x17
  have h6 : p true 1 5 := Classical.byContradiction (fun t => c10 h h5 t)
  have h7 : ¬ p false 0 4 := fun t => c7335 h t _x28 _x13 _x29 _x9 _x17
  have h8 : p true 0 4 := Classical.byContradiction (fun t => c4 h h7 t)
  have h9 : ¬ p true 0 6 := fun t => c591 h t h8 h4 h6 h1 h3
  have h10 : ¬ p true 2 6 := fun t => c7290 h t _x28 _x13 _x29 _x9 _x17
  have h11 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h10)
  have h12 : p false 0 1 := Classical.byContradiction (fun t => c7246 h t _x28 _x13 _x29 _x9 _x17)
  have h13 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h14 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h15 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h16 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h17 : ¬ p true 0 3 := fun t => c7338 h t h16 h0 h7 h6 h2 h12 h13 _x13 h15 _x9 _x17
  have h18 : p false 4 6 := Classical.byContradiction (fun t => c7339 h t _x35 _x28 _x13 _x29 _x9 _x17)
  have h19 : ¬ p false 4 5 := fun t => c386 h h15 h12 h13 h16 t h18
  have h20 : ¬ p false 3 4 := fun t => c152 h h0 h12 h13 h11 h18 t
  have h21 : p true 4 5 := Classical.byContradiction (fun t => c19 h h19 t)
  have h22 : p true 3 4 := Classical.byContradiction (fun t => c16 h h20 t)
  have h23 : ¬ p true 1 6 := fun t => c7340 h t h22 h21 h17 _x35 h9 h8 h6 h3 h10 _x28 h14 h1
  have h24 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h23)
  have h25 : ¬ p true 5 6 := fun t => c7341 h t h22 h17 _x35 h9 h8 h6 h3 h10 _x28 h14 _x29 h4
  have h26 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h25)
  have h27 : ¬ p false 1 3 := fun t => c346 h h15 h0 t h13 h16 h26
  have h28 : ¬ p false 2 3 := fun t => c306 h h0 h12 h24 h26 h16 t
  exact c1616 h h27 h28 _x17 h2 h7 _x9 _x13 h19
theorem c7343 (_x28 : ¬ p true 1 2) (_x13 : ¬ p false 2 4) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h4 : p false 0 1 := Classical.byContradiction (fun t => c7246 h t _x28 _x13 _x29 _x9 _x17)
  have h5 : ¬ p true 0 2 := fun t => c7271 h t _x28 _x13 _x29 _x9 _x17
  have h6 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h5)
  have h7 : ¬ p true 2 6 := fun t => c7290 h t _x28 _x13 _x29 _x9 _x17
  have h8 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h7)
  have h9 : ¬ p false 3 6 := fun t => c7322 h t _x28 _x13 _x29 _x9 _x17
  have h10 : p true 3 6 := Classical.byContradiction (fun t => c18 h h9 t)
  have h11 : ¬ p false 1 5 := fun t => c7330 h t _x28 _x13 _x29 _x9 _x17
  have h12 : p true 1 5 := Classical.byContradiction (fun t => c10 h h11 t)
  have h13 : ¬ p false 0 4 := fun t => c7335 h t _x28 _x13 _x29 _x9 _x17
  have h14 : p true 0 4 := Classical.byContradiction (fun t => c4 h h13 t)
  have h15 : p false 0 3 := Classical.byContradiction (fun t => c7336 h t _x28 _x13 _x29 _x9 _x17)
  have h16 : p true 2 5 := Classical.byContradiction (fun t => c7342 h t _x28 _x13 _x29 _x9 _x17)
  have h17 : ¬ p true 5 6 := fun t => c825 h h1 _x29 h10 t h16 h0
  have h18 : ¬ p true 1 6 := fun t => c831 h t h1 h0 h16 h2 h10
  have h19 : ¬ p true 0 3 := fun t => c113 h h14 t _x29 h12 h16 h0
  have h20 : ¬ p true 4 6 := fun t => c823 h h12 _x29 h10 t h0 h16
  have h21 : ¬ p true 0 1 := fun t => c43 h h14 t _x29 h2 h16 h0
  have h22 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h17)
  have h23 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h18)
  have h24 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h20)
  have h25 : p true 0 5 := Classical.byContradiction (fun t => c1154 h h21 h5 h19 t h18 h7 h20 h17)
  have h26 : ¬ p false 3 4 := fun t => c152 h h15 h4 h3 h8 h24 t
  have h27 : ¬ p true 2 3 := fun t => c137 h h25 h14 h0 t _x29 h12
  have h28 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h27)
  have h29 : ¬ p false 2 5 := fun t => c306 h h15 h4 h23 h22 t h28
  have h30 : ¬ p false 0 5 := fun t => c356 h t h15 h28 h3 h23 h22
  exact c6713 h _x13 h29 _x9 h11 h1 h26 h30 h4 h6 _x17 _x29
theorem c7344 (_x25 : p true 0 4) (_x36 : ¬ p true 2 6) (_x24 : ¬ p true 0 3) (_x41 : ¬ p true 4 6) (_x32 : ¬ p true 1 6) (_x42 : ¬ p true 5 6) (_x35 : p true 2 5) (_x28 : p true 1 2) (_x34 : p true 2 4) (_x29 : p true 1 3) (_x30 : p true 1 4) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 0 5 := fun t => c135 h t _x25 _x34 _x28 _x29 _x38
  have h1 : ¬ p true 0 2 := fun t => c103 h _x25 t _x35 _x38 _x29 _x30
  have h2 : ¬ p true 0 1 := fun t => c43 h _x25 t _x29 _x38 _x35 _x34
  exact c1154 h h2 h1 _x24 h0 _x32 _x36 _x41 _x42
theorem c7345 (_x22 : ¬ p true 0 1) (_x25 : ¬ p true 0 4) (_x36 : ¬ p true 2 6) (_x24 : ¬ p true 0 3) (_x41 : ¬ p true 4 6) (_x32 : ¬ p true 1 6) (_x42 : ¬ p true 5 6) (_x34 : p true 2 4) (_x29 : p true 1 3) (_x30 : p true 1 4) (_x38 : p true 3 5) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c1159 h _x22 t _x24 _x25 _x32 _x36 _x41 _x42)
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c1144 h _x22 _x24 _x25 t _x32 _x36 _x41 _x42)
  exact c91 h h1 h0 _x34 _x30 _x29 _x38
theorem c7346 (_x26 : p true 0 5) (_x14 : ¬ p false 2 5) (_x22 : p true 0 1) (_x4 : p false 0 4) (_x16 : p false 3 4) (_x15 : p false 2 6) (_x20 : p false 4 6) (_x11 : p false 1 6) (_x21 : p false 5 6) (_x3 : p false 0 3) (_x34 : p true 2 4) (_x29 : p true 1 3) (_x30 : p true 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : ¬ p true 0 2 := fun t => c91 h _x26 t _x34 _x30 _x29 h1
  have h3 : ¬ p true 2 3 := fun t => c47 h _x26 _x22 _x30 _x34 t h1
  have h4 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h2)
  have h5 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h3)
  have h6 : ¬ p false 4 5 := fun t => c622 h h0 h4 h5 _x16 t _x21
  have h7 : ¬ p false 0 5 := fun t => c624 h t h4 h5 _x16 _x20 _x21
  exact c6478 h _x11 h7 _x14 _x4 _x15 _x20 h6 _x3 h5 h4 _x17
theorem c7347 (_x14 : ¬ p false 2 5) (_x25 : ¬ p true 0 4) (_x16 : p false 3 4) (_x36 : ¬ p true 2 6) (_x24 : ¬ p true 0 3) (_x41 : ¬ p true 4 6) (_x32 : ¬ p true 1 6) (_x42 : ¬ p true 5 6) (_x3 : p false 0 3) (_x13 : ¬ p false 2 4) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c7345 h t _x25 _x36 _x24 _x41 _x32 _x42 h2 _x29 h1 h0)
  have h4 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h7 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h8 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h9 : p true 1 2 := Classical.byContradiction (fun t => c7343 h t _x13 _x29 _x9 _x17)
  have h10 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h11 : ¬ p true 0 5 := fun t => c7346 h t _x14 h3 h4 _x16 h5 h6 h7 h8 _x3 h2 _x29 h1 _x17
  have h12 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h11)
  have h13 : p true 0 2 := Classical.byContradiction (fun t => c1139 h t _x24 _x25 h11 _x32 _x36 _x41 _x42)
  have h14 : ¬ p false 2 3 := fun t => c5208 h h12 h5 h10 _x16 h8 h9 t _x29 h13 h0
  have h15 : ¬ p false 1 5 := fun t => c568 h h12 _x3 _x16 h6 h7 t
  have h16 : ¬ p false 1 3 := fun t => c596 h h12 h4 _x16 t h7 h8
  have h17 : ¬ p true 4 5 := fun t => c45 h h13 h3 _x29 h0 t h2
  have h18 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h17)
  have h19 : ¬ p false 0 2 := fun t => c668 h _x3 t h5 h8 h18 _x16
  have h20 : ¬ p false 0 1 := fun t => c548 h _x3 t h7 h8 h18 _x16
  exact c1186 h h20 h16 _x9 h15 h19 h14 _x13 _x14
theorem c7348 (_x31 : p true 1 5) (_x24 : ¬ p true 0 3) (_x35 : p true 2 5) (_x3 : p false 0 3) (_x39 : p true 3 6) (_x13 : ¬ p false 2 4) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7343 h t _x13 _x29 _x9 _x17)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : ¬ p true 4 6 := fun t => c769 h h0 h1 _x35 h2 _x39 t
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h3)
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h6 : ¬ p true 5 6 := fun t => c825 h h0 _x29 _x39 t _x35 h5
  have h7 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h6)
  have h8 : ¬ p true 1 6 := fun t => c831 h t h0 h5 _x35 h2 _x39
  have h9 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h10 : ¬ p true 2 6 := fun t => c833 h _x31 h0 h5 t _x39 h2
  have h11 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h10)
  have h12 : ¬ p true 3 4 := fun t => c3656 h h0 _x31 h1 t h5 h3 h2 h8 _x29 h6 h10 _x35
  have h13 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h12)
  have h14 : ¬ p true 0 4 := fun t => c7344 h t h10 _x24 h3 h8 h6 _x35 h1 h5 _x29 h0 h2
  have h15 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h14)
  have h16 : p false 2 5 := Classical.byContradiction (fun t => c7347 h t h14 h13 h10 _x24 h3 h8 h6 _x3 _x13 _x29 _x9 _x17)
  have h17 : ¬ p false 2 3 := fun t => c676 h h15 _x3 t h16 h7 h4
  have h18 : ¬ p false 0 2 := fun t => c656 h _x3 t h16 h7 h4 h13
  have h19 : ¬ p false 0 5 := fun t => c688 h t _x3 h13 h4 h11 h16
  have h20 : ¬ p false 4 5 := fun t => c686 h h9 _x3 h13 t h16 h11
  have h21 : p true 2 3 := Classical.byContradiction (fun t => c12 h h17 t)
  have h22 : p true 0 2 := Classical.byContradiction (fun t => c2 h h18 t)
  have h23 : p true 0 5 := Classical.byContradiction (fun t => c5 h h19 t)
  have h24 : p true 4 5 := Classical.byContradiction (fun t => c19 h h20 t)
  exact c83 h h23 h22 h21 _x29 h0 h24
theorem c7349 (_x26 : p true 0 5) (_x36 : ¬ p true 2 6) (_x25 : ¬ p true 0 4) (_x24 : ¬ p true 0 3) (_x41 : ¬ p true 4 6) (_x32 : ¬ p true 1 6) (_x42 : ¬ p true 5 6) (_x35 : p true 2 5) (_x3 : p false 0 3) (_x13 : ¬ p false 2 4) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c7345 h t _x25 _x36 _x24 _x41 _x32 _x42 h2 _x29 h1 h0)
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h5 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h6 : ¬ p true 0 2 := fun t => c91 h _x26 t h2 h1 _x29 h0
  have h7 : ¬ p true 3 4 := fun t => c39 h _x26 h3 _x29 t h2 _x35
  have h8 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h6)
  have h9 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h7)
  have h10 : ¬ p false 2 5 := fun t => c656 h _x3 h8 t h5 h4 h9
  exact c7347 h h10 _x25 h9 _x36 _x24 _x41 _x32 _x42 _x3 _x13 _x29 _x9 _x17
theorem c7350 (_x36 : ¬ p true 2 6) (_x25 : ¬ p true 0 4) (_x10 : p false 1 5) (_x24 : ¬ p true 0 3) (_x41 : ¬ p true 4 6) (_x32 : ¬ p true 1 6) (_x42 : ¬ p true 5 6) (_x35 : p true 2 5) (_x3 : p false 0 3) (_x13 : ¬ p false 2 4) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h1 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c7345 h t _x25 _x36 _x24 _x41 _x32 _x42 h2 _x29 h3 h4)
  have h6 : ¬ p true 0 5 := fun t => c7349 h t _x36 _x25 _x24 _x41 _x32 _x42 _x35 _x3 _x13 _x29 _x9 _x17
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h6)
  have h8 : p true 0 2 := Classical.byContradiction (fun t => c1139 h t _x24 _x25 h6 _x32 _x36 _x41 _x42)
  have h9 : ¬ p false 3 4 := fun t => c568 h h7 _x3 t h0 h1 _x10
  have h10 : ¬ p true 3 4 := fun t => c53 h h8 h5 h3 t h4 _x35
  exact c16 h h9 h10
theorem c7351 (_x14 : ¬ p false 2 5) (_x2 : ¬ p false 0 2) (_x19 : p false 4 5) (_x8 : ¬ p false 1 3) (_x4 : p false 0 4) (_x10 : p false 1 5) (_x11 : p false 1 6) (_x21 : p false 5 6) (_x3 : p false 0 3) (_x18 : ¬ p false 3 6) (_x13 : ¬ p false 2 4) (_x6 : p false 0 6) (_x17 : ¬ p false 3 5) : False := by
  have h0 : ¬ p false 3 4 := fun t => c566 h _x6 _x3 t _x19 _x10 _x11
  have h1 : ¬ p false 1 2 := fun t => c7216 h _x19 _x10 _x3 _x14 _x11 _x4 _x21 t _x13 _x6 _x17
  exact c1432 h _x2 h1 _x13 _x14 _x8 h0 _x17 _x18
theorem c7352 (_x1 : p false 0 1) (_x5 : p false 0 5) (_x19 : p false 4 5) (_x4 : p false 0 4) (_x10 : p false 1 5) (_x20 : p false 4 6) (_x11 : p false 1 6) (_x21 : p false 5 6) (_x3 : p false 0 3) (_x18 : ¬ p false 3 6) (_x13 : ¬ p false 2 4) (_x6 : p false 0 6) (_x17 : ¬ p false 3 5) : False := by
  have h0 : ¬ p false 3 4 := fun t => c566 h _x6 _x3 t _x19 _x10 _x11
  have h1 : ¬ p false 1 3 := fun t => c556 h _x4 _x3 t _x10 _x21 _x20
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h3 : ¬ p false 0 2 := fun t => c4853 h h2 _x4 _x3 t _x1
  have h4 : p false 2 5 := Classical.byContradiction (fun t => c7351 h t h3 _x19 h1 _x4 _x10 _x11 _x21 _x3 _x18 _x13 _x6 _x17)
  have h5 : ¬ p false 2 6 := fun t => c408 h _x4 _x1 _x10 h4 t _x20
  have h6 : ¬ p false 1 2 := fun t => c486 h _x5 _x4 _x20 _x11 t h4
  exact c1427 h h3 h6 _x13 h5 h1 h0 _x17 _x18
theorem c7353 (_x2 : p false 0 2) (_x16 : ¬ p false 3 4) (_x19 : p false 4 5) (_x8 : ¬ p false 1 3) (_x4 : p false 0 4) (_x10 : p false 1 5) (_x20 : p false 4 6) (_x11 : p false 1 6) (_x21 : p false 5 6) (_x18 : ¬ p false 3 6) (_x13 : ¬ p false 2 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : ¬ p false 1 2 := fun t => c440 h _x4 _x2 t _x11 _x21 _x19
  have h1 : ¬ p false 2 5 := fun t => c452 h _x4 _x2 t _x10 _x11 _x20
  have h2 : ¬ p false 2 6 := fun t => c460 h _x4 _x2 t _x11 _x10 _x19
  exact c1412 h h0 _x13 h1 h2 _x8 _x16 _x17 _x18
theorem c7354 (_x25 : ¬ p true 0 4) (_x24 : ¬ p true 0 3) (_x35 : p true 2 5) (_x3 : p false 0 3) (_x18 : ¬ p false 3 6) (_x13 : ¬ p false 2 4) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h1 : ¬ p true 1 5 := fun t => c7348 h t _x24 _x35 _x3 h0 _x13 _x29 _x9 _x17
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h1)
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7343 h t _x13 _x29 _x9 _x17)
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h6 : ¬ p true 4 6 := fun t => c769 h h3 h4 _x35 h5 h0 t
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h6)
  have h8 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h9 : ¬ p true 1 6 := fun t => c831 h t h3 h8 _x35 h5 h0
  have h10 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h9)
  have h11 : ¬ p true 5 6 := fun t => c825 h h3 _x29 h0 t _x35 h8
  have h12 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h11)
  have h13 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h14 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h15 : ¬ p false 1 3 := fun t => c556 h h14 _x3 t h2 h12 h7
  have h16 : p true 2 6 := Classical.byContradiction (fun t => c7350 h t _x25 h2 _x24 h6 h9 h11 _x35 _x3 _x13 _x29 _x9 _x17)
  have h17 : ¬ p true 4 5 := fun t => c781 h h3 h4 h16 h0 h5 t
  have h18 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h17)
  have h19 : ¬ p false 3 4 := fun t => c566 h h13 _x3 t h18 h2 h10
  have h20 : p true 3 4 := Classical.byContradiction (fun t => c16 h h19 t)
  have h21 : ¬ p false 0 2 := fun t => c7353 h t h19 h18 h15 h14 h2 h7 h10 h12 _x18 _x13 _x17
  have h22 : p true 0 2 := Classical.byContradiction (fun t => c2 h h21 t)
  have h23 : ¬ p true 0 5 := fun t => c91 h t h22 h8 h3 _x29 h5
  have h24 : ¬ p true 0 1 := fun t => c53 h h22 t h3 h20 h5 _x35
  have h25 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h23)
  have h26 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h24)
  exact c7352 h h26 h25 h18 h14 h2 h7 h10 h12 _x3 _x18 _x13 h13 _x17
theorem c7355 (_x24 : ¬ p true 0 3) (_x35 : p true 2 5) (_x3 : p false 0 3) (_x18 : ¬ p false 3 6) (_x13 : ¬ p false 2 4) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h1 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7343 h t _x13 _x29 _x9 _x17)
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h4 : ¬ p true 4 6 := fun t => c769 h h0 h2 _x35 h3 h1 t
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h4)
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h7 : ¬ p true 1 6 := fun t => c831 h t h0 h6 _x35 h3 h1
  have h8 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h7)
  have h9 : ¬ p true 5 6 := fun t => c825 h h0 _x29 h1 t _x35 h6
  have h10 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h11 : ¬ p true 1 5 := fun t => c7348 h t _x24 _x35 _x3 h1 _x13 _x29 _x9 _x17
  have h12 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h11)
  have h13 : p true 0 4 := Classical.byContradiction (fun t => c7354 h t _x24 _x35 _x3 _x18 _x13 _x29 _x9 _x17)
  have h14 : ¬ p true 0 5 := fun t => c135 h t h13 h6 h2 _x29 h3
  have h15 : ¬ p true 0 2 := fun t => c103 h h13 t _x35 h3 _x29 h0
  have h16 : ¬ p true 0 1 := fun t => c43 h h13 t _x29 h3 _x35 h6
  have h17 : p true 2 6 := Classical.byContradiction (fun t => c7344 h h13 t _x24 h4 h7 h9 _x35 h2 h6 _x29 h0 h3)
  have h18 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h14)
  have h19 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h15)
  have h20 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h16)
  have h21 : ¬ p true 4 5 := fun t => c781 h h0 h2 h17 h1 h3 t
  have h22 : ¬ p false 3 4 := fun t => c568 h h18 _x3 t h5 h8 h12
  have h23 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h21)
  have h24 : ¬ p false 1 3 := fun t => c554 h h10 _x3 t h12 h23 h5
  have h25 : ¬ p false 1 2 := fun t => c438 h h18 h19 t h8 h5 h23
  have h26 : ¬ p false 2 5 := fun t => c424 h h19 h20 h8 h5 h23 t
  have h27 : ¬ p false 2 6 := fun t => c412 h h19 h20 h12 h23 h5 t
  exact c1412 h h25 _x13 h26 h27 h24 h22 _x17 _x18
theorem c7356 (_x35 : p true 2 5) (_x3 : p false 0 3) (_x18 : ¬ p false 3 6) (_x13 : ¬ p false 2 4) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7343 h t _x13 _x29 _x9 _x17)
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h4 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h6 : ¬ p true 5 6 := fun t => c825 h h4 _x29 h0 t _x35 h2
  have h7 : ¬ p true 1 6 := fun t => c831 h t h4 h2 _x35 h5 h0
  have h8 : ¬ p true 4 6 := fun t => c769 h h4 h1 _x35 h5 h0 t
  have h9 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h6)
  have h10 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h7)
  have h11 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h8)
  have h12 : p true 0 3 := Classical.byContradiction (fun t => c7355 h t _x35 _x3 _x18 _x13 _x29 _x9 _x17)
  have h13 : ¬ p true 0 4 := fun t => c129 h t h12 h5 _x35 h1 h4
  have h14 : ¬ p true 0 1 := fun t => c49 h h12 t h4 h2 _x35 h5
  have h15 : ¬ p true 0 5 := fun t => c111 h t h12 _x29 h4 h2 _x35
  have h16 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h13)
  have h17 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h14)
  have h18 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h15)
  have h19 : ¬ p false 0 2 := fun t => c4853 h h2 h16 _x3 t h17
  have h20 : p true 0 2 := Classical.byContradiction (fun t => c2 h h19 t)
  have h21 : ¬ p true 4 5 := fun t => c77 h h12 h20 h1 h4 t h5
  have h22 : ¬ p true 1 5 := fun t => c93 h h12 h20 h2 h4 t h5
  have h23 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h21)
  have h24 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h22)
  exact c7352 h h17 h18 h23 h16 h24 h11 h10 h9 _x3 _x18 _x13 h3 _x17
theorem c7357 (_x10 : p false 1 5) (_x20 : p false 4 6) (_x32 : ¬ p true 1 6) (_x21 : p false 5 6) (_x4 : p false 0 4) (_x35 : ¬ p true 2 5) (_x3 : p false 0 3) (_x18 : ¬ p false 3 6) (_x13 : ¬ p false 2 4) (_x29 : p true 1 3) (_x30 : p true 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h2 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h5 : ¬ p false 1 3 := fun t => c556 h _x4 _x3 t _x10 _x21 _x20
  have h6 : ¬ p false 0 2 := fun t => c452 h _x4 t h1 _x10 h0 _x20
  have h7 : p true 0 2 := Classical.byContradiction (fun t => c2 h h6 t)
  have h8 : ¬ p true 0 5 := fun t => c91 h t h7 h3 _x30 _x29 h4
  have h9 : ¬ p true 0 6 := fun t => c211 h t h7 h3 _x30 _x29 h2
  have h10 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h8)
  have h11 : ¬ p false 1 2 := fun t => c486 h h10 _x4 _x20 h0 t h1
  have h12 : ¬ p false 3 4 := fun t => c568 h h10 _x3 t _x20 h0 _x10
  have h13 : p false 2 6 := Classical.byContradiction (fun t => c1427 h h6 h11 _x13 t h5 h12 _x17 _x18)
  have h14 : p true 3 4 := Classical.byContradiction (fun t => c16 h h12 t)
  have h15 : ¬ p false 0 1 := fun t => c408 h _x4 t _x10 h1 h13 _x20
  have h16 : p true 0 1 := Classical.byContradiction (fun t => c1 h h15 t)
  have h17 : ¬ p true 4 6 := fun t => c165 h h7 h16 _x29 h2 t h3
  have h18 : ¬ p true 2 6 := fun t => c173 h h7 h16 _x30 h14 h2 t
  have h19 : ¬ p true 1 5 := fun t => c65 h h7 h16 t h4 h14 h3
  have h20 : ¬ p true 4 5 := fun t => c45 h h7 h16 _x29 h4 t h3
  exact c1905 h h8 h19 _x35 h20 h9 _x32 h18 h17
theorem c7358 (_x23 : p true 0 2) (_x36 : ¬ p true 2 6) (_x41 : ¬ p true 4 6) (_x31 : p true 1 5) (_x20 : p false 4 6) (_x32 : ¬ p true 1 6) (_x42 : ¬ p true 5 6) (_x25 : ¬ p true 0 4) (_x14 : p false 2 5) (_x3 : p false 0 3) (_x34 : p true 2 4) (_x29 : p true 1 3) (_x30 : p true 1 4) (_x38 : p true 3 5) : False := by
  have h0 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h1 : ¬ p true 0 5 := fun t => c91 h t _x23 _x34 _x30 _x29 _x38
  have h2 : ¬ p true 0 3 := fun t => c93 h t _x23 _x34 _x30 _x31 _x38
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1144 h t h2 _x25 h1 _x32 _x36 _x41 _x42)
  have h5 : ¬ p false 3 4 := fun t => c688 h h3 _x3 t _x20 h0 _x14
  have h6 : ¬ p true 3 4 := fun t => c65 h _x23 h4 _x31 _x38 t _x34
  exact c16 h h5 h6
theorem c7359 (_x20 : p false 4 6) (_x32 : ¬ p true 1 6) (_x42 : ¬ p true 5 6) (_x25 : ¬ p true 0 4) (_x3 : p false 0 3) (_x18 : ¬ p false 3 6) (_x13 : ¬ p false 2 4) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h3 : ¬ p true 2 5 := fun t => c7356 h t _x3 _x18 _x13 _x29 _x9 _x17
  have h4 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h3)
  have h5 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7343 h t _x13 _x29 _x9 _x17)
  have h7 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h8 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h9 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h10 : ¬ p false 2 3 := fun t => c676 h h2 _x3 t h4 h1 _x20
  have h11 : p true 2 3 := Classical.byContradiction (fun t => c12 h h10 t)
  have h12 : ¬ p false 1 5 := fun t => c7357 h t _x20 _x32 h1 h2 h3 _x3 _x18 _x13 _x29 h8 _x17
  have h13 : p true 1 5 := Classical.byContradiction (fun t => c10 h h12 t)
  have h14 : ¬ p true 4 6 := fun t => c763 h h13 h6 h7 t h5 h9
  have h15 : ¬ p true 2 6 := fun t => c833 h h13 h8 h7 t h5 h9
  have h16 : ¬ p true 0 2 := fun t => c7358 h t h15 h14 h13 _x20 _x32 _x42 _x25 h4 _x3 h7 _x29 h8 h9
  have h17 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h16)
  have h18 : ¬ p false 3 4 := fun t => c656 h _x3 h17 h4 h1 _x20 t
  have h19 : ¬ p false 0 1 := fun t => c4853 h h7 h2 _x3 h17 t
  have h20 : ¬ p false 1 2 := fun t => c7215 h h12 h0 h11 h2 _x42 h19 t _x13 _x29 _x9 _x17
  exact c1232 h h19 h20 _x9 h12 h10 h18 _x17 _x18
theorem c7360 (_x2 : p false 0 2) (_x32 : ¬ p true 1 6) (_x42 : ¬ p true 5 6) (_x25 : ¬ p true 0 4) (_x3 : p false 0 3) (_x18 : ¬ p false 3 6) (_x13 : ¬ p false 2 4) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : ¬ p true 2 5 := fun t => c7356 h t _x3 _x18 _x13 _x29 _x9 _x17
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h0)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h3 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h4 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7343 h t _x13 _x29 _x9 _x17)
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h8 : ¬ p false 4 6 := fun t => c7359 h t _x32 _x42 _x25 _x3 _x18 _x13 _x29 _x9 _x17
  have h9 : p true 4 6 := Classical.byContradiction (fun t => c20 h h8 t)
  have h10 : ¬ p true 1 5 := fun t => c763 h t h5 h6 h9 h4 h7
  have h11 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h10)
  have h12 : ¬ p false 2 3 := fun t => c358 h h2 _x3 t h1 h11 h3
  have h13 : p true 2 3 := Classical.byContradiction (fun t => c12 h h12 t)
  have h14 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h15 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h16 : ¬ p false 0 1 := fun t => c4853 h h6 h15 _x3 _x2 t
  have h17 : ¬ p false 1 3 := fun t => c336 h _x3 _x2 h1 h14 h3 t
  have h18 : p true 0 1 := Classical.byContradiction (fun t => c1 h h16 t)
  have h19 : p false 4 5 := Classical.byContradiction (fun t => c1612 h h17 h12 _x17 _x18 _x9 _x13 t h8)
  have h20 : ¬ p true 0 6 := fun t => c155 h t h18 _x29 h13 h6 h9
  have h21 : ¬ p true 0 2 := fun t => c165 h t h18 _x29 h4 h9 h6
  have h22 : ¬ p true 0 3 := fun t => c149 h t h18 h5 h6 h9 h4
  have h23 : ¬ p false 2 6 := fun t => c460 h h15 _x2 t h3 h11 h19
  have h24 : p true 4 5 := Classical.byContradiction (fun t => c1089 h h21 h22 _x25 h20 h10 h0 t _x42)
  have h25 : p true 2 6 := Classical.byContradiction (fun t => c15 h h23 t)
  exact c785 h _x29 h5 h25 h9 h24 h7
theorem c7361 (_x32 : ¬ p true 1 6) (_x42 : ¬ p true 5 6) (_x25 : ¬ p true 0 4) (_x3 : p false 0 3) (_x18 : ¬ p false 3 6) (_x13 : ¬ p false 2 4) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h1 : ¬ p true 2 5 := fun t => c7356 h t _x3 _x18 _x13 _x29 _x9 _x17
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h1)
  have h3 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7343 h t _x13 _x29 _x9 _x17)
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h8 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h9 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h10 : ¬ p false 4 6 := fun t => c7359 h t _x32 _x42 _x25 _x3 _x18 _x13 _x29 _x9 _x17
  have h11 : p true 4 6 := Classical.byContradiction (fun t => c20 h h10 t)
  have h12 : ¬ p true 1 5 := fun t => c763 h t h4 h5 h11 h3 h8
  have h13 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h12)
  have h14 : ¬ p false 2 3 := fun t => c358 h h6 _x3 t h2 h13 h9
  have h15 : p true 2 3 := Classical.byContradiction (fun t => c12 h h14 t)
  have h16 : ¬ p false 0 2 := fun t => c7360 h t _x32 _x42 _x25 _x3 _x18 _x13 _x29 _x9 _x17
  have h17 : p true 0 2 := Classical.byContradiction (fun t => c2 h h16 t)
  have h18 : ¬ p true 0 6 := fun t => c211 h t h17 h5 h7 _x29 h3
  have h19 : ¬ p true 0 3 := fun t => c197 h t h17 h4 h7 h11 h3
  have h20 : ¬ p true 0 1 := fun t => c177 h h17 t h7 h11 h3 h15
  have h21 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h20)
  have h22 : p true 4 5 := Classical.byContradiction (fun t => c1094 h h20 h19 _x25 h18 h12 h1 t _x42)
  have h23 : ¬ p true 2 6 := fun t => c785 h _x29 h4 t h11 h22 h8
  have h24 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h23)
  have h25 : ¬ p false 1 3 := fun t => c350 h h6 _x3 t h13 h2 h24
  have h26 : ¬ p false 4 5 := fun t => c420 h h0 h21 h9 h24 h2 t
  exact c1612 h h25 h14 _x17 _x18 _x9 _x13 h26 h10
theorem c7362 (_x41 : p true 4 6) (_x32 : p true 1 6) (_x42 : ¬ p true 5 6) (_x4 : p false 0 4) (_x35 : ¬ p true 2 5) (_x3 : p false 0 3) (_x39 : p true 3 6) (_x28 : p true 1 2) (_x34 : p true 2 4) (_x6 : p false 0 6) (_x29 : p true 1 3) (_x30 : p true 1 4) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 4 5 := fun t => c759 h _x32 _x28 _x34 t _x38 _x39
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h0)
  have h2 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h4 : ¬ p true 2 3 := fun t => c3817 h _x39 _x34 t _x30 _x29 _x32 _x41 _x42 _x35 _x28 _x6 _x4
  have h5 : ¬ p true 1 5 := fun t => c763 h t _x28 _x34 _x41 _x39 _x38
  have h6 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h4)
  have h7 : ¬ p false 2 6 := fun t => c680 h _x4 _x3 h6 t h2 h1
  have h8 : ¬ p false 3 4 := fun t => c714 h _x6 _x4 t h6 h3 h2
  have h9 : p true 2 6 := Classical.byContradiction (fun t => c15 h h7 t)
  have h10 : p true 3 4 := Classical.byContradiction (fun t => c16 h h8 t)
  exact c3835 h _x34 h0 _x28 h5 h9 _x39 h10 _x30 _x29 _x32 _x41 _x42 _x35
theorem c7363 (_x16 : p false 3 4) (_x8 : ¬ p false 1 3) (_x10 : p false 1 5) (_x12 : ¬ p false 2 3) (_x20 : p false 4 6) (_x19 : p false 4 5) (_x21 : p false 5 6) (_x14 : p false 2 5) (_x3 : p false 0 3) (_x13 : ¬ p false 2 4) (_x6 : p false 0 6) (_x9 : ¬ p false 1 4) : False := by
  have h0 : ¬ p false 0 1 := fun t => c536 h _x3 t _x10 _x21 _x20 _x16
  have h1 : ¬ p false 1 6 := fun t => c566 h _x6 _x3 _x16 _x19 _x10 t
  have h2 : ¬ p false 2 6 := fun t => c686 h _x6 _x3 _x16 _x19 _x14 t
  have h3 : ¬ p false 0 2 := fun t => c656 h _x3 t _x14 _x21 _x20 _x16
  exact c1180 h h0 _x8 _x9 h1 h3 _x12 _x13 h2
theorem c7364 (_x10 : p false 1 5) (_x20 : p false 4 6) (_x32 : p true 1 6) (_x42 : ¬ p true 5 6) (_x4 : p false 0 4) (_x35 : ¬ p true 2 5) (_x3 : p false 0 3) (_x39 : p true 3 6) (_x28 : p true 1 2) (_x13 : ¬ p false 2 4) (_x6 : p false 0 6) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h2 : ¬ p false 2 3 := fun t => c676 h _x4 _x3 t h0 h1 _x20
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c12 h h2 t)
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h6 : ¬ p true 4 5 := fun t => c759 h _x32 _x28 h5 t h4 _x39
  have h7 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h6)
  have h8 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h9 : ¬ p false 1 3 := fun t => c556 h _x4 _x3 t _x10 h1 _x20
  have h10 : ¬ p false 3 4 := fun t => c7363 h t h9 _x10 h2 _x20 h7 h1 h0 _x3 _x13 _x6 _x9
  have h11 : p true 3 4 := Classical.byContradiction (fun t => c16 h h10 t)
  have h12 : ¬ p true 2 6 := fun t => c3854 h h5 t h4 _x39 _x32 h11 h3 h8 _x42 _x35 _x28
  have h13 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h12)
  have h14 : ¬ p false 0 1 := fun t => c408 h _x4 t _x10 h0 h13 _x20
  have h15 : p true 0 1 := Classical.byContradiction (fun t => c1 h h14 t)
  have h16 : ¬ p false 0 2 := fun t => c6261 h h7 _x9 _x17 h2 t _x4 h13 _x20 h1 h14 h0
  have h17 : ¬ p true 0 2 := fun t => c185 h t h15 _x32 _x39 h11 h5
  exact c2 h h16 h17
theorem c7365 (_x23 : p true 0 2) (_x16 : ¬ p false 3 4) (_x10 : ¬ p false 1 5) (_x12 : ¬ p false 2 3) (_x20 : p false 4 6) (_x32 : p true 1 6) (_x4 : p false 0 4) (_x14 : p false 2 5) (_x18 : ¬ p false 3 6) (_x28 : p true 1 2) (_x34 : p true 2 4) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h4 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h5 : ¬ p true 2 6 := fun t => c833 h h4 h1 _x34 t h3 h2
  have h6 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h5)
  have h7 : ¬ p true 4 5 := fun t => c759 h _x32 _x28 _x34 t h2 h3
  have h8 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h7)
  have h9 : ¬ p true 0 5 := fun t => c319 h t _x23 _x28 _x32 h3 h2
  have h10 : ¬ p true 0 1 := fun t => c185 h _x23 t _x32 h3 h0 _x34
  have h11 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h9)
  have h12 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h10)
  have h13 : ¬ p false 1 2 := fun t => c390 h h11 h12 t h6 _x20 h8
  have h14 : ¬ p false 1 6 := fun t => c420 h _x4 h12 t h6 _x14 h8
  exact c1212 h h13 _x9 _x10 h14 _x12 _x16 _x17 _x18
theorem c7366 (_x42 : ¬ p true 5 6) (_x25 : ¬ p true 0 4) (_x3 : p false 0 3) (_x18 : ¬ p false 3 6) (_x13 : ¬ p false 2 4) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h1 : ¬ p true 2 5 := fun t => c7356 h t _x3 _x18 _x13 _x29 _x9 _x17
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h1)
  have h3 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7343 h t _x13 _x29 _x9 _x17)
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h8 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h9 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h10 : p true 1 6 := Classical.byContradiction (fun t => c7361 h t _x42 _x25 _x3 _x18 _x13 _x29 _x9 _x17)
  have h11 : ¬ p true 4 5 := fun t => c759 h h10 h4 h5 t h8 h3
  have h12 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h11)
  have h13 : ¬ p true 4 6 := fun t => c7362 h t h10 _x42 h0 h1 _x3 h3 h4 h5 h6 _x29 h7 h8
  have h14 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h13)
  have h15 : ¬ p false 2 3 := fun t => c676 h h0 _x3 t h2 h9 h14
  have h16 : ¬ p false 1 5 := fun t => c7364 h t h14 h10 _x42 h0 h1 _x3 h3 h4 _x13 h6 _x9 _x17
  have h17 : p true 1 5 := Classical.byContradiction (fun t => c10 h h16 t)
  have h18 : ¬ p true 2 6 := fun t => c833 h h17 h7 h5 t h3 h8
  have h19 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h18)
  have h20 : ¬ p false 3 4 := fun t => c686 h h6 _x3 t h12 h2 h19
  have h21 : ¬ p true 0 2 := fun t => c7365 h t h20 h16 h15 h14 h10 h0 h2 _x18 h4 h5 _x9 _x17
  have h22 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h21)
  have h23 : ¬ p false 0 1 := fun t => c4853 h h5 h0 _x3 h22 t
  exact c6261 h h12 _x9 _x17 h15 h22 h0 h19 h14 h9 h23 h2
theorem c7367 (_x25 : ¬ p true 0 4) (_x3 : p false 0 3) (_x18 : ¬ p false 3 6) (_x13 : ¬ p false 2 4) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : ¬ p true 2 5 := fun t => c7356 h t _x3 _x18 _x13 _x29 _x9 _x17
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h0)
  have h2 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7343 h t _x13 _x29 _x9 _x17)
  have h4 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h8 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h9 : p true 5 6 := Classical.byContradiction (fun t => c7366 h t _x25 _x3 _x18 _x13 _x29 _x9 _x17)
  have h10 : ¬ p true 2 6 := fun t => c817 h h6 _x29 h7 h9 t h4
  have h11 : ¬ p true 4 6 := fun t => c765 h _x29 h3 h4 t h9 h7
  have h12 : ¬ p true 4 5 := fun t => c761 h _x29 h3 h4 t h9 h2
  have h13 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h10)
  have h14 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h11)
  have h15 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h12)
  have h16 : ¬ p false 3 4 := fun t => c686 h h5 _x3 t h15 h1 h13
  have h17 : p true 3 4 := Classical.byContradiction (fun t => c16 h h16 t)
  have h18 : ¬ p true 1 6 := fun t => c755 h t h3 h4 h17 h7 h9
  have h19 : ¬ p true 1 5 := fun t => c757 h t h3 h4 h17 h2 h9
  have h20 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h18)
  have h21 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h19)
  have h22 : ¬ p false 0 2 := fun t => c452 h h8 t h1 h21 h20 h14
  have h23 : ¬ p false 0 1 := fun t => c420 h h8 t h20 h13 h1 h15
  have h24 : p true 0 2 := Classical.byContradiction (fun t => c2 h h22 t)
  have h25 : p true 0 1 := Classical.byContradiction (fun t => c1 h h23 t)
  have h26 : ¬ p true 0 5 := fun t => c91 h t h24 h4 h6 _x29 h7
  have h27 : ¬ p true 0 6 := fun t => c211 h t h24 h4 h6 _x29 h2
  exact c7225 h h24 h27 h10 h18 h2 h19 h26 h0 h25 h4 _x29 h7
theorem c7368 (_x42 : p true 5 6) (_x27 : ¬ p true 0 6) (_x26 : ¬ p true 0 5) (_x35 : ¬ p true 2 5) (_x39 : p true 3 6) (_x28 : p true 1 2) (_x34 : p true 2 4) (_x29 : p true 1 3) (_x30 : p true 1 4) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 2 6 := fun t => c817 h _x30 _x29 _x38 _x42 t _x34
  have h1 : ¬ p true 4 6 := fun t => c765 h _x29 _x28 _x34 t _x42 _x38
  have h2 : ¬ p true 4 5 := fun t => c761 h _x29 _x28 _x34 t _x42 _x39
  have h3 : ¬ p false 2 3 := fun t => c5067 h _x39 _x27 _x42 _x28 _x26 _x30 _x29 t _x38 _x34
  have h4 : p true 2 3 := Classical.byContradiction (fun t => c12 h h3 t)
  have h5 : ¬ p true 1 5 := fun t => c829 h t _x30 _x34 h4 _x39 _x42
  have h6 : ¬ p true 1 6 := fun t => c827 h t _x30 _x34 h4 _x38 _x42
  exact c1905 h _x26 h5 _x35 h2 _x27 h6 h0 h1
theorem c7369 (_x36 : ¬ p true 2 6) (_x31 : ¬ p true 1 5) (_x32 : ¬ p true 1 6) (_x41 : ¬ p true 4 6) (_x3 : p false 0 3) (_x18 : ¬ p false 3 6) (_x13 : ¬ p false 2 4) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : ¬ p true 2 5 := fun t => c7356 h t _x3 _x18 _x13 _x29 _x9 _x17
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h0)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h3 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h4 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h5 : ¬ p false 2 3 := fun t => c358 h h2 _x3 t h1 h4 h3
  have h6 : p true 2 3 := Classical.byContradiction (fun t => c12 h h5 t)
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h8 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h9 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h10 : p true 1 2 := Classical.byContradiction (fun t => c7343 h t _x13 _x29 _x9 _x17)
  have h11 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h12 : p true 0 4 := Classical.byContradiction (fun t => c7367 h t _x3 _x18 _x13 _x29 _x9 _x17)
  have h13 : ¬ p true 0 5 := fun t => c135 h t h12 h9 h10 _x29 h8
  have h14 : ¬ p true 0 6 := fun t => c255 h t h12 h9 h10 _x29 h11
  have h15 : ¬ p true 5 6 := fun t => c7368 h t h14 h13 h0 h11 h10 h9 _x29 h7 h8
  have h16 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h15)
  have h17 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h18 : ¬ p false 0 4 := fun t => c7357 h h4 h17 _x32 h16 t h0 _x3 _x18 _x13 _x29 h7 _x17
  have h19 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h13)
  have h20 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h21 : p true 4 5 := Classical.byContradiction (fun t => c1905 h h13 _x31 h0 t h14 _x32 _x36 _x41)
  have h22 : ¬ p false 1 3 := fun t => c352 h h19 _x3 t h3 h20 h1
  have h23 : ¬ p true 0 2 := fun t => c73 h h12 t h10 _x29 h8 h21
  have h24 : ¬ p true 0 1 := fun t => c25 h h12 t h10 h6 h8 h21
  have h25 : p false 4 5 := Classical.byContradiction (fun t => c1616 h h22 h5 _x17 _x18 h18 _x9 _x13 t)
  have h26 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h23)
  have h27 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h24)
  exact c424 h h26 h27 h3 h17 h25 h1
theorem c7370 (_x31 : ¬ p true 1 5) (_x32 : ¬ p true 1 6) (_x41 : ¬ p true 4 6) (_x3 : p false 0 3) (_x18 : ¬ p false 3 6) (_x13 : ¬ p false 2 4) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7343 h t _x13 _x29 _x9 _x17)
  have h5 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h6 : ¬ p true 2 5 := fun t => c7356 h t _x3 _x18 _x13 _x29 _x9 _x17
  have h7 : p true 0 4 := Classical.byContradiction (fun t => c7367 h t _x3 _x18 _x13 _x29 _x9 _x17)
  have h8 : ¬ p true 0 5 := fun t => c135 h t h7 h3 h4 _x29 h1
  have h9 : ¬ p true 0 6 := fun t => c255 h t h7 h3 h4 _x29 h5
  have h10 : ¬ p true 5 6 := fun t => c7368 h t h9 h8 h6 h5 h4 h3 _x29 h2 h1
  have h11 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h6)
  have h12 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h13 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h14 : ¬ p false 2 3 := fun t => c358 h h12 _x3 t h11 h13 h0
  have h15 : p true 2 3 := Classical.byContradiction (fun t => c12 h h14 t)
  have h16 : p true 2 6 := Classical.byContradiction (fun t => c7369 h t _x31 _x32 _x41 _x3 _x18 _x13 _x29 _x9 _x17)
  have h17 : ¬ p true 4 5 := fun t => c781 h h2 h4 h16 h5 h1 t
  have h18 : ¬ p true 0 3 := fun t => c249 h h7 t h5 h16 h4 h2
  have h19 : ¬ p true 0 1 := fun t => c163 h h7 t _x29 h5 h16 h3
  have h20 : ¬ p true 0 2 := fun t => c223 h h7 t h16 h5 _x29 h2
  exact c3776 h h20 h18 h19 _x31 h17 h2 h5 h15 h10 h6 h4
theorem c7371 (_x32 : ¬ p true 1 6) (_x41 : ¬ p true 4 6) (_x3 : p false 0 3) (_x18 : ¬ p false 3 6) (_x13 : ¬ p false 2 4) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7343 h t _x13 _x29 _x9 _x17)
  have h5 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h6 : ¬ p true 2 5 := fun t => c7356 h t _x3 _x18 _x13 _x29 _x9 _x17
  have h7 : p true 0 4 := Classical.byContradiction (fun t => c7367 h t _x3 _x18 _x13 _x29 _x9 _x17)
  have h8 : ¬ p true 0 5 := fun t => c135 h t h7 h3 h4 _x29 h1
  have h9 : ¬ p true 0 6 := fun t => c255 h t h7 h3 h4 _x29 h5
  have h10 : ¬ p true 5 6 := fun t => c7368 h t h9 h8 h6 h5 h4 h3 _x29 h2 h1
  have h11 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h10)
  have h12 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h8)
  have h13 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h6)
  have h14 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h15 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h16 : p true 1 5 := Classical.byContradiction (fun t => c7370 h t _x32 _x41 _x3 _x18 _x13 _x29 _x9 _x17)
  have h17 : ¬ p true 0 3 := fun t => c127 h h7 t h1 h16 h4 h3
  have h18 : ¬ p true 2 6 := fun t => c833 h h16 h2 h3 t h5 h1
  have h19 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h18)
  have h20 : ¬ p false 3 4 := fun t => c688 h h12 _x3 t h0 h19 h13
  have h21 : ¬ p false 1 3 := fun t => c352 h h12 _x3 t h15 h19 h13
  have h22 : p true 3 4 := Classical.byContradiction (fun t => c16 h h20 t)
  have h23 : ¬ p true 0 2 := fun t => c79 h h7 t h4 h16 h1 h22
  have h24 : p true 0 1 := Classical.byContradiction (fun t => c1154 h t h23 h17 h8 _x32 h18 _x41 h10)
  have h25 : ¬ p true 2 3 := fun t => c63 h h7 h24 h16 h1 t h3
  have h26 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h25)
  have h27 : ¬ p false 1 2 := fun t => c356 h h12 _x3 h26 t h15 h11
  have h28 : ¬ p false 0 4 := fun t => c676 h t _x3 h26 h13 h11 h0
  have h29 : ¬ p false 1 5 := fun t => c360 h h12 _x3 h26 h19 h15 t
  have h30 : ¬ p false 4 5 := fun t => c674 h h14 _x3 h26 h13 t h0
  have h31 : ¬ p false 0 1 := fun t => c306 h _x3 t h15 h11 h13 h26
  exact c1286 h h31 h27 h21 h29 h28 _x13 h20 h30
theorem c7372 (_x41 : ¬ p true 4 6) (_x3 : p false 0 3) (_x18 : ¬ p false 3 6) (_x13 : ¬ p false 2 4) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7343 h t _x13 _x29 _x9 _x17)
  have h4 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h5 : ¬ p true 2 5 := fun t => c7356 h t _x3 _x18 _x13 _x29 _x9 _x17
  have h6 : p true 0 4 := Classical.byContradiction (fun t => c7367 h t _x3 _x18 _x13 _x29 _x9 _x17)
  have h7 : ¬ p true 0 5 := fun t => c135 h t h6 h2 h3 _x29 h0
  have h8 : ¬ p true 0 6 := fun t => c255 h t h6 h2 h3 _x29 h4
  have h9 : ¬ p true 5 6 := fun t => c7368 h t h8 h7 h5 h4 h3 h2 _x29 h1 h0
  have h10 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h9)
  have h11 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h5)
  have h12 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h13 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h14 : p true 1 6 := Classical.byContradiction (fun t => c7371 h t _x41 _x3 _x18 _x13 _x29 _x9 _x17)
  have h15 : ¬ p true 4 5 := fun t => c759 h h14 h3 h2 t h0 h4
  have h16 : ¬ p true 0 3 := fun t => c247 h h6 t h4 h14 h3 h2
  have h17 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h15)
  have h18 : ¬ p false 2 3 := fun t => c674 h h12 _x3 t h11 h17 h13
  have h19 : p true 2 3 := Classical.byContradiction (fun t => c12 h h18 t)
  have h20 : ¬ p true 0 1 := fun t => c183 h h6 t h14 h4 h19 h2
  have h21 : ¬ p true 0 2 := fun t => c209 h h6 t h19 h4 h14 h1
  have h22 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h20)
  have h23 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h21)
  have h24 : p true 1 5 := Classical.byContradiction (fun t => c3833 h h21 h20 h16 h2 h15 t h4 _x29 h9 h5 h3)
  have h25 : ¬ p false 1 2 := fun t => c386 h h12 h22 t h11 h17 h13
  have h26 : ¬ p false 3 4 := fun t => c656 h _x3 h23 h11 h10 h13 t
  have h27 : ¬ p true 2 6 := fun t => c833 h h24 h1 h2 t h4 h0
  have h28 : p false 1 5 := Classical.byContradiction (fun t => c3856 h h17 _x17 t h26 h18 _x9 h13 h11 h25 _x3 h23 h22)
  have h29 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h27)
  exact c412 h h23 h22 h28 h17 h13 h29
theorem c7373 (_x32 : p true 1 6) (_x3 : p false 0 3) (_x18 : ¬ p false 3 6) (_x13 : ¬ p false 2 4) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7343 h t _x13 _x29 _x9 _x17)
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c7372 h t _x3 _x18 _x13 _x29 _x9 _x17)
  have h5 : ¬ p true 1 5 := fun t => c763 h t h1 h2 h4 h0 h3
  have h6 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h5)
  have h7 : p true 0 4 := Classical.byContradiction (fun t => c7367 h t _x3 _x18 _x13 _x29 _x9 _x17)
  have h8 : ¬ p true 0 2 := fun t => c193 h h7 t h1 _x29 h0 h4
  have h9 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h8)
  have h10 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h11 : ¬ p true 2 5 := fun t => c7356 h t _x3 _x18 _x13 _x29 _x9 _x17
  have h12 : ¬ p true 0 5 := fun t => c135 h t h7 h2 h1 _x29 h3
  have h13 : ¬ p true 0 6 := fun t => c255 h t h7 h2 h1 _x29 h0
  have h14 : ¬ p true 5 6 := fun t => c7368 h t h13 h12 h11 h0 h1 h2 _x29 h10 h3
  have h15 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h14)
  have h16 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h11)
  have h17 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h18 : ¬ p true 4 5 := fun t => c759 h _x32 h1 h2 t h3 h0
  have h19 : ¬ p true 0 3 := fun t => c247 h h7 t h0 _x32 h1 h2
  have h20 : ¬ p false 0 4 := fun t => c7362 h h4 _x32 h14 t h11 _x3 h0 h1 h2 h17 _x29 h10 h3
  have h21 : ¬ p true 2 3 := fun t => c3814 h h3 h0 h2 t h10 _x29 _x32 h4 h14 h11 h1
  have h22 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h18)
  have h23 : p true 0 1 := Classical.byContradiction (fun t => c3833 h h8 t h19 h2 h18 h5 h0 _x29 h14 h11 h1)
  have h24 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h21)
  have h25 : ¬ p true 2 6 := fun t => c163 h h7 h23 _x29 h0 t h2
  have h26 : ¬ p false 4 6 := fun t => c674 h h17 _x3 h24 h16 h22 t
  have h27 : ¬ p false 1 6 := fun t => c358 h h17 _x3 h24 h16 h6 t
  have h28 : ¬ p false 3 4 := fun t => c622 h h17 h9 h24 t h22 h15
  have h29 : ¬ p false 1 3 := fun t => c322 h h17 h9 h24 t h6 h15
  have h30 : ¬ p false 1 2 := fun t => c7325 h h15 h24 h20 h6 _x18 h9 t _x13 h17 _x9 _x17
  have h31 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h25)
  have h32 : p false 0 1 := Classical.byContradiction (fun t => c1280 h t h30 h29 h27 h20 _x13 h28 h26)
  exact c294 h _x3 h32 h6 h15 h31 h24
theorem c7374 (_x3 : p false 0 3) (_x18 : ¬ p false 3 6) (_x13 : ¬ p false 2 4) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7343 h t _x13 _x29 _x9 _x17)
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h4 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h6 : ¬ p true 2 5 := fun t => c7356 h t _x3 _x18 _x13 _x29 _x9 _x17
  have h7 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h6)
  have h8 : p true 0 4 := Classical.byContradiction (fun t => c7367 h t _x3 _x18 _x13 _x29 _x9 _x17)
  have h9 : ¬ p true 0 5 := fun t => c135 h t h8 h2 h1 _x29 h5
  have h10 : ¬ p true 0 6 := fun t => c255 h t h8 h2 h1 _x29 h0
  have h11 : ¬ p true 5 6 := fun t => c7368 h t h10 h9 h6 h0 h1 h2 _x29 h4 h5
  have h12 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h11)
  have h13 : p true 4 6 := Classical.byContradiction (fun t => c7372 h t _x3 _x18 _x13 _x29 _x9 _x17)
  have h14 : ¬ p true 0 2 := fun t => c193 h h8 t h1 _x29 h0 h13
  have h15 : ¬ p true 1 5 := fun t => c763 h t h1 h2 h13 h0 h5
  have h16 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h14)
  have h17 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h15)
  have h18 : ¬ p true 1 6 := fun t => c7373 h t _x3 _x18 _x13 _x29 _x9 _x17
  have h19 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h18)
  have h20 : ¬ p false 1 3 := fun t => c336 h _x3 h16 h7 h12 h19 t
  have h21 : ¬ p false 2 3 := fun t => c358 h h3 _x3 t h7 h17 h19
  have h22 : p true 2 3 := Classical.byContradiction (fun t => c12 h h21 t)
  have h23 : ¬ p true 0 1 := fun t => c145 h h8 t h1 h22 h0 h13
  have h24 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h23)
  have h25 : ¬ p false 0 4 := fun t => c4853 h h2 t _x3 h16 h24
  have h26 : p false 4 6 := Classical.byContradiction (fun t => c1615 h h20 h21 _x17 _x18 h25 _x9 _x13 t)
  have h27 : p false 4 5 := Classical.byContradiction (fun t => c1616 h h20 h21 _x17 _x18 h25 _x9 _x13 t)
  exact c424 h h16 h24 h19 h26 h27 h7
theorem c7375 (_x20 : p false 4 6) (_x15 : p false 2 6) (_x11 : p false 1 6) (_x5 : p false 0 5) (_x2 : p false 0 2) (_x1 : p false 0 1) (_x10 : p false 1 5) (_x14 : p false 2 5) (_x3 : ¬ p false 0 3) (_x18 : ¬ p false 3 6) (_x13 : ¬ p false 2 4) (_x6 : p false 0 6) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : ¬ p false 0 4 := fun t => c452 h t _x2 _x14 _x10 _x11 _x20
  have h1 : ¬ p false 4 5 := fun t => c412 h _x2 _x1 _x10 t _x20 _x15
  exact c7220 h _x18 _x3 h1 _x5 h0 _x11 _x14 _x13 _x6 _x9 _x17
theorem c7376 (_x12 : ¬ p false 2 3) (_x20 : ¬ p false 4 6) (_x15 : p false 2 6) (_x11 : p false 1 6) (_x2 : p false 0 2) (_x10 : p false 1 5) (_x3 : ¬ p false 0 3) (_x18 : ¬ p false 3 6) (_x13 : ¬ p false 2 4) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 0 4 := Classical.byContradiction (fun t => c1620 h _x3 _x12 _x17 _x18 t _x9 _x13 _x20)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c1617 h _x3 _x12 _x17 _x18 _x9 _x13 t _x20)
  exact c460 h h0 _x2 _x15 _x11 _x10 h1
theorem c7377 (_x25 : p true 0 4) (_x41 : p true 4 6) (_x18 : ¬ p false 3 6) (_x13 : ¬ p false 2 4) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : ¬ p false 0 3 := fun t => c7374 h t _x18 _x13 _x29 _x9 _x17
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c3 h h0 t)
  have h2 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7343 h t _x13 _x29 _x9 _x17)
  have h5 : ¬ p true 0 2 := fun t => c197 h h1 t h4 h3 _x41 h2
  have h6 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h5)
  have h7 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h8 : ¬ p true 0 1 := fun t => c149 h h1 t h4 h7 _x41 h2
  have h9 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h8)
  have h10 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h11 : ¬ p true 1 5 := fun t => c763 h t h4 h7 _x41 h2 h10
  have h12 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h11)
  have h13 : ¬ p true 2 5 := fun t => c769 h h3 h4 t h10 h2 _x41
  have h14 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h13)
  have h15 : ¬ p true 5 6 := fun t => c765 h _x29 h4 h7 _x41 t h10
  have h16 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h15)
  have h17 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h18 : ¬ p true 0 5 := fun t => c135 h t _x25 h7 h4 _x29 h10
  have h19 : ¬ p true 1 6 := fun t => c247 h _x25 h1 h2 t h4 h7
  have h20 : ¬ p true 2 6 := fun t => c249 h _x25 h1 h2 t h4 h3
  have h21 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h18)
  have h22 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h19)
  have h23 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h20)
  have h24 : ¬ p false 4 6 := fun t => c7375 h t h23 h22 h21 h6 h9 h12 h14 h0 _x18 _x13 h17 _x9 _x17
  have h25 : p false 2 3 := Classical.byContradiction (fun t => c7376 h t h24 h23 h22 h6 h12 h0 _x18 _x13 _x9 _x17)
  have h26 : p false 0 4 := Classical.byContradiction (fun t => c7286 h h0 t _x18 h24 h14 h16 h9 _x13 h17 _x9 _x17)
  have h27 : ¬ p false 1 3 := fun t => c322 h h17 h6 h25 t h12 h16
  have h28 : ¬ p false 4 5 := fun t => c460 h h26 h6 h23 h22 h12 t
  exact c1622 h h0 h27 _x17 _x18 _x9 _x13 h28 h24
theorem c7378 (_x41 : p true 4 6) (_x18 : ¬ p false 3 6) (_x13 : ¬ p false 2 4) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : ¬ p false 0 3 := fun t => c7374 h t _x18 _x13 _x29 _x9 _x17
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c3 h h0 t)
  have h2 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7343 h t _x13 _x29 _x9 _x17)
  have h4 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h8 : ¬ p true 5 6 := fun t => c765 h _x29 h3 h4 _x41 t h7
  have h9 : ¬ p true 2 5 := fun t => c769 h h6 h3 t h7 h2 _x41
  have h10 : ¬ p true 1 5 := fun t => c763 h t h3 h4 _x41 h2 h7
  have h11 : ¬ p true 0 6 := fun t => c227 h t h1 _x29 h3 h4 _x41
  have h12 : ¬ p true 0 1 := fun t => c149 h h1 t h3 h4 _x41 h2
  have h13 : ¬ p true 0 2 := fun t => c197 h h1 t h3 h6 _x41 h2
  have h14 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h8)
  have h15 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h9)
  have h16 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h10)
  have h17 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h12)
  have h18 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h13)
  have h19 : ¬ p true 0 4 := fun t => c7377 h t _x41 _x18 _x13 _x29 _x9 _x17
  have h20 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h19)
  have h21 : p true 4 5 := Classical.byContradiction (fun t => c1099 h h12 h13 h19 h11 h10 h9 t h8)
  have h22 : ¬ p true 2 6 := fun t => c785 h _x29 h3 t _x41 h21 h7
  have h23 : ¬ p true 0 5 := fun t => c107 h t h1 _x29 h3 h4 h21
  have h24 : ¬ p true 1 6 := fun t => c759 h t h3 h4 h21 h7 h2
  have h25 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h22)
  have h26 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h23)
  have h27 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h24)
  have h28 : ¬ p false 4 6 := fun t => c7375 h t h25 h27 h26 h18 h17 h16 h15 h0 _x18 _x13 h5 _x9 _x17
  have h29 : ¬ p false 4 5 := fun t => c460 h h20 h18 h25 h27 h16 t
  have h30 : p false 2 3 := Classical.byContradiction (fun t => c7376 h t h28 h25 h27 h18 h16 h0 _x18 _x13 _x9 _x17)
  have h31 : p false 1 3 := Classical.byContradiction (fun t => c1622 h h0 t _x17 _x18 _x9 _x13 h29 h28)
  exact c322 h h5 h18 h30 h31 h16 h14
theorem c7379 (_x40 : p true 4 5) (_x10 : p false 1 5) (_x14 : p false 2 5) (_x11 : p false 1 6) (_x18 : ¬ p false 3 6) (_x13 : ¬ p false 2 4) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : ¬ p true 4 6 := fun t => c7378 h t _x18 _x13 _x29 _x9 _x17
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h0)
  have h2 : ¬ p false 0 3 := fun t => c7374 h t _x18 _x13 _x29 _x9 _x17
  have h3 : p true 0 3 := Classical.byContradiction (fun t => c3 h h2 t)
  have h4 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7343 h t _x13 _x29 _x9 _x17)
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h8 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h9 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h10 : ¬ p true 0 1 := fun t => c29 h h3 t h5 h6 _x40 h9
  have h11 : ¬ p true 0 5 := fun t => c107 h t h3 _x29 h5 h6 _x40
  have h12 : ¬ p true 2 6 := fun t => c781 h h8 h5 t h4 h9 _x40
  have h13 : ¬ p true 0 2 := fun t => c77 h h3 t h5 h8 _x40 h9
  have h14 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h10)
  have h15 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h11)
  have h16 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h12)
  have h17 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h13)
  exact c7375 h h1 h16 _x11 h15 h17 h14 _x10 _x14 h2 _x18 _x13 h7 _x9 _x17
theorem c7380 (_x36 : ¬ p true 2 6) (_x31 : ¬ p true 1 5) (_x27 : ¬ p true 0 6) (_x26 : ¬ p true 0 5) (_x1 : p false 0 1) (_x40 : ¬ p true 4 5) (_x10 : p false 1 5) (_x14 : p false 2 5) (_x32 : ¬ p true 1 6) (_x41 : ¬ p true 4 6) (_x24 : p true 0 3) (_x28 : p true 1 2) (_x30 : p true 1 4) (_x38 : p true 3 5) : False := by
  have h0 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c1905 h _x26 _x31 t _x40 _x27 _x32 _x36 _x41)
  have h3 : ¬ p false 0 4 := fun t => c408 h t _x1 _x10 _x14 h1 h0
  have h4 : ¬ p true 0 4 := fun t => c129 h t _x24 _x38 h2 _x28 _x30
  exact c4 h h3 h4
theorem c7381 (_x1 : p false 0 1) (_x40 : ¬ p true 4 5) (_x10 : p false 1 5) (_x14 : p false 2 5) (_x32 : ¬ p true 1 6) (_x41 : ¬ p true 4 6) (_x3 : ¬ p false 0 3) (_x18 : ¬ p false 3 6) (_x28 : p true 1 2) (_x13 : ¬ p false 2 4) (_x29 : p true 1 3) (_x30 : p true 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h1 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h3 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h4 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h8 : ¬ p false 0 2 := fun t => c424 h t _x1 h1 h2 h0 _x14
  have h9 : ¬ p false 1 2 := fun t => c386 h h6 _x1 t _x14 h0 h2
  have h10 : p true 0 2 := Classical.byContradiction (fun t => c2 h h8 t)
  have h11 : ¬ p true 0 5 := fun t => c91 h t h10 h5 _x30 _x29 h7
  have h12 : ¬ p true 0 6 := fun t => c211 h t h10 h5 _x30 _x29 h4
  have h13 : ¬ p true 1 5 := fun t => c93 h h3 h10 h5 _x30 t h7
  have h14 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h11)
  have h15 : p true 2 6 := Classical.byContradiction (fun t => c7380 h t h13 h12 h11 _x1 _x40 _x10 _x14 _x32 _x41 h3 _x28 _x30 h7)
  have h16 : ¬ p true 5 6 := fun t => c817 h _x30 _x29 h7 t h15 h5
  have h17 : ¬ p true 0 4 := fun t => c249 h t h3 h4 h15 _x28 _x30
  have h18 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h16)
  have h19 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h17)
  have h20 : ¬ p false 2 6 := fun t => c408 h h19 _x1 _x10 _x14 t h2
  have h21 : p false 1 3 := Classical.byContradiction (fun t => c6006 h _x14 h8 h2 _x3 _x1 t h19 _x18 h1 h18 h0 h14 _x17)
  have h22 : p false 3 4 := Classical.byContradiction (fun t => c1428 h h8 h9 _x13 h20 _x3 t _x17 _x18)
  exact c594 h h6 h19 h22 h21 _x10 h18
theorem c7382 (_x23 : p true 0 2) (_x26 : ¬ p true 0 5) (_x36 : ¬ p true 2 6) (_x35 : ¬ p true 2 5) (_x40 : ¬ p true 4 5) (_x32 : ¬ p true 1 6) (_x24 : p true 0 3) (_x39 : p true 3 6) (_x28 : p true 1 2) (_x34 : p true 2 4) (_x29 : p true 1 3) (_x30 : p true 1 4) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 0 6 := fun t => c211 h t _x23 _x34 _x30 _x29 _x39
  have h1 : ¬ p true 1 5 := fun t => c93 h _x24 _x23 _x34 _x30 t _x38
  exact c5148 h _x32 _x35 h0 _x36 _x26 _x40 _x24 h1 _x30 _x28 _x23
theorem c7383 (_x26 : ¬ p true 0 5) (_x36 : ¬ p true 2 6) (_x35 : ¬ p true 2 5) (_x40 : ¬ p true 4 5) (_x10 : p false 1 5) (_x14 : p false 2 5) (_x32 : ¬ p true 1 6) (_x41 : ¬ p true 4 6) (_x24 : p true 0 3) (_x39 : p true 3 6) (_x28 : p true 1 2) (_x34 : p true 2 4) (_x29 : p true 1 3) (_x30 : p true 1 4) (_x38 : p true 3 5) : False := by
  have h0 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h2 : ¬ p true 0 2 := fun t => c7382 h t _x26 _x36 _x35 _x40 _x32 _x24 _x39 _x28 _x34 _x29 _x30 _x38
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h2)
  have h4 : ¬ p false 0 4 := fun t => c452 h t h3 _x14 _x10 h0 h1
  have h5 : p true 0 4 := Classical.byContradiction (fun t => c4 h h4 t)
  have h6 : ¬ p true 0 6 := fun t => c255 h t h5 _x34 _x28 _x29 _x39
  have h7 : ¬ p true 1 5 := fun t => c127 h h5 _x24 _x38 t _x28 _x34
  exact c1905 h _x26 h7 _x35 _x40 h6 _x32 _x36 _x41
theorem c7384 (_x10 : p false 1 5) (_x14 : p false 2 5) (_x32 : ¬ p true 1 6) (_x18 : ¬ p false 3 6) (_x13 : ¬ p false 2 4) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h1 : ¬ p true 4 6 := fun t => c7378 h t _x18 _x13 _x29 _x9 _x17
  have h2 : ¬ p false 0 3 := fun t => c7374 h t _x18 _x13 _x29 _x9 _x17
  have h3 : p true 0 3 := Classical.byContradiction (fun t => c3 h h2 t)
  have h4 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7343 h t _x13 _x29 _x9 _x17)
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h8 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h9 : ¬ p true 4 5 := fun t => c7379 h t _x10 _x14 h0 _x18 _x13 _x29 _x9 _x17
  have h10 : ¬ p false 0 1 := fun t => c7381 h t h9 _x10 _x14 _x32 h1 h2 _x18 h5 _x13 _x29 h7 _x17
  have h11 : p true 0 1 := Classical.byContradiction (fun t => c1 h h10 t)
  have h12 : ¬ p true 2 5 := fun t => c49 h h3 h11 h7 h6 t h8
  have h13 : ¬ p true 2 6 := fun t => c169 h h3 h11 h7 h6 t h4
  have h14 : p true 0 5 := Classical.byContradiction (fun t => c7383 h t h13 h12 h9 _x10 _x14 _x32 h1 h3 h4 h5 h6 _x29 h7 h8)
  have h15 : ¬ p true 0 2 := fun t => c91 h h14 t h6 h7 _x29 h8
  have h16 : ¬ p true 2 3 := fun t => c47 h h14 h11 h7 h6 t h8
  have h17 : ¬ p true 0 4 := fun t => c135 h h14 t h6 h5 _x29 h8
  have h18 : ¬ p true 3 4 := fun t => c27 h h14 h11 h5 h6 t h8
  exact c1493 h h15 h16 h12 h13 h17 h18 h9 h1
theorem c7385 (_x26 : p true 0 5) (_x35 : ¬ p true 2 5) (_x23 : ¬ p true 0 2) (_x36 : ¬ p true 2 6) (_x25 : ¬ p true 0 4) (_x31 : p true 1 5) (_x41 : ¬ p true 4 6) (_x24 : p true 0 3) (_x28 : p true 1 2) (_x34 : p true 2 4) (_x29 : p true 1 3) (_x30 : p true 1 4) : False := by
  have h0 : ¬ p true 4 5 := fun t => c107 h _x26 _x24 _x29 _x28 _x34 t
  have h1 : ¬ p true 3 4 := fun t => c125 h _x26 _x24 t _x34 _x28 _x31
  have h2 : ¬ p true 2 3 := fun t => c119 h _x26 _x24 t _x34 _x30 _x31
  exact c1493 h _x23 h2 _x35 _x36 _x25 h1 h0 _x41
theorem c7386 (_x1 : ¬ p false 0 1) (_x7 : ¬ p false 1 2) (_x5 : p false 0 5) (_x10 : ¬ p false 1 5) (_x14 : p false 2 5) (_x20 : p false 4 6) (_x3 : ¬ p false 0 3) (_x18 : ¬ p false 3 6) (_x6 : p false 0 6) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c1233 h _x1 _x7 _x9 _x10 _x3 t _x17 _x18)
  have h1 : p false 2 3 := Classical.byContradiction (fun t => c1234 h _x1 _x7 _x9 _x10 _x3 t _x17 _x18)
  exact c730 h _x6 _x5 _x14 h1 h0 _x20
theorem c7387 (_x14 : p false 2 5) (_x32 : ¬ p true 1 6) (_x18 : ¬ p false 3 6) (_x13 : ¬ p false 2 4) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h1 : ¬ p true 4 6 := fun t => c7378 h t _x18 _x13 _x29 _x9 _x17
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h1)
  have h3 : ¬ p false 0 3 := fun t => c7374 h t _x18 _x13 _x29 _x9 _x17
  have h4 : p true 0 3 := Classical.byContradiction (fun t => c3 h h3 t)
  have h5 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7343 h t _x13 _x29 _x9 _x17)
  have h7 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h9 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h10 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h11 : ¬ p false 1 5 := fun t => c7384 h t _x14 _x32 _x18 _x13 _x29 _x9 _x17
  have h12 : p true 1 5 := Classical.byContradiction (fun t => c10 h h11 t)
  have h13 : ¬ p true 0 4 := fun t => c127 h t h4 h10 h12 h6 h7
  have h14 : ¬ p true 2 6 := fun t => c833 h h12 h9 h7 t h5 h10
  have h15 : ¬ p true 0 2 := fun t => c93 h h4 t h7 h9 h12 h10
  have h16 : ¬ p true 2 5 := fun t => c7332 h t h4 h12 h5 h14 h7 _x29 h9 h10
  have h17 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h13)
  have h18 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h15)
  have h19 : ¬ p true 0 5 := fun t => c7385 h t h16 h15 h14 h13 h12 h1 h4 h6 h7 _x29 h9
  have h20 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h19)
  have h21 : ¬ p false 1 2 := fun t => c486 h h20 h17 h2 h0 t _x14
  have h22 : p false 0 1 := Classical.byContradiction (fun t => c7386 h t h21 h20 h11 _x14 h2 h3 _x18 h8 _x9 _x17)
  have h23 : ¬ p false 4 5 := fun t => c424 h h18 h22 h0 h2 t _x14
  have h24 : p true 4 5 := Classical.byContradiction (fun t => c19 h h23 t)
  have h25 : ¬ p true 0 1 := fun t => c29 h h4 t h6 h7 h24 h10
  have h26 : ¬ p true 5 6 := fun t => c761 h _x29 h6 h7 h24 t h5
  exact c1149 h h25 h15 h13 h19 _x32 h14 h1 h26
theorem c7388 (_x31 : p true 1 5) (_x35 : p true 2 5) (_x24 : p true 0 3) (_x39 : p true 3 6) (_x34 : p true 2 4) (_x29 : p true 1 3) (_x30 : p true 1 4) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 2 6 := fun t => c833 h _x31 _x30 _x34 t _x39 _x38
  exact c7332 h _x35 _x24 _x31 _x39 h0 _x34 _x29 _x30 _x38
theorem c7389 (_x36 : ¬ p true 2 6) (_x14 : ¬ p false 2 5) (_x32 : ¬ p true 1 6) (_x41 : ¬ p true 4 6) (_x3 : ¬ p false 0 3) (_x18 : ¬ p false 3 6) (_x28 : p true 1 2) (_x13 : ¬ p false 2 4) (_x29 : p true 1 3) (_x30 : p true 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h2 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h3 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h5 : ¬ p true 1 5 := fun t => c7388 h t h4 h3 h2 h1 _x29 _x30 h0
  have h6 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h5)
  have h7 : ¬ p true 0 5 := fun t => c111 h t h3 _x29 _x30 h1 h4
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h7)
  have h9 : ¬ p true 0 4 := fun t => c129 h t h3 h0 h4 _x28 _x30
  have h10 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h9)
  have h11 : ¬ p true 5 6 := fun t => c825 h _x30 _x29 h2 t h4 h1
  have h12 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h11)
  have h13 : ¬ p true 0 1 := fun t => c49 h h3 t _x30 h1 h4 h0
  have h14 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h15 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h16 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h17 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h18 : p true 0 2 := Classical.byContradiction (fun t => c1149 h h13 t h9 h7 _x32 _x36 _x41 h11)
  have h19 : ¬ p false 1 2 := fun t => c488 h h8 h10 h15 h17 t h6
  have h20 : ¬ p true 4 5 := fun t => c77 h h3 h18 _x28 _x30 t h0
  have h21 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h20)
  have h22 : ¬ p false 0 2 := fun t => c460 h h10 t h17 h14 h6 h21
  have h23 : p false 3 4 := Classical.byContradiction (fun t => c1433 h h22 h19 _x13 _x14 _x3 t _x17 _x18)
  have h24 : p false 1 3 := Classical.byContradiction (fun t => c1434 h h22 h19 _x13 _x14 _x3 t _x17 _x18)
  exact c5224 h h24 h4 h1 h6 h16 h23 h12 _x28 _x29 h18 h0
theorem c7390 (_x2 : ¬ p false 0 2) (_x23 : p true 0 2) (_x7 : ¬ p false 1 2) (_x10 : p false 1 5) (_x21 : p false 5 6) (_x14 : ¬ p false 2 5) (_x3 : ¬ p false 0 3) (_x18 : ¬ p false 3 6) (_x28 : p true 1 2) (_x13 : ¬ p false 2 4) (_x29 : p true 1 3) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h4 : p false 3 4 := Classical.byContradiction (fun t => c1433 h _x2 _x7 _x13 _x14 _x3 t _x17 _x18)
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c1434 h _x2 _x7 _x13 _x14 _x3 t _x17 _x18)
  exact c5224 h h5 h0 h1 _x10 h2 h4 _x21 _x28 _x29 _x23 h3
theorem c7391 (_x15 : ¬ p false 2 6) (_x7 : ¬ p false 1 2) (_x10 : p false 1 5) (_x4 : p false 0 4) (_x21 : p false 5 6) (_x14 : ¬ p false 2 5) (_x3 : ¬ p false 0 3) (_x18 : ¬ p false 3 6) (_x13 : ¬ p false 2 4) (_x6 : p false 0 6) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c1414 h _x7 _x13 _x14 _x15 _x3 t _x17 _x18)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c1413 h _x7 _x13 _x14 _x15 _x3 t _x17 _x18)
  exact c594 h _x6 _x4 h1 h0 _x10 _x21
theorem c7392 (_x7 : ¬ p false 1 2) (_x19 : p false 4 5) (_x10 : p false 1 5) (_x4 : p false 0 4) (_x21 : p false 5 6) (_x14 : ¬ p false 2 5) (_x11 : p false 1 6) (_x3 : ¬ p false 0 3) (_x18 : ¬ p false 3 6) (_x28 : p true 1 2) (_x13 : ¬ p false 2 4) (_x29 : p true 1 3) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c7391 h t _x7 _x10 _x4 _x21 _x14 _x3 _x18 _x13 h0 _x17)
  have h2 : ¬ p false 0 2 := fun t => c460 h _x4 t h1 _x11 _x10 _x19
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c2 h h2 t)
  exact c7390 h h2 h3 _x7 _x10 _x21 _x14 _x3 _x18 _x28 _x13 _x29 _x17
theorem c7393 (_x32 : ¬ p true 1 6) (_x18 : ¬ p false 3 6) (_x13 : ¬ p false 2 4) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : ¬ p true 4 6 := fun t => c7378 h t _x18 _x13 _x29 _x9 _x17
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h0)
  have h2 : ¬ p false 0 3 := fun t => c7374 h t _x18 _x13 _x29 _x9 _x17
  have h3 : p true 0 3 := Classical.byContradiction (fun t => c3 h h2 t)
  have h4 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7343 h t _x13 _x29 _x9 _x17)
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h8 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h9 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h10 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h11 : ¬ p false 2 5 := fun t => c7387 h t _x32 _x18 _x13 _x29 _x9 _x17
  have h12 : p true 2 5 := Classical.byContradiction (fun t => c14 h h11 t)
  have h13 : ¬ p true 5 6 := fun t => c825 h h8 _x29 h4 t h12 h6
  have h14 : ¬ p true 0 4 := fun t => c129 h t h3 h9 h12 h5 h8
  have h15 : ¬ p true 0 1 := fun t => c49 h h3 t h8 h6 h12 h9
  have h16 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h13)
  have h17 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h14)
  have h18 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h15)
  have h19 : ¬ p true 1 5 := fun t => c7388 h t h12 h3 h4 h6 _x29 h8 h9
  have h20 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h19)
  have h21 : p true 2 6 := Classical.byContradiction (fun t => c7389 h t h11 _x32 h0 h2 _x18 h5 _x13 _x29 h8 _x17)
  have h22 : ¬ p true 4 5 := fun t => c781 h h8 h5 h21 h4 h9 t
  have h23 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h22)
  have h24 : p false 1 2 := Classical.byContradiction (fun t => c7392 h t h23 h20 h17 h16 h11 h10 h2 _x18 h5 _x13 _x29 _x17)
  have h25 : ¬ p false 2 6 := fun t => c392 h h17 h18 h24 t h16 h23
  have h26 : ¬ p false 0 2 := fun t => c436 h h17 t h24 h20 h16 h1
  have h27 : p false 3 4 := Classical.byContradiction (fun t => c5967 h _x18 h11 h17 _x13 h25 h26 h23 h16 h10 t _x17)
  have h28 : p true 0 2 := Classical.byContradiction (fun t => c2 h h26 t)
  have h29 : p false 1 3 := Classical.byContradiction (fun t => c1419 h h26 _x13 h11 h25 h2 t _x17 _x18)
  exact c5224 h h29 h12 h6 h20 h7 h27 h16 h5 _x29 h28 h9
theorem c7394 (_x36 : p true 2 6) (_x31 : ¬ p true 1 5) (_x23 : ¬ p true 0 2) (_x42 : ¬ p true 5 6) (_x40 : ¬ p true 4 5) (_x24 : p true 0 3) (_x35 : ¬ p true 2 5) (_x29 : p true 1 3) (_x28 : p true 1 2) (_x30 : p true 1 4) (_x39 : p true 3 6) (_x34 : p true 2 4) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c3760 h _x24 _x23 t _x31 _x40 _x36 _x39 _x29 _x34 _x30 _x42 _x35 _x28)
  exact c169 h _x24 h0 _x30 _x34 _x36 _x39
theorem c7395 (_x15 : p false 2 6) (_x21 : p false 5 6) (_x10 : p false 1 5) (_x2 : p false 0 2) (_x14 : p false 2 5) (_x4 : p false 0 4) (_x19 : p false 4 5) (_x20 : p false 4 6) (_x3 : ¬ p false 0 3) (_x18 : ¬ p false 3 6) (_x6 : p false 0 6) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : ¬ p false 1 2 := fun t => c434 h _x6 _x2 t _x10 _x19 _x20
  have h1 : ¬ p false 1 6 := fun t => c452 h _x4 _x2 _x14 _x10 t _x20
  have h2 : ¬ p false 0 1 := fun t => c408 h _x4 t _x10 _x14 _x15 _x20
  have h3 : p false 2 3 := Classical.byContradiction (fun t => c6260 h h1 _x19 _x9 _x4 _x15 _x20 _x21 h2 _x14 t _x2 _x17)
  have h4 : p false 3 4 := Classical.byContradiction (fun t => c1228 h h2 h0 _x9 h1 _x3 t _x17 _x18)
  exact c714 h _x6 _x4 h4 h3 _x14 _x21
theorem c7396 (_x42 : ¬ p true 5 6) (_x10 : p false 1 5) (_x18 : ¬ p false 3 6) (_x13 : ¬ p false 2 4) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h1 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h3 : ¬ p false 0 3 := fun t => c7374 h t _x18 _x13 _x29 _x9 _x17
  have h4 : p true 0 3 := Classical.byContradiction (fun t => c3 h h3 t)
  have h5 : p true 1 6 := Classical.byContradiction (fun t => c7393 h t _x18 _x13 _x29 _x9 _x17)
  have h6 : ¬ p true 0 2 := fun t => c213 h h4 t h2 h0 h5 h1
  have h7 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h6)
  have h8 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h9 : ¬ p true 2 5 := fun t => c831 h h5 h0 h2 t h8 h1
  have h10 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h9)
  have h11 : p true 1 2 := Classical.byContradiction (fun t => c7343 h t _x13 _x29 _x9 _x17)
  have h12 : ¬ p true 0 4 := fun t => c247 h t h4 h1 h5 h11 h2
  have h13 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h12)
  have h14 : ¬ p true 4 5 := fun t => c759 h h5 h11 h2 t h8 h1
  have h15 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h14)
  have h16 : ¬ p true 4 6 := fun t => c7378 h t _x18 _x13 _x29 _x9 _x17
  have h17 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h16)
  have h18 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h19 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h20 : ¬ p false 2 6 := fun t => c7395 h t h19 _x10 h7 h10 h13 h15 h17 h3 _x18 h18 _x9 _x17
  have h21 : p true 2 6 := Classical.byContradiction (fun t => c15 h h20 t)
  have h22 : ¬ p true 1 5 := fun t => c833 h t h0 h2 h21 h1 h8
  exact c7394 h h21 h22 h6 _x42 h14 h4 h9 _x29 h11 h0 h1 h2
theorem c7397 (_x42 : p true 5 6) (_x23 : ¬ p true 0 2) (_x35 : ¬ p true 2 5) (_x25 : ¬ p true 0 4) (_x40 : ¬ p true 4 5) (_x32 : p true 1 6) (_x41 : ¬ p true 4 6) (_x28 : p true 1 2) (_x34 : p true 2 4) (_x29 : p true 1 3) (_x30 : p true 1 4) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 2 6 := fun t => c817 h _x30 _x29 _x38 _x42 t _x34
  have h1 : ¬ p true 3 4 := fun t => c755 h _x32 _x28 _x34 t _x38 _x42
  have h2 : ¬ p true 2 3 := fun t => c827 h _x32 _x30 _x34 t _x38 _x42
  exact c1493 h _x23 h2 _x35 h0 _x25 h1 _x40 _x41
theorem c7398 (_x11 : p false 1 6) (_x5 : p false 0 5) (_x15 : p false 2 6) (_x10 : ¬ p false 1 5) (_x14 : p false 2 5) (_x4 : p false 0 4) (_x19 : p false 4 5) (_x20 : p false 4 6) (_x3 : ¬ p false 0 3) (_x18 : ¬ p false 3 6) (_x6 : p false 0 6) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : ¬ p false 1 2 := fun t => c484 h _x6 _x4 _x19 _x14 t _x11
  have h1 : ¬ p false 0 1 := fun t => c420 h _x4 t _x11 _x15 _x14 _x19
  exact c7386 h h1 h0 _x5 _x10 _x14 _x20 _x3 _x18 _x6 _x9 _x17
theorem c7399 (_x18 : ¬ p false 3 6) (_x13 : ¬ p false 2 4) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7343 h t _x13 _x29 _x9 _x17)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h5 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h6 : ¬ p false 0 3 := fun t => c7374 h t _x18 _x13 _x29 _x9 _x17
  have h7 : p true 0 3 := Classical.byContradiction (fun t => c3 h h6 t)
  have h8 : ¬ p true 4 6 := fun t => c7378 h t _x18 _x13 _x29 _x9 _x17
  have h9 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h8)
  have h10 : p true 1 6 := Classical.byContradiction (fun t => c7393 h t _x18 _x13 _x29 _x9 _x17)
  have h11 : ¬ p true 4 5 := fun t => c759 h h10 h0 h1 t h4 h5
  have h12 : ¬ p true 0 4 := fun t => c247 h t h7 h5 h10 h0 h1
  have h13 : ¬ p true 2 5 := fun t => c831 h h10 h3 h1 t h4 h5
  have h14 : ¬ p true 0 2 := fun t => c213 h h7 t h1 h3 h10 h5
  have h15 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h11)
  have h16 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h12)
  have h17 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h13)
  have h18 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h14)
  have h19 : ¬ p true 5 6 := fun t => c7397 h t h14 h13 h12 h11 h10 h8 h0 h1 _x29 h3 h4
  have h20 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h19)
  have h21 : ¬ p false 1 5 := fun t => c7396 h h19 t _x18 _x13 _x29 _x9 _x17
  have h22 : p true 1 5 := Classical.byContradiction (fun t => c10 h h21 t)
  have h23 : ¬ p true 2 6 := fun t => c833 h h22 h3 h1 t h5 h4
  have h24 : ¬ p true 0 5 := fun t => c7385 h t h13 h14 h23 h12 h22 h8 h7 h0 h1 _x29 h3
  have h25 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h23)
  have h26 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h24)
  have h27 : ¬ p false 1 6 := fun t => c7398 h t h26 h25 h21 h17 h16 h15 h9 h6 _x18 h2 _x9 _x17
  have h28 : p false 3 4 := Classical.byContradiction (fun t => c6597 h h16 h27 _x17 h17 h25 t h20 _x18 h9 h15 h26 h6 h18)
  have h29 : ¬ p false 2 3 := fun t => c730 h h2 h26 h17 t h28 h9
  have h30 : p false 0 1 := Classical.byContradiction (fun t => c1219 h t _x9 h21 h27 h6 h29 _x17 _x18)
  exact c6149 h h15 h16 h20 h25 h21 _x18 h30 h17 h29 h18 _x17
theorem c7400 (_x20 : p false 4 6) (_x2 : p false 0 2) (_x12 : ¬ p false 2 3) (_x4 : p false 0 4) (_x10 : ¬ p false 1 5) (_x15 : p false 2 6) (_x14 : p false 2 5) (_x19 : p false 4 5) (_x21 : p false 5 6) (_x18 : p false 3 6) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : ¬ p false 0 3 := fun t => c700 h _x4 t _x18 _x15 _x14 _x19
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c6261 h _x19 _x9 _x17 _x12 _x2 _x4 _x15 _x20 _x21 t _x14)
  have h2 : ¬ p false 1 6 := fun t => c424 h _x2 h1 t _x20 _x19 _x14
  exact c6199 h _x4 _x10 h0 h2 _x20 _x21 _x18 h1 _x14 _x12 _x2 _x17
theorem c7401 (_x4 : p false 0 4) (_x10 : ¬ p false 1 5) (_x15 : p false 2 6) (_x14 : p false 2 5) (_x19 : p false 4 5) (_x21 : p false 5 6) (_x18 : p false 3 6) (_x34 : p true 2 4) (_x6 : p false 0 6) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : ¬ p false 2 3 := fun t => c722 h _x6 _x4 _x19 _x14 t _x18
  have h4 : ¬ p false 0 3 := fun t => c700 h _x4 t _x18 _x15 _x14 _x19
  have h5 : p true 2 3 := Classical.byContradiction (fun t => c12 h h3 t)
  have h6 : p true 0 3 := Classical.byContradiction (fun t => c3 h h4 t)
  have h7 : ¬ p true 0 5 := fun t => c119 h t h6 h5 _x34 h1 h0
  have h8 : ¬ p true 0 2 := fun t => c93 h h6 t _x34 h1 h0 h2
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h7)
  have h10 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h8)
  have h11 : ¬ p false 3 4 := fun t => c720 h h9 _x4 t _x18 _x15 _x14
  have h12 : ¬ p false 4 6 := fun t => c7400 h t h10 h3 _x4 _x10 _x15 _x14 _x19 _x21 _x18 _x9 _x17
  have h13 : p true 4 6 := Classical.byContradiction (fun t => c20 h h12 t)
  have h14 : ¬ p true 1 6 := fun t => c855 h t h0 h2 h5 _x34 h13
  have h15 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h14)
  have h16 : ¬ p false 1 2 := fun t => c484 h _x6 _x4 _x19 _x14 t h15
  have h17 : ¬ p false 0 1 := fun t => c420 h _x4 t h15 _x15 _x14 _x19
  exact c1236 h h17 h16 _x9 _x10 h4 h3 h11 _x17
theorem c7402 (_x33 : p true 2 3) (_x39 : ¬ p true 3 6) (_x41 : p true 4 6) (_x23 : ¬ p true 0 2) (_x24 : ¬ p true 0 3) (_x25 : p true 0 4) (_x31 : p true 1 5) (_x36 : ¬ p true 2 6) (_x42 : ¬ p true 5 6) (_x34 : p true 2 4) (_x29 : p true 1 3) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 0 1 := fun t => c63 h _x25 t _x31 _x38 _x33 _x34
  have h1 : ¬ p true 1 6 := fun t => c855 h t _x31 _x38 _x33 _x34 _x41
  exact c3771 h _x23 _x24 h0 _x36 _x31 _x39 _x33 _x29 _x34 h1 _x42
theorem c7403 (_x11 : p false 1 6) (_x12 : p false 2 3) (_x20 : ¬ p false 4 6) (_x2 : p false 0 2) (_x16 : ¬ p false 3 4) (_x3 : p false 0 3) (_x5 : p false 0 5) (_x4 : ¬ p false 0 4) (_x10 : ¬ p false 1 5) (_x14 : p false 2 5) (_x21 : p false 5 6) (_x18 : p false 3 6) (_x13 : ¬ p false 2 4) : False := by
  have h0 : ¬ p false 1 2 := fun t => c366 h _x5 _x3 _x18 _x11 t _x14
  have h1 : ¬ p false 1 3 := fun t => c336 h _x3 _x2 _x14 _x21 _x11 t
  have h2 : ¬ p false 0 1 := fun t => c306 h _x3 t _x11 _x21 _x14 _x12
  exact c1285 h h2 h0 h1 _x10 _x4 _x13 _x16 _x20
theorem c7404 (_x1 : ¬ p false 0 1) (_x11 : ¬ p false 1 6) (_x12 : p false 2 3) (_x20 : ¬ p false 4 6) (_x2 : p false 0 2) (_x16 : ¬ p false 3 4) (_x5 : p false 0 5) (_x4 : ¬ p false 0 4) (_x10 : ¬ p false 1 5) (_x14 : p false 2 5) (_x21 : p false 5 6) (_x18 : p false 3 6) (_x13 : ¬ p false 2 4) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p false 1 2 := fun t => c7239 h _x18 _x12 _x5 _x4 _x2 _x11 _x14 _x21 _x1 t _x13 _x6
  exact c1275 h _x1 h0 _x10 _x11 _x4 _x13 _x16 _x20
theorem c7405 (_x10 : ¬ p false 1 5) (_x36 : ¬ p true 2 6) (_x14 : p false 2 5) (_x19 : p false 4 5) (_x42 : ¬ p true 5 6) (_x13 : ¬ p false 2 4) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h2 : p false 3 6 := Classical.byContradiction (fun t => c7399 h t _x13 _x29 _x9 _x17)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7343 h t _x13 _x29 _x9 _x17)
  have h4 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h7 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h8 : ¬ p false 0 4 := fun t => c7401 h t _x10 h0 _x14 _x19 h1 h2 h4 h5 _x9 _x17
  have h9 : p true 0 4 := Classical.byContradiction (fun t => c4 h h8 t)
  have h10 : ¬ p true 0 5 := fun t => c135 h t h9 h4 h3 _x29 h6
  have h11 : ¬ p true 0 3 := fun t => c127 h h9 t h6 h7 h3 h4
  have h12 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h10)
  have h13 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h11)
  have h14 : ¬ p false 3 4 := fun t => c686 h h5 h13 t _x19 _x14 h0
  have h15 : p true 3 4 := Classical.byContradiction (fun t => c16 h h14 t)
  have h16 : ¬ p true 0 2 := fun t => c79 h h9 t h3 h7 h6 h15
  have h17 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h16)
  have h18 : ¬ p false 4 6 := fun t => c652 h h13 h17 _x14 _x19 t h2
  have h19 : p true 4 6 := Classical.byContradiction (fun t => c20 h h18 t)
  have h20 : ¬ p true 3 6 := fun t => c763 h h7 h3 h4 h19 t h6
  have h21 : ¬ p true 2 3 := fun t => c7402 h t h20 h19 h16 h11 h9 h7 _x36 _x42 h4 _x29 h6
  have h22 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h21)
  have h23 : ¬ p false 1 6 := fun t => c7403 h t h22 h18 h17 h14 h13 h12 h8 _x10 _x14 h1 h2 _x13
  have h24 : p false 0 1 := Classical.byContradiction (fun t => c7404 h t h23 h22 h18 h17 h14 h12 h8 _x10 _x14 h1 h2 _x13 h5)
  have h25 : ¬ p false 1 3 := fun t => c274 h h5 h24 t h22 _x14 h1
  have h26 : ¬ p false 1 2 := fun t => c268 h h13 h24 t _x14 h1 h2
  exact c1265 h h26 h25 _x10 h23 h8 _x13 h14 h18
theorem c7406 (_x12 : p false 2 3) (_x8 : ¬ p false 1 3) (_x16 : ¬ p false 3 4) (_x2 : p false 0 2) (_x20 : ¬ p false 4 6) (_x5 : p false 0 5) (_x4 : ¬ p false 0 4) (_x10 : p false 1 5) (_x21 : p false 5 6) (_x18 : p false 3 6) (_x13 : ¬ p false 2 4) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p false 0 1 := fun t => c296 h _x2 t _x10 _x21 _x18 _x12
  have h1 : ¬ p false 1 2 := fun t => c370 h _x6 _x5 _x10 t _x12 _x18
  have h2 : ¬ p false 1 6 := fun t => c328 h _x5 _x2 _x12 _x18 t _x10
  exact c1280 h h0 h1 _x8 h2 _x4 _x13 _x16 _x20
theorem c7407 (_x2 : p false 0 2) (_x20 : ¬ p false 4 6) (_x5 : p false 0 5) (_x4 : ¬ p false 0 4) (_x10 : p false 1 5) (_x15 : p false 2 6) (_x14 : p false 2 5) (_x19 : p false 4 5) (_x21 : p false 5 6) (_x18 : p false 3 6) (_x13 : ¬ p false 2 4) (_x6 : p false 0 6) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : ¬ p false 3 4 := fun t => c658 h _x5 _x2 _x15 _x18 t _x19
  have h1 : ¬ p false 1 3 := fun t => c330 h _x6 _x2 _x14 _x10 t _x18
  have h2 : ¬ p false 2 3 := fun t => c7406 h t h1 h0 _x2 _x20 _x5 _x4 _x10 _x21 _x18 _x13 _x6
  have h3 : ¬ p false 0 1 := fun t => c7321 h _x14 h2 _x4 _x20 _x10 _x18 _x15 _x2 t _x13 _x6 _x9 _x17
  have h4 : p false 0 3 := Classical.byContradiction (fun t => c1635 h t h1 h2 _x17 _x4 _x9 _x13 _x20)
  have h5 : ¬ p false 1 6 := fun t => c332 h h4 _x2 _x14 _x10 t _x18
  exact c6777 h _x18 h3 h1 _x20 h5 h4 _x21 _x4 _x2 _x10 _x19 h0
theorem c7408 (_x20 : ¬ p false 4 6) (_x4 : ¬ p false 0 4) (_x10 : p false 1 5) (_x36 : ¬ p true 2 6) (_x35 : ¬ p true 2 5) (_x40 : ¬ p true 4 5) (_x21 : p false 5 6) (_x13 : ¬ p false 2 4) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7343 h t _x13 _x29 _x9 _x17)
  have h3 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h4 : ¬ p true 0 5 := fun t => c135 h t h3 h0 h2 _x29 h1
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h4)
  have h6 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h7 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h8 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h9 : p false 3 6 := Classical.byContradiction (fun t => c7399 h t _x13 _x29 _x9 _x17)
  have h10 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h11 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h12 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h13 : ¬ p false 0 2 := fun t => c7407 h t _x20 h5 _x4 _x10 h6 h7 h8 _x21 h9 _x13 h10 _x9 _x17
  have h14 : p true 0 2 := Classical.byContradiction (fun t => c2 h h13 t)
  have h15 : ¬ p true 3 6 := fun t => c193 h h3 h14 h2 _x29 t h12
  have h16 : ¬ p false 2 3 := fun t => c5792 h t _x29 h1 h14
  have h17 : p true 2 3 := Classical.byContradiction (fun t => c12 h h16 t)
  have h18 : ¬ p true 1 5 := fun t => c89 h h3 h14 h17 h1 t h11
  have h19 : ¬ p true 0 6 := fun t => c203 h t h14 h17 _x29 h11 h12
  have h20 : ¬ p true 1 6 := fun t => c205 h h3 h14 h17 _x29 t h12
  exact c1906 h h4 h18 _x35 _x40 h19 h20 _x36 h15
theorem c7409 (_x41 : p true 4 6) (_x31 : ¬ p true 1 5) (_x33 : p true 2 3) (_x23 : p true 0 2) (_x26 : ¬ p true 0 5) (_x25 : p true 0 4) (_x36 : ¬ p true 2 6) (_x35 : ¬ p true 2 5) (_x40 : ¬ p true 4 5) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x30 : p true 1 4) : False := by
  have h0 : ¬ p true 3 6 := fun t => c193 h _x25 _x23 _x28 _x29 t _x41
  have h1 : ¬ p true 0 6 := fun t => c203 h t _x23 _x33 _x29 _x30 _x41
  have h2 : ¬ p true 1 6 := fun t => c205 h _x25 _x23 _x33 _x29 t _x41
  exact c1906 h _x26 _x31 _x35 _x40 h1 h2 _x36 h0
theorem c7410 (_x39 : ¬ p true 3 6) (_x41 : ¬ p true 4 6) (_x31 : ¬ p true 1 5) (_x33 : p true 2 3) (_x26 : ¬ p true 0 5) (_x25 : p true 0 4) (_x36 : ¬ p true 2 6) (_x35 : ¬ p true 2 5) (_x40 : ¬ p true 4 5) (_x34 : p true 2 4) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c1903 h _x26 _x31 _x35 _x40 t _x36 _x39 _x41)
  have h1 : p true 1 6 := Classical.byContradiction (fun t => c1902 h _x26 _x31 _x35 _x40 t _x36 _x39 _x41)
  exact c257 h h0 _x25 _x34 _x33 _x29 h1
theorem c7411 (_x23 : p true 0 2) (_x25 : p true 0 4) (_x36 : ¬ p true 2 6) (_x35 : ¬ p true 2 5) (_x40 : ¬ p true 4 5) (_x28 : p true 1 2) (_x34 : p true 2 4) (_x29 : p true 1 3) (_x30 : p true 1 4) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 0 5 := fun t => c135 h t _x25 _x34 _x28 _x29 _x38
  have h1 : ¬ p false 2 3 := fun t => c5792 h t _x29 _x38 _x23
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c12 h h1 t)
  have h3 : ¬ p true 1 5 := fun t => c89 h _x25 _x23 h2 _x38 t _x30
  have h4 : ¬ p true 4 6 := fun t => c7409 h t h3 h2 _x23 h0 _x25 _x36 _x35 _x40 _x28 _x29 _x30
  have h5 : p true 3 6 := Classical.byContradiction (fun t => c7410 h t h4 h3 h2 h0 _x25 _x36 _x35 _x40 _x34 _x29)
  have h6 : ¬ p true 0 6 := fun t => c255 h t _x25 _x34 _x28 _x29 h5
  have h7 : ¬ p true 1 6 := fun t => c209 h _x25 _x23 h2 h5 t _x30
  exact c1905 h h0 h3 _x35 _x40 h6 h7 _x36 h4
theorem c7412 (_x41 : ¬ p true 4 6) (_x33 : p true 2 3) (_x24 : p true 0 3) (_x25 : p true 0 4) (_x10 : p false 1 5) (_x36 : ¬ p true 2 6) (_x35 : ¬ p true 2 5) (_x40 : ¬ p true 4 5) (_x28 : p true 1 2) (_x34 : p true 2 4) (_x29 : p true 1 3) (_x30 : p true 1 4) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 1 5 := fun t => c127 h _x25 _x24 _x38 t _x28 _x34
  have h1 : ¬ p true 0 5 := fun t => c135 h t _x25 _x34 _x28 _x29 _x38
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h3 : p true 3 6 := Classical.byContradiction (fun t => c7410 h t _x41 h0 _x33 h1 _x25 _x36 _x35 _x40 _x34 _x29)
  have h4 : p true 1 6 := Classical.byContradiction (fun t => c7383 h h1 _x36 _x35 _x40 _x10 h2 t _x41 _x24 h3 _x28 _x34 _x29 _x30 _x38)
  exact c247 h _x25 _x24 h3 h4 _x28 _x34
theorem c7413 (_x4 : ¬ p false 0 4) (_x36 : ¬ p true 2 6) (_x35 : ¬ p true 2 5) (_x40 : ¬ p true 4 5) (_x42 : ¬ p true 5 6) (_x13 : ¬ p false 2 4) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c7405 h t _x36 h1 h0 _x42 _x13 _x29 _x9 _x17)
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h4 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h5 : p false 3 6 := Classical.byContradiction (fun t => c7399 h t _x13 _x29 _x9 _x17)
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7343 h t _x13 _x29 _x9 _x17)
  have h7 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h8 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h9 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h10 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h11 : ¬ p true 0 5 := fun t => c135 h t h10 h7 h6 _x29 h9
  have h12 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h11)
  have h13 : p false 4 6 := Classical.byContradiction (fun t => c7408 h t _x4 h2 _x36 _x35 _x40 h4 _x13 _x29 _x9 _x17)
  have h14 : ¬ p true 0 2 := fun t => c7411 h t h10 _x36 _x35 _x40 h6 h7 _x29 h8 h9
  have h15 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h14)
  have h16 : ¬ p false 3 4 := fun t => c658 h h12 h15 h3 h5 t h0
  have h17 : ¬ p false 0 3 := fun t => c652 h t h15 h1 h0 h13 h5
  have h18 : ¬ p false 0 1 := fun t => c412 h h15 t h2 h0 h13 h3
  have h19 : ¬ p false 2 3 := fun t => c630 h h12 h15 t h5 h13 h0
  have h20 : p true 3 4 := Classical.byContradiction (fun t => c16 h h16 t)
  have h21 : p true 0 3 := Classical.byContradiction (fun t => c3 h h17 t)
  have h22 : p true 0 1 := Classical.byContradiction (fun t => c1 h h18 t)
  have h23 : p true 2 3 := Classical.byContradiction (fun t => c12 h h19 t)
  have h24 : ¬ p true 1 5 := fun t => c127 h h10 h21 h9 t h6 h7
  have h25 : p true 4 6 := Classical.byContradiction (fun t => c7412 h t h23 h21 h10 h2 _x36 _x35 _x40 h6 h7 _x29 h8 h9)
  have h26 : ¬ p true 0 6 := fun t => c6601 h h13 _x42 h25 _x40 h20 h12 h21 h22 h14 h9 t _x29
  have h27 : ¬ p true 1 6 := fun t => c237 h h10 h21 h23 h6 t h25
  have h28 : ¬ p true 3 6 := fun t => c145 h h10 h22 h6 h23 t h25
  exact c1906 h h11 h24 _x35 _x40 h26 h27 _x36 h28
theorem c7414 (_x25 : p true 0 4) (_x24 : p true 0 3) (_x33 : p true 2 3) (_x4 : p false 0 4) (_x10 : p false 1 5) (_x36 : ¬ p true 2 6) (_x35 : ¬ p true 2 5) (_x40 : ¬ p true 4 5) (_x28 : p true 1 2) (_x34 : p true 2 4) (_x29 : p true 1 3) (_x30 : p true 1 4) (_x38 : p true 3 5) : False := by
  have h0 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h2 : ¬ p true 0 2 := fun t => c7411 h t _x25 _x36 _x35 _x40 _x28 _x34 _x29 _x30 _x38
  have h3 : p true 4 6 := Classical.byContradiction (fun t => c7412 h t _x33 _x24 _x25 _x10 _x36 _x35 _x40 _x28 _x34 _x29 _x30 _x38)
  have h4 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h2)
  have h5 : ¬ p true 1 6 := fun t => c237 h _x25 _x24 _x33 _x28 t h3
  have h6 : ¬ p false 1 6 := fun t => c460 h _x4 h4 h0 t _x10 h1
  exact c11 h h6 h5
theorem c7415 (_x32 : ¬ p true 1 6) (_x27 : ¬ p true 0 6) (_x37 : p true 3 4) (_x26 : ¬ p true 0 5) (_x24 : p true 0 3) (_x4 : p false 0 4) (_x10 : p false 1 5) (_x36 : ¬ p true 2 6) (_x35 : ¬ p true 2 5) (_x40 : ¬ p true 4 5) (_x28 : p true 1 2) (_x34 : p true 2 4) (_x30 : p true 1 4) (_x38 : p true 3 5) : False := by
  have h0 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h3 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h4 : ¬ p false 0 1 := fun t => c420 h _x4 t h3 h0 h1 h2
  have h5 : ¬ p false 0 2 := fun t => c460 h _x4 t h0 h3 _x10 h2
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h h4 t)
  have h7 : p true 0 2 := Classical.byContradiction (fun t => c2 h h5 t)
  have h8 : ¬ p true 1 5 := fun t => c65 h h7 h6 t _x38 _x37 _x34
  exact c5148 h _x32 _x35 _x27 _x36 _x26 _x40 _x24 h8 _x30 _x28 h7
theorem c7416 (_x41 : p true 4 6) (_x37 : p true 3 4) (_x26 : ¬ p true 0 5) (_x24 : p true 0 3) (_x33 : p true 2 3) (_x4 : p false 0 4) (_x10 : p false 1 5) (_x36 : ¬ p true 2 6) (_x35 : ¬ p true 2 5) (_x40 : ¬ p true 4 5) (_x42 : ¬ p true 5 6) (_x28 : p true 1 2) (_x34 : p true 2 4) (_x29 : p true 1 3) (_x30 : p true 1 4) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 0 4 := fun t => c7414 h t _x24 _x33 _x4 _x10 _x36 _x35 _x40 _x28 _x34 _x29 _x30 _x38
  have h1 : ¬ p true 0 6 := fun t => c227 h t _x24 _x29 _x28 _x34 _x41
  have h2 : p true 1 6 := Classical.byContradiction (fun t => c7415 h t h1 _x37 _x26 _x24 _x4 _x10 _x36 _x35 _x40 _x28 _x34 _x30 _x38)
  have h3 : ¬ p true 0 2 := fun t => c217 h _x24 t _x34 _x41 h2 _x29
  have h4 : ¬ p true 1 5 := fun t => c855 h h2 t _x38 _x33 _x34 _x41
  have h5 : ¬ p true 0 1 := fun t => c187 h _x24 t h2 _x41 _x34 _x33
  exact c1099 h h5 h3 h0 h1 h4 _x35 _x40 _x42
theorem c7417 (_x26 : ¬ p true 0 5) (_x36 : ¬ p true 2 6) (_x35 : ¬ p true 2 5) (_x40 : ¬ p true 4 5) (_x42 : ¬ p true 5 6) (_x13 : ¬ p false 2 4) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h2 : p false 3 6 := Classical.byContradiction (fun t => c7399 h t _x13 _x29 _x9 _x17)
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h4 : p false 0 4 := Classical.byContradiction (fun t => c7413 h t _x36 _x35 _x40 _x42 _x13 _x29 _x9 _x17)
  have h5 : ¬ p false 0 3 := fun t => c700 h h4 t h2 h3 h0 h1
  have h6 : p true 0 3 := Classical.byContradiction (fun t => c3 h h5 t)
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h8 : ¬ p false 2 3 := fun t => c722 h h7 h4 h1 h0 t h2
  have h9 : p true 2 3 := Classical.byContradiction (fun t => c12 h h8 t)
  have h10 : p false 1 5 := Classical.byContradiction (fun t => c7405 h t _x36 h0 h1 _x42 _x13 _x29 _x9 _x17)
  have h11 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h12 : p true 1 2 := Classical.byContradiction (fun t => c7343 h t _x13 _x29 _x9 _x17)
  have h13 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h14 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h15 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h16 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h17 : ¬ p false 3 4 := fun t => c720 h h16 h4 t h2 h3 h0
  have h18 : p true 3 4 := Classical.byContradiction (fun t => c16 h h17 t)
  have h19 : ¬ p true 4 6 := fun t => c7416 h t h18 _x26 h6 h9 h4 h10 _x36 _x35 _x40 _x42 h12 h13 _x29 h14 h15
  have h20 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h19)
  have h21 : ¬ p false 0 1 := fun t => c408 h h4 t h10 h0 h3 h20
  have h22 : p true 0 1 := Classical.byContradiction (fun t => c1 h h21 t)
  have h23 : ¬ p false 0 2 := fun t => c6261 h h1 _x9 _x17 h8 t h4 h3 h20 h11 h21 h0
  have h24 : p true 0 2 := Classical.byContradiction (fun t => c2 h h23 t)
  have h25 : ¬ p true 1 5 := fun t => c93 h h6 h24 h13 h14 t h15
  have h26 : ¬ p true 0 6 := fun t => c5875 h h13 h0 _x40 h12 h25 _x36 h4 h18 h16 h24 h15 h22 t _x29
  have h27 : p true 1 6 := Classical.byContradiction (fun t => c5148 h t _x35 h26 _x36 _x26 _x40 h6 h25 h14 h12 h24)
  have h28 : p true 3 6 := Classical.byContradiction (fun t => c1903 h _x26 h25 _x35 _x40 h26 _x36 t h19)
  exact c213 h h6 h24 h13 h14 h27 h28
theorem c7418 (_x36 : ¬ p true 2 6) (_x35 : ¬ p true 2 5) (_x40 : ¬ p true 4 5) (_x42 : ¬ p true 5 6) (_x13 : ¬ p false 2 4) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h2 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c7399 h t _x13 _x29 _x9 _x17)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7343 h t _x13 _x29 _x9 _x17)
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h8 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h9 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h10 : p false 1 5 := Classical.byContradiction (fun t => c7405 h t _x36 h0 h1 _x42 _x13 _x29 _x9 _x17)
  have h11 : p false 0 4 := Classical.byContradiction (fun t => c7413 h t _x36 _x35 _x40 _x42 _x13 _x29 _x9 _x17)
  have h12 : ¬ p false 2 3 := fun t => c722 h h6 h11 h1 h0 t h3
  have h13 : ¬ p false 0 3 := fun t => c700 h h11 t h3 h9 h0 h1
  have h14 : p true 2 3 := Classical.byContradiction (fun t => c12 h h12 t)
  have h15 : p true 0 3 := Classical.byContradiction (fun t => c3 h h13 t)
  have h16 : ¬ p true 0 4 := fun t => c7414 h t h15 h14 h11 h10 _x36 _x35 _x40 h4 h5 _x29 h7 h8
  have h17 : p true 0 5 := Classical.byContradiction (fun t => c7417 h t _x36 _x35 _x40 _x42 _x13 _x29 _x9 _x17)
  have h18 : ¬ p true 0 2 := fun t => c91 h h17 t h5 h7 _x29 h8
  have h19 : ¬ p true 1 5 := fun t => c119 h h17 h15 h14 h5 h7 t
  have h20 : ¬ p true 0 1 := fun t => c47 h h17 t h7 h5 h14 h8
  have h21 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h18)
  have h22 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h20)
  have h23 : p true 0 6 := Classical.byContradiction (fun t => c1099 h h20 h18 h16 t h19 _x35 _x40 _x42)
  have h24 : ¬ p false 4 6 := fun t => c412 h h21 h22 h10 h1 t h9
  have h25 : ¬ p true 1 6 := fun t => c381 h h23 h17 h8 h14 h4 t
  exact c6184 h h25 h5 _x42 h2 h20 h24 h7 h3 h22 h0 h12 h18 _x17 h23 _x29
theorem c7419 (_x23 : ¬ p true 0 2) (_x27 : ¬ p true 0 6) (_x10 : p false 1 5) (_x11 : p false 1 6) (_x4 : p false 0 4) (_x36 : p true 2 6) (_x35 : ¬ p true 2 5) (_x40 : ¬ p true 4 5) (_x42 : ¬ p true 5 6) (_x18 : p false 3 6) (_x28 : p true 1 2) (_x6 : p false 0 6) (_x29 : p true 1 3) (_x30 : p true 1 4) (_x38 : p true 3 5) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h1 : ¬ p false 0 3 := fun t => c580 h _x4 t _x18 _x11 _x10 h0
  have h2 : p true 0 3 := Classical.byContradiction (fun t => c3 h h1 t)
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h4 : ¬ p false 2 3 := fun t => c722 h _x6 _x4 h0 h3 t _x18
  have h5 : p true 2 3 := Classical.byContradiction (fun t => c12 h h4 t)
  have h6 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h7 : ¬ p false 3 4 := fun t => c650 h _x6 h6 h3 h0 t _x18
  have h8 : ¬ p false 4 6 := fun t => c452 h _x4 h6 h3 _x10 _x11 t
  have h9 : p true 3 4 := Classical.byContradiction (fun t => c16 h h7 t)
  have h10 : p true 4 6 := Classical.byContradiction (fun t => c20 h h8 t)
  have h11 : ¬ p true 0 1 := fun t => c175 h h2 t _x30 h10 _x36 h5
  have h12 : ¬ p true 1 5 := fun t => c783 h t _x28 _x36 h10 h9 _x38
  have h13 : ¬ p true 0 4 := fun t => c229 h t h2 _x29 _x28 _x36 h10
  exact c1099 h h11 _x23 h13 _x27 h12 _x35 _x40 _x42
theorem c7420 (_x10 : p false 1 5) (_x32 : ¬ p true 1 6) (_x4 : p false 0 4) (_x36 : p true 2 6) (_x35 : ¬ p true 2 5) (_x40 : ¬ p true 4 5) (_x42 : ¬ p true 5 6) (_x18 : p false 3 6) (_x28 : p true 1 2) (_x13 : ¬ p false 2 4) (_x29 : p true 1 3) (_x30 : p true 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h3 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h4 : ¬ p false 1 2 := fun t => c484 h h0 _x4 h2 h1 t h3
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h7 : ¬ p false 1 3 := fun t => c602 h h0 _x4 h2 _x10 t _x18
  have h8 : ¬ p false 0 3 := fun t => c580 h _x4 t _x18 h3 _x10 h2
  have h9 : p true 0 3 := Classical.byContradiction (fun t => c3 h h8 t)
  have h10 : ¬ p true 0 6 := fun t => c231 h t h9 _x29 _x30 h5 _x36
  have h11 : p true 0 2 := Classical.byContradiction (fun t => c7419 h t h10 _x10 h3 _x4 _x36 _x35 _x40 _x42 _x18 _x28 h0 _x29 _x30 h6)
  have h12 : ¬ p true 0 5 := fun t => c91 h t h11 h5 _x30 _x29 h6
  have h13 : ¬ p true 4 6 := fun t => c225 h h9 h11 _x36 t _x30 _x29
  have h14 : ¬ p true 1 5 := fun t => c93 h h9 h11 h5 _x30 t h6
  have h15 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h12)
  have h16 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h13)
  have h17 : p true 3 6 := Classical.byContradiction (fun t => c1904 h h12 h14 _x35 _x40 h10 _x32 t h13)
  have h18 : ¬ p false 3 4 := fun t => c600 h h15 _x4 t _x18 h3 _x10
  have h19 : ¬ p false 0 2 := fun t => c452 h _x4 t h1 _x10 h3 h16
  have h20 : ¬ p true 0 1 := fun t => c169 h h9 t _x30 h5 _x36 h17
  have h21 : p false 2 6 := Classical.byContradiction (fun t => c1431 h h19 h4 _x13 t h8 h7 h18 _x17)
  have h22 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h20)
  exact c420 h _x4 h22 h3 h21 h1 h2
theorem c7421 (_x2 : p false 0 2) (_x20 : p false 4 6) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) (_x11 : p false 1 6) (_x12 : ¬ p false 2 3) (_x14 : p false 2 5) (_x19 : p false 4 5) (_x18 : p false 3 6) (_x6 : p false 0 6) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : ¬ p false 3 4 := fun t => c650 h _x6 _x2 _x14 _x19 t _x18
  have h1 : ¬ p false 0 3 := fun t => c652 h t _x2 _x14 _x19 _x20 _x18
  have h2 : ¬ p false 0 1 := fun t => c424 h _x2 t _x11 _x20 _x19 _x14
  exact c1236 h h2 _x7 _x9 _x10 h1 _x12 h0 _x17
theorem c7422 (_x32 : ¬ p true 1 6) (_x4 : p false 0 4) (_x35 : ¬ p true 2 5) (_x40 : ¬ p true 4 5) (_x42 : ¬ p true 5 6) (_x13 : ¬ p false 2 4) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h2 : p false 3 6 := Classical.byContradiction (fun t => c7399 h t _x13 _x29 _x9 _x17)
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h4 : ¬ p false 2 3 := fun t => c722 h h0 _x4 h1 h3 t h2
  have h5 : p true 2 3 := Classical.byContradiction (fun t => c12 h h4 t)
  have h6 : p true 2 6 := Classical.byContradiction (fun t => c7418 h t _x35 _x40 _x42 _x13 _x29 _x9 _x17)
  have h7 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h8 : p true 1 2 := Classical.byContradiction (fun t => c7343 h t _x13 _x29 _x9 _x17)
  have h9 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h10 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h11 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h12 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h13 : ¬ p false 1 2 := fun t => c484 h h0 _x4 h1 h3 t h12
  have h14 : ¬ p false 1 5 := fun t => c7420 h t _x32 _x4 h6 _x35 _x40 _x42 h2 h8 _x13 _x29 h10 _x17
  have h15 : p true 1 5 := Classical.byContradiction (fun t => c10 h h14 t)
  have h16 : ¬ p false 2 6 := fun t => c7401 h _x4 h14 t h3 h1 h7 h2 h9 h0 _x9 _x17
  have h17 : ¬ p true 3 6 := fun t => c833 h h15 h10 h9 h6 t h11
  have h18 : ¬ p true 4 6 := fun t => c847 h h15 h10 t h6 h5 h11
  have h19 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h18)
  have h20 : ¬ p false 0 2 := fun t => c7421 h t h19 h14 h13 h12 h4 h3 h1 h2 h0 _x9 _x17
  have h21 : p true 0 2 := Classical.byContradiction (fun t => c2 h h20 t)
  have h22 : ¬ p true 0 5 := fun t => c91 h t h21 h9 h10 _x29 h11
  have h23 : ¬ p true 0 3 := fun t => c93 h t h21 h9 h10 h15 h11
  have h24 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h22)
  have h25 : p true 0 1 := Classical.byContradiction (fun t => c3292 h h22 h23 t h18 h15 h17 h5 _x42 h10 h11 _x32)
  have h26 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h23)
  have h27 : ¬ p true 3 4 := fun t => c65 h h21 h25 h15 h11 t h9
  have h28 : ¬ p false 1 3 := fun t => c560 h _x4 h26 t h12 h7 h1
  have h29 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h27)
  have h30 : p false 0 1 := Classical.byContradiction (fun t => c1185 h t h28 _x9 h14 h20 h4 _x13 h16)
  exact c538 h h24 h30 h12 h2 h29 h1
theorem c7423 (_x11 : p false 1 6) (_x2 : ¬ p false 0 2) (_x15 : ¬ p false 2 6) (_x10 : ¬ p false 1 5) (_x32 : p true 1 6) (_x12 : ¬ p false 2 3) (_x36 : p true 2 6) (_x19 : p false 4 5) (_x21 : p false 5 6) (_x13 : ¬ p false 2 4) (_x6 : p false 0 6) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x38 : p true 3 5) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h4 : ¬ p true 0 3 := fun t => c93 h t h3 h1 h2 h0 _x38
  have h5 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h4)
  have h6 : ¬ p true 0 5 := fun t => c91 h t h3 h1 h2 _x29 _x38
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h6)
  have h8 : ¬ p true 3 4 := fun t => c857 h _x32 h0 _x38 t h1 _x36
  have h9 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h8)
  have h10 : ¬ p false 0 1 := fun t => c7261 h _x36 h5 h0 _x21 _x32 _x11 t h1 _x29 _x38
  have h11 : ¬ p false 1 3 := fun t => c620 h _x6 h7 _x19 h9 t _x11
  exact c1185 h h10 h11 _x9 _x10 _x2 _x12 _x13 _x15
theorem c7424 (_x10 : ¬ p false 1 5) (_x32 : p true 1 6) (_x4 : p false 0 4) (_x36 : p true 2 6) (_x14 : p false 2 5) (_x19 : p false 4 5) (_x21 : p false 5 6) (_x13 : ¬ p false 2 4) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h1 : p false 3 6 := Classical.byContradiction (fun t => c7399 h t _x13 _x29 _x9 _x17)
  have h2 : ¬ p false 2 3 := fun t => c722 h h0 _x4 _x19 _x14 t h1
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c12 h h2 t)
  have h4 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h7 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h8 : ¬ p false 2 6 := fun t => c7401 h _x4 _x10 t _x14 _x19 _x21 h1 h4 h0 _x9 _x17
  have h9 : ¬ p true 4 6 := fun t => c847 h h7 h5 t _x36 h3 h6
  have h10 : ¬ p true 3 4 := fun t => c857 h _x32 h7 h6 t h4 _x36
  have h11 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h9)
  have h12 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h10)
  have h13 : ¬ p false 0 2 := fun t => c654 h _x4 t _x14 _x21 h1 h12
  have h14 : p true 0 2 := Classical.byContradiction (fun t => c2 h h13 t)
  have h15 : ¬ p true 0 5 := fun t => c91 h t h14 h4 h5 _x29 h6
  have h16 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h15)
  have h17 : ¬ p false 1 6 := fun t => c7423 h t h13 h8 _x10 _x32 h2 _x36 _x19 _x21 _x13 h0 _x29 _x9 h6
  have h18 : p false 0 1 := Classical.byContradiction (fun t => c1170 h t _x9 _x10 h17 h13 h2 _x13 h8)
  have h19 : p false 1 3 := Classical.byContradiction (fun t => c1165 h t _x9 _x10 h17 h13 h2 _x13 h8)
  exact c504 h h16 h18 h19 h12 h11 _x21
theorem c7425 (_x16 : p false 3 4) (_x5 : p false 0 5) (_x2 : ¬ p false 0 2) (_x8 : ¬ p false 1 3) (_x10 : p false 1 5) (_x12 : ¬ p false 2 3) (_x4 : p false 0 4) (_x14 : p false 2 5) (_x21 : p false 5 6) (_x18 : p false 3 6) (_x13 : ¬ p false 2 4) (_x9 : ¬ p false 1 4) : False := by
  have h0 : ¬ p false 1 6 := fun t => c600 h _x5 _x4 _x16 _x18 t _x10
  have h1 : ¬ p false 2 6 := fun t => c720 h _x5 _x4 _x16 _x18 t _x14
  have h2 : ¬ p false 0 1 := fun t => c534 h _x4 t _x10 _x21 _x18 _x16
  exact c1180 h h2 _x8 _x9 h0 _x2 _x12 _x13 h1
theorem c7426 (_x2 : ¬ p false 0 2) (_x8 : ¬ p false 1 3) (_x10 : p false 1 5) (_x32 : p true 1 6) (_x12 : ¬ p false 2 3) (_x4 : p false 0 4) (_x36 : p true 2 6) (_x35 : ¬ p true 2 5) (_x40 : ¬ p true 4 5) (_x42 : ¬ p true 5 6) (_x18 : p false 3 6) (_x28 : p true 1 2) (_x13 : ¬ p false 2 4) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x38 : p true 3 5) : False := by
  have h0 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h3 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h4 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h6 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h7 : ¬ p true 0 5 := fun t => c91 h t h6 h4 h5 _x29 _x38
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h7)
  have h9 : ¬ p false 3 4 := fun t => c7425 h t h8 _x2 _x8 _x10 _x12 _x4 h1 h3 _x18 _x13 _x9
  have h10 : p true 3 4 := Classical.byContradiction (fun t => c16 h h9 t)
  have h11 : ¬ p true 1 5 := fun t => c857 h _x32 t _x38 h10 h4 _x36
  have h12 : ¬ p true 4 6 := fun t => c3799 h h11 _x40 _x28 h10 _x36 h0 h4 _x29 _x32 t _x42 _x35
  have h13 : ¬ p true 0 3 := fun t => c221 h t h6 _x36 _x32 h5 h10
  have h14 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h12)
  have h15 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h13)
  have h16 : ¬ p false 2 6 := fun t => c700 h _x4 h15 _x18 t h1 h2
  have h17 : ¬ p false 0 1 := fun t => c532 h h15 t _x10 h2 h14 _x18
  have h18 : ¬ p false 1 6 := fun t => c580 h _x4 h15 _x18 t _x10 h2
  exact c1180 h h17 _x8 _x9 h18 _x2 _x12 _x13 h16
theorem c7427 (_x4 : p false 0 4) (_x35 : ¬ p true 2 5) (_x40 : ¬ p true 4 5) (_x42 : ¬ p true 5 6) (_x13 : ¬ p false 2 4) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c7418 h t _x35 _x40 _x42 _x13 _x29 _x9 _x17)
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h3 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h4 : p false 3 6 := Classical.byContradiction (fun t => c7399 h t _x13 _x29 _x9 _x17)
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7343 h t _x13 _x29 _x9 _x17)
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h8 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h9 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h10 : ¬ p false 2 3 := fun t => c722 h h7 _x4 h2 h1 t h4
  have h11 : p true 2 3 := Classical.byContradiction (fun t => c12 h h10 t)
  have h12 : p true 1 6 := Classical.byContradiction (fun t => c7422 h t _x4 _x35 _x40 _x42 _x13 _x29 _x9 _x17)
  have h13 : p false 1 5 := Classical.byContradiction (fun t => c7424 h t h12 _x4 h0 h1 h2 h3 _x13 _x29 _x9 _x17)
  have h14 : ¬ p false 1 3 := fun t => c602 h h7 _x4 h2 h13 t h4
  have h15 : p false 0 2 := Classical.byContradiction (fun t => c7426 h t h14 h13 h12 h10 _x4 h0 _x35 _x40 _x42 h4 h5 _x13 _x29 _x9 h9)
  have h16 : ¬ p false 3 4 := fun t => c650 h h7 h15 h1 h2 t h4
  have h17 : p true 3 4 := Classical.byContradiction (fun t => c16 h h16 t)
  have h18 : ¬ p true 1 5 := fun t => c857 h h12 t h9 h17 h6 h0
  have h19 : ¬ p true 4 6 := fun t => c3799 h h18 _x40 h5 h17 h0 h11 h6 _x29 h12 t _x42 _x35
  have h20 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h19)
  have h21 : ¬ p false 0 3 := fun t => c652 h t h15 h1 h2 h20 h4
  have h22 : p true 0 3 := Classical.byContradiction (fun t => c3 h h21 t)
  have h23 : ¬ p true 0 4 := fun t => c241 h t h22 h11 h0 h12 h8
  have h24 : ¬ p true 0 6 := fun t => c231 h t h22 _x29 h8 h6 h0
  have h25 : ¬ p true 0 2 := fun t => c221 h h22 t h0 h12 h8 h17
  have h26 : ¬ p true 0 1 := fun t => c181 h h22 t h12 h0 h6 h17
  exact c1099 h h26 h25 h23 h24 h18 _x35 _x40 _x42
theorem c7428 (_x2 : p false 0 2) (_x10 : p false 1 5) (_x32 : p true 1 6) (_x4 : ¬ p false 0 4) (_x36 : p true 2 6) (_x35 : ¬ p true 2 5) (_x40 : ¬ p true 4 5) (_x42 : ¬ p true 5 6) (_x18 : p false 3 6) (_x28 : p true 1 2) (_x13 : ¬ p false 2 4) (_x6 : p false 0 6) (_x29 : p true 1 3) (_x38 : p true 3 5) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h2 : ¬ p true 0 3 := fun t => c233 h h0 t _x29 _x32 _x36 h1
  have h3 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h2)
  have h4 : ¬ p true 0 5 := fun t => c135 h t h0 h1 _x28 _x29 _x38
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h4)
  have h6 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h7 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h8 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h9 : ¬ p false 3 4 := fun t => c650 h _x6 _x2 h6 h7 t _x18
  have h10 : ¬ p false 1 3 := fun t => c330 h _x6 _x2 h6 _x10 t _x18
  have h11 : ¬ p false 4 6 := fun t => c652 h h3 _x2 h6 h7 t _x18
  have h12 : p true 3 4 := Classical.byContradiction (fun t => c16 h h9 t)
  have h13 : ¬ p false 2 3 := fun t => c7406 h t h10 h9 _x2 h11 h5 _x4 _x10 h8 _x18 _x13 _x6
  have h14 : p true 4 6 := Classical.byContradiction (fun t => c20 h h11 t)
  have h15 : ¬ p true 1 5 := fun t => c857 h _x32 t _x38 h12 h1 _x36
  have h16 : p true 2 3 := Classical.byContradiction (fun t => c12 h h13 t)
  exact c3799 h h15 _x40 _x28 h12 _x36 h16 h1 _x29 _x32 h14 _x42 _x35
theorem c7429 (_x10 : p false 1 5) (_x32 : p true 1 6) (_x4 : ¬ p false 0 4) (_x36 : p true 2 6) (_x35 : ¬ p true 2 5) (_x40 : ¬ p true 4 5) (_x42 : ¬ p true 5 6) (_x18 : p false 3 6) (_x28 : p true 1 2) (_x13 : ¬ p false 2 4) (_x6 : p false 0 6) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x38 : p true 3 5) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h2 : ¬ p true 0 3 := fun t => c233 h h0 t _x29 _x32 _x36 h1
  have h3 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h2)
  have h4 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h6 : ¬ p false 0 2 := fun t => c7428 h t _x10 _x32 _x4 _x36 _x35 _x40 _x42 _x18 _x28 _x13 _x6 _x29 _x38
  have h7 : p true 0 2 := Classical.byContradiction (fun t => c2 h h6 t)
  have h8 : ¬ p false 2 3 := fun t => c5792 h t _x29 _x38 h7
  have h9 : ¬ p true 3 4 := fun t => c219 h h0 h7 _x36 _x32 _x29 t
  have h10 : p true 2 3 := Classical.byContradiction (fun t => c12 h h8 t)
  have h11 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h9)
  have h12 : ¬ p true 4 6 := fun t => c205 h h0 h7 h10 _x29 _x32 t
  have h13 : ¬ p false 0 1 := fun t => c530 h _x6 t _x10 h5 h11 _x18
  have h14 : ¬ p false 1 6 := fun t => c566 h _x6 h3 h11 h5 _x10 t
  have h15 : ¬ p false 2 6 := fun t => c686 h _x6 h3 h11 h5 h4 t
  have h16 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h12)
  have h17 : p false 1 3 := Classical.byContradiction (fun t => c1180 h h13 t _x9 h14 h6 h8 _x13 h15)
  exact c554 h _x6 h3 h17 _x10 h5 h16
theorem c7430 (_x32 : p true 1 6) (_x4 : ¬ p false 0 4) (_x36 : p true 2 6) (_x35 : ¬ p true 2 5) (_x40 : ¬ p true 4 5) (_x42 : ¬ p true 5 6) (_x18 : p false 3 6) (_x28 : p true 1 2) (_x13 : ¬ p false 2 4) (_x6 : p false 0 6) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x38 : p true 3 5) : False := by
  have h0 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h2 : ¬ p true 0 5 := fun t => c135 h t h1 h0 _x28 _x29 _x38
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h6 : ¬ p true 0 3 := fun t => c233 h h1 t _x29 _x32 _x36 h0
  have h7 : ¬ p false 1 5 := fun t => c7429 h t _x32 _x4 _x36 _x35 _x40 _x42 _x18 _x28 _x13 _x6 _x29 _x9 _x38
  have h8 : p true 1 5 := Classical.byContradiction (fun t => c10 h h7 t)
  have h9 : ¬ p true 3 6 := fun t => c833 h h8 h5 h0 _x36 t _x38
  have h10 : ¬ p true 3 4 := fun t => c857 h _x32 h8 _x38 t h0 _x36
  have h11 : ¬ p true 0 2 := fun t => c5724 h h8 _x35 h10 h1 _x32 _x42 h2 _x36 h9 h5 h6 t _x38
  have h12 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h10)
  have h13 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h11)
  exact c650 h _x6 h13 h3 h4 h12 _x18
theorem c7431 (_x31 : p true 1 5) (_x25 : p true 0 4) (_x36 : p true 2 6) (_x14 : p false 2 5) (_x40 : ¬ p true 4 5) (_x42 : ¬ p true 5 6) (_x18 : p false 3 6) (_x28 : p true 1 2) (_x34 : p true 2 4) (_x6 : p false 0 6) (_x29 : p true 1 3) (_x30 : p true 1 4) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 0 5 := fun t => c135 h t _x25 _x34 _x28 _x29 _x38
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h2 : ¬ p true 3 6 := fun t => c833 h _x31 _x30 _x34 _x36 t _x38
  have h3 : ¬ p true 0 3 := fun t => c127 h _x25 t _x38 _x31 _x28 _x34
  have h4 : ¬ p true 4 6 := fun t => c5077 h t h2 _x36 h3 h0 _x42 _x40 _x31 _x30 _x28 _x29 _x38
  have h5 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h3)
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h4)
  have h7 : ¬ p false 0 2 := fun t => c652 h h5 t _x14 h1 h6 _x18
  have h8 : ¬ p false 2 3 := fun t => c674 h _x6 h5 t _x14 h1 h6
  have h9 : p true 0 2 := Classical.byContradiction (fun t => c2 h h7 t)
  have h10 : p true 2 3 := Classical.byContradiction (fun t => c12 h h8 t)
  exact c89 h _x25 h9 h10 _x38 _x31 _x30
theorem c7432 (_x2 : ¬ p false 0 2) (_x31 : ¬ p true 1 5) (_x32 : ¬ p true 1 6) (_x26 : ¬ p true 0 5) (_x4 : ¬ p false 0 4) (_x36 : p true 2 6) (_x35 : ¬ p true 2 5) (_x40 : ¬ p true 4 5) (_x21 : p false 5 6) (_x18 : p false 3 6) (_x28 : p true 1 2) (_x6 : p false 0 6) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x38 : p true 3 5) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h4 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h5 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h6 : ¬ p false 2 3 := fun t => c5792 h t _x29 _x38 h5
  have h7 : ¬ p true 3 6 := fun t => c223 h h1 h5 _x36 t _x29 h4
  have h8 : p true 2 3 := Classical.byContradiction (fun t => c12 h h6 t)
  have h9 : ¬ p true 0 6 := fun t => c253 h t h1 h4 _x29 h8 _x36
  have h10 : p true 4 6 := Classical.byContradiction (fun t => c1904 h _x26 _x31 _x35 _x40 h9 _x32 h7 t)
  have h11 : ¬ p true 0 1 := fun t => c157 h h1 t _x29 h8 _x36 h10
  have h12 : ¬ p true 0 3 := fun t => c229 h h1 t _x29 _x28 _x36 h10
  have h13 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h11)
  have h14 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h12)
  have h15 : ¬ p false 3 4 := fun t => c530 h _x6 h13 h0 h3 t _x18
  have h16 : ¬ p false 1 2 := fun t => c268 h h14 h13 t h2 _x21 _x18
  have h17 : ¬ p false 2 6 := fun t => c288 h h14 h13 h0 h2 t _x18
  have h18 : ¬ p false 4 6 := fun t => c532 h h14 h13 h0 h3 t _x18
  exact c1480 h _x2 h16 h6 h17 _x4 _x9 h15 h18
theorem c7433 (_x35 : ¬ p true 2 5) (_x40 : ¬ p true 4 5) (_x42 : ¬ p true 5 6) (_x13 : ¬ p false 2 4) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h2 : p false 3 6 := Classical.byContradiction (fun t => c7399 h t _x13 _x29 _x9 _x17)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7343 h t _x13 _x29 _x9 _x17)
  have h4 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h8 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h9 : p true 2 6 := Classical.byContradiction (fun t => c7418 h t _x35 _x40 _x42 _x13 _x29 _x9 _x17)
  have h10 : ¬ p false 0 4 := fun t => c7427 h t _x35 _x40 _x42 _x13 _x29 _x9 _x17
  have h11 : p true 0 4 := Classical.byContradiction (fun t => c4 h h10 t)
  have h12 : ¬ p true 0 5 := fun t => c135 h t h11 h4 h3 _x29 h7
  have h13 : ¬ p true 1 6 := fun t => c7430 h t h10 h9 _x35 _x40 _x42 h2 h3 _x13 h5 _x29 _x9 h7
  have h14 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h13)
  have h15 : ¬ p true 1 5 := fun t => c7431 h t h11 h9 h8 _x40 _x42 h2 h3 h4 h5 _x29 h6 h7
  have h16 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h15)
  have h17 : p false 0 2 := Classical.byContradiction (fun t => c7432 h t h15 h13 h12 h10 h9 _x35 _x40 h1 h2 h3 h5 _x29 _x9 h7)
  have h18 : ¬ p false 3 4 := fun t => c650 h h5 h17 h8 h0 t h2
  have h19 : ¬ p false 0 3 := fun t => c332 h t h17 h8 h16 h14 h2
  have h20 : p true 3 4 := Classical.byContradiction (fun t => c16 h h18 t)
  have h21 : p true 0 3 := Classical.byContradiction (fun t => c3 h h19 t)
  have h22 : ¬ p true 0 6 := fun t => c259 h t h11 h20 _x29 h3 h9
  have h23 : ¬ p true 3 6 := fun t => c249 h h11 h21 t h9 h3 h6
  have h24 : ¬ p true 4 6 := fun t => c229 h h11 h21 _x29 h3 h9 t
  exact c1904 h h12 h15 _x35 _x40 h22 h13 h23 h24
theorem c7434 (_x36 : p true 2 6) (_x2 : p false 0 2) (_x22 : ¬ p true 0 1) (_x24 : ¬ p true 0 3) (_x26 : ¬ p true 0 5) (_x35 : p true 2 5) (_x19 : p false 4 5) (_x42 : ¬ p true 5 6) (_x18 : p false 3 6) (_x13 : ¬ p false 2 4) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x38 : p true 3 5) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h1 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h3 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h4 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h6 : ¬ p true 4 6 := fun t => c3124 h _x38 h4 _x36 _x18 _x19 t _x35 _x29 h2 h1
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h6)
  have h8 : ¬ p false 2 5 := fun t => c652 h h1 _x2 t _x19 h7 _x18
  have h9 : ¬ p false 1 5 := fun t => c532 h h1 h0 t _x19 h7 _x18
  have h10 : ¬ p false 2 3 := fun t => c630 h h2 _x2 t _x18 h7 _x19
  have h11 : ¬ p false 1 3 := fun t => c510 h h2 h0 t _x18 h7 _x19
  have h12 : p true 1 5 := Classical.byContradiction (fun t => c10 h h9 t)
  have h13 : p true 2 3 := Classical.byContradiction (fun t => c12 h h10 t)
  have h14 : ¬ p true 3 6 := fun t => c833 h h12 h5 h4 _x36 t _x38
  have h15 : p true 1 6 := Classical.byContradiction (fun t => c3292 h _x26 _x24 _x22 h6 h12 h14 h13 _x42 h5 _x38 t)
  have h16 : ¬ p true 3 4 := fun t => c839 h h15 h5 t _x38 _x35 _x36
  have h17 : ¬ p false 1 6 := fun t => c7261 h _x36 h1 h12 h3 h15 t h0 h4 _x29 _x38
  have h18 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h16)
  have h19 : p false 2 6 := Classical.byContradiction (fun t => c1162 h h11 _x9 h9 h17 h10 _x13 h8 t)
  exact c668 h h1 _x2 h19 h3 _x19 h18
theorem c7435 (_x31 : p true 1 5) (_x36 : ¬ p true 2 6) (_x22 : ¬ p true 0 1) (_x24 : ¬ p true 0 3) (_x23 : ¬ p true 0 2) (_x26 : ¬ p true 0 5) (_x35 : p true 2 5) (_x42 : ¬ p true 5 6) (_x13 : ¬ p false 2 4) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7343 h t _x13 _x29 _x9 _x17)
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h5 : ¬ p true 3 6 := fun t => c7348 h _x31 _x24 _x35 h0 t _x13 _x29 _x9 _x17
  have h6 : p true 4 6 := Classical.byContradiction (fun t => c3678 h _x23 _x22 h5 h3 _x31 h2 h4 t _x29 _x42 _x36 _x35 h1)
  have h7 : p true 1 6 := Classical.byContradiction (fun t => c1155 h _x22 _x23 _x24 _x26 t _x36 h5 _x42)
  exact c811 h h7 _x29 h4 _x35 h2 h6
theorem c7436 (_x25 : p true 0 4) (_x40 : ¬ p true 4 5) (_x42 : ¬ p true 5 6) (_x13 : ¬ p false 2 4) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c7433 h t _x40 _x42 _x13 _x29 _x9 _x17)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h2 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c7399 h t _x13 _x29 _x9 _x17)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7343 h t _x13 _x29 _x9 _x17)
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h8 : ¬ p true 0 5 := fun t => c135 h t _x25 h5 h4 _x29 h7
  have h9 : ¬ p true 0 2 := fun t => c103 h _x25 t h0 h7 _x29 h6
  have h10 : ¬ p true 0 3 := fun t => c129 h _x25 t h7 h0 h4 h6
  have h11 : ¬ p true 0 1 := fun t => c43 h _x25 t _x29 h7 h0 h5
  have h12 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h9)
  have h13 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h10)
  have h14 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h11)
  have h15 : ¬ p true 2 6 := fun t => c7434 h t h12 h11 h10 h8 h0 h1 _x42 h3 _x13 _x29 _x9 h7
  have h16 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h15)
  have h17 : ¬ p true 1 5 := fun t => c7435 h t h15 h11 h10 h9 h8 h0 _x42 _x13 _x29 _x9 _x17
  have h18 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h17)
  have h19 : ¬ p false 4 6 := fun t => c412 h h12 h14 h18 h1 t h16
  have h20 : ¬ p false 2 3 := fun t => c294 h h13 h14 h18 h2 h16 t
  have h21 : p true 4 6 := Classical.byContradiction (fun t => c20 h h19 t)
  have h22 : p true 2 3 := Classical.byContradiction (fun t => c12 h h20 t)
  have h23 : ¬ p true 3 6 := fun t => c769 h h6 h4 h0 h7 t h21
  have h24 : ¬ p true 1 6 := fun t => c811 h t _x29 h7 h0 h5 h21
  exact c3630 h h9 h11 h23 h6 h22 h5 h7 h24 _x29 _x42 h15 h0 h4
theorem c7437 (_x2 : p false 0 2) (_x10 : p false 1 5) (_x15 : p false 2 6) (_x25 : ¬ p true 0 4) (_x35 : p true 2 5) (_x19 : p false 4 5) (_x42 : ¬ p true 5 6) (_x18 : p false 3 6) (_x34 : p true 2 4) (_x29 : p true 1 3) (_x30 : p true 1 4) (_x38 : p true 3 5) : False := by
  have h0 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h2 : ¬ p false 2 3 := fun t => c632 h h0 _x2 t _x18 h1 _x19
  have h3 : ¬ p false 1 6 := fun t => c460 h h0 _x2 _x15 t _x10 _x19
  have h4 : p true 2 3 := Classical.byContradiction (fun t => c12 h h2 t)
  have h5 : p true 1 6 := Classical.byContradiction (fun t => c11 h h3 t)
  have h6 : ¬ p true 4 6 := fun t => c811 h h5 _x29 _x38 _x35 _x34 t
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h6)
  have h8 : ¬ p false 0 1 := fun t => c412 h _x2 t _x10 _x19 h7 _x15
  have h9 : p true 0 1 := Classical.byContradiction (fun t => c1 h h8 t)
  have h10 : ¬ p true 0 3 := fun t => c49 h t h9 _x30 _x34 _x35 _x38
  have h11 : ¬ p true 0 5 := fun t => c47 h t h9 _x30 _x34 h4 _x38
  have h12 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h10)
  have h13 : ¬ p true 3 4 := fun t => c7205 h _x35 t h5 h11 _x25 _x42 h9 _x34 _x29 _x30 _x38
  have h14 : ¬ p false 3 4 := fun t => c668 h h12 _x2 _x15 h1 _x19 t
  exact c16 h h14 h13
theorem c7438 (_x3 : p false 0 3) (_x2 : ¬ p false 0 2) (_x8 : ¬ p false 1 3) (_x10 : p false 1 5) (_x15 : p false 2 6) (_x4 : p false 0 4) (_x35 : p true 2 5) (_x19 : p false 4 5) (_x18 : p false 3 6) (_x13 : ¬ p false 2 4) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x38 : p true 3 5) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h1 : ¬ p false 2 3 := fun t => c5792 h t _x29 _x38 h0
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h3 : ¬ p false 2 5 := fun t => c700 h _x4 _x3 _x18 _x15 t _x19
  have h4 : ¬ p false 1 6 := fun t => c580 h _x4 _x3 _x18 t _x10 _x19
  have h5 : p false 0 1 := Classical.byContradiction (fun t => c1181 h t _x8 _x9 h4 _x2 h1 _x13 h3)
  have h6 : p true 1 6 := Classical.byContradiction (fun t => c11 h h4 t)
  have h7 : ¬ p false 4 6 := fun t => c532 h _x3 h5 _x10 _x19 t _x18
  have h8 : ¬ p true 4 6 := fun t => c811 h h6 _x29 _x38 _x35 h2 t
  exact c20 h h7 h8
theorem c7439 (_x10 : p false 1 5) (_x15 : p false 2 6) (_x40 : ¬ p true 4 5) (_x42 : ¬ p true 5 6) (_x13 : ¬ p false 2 4) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : ¬ p true 0 4 := fun t => c7436 h t _x40 _x42 _x13 _x29 _x9 _x17
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h0)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c7433 h t _x40 _x42 _x13 _x29 _x9 _x17)
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h4 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h5 : p false 3 6 := Classical.byContradiction (fun t => c7399 h t _x13 _x29 _x9 _x17)
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h8 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h9 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h10 : ¬ p false 1 3 := fun t => c602 h h7 h1 h3 _x10 t h5
  have h11 : ¬ p false 1 2 := fun t => c482 h h7 h1 h3 _x10 t _x15
  have h12 : ¬ p false 0 2 := fun t => c7437 h t _x10 _x15 h0 h2 h3 _x42 h5 h6 _x29 h8 h9
  have h13 : p true 0 2 := Classical.byContradiction (fun t => c2 h h12 t)
  have h14 : ¬ p false 0 3 := fun t => c7438 h t h12 h10 _x10 _x15 h1 h2 h3 h5 _x13 _x29 _x9 h9
  have h15 : p true 0 3 := Classical.byContradiction (fun t => c3 h h14 t)
  have h16 : ¬ p true 0 1 := fun t => c49 h h15 t h8 h6 h2 h9
  have h17 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h16)
  have h18 : ¬ p false 3 4 := fun t => c534 h h1 h17 _x10 h4 h5 t
  have h19 : p false 2 5 := Classical.byContradiction (fun t => c1436 h h12 h11 _x13 t h14 h10 h18 _x17)
  have h20 : ¬ p false 4 6 := fun t => c408 h h1 h17 _x10 h19 _x15 t
  have h21 : ¬ p false 1 6 := fun t => c420 h h1 h17 t _x15 h19 h3
  have h22 : p true 4 6 := Classical.byContradiction (fun t => c20 h h20 t)
  have h23 : p true 1 6 := Classical.byContradiction (fun t => c11 h h21 t)
  exact c217 h h15 h13 h6 h22 h23 _x29
theorem c7440 (_x32 : ¬ p true 1 6) (_x39 : ¬ p true 3 6) (_x26 : ¬ p true 0 5) (_x12 : ¬ p false 2 3) (_x2 : ¬ p false 0 2) (_x14 : ¬ p false 2 5) (_x10 : ¬ p false 1 5) (_x36 : ¬ p true 2 6) (_x25 : ¬ p true 0 4) (_x35 : p true 2 5) (_x19 : p false 4 5) (_x42 : ¬ p true 5 6) (_x18 : p false 3 6) (_x13 : ¬ p false 2 4) (_x9 : ¬ p false 1 4) (_x38 : p true 3 5) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h4 : ¬ p true 0 3 := fun t => c93 h t h3 h1 h2 h0 _x38
  have h5 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h4)
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h7 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h8 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h9 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h10 : p true 0 1 := Classical.byContradiction (fun t => c1145 h t h4 _x25 _x26 _x32 _x36 _x39 _x42)
  have h11 : ¬ p false 1 3 := fun t => c560 h h7 h5 t h9 h8 _x19
  have h12 : ¬ p true 3 4 := fun t => c53 h h3 h10 h2 t _x38 _x35
  have h13 : p false 0 1 := Classical.byContradiction (fun t => c1186 h t h11 _x9 _x10 _x2 _x12 _x13 _x14)
  have h14 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h12)
  exact c538 h h6 h13 h9 _x18 h14 _x19
theorem c7441 (_x1 : p false 0 1) (_x16 : p false 3 4) (_x5 : p false 0 5) (_x12 : ¬ p false 2 3) (_x2 : ¬ p false 0 2) (_x14 : ¬ p false 2 5) (_x10 : ¬ p false 1 5) (_x4 : p false 0 4) (_x19 : p false 4 5) (_x21 : p false 5 6) (_x18 : p false 3 6) (_x13 : ¬ p false 2 4) (_x9 : ¬ p false 1 4) : False := by
  have h0 : ¬ p false 1 3 := fun t => c512 h _x4 _x1 t _x18 _x21 _x19
  have h1 : ¬ p false 1 6 := fun t => c538 h _x5 _x1 t _x18 _x16 _x19
  exact c1166 h h0 _x9 _x10 h1 _x2 _x12 _x13 _x14
theorem c7442 (_x2 : ¬ p false 0 2) (_x36 : ¬ p true 2 6) (_x40 : ¬ p true 4 5) (_x42 : ¬ p true 5 6) (_x13 : ¬ p false 2 4) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h2 : p false 3 6 := Classical.byContradiction (fun t => c7399 h t _x13 _x29 _x9 _x17)
  have h3 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h6 : ¬ p true 0 4 := fun t => c7436 h t _x40 _x42 _x13 _x29 _x9 _x17
  have h7 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h6)
  have h8 : ¬ p false 1 5 := fun t => c7439 h t h5 _x40 _x42 _x13 _x29 _x9 _x17
  have h9 : ¬ p false 2 5 := fun t => c7401 h h7 h8 h5 t h4 h3 h2 h1 h0 _x9 _x17
  have h10 : p true 1 5 := Classical.byContradiction (fun t => c10 h h8 t)
  have h11 : p true 2 5 := Classical.byContradiction (fun t => c7433 h t _x40 _x42 _x13 _x29 _x9 _x17)
  have h12 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h13 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h14 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h15 : ¬ p false 2 3 := fun t => c5792 h t _x29 h13 h14
  have h16 : ¬ p true 0 5 := fun t => c91 h t h14 h1 h12 _x29 h13
  have h17 : ¬ p true 0 3 := fun t => c93 h t h14 h1 h12 h10 h13
  have h18 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h16)
  have h19 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h17)
  have h20 : ¬ p true 3 6 := fun t => c7348 h h10 h17 h11 h19 t _x13 _x29 _x9 _x17
  have h21 : p true 1 6 := Classical.byContradiction (fun t => c7440 h t h20 h16 h15 _x2 h9 h8 _x36 h6 h11 h4 _x42 h2 _x13 _x9 h13)
  have h22 : ¬ p true 4 6 := fun t => c811 h h21 _x29 h13 h11 h1 t
  have h23 : p true 0 1 := Classical.byContradiction (fun t => c1142 h t h17 h6 h16 _x36 h20 h22 _x42)
  have h24 : ¬ p true 3 4 := fun t => c53 h h14 h23 h12 t h13 h11
  have h25 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h24)
  have h26 : ¬ p false 0 1 := fun t => c7441 h t h25 h18 h15 _x2 h9 h8 h7 h4 h3 h2 _x13 _x9
  have h27 : p false 1 3 := Classical.byContradiction (fun t => c1186 h h26 t _x9 h8 _x2 h15 _x13 h9)
  have h28 : p false 1 6 := Classical.byContradiction (fun t => c1171 h h26 _x9 h8 t _x2 h15 _x13 h9)
  exact c560 h h7 h19 h27 h28 h3 h4
theorem c7443 (_x22 : p true 0 1) (_x36 : ¬ p true 2 6) (_x40 : ¬ p true 4 5) (_x42 : ¬ p true 5 6) (_x13 : ¬ p false 2 4) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h2 : p false 3 6 := Classical.byContradiction (fun t => c7399 h t _x13 _x29 _x9 _x17)
  have h3 : ¬ p true 0 4 := fun t => c7436 h t _x40 _x42 _x13 _x29 _x9 _x17
  have h4 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h3)
  have h5 : p false 0 2 := Classical.byContradiction (fun t => c7442 h t _x36 _x40 _x42 _x13 _x29 _x9 _x17)
  have h6 : ¬ p false 2 3 := fun t => c632 h h4 h5 t h2 h1 h0
  have h7 : p true 2 3 := Classical.byContradiction (fun t => c12 h h6 t)
  have h8 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h9 : ¬ p false 1 5 := fun t => c7439 h t h8 _x40 _x42 _x13 _x29 _x9 _x17
  have h10 : p true 1 5 := Classical.byContradiction (fun t => c10 h h9 t)
  have h11 : p true 2 5 := Classical.byContradiction (fun t => c7433 h t _x40 _x42 _x13 _x29 _x9 _x17)
  have h12 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h13 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h14 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h15 : ¬ p true 0 3 := fun t => c49 h t _x22 h13 h12 h11 h14
  have h16 : ¬ p true 0 5 := fun t => c47 h t _x22 h13 h12 h7 h14
  have h17 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h15)
  have h18 : ¬ p true 3 6 := fun t => c7348 h h10 h15 h11 h17 t _x13 _x29 _x9 _x17
  have h19 : ¬ p false 3 4 := fun t => c668 h h17 h5 h8 h1 h0 t
  have h20 : p true 3 4 := Classical.byContradiction (fun t => c16 h h19 t)
  have h21 : ¬ p true 0 2 := fun t => c53 h t _x22 h13 h20 h14 h11
  have h22 : ¬ p true 1 6 := fun t => c7205 h h11 h20 t h16 h3 _x42 _x22 h12 _x29 h13 h14
  exact c1140 h h21 h15 h3 h16 h22 _x36 h18 _x42
theorem c7444 (_x36 : ¬ p true 2 6) (_x40 : ¬ p true 4 5) (_x42 : ¬ p true 5 6) (_x13 : ¬ p false 2 4) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : ¬ p true 0 4 := fun t => c7436 h t _x40 _x42 _x13 _x29 _x9 _x17
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h0)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c7433 h t _x40 _x42 _x13 _x29 _x9 _x17)
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h4 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h5 : p false 3 6 := Classical.byContradiction (fun t => c7399 h t _x13 _x29 _x9 _x17)
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7343 h t _x13 _x29 _x9 _x17)
  have h7 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h8 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h9 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h10 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h11 : ¬ p false 1 5 := fun t => c7439 h t h10 _x40 _x42 _x13 _x29 _x9 _x17
  have h12 : p true 1 5 := Classical.byContradiction (fun t => c10 h h11 t)
  have h13 : p false 0 2 := Classical.byContradiction (fun t => c7442 h t _x36 _x40 _x42 _x13 _x29 _x9 _x17)
  have h14 : ¬ p false 2 3 := fun t => c632 h h1 h13 t h5 h4 h3
  have h15 : p true 2 3 := Classical.byContradiction (fun t => c12 h h14 t)
  have h16 : ¬ p true 0 1 := fun t => c7443 h t _x36 _x40 _x42 _x13 _x29 _x9 _x17
  have h17 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h16)
  have h18 : ¬ p false 0 3 := fun t => c4853 h h7 h1 t h13 h17
  have h19 : p true 0 3 := Classical.byContradiction (fun t => c3 h h18 t)
  have h20 : ¬ p true 0 2 := fun t => c93 h h19 t h7 h8 h12 h9
  have h21 : ¬ p true 0 5 := fun t => c119 h t h19 h15 h7 h8 h12
  have h22 : ¬ p true 3 6 := fun t => c7388 h h12 h2 h19 t h7 _x29 h8 h9
  have h23 : p true 1 6 := Classical.byContradiction (fun t => c3630 h h20 h16 h22 h8 h15 h7 h9 t _x29 _x42 _x36 h2 h6)
  have h24 : p true 4 6 := Classical.byContradiction (fun t => c1147 h h16 h20 h0 h21 _x36 h22 t _x42)
  exact c811 h h23 _x29 h9 h2 h7 h24
theorem c7445 (_x16 : p false 3 4) (_x5 : p false 0 5) (_x1 : p false 0 1) (_x2 : p false 0 2) (_x4 : p false 0 4) (_x19 : p false 4 5) (_x21 : p false 5 6) (_x18 : p false 3 6) (_x13 : ¬ p false 2 4) (_x9 : ¬ p false 1 4) : False := by
  have h0 : ¬ p false 1 3 := fun t => c512 h _x4 _x1 t _x18 _x21 _x19
  have h1 : ¬ p false 2 3 := fun t => c632 h _x4 _x2 t _x18 _x21 _x19
  have h2 : ¬ p false 2 5 := fun t => c654 h _x4 _x2 t _x21 _x18 _x16
  have h3 : ¬ p false 1 5 := fun t => c534 h _x4 _x1 t _x21 _x18 _x16
  have h4 : ¬ p false 2 6 := fun t => c658 h _x5 _x2 t _x18 _x16 _x19
  have h5 : ¬ p false 1 6 := fun t => c538 h _x5 _x1 t _x18 _x16 _x19
  exact c1162 h h0 _x9 h3 h5 h1 _x13 h2 h4
theorem c7446 (_x1 : p false 0 1) (_x2 : p false 0 2) (_x40 : ¬ p true 4 5) (_x42 : ¬ p true 5 6) (_x13 : ¬ p false 2 4) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h2 : p false 3 6 := Classical.byContradiction (fun t => c7399 h t _x13 _x29 _x9 _x17)
  have h3 : ¬ p true 0 4 := fun t => c7436 h t _x40 _x42 _x13 _x29 _x9 _x17
  have h4 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h3)
  have h5 : ¬ p false 2 3 := fun t => c632 h h4 _x2 t h2 h1 h0
  have h6 : p true 2 3 := Classical.byContradiction (fun t => c12 h h5 t)
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h8 : p true 2 5 := Classical.byContradiction (fun t => c7433 h t _x40 _x42 _x13 _x29 _x9 _x17)
  have h9 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h10 : p true 2 6 := Classical.byContradiction (fun t => c7444 h t _x40 _x42 _x13 _x29 _x9 _x17)
  have h11 : ¬ p true 4 6 := fun t => c813 h h7 _x29 h9 h8 h10 t
  have h12 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h11)
  have h13 : p true 1 2 := Classical.byContradiction (fun t => c7343 h t _x13 _x29 _x9 _x17)
  have h14 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h15 : ¬ p false 0 3 := fun t => c4853 h h14 h4 t _x2 _x1
  have h16 : ¬ p false 1 3 := fun t => c512 h h4 _x1 t h2 h1 h0
  have h17 : p true 0 3 := Classical.byContradiction (fun t => c3 h h15 t)
  have h18 : ¬ p true 0 1 := fun t => c49 h h17 t h7 h14 h8 h9
  have h19 : ¬ p true 0 5 := fun t => c111 h t h17 _x29 h7 h14 h8
  have h20 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h19)
  have h21 : ¬ p false 3 4 := fun t => c7445 h t h20 _x1 _x2 h4 h0 h1 h2 _x13 _x9
  have h22 : p true 3 4 := Classical.byContradiction (fun t => c16 h h21 t)
  have h23 : ¬ p true 1 6 := fun t => c839 h t h7 h22 h9 h8 h10
  have h24 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h23)
  have h25 : ¬ p false 2 5 := fun t => c424 h _x2 _x1 h24 h12 h0 t
  have h26 : ¬ p false 1 2 := fun t => c438 h h20 _x2 t h24 h12 h0
  have h27 : p false 2 6 := Classical.byContradiction (fun t => c1416 h h26 _x13 h25 t h15 h16 h21 _x17)
  have h28 : ¬ p false 1 5 := fun t => c7439 h t h27 _x40 _x42 _x13 _x29 _x9 _x17
  have h29 : p true 1 5 := Classical.byContradiction (fun t => c10 h h28 t)
  have h30 : ¬ p true 3 6 := fun t => c833 h h29 h7 h14 h10 t h9
  exact c3293 h h18 h11 h29 h30 h6 _x42 h7 h22 h9 h23 h14 h8 h13
theorem c7447 (_x15 : p false 2 6) (_x2 : p false 0 2) (_x40 : ¬ p true 4 5) (_x42 : ¬ p true 5 6) (_x13 : ¬ p false 2 4) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h2 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c7399 h t _x13 _x29 _x9 _x17)
  have h4 : ¬ p true 0 4 := fun t => c7436 h t _x40 _x42 _x13 _x29 _x9 _x17
  have h5 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h4)
  have h6 : ¬ p false 2 3 := fun t => c632 h h5 _x2 t h3 h2 h1
  have h7 : p true 2 3 := Classical.byContradiction (fun t => c12 h h6 t)
  have h8 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h9 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h10 : ¬ p false 0 1 := fun t => c7446 h t _x2 _x40 _x42 _x13 _x29 _x9 _x17
  have h11 : p true 0 1 := Classical.byContradiction (fun t => c1 h h10 t)
  have h12 : ¬ p true 0 5 := fun t => c47 h t h11 h0 h8 h7 h9
  have h13 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h12)
  have h14 : p true 2 5 := Classical.byContradiction (fun t => c7433 h t _x40 _x42 _x13 _x29 _x9 _x17)
  have h15 : ¬ p true 0 3 := fun t => c49 h t h11 h0 h8 h14 h9
  have h16 : p true 2 6 := Classical.byContradiction (fun t => c7444 h t _x40 _x42 _x13 _x29 _x9 _x17)
  have h17 : ¬ p true 4 6 := fun t => c813 h h0 _x29 h9 h14 h16 t
  have h18 : ¬ p false 1 5 := fun t => c7439 h t _x15 _x40 _x42 _x13 _x29 _x9 _x17
  have h19 : ¬ p false 3 4 := fun t => c658 h h13 _x2 _x15 h3 t h1
  have h20 : p true 1 5 := Classical.byContradiction (fun t => c10 h h18 t)
  have h21 : p true 3 4 := Classical.byContradiction (fun t => c16 h h19 t)
  have h22 : ¬ p true 3 6 := fun t => c833 h h20 h0 h8 h16 t h9
  have h23 : ¬ p true 1 6 := fun t => c857 h t h20 h9 h21 h8 h16
  have h24 : ¬ p true 0 2 := fun t => c53 h t h11 h0 h21 h9 h14
  exact c1138 h h24 h15 h4 h12 h23 h22 h17 _x42
theorem c7448 (_x10 : ¬ p false 1 5) (_x15 : ¬ p false 2 6) (_x14 : ¬ p false 2 5) (_x3 : p false 0 3) (_x1 : ¬ p false 0 1) (_x12 : ¬ p false 2 3) (_x4 : p false 0 4) (_x19 : p false 4 5) (_x21 : p false 5 6) (_x13 : ¬ p false 2 4) (_x9 : ¬ p false 1 4) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c1182 h _x1 t _x9 _x10 _x12 _x13 _x14 _x15)
  have h1 : p false 1 6 := Classical.byContradiction (fun t => c1167 h _x1 _x9 _x10 t _x12 _x13 _x14 _x15)
  exact c560 h _x4 _x3 h0 h1 _x21 _x19
theorem c7449 (_x2 : p false 0 2) (_x40 : ¬ p true 4 5) (_x42 : ¬ p true 5 6) (_x13 : ¬ p false 2 4) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c7433 h t _x40 _x42 _x13 _x29 _x9 _x17)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c7444 h t _x40 _x42 _x13 _x29 _x9 _x17)
  have h4 : ¬ p true 4 6 := fun t => c813 h h0 _x29 h2 h1 h3 t
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h4)
  have h6 : ¬ p true 0 4 := fun t => c7436 h t _x40 _x42 _x13 _x29 _x9 _x17
  have h7 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h6)
  have h8 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h9 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h10 : p false 3 6 := Classical.byContradiction (fun t => c7399 h t _x13 _x29 _x9 _x17)
  have h11 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h12 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h13 : ¬ p false 2 3 := fun t => c632 h h7 _x2 t h10 h9 h8
  have h14 : ¬ p false 0 1 := fun t => c7446 h t _x2 _x40 _x42 _x13 _x29 _x9 _x17
  have h15 : p true 0 1 := Classical.byContradiction (fun t => c1 h h14 t)
  have h16 : ¬ p true 0 3 := fun t => c49 h t h15 h0 h11 h1 h2
  have h17 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h16)
  have h18 : ¬ p false 2 5 := fun t => c652 h h17 _x2 t h8 h5 h10
  have h19 : ¬ p false 2 6 := fun t => c7447 h t _x2 _x40 _x42 _x13 _x29 _x9 _x17
  have h20 : p false 1 5 := Classical.byContradiction (fun t => c7448 h t h19 h18 h17 h14 h13 h7 h8 h9 _x13 _x9)
  have h21 : ¬ p false 1 3 := fun t => c602 h h12 h7 h8 h20 t h10
  have h22 : ¬ p false 1 6 := fun t => c580 h h7 h17 h10 t h20 h8
  exact c1177 h h14 h21 _x9 h22 h13 _x13 h18 h19
theorem c7450 (_x3 : p false 0 3) (_x8 : ¬ p false 1 3) (_x10 : p false 1 5) (_x15 : ¬ p false 2 6) (_x12 : ¬ p false 2 3) (_x2 : ¬ p false 0 2) (_x20 : p false 4 6) (_x4 : p false 0 4) (_x19 : p false 4 5) (_x18 : p false 3 6) (_x13 : ¬ p false 2 4) (_x9 : ¬ p false 1 4) : False := by
  have h0 : ¬ p false 0 1 := fun t => c532 h _x3 t _x10 _x19 _x20 _x18
  have h1 : ¬ p false 1 6 := fun t => c580 h _x4 _x3 _x18 t _x10 _x19
  exact c1180 h h0 _x8 _x9 h1 _x2 _x12 _x13 _x15
theorem c7451 (_x10 : p false 1 5) (_x15 : ¬ p false 2 6) (_x12 : ¬ p false 2 3) (_x2 : ¬ p false 0 2) (_x20 : p false 4 6) (_x4 : p false 0 4) (_x35 : p true 2 5) (_x19 : p false 4 5) (_x21 : p false 5 6) (_x18 : p false 3 6) (_x13 : ¬ p false 2 4) (_x6 : p false 0 6) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : ¬ p false 1 3 := fun t => c602 h _x6 _x4 _x19 _x10 t _x18
  have h4 : ¬ p false 0 3 := fun t => c7450 h t h3 _x10 _x15 _x12 _x2 _x20 _x4 _x19 _x18 _x13 _x9
  have h5 : p true 0 3 := Classical.byContradiction (fun t => c3 h h4 t)
  have h6 : ¬ p true 0 1 := fun t => c49 h h5 t h1 h0 _x35 h2
  have h7 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h6)
  have h8 : ¬ p false 3 4 := fun t => c534 h _x4 h7 _x10 _x21 _x18 t
  have h9 : p false 2 5 := Classical.byContradiction (fun t => c1421 h _x2 _x13 t _x15 h4 h3 h8 _x17)
  have h10 : p false 1 2 := Classical.byContradiction (fun t => c1431 h _x2 t _x13 _x15 h4 h3 h8 _x17)
  exact c386 h _x6 h7 h10 h9 _x19 _x20
theorem c7452 (_x1 : p false 0 1) (_x10 : ¬ p false 1 5) (_x15 : ¬ p false 2 6) (_x2 : ¬ p false 0 2) (_x36 : p true 2 6) (_x4 : p false 0 4) (_x35 : p true 2 5) (_x19 : p false 4 5) (_x42 : ¬ p true 5 6) (_x18 : p false 3 6) (_x13 : ¬ p false 2 4) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x38 : p true 3 5) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h3 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h4 : ¬ p true 0 3 := fun t => c93 h t h0 h1 h2 h3 _x38
  have h5 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h4)
  have h6 : ¬ p true 3 6 := fun t => c833 h h3 h2 h1 _x36 t _x38
  have h7 : ¬ p true 0 5 := fun t => c91 h t h0 h1 h2 _x29 _x38
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h7)
  have h9 : ¬ p false 2 3 := fun t => c5792 h t _x29 _x38 h0
  have h10 : p true 2 3 := Classical.byContradiction (fun t => c12 h h9 t)
  have h11 : ¬ p true 4 6 := fun t => c813 h h2 _x29 _x38 _x35 _x36 t
  have h12 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h13 : ¬ p false 1 3 := fun t => c512 h _x4 _x1 t _x18 h12 _x19
  have h14 : p false 1 6 := Classical.byContradiction (fun t => c1165 h h13 _x9 _x10 t _x2 h9 _x13 _x15)
  have h15 : ¬ p true 1 6 := fun t => c7261 h _x36 h5 h3 h12 t h14 _x1 h1 _x29 _x38
  have h16 : ¬ p false 3 4 := fun t => c538 h h8 _x1 h14 _x18 t _x19
  have h17 : p true 0 1 := Classical.byContradiction (fun t => c3292 h h7 h4 t h11 h3 h6 h10 _x42 h2 _x38 h15)
  have h18 : p true 3 4 := Classical.byContradiction (fun t => c16 h h16 t)
  exact c53 h h0 h17 h2 h18 _x38 _x35
theorem c7453 (_x15 : ¬ p false 2 6) (_x40 : ¬ p true 4 5) (_x42 : ¬ p true 5 6) (_x13 : ¬ p false 2 4) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : ¬ p false 0 2 := fun t => c7449 h t _x40 _x42 _x13 _x29 _x9 _x17
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h h1 t)
  have h3 : ¬ p false 2 3 := fun t => c5792 h t _x29 h0 h2
  have h4 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h5 : p true 2 5 := Classical.byContradiction (fun t => c7433 h t _x40 _x42 _x13 _x29 _x9 _x17)
  have h6 : p true 2 6 := Classical.byContradiction (fun t => c7444 h t _x40 _x42 _x13 _x29 _x9 _x17)
  have h7 : ¬ p true 4 6 := fun t => c813 h h4 _x29 h0 h5 h6 t
  have h8 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h7)
  have h9 : ¬ p true 0 4 := fun t => c7436 h t _x40 _x42 _x13 _x29 _x9 _x17
  have h10 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h9)
  have h11 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h12 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h13 : p false 3 6 := Classical.byContradiction (fun t => c7399 h t _x13 _x29 _x9 _x17)
  have h14 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h15 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h16 : ¬ p false 1 5 := fun t => c7451 h t _x15 h3 h1 h8 h10 h5 h11 h12 h13 _x13 h15 _x9 _x17
  have h17 : p true 1 5 := Classical.byContradiction (fun t => c10 h h16 t)
  have h18 : ¬ p true 0 3 := fun t => c93 h t h2 h14 h4 h17 h0
  have h19 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h18)
  have h20 : ¬ p false 0 1 := fun t => c7452 h t h16 _x15 h1 h6 h10 h5 h11 _x42 h13 _x13 _x29 _x9 h0
  have h21 : p false 1 3 := Classical.byContradiction (fun t => c1185 h h20 t _x9 h16 h1 h3 _x13 _x15)
  have h22 : p false 1 6 := Classical.byContradiction (fun t => c1170 h h20 _x9 h16 t h1 h3 _x13 _x15)
  exact c560 h h10 h19 h21 h22 h12 h11
theorem c7454 (_x1 : ¬ p false 0 1) (_x3 : p false 0 3) (_x14 : ¬ p false 2 5) (_x10 : ¬ p false 1 5) (_x12 : ¬ p false 2 3) (_x2 : ¬ p false 0 2) (_x4 : p false 0 4) (_x19 : p false 4 5) (_x21 : p false 5 6) (_x13 : ¬ p false 2 4) (_x9 : ¬ p false 1 4) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c1186 h _x1 t _x9 _x10 _x2 _x12 _x13 _x14)
  have h1 : p false 1 6 := Classical.byContradiction (fun t => c1171 h _x1 _x9 _x10 t _x2 _x12 _x13 _x14)
  exact c560 h _x4 _x3 h0 h1 _x21 _x19
theorem c7455 (_x40 : ¬ p true 4 5) (_x42 : ¬ p true 5 6) (_x13 : ¬ p false 2 4) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h1 : p false 3 6 := Classical.byContradiction (fun t => c7399 h t _x13 _x29 _x9 _x17)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7343 h t _x13 _x29 _x9 _x17)
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h7 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h8 : p true 2 5 := Classical.byContradiction (fun t => c7433 h t _x40 _x42 _x13 _x29 _x9 _x17)
  have h9 : ¬ p true 0 4 := fun t => c7436 h t _x40 _x42 _x13 _x29 _x9 _x17
  have h10 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h9)
  have h11 : p true 2 6 := Classical.byContradiction (fun t => c7444 h t _x40 _x42 _x13 _x29 _x9 _x17)
  have h12 : ¬ p true 4 6 := fun t => c813 h h5 _x29 h6 h8 h11 t
  have h13 : ¬ p false 0 2 := fun t => c7449 h t _x40 _x42 _x13 _x29 _x9 _x17
  have h14 : p true 0 2 := Classical.byContradiction (fun t => c2 h h13 t)
  have h15 : ¬ p false 2 3 := fun t => c5792 h t _x29 h6 h14
  have h16 : ¬ p true 0 5 := fun t => c91 h t h14 h3 h5 _x29 h6
  have h17 : p true 2 3 := Classical.byContradiction (fun t => c12 h h15 t)
  have h18 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h16)
  have h19 : p false 2 6 := Classical.byContradiction (fun t => c7453 h t _x40 _x42 _x13 _x29 _x9 _x17)
  have h20 : ¬ p false 1 5 := fun t => c7439 h t h19 _x40 _x42 _x13 _x29 _x9 _x17
  have h21 : p true 1 5 := Classical.byContradiction (fun t => c10 h h20 t)
  have h22 : ¬ p false 2 5 := fun t => c7401 h h10 h20 h19 t h7 h0 h1 h3 h4 _x9 _x17
  have h23 : ¬ p true 3 6 := fun t => c833 h h21 h5 h3 h11 t h6
  have h24 : ¬ p true 0 3 := fun t => c93 h t h14 h3 h5 h21 h6
  have h25 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h24)
  have h26 : p false 0 1 := Classical.byContradiction (fun t => c7454 h t h25 h22 h20 h15 h13 h10 h7 h0 _x13 _x9)
  have h27 : ¬ p false 1 3 := fun t => c512 h h10 h26 t h1 h0 h7
  have h28 : ¬ p false 3 4 := fun t => c7441 h h26 t h18 h15 h13 h22 h20 h10 h7 h0 h1 _x13 _x9
  have h29 : p false 1 6 := Classical.byContradiction (fun t => c1166 h h27 _x9 h20 t h13 h15 _x13 h22)
  have h30 : p true 3 4 := Classical.byContradiction (fun t => c16 h h28 t)
  have h31 : ¬ p true 1 6 := fun t => c7261 h h11 h25 h21 h0 t h29 h26 h3 _x29 h6
  have h32 : ¬ p true 0 1 := fun t => c53 h h14 t h5 h30 h6 h8
  exact c3293 h h32 h12 h21 h23 h17 _x42 h5 h30 h6 h31 h3 h8 h2
theorem c7456 (_x15 : p false 2 6) (_x3 : p false 0 3) (_x4 : p false 0 4) (_x2 : ¬ p false 0 2) (_x19 : p false 4 5) (_x40 : p true 4 5) (_x42 : ¬ p true 5 6) (_x18 : p false 3 6) (_x13 : ¬ p false 2 4) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x38 : p true 3 5) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h3 : ¬ p true 0 1 := fun t => c45 h h2 t _x29 _x38 _x40 h1
  have h4 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h3)
  have h5 : ¬ p false 1 3 := fun t => c512 h _x4 h4 t _x18 h0 _x19
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h7 : ¬ p true 0 5 := fun t => c91 h t h2 h1 h6 _x29 _x38
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h7)
  have h9 : ¬ p false 2 3 := fun t => c5792 h t _x29 _x38 h2
  have h10 : p true 2 3 := Classical.byContradiction (fun t => c12 h h9 t)
  have h11 : ¬ p false 2 5 := fun t => c700 h _x4 _x3 _x18 _x15 t _x19
  have h12 : p true 2 5 := Classical.byContradiction (fun t => c14 h h11 t)
  have h13 : ¬ p false 1 5 := fun t => c7438 h _x3 _x2 h5 t _x15 _x4 h12 _x19 _x18 _x13 _x29 _x9 _x38
  have h14 : p true 1 5 := Classical.byContradiction (fun t => c10 h h13 t)
  have h15 : ¬ p false 3 4 := fun t => c7441 h h4 t h8 h9 _x2 h11 h13 _x4 _x19 h0 _x18 _x13 _x9
  have h16 : ¬ p true 3 4 := fun t => c4412 h _x40 h10 h6 _x29 h14 _x42 _x38 h12 h1 t
  exact c16 h h15 h16
theorem c7457 (_x2 : ¬ p false 0 2) (_x19 : p false 4 5) (_x40 : p true 4 5) (_x42 : ¬ p true 5 6) (_x18 : p false 3 6) (_x28 : p true 1 2) (_x13 : ¬ p false 2 4) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x38 : p true 3 5) : False := by
  have h0 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h3 : ¬ p false 2 3 := fun t => c5792 h t _x29 _x38 h2
  have h4 : ¬ p true 0 5 := fun t => c91 h t h2 h0 h1 _x29 _x38
  have h5 : ¬ p true 0 4 := fun t => c73 h t h2 _x28 _x29 _x38 _x40
  have h6 : ¬ p true 0 3 := fun t => c77 h t h2 _x28 h1 _x40 _x38
  have h7 : ¬ p true 0 1 := fun t => c45 h h2 t _x29 _x38 _x40 h0
  have h8 : p true 2 3 := Classical.byContradiction (fun t => c12 h h3 t)
  have h9 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h5)
  have h10 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h6)
  have h11 : ¬ p false 2 6 := fun t => c7456 h t h10 h9 _x2 _x19 _x40 _x42 _x18 _x13 _x29 _x9 _x38
  have h12 : p true 2 6 := Classical.byContradiction (fun t => c15 h h11 t)
  have h13 : ¬ p true 3 6 := fun t => c781 h h1 _x28 h12 t _x38 _x40
  have h14 : ¬ p true 4 6 := fun t => c785 h _x29 _x28 h12 t _x40 _x38
  have h15 : ¬ p true 1 6 := fun t => c845 h t h1 _x40 _x38 h8 h12
  exact c3325 h h4 h5 h7 h13 _x40 h14 h1 _x42 _x38 h15 _x28
theorem c7458 (_x4 : p false 0 4) (_x14 : ¬ p false 2 5) (_x3 : p false 0 3) (_x11 : p false 1 6) (_x15 : ¬ p false 2 6) (_x2 : p false 0 2) (_x19 : p false 4 5) (_x21 : p false 5 6) (_x18 : p false 3 6) (_x13 : ¬ p false 2 4) (_x9 : ¬ p false 1 4) : False := by
  have h0 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h1 : ¬ p false 2 3 := fun t => c632 h _x4 _x2 t _x18 _x21 _x19
  have h2 : ¬ p false 0 1 := fun t => c4853 h h0 _x4 _x3 _x2 t
  have h3 : ¬ p false 1 5 := fun t => c580 h _x4 _x3 _x18 _x11 t _x19
  have h4 : ¬ p false 1 3 := fun t => c560 h _x4 _x3 t _x11 _x21 _x19
  exact c1182 h h2 h4 _x9 h3 h1 _x13 _x14 _x15
theorem c7459 (_x24 : ¬ p true 0 3) (_x11 : p false 1 6) (_x20 : p false 4 6) (_x15 : ¬ p false 2 6) (_x2 : p false 0 2) (_x19 : p false 4 5) (_x42 : ¬ p true 5 6) (_x18 : p false 3 6) (_x28 : p true 1 2) (_x13 : ¬ p false 2 4) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x38 : p true 3 5) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h3 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h4 : ¬ p false 2 5 := fun t => c652 h h3 _x2 t _x19 _x20 _x18
  have h5 : p true 2 5 := Classical.byContradiction (fun t => c14 h h4 t)
  have h6 : ¬ p false 0 4 := fun t => c7458 h t h4 h3 _x11 _x15 _x2 _x19 h1 _x18 _x13 _x9
  have h7 : p true 0 4 := Classical.byContradiction (fun t => c4 h h6 t)
  have h8 : ¬ p true 0 5 := fun t => c135 h t h7 h2 _x28 _x29 _x38
  have h9 : ¬ p true 0 1 := fun t => c43 h h7 t _x29 _x38 h5 h2
  exact c7434 h h0 _x2 h9 _x24 h8 h5 _x19 _x42 _x18 _x13 _x29 _x9 _x38
theorem c7460 (_x15 : ¬ p false 2 6) (_x19 : p false 4 5) (_x40 : p true 4 5) (_x42 : ¬ p true 5 6) (_x18 : p false 3 6) (_x28 : p true 1 2) (_x13 : ¬ p false 2 4) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x38 : p true 3 5) : False := by
  have h0 : p false 0 2 := Classical.byContradiction (fun t => c7457 h t _x19 _x40 _x42 _x18 _x28 _x13 _x29 _x9 _x38)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h4 : ¬ p true 3 6 := fun t => c781 h h2 _x28 h3 t _x38 _x40
  have h5 : ¬ p true 4 6 := fun t => c785 h _x29 _x28 h3 t _x40 _x38
  have h6 : ¬ p true 1 6 := fun t => c815 h t _x29 _x38 _x40 h1 h3
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h5)
  have h8 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h6)
  have h9 : p true 0 3 := Classical.byContradiction (fun t => c7459 h t h8 h7 _x15 h0 _x19 _x42 _x18 _x28 _x13 _x29 _x9 _x38)
  have h10 : ¬ p true 0 1 := fun t => c29 h h9 t _x28 h1 _x40 _x38
  have h11 : ¬ p true 0 5 := fun t => c107 h t h9 _x29 _x28 h1 _x40
  have h12 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h10)
  have h13 : p true 0 4 := Classical.byContradiction (fun t => c3325 h h11 t h10 h4 _x40 h5 h2 _x42 _x38 h6 _x28)
  have h14 : ¬ p false 2 5 := fun t => c424 h h0 h12 h8 h7 _x19 t
  have h15 : ¬ p true 2 5 := fun t => c129 h h13 h9 _x38 t _x28 h2
  exact c14 h h14 h15
theorem c7461 (_x35 : p true 2 5) (_x24 : p true 0 3) (_x15 : p false 2 6) (_x2 : p false 0 2) (_x19 : p false 4 5) (_x40 : p true 4 5) (_x42 : ¬ p true 5 6) (_x18 : p false 3 6) (_x28 : p true 1 2) (_x34 : p true 2 4) (_x29 : p true 1 3) (_x30 : p true 1 4) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 0 5 := fun t => c107 h t _x24 _x29 _x28 _x34 _x40
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h0)
  have h2 : ¬ p false 3 4 := fun t => c658 h h1 _x2 _x15 _x18 t _x19
  have h3 : p true 3 4 := Classical.byContradiction (fun t => c16 h h2 t)
  have h4 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h5 : ¬ p true 0 4 := fun t => c109 h t _x24 _x29 _x28 _x35 _x40
  have h6 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h5)
  have h7 : ¬ p false 1 5 := fun t => c7437 h _x2 t _x15 h5 _x35 _x19 _x42 _x18 _x34 _x29 _x30 _x38
  have h8 : ¬ p false 2 3 := fun t => c632 h h6 _x2 t _x18 h4 _x19
  have h9 : p true 1 5 := Classical.byContradiction (fun t => c10 h h7 t)
  have h10 : p true 2 3 := Classical.byContradiction (fun t => c12 h h8 t)
  exact c4412 h _x40 h10 _x30 _x29 h9 _x42 _x38 _x35 _x34 h3
theorem c7462 (_x11 : p false 1 6) (_x14 : p false 2 5) (_x5 : p false 0 5) (_x1 : p false 0 1) (_x24 : p true 0 3) (_x15 : p false 2 6) (_x2 : p false 0 2) (_x19 : p false 4 5) (_x21 : p false 5 6) (_x18 : p false 3 6) (_x28 : p true 1 2) (_x13 : ¬ p false 2 4) (_x6 : p false 0 6) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : ¬ p false 0 4 := fun t => c420 h t _x1 _x11 _x15 _x14 _x19
  have h3 : ¬ p false 4 6 := fun t => c424 h _x2 _x1 _x11 t _x19 _x14
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c4 h h2 t)
  have h5 : ¬ p false 1 5 := fun t => c7407 h _x2 h3 _x5 h2 t _x15 _x14 _x19 _x21 _x18 _x13 _x6 _x9 _x17
  have h6 : ¬ p true 1 5 := fun t => c127 h h4 _x24 h1 t _x28 h0
  exact c10 h h5 h6
theorem c7463 (_x24 : p true 0 3) (_x19 : p false 4 5) (_x42 : ¬ p true 5 6) (_x13 : ¬ p false 2 4) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7343 h t _x13 _x29 _x9 _x17)
  have h2 : p false 3 6 := Classical.byContradiction (fun t => c7399 h t _x13 _x29 _x9 _x17)
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c7455 h t _x42 _x13 _x29 _x9 _x17)
  have h4 : p false 2 6 := Classical.byContradiction (fun t => c7460 h t _x19 h3 _x42 h2 h1 _x13 _x29 _x9 h0)
  have h5 : p false 0 2 := Classical.byContradiction (fun t => c7457 h t _x19 h3 _x42 h2 h1 _x13 _x29 _x9 h0)
  have h6 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h7 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h9 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h10 : ¬ p true 0 1 := fun t => c29 h _x24 t h1 h7 h3 h0
  have h11 : ¬ p true 0 5 := fun t => c107 h t _x24 _x29 h1 h7 h3
  have h12 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h10)
  have h13 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h11)
  have h14 : ¬ p true 2 5 := fun t => c7461 h t _x24 h4 h5 _x19 h3 _x42 h2 h1 h7 _x29 h9 h0
  have h15 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h14)
  have h16 : ¬ p false 1 6 := fun t => c7462 h t h15 h13 h12 _x24 h4 h5 _x19 h6 h2 h1 _x13 h8 _x9 _x17
  have h17 : p true 1 6 := Classical.byContradiction (fun t => c11 h h16 t)
  have h18 : ¬ p true 2 6 := fun t => c815 h h17 _x29 h0 h3 h7 t
  have h19 : p false 1 5 := Classical.byContradiction (fun t => c7405 h t h18 h15 _x19 _x42 _x13 _x29 _x9 _x17)
  have h20 : ¬ p false 4 6 := fun t => c412 h h5 h12 h19 _x19 t h4
  have h21 : ¬ p false 2 3 := fun t => c296 h h5 h12 h19 h6 h2 t
  have h22 : p true 4 6 := Classical.byContradiction (fun t => c20 h h20 t)
  have h23 : p true 2 3 := Classical.byContradiction (fun t => c12 h h21 t)
  exact c747 h h17 h1 h23 h0 h3 h22
theorem c7464 (_x14 : p false 2 5) (_x19 : p false 4 5) (_x42 : ¬ p true 5 6) (_x13 : ¬ p false 2 4) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : ¬ p true 0 3 := fun t => c7463 h t _x19 _x42 _x13 _x29 _x9 _x17
  have h1 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h0)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7343 h t _x13 _x29 _x9 _x17)
  have h4 : p false 3 6 := Classical.byContradiction (fun t => c7399 h t _x13 _x29 _x9 _x17)
  have h5 : p true 4 5 := Classical.byContradiction (fun t => c7455 h t _x42 _x13 _x29 _x9 _x17)
  have h6 : p false 2 6 := Classical.byContradiction (fun t => c7460 h t _x19 h5 _x42 h4 h3 _x13 _x29 _x9 h2)
  have h7 : p false 0 2 := Classical.byContradiction (fun t => c7457 h t _x19 h5 _x42 h4 h3 _x13 _x29 _x9 h2)
  have h8 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h9 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h10 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h11 : ¬ p false 4 6 := fun t => c652 h h1 h7 _x14 _x19 t h4
  have h12 : ¬ p false 0 4 := fun t => c700 h t h1 h4 h6 _x14 _x19
  have h13 : p true 4 6 := Classical.byContradiction (fun t => c20 h h11 t)
  have h14 : p true 0 4 := Classical.byContradiction (fun t => c4 h h12 t)
  have h15 : ¬ p true 2 6 := fun t => c785 h _x29 h3 t h13 h5 h2
  have h16 : ¬ p true 0 5 := fun t => c135 h t h14 h9 h3 _x29 h2
  have h17 : p false 1 5 := Classical.byContradiction (fun t => c7405 h t h15 _x14 _x19 _x42 _x13 _x29 _x9 _x17)
  have h18 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h16)
  exact c7407 h h7 h11 h18 h12 h17 h6 _x14 _x19 h8 h4 _x13 h10 _x9 _x17
theorem c7465 (_x10 : p false 1 5) (_x35 : p true 2 5) (_x24 : ¬ p true 0 3) (_x19 : p false 4 5) (_x40 : p true 4 5) (_x42 : ¬ p true 5 6) (_x18 : p false 3 6) (_x28 : p true 1 2) (_x13 : ¬ p false 2 4) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x38 : p true 3 5) : False := by
  have h0 : p false 2 6 := Classical.byContradiction (fun t => c7460 h t _x19 _x40 _x42 _x18 _x28 _x13 _x29 _x9 _x38)
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c7457 h t _x19 _x40 _x42 _x18 _x28 _x13 _x29 _x9 _x38)
  have h2 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h4 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h5 : p true 0 4 := Classical.byContradiction (fun t => c7437 h h1 _x10 h0 t _x35 _x19 _x42 _x18 h3 _x29 h4 _x38)
  have h6 : ¬ p true 0 5 := fun t => c135 h t h5 h3 _x28 _x29 _x38
  have h7 : ¬ p true 0 2 := fun t => c73 h h5 t _x28 _x29 _x38 _x40
  have h8 : ¬ p true 0 1 := fun t => c43 h h5 t _x29 _x38 _x35 h3
  have h9 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h8)
  have h10 : ¬ p true 2 6 := fun t => c7434 h t h1 h8 _x24 h6 _x35 _x19 _x42 _x18 _x13 _x29 _x9 _x38
  have h11 : ¬ p false 2 3 := fun t => c296 h h1 h9 _x10 h2 _x18 t
  have h12 : ¬ p false 4 6 := fun t => c412 h h1 h9 _x10 _x19 t h0
  have h13 : p true 2 3 := Classical.byContradiction (fun t => c12 h h11 t)
  have h14 : p true 4 6 := Classical.byContradiction (fun t => c20 h h12 t)
  have h15 : ¬ p true 1 6 := fun t => c747 h t _x28 h13 _x38 _x40 h14
  have h16 : ¬ p true 3 6 := fun t => c769 h h4 _x28 _x35 _x38 t h14
  exact c3630 h h7 h8 h16 h4 h13 h3 _x38 h15 _x29 _x42 h10 _x35 _x28
theorem c7466 (_x19 : p false 4 5) (_x42 : ¬ p true 5 6) (_x13 : ¬ p false 2 4) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c7455 h t _x42 _x13 _x29 _x9 _x17)
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h2 : p false 3 6 := Classical.byContradiction (fun t => c7399 h t _x13 _x29 _x9 _x17)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7343 h t _x13 _x29 _x9 _x17)
  have h4 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h7 : p false 0 2 := Classical.byContradiction (fun t => c7457 h t _x19 h0 _x42 h2 h3 _x13 _x29 _x9 h6)
  have h8 : p false 2 6 := Classical.byContradiction (fun t => c7460 h t _x19 h0 _x42 h2 h3 _x13 _x29 _x9 h6)
  have h9 : ¬ p true 0 3 := fun t => c7463 h t _x19 _x42 _x13 _x29 _x9 _x17
  have h10 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h9)
  have h11 : ¬ p false 3 4 := fun t => c668 h h10 h7 h8 h1 _x19 t
  have h12 : p true 3 4 := Classical.byContradiction (fun t => c16 h h11 t)
  have h13 : ¬ p false 2 5 := fun t => c7464 h t _x19 _x42 _x13 _x29 _x9 _x17
  have h14 : p true 2 5 := Classical.byContradiction (fun t => c14 h h13 t)
  have h15 : ¬ p false 1 5 := fun t => c7465 h t h14 h9 _x19 h0 _x42 h2 h3 _x13 _x29 _x9 h6
  have h16 : p true 1 5 := Classical.byContradiction (fun t => c10 h h15 t)
  have h17 : ¬ p true 2 3 := fun t => c4412 h h0 t h5 _x29 h16 _x42 h6 h14 h4 h12
  have h18 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h17)
  have h19 : ¬ p true 0 2 := fun t => c5792 h h18 _x29 h6 t
  have h20 : ¬ p false 0 4 := fun t => c632 h t h7 h18 h2 h1 _x19
  have h21 : p true 0 4 := Classical.byContradiction (fun t => c4 h h20 t)
  have h22 : ¬ p true 0 5 := fun t => c135 h t h21 h4 h3 _x29 h6
  have h23 : ¬ p true 0 1 := fun t => c43 h h21 t _x29 h6 h14 h4
  have h24 : ¬ p true 2 6 := fun t => c7434 h t h7 h23 h9 h22 h14 _x19 _x42 h2 _x13 _x29 _x9 h6
  exact c7435 h h16 h24 h23 h9 h19 h22 h14 _x42 _x13 _x29 _x9 _x17
theorem c7467 (_x25 : p true 0 4) (_x36 : ¬ p true 2 6) (_x26 : ¬ p true 0 5) (_x31 : p true 1 5) (_x35 : p true 2 5) (_x42 : ¬ p true 5 6) (_x13 : ¬ p false 2 4) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c7455 h t _x42 _x13 _x29 _x9 _x17)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7343 h t _x13 _x29 _x9 _x17)
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h5 : ¬ p true 0 3 := fun t => c129 h _x25 t h4 _x35 h1 h3
  have h6 : ¬ p true 0 2 := fun t => c73 h _x25 t h1 _x29 h4 h0
  have h7 : ¬ p true 0 1 := fun t => c43 h _x25 t _x29 h4 _x35 h2
  exact c7435 h _x31 _x36 h7 h5 h6 _x26 _x35 _x42 _x13 _x29 _x9 _x17
theorem c7468 (_x24 : ¬ p true 0 3) (_x36 : ¬ p true 2 6) (_x26 : ¬ p true 0 5) (_x31 : p true 1 5) (_x35 : p true 2 5) (_x2 : p false 0 2) (_x42 : ¬ p true 5 6) (_x13 : ¬ p false 2 4) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : ¬ p true 0 4 := fun t => c7467 h t _x36 _x26 _x31 _x35 _x42 _x13 _x29 _x9 _x17
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h0)
  have h2 : ¬ p false 4 5 := fun t => c7466 h t _x42 _x13 _x29 _x9 _x17
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c7455 h t _x42 _x13 _x29 _x9 _x17)
  have h4 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h6 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h7 : ¬ p true 3 6 := fun t => c7348 h _x31 _x24 _x35 h6 t _x13 _x29 _x9 _x17
  have h8 : ¬ p false 0 1 := fun t => c4822 h h2 h1 h6 _x2 t
  have h9 : p true 0 1 := Classical.byContradiction (fun t => c1 h h8 t)
  have h10 : ¬ p true 0 2 := fun t => c45 h t h9 _x29 h5 h3 h4
  have h11 : p true 1 6 := Classical.byContradiction (fun t => c1140 h h10 _x24 h0 _x26 t _x36 h7 _x42)
  have h12 : p true 4 6 := Classical.byContradiction (fun t => c1137 h h10 _x24 h0 _x26 _x36 h7 t _x42)
  exact c811 h h11 _x29 h5 _x35 h4 h12
theorem c7469 (_x36 : ¬ p true 2 6) (_x26 : ¬ p true 0 5) (_x31 : p true 1 5) (_x35 : p true 2 5) (_x2 : p false 0 2) (_x42 : ¬ p true 5 6) (_x13 : ¬ p false 2 4) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c7455 h t _x42 _x13 _x29 _x9 _x17)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7343 h t _x13 _x29 _x9 _x17)
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h5 : ¬ p true 0 4 := fun t => c7467 h t _x36 _x26 _x31 _x35 _x42 _x13 _x29 _x9 _x17
  have h6 : p true 0 3 := Classical.byContradiction (fun t => c7468 h t _x36 _x26 _x31 _x35 _x2 _x42 _x13 _x29 _x9 _x17)
  have h7 : ¬ p true 0 1 := fun t => c29 h h6 t h1 h2 h0 h4
  have h8 : ¬ p true 0 2 := fun t => c77 h h6 t h1 h3 h0 h4
  have h9 : ¬ p true 3 6 := fun t => c7388 h _x31 _x35 h6 t h2 _x29 h3 h4
  have h10 : p true 1 6 := Classical.byContradiction (fun t => c3100 h h7 _x26 h5 _x42 h9 _x31 t _x36 h2 h0 _x29)
  have h11 : p true 4 6 := Classical.byContradiction (fun t => c1147 h h7 h8 h5 _x26 _x36 h9 t _x42)
  exact c811 h h10 _x29 h4 _x35 h2 h11
theorem c7470 (_x25 : ¬ p true 0 4) (_x32 : ¬ p true 1 6) (_x41 : ¬ p true 4 6) (_x39 : ¬ p true 3 6) (_x26 : ¬ p true 0 5) (_x35 : p true 2 5) (_x40 : p true 4 5) (_x42 : ¬ p true 5 6) (_x28 : p true 1 2) (_x34 : p true 2 4) (_x29 : p true 1 3) (_x30 : p true 1 4) (_x38 : p true 3 5) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c3325 h _x26 _x25 t _x39 _x40 _x41 _x30 _x42 _x38 _x32 _x28)
  have h1 : ¬ p true 0 3 := fun t => c49 h t h0 _x30 _x34 _x35 _x38
  have h2 : ¬ p true 0 2 := fun t => c45 h t h0 _x29 _x38 _x40 _x34
  exact c1138 h h2 h1 _x25 _x26 _x32 _x39 _x41 _x42
theorem c7471 (_x32 : ¬ p true 1 6) (_x41 : ¬ p true 4 6) (_x38 : p true 3 5) (_x39 : ¬ p true 3 6) (_x26 : ¬ p true 0 5) (_x35 : p true 2 5) (_x40 : p true 4 5) (_x42 : ¬ p true 5 6) (_x28 : p true 1 2) (_x34 : p true 2 4) (_x29 : p true 1 3) (_x30 : p true 1 4) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c7470 h t _x32 _x41 _x39 _x26 _x35 _x40 _x42 _x28 _x34 _x29 _x30 _x38)
  have h1 : ¬ p true 0 3 := fun t => c129 h h0 t _x38 _x35 _x28 _x30
  have h2 : ¬ p true 0 2 := fun t => c73 h h0 t _x28 _x29 _x38 _x40
  have h3 : ¬ p true 0 1 := fun t => c43 h h0 t _x29 _x38 _x35 _x34
  exact c1153 h h3 h2 h1 _x26 _x32 _x39 _x41 _x42
theorem c7472 (_x26 : ¬ p true 0 5) (_x31 : p true 1 5) (_x35 : p true 2 5) (_x2 : p false 0 2) (_x42 : ¬ p true 5 6) (_x13 : ¬ p false 2 4) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c7455 h t _x42 _x13 _x29 _x9 _x17)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7343 h t _x13 _x29 _x9 _x17)
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c7469 h t _x26 _x31 _x35 _x2 _x42 _x13 _x29 _x9 _x17)
  have h6 : ¬ p true 3 6 := fun t => c781 h h3 h1 h5 t h4 h0
  have h7 : ¬ p true 4 6 := fun t => c785 h _x29 h1 h5 t h0 h4
  have h8 : ¬ p true 1 6 := fun t => c815 h t _x29 h4 h0 h2 h5
  exact c7471 h h8 h7 h4 h6 _x26 _x35 h0 _x42 h1 h2 _x29 h3
theorem c7473 (_x31 : p true 1 5) (_x14 : ¬ p false 2 5) (_x15 : p false 2 6) (_x2 : p false 0 2) (_x42 : ¬ p true 5 6) (_x13 : ¬ p false 2 4) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : ¬ p false 4 5 := fun t => c7466 h t _x42 _x13 _x29 _x9 _x17
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c7455 h t _x42 _x13 _x29 _x9 _x17)
  have h3 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h4 : p false 3 6 := Classical.byContradiction (fun t => c7399 h t _x13 _x29 _x9 _x17)
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7343 h t _x13 _x29 _x9 _x17)
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h8 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h9 : p true 0 5 := Classical.byContradiction (fun t => c7472 h t _x31 h0 _x2 _x42 _x13 _x29 _x9 _x17)
  have h10 : ¬ p true 0 3 := fun t => c111 h h9 t _x29 h7 h6 h0
  have h11 : ¬ p true 0 4 := fun t => c135 h h9 t h6 h5 _x29 h8
  have h12 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h10)
  have h13 : ¬ p true 3 6 := fun t => c7348 h _x31 h10 h0 h12 t _x13 _x29 _x9 _x17
  have h14 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h11)
  have h15 : ¬ p false 0 1 := fun t => c4822 h h1 h14 h12 _x2 t
  have h16 : ¬ p true 2 3 := fun t => c4813 h h8 t _x31 h7 h6 h0 h13 h5 h2 _x29 h9
  have h17 : p true 0 1 := Classical.byContradiction (fun t => c1 h h15 t)
  have h18 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h16)
  have h19 : ¬ p true 3 4 := fun t => c27 h h9 h17 h5 h6 t h8
  have h20 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h19)
  have h21 : ¬ p false 0 5 := fun t => c716 h t h14 h20 h18 _x15 h3
  have h22 : ¬ p false 1 2 := fun t => c7181 h h20 h18 h14 h3 h17 t h6 _x29 h7 _x17
  have h23 : p false 1 6 := Classical.byContradiction (fun t => c6479 h h22 t h21 _x14 h15 h14 _x15 h4 h1 _x2 _x17)
  have h24 : p false 1 3 := Classical.byContradiction (fun t => c1336 h h15 h22 t _x9 h21 _x14 _x17 h1)
  exact c218 h h14 _x2 _x15 h23 h24 h20
theorem c7474 (_x26 : p true 0 5) (_x14 : ¬ p false 2 5) (_x15 : p false 2 6) (_x2 : p false 0 2) (_x42 : ¬ p true 5 6) (_x13 : ¬ p false 2 4) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : ¬ p true 1 5 := fun t => c7473 h t _x14 _x15 _x2 _x42 _x13 _x29 _x9 _x17
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h0)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : ¬ p false 4 5 := fun t => c7466 h t _x42 _x13 _x29 _x9 _x17
  have h4 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h5 : p false 3 6 := Classical.byContradiction (fun t => c7399 h t _x13 _x29 _x9 _x17)
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7343 h t _x13 _x29 _x9 _x17)
  have h7 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h8 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h9 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h10 : ¬ p true 0 3 := fun t => c111 h _x26 t _x29 h8 h7 h2
  have h11 : ¬ p true 0 4 := fun t => c135 h _x26 t h7 h6 _x29 h9
  have h12 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h10)
  have h13 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h11)
  have h14 : ¬ p false 0 1 := fun t => c4822 h h3 h13 h12 _x2 t
  have h15 : ¬ p false 1 3 := fun t => c344 h h12 _x2 _x15 h4 h1 t
  have h16 : ¬ p false 1 2 := fun t => c316 h h12 _x2 t h1 h4 h5
  have h17 : p true 0 1 := Classical.byContradiction (fun t => c1 h h14 t)
  have h18 : p false 0 5 := Classical.byContradiction (fun t => c1336 h h14 h16 h15 _x9 t _x14 _x17 h3)
  have h19 : ¬ p true 2 3 := fun t => c47 h _x26 h17 h8 h7 t h9
  have h20 : ¬ p true 3 4 := fun t => c27 h _x26 h17 h6 h7 t h9
  have h21 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h19)
  have h22 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h20)
  have h23 : ¬ p false 1 6 := fun t => c328 h h18 _x2 h21 h5 t h1
  exact c7178 h h2 h23 h21 h15 h13 h22 _x15 h14 h7 _x29 _x9 _x17
theorem c7476 (_x39 : ¬ p true 3 6) (_x32 : ¬ p true 1 6) (_x23 : ¬ p true 0 2) (_x24 : ¬ p true 0 3) (_x25 : ¬ p true 0 4) (_x26 : ¬ p true 0 5) (_x40 : p true 4 5) (_x42 : ¬ p true 5 6) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x38 : p true 3 5) : False := by
  have h0 : p true 4 6 := Classical.byContradiction (fun t => c1138 h _x23 _x24 _x25 _x26 _x32 _x39 t _x42)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c1140 h _x23 _x24 _x25 _x26 _x32 t _x39 _x42)
  exact c785 h _x29 _x28 h1 h0 _x40 _x38
theorem c7477 (_x32 : ¬ p true 1 6) (_x23 : ¬ p true 0 2) (_x24 : ¬ p true 0 3) (_x25 : ¬ p true 0 4) (_x26 : ¬ p true 0 5) (_x35 : p true 2 5) (_x40 : p true 4 5) (_x42 : ¬ p true 5 6) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x30 : p true 1 4) (_x38 : p true 3 5) : False := by
  have h0 : p true 3 6 := Classical.byContradiction (fun t => c7476 h t _x32 _x23 _x24 _x25 _x26 _x40 _x42 _x28 _x29 _x38)
  have h1 : ¬ p true 4 6 := fun t => c769 h _x30 _x28 _x35 _x38 h0 t
  have h2 : ¬ p true 2 6 := fun t => c781 h _x30 _x28 t h0 _x38 _x40
  exact c1139 h _x23 _x24 _x25 _x26 _x32 h2 h1 _x42
theorem c7478 (_x24 : ¬ p true 0 3) (_x25 : ¬ p true 0 4) (_x26 : ¬ p true 0 5) (_x35 : p true 2 5) (_x2 : p false 0 2) (_x19 : ¬ p false 4 5) (_x40 : p true 4 5) (_x42 : ¬ p true 5 6) (_x28 : p true 1 2) (_x34 : p true 2 4) (_x29 : p true 1 3) (_x30 : p true 1 4) (_x38 : p true 3 5) : False := by
  have h0 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h1 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h2 : ¬ p false 0 1 := fun t => c4822 h _x19 h0 h1 _x2 t
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h h2 t)
  have h4 : ¬ p true 0 2 := fun t => c45 h t h3 _x29 _x38 _x40 _x34
  have h5 : p true 1 6 := Classical.byContradiction (fun t => c7477 h t h4 _x24 _x25 _x26 _x35 _x40 _x42 _x28 _x29 _x30 _x38)
  have h6 : ¬ p true 3 6 := fun t => c759 h h5 _x28 _x34 _x40 _x38 t
  have h7 : ¬ p true 4 6 := fun t => c811 h h5 _x29 _x38 _x35 _x34 t
  have h8 : ¬ p true 2 6 := fun t => c815 h h5 _x29 _x38 _x40 _x34 t
  exact c1137 h h4 _x24 _x25 _x26 h8 h6 h7 _x42
theorem c7479 (_x32 : p true 1 6) (_x23 : ¬ p true 0 2) (_x22 : ¬ p true 0 1) (_x25 : ¬ p true 0 4) (_x26 : ¬ p true 0 5) (_x35 : p true 2 5) (_x40 : p true 4 5) (_x42 : ¬ p true 5 6) (_x28 : p true 1 2) (_x34 : p true 2 4) (_x29 : p true 1 3) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 3 6 := fun t => c759 h _x32 _x28 _x34 _x40 _x38 t
  have h1 : ¬ p true 4 6 := fun t => c811 h _x32 _x29 _x38 _x35 _x34 t
  have h2 : ¬ p true 2 6 := fun t => c815 h _x32 _x29 _x38 _x40 _x34 t
  exact c1147 h _x22 _x23 _x25 _x26 h2 h0 h1 _x42
theorem c7480 (_x39 : ¬ p true 3 6) (_x23 : ¬ p true 0 2) (_x22 : ¬ p true 0 1) (_x25 : ¬ p true 0 4) (_x26 : ¬ p true 0 5) (_x35 : p true 2 5) (_x40 : p true 4 5) (_x42 : ¬ p true 5 6) (_x28 : p true 1 2) (_x34 : p true 2 4) (_x29 : p true 1 3) (_x30 : p true 1 4) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 1 6 := fun t => c7479 h t _x23 _x22 _x25 _x26 _x35 _x40 _x42 _x28 _x34 _x29 _x38
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c7471 h h0 t _x38 _x39 _x26 _x35 _x40 _x42 _x28 _x34 _x29 _x30)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c1150 h _x22 _x23 _x25 _x26 h0 t _x39 _x42)
  exact c785 h _x29 _x28 h2 h1 _x40 _x38
theorem c7481 (_x25 : ¬ p true 0 4) (_x26 : ¬ p true 0 5) (_x10 : p false 1 5) (_x35 : p true 2 5) (_x2 : p false 0 2) (_x19 : ¬ p false 4 5) (_x40 : p true 4 5) (_x42 : ¬ p true 5 6) (_x18 : p false 3 6) (_x28 : p true 1 2) (_x34 : p true 2 4) (_x29 : p true 1 3) (_x30 : p true 1 4) (_x38 : p true 3 5) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c7478 h t _x25 _x26 _x35 _x2 _x19 _x40 _x42 _x28 _x34 _x29 _x30 _x38)
  have h2 : ¬ p true 0 1 := fun t => c29 h h1 t _x28 _x34 _x40 _x38
  have h3 : ¬ p true 0 2 := fun t => c77 h h1 t _x28 _x30 _x40 _x38
  have h4 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h2)
  have h5 : ¬ p false 2 3 := fun t => c296 h _x2 h4 _x10 h0 _x18 t
  have h6 : p true 2 3 := Classical.byContradiction (fun t => c12 h h5 t)
  have h7 : p true 3 6 := Classical.byContradiction (fun t => c7480 h t h3 h2 _x25 _x26 _x35 _x40 _x42 _x28 _x34 _x29 _x30 _x38)
  have h8 : ¬ p true 4 6 := fun t => c769 h _x30 _x28 _x35 _x38 h7 t
  exact c4420 h h7 h8 h3 h6 _x30 _x29 _x40 h2 _x28 _x42 _x38 _x35 _x34
theorem c7482 (_x39 : p true 3 6) (_x33 : p true 2 3) (_x22 : ¬ p true 0 1) (_x23 : ¬ p true 0 2) (_x35 : p true 2 5) (_x40 : p true 4 5) (_x42 : ¬ p true 5 6) (_x28 : p true 1 2) (_x34 : p true 2 4) (_x29 : p true 1 3) (_x30 : p true 1 4) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 4 6 := fun t => c769 h _x30 _x28 _x35 _x38 _x39 t
  exact c4420 h _x39 h0 _x23 _x33 _x30 _x29 _x40 _x22 _x28 _x42 _x38 _x35 _x34
theorem c7483 (_x41 : ¬ p true 4 6) (_x33 : p true 2 3) (_x22 : ¬ p true 0 1) (_x23 : ¬ p true 0 2) (_x26 : ¬ p true 0 5) (_x35 : p true 2 5) (_x40 : p true 4 5) (_x42 : ¬ p true 5 6) (_x28 : p true 1 2) (_x34 : p true 2 4) (_x29 : p true 1 3) (_x30 : p true 1 4) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 3 6 := fun t => c7482 h t _x33 _x22 _x23 _x35 _x40 _x42 _x28 _x34 _x29 _x30 _x38
  have h1 : p true 1 6 := Classical.byContradiction (fun t => c7471 h t _x41 _x38 h0 _x26 _x35 _x40 _x42 _x28 _x34 _x29 _x30)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c3669 h _x23 _x22 h0 _x40 _x30 _x33 _x34 _x41 _x29 _x42 t _x35 _x28)
  exact c815 h h1 _x29 _x38 _x40 _x34 h2
theorem c7484 (_x14 : ¬ p false 2 5) (_x15 : p false 2 6) (_x2 : p false 0 2) (_x42 : ¬ p true 5 6) (_x13 : ¬ p false 2 4) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : ¬ p false 4 5 := fun t => c7466 h t _x42 _x13 _x29 _x9 _x17
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c7455 h t _x42 _x13 _x29 _x9 _x17)
  have h2 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c7399 h t _x13 _x29 _x9 _x17)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7343 h t _x13 _x29 _x9 _x17)
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h8 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h9 : ¬ p true 1 5 := fun t => c7473 h t _x14 _x15 _x2 _x42 _x13 _x29 _x9 _x17
  have h10 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h9)
  have h11 : ¬ p true 0 5 := fun t => c7474 h t _x14 _x15 _x2 _x42 _x13 _x29 _x9 _x17
  have h12 : p true 0 4 := Classical.byContradiction (fun t => c7481 h t h11 h10 h8 _x2 h0 h1 _x42 h3 h4 h5 _x29 h6 h7)
  have h13 : ¬ p true 0 2 := fun t => c73 h h12 t h4 _x29 h7 h1
  have h14 : ¬ p true 0 1 := fun t => c43 h h12 t _x29 h7 h8 h5
  have h15 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h14)
  have h16 : ¬ p false 2 3 := fun t => c296 h _x2 h15 h10 h2 h3 t
  have h17 : p true 2 3 := Classical.byContradiction (fun t => c12 h h16 t)
  have h18 : ¬ p true 3 6 := fun t => c7482 h t h17 h14 h13 h8 h1 _x42 h4 h5 _x29 h6 h7
  have h19 : p true 4 6 := Classical.byContradiction (fun t => c7483 h t h17 h14 h13 h11 h8 h1 _x42 h4 h5 _x29 h6 h7)
  have h20 : ¬ p true 2 6 := fun t => c785 h _x29 h4 t h19 h1 h7
  have h21 : ¬ p true 1 6 := fun t => c811 h t _x29 h7 h8 h5 h19
  exact c3630 h h13 h14 h18 h6 h17 h5 h7 h21 _x29 _x42 h20 h8 h4
theorem c7488 (_x26 : p true 0 5) (_x37 : p true 3 4) (_x4 : p false 0 4) (_x2 : p false 0 2) (_x19 : ¬ p false 4 5) (_x40 : p true 4 5) (_x28 : p true 1 2) (_x34 : p true 2 4) (_x29 : p true 1 3) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 0 3 := fun t => c107 h _x26 t _x29 _x28 _x34 _x40
  have h1 : ¬ p true 0 1 := fun t => c27 h _x26 t _x28 _x34 _x37 _x38
  have h2 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h0)
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h1)
  exact c4822 h _x19 _x4 h2 _x2 h3
theorem c7489 (_x39 : p true 3 6) (_x31 : p true 1 5) (_x23 : ¬ p true 0 2) (_x24 : ¬ p true 0 3) (_x26 : ¬ p true 0 5) (_x25 : ¬ p true 0 4) (_x40 : p true 4 5) (_x42 : ¬ p true 5 6) (_x28 : p true 1 2) (_x34 : p true 2 4) (_x30 : p true 1 4) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 4 6 := fun t => c763 h _x31 _x28 _x34 t _x39 _x38
  have h1 : ¬ p true 2 6 := fun t => c833 h _x31 _x30 _x34 t _x39 _x38
  have h2 : ¬ p true 1 6 := fun t => c759 h t _x28 _x34 _x40 _x38 _x39
  exact c1139 h _x23 _x24 _x25 _x26 h2 h1 h0 _x42
theorem c7490 (_x11 : p false 1 6) (_x20 : ¬ p false 4 6) (_x12 : p false 2 3) (_x10 : ¬ p false 1 5) (_x1 : ¬ p false 0 1) (_x3 : p false 0 3) (_x5 : p false 0 5) (_x16 : ¬ p false 3 4) (_x14 : p false 2 5) (_x15 : p false 2 6) (_x19 : ¬ p false 4 5) (_x21 : p false 5 6) (_x13 : ¬ p false 2 4) : False := by
  have h0 : ¬ p false 1 3 := fun t => c352 h _x5 _x3 t _x11 _x15 _x14
  have h1 : ¬ p false 1 2 := fun t => c356 h _x5 _x3 _x12 t _x11 _x21
  exact c1282 h _x1 h1 h0 _x10 _x13 _x16 _x19 _x20
theorem c7491 (_x10 : ¬ p false 1 5) (_x1 : ¬ p false 0 1) (_x24 : ¬ p true 0 3) (_x26 : ¬ p true 0 5) (_x16 : ¬ p false 3 4) (_x25 : ¬ p true 0 4) (_x14 : p false 2 5) (_x15 : p false 2 6) (_x19 : ¬ p false 4 5) (_x40 : p true 4 5) (_x42 : ¬ p true 5 6) (_x18 : p false 3 6) (_x28 : p true 1 2) (_x13 : ¬ p false 2 4) (_x6 : p false 0 6) (_x29 : p true 1 3) (_x30 : p true 1 4) (_x38 : p true 3 5) : False := by
  have h0 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : ¬ p true 0 2 := fun t => c45 h t h1 _x29 _x38 _x40 h0
  have h3 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h5 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h6 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h7 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h8 : ¬ p true 3 6 := fun t => c7489 h t h7 h2 _x24 _x26 _x25 _x40 _x42 _x28 h0 _x30 _x38
  have h9 : p true 1 6 := Classical.byContradiction (fun t => c7476 h h8 t h2 _x24 _x25 _x26 _x40 _x42 _x28 _x29 _x38)
  have h10 : ¬ p true 2 6 := fun t => c815 h h9 _x29 _x38 _x40 h0 t
  have h11 : p true 4 6 := Classical.byContradiction (fun t => c1137 h h2 _x24 _x25 _x26 h10 h8 t _x42)
  have h12 : ¬ p true 2 3 := fun t => c855 h h9 h7 _x38 t h0 h11
  have h13 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h12)
  have h14 : ¬ p false 4 6 := fun t => c728 h h4 h5 t _x18 h13 _x14
  have h15 : ¬ p false 1 6 := fun t => c7490 h t h14 h13 _x10 _x1 h3 h4 _x16 _x14 _x15 _x19 h6 _x13
  have h16 : p false 1 3 := Classical.byContradiction (fun t => c1267 h _x1 t _x10 h15 _x13 _x16 _x19 h14)
  have h17 : p false 1 2 := Classical.byContradiction (fun t => c1272 h _x1 t _x10 h15 _x13 _x16 _x19 h14)
  exact c346 h _x6 h3 h16 h17 _x14 h6
theorem c7492 (_x24 : ¬ p true 0 3) (_x25 : ¬ p true 0 4) (_x14 : p false 2 5) (_x15 : p false 2 6) (_x2 : p false 0 2) (_x19 : ¬ p false 4 5) (_x40 : p true 4 5) (_x42 : ¬ p true 5 6) (_x18 : p false 3 6) (_x28 : p true 1 2) (_x13 : ¬ p false 2 4) (_x6 : p false 0 6) (_x29 : p true 1 3) (_x30 : p true 1 4) (_x38 : p true 3 5) : False := by
  have h0 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h2 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h3 : ¬ p false 3 4 := fun t => c654 h h1 _x2 _x14 h2 _x18 t
  have h4 : p true 3 4 := Classical.byContradiction (fun t => c16 h h3 t)
  have h5 : ¬ p true 0 5 := fun t => c7488 h t h4 h1 _x2 _x19 _x40 _x28 h0 _x29 _x38
  have h6 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h7 : ¬ p false 0 1 := fun t => c4822 h _x19 h1 h6 _x2 t
  have h8 : p true 0 1 := Classical.byContradiction (fun t => c1 h h7 t)
  have h9 : ¬ p true 0 2 := fun t => c45 h t h8 _x29 _x38 _x40 h0
  have h10 : p false 1 5 := Classical.byContradiction (fun t => c7491 h t h7 _x24 h5 h3 _x25 _x14 _x15 _x19 _x40 _x42 _x18 _x28 _x13 _x6 _x29 _x30 _x38)
  have h11 : ¬ p false 1 6 := fun t => c332 h h6 _x2 _x14 h10 t _x18
  have h12 : ¬ p false 1 3 := fun t => c330 h _x6 _x2 _x14 h10 t _x18
  have h13 : ¬ p false 1 2 := fun t => c316 h h6 _x2 t h10 h2 _x18
  have h14 : p true 1 6 := Classical.byContradiction (fun t => c11 h h11 t)
  have h15 : p false 4 6 := Classical.byContradiction (fun t => c1277 h h7 h13 h12 h11 _x13 h3 _x19 t)
  have h16 : ¬ p true 3 6 := fun t => c759 h h14 _x28 h0 _x40 _x38 t
  have h17 : ¬ p true 2 6 := fun t => c815 h h14 _x29 _x38 _x40 h0 t
  have h18 : ¬ p false 2 3 := fun t => c676 h h1 h6 t _x14 h2 h15
  have h19 : p true 4 6 := Classical.byContradiction (fun t => c1137 h h9 _x24 _x25 h5 h17 h16 t _x42)
  have h20 : p true 2 3 := Classical.byContradiction (fun t => c12 h h18 t)
  exact c747 h h14 _x28 h20 _x38 _x40 h19
theorem c7493 (_x10 : p false 1 5) (_x1 : p false 0 1) (_x4 : p false 0 4) (_x14 : p false 2 5) (_x15 : p false 2 6) (_x2 : p false 0 2) (_x19 : ¬ p false 4 5) (_x21 : p false 5 6) (_x18 : p false 3 6) (_x13 : ¬ p false 2 4) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : ¬ p false 1 3 := fun t => c284 h _x2 _x1 t _x18 _x21 _x14
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h2 : ¬ p false 0 3 := fun t => c4853 h h1 _x4 t _x2 _x1
  have h3 : ¬ p false 4 6 := fun t => c408 h _x4 _x1 _x10 _x14 _x15 t
  have h4 : ¬ p false 2 3 := fun t => c296 h _x2 _x1 _x10 _x21 _x18 t
  exact c1632 h h2 h0 h4 _x17 _x9 _x13 _x19 h3
theorem c7494 (_x41 : p true 4 6) (_x39 : ¬ p true 3 6) (_x33 : p true 2 3) (_x31 : p true 1 5) (_x24 : p true 0 3) (_x40 : p true 4 5) (_x42 : ¬ p true 5 6) (_x28 : p true 1 2) (_x34 : p true 2 4) (_x29 : p true 1 3) (_x30 : p true 1 4) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 0 1 := fun t => c29 h _x24 t _x28 _x34 _x40 _x38
  have h1 : ¬ p true 2 6 := fun t => c785 h _x29 _x28 t _x41 _x40 _x38
  have h2 : ¬ p true 1 6 := fun t => c747 h t _x28 _x33 _x38 _x40 _x41
  exact c3770 h _x24 h0 _x40 h1 _x31 _x39 _x33 _x29 _x34 _x30 h2 _x42 _x28
theorem c7495 (_x39 : ¬ p true 3 6) (_x33 : p true 2 3) (_x31 : p true 1 5) (_x24 : p true 0 3) (_x26 : ¬ p true 0 5) (_x25 : ¬ p true 0 4) (_x40 : p true 4 5) (_x42 : ¬ p true 5 6) (_x28 : p true 1 2) (_x34 : p true 2 4) (_x29 : p true 1 3) (_x30 : p true 1 4) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 0 2 := fun t => c77 h _x24 t _x28 _x30 _x40 _x38
  have h1 : ¬ p true 0 1 := fun t => c29 h _x24 t _x28 _x34 _x40 _x38
  have h2 : ¬ p true 4 6 := fun t => c7494 h t _x39 _x33 _x31 _x24 _x40 _x42 _x28 _x34 _x29 _x30 _x38
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c1147 h h1 h0 _x25 _x26 t _x39 h2 _x42)
  have h4 : p true 1 6 := Classical.byContradiction (fun t => c1148 h h1 h0 _x25 _x26 t _x39 h2 _x42)
  exact c815 h h4 _x29 _x38 _x40 _x34 h3
theorem c7496 (_x39 : p true 3 6) (_x31 : p true 1 5) (_x23 : ¬ p true 0 2) (_x22 : ¬ p true 0 1) (_x26 : ¬ p true 0 5) (_x25 : ¬ p true 0 4) (_x40 : p true 4 5) (_x42 : ¬ p true 5 6) (_x28 : p true 1 2) (_x34 : p true 2 4) (_x30 : p true 1 4) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 4 6 := fun t => c763 h _x31 _x28 _x34 t _x39 _x38
  have h1 : ¬ p true 2 6 := fun t => c833 h _x31 _x30 _x34 t _x39 _x38
  have h2 : ¬ p true 1 6 := fun t => c759 h t _x28 _x34 _x40 _x38 _x39
  exact c1149 h _x22 _x23 _x25 _x26 h2 h1 h0 _x42
theorem c7497 (_x25 : ¬ p true 0 4) (_x15 : p false 2 6) (_x2 : p false 0 2) (_x42 : ¬ p true 5 6) (_x13 : ¬ p false 2 4) (_x29 : p true 1 3) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 2 5 := Classical.byContradiction (fun t => c7484 h t _x15 _x2 _x42 _x13 _x29 _x9 _x17)
  have h1 : ¬ p false 4 5 := fun t => c7466 h t _x42 _x13 _x29 _x9 _x17
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c7455 h t _x42 _x13 _x29 _x9 _x17)
  have h3 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h4 : p false 3 6 := Classical.byContradiction (fun t => c7399 h t _x13 _x29 _x9 _x17)
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7343 h t _x13 _x29 _x9 _x17)
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h8 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h9 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h10 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h11 : ¬ p false 3 4 := fun t => c654 h h10 _x2 h0 h3 h4 t
  have h12 : p true 3 4 := Classical.byContradiction (fun t => c16 h h11 t)
  have h13 : ¬ p true 0 5 := fun t => c7488 h t h12 h10 _x2 h1 h2 h5 h6 _x29 h9
  have h14 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h13)
  have h15 : p true 0 3 := Classical.byContradiction (fun t => c7492 h t _x25 h0 _x15 _x2 h1 h2 _x42 h4 h5 _x13 h7 _x29 h8 h9)
  have h16 : ¬ p true 0 1 := fun t => c29 h h15 t h5 h6 h2 h9
  have h17 : ¬ p true 0 2 := fun t => c77 h h15 t h5 h8 h2 h9
  have h18 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h16)
  have h19 : ¬ p false 1 3 := fun t => c284 h _x2 h18 t h4 h3 h0
  have h20 : ¬ p false 1 5 := fun t => c7493 h t h18 h10 h0 _x15 _x2 h1 h3 h4 _x13 _x9 _x17
  have h21 : p true 1 5 := Classical.byContradiction (fun t => c10 h h20 t)
  have h22 : ¬ p true 3 6 := fun t => c7496 h t h21 h17 h16 h13 _x25 h2 _x42 h5 h6 h8 h9
  have h23 : ¬ p true 2 3 := fun t => c7495 h h22 t h21 h15 h13 _x25 h2 _x42 h5 h6 _x29 h8 h9
  have h24 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h23)
  have h25 : ¬ p false 4 6 := fun t => c728 h h14 h10 t h4 h24 h0
  have h26 : ¬ p false 1 6 := fun t => c302 h h14 h18 t h4 h24 h0
  have h27 : ¬ p false 1 2 := fun t => c264 h h14 h18 t h24 h4 h3
  exact c4053 h h24 h26 h25 h11 h19 _x13 h27 h4 h3 h10 _x2 h18
theorem c7498 (_x11 : ¬ p false 1 6) (_x7 : ¬ p false 1 2) (_x8 : ¬ p false 1 3) (_x4 : ¬ p false 0 4) (_x3 : p false 0 3) (_x10 : ¬ p false 1 5) (_x14 : p false 2 5) (_x2 : p false 0 2) (_x19 : ¬ p false 4 5) (_x21 : p false 5 6) (_x13 : ¬ p false 2 4) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c1266 h _x7 _x8 _x10 _x11 _x4 _x13 t _x19)
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c1264 h _x7 _x8 _x10 _x11 _x4 _x13 _x19 t)
  exact c656 h _x3 _x2 _x14 _x21 h1 h0
theorem c7499 (_x41 : ¬ p true 4 6) (_x39 : ¬ p true 3 6) (_x33 : p true 2 3) (_x22 : ¬ p true 0 1) (_x24 : ¬ p true 0 3) (_x31 : p true 1 5) (_x26 : ¬ p true 0 5) (_x40 : p true 4 5) (_x42 : ¬ p true 5 6) (_x34 : p true 2 4) (_x29 : p true 1 3) (_x30 : p true 1 4) (_x38 : p true 3 5) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c3171 h _x22 _x26 _x24 _x42 _x39 _x33 _x31 _x40 t _x41 _x29)
  have h1 : p true 1 6 := Classical.byContradiction (fun t => c3292 h _x26 _x24 _x22 _x41 _x31 _x39 _x33 _x42 _x30 _x38 t)
  exact c815 h h1 _x29 _x38 _x40 _x34 h0
end A5.SevenCert
