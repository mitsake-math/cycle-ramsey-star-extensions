import A5Seven074
namespace A5.SevenCert
variable {p : Coloring} (h : Bad p)
include h
theorem c16275 (_x24 : p true 0 3) (_x40 : p true 4 5) (_x20 : p false 4 6) (_x13 : p false 2 4) (_x27 : p true 0 6) (_x11 : p false 1 6) (_x10 : p false 1 5) (_x28 : ¬ p true 1 2) (_x29 : ¬ p true 1 3) (_x36 : p true 2 6) (_x14 : ¬ p false 2 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h5 : ¬ p false 3 5 := fun t => c16272 h t _x20 _x13 _x27 _x11 _x10 _x28 _x29 _x36 h3 _x25 h1
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h h5 t)
  have h7 : ¬ p true 1 6 := fun t => c16273 h t h6 _x20 _x13 _x11 h4 _x36 h3 h2 h1
  have h8 : ¬ p true 3 4 := fun t => c687 h _x27 _x24 t _x40 h3 _x36
  have h9 : ¬ p true 2 4 := fun t => c695 h _x27 _x24 h6 _x40 t _x36
  have h10 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h8)
  have h11 : ¬ p false 0 2 := fun t => c16274 h t _x24 _x20 _x13 _x27 _x11 _x10 _x28 _x29 _x36 h3 _x25 h1
  have h12 : p true 0 2 := Classical.byContradiction (fun t => c2 h h11 t)
  have h13 : ¬ p true 4 6 := fun t => c665 h _x24 h12 _x36 t _x40 h6
  have h14 : p true 1 5 := Classical.byContradiction (fun t => c1290 h _x28 _x29 t h7 _x25 h9 h8 h13)
  have h15 : ¬ p true 3 6 := fun t => c293 h h12 h1 h14 h6 t _x36
  have h16 : ¬ p true 2 3 := fun t => c291 h _x27 h1 h14 h6 t _x36
  have h17 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h15)
  have h18 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h16)
  have h19 : ¬ p false 0 3 := fun t => c246 h h2 t h17 _x11 h0 _x13
  have h20 : ¬ p false 0 6 := fun t => c254 h t h2 _x13 h0 h4 h17
  have h21 : ¬ p false 5 6 := fun t => c756 h _x10 h0 _x13 h10 h17 t
  have h22 : ¬ p false 4 5 := fun t => c858 h _x11 _x10 t _x13 h18 h17
  exact c1077 h _x1 h11 h19 h20 _x14 h5 h22 h21
theorem c16276 (_x40 : p true 4 5) (_x20 : p false 4 6) (_x13 : p false 2 4) (_x27 : p true 0 6) (_x11 : p false 1 6) (_x10 : p false 1 5) (_x28 : ¬ p true 1 2) (_x29 : ¬ p true 1 3) (_x36 : p true 2 6) (_x14 : ¬ p false 2 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h5 : ¬ p false 3 5 := fun t => c16272 h t _x20 _x13 _x27 _x11 _x10 _x28 _x29 _x36 h3 _x25 h1
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h h5 t)
  have h7 : ¬ p true 1 6 := fun t => c16273 h t h6 _x20 _x13 _x11 h4 _x36 h3 h2 h1
  have h8 : ¬ p true 0 3 := fun t => c16275 h t _x40 _x20 _x13 _x27 _x11 _x10 _x28 _x29 _x36 _x14 _x25 _x1
  have h9 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h8)
  have h10 : ¬ p false 3 6 := fun t => c246 h h2 h9 t _x11 h0 _x13
  have h11 : ¬ p false 0 2 := fun t => c216 h h9 t _x13 _x20 _x11 h4
  have h12 : ¬ p false 2 3 := fun t => c236 h h2 h9 t h0 _x11 _x20
  have h13 : p true 3 6 := Classical.byContradiction (fun t => c18 h h10 t)
  have h14 : p true 0 2 := Classical.byContradiction (fun t => c2 h h11 t)
  have h15 : p true 2 3 := Classical.byContradiction (fun t => c12 h h12 t)
  have h16 : ¬ p true 1 5 := fun t => c293 h h14 h1 t h6 h13 _x36
  have h17 : ¬ p true 2 4 := fun t => c639 h _x27 h14 t _x40 h6 h13
  have h18 : ¬ p true 3 4 := fun t => c651 h _x27 h14 h3 _x40 t h13
  have h19 : ¬ p true 4 6 := fun t => c627 h _x27 h14 h15 h6 _x40 t
  exact c1290 h _x28 _x29 h16 h7 _x25 h17 h18 h19
theorem c16278 (_x34 : ¬ p true 2 4) (_x31 : ¬ p true 1 5) (_x23 : p true 0 2) (_x40 : ¬ p true 4 5) (_x32 : ¬ p true 1 6) (_x38 : p true 3 5) (_x27 : p true 0 6) (_x28 : ¬ p true 1 2) (_x29 : ¬ p true 1 3) (_x35 : p true 2 5) (_x25 : ¬ p true 0 4) : False := by
  have h0 : p true 4 6 := Classical.byContradiction (fun t => c1289 h _x28 _x29 _x31 _x32 _x25 _x34 _x40 t)
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c1291 h _x28 _x29 _x31 _x32 _x25 _x34 t _x40)
  exact c647 h _x27 _x23 _x35 _x38 h1 h0
theorem c16279 (_x31 : ¬ p true 1 5) (_x23 : p true 0 2) (_x24 : p true 0 3) (_x40 : ¬ p true 4 5) (_x32 : ¬ p true 1 6) (_x38 : p true 3 5) (_x13 : p false 2 4) (_x27 : p true 0 6) (_x11 : p false 1 6) (_x28 : ¬ p true 1 2) (_x29 : ¬ p true 1 3) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x25 : ¬ p true 0 4) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c16278 h t _x31 _x23 _x40 _x32 _x38 _x27 _x28 _x29 _x35 _x25)
  have h3 : ¬ p true 4 6 := fun t => c691 h _x27 _x24 _x38 _x35 h2 t
  have h4 : p true 3 4 := Classical.byContradiction (fun t => c1288 h _x28 _x29 _x31 _x32 _x25 t _x40 h3)
  have h5 : ¬ p true 0 5 := fun t => c737 h _x27 t _x38 h4 h2 _x36
  have h6 : ¬ p true 5 6 := fun t => c683 h _x27 _x24 h4 h2 _x35 t
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h5)
  have h8 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h6)
  exact c476 h h7 h1 _x13 h0 _x11 h8
theorem c16280 (_x24 : p true 0 3) (_x40 : ¬ p true 4 5) (_x20 : p false 4 6) (_x13 : p false 2 4) (_x27 : p true 0 6) (_x11 : p false 1 6) (_x10 : p false 1 5) (_x28 : ¬ p true 1 2) (_x29 : ¬ p true 1 3) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x25 : ¬ p true 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : ¬ p false 3 5 := fun t => c16272 h t _x20 _x13 _x27 _x11 _x10 _x28 _x29 _x36 _x35 _x25 _x22
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h h3 t)
  have h5 : ¬ p true 1 6 := fun t => c16273 h t h4 _x20 _x13 _x11 h2 _x36 _x35 h1 _x22
  have h6 : ¬ p false 0 2 := fun t => c16274 h t _x24 _x20 _x13 _x27 _x11 _x10 _x28 _x29 _x36 _x35 _x25 _x22
  have h7 : p true 0 2 := Classical.byContradiction (fun t => c2 h h6 t)
  have h8 : p true 1 5 := Classical.byContradiction (fun t => c16279 h t h7 _x24 _x40 h5 h4 _x13 _x27 _x11 _x28 _x29 _x36 _x35 _x25)
  have h9 : ¬ p true 3 6 := fun t => c293 h h7 _x22 h8 h4 t _x36
  have h10 : ¬ p true 2 3 := fun t => c291 h _x27 _x22 h8 h4 t _x36
  have h11 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h9)
  have h12 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h10)
  exact c858 h _x11 _x10 h0 _x13 h12 h11
theorem c16281 (_x20 : p false 4 6) (_x13 : p false 2 4) (_x27 : p true 0 6) (_x11 : p false 1 6) (_x10 : p false 1 5) (_x28 : ¬ p true 1 2) (_x29 : ¬ p true 1 3) (_x36 : p true 2 6) (_x14 : ¬ p false 2 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h5 : ¬ p false 3 5 := fun t => c16272 h t _x20 _x13 _x27 _x11 _x10 _x28 _x29 _x36 h2 _x25 h4
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h h5 t)
  have h7 : ¬ p true 1 6 := fun t => c16273 h t h6 _x20 _x13 _x11 h1 _x36 h2 h3 h4
  have h8 : ¬ p true 4 5 := fun t => c16276 h t _x20 _x13 _x27 _x11 _x10 _x28 _x29 _x36 _x14 _x25 _x1
  have h9 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h8)
  have h10 : ¬ p true 0 3 := fun t => c16280 h t h8 _x20 _x13 _x27 _x11 _x10 _x28 _x29 _x36 h2 _x25 h4
  have h11 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h10)
  have h12 : ¬ p false 3 6 := fun t => c246 h h3 h11 t _x11 h0 _x13
  have h13 : ¬ p false 0 2 := fun t => c216 h h11 t _x13 _x20 _x11 h1
  have h14 : ¬ p false 2 3 := fun t => c236 h h3 h11 t h0 _x11 _x20
  have h15 : ¬ p false 5 6 := fun t => c556 h h3 h11 h1 _x10 t _x20
  have h16 : ¬ p false 0 5 := fun t => c106 h t h11 h1 h0 _x13 h9
  have h17 : p true 3 6 := Classical.byContradiction (fun t => c18 h h12 t)
  have h18 : p true 0 2 := Classical.byContradiction (fun t => c2 h h13 t)
  have h19 : p true 2 3 := Classical.byContradiction (fun t => c12 h h14 t)
  have h20 : p true 5 6 := Classical.byContradiction (fun t => c21 h h15 t)
  have h21 : p true 0 5 := Classical.byContradiction (fun t => c5 h h16 t)
  have h22 : ¬ p true 1 5 := fun t => c293 h h18 h4 t h6 h17 _x36
  have h23 : p true 2 4 := Classical.byContradiction (fun t => c16278 h t h22 h18 h8 h7 h6 _x27 _x28 _x29 h2 _x25)
  have h24 : ¬ p true 4 6 := fun t => c735 h _x27 h21 h6 h19 h23 t
  have h25 : ¬ p true 3 4 := fun t => c635 h _x27 h18 h23 t h6 h20
  exact c1288 h _x28 _x29 h22 h7 _x25 h25 h8 h24
theorem c16282 (_x24 : p true 0 3) (_x32 : p true 1 6) (_x20 : ¬ p false 4 6) (_x13 : p false 2 4) (_x11 : p false 1 6) (_x10 : p false 1 5) (_x8 : p false 1 3) (_x15 : ¬ p false 2 6) (_x35 : p true 2 5) (_x4 : p false 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h4 : ¬ p true 3 5 := fun t => c301 h _x24 h3 _x32 h2 _x35 t
  have h5 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h4)
  have h6 : ¬ p false 0 5 := fun t => c134 h t _x4 _x13 h0 _x8 h5
  have h7 : ¬ p false 0 3 := fun t => c126 h _x4 t h5 _x10 h0 _x13
  have h8 : ¬ p false 0 2 := fun t => c16237 h t _x13 h5 _x32 _x10 _x8 h2 _x35 _x4 h3
  have h9 : p true 0 5 := Classical.byContradiction (fun t => c5 h h6 t)
  have h10 : p true 0 2 := Classical.byContradiction (fun t => c2 h h8 t)
  have h11 : ¬ p true 3 4 := fun t => c689 h h9 _x24 t h1 h2 _x35
  have h12 : ¬ p true 4 5 := fun t => c425 h h10 h3 _x32 h1 t _x35
  have h13 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h11)
  have h14 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h12)
  have h15 : ¬ p false 5 6 := fun t => c754 h _x11 h0 _x13 h13 h5 t
  have h16 : ¬ p false 3 6 := fun t => c758 h _x11 h0 _x13 h14 h5 t
  exact c1127 h _x1 h8 h7 h6 _x15 h16 _x20 h15
theorem c16283 (_x32 : p true 1 6) (_x20 : ¬ p false 4 6) (_x13 : p false 2 4) (_x27 : p true 0 6) (_x11 : p false 1 6) (_x10 : p false 1 5) (_x28 : ¬ p true 1 2) (_x29 : ¬ p true 1 3) (_x15 : ¬ p false 2 6) (_x35 : p true 2 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h3 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h5 : ¬ p true 0 3 := fun t => c16282 h t _x32 _x20 _x13 _x11 _x10 h1 _x15 _x35 h3 _x1
  have h6 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h5)
  have h7 : ¬ p false 3 5 := fun t => c126 h h3 h6 t _x10 h0 _x13
  have h8 : ¬ p false 3 6 := fun t => c246 h h3 h6 t _x11 h0 _x13
  have h9 : p true 3 5 := Classical.byContradiction (fun t => c17 h h7 t)
  have h10 : p true 3 6 := Classical.byContradiction (fun t => c18 h h8 t)
  have h11 : ¬ p true 0 2 := fun t => c305 h t h4 _x32 h10 h9 _x35
  have h12 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h11)
  have h13 : ¬ p false 4 5 := fun t => c96 h h6 h12 _x13 t _x10 h1
  have h14 : p true 4 5 := Classical.byContradiction (fun t => c19 h h13 t)
  have h15 : ¬ p true 1 4 := fun t => c399 h _x27 h4 t h14 _x35 h2
  have h16 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h15)
  have h17 : ¬ p false 0 5 := fun t => c16257 h t h11 h15 h12 _x27 _x13 h5 h9 _x10 _x28 _x29 h2 _x25 h4
  have h18 : ¬ p false 2 3 := fun t => c1978 h _x10 h8 h16 _x20 h3 h12 h6 h1 t _x13
  have h19 : p true 0 5 := Classical.byContradiction (fun t => c5 h h17 t)
  have h20 : p true 2 3 := Classical.byContradiction (fun t => c12 h h18 t)
  exact c299 h h19 h4 _x32 h2 h20 h9
theorem c16284 (_x23 : p true 0 2) (_x37 : ¬ p true 3 4) (_x33 : ¬ p true 2 3) (_x30 : ¬ p true 1 4) (_x40 : p true 4 5) (_x24 : p true 0 3) (_x32 : ¬ p true 1 6) (_x41 : p true 4 6) (_x28 : ¬ p true 1 2) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x22 : p true 0 1) : False := by
  have h0 : ¬ p true 3 5 := fun t => c665 h _x24 _x23 _x36 _x41 _x40 t
  have h1 : ¬ p true 3 6 := fun t => c653 h _x24 _x23 _x35 _x40 _x41 t
  have h2 : ¬ p true 1 5 := fun t => c413 h _x23 _x22 t _x40 _x41 _x36
  exact c1237 h _x28 _x30 h2 _x32 _x33 _x37 h0 h1
theorem c16285 (_x40 : p true 4 5) (_x24 : p true 0 3) (_x32 : ¬ p true 1 6) (_x20 : ¬ p false 4 6) (_x13 : p false 2 4) (_x27 : p true 0 6) (_x11 : p false 1 6) (_x10 : p false 1 5) (_x28 : ¬ p true 1 2) (_x8 : p false 1 3) (_x15 : ¬ p false 2 6) (_x14 : ¬ p false 2 5) (_x4 : p false 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h4 : ¬ p true 1 4 := fun t => c399 h _x27 _x22 t _x40 h3 h2
  have h5 : ¬ p true 2 3 := fun t => c675 h _x27 _x24 t h3 _x40 h1
  have h6 : ¬ p true 3 4 := fun t => c687 h _x27 _x24 t _x40 h3 h2
  have h7 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h5)
  have h8 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h6)
  have h9 : ¬ p false 0 6 := fun t => c256 h t _x4 _x13 h7 _x8 _x11
  have h10 : ¬ p false 0 5 := fun t => c136 h t _x4 _x13 h7 _x8 _x10
  have h11 : ¬ p true 0 2 := fun t => c16284 h t h6 h5 h4 _x40 _x24 _x32 h1 _x28 h2 h3 _x22
  have h12 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h11)
  have h13 : ¬ p false 3 5 := fun t => c78 h _x4 h12 h0 _x10 t h8
  have h14 : ¬ p false 3 6 := fun t => c198 h _x4 h12 h0 _x11 t h8
  have h15 : ¬ p false 4 5 := fun t => c84 h _x4 h12 h7 _x8 _x10 t
  exact c1868 h h10 _x14 h13 h15 h9 _x15 h14 _x20
theorem c16286 (_x17 : p false 3 5) (_x19 : p false 4 5) (_x24 : p true 0 3) (_x20 : ¬ p false 4 6) (_x13 : p false 2 4) (_x11 : p false 1 6) (_x10 : p false 1 5) (_x8 : p false 1 3) (_x15 : ¬ p false 2 6) (_x35 : p true 2 5) (_x4 : p false 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h3 : ¬ p false 0 5 := fun t => c134 h t _x4 _x13 h0 _x8 _x17
  have h4 : ¬ p false 0 3 := fun t => c126 h _x4 t _x17 _x10 h0 _x13
  have h5 : ¬ p false 0 2 := fun t => c72 h _x4 t h0 _x8 _x17 _x19
  have h6 : ¬ p false 3 6 := fun t => c758 h _x11 h0 _x13 _x19 _x17 t
  have h7 : p true 0 5 := Classical.byContradiction (fun t => c5 h h3 t)
  have h8 : p false 5 6 := Classical.byContradiction (fun t => c1127 h _x1 h5 h4 h3 _x15 h6 _x20 t)
  have h9 : ¬ p true 3 4 := fun t => c689 h h7 _x24 t h1 h2 _x35
  have h10 : ¬ p false 3 4 := fun t => c754 h _x11 h0 _x13 t _x17 h8
  exact c16 h h10 h9
theorem c16287 (_x2 : p false 0 2) (_x17 : ¬ p false 3 5) (_x40 : ¬ p true 4 5) (_x24 : p true 0 3) (_x32 : ¬ p true 1 6) (_x20 : ¬ p false 4 6) (_x13 : p false 2 4) (_x27 : p true 0 6) (_x11 : p false 1 6) (_x10 : p false 1 5) (_x28 : ¬ p true 1 2) (_x29 : ¬ p true 1 3) (_x15 : ¬ p false 2 6) (_x35 : p true 2 5) (_x25 : ¬ p true 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : ¬ p true 2 4 := fun t => c691 h _x27 _x24 h2 _x35 t h1
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h6 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h7 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h8 : ¬ p false 2 3 := fun t => c84 h h7 _x2 t h5 _x10 h4
  have h9 : ¬ p false 0 6 := fun t => c446 h t _x2 _x13 h4 _x10 _x11
  have h10 : ¬ p false 0 3 := fun t => c96 h t _x2 _x13 h4 _x10 h5
  have h11 : ¬ p false 5 6 := fun t => c440 h h7 _x2 h0 _x11 t h4
  have h12 : p true 2 3 := Classical.byContradiction (fun t => c12 h h8 t)
  have h13 : p false 3 4 := Classical.byContradiction (fun t => c1718 h h10 h8 t _x17 h9 _x15 _x20 h11)
  have h14 : ¬ p true 1 5 := fun t => c291 h _x27 _x22 t h2 h12 h6
  have h15 : ¬ p false 0 5 := fun t => c94 h t _x2 _x13 h13 h5 _x10
  have h16 : ¬ p true 0 5 := fun t => c16270 h h3 _x40 _x32 h14 _x24 t _x28 _x29 h6 _x35 _x25
  exact c5 h h15 h16
theorem c16288 (_x24 : p true 0 3) (_x13 : p false 2 4) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x15 : ¬ p false 2 6) (_x14 : ¬ p false 2 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : ¬ p true 1 2 := fun t => c16177 h t _x29 _x15 _x14 _x25 _x1
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c16236 h t _x29 _x15 _x14 _x25 _x1)
  have h3 : p false 1 6 := Classical.byContradiction (fun t => c16268 h t _x29 _x15 _x14 _x25 _x1)
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h5 : ¬ p false 4 6 := fun t => c16281 h t _x13 _x27 h3 h2 h1 _x29 h4 _x14 _x25 _x1
  have h6 : ¬ p true 1 6 := fun t => c16283 h t h5 _x13 _x27 h3 h2 h1 _x29 _x15 h0 _x25 _x1
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h8 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h9 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h10 : ¬ p true 4 5 := fun t => c16285 h t _x24 h6 h5 _x13 _x27 h3 h2 h1 h7 _x15 _x14 h8 h9
  have h11 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h10)
  have h12 : ¬ p false 3 5 := fun t => c16286 h t h11 _x24 h5 _x13 h3 h2 h7 _x15 h0 h8 _x1
  have h13 : p true 3 5 := Classical.byContradiction (fun t => c17 h h12 t)
  have h14 : ¬ p false 0 2 := fun t => c16287 h t h12 h10 _x24 h6 h5 _x13 _x27 h3 h2 h1 _x29 _x15 h0 _x25 h9
  have h15 : p true 0 2 := Classical.byContradiction (fun t => c2 h h14 t)
  have h16 : p true 1 5 := Classical.byContradiction (fun t => c16279 h t h15 _x24 h10 h6 h13 _x13 _x27 h3 h1 _x29 h4 h0 _x25)
  have h17 : ¬ p true 3 6 := fun t => c293 h h15 h9 h16 h13 t h4
  have h18 : ¬ p true 2 3 := fun t => c291 h _x27 h9 h16 h13 t h4
  have h19 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h17)
  have h20 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h18)
  exact c858 h h3 h2 h11 _x13 h20 h19
theorem c16289 (_x33 : p true 2 3) (_x40 : p true 4 5) (_x39 : p true 3 6) (_x38 : p true 3 5) (_x24 : ¬ p true 0 3) (_x32 : ¬ p true 1 6) (_x41 : p true 4 6) (_x27 : p true 0 6) (_x28 : ¬ p true 1 2) (_x29 : ¬ p true 1 3) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x25 : ¬ p true 0 4) (_x22 : p true 0 1) : False := by
  have h0 : ¬ p true 1 4 := fun t => c399 h _x27 _x22 t _x40 _x35 _x36
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h2 : ¬ p true 1 5 := fun t => c291 h _x27 _x22 t _x38 _x33 _x36
  have h3 : ¬ p false 3 4 := fun t => c2393 h _x33 _x35 h1 h0 _x27 t _x38 _x39 _x40 _x41
  have h4 : ¬ p true 0 2 := fun t => c627 h _x27 t _x33 _x38 _x40 _x41
  have h5 : ¬ p true 3 4 := fun t => c1990 h h4 _x29 _x28 h2 _x25 _x24 _x33 _x32 _x35 t _x41
  exact c16 h h3 h5
theorem c16290 (_x12 : p false 2 3) (_x3 : p false 0 3) (_x20 : ¬ p false 4 6) (_x13 : p false 2 4) (_x11 : p false 1 6) (_x10 : p false 1 5) (_x8 : p false 1 3) (_x15 : ¬ p false 2 6) (_x14 : ¬ p false 2 5) (_x4 : p false 0 4) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 3 6 := fun t => c246 h _x4 _x3 t _x11 h0 _x13
  have h2 : ¬ p false 3 5 := fun t => c126 h _x4 _x3 t _x10 h0 _x13
  have h3 : ¬ p false 0 6 := fun t => c256 h t _x4 _x13 _x12 _x8 _x11
  have h4 : ¬ p false 0 5 := fun t => c136 h t _x4 _x13 _x12 _x8 _x10
  have h5 : ¬ p false 4 5 := fun t => c116 h _x4 _x3 _x12 h0 _x10 t
  exact c1868 h h4 _x14 h2 h5 h3 _x15 h1 _x20
theorem c16291 (_x13 : p false 2 4) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x15 : ¬ p false 2 6) (_x14 : ¬ p false 2 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 1 6 := Classical.byContradiction (fun t => c16268 h t _x29 _x15 _x14 _x25 _x1)
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c16236 h t _x29 _x15 _x14 _x25 _x1)
  have h3 : ¬ p true 1 2 := fun t => c16177 h t _x29 _x15 _x14 _x25 _x1
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h6 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h7 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h8 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h9 : ¬ p false 4 6 := fun t => c16281 h t _x13 _x27 h1 h2 h3 _x29 h5 _x14 _x25 _x1
  have h10 : p true 4 6 := Classical.byContradiction (fun t => c20 h h9 t)
  have h11 : ¬ p true 1 6 := fun t => c16283 h t h9 _x13 _x27 h1 h2 h3 _x29 _x15 h6 _x25 _x1
  have h12 : ¬ p true 0 3 := fun t => c16288 h t _x13 _x27 _x29 _x15 _x14 _x25 _x1
  have h13 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h12)
  have h14 : ¬ p false 3 5 := fun t => c126 h h7 h13 t h2 h0 _x13
  have h15 : ¬ p false 3 6 := fun t => c246 h h7 h13 t h1 h0 _x13
  have h16 : p true 3 5 := Classical.byContradiction (fun t => c17 h h14 t)
  have h17 : p true 3 6 := Classical.byContradiction (fun t => c18 h h15 t)
  have h18 : ¬ p false 2 3 := fun t => c16290 h t h13 h9 _x13 h1 h2 h4 _x15 _x14 h7
  have h19 : p true 2 3 := Classical.byContradiction (fun t => c12 h h18 t)
  have h20 : ¬ p true 1 5 := fun t => c291 h _x27 h8 t h16 h19 h5
  have h21 : ¬ p true 4 5 := fun t => c16289 h h19 t h17 h16 h12 h11 h10 _x27 h3 _x29 h5 h6 _x25 h8
  have h22 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h21)
  have h23 : ¬ p false 0 2 := fun t => c96 h h13 t _x13 h22 h2 h4
  have h24 : ¬ p false 0 5 := fun t => c106 h t h13 h4 h0 _x13 h22
  have h25 : p true 0 2 := Classical.byContradiction (fun t => c2 h h23 t)
  have h26 : p true 0 5 := Classical.byContradiction (fun t => c5 h h24 t)
  have h27 : p true 2 4 := Classical.byContradiction (fun t => c16278 h t h20 h25 h21 h11 h16 _x27 h3 _x29 h6 _x25)
  exact c643 h h26 h25 h27 h10 h17 h16
theorem c16292 (_x24 : p true 0 3) (_x20 : p false 4 6) (_x32 : p true 1 6) (_x13 : ¬ p false 2 4) (_x11 : p false 1 6) (_x10 : p false 1 5) (_x8 : p false 1 3) (_x15 : ¬ p false 2 6) (_x14 : ¬ p false 2 5) (_x4 : p false 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h5 : ¬ p true 3 5 := fun t => c301 h _x24 h4 _x32 h2 h3 t
  have h6 : ¬ p true 3 4 := fun t => c181 h _x24 h4 _x32 h2 h1 t
  have h7 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h5)
  have h8 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h6)
  have h9 : ¬ p false 0 5 := fun t => c606 h t _x4 _x20 _x11 _x8 h7
  have h10 : ¬ p false 0 3 := fun t => c572 h _x4 t h7 _x10 _x11 _x20
  have h11 : ¬ p false 0 6 := fun t => c598 h t _x4 h8 h7 _x10 _x11
  have h12 : p true 0 5 := Classical.byContradiction (fun t => c5 h h9 t)
  have h13 : p false 2 3 := Classical.byContradiction (fun t => c922 h _x1 h10 h9 h11 t _x13 _x14 _x15)
  have h14 : ¬ p true 4 5 := fun t => c419 h h12 h4 _x32 h2 h1 t
  have h15 : ¬ p false 4 5 := fun t => c746 h _x11 h0 h13 h7 t _x20
  exact c19 h h15 h14
theorem c16293 (_x20 : p false 4 6) (_x32 : p true 1 6) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x15 : ¬ p false 2 6) (_x14 : ¬ p false 2 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 2 4 := fun t => c16291 h t _x27 _x29 _x15 _x14 _x25 _x1
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c13 h h1 t)
  have h3 : p false 1 6 := Classical.byContradiction (fun t => c16268 h t _x29 _x15 _x14 _x25 _x1)
  have h4 : p false 1 5 := Classical.byContradiction (fun t => c16236 h t _x29 _x15 _x14 _x25 _x1)
  have h5 : ¬ p true 1 2 := fun t => c16177 h t _x29 _x15 _x14 _x25 _x1
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h7 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h8 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h9 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h10 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h11 : ¬ p true 0 3 := fun t => c16292 h t _x20 _x32 h1 h3 h4 h6 _x15 _x14 h9 _x1
  have h12 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h11)
  have h13 : ¬ p false 3 5 := fun t => c572 h h9 h12 t h4 h3 _x20
  have h14 : ¬ p false 2 3 := fun t => c236 h h9 h12 t h0 h3 _x20
  have h15 : ¬ p false 5 6 := fun t => c556 h h9 h12 h6 h4 t _x20
  have h16 : p true 3 5 := Classical.byContradiction (fun t => c17 h h13 t)
  have h17 : p true 2 3 := Classical.byContradiction (fun t => c12 h h14 t)
  have h18 : p true 5 6 := Classical.byContradiction (fun t => c21 h h15 t)
  have h19 : ¬ p false 0 2 := fun t => c16261 h t _x20 _x27 h2 h16 _x32 h4 h5 _x29 h7 h8 _x25 h10
  have h20 : ¬ p true 0 2 := fun t => c309 h t h10 _x32 h18 h16 h17
  exact c2 h h19 h20
theorem c16294 (_x32 : p true 1 6) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x15 : ¬ p false 2 6) (_x14 : ¬ p false 2 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 2 4 := fun t => c16291 h t _x27 _x29 _x15 _x14 _x25 _x1
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c13 h h1 t)
  have h3 : p false 1 6 := Classical.byContradiction (fun t => c16268 h t _x29 _x15 _x14 _x25 _x1)
  have h4 : p false 1 5 := Classical.byContradiction (fun t => c16236 h t _x29 _x15 _x14 _x25 _x1)
  have h5 : ¬ p true 1 2 := fun t => c16177 h t _x29 _x15 _x14 _x25 _x1
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h7 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h8 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h9 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h10 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h11 : ¬ p true 1 5 := fun t => c16242 h t _x27 h2 _x32 h4 _x29 h7 h8 _x25 h10
  have h12 : ¬ p false 4 6 := fun t => c16293 h t _x32 _x27 _x29 _x15 _x14 _x25 _x1
  have h13 : p true 4 6 := Classical.byContradiction (fun t => c20 h h12 t)
  have h14 : ¬ p true 0 5 := fun t => c423 h t h10 _x32 h13 h2 h8
  have h15 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h14)
  have h16 : ¬ p true 0 3 := fun t => c16248 h t h15 h13 h2 _x32 h4 h7 h9 h10
  have h17 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h16)
  have h18 : ¬ p true 4 5 := fun t => c16263 h t h14 h13 h11 _x27 h16 _x32 h5 _x29 h7 h8 _x25 h10
  have h19 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h18)
  have h20 : ¬ p false 2 3 := fun t => c116 h h9 h17 t h0 h4 h19
  have h21 : ¬ p false 5 6 := fun t => c560 h h9 h17 h6 h3 t h19
  have h22 : ¬ p false 3 6 := fun t => c580 h h9 h17 t h3 h4 h19
  have h23 : ¬ p false 0 2 := fun t => c16264 h t h19 h14 h13 h11 _x27 h16 _x32 h4 h5 _x29 h7 _x25 h10
  have h24 : p true 3 6 := Classical.byContradiction (fun t => c18 h h22 t)
  have h25 : p false 0 6 := Classical.byContradiction (fun t => c1568 h h23 h20 h1 _x14 t h22 h12 h21)
  have h26 : p true 0 2 := Classical.byContradiction (fun t => c2 h h23 t)
  have h27 : ¬ p true 3 4 := fun t => c185 h h26 h10 _x32 h24 t h2
  have h28 : ¬ p false 3 4 := fun t => c566 h h25 h17 t h19 h4 h3
  exact c16 h h28 h27
theorem c16295 (_x40 : p true 4 5) (_x24 : p true 0 3) (_x20 : p false 4 6) (_x32 : ¬ p true 1 6) (_x13 : ¬ p false 2 4) (_x27 : p true 0 6) (_x11 : p false 1 6) (_x10 : p false 1 5) (_x28 : ¬ p true 1 2) (_x8 : p false 1 3) (_x15 : ¬ p false 2 6) (_x14 : ¬ p false 2 5) (_x4 : p false 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h5 : ¬ p true 1 4 := fun t => c399 h _x27 h4 t _x40 h3 h2
  have h6 : ¬ p true 3 4 := fun t => c687 h _x27 _x24 t _x40 h3 h2
  have h7 : ¬ p true 3 5 := fun t => c695 h _x27 _x24 t _x40 h1 h2
  have h8 : ¬ p true 1 5 := fun t => c411 h _x27 h4 t _x40 h1 h2
  have h9 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h6)
  have h10 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h7)
  have h11 : ¬ p false 0 6 := fun t => c598 h t _x4 h9 h10 _x10 _x11
  have h12 : ¬ p false 0 5 := fun t => c606 h t _x4 _x20 _x11 _x8 h10
  have h13 : ¬ p false 0 3 := fun t => c572 h _x4 t h10 _x10 _x11 _x20
  have h14 : p true 0 5 := Classical.byContradiction (fun t => c5 h h12 t)
  have h15 : p false 2 3 := Classical.byContradiction (fun t => c922 h _x1 h13 h12 h11 t _x13 _x14 _x15)
  have h16 : ¬ p true 3 6 := fun t => c699 h h14 _x24 t h2 h1 _x40
  have h17 : ¬ p false 5 6 := fun t => c744 h _x10 h0 h15 h9 _x20 t
  have h18 : p true 2 3 := Classical.byContradiction (fun t => c1237 h _x28 h5 h8 _x32 t h6 h7 h16)
  have h19 : p true 5 6 := Classical.byContradiction (fun t => c21 h h17 t)
  exact c671 h _x27 _x24 h18 h1 _x40 h19
theorem c16296 (_x17 : p false 3 5) (_x19 : p false 4 5) (_x20 : p false 4 6) (_x13 : ¬ p false 2 4) (_x11 : p false 1 6) (_x10 : p false 1 5) (_x8 : p false 1 3) (_x15 : ¬ p false 2 6) (_x14 : ¬ p false 2 5) (_x4 : p false 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 0 5 := fun t => c606 h t _x4 _x20 _x11 _x8 _x17
  have h2 : ¬ p false 0 3 := fun t => c572 h _x4 t _x17 _x10 _x11 _x20
  have h3 : ¬ p false 0 6 := fun t => c604 h t _x4 _x19 _x17 _x8 _x11
  have h4 : ¬ p false 2 3 := fun t => c746 h _x11 h0 t _x17 _x19 _x20
  exact c922 h _x1 h2 h1 h3 h4 _x13 _x14 _x15
theorem c16297 (_x12 : p false 2 3) (_x41 : ¬ p true 4 6) (_x17 : ¬ p false 3 5) (_x40 : ¬ p true 4 5) (_x20 : p false 4 6) (_x32 : ¬ p true 1 6) (_x13 : ¬ p false 2 4) (_x27 : p true 0 6) (_x11 : p false 1 6) (_x10 : p false 1 5) (_x28 : ¬ p true 1 2) (_x29 : ¬ p true 1 3) (_x15 : ¬ p false 2 6) (_x14 : ¬ p false 2 5) (_x25 : ¬ p true 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h6 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h7 : ¬ p false 0 2 := fun t => c204 h h6 t _x12 h4 _x11 _x20
  have h8 : ¬ p false 0 3 := fun t => c236 h h6 t _x12 h0 _x11 _x20
  have h9 : ¬ p false 3 6 := fun t => c750 h _x10 h0 _x12 t _x20 h2
  have h10 : p true 0 2 := Classical.byContradiction (fun t => c2 h h7 t)
  have h11 : p true 3 6 := Classical.byContradiction (fun t => c18 h h9 t)
  have h12 : p false 3 4 := Classical.byContradiction (fun t => c1418 h h7 _x13 _x14 _x15 h8 t _x17 h9)
  have h13 : ¬ p true 1 5 := fun t => c293 h h10 _x22 t h1 h11 h5
  have h14 : ¬ p false 0 5 := fun t => c140 h t h6 h12 _x12 h0 _x10
  have h15 : p true 3 4 := Classical.byContradiction (fun t => c1288 h _x28 _x29 h13 _x32 _x25 t _x40 _x41)
  have h16 : p true 0 5 := Classical.byContradiction (fun t => c5 h h14 t)
  exact c737 h _x27 h16 h1 h15 h3 h5
theorem c16298 (_x24 : p true 0 3) (_x20 : p false 4 6) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x15 : ¬ p false 2 6) (_x14 : ¬ p false 2 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 1 6 := fun t => c16294 h t _x27 _x29 _x15 _x14 _x25 _x1
  have h2 : ¬ p false 2 4 := fun t => c16291 h t _x27 _x29 _x15 _x14 _x25 _x1
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c13 h h2 t)
  have h4 : p false 1 6 := Classical.byContradiction (fun t => c16268 h t _x29 _x15 _x14 _x25 _x1)
  have h5 : p false 1 5 := Classical.byContradiction (fun t => c16236 h t _x29 _x15 _x14 _x25 _x1)
  have h6 : ¬ p true 1 2 := fun t => c16177 h t _x29 _x15 _x14 _x25 _x1
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h8 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h9 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h10 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h11 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h12 : ¬ p true 4 5 := fun t => c16295 h t _x24 _x20 h1 h2 _x27 h4 h5 h6 h7 _x15 _x14 h10 _x1
  have h13 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h12)
  have h14 : ¬ p false 3 5 := fun t => c16296 h t h13 _x20 h2 h4 h5 h7 _x15 _x14 h10 _x1
  have h15 : p true 3 5 := Classical.byContradiction (fun t => c17 h h14 t)
  have h16 : ¬ p true 4 6 := fun t => c691 h _x27 _x24 h15 h9 h3 t
  have h17 : ¬ p false 2 3 := fun t => c16297 h t h16 h14 h12 _x20 h1 h2 _x27 h4 h5 h6 _x29 _x15 _x14 _x25 h11
  have h18 : p true 2 3 := Classical.byContradiction (fun t => c12 h h17 t)
  have h19 : ¬ p true 1 5 := fun t => c291 h _x27 h11 t h15 h18 h8
  have h20 : p true 3 4 := Classical.byContradiction (fun t => c1288 h h6 _x29 h19 h1 _x25 t h12 h16)
  have h21 : ¬ p true 0 5 := fun t => c737 h _x27 t h15 h20 h3 h8
  have h22 : ¬ p true 5 6 := fun t => c683 h _x27 _x24 h20 h3 h9 t
  have h23 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h21)
  have h24 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h22)
  have h25 : ¬ p false 3 6 := fun t => c608 h h23 h10 _x20 t h7 h5
  have h26 : ¬ p false 0 2 := fun t => c438 h h23 t h0 h4 _x20 h13
  have h27 : ¬ p false 3 4 := fun t => c596 h h23 h10 t h7 h4 h24
  exact c5967 h h25 _x14 h10 h2 _x15 h26 h13 h24 h4 h27 h14
theorem c16299 (_x2 : p false 0 2) (_x40 : p true 4 5) (_x42 : p true 5 6) (_x38 : p true 3 5) (_x3 : p false 0 3) (_x20 : p false 4 6) (_x34 : p true 2 4) (_x11 : p false 1 6) (_x8 : p false 1 3) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x4 : p false 0 4) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 2 3 := fun t => c236 h _x4 _x3 t h0 _x11 _x20
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c12 h h1 t)
  have h3 : ¬ p false 3 6 := fun t => c192 h _x4 _x2 h0 _x8 t _x20
  have h4 : ¬ p false 3 4 := fun t => c200 h _x3 _x2 h0 _x11 _x20 t
  have h5 : p true 3 6 := Classical.byContradiction (fun t => c18 h h3 t)
  have h6 : p true 3 4 := Classical.byContradiction (fun t => c16 h h4 t)
  exact c2973 h _x34 _x42 h2 _x35 _x36 _x40 h5 _x38 h6
theorem c16300 (_x40 : p true 4 5) (_x3 : p false 0 3) (_x20 : p false 4 6) (_x13 : ¬ p false 2 4) (_x27 : p true 0 6) (_x11 : p false 1 6) (_x10 : p false 1 5) (_x8 : p false 1 3) (_x15 : ¬ p false 2 6) (_x35 : p true 2 5) (_x4 : p false 0 4) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 5 6 := fun t => c556 h _x4 _x3 _x8 _x10 t _x20
  have h2 : p true 5 6 := Classical.byContradiction (fun t => c21 h h1 t)
  have h3 : ¬ p false 2 3 := fun t => c236 h _x4 _x3 t h0 _x11 _x20
  have h4 : p true 2 3 := Classical.byContradiction (fun t => c12 h h3 t)
  have h5 : ¬ p false 3 5 := fun t => c572 h _x4 _x3 t _x10 _x11 _x20
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h h5 t)
  have h7 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h8 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h9 : ¬ p false 0 2 := fun t => c16299 h t _x40 h2 h6 _x3 _x20 h7 _x11 _x8 h8 _x35 _x4
  have h10 : p true 0 2 := Classical.byContradiction (fun t => c2 h h9 t)
  have h11 : ¬ p true 3 4 := fun t => c623 h _x27 h10 h4 t _x40 h2
  have h12 : ¬ p true 3 6 := fun t => c639 h _x27 h10 h7 _x40 h6 t
  have h13 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h11)
  have h14 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h12)
  have h15 : ¬ p false 0 5 := fun t => c568 h t _x3 h13 _x20 _x11 _x10
  have h16 : ¬ p false 4 5 := fun t => c580 h _x4 _x3 h14 _x11 _x10 t
  exact c1518 h h9 h3 _x13 _x15 h15 h5 h16 h1
theorem c16301 (_x20 : p false 4 6) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x15 : ¬ p false 2 6) (_x14 : ¬ p false 2 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 1 6 := fun t => c16294 h t _x27 _x29 _x15 _x14 _x25 _x1
  have h2 : ¬ p false 2 4 := fun t => c16291 h t _x27 _x29 _x15 _x14 _x25 _x1
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c13 h h2 t)
  have h4 : p false 1 6 := Classical.byContradiction (fun t => c16268 h t _x29 _x15 _x14 _x25 _x1)
  have h5 : p false 1 5 := Classical.byContradiction (fun t => c16236 h t _x29 _x15 _x14 _x25 _x1)
  have h6 : ¬ p true 1 2 := fun t => c16177 h t _x29 _x15 _x14 _x25 _x1
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h8 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h9 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h10 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h11 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h12 : ¬ p true 0 3 := fun t => c16298 h t _x20 _x27 _x29 _x15 _x14 _x25 _x1
  have h13 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h12)
  have h14 : ¬ p false 3 5 := fun t => c572 h h10 h13 t h5 h4 _x20
  have h15 : ¬ p false 2 3 := fun t => c236 h h10 h13 t h0 h4 _x20
  have h16 : p true 3 5 := Classical.byContradiction (fun t => c17 h h14 t)
  have h17 : p true 2 3 := Classical.byContradiction (fun t => c12 h h15 t)
  have h18 : ¬ p true 1 5 := fun t => c291 h _x27 h11 t h16 h17 h8
  have h19 : ¬ p true 4 5 := fun t => c16300 h t h13 _x20 h2 _x27 h4 h5 h7 _x15 h9 h10
  have h20 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h19)
  have h21 : ¬ p false 0 5 := fun t => c558 h t h13 h7 h4 _x20 h20
  have h22 : ¬ p false 3 6 := fun t => c580 h h10 h13 t h4 h5 h20
  have h23 : p true 0 5 := Classical.byContradiction (fun t => c5 h h21 t)
  have h24 : p true 3 6 := Classical.byContradiction (fun t => c18 h h22 t)
  have h25 : ¬ p true 4 6 := fun t => c735 h _x27 h23 h16 h17 h3 t
  have h26 : ¬ p true 3 4 := fun t => c733 h _x27 h23 h9 h3 t h24
  exact c1288 h h6 _x29 h18 h1 _x25 h26 h19 h25
theorem c16302 (_x40 : p true 4 5) (_x17 : p false 3 5) (_x24 : p true 0 3) (_x41 : p true 4 6) (_x32 : ¬ p true 1 6) (_x27 : p true 0 6) (_x10 : p false 1 5) (_x28 : ¬ p true 1 2) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x4 : p false 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 1 4 := fun t => c399 h _x27 _x22 t _x40 _x35 _x36
  have h2 : ¬ p true 3 4 := fun t => c687 h _x27 _x24 t _x40 _x35 _x36
  have h3 : ¬ p true 2 3 := fun t => c675 h _x27 _x24 t _x35 _x40 _x41
  have h4 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h2)
  have h5 : ¬ p true 0 2 := fun t => c16284 h t h2 h3 h1 _x40 _x24 _x32 _x41 _x28 _x36 _x35 _x22
  have h6 : ¬ p false 0 2 := fun t => c78 h _x4 t h0 _x10 _x17 h4
  exact c2 h h6 h5
theorem c16303 (_x42 : p true 5 6) (_x33 : ¬ p true 2 3) (_x12 : p false 2 3) (_x24 : p true 0 3) (_x41 : p true 4 6) (_x32 : ¬ p true 1 6) (_x34 : p true 2 4) (_x27 : p true 0 6) (_x28 : ¬ p true 1 2) (_x35 : p true 2 5) (_x4 : p false 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 3 5 := fun t => c691 h _x27 _x24 t _x35 _x34 _x41
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h1)
  have h3 : ¬ p true 1 5 := fun t => c407 h _x27 _x22 t _x35 _x34 _x41
  have h4 : ¬ p true 1 4 := fun t => c395 h _x27 _x22 t _x34 _x35 _x42
  have h5 : ¬ p true 3 4 := fun t => c683 h _x27 _x24 t _x34 _x35 _x42
  have h6 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h4)
  have h7 : p true 3 6 := Classical.byContradiction (fun t => c1237 h _x28 h4 h3 _x32 _x33 h5 h1 t)
  have h8 : ¬ p false 0 5 := fun t => c130 h t _x4 h6 h0 _x12 h2
  have h9 : ¬ p true 0 5 := fun t => c703 h t _x24 h7 _x41 _x34 _x35
  exact c5 h h8 h9
theorem c16304 (_x42 : ¬ p true 5 6) (_x3 : ¬ p false 0 3) (_x12 : p false 2 3) (_x40 : ¬ p true 4 5) (_x38 : ¬ p true 3 5) (_x24 : p true 0 3) (_x41 : p true 4 6) (_x32 : ¬ p true 1 6) (_x34 : p true 2 4) (_x11 : p false 1 6) (_x10 : p false 1 5) (_x28 : ¬ p true 1 2) (_x29 : ¬ p true 1 3) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h4 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h5 : ¬ p false 3 6 := fun t => c13137 h _x12 _x11 h0 _x1 h4 h2 h1 _x3 _x10 t
  have h6 : p true 3 6 := Classical.byContradiction (fun t => c18 h h5 t)
  have h7 : ¬ p true 1 4 := fun t => c169 h _x24 h3 t _x34 _x36 h6
  have h8 : ¬ p true 0 5 := fun t => c703 h t _x24 h6 _x41 _x34 _x35
  exact c1338 h _x28 _x29 h7 _x32 h8 _x38 _x40 _x42
theorem c16305 (_x12 : p false 2 3) (_x24 : p true 0 3) (_x41 : p true 4 6) (_x32 : ¬ p true 1 6) (_x34 : p true 2 4) (_x27 : p true 0 6) (_x11 : p false 1 6) (_x10 : p false 1 5) (_x28 : ¬ p true 1 2) (_x29 : ¬ p true 1 3) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x4 : p false 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : ¬ p true 3 5 := fun t => c691 h _x27 _x24 t _x35 _x34 _x41
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h2)
  have h4 : ¬ p true 4 5 := fun t => c16302 h t h3 _x24 _x41 _x32 _x27 _x10 _x28 _x36 _x35 _x4 h1
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h4)
  have h6 : ¬ p false 0 3 := fun t => c116 h _x4 t _x12 h0 _x10 h5
  have h7 : p true 5 6 := Classical.byContradiction (fun t => c16304 h t h6 _x12 h4 h2 _x24 _x41 _x32 _x34 _x11 _x10 _x28 _x29 _x36 _x35 _x1)
  have h8 : ¬ p true 1 4 := fun t => c395 h _x27 h1 t _x34 _x35 h7
  have h9 : p true 2 3 := Classical.byContradiction (fun t => c16303 h h7 t _x12 _x24 _x41 _x32 _x34 _x27 _x28 _x35 _x4 h1)
  have h10 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h8)
  have h11 : ¬ p true 0 5 := fun t => c673 h t _x24 h9 _x34 _x41 h7
  have h12 : ¬ p false 0 5 := fun t => c130 h t _x4 h10 h0 _x12 h3
  exact c5 h h12 h11
theorem c16306 (_x3 : p false 0 3) (_x12 : ¬ p false 2 3) (_x6 : ¬ p false 0 6) (_x2 : ¬ p false 0 2) (_x19 : p false 4 5) (_x20 : ¬ p false 4 6) (_x13 : ¬ p false 2 4) (_x11 : p false 1 6) (_x10 : p false 1 5) (_x8 : p false 1 3) (_x14 : ¬ p false 2 5) (_x4 : p false 0 4) : False := by
  have h0 : ¬ p false 5 6 := fun t => c560 h _x4 _x3 _x8 _x11 t _x19
  have h1 : ¬ p false 3 6 := fun t => c580 h _x4 _x3 t _x11 _x10 _x19
  exact c1568 h _x2 _x12 _x13 _x14 _x6 h1 _x20 h0
theorem c16307 (_x24 : p true 0 3) (_x20 : ¬ p false 4 6) (_x32 : ¬ p true 1 6) (_x13 : ¬ p false 2 4) (_x27 : p true 0 6) (_x11 : p false 1 6) (_x10 : p false 1 5) (_x28 : ¬ p true 1 2) (_x29 : ¬ p true 1 3) (_x15 : ¬ p false 2 6) (_x14 : ¬ p false 2 5) (_x4 : p false 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h5 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h7 : ¬ p true 3 5 := fun t => c691 h _x27 _x24 t h5 h2 h1
  have h8 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h7)
  have h9 : ¬ p true 4 5 := fun t => c16302 h t h8 _x24 h1 _x32 _x27 _x10 _x28 h4 h5 _x4 h6
  have h10 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h9)
  have h11 : ¬ p false 0 2 := fun t => c72 h _x4 t h0 h3 h8 h10
  have h12 : ¬ p false 0 6 := fun t => c604 h t _x4 h10 h8 h3 _x11
  have h13 : ¬ p false 2 3 := fun t => c16305 h t _x24 h1 _x32 h2 _x27 _x11 _x10 _x28 _x29 h4 h5 _x4 _x1
  have h14 : p true 2 3 := Classical.byContradiction (fun t => c12 h h13 t)
  have h15 : ¬ p true 1 4 := fun t => c175 h _x24 h6 t h1 h4 h14
  have h16 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h15)
  have h17 : ¬ p false 0 3 := fun t => c16306 h t h13 h12 h11 h10 _x20 _x13 _x11 _x10 h3 _x14 _x4
  have h18 : p false 0 5 := Classical.byContradiction (fun t => c922 h _x1 h17 t h12 h13 _x13 _x14 _x15)
  have h19 : ¬ p false 3 6 := fun t => c592 h h18 _x4 h16 _x11 t h8
  have h20 : p true 3 6 := Classical.byContradiction (fun t => c18 h h19 t)
  have h21 : p false 5 6 := Classical.byContradiction (fun t => c1568 h h11 h13 _x13 _x14 h12 h19 _x20 t)
  have h22 : ¬ p true 0 5 := fun t => c703 h t _x24 h20 h1 h2 h5
  have h23 : ¬ p false 3 4 := fun t => c596 h h18 _x4 t h3 _x11 h21
  have h24 : p true 5 6 := Classical.byContradiction (fun t => c1338 h _x28 _x29 h15 _x32 h22 h7 h9 t)
  have h25 : p true 3 4 := Classical.byContradiction (fun t => c16 h h23 t)
  exact c683 h _x27 _x24 h25 h2 h5 h24
theorem c16308 (_x33 : ¬ p true 2 3) (_x26 : p true 0 5) (_x38 : ¬ p true 3 5) (_x30 : ¬ p true 1 4) (_x24 : ¬ p true 0 3) (_x31 : ¬ p true 1 5) (_x32 : ¬ p true 1 6) (_x34 : p true 2 4) (_x27 : p true 0 6) (_x28 : ¬ p true 1 2) (_x35 : p true 2 5) : False := by
  have h0 : p true 3 4 := Classical.byContradiction (fun t => c1241 h _x28 _x30 _x31 _x32 _x24 _x33 t _x38)
  have h1 : p true 3 6 := Classical.byContradiction (fun t => c1239 h _x28 _x30 _x31 _x32 _x24 _x33 _x38 t)
  exact c733 h _x27 _x26 _x35 _x34 h0 h1
theorem c16309 (_x12 : p false 2 3) (_x38 : ¬ p true 3 5) (_x42 : p true 5 6) (_x30 : ¬ p true 1 4) (_x40 : p true 4 5) (_x17 : p false 3 5) (_x24 : ¬ p true 0 3) (_x31 : ¬ p true 1 5) (_x41 : p true 4 6) (_x32 : ¬ p true 1 6) (_x34 : p true 2 4) (_x27 : p true 0 6) (_x10 : p false 1 5) (_x28 : ¬ p true 1 2) (_x35 : p true 2 5) (_x4 : p false 0 4) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h2 : ¬ p false 0 2 := fun t => c88 h _x4 t _x12 _x17 _x10 h1
  have h3 : ¬ p false 0 5 := fun t => c130 h t _x4 h1 h0 _x12 _x17
  have h4 : p true 0 2 := Classical.byContradiction (fun t => c2 h h2 t)
  have h5 : p true 0 5 := Classical.byContradiction (fun t => c5 h h3 t)
  have h6 : p true 2 3 := Classical.byContradiction (fun t => c16308 h t h5 _x38 _x30 _x24 _x31 _x32 _x34 _x27 _x28 _x35)
  have h7 : ¬ p true 3 4 := fun t => c623 h _x27 h4 h6 t _x40 _x42
  have h8 : ¬ p true 3 6 := fun t => c631 h h5 h4 h6 t _x41 _x40
  exact c1238 h _x28 _x30 _x31 _x32 _x24 h7 _x38 h8
theorem c16310 (_x39 : p true 3 6) (_x12 : ¬ p false 2 3) (_x21 : ¬ p false 5 6) (_x9 : p false 1 4) (_x40 : p true 4 5) (_x17 : p false 3 5) (_x20 : ¬ p false 4 6) (_x13 : ¬ p false 2 4) (_x27 : p true 0 6) (_x11 : p false 1 6) (_x10 : p false 1 5) (_x36 : p true 2 6) (_x14 : ¬ p false 2 5) (_x4 : p false 0 4) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h2 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h3 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h4 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h5 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h6 : ¬ p true 0 5 := fun t => c739 h _x27 t _x40 h4 h1 _x39
  have h7 : ¬ p true 3 4 := fun t => c3012 h _x39 t h1 h5 h2 h4 _x36 h3 _x40
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h6)
  have h9 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h7)
  have h10 : ¬ p false 3 6 := fun t => c592 h h8 _x4 _x9 _x11 t _x17
  have h11 : ¬ p false 0 6 := fun t => c598 h t _x4 h9 _x17 _x10 _x11
  have h12 : ¬ p false 0 2 := fun t => c78 h _x4 t h0 _x10 _x17 h9
  exact c1568 h h12 _x12 _x13 _x14 h11 h10 _x20 _x21
theorem c16311 (_x38 : ¬ p true 3 5) (_x30 : ¬ p true 1 4) (_x40 : p true 4 5) (_x17 : p false 3 5) (_x24 : ¬ p true 0 3) (_x31 : ¬ p true 1 5) (_x20 : ¬ p false 4 6) (_x32 : ¬ p true 1 6) (_x13 : ¬ p false 2 4) (_x27 : p true 0 6) (_x11 : p false 1 6) (_x10 : p false 1 5) (_x28 : ¬ p true 1 2) (_x29 : ¬ p true 1 3) (_x36 : p true 2 6) (_x14 : ¬ p false 2 5) (_x25 : ¬ p true 0 4) : False := by
  have h0 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h2 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h3 : ¬ p false 5 6 := fun t => c576 h h1 h0 _x17 t _x11 h2
  have h4 : p true 5 6 := Classical.byContradiction (fun t => c21 h h3 t)
  have h5 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h7 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h8 : ¬ p false 2 3 := fun t => c16309 h t _x38 h4 _x30 _x40 _x17 _x24 _x31 h5 _x32 h6 _x27 _x10 _x28 h7 h1
  have h9 : p true 2 3 := Classical.byContradiction (fun t => c12 h h8 t)
  have h10 : ¬ p true 3 6 := fun t => c16310 h t h8 h3 h2 _x40 _x17 _x20 _x13 _x27 _x11 _x10 _x36 _x14 h1
  have h11 : p true 3 4 := Classical.byContradiction (fun t => c1238 h _x28 _x30 _x31 _x32 _x24 t _x38 h10)
  have h12 : ¬ p true 0 2 := fun t => c623 h _x27 t h9 h11 _x40 h4
  exact c1988 h _x29 h12 _x30 _x31 _x25 _x24 h9 _x32 h7 h11 h5
theorem c16312 (_x23 : p true 0 2) (_x38 : p true 3 5) (_x30 : ¬ p true 1 4) (_x40 : p true 4 5) (_x24 : ¬ p true 0 3) (_x31 : ¬ p true 1 5) (_x41 : p true 4 6) (_x32 : ¬ p true 1 6) (_x34 : p true 2 4) (_x27 : p true 0 6) (_x28 : ¬ p true 1 2) (_x35 : p true 2 5) : False := by
  have h0 : ¬ p true 3 4 := fun t => c647 h _x27 _x23 _x35 _x38 t _x41
  have h1 : ¬ p true 3 6 := fun t => c639 h _x27 _x23 _x34 _x40 _x38 t
  have h2 : ¬ p true 2 3 := fun t => c627 h _x27 _x23 t _x38 _x40 _x41
  exact c1240 h _x28 _x30 _x31 _x32 _x24 h2 h0 h1
theorem c16313 (_x40 : p true 4 5) (_x17 : p false 3 5) (_x24 : ¬ p true 0 3) (_x20 : ¬ p false 4 6) (_x32 : ¬ p true 1 6) (_x13 : ¬ p false 2 4) (_x27 : p true 0 6) (_x11 : p false 1 6) (_x10 : p false 1 5) (_x28 : ¬ p true 1 2) (_x29 : ¬ p true 1 3) (_x36 : p true 2 6) (_x14 : ¬ p false 2 5) (_x25 : ¬ p true 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h4 : ¬ p true 1 5 := fun t => c407 h _x27 _x22 t h2 h1 h3
  have h5 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h6 : ¬ p true 1 4 := fun t => c399 h _x27 _x22 t _x40 h2 _x36
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c16311 h t h6 _x40 _x17 _x24 h4 _x20 _x32 _x13 _x27 _x11 _x10 _x28 _x29 _x36 _x14 _x25)
  have h8 : ¬ p true 0 2 := fun t => c16312 h t h7 h6 _x40 _x24 h4 h3 _x32 h1 _x27 _x28 h2
  have h9 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h8)
  have h10 : p true 0 5 := Classical.byContradiction (fun t => c908 h h8 _x24 _x25 t _x28 h6 h4 _x32)
  have h11 : ¬ p false 3 4 := fun t => c78 h h5 h9 h0 _x10 _x17 t
  have h12 : ¬ p true 3 4 := fun t => c737 h _x27 h10 h7 t h1 _x36
  exact c16 h h11 h12
theorem c16314 (_x17 : p false 3 5) (_x24 : ¬ p true 0 3) (_x20 : ¬ p false 4 6) (_x32 : ¬ p true 1 6) (_x13 : ¬ p false 2 4) (_x27 : p true 0 6) (_x11 : p false 1 6) (_x10 : p false 1 5) (_x28 : ¬ p true 1 2) (_x29 : ¬ p true 1 3) (_x36 : p true 2 6) (_x14 : ¬ p false 2 5) (_x25 : ¬ p true 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h4 : ¬ p true 4 5 := fun t => c16313 h t _x17 _x24 _x20 _x32 _x13 _x27 _x11 _x10 _x28 _x29 _x36 _x14 _x25 _x22
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h4)
  have h6 : ¬ p false 0 2 := fun t => c72 h h3 t h0 h2 _x17 h5
  have h7 : ¬ p false 0 6 := fun t => c604 h t h3 h5 _x17 h2 _x11
  have h8 : ¬ p false 2 3 := fun t => c116 h h3 h1 t h0 _x10 h5
  exact c16306 h h1 h8 h7 h6 h5 _x20 _x13 _x11 _x10 h2 _x14 h3
theorem c16315 (_x40 : p true 4 5) (_x17 : ¬ p false 3 5) (_x24 : ¬ p true 0 3) (_x20 : ¬ p false 4 6) (_x32 : ¬ p true 1 6) (_x34 : p true 2 4) (_x27 : p true 0 6) (_x11 : p false 1 6) (_x10 : p false 1 5) (_x28 : ¬ p true 1 2) (_x15 : ¬ p false 2 6) (_x14 : ¬ p false 2 5) (_x25 : ¬ p true 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h5 : ¬ p true 1 5 := fun t => c407 h _x27 _x22 t h3 _x34 h4
  have h6 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h7 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h8 : ¬ p true 1 4 := fun t => c399 h _x27 _x22 t _x40 h3 h6
  have h9 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h8)
  have h10 : ¬ p true 0 2 := fun t => c16312 h t h1 h8 _x40 _x24 h5 h4 _x32 _x34 _x27 _x28 h3
  have h11 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h10)
  have h12 : p true 0 5 := Classical.byContradiction (fun t => c908 h h10 _x24 _x25 t _x28 h8 h5 _x32)
  have h13 : ¬ p true 2 3 := fun t => c735 h _x27 h12 h1 t _x34 h4
  have h14 : ¬ p true 3 4 := fun t => c737 h _x27 h12 h1 t _x34 h6
  have h15 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h13)
  have h16 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h14)
  have h17 : ¬ p false 4 5 := fun t => c116 h h7 h2 h15 h0 _x10 t
  have h18 : ¬ p false 3 6 := fun t => c208 h h7 h11 h15 t _x11 h9
  have h19 : ¬ p false 0 6 := fun t => c206 h t h11 h15 h16 h9 _x11
  have h20 : ¬ p false 0 5 := fun t => c140 h t h7 h16 h15 h0 _x10
  exact c1868 h h20 _x14 _x17 h17 h19 _x15 h18 _x20
theorem c16316 (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x15 : ¬ p false 2 6) (_x14 : ¬ p false 2 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 1 6 := Classical.byContradiction (fun t => c16268 h t _x29 _x15 _x14 _x25 _x1)
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c16236 h t _x29 _x15 _x14 _x25 _x1)
  have h3 : ¬ p true 1 2 := fun t => c16177 h t _x29 _x15 _x14 _x25 _x1
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h6 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h7 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h8 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h9 : ¬ p false 2 4 := fun t => c16291 h t _x27 _x29 _x15 _x14 _x25 _x1
  have h10 : p true 2 4 := Classical.byContradiction (fun t => c13 h h9 t)
  have h11 : ¬ p true 1 6 := fun t => c16294 h t _x27 _x29 _x15 _x14 _x25 _x1
  have h12 : ¬ p false 4 6 := fun t => c16301 h t _x27 _x29 _x15 _x14 _x25 _x1
  have h13 : p true 4 6 := Classical.byContradiction (fun t => c20 h h12 t)
  have h14 : ¬ p true 0 3 := fun t => c16307 h t h12 h11 h9 _x27 h1 h2 h3 _x29 _x15 _x14 h7 _x1
  have h15 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h14)
  have h16 : ¬ p false 3 5 := fun t => c16314 h t h14 h12 h11 h9 _x27 h1 h2 h3 _x29 h5 _x14 _x25 h8
  have h17 : p true 3 5 := Classical.byContradiction (fun t => c17 h h16 t)
  have h18 : ¬ p true 4 5 := fun t => c16315 h t h16 h14 h12 h11 h10 _x27 h1 h2 h3 _x15 _x14 _x25 h8
  have h19 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h18)
  have h20 : ¬ p false 2 3 := fun t => c116 h h7 h15 t h0 h2 h19
  have h21 : ¬ p false 5 6 := fun t => c560 h h7 h15 h4 h1 t h19
  have h22 : ¬ p false 3 6 := fun t => c580 h h7 h15 t h1 h2 h19
  have h23 : p true 2 3 := Classical.byContradiction (fun t => c12 h h20 t)
  have h24 : p true 5 6 := Classical.byContradiction (fun t => c21 h h21 t)
  have h25 : p true 3 6 := Classical.byContradiction (fun t => c18 h h22 t)
  have h26 : ¬ p true 0 5 := fun t => c735 h _x27 t h17 h23 h10 h13
  have h27 : ¬ p true 3 4 := fun t => c2988 h h24 h10 h23 h13 h5 h25 h17 t h6
  have h28 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h26)
  have h29 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h27)
  have h30 : ¬ p false 0 2 := fun t => c70 h h28 t h0 h4 h29 h19
  have h31 : ¬ p false 0 6 := fun t => c620 h t h28 h19 h29 h4 h1
  exact c16306 h h15 h20 h31 h30 h19 h12 h9 h1 h2 h4 _x14 h7
theorem c16317 (_x17 : p false 3 5) (_x5 : ¬ p false 0 5) (_x3 : ¬ p false 0 3) (_x21 : ¬ p false 5 6) (_x18 : ¬ p false 3 6) (_x12 : ¬ p false 2 3) (_x6 : p false 0 6) (_x11 : p false 1 6) (_x10 : p false 1 5) (_x8 : p false 1 3) (_x14 : ¬ p false 2 5) (_x4 : p false 0 4) : False := by
  have h0 : ¬ p false 4 5 := fun t => c604 h _x6 _x4 t _x17 _x8 _x11
  have h1 : ¬ p false 3 4 := fun t => c598 h _x6 _x4 t _x17 _x10 _x11
  exact c1668 h _x3 _x12 h1 _x18 _x5 _x14 h0 _x21
theorem c16318 (_x2 : p false 0 2) (_x5 : ¬ p false 0 5) (_x3 : ¬ p false 0 3) (_x21 : ¬ p false 5 6) (_x18 : ¬ p false 3 6) (_x12 : ¬ p false 2 3) (_x20 : p false 4 6) (_x6 : p false 0 6) (_x10 : p false 1 5) (_x8 : p false 1 3) (_x14 : ¬ p false 2 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 4 5 := fun t => c434 h _x6 _x2 h0 _x10 t _x20
  have h2 : ¬ p false 3 4 := fun t => c190 h _x6 _x2 h0 _x8 t _x20
  exact c1668 h _x3 _x12 h2 _x18 _x5 _x14 h1 _x21
theorem c16319 (_x40 : p true 4 5) (_x23 : p true 0 2) (_x32 : ¬ p true 1 6) (_x31 : ¬ p true 1 5) (_x26 : p true 0 5) (_x42 : p true 5 6) (_x39 : p true 3 6) (_x33 : p true 2 3) (_x24 : p true 0 3) (_x28 : ¬ p true 1 2) (_x29 : ¬ p true 1 3) (_x36 : p true 2 6) (_x25 : ¬ p true 0 4) : False := by
  have h0 : ¬ p true 4 6 := fun t => c679 h _x26 _x24 _x33 _x36 t _x40
  have h1 : ¬ p true 2 4 := fun t => c699 h _x26 _x24 _x39 _x36 t _x40
  have h2 : ¬ p true 3 4 := fun t => c669 h _x24 _x23 _x36 _x42 _x40 t
  exact c1290 h _x28 _x29 _x31 _x32 _x25 h1 h2 h0
theorem c16320 (_x13 : p false 2 4) (_x24 : p true 0 3) (_x20 : p false 4 6) (_x6 : p false 0 6) (_x11 : p false 1 6) (_x10 : p false 1 5) (_x28 : ¬ p true 1 2) (_x29 : ¬ p true 1 3) (_x36 : p true 2 6) (_x14 : ¬ p false 2 5) (_x25 : ¬ p true 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h4 : ¬ p false 2 3 := fun t => c256 h _x6 h3 _x13 t h1 _x11
  have h5 : ¬ p false 3 6 := fun t => c254 h _x6 h3 _x13 h0 h1 t
  have h6 : ¬ p false 5 6 := fun t => c474 h _x6 h3 _x13 h0 _x10 t
  have h7 : ¬ p false 0 3 := fun t => c226 h _x6 t h1 h0 _x13 _x20
  have h8 : ¬ p false 0 5 := fun t => c490 h _x6 t _x10 h0 _x13 _x20
  have h9 : p true 2 3 := Classical.byContradiction (fun t => c12 h h4 t)
  have h10 : p true 3 6 := Classical.byContradiction (fun t => c18 h h5 t)
  have h11 : p true 5 6 := Classical.byContradiction (fun t => c21 h h6 t)
  have h12 : p true 0 5 := Classical.byContradiction (fun t => c5 h h8 t)
  have h13 : ¬ p true 1 5 := fun t => c289 h _x24 _x22 t h2 _x36 h10
  have h14 : ¬ p true 1 6 := fun t => c307 h _x24 _x22 t h11 h2 h9
  have h15 : ¬ p false 0 2 := fun t => c16318 h t h8 h7 h6 h5 h4 _x20 _x6 _x10 h1 _x14
  have h16 : p true 0 2 := Classical.byContradiction (fun t => c2 h h15 t)
  have h17 : ¬ p true 4 5 := fun t => c16319 h t h16 h14 h13 h12 h11 h10 h9 _x24 _x28 _x29 _x36 _x25
  have h18 : p true 2 4 := Classical.byContradiction (fun t => c16270 h t h17 h14 h13 _x24 h12 _x28 _x29 _x36 h2 _x25)
  have h19 : ¬ p true 3 4 := fun t => c685 h h12 _x24 t h18 _x36 h11
  have h20 : ¬ p true 4 6 := fun t => c703 h h12 _x24 h10 t h18 h2
  exact c1288 h _x28 _x29 h13 h14 _x25 h19 h17 h20
theorem c16321 (_x17 : p false 3 5) (_x21 : p false 5 6) (_x16 : ¬ p false 3 4) (_x3 : ¬ p false 0 3) (_x2 : ¬ p false 0 2) (_x13 : ¬ p false 2 4) (_x20 : p false 4 6) (_x6 : p false 0 6) (_x11 : p false 1 6) (_x10 : p false 1 5) (_x8 : p false 1 3) (_x15 : ¬ p false 2 6) (_x14 : ¬ p false 2 5) (_x4 : p false 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : ¬ p false 0 5 := fun t => c606 h t _x4 _x20 _x11 _x8 _x17
  have h1 : ¬ p false 4 5 := fun t => c16296 h _x17 t _x20 _x13 _x11 _x10 _x8 _x15 _x14 _x4 _x1
  have h2 : ¬ p false 1 4 := fun t => c586 h _x6 _x4 t _x8 _x17 _x21
  exact c1036 h _x1 _x2 _x3 h0 h2 _x13 _x16 h1
theorem c16322 (_x12 : p false 2 3) (_x40 : p true 4 5) (_x13 : ¬ p false 2 4) (_x24 : p true 0 3) (_x20 : p false 4 6) (_x6 : p false 0 6) (_x11 : p false 1 6) (_x10 : p false 1 5) (_x8 : p false 1 3) (_x15 : ¬ p false 2 6) (_x14 : ¬ p false 2 5) (_x4 : p false 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h5 : ¬ p false 0 2 := fun t => c204 h _x4 t _x12 _x8 _x11 _x20
  have h6 : ¬ p false 0 3 := fun t => c236 h _x4 t _x12 h0 _x11 _x20
  have h7 : ¬ p false 3 4 := fun t => c260 h _x6 _x4 t _x12 h0 _x11
  have h8 : p true 0 2 := Classical.byContradiction (fun t => c2 h h5 t)
  have h9 : p true 3 4 := Classical.byContradiction (fun t => c16 h h7 t)
  have h10 : ¬ p true 5 6 := fun t => c669 h _x24 h8 h2 t _x40 h9
  have h11 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h10)
  have h12 : ¬ p false 3 5 := fun t => c16321 h t h11 h7 h6 h5 _x13 _x20 _x6 _x11 _x10 _x8 _x15 _x14 _x4 _x1
  have h13 : p true 3 5 := Classical.byContradiction (fun t => c17 h h12 t)
  have h14 : p false 3 6 := Classical.byContradiction (fun t => c1418 h h5 _x13 _x14 _x15 h6 h7 h12 t)
  have h15 : ¬ p true 1 4 := fun t => c49 h _x24 h4 t h1 h3 h13
  have h16 : ¬ p false 1 4 := fun t => c250 h _x6 _x4 t h0 _x12 h14
  exact c9 h h16 h15
theorem c16323 (_x17 : p false 3 5) (_x9 : p false 1 4) (_x12 : ¬ p false 2 3) (_x20 : p false 4 6) (_x6 : p false 0 6) (_x11 : p false 1 6) (_x10 : p false 1 5) (_x8 : p false 1 3) (_x14 : ¬ p false 2 5) (_x4 : p false 0 4) : False := by
  have h0 : ¬ p false 0 5 := fun t => c606 h t _x4 _x20 _x11 _x8 _x17
  have h1 : ¬ p false 0 3 := fun t => c572 h _x4 t _x17 _x10 _x11 _x20
  have h2 : ¬ p false 5 6 := fun t => c586 h _x6 _x4 _x9 _x8 _x17 t
  have h3 : ¬ p false 3 6 := fun t => c590 h _x6 _x4 _x9 _x10 _x17 t
  exact c16317 h _x17 h0 h1 h2 h3 _x12 _x6 _x11 _x10 _x8 _x14 _x4
theorem c16324 (_x3 : p false 0 3) (_x17 : ¬ p false 3 5) (_x12 : ¬ p false 2 3) (_x40 : p true 4 5) (_x13 : ¬ p false 2 4) (_x24 : p true 0 3) (_x20 : p false 4 6) (_x6 : p false 0 6) (_x11 : p false 1 6) (_x10 : p false 1 5) (_x8 : p false 1 3) (_x15 : ¬ p false 2 6) (_x35 : p true 2 5) (_x4 : p false 0 4) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h3 : ¬ p false 5 6 := fun t => c556 h _x4 _x3 _x8 _x10 t _x20
  have h4 : ¬ p false 4 5 := fun t => c554 h _x6 _x3 _x8 _x10 t _x20
  have h5 : p true 5 6 := Classical.byContradiction (fun t => c21 h h3 t)
  have h6 : ¬ p false 0 2 := fun t => c16299 h t _x40 h5 h0 _x3 _x20 h1 _x11 _x8 h2 _x35 _x4
  have h7 : p true 0 2 := Classical.byContradiction (fun t => c2 h h6 t)
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c1518 h h6 _x12 _x13 _x15 t _x17 h4 h3)
  have h9 : ¬ p true 3 6 := fun t => c641 h _x24 h7 h1 _x40 h5 t
  have h10 : ¬ p false 3 6 := fun t => c608 h h8 _x4 _x20 t _x8 _x10
  exact c18 h h10 h9
theorem c16325 (_x2 : p false 0 2) (_x38 : p true 3 5) (_x33 : p true 2 3) (_x40 : p true 4 5) (_x34 : p true 2 4) (_x20 : p false 4 6) (_x6 : p false 0 6) (_x10 : p false 1 5) (_x8 : p false 1 3) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x4 : p false 0 4) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 3 6 := fun t => c192 h _x4 _x2 h0 _x8 t _x20
  have h2 : ¬ p false 5 6 := fun t => c436 h _x4 _x2 h0 _x10 t _x20
  have h3 : ¬ p false 3 4 := fun t => c190 h _x6 _x2 h0 _x8 t _x20
  have h4 : p true 3 6 := Classical.byContradiction (fun t => c18 h h1 t)
  have h5 : p true 5 6 := Classical.byContradiction (fun t => c21 h h2 t)
  have h6 : p true 3 4 := Classical.byContradiction (fun t => c16 h h3 t)
  exact c2973 h _x34 h5 _x33 _x35 _x36 _x40 h4 _x38 h6
theorem c16326 (_x18 : p false 3 6) (_x2 : ¬ p false 0 2) (_x17 : ¬ p false 3 5) (_x30 : ¬ p true 1 4) (_x12 : ¬ p false 2 3) (_x31 : ¬ p true 1 5) (_x40 : p true 4 5) (_x13 : ¬ p false 2 4) (_x24 : p true 0 3) (_x20 : p false 4 6) (_x27 : ¬ p true 0 6) (_x10 : p false 1 5) (_x28 : ¬ p true 1 2) (_x29 : ¬ p true 1 3) (_x15 : ¬ p false 2 6) (_x4 : p false 0 4) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h3 : ¬ p true 4 6 := fun t => c665 h _x24 h2 h0 t _x40 h1
  have h4 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h7 : ¬ p false 0 5 := fun t => c608 h t _x4 _x20 _x18 h6 _x10
  have h8 : ¬ p false 4 5 := fun t => c602 h h5 _x4 t _x10 h6 _x18
  have h9 : p true 0 5 := Classical.byContradiction (fun t => c5 h h7 t)
  have h10 : p false 5 6 := Classical.byContradiction (fun t => c1518 h _x2 _x12 _x13 _x15 h7 _x17 h8 t)
  have h11 : ¬ p true 3 6 := fun t => c699 h h9 _x24 t h0 h4 _x40
  have h12 : ¬ p false 3 4 := fun t => c594 h h5 _x4 t h6 _x10 h10
  have h13 : p true 5 6 := Classical.byContradiction (fun t => c1388 h _x28 _x29 _x30 _x31 _x27 h11 h3 t)
  have h14 : p true 3 4 := Classical.byContradiction (fun t => c16 h h12 t)
  exact c669 h _x24 h2 h0 h13 _x40 h14
theorem c16327 (_x40 : p true 4 5) (_x13 : ¬ p false 2 4) (_x24 : p true 0 3) (_x20 : p false 4 6) (_x27 : ¬ p true 0 6) (_x11 : p false 1 6) (_x10 : p false 1 5) (_x28 : ¬ p true 1 2) (_x29 : ¬ p true 1 3) (_x15 : ¬ p false 2 6) (_x14 : ¬ p false 2 5) (_x4 : p false 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h5 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h7 : ¬ p true 1 5 := fun t => c16224 h _x24 h1 _x40 h2 _x11 t h5 _x4 h6
  have h8 : ¬ p false 2 3 := fun t => c16322 h t _x40 _x13 _x24 _x20 h2 _x11 _x10 h3 _x15 _x14 _x4 _x1
  have h9 : p true 2 3 := Classical.byContradiction (fun t => c12 h h8 t)
  have h10 : ¬ p true 1 4 := fun t => c55 h _x24 h6 t _x40 h5 h9
  have h11 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h10)
  have h12 : ¬ p false 3 5 := fun t => c16323 h t h11 h8 _x20 h2 _x11 _x10 h3 _x14 _x4
  have h13 : p true 3 5 := Classical.byContradiction (fun t => c17 h h12 t)
  have h14 : ¬ p false 0 3 := fun t => c16324 h t h12 h8 _x40 _x13 _x24 _x20 h2 _x11 _x10 h3 _x15 h5 _x4
  have h15 : ¬ p false 0 2 := fun t => c16325 h t h13 h9 _x40 h1 _x20 h2 _x10 h3 h4 h5 _x4
  have h16 : ¬ p false 3 6 := fun t => c16326 h t h15 h12 h10 h8 h7 _x40 _x13 _x24 _x20 _x27 _x10 _x28 _x29 _x15 _x4
  have h17 : p true 3 6 := Classical.byContradiction (fun t => c18 h h16 t)
  have h18 : p false 3 4 := Classical.byContradiction (fun t => c1418 h h15 _x13 _x14 _x15 h14 t h12 h16)
  have h19 : ¬ p true 0 5 := fun t => c699 h t _x24 h17 h4 h1 _x40
  have h20 : ¬ p false 0 5 := fun t => c11357 h _x20 h14 h18 _x10 h16 h0 h15 _x15 h11 h12 _x13 h2 t
  exact c5 h h20 h19
theorem c16328 (_x24 : p true 0 3) (_x20 : p false 4 6) (_x29 : ¬ p true 1 3) (_x15 : ¬ p false 2 6) (_x14 : ¬ p false 2 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 0 6 := fun t => c16316 h t _x29 _x15 _x14 _x25 _x1
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h1)
  have h3 : p false 1 6 := Classical.byContradiction (fun t => c16268 h t _x29 _x15 _x14 _x25 _x1)
  have h4 : p false 1 5 := Classical.byContradiction (fun t => c16236 h t _x29 _x15 _x14 _x25 _x1)
  have h5 : ¬ p true 1 2 := fun t => c16177 h t _x29 _x15 _x14 _x25 _x1
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h7 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h8 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h9 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h10 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h11 : ¬ p false 2 4 := fun t => c16320 h t _x24 _x20 h2 h3 h4 h5 _x29 h7 _x14 _x25 h10
  have h12 : p true 2 4 := Classical.byContradiction (fun t => c13 h h11 t)
  have h13 : ¬ p true 1 6 := fun t => c16292 h _x24 _x20 t h11 h3 h4 h6 _x15 _x14 h9 _x1
  have h14 : ¬ p true 4 5 := fun t => c16327 h t h11 _x24 _x20 h1 h3 h4 h5 _x29 _x15 _x14 h9 _x1
  have h15 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h14)
  have h16 : ¬ p false 3 5 := fun t => c16296 h t h15 _x20 h11 h3 h4 h6 _x15 _x14 h9 _x1
  have h17 : ¬ p false 0 3 := fun t => c554 h h2 t h6 h4 h15 _x20
  have h18 : ¬ p false 0 2 := fun t => c434 h h2 t h0 h4 h15 _x20
  have h19 : ¬ p false 3 6 := fun t => c602 h h2 h9 h15 h4 h6 t
  have h20 : p true 3 5 := Classical.byContradiction (fun t => c17 h h16 t)
  have h21 : p true 0 2 := Classical.byContradiction (fun t => c2 h h18 t)
  have h22 : p true 3 6 := Classical.byContradiction (fun t => c18 h h19 t)
  have h23 : p false 3 4 := Classical.byContradiction (fun t => c1418 h h18 h11 _x14 _x15 h17 t h16 h19)
  have h24 : ¬ p true 1 5 := fun t => c293 h h21 h10 t h20 h22 h7
  have h25 : ¬ p false 0 5 := fun t => c620 h h2 t h15 h23 h6 h3
  have h26 : ¬ p false 5 6 := fun t => c594 h h2 h9 h23 h6 h4 t
  have h27 : p true 0 5 := Classical.byContradiction (fun t => c5 h h25 t)
  have h28 : p true 5 6 := Classical.byContradiction (fun t => c21 h h26 t)
  have h29 : ¬ p true 4 6 := fun t => c703 h h27 _x24 h22 t h12 h8
  have h30 : ¬ p true 3 4 := fun t => c637 h h27 h21 h12 t h22 h28
  exact c1288 h h5 _x29 h24 h13 _x25 h30 h14 h29
theorem c16329 (_x20 : p false 4 6) (_x29 : ¬ p true 1 3) (_x15 : ¬ p false 2 6) (_x14 : ¬ p false 2 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 0 6 := fun t => c16316 h t _x29 _x15 _x14 _x25 _x1
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h1)
  have h3 : p false 1 6 := Classical.byContradiction (fun t => c16268 h t _x29 _x15 _x14 _x25 _x1)
  have h4 : p false 1 5 := Classical.byContradiction (fun t => c16236 h t _x29 _x15 _x14 _x25 _x1)
  have h5 : ¬ p true 1 2 := fun t => c16177 h t _x29 _x15 _x14 _x25 _x1
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h7 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h8 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h9 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h10 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h11 : ¬ p true 0 3 := fun t => c16328 h t _x20 _x29 _x15 _x14 _x25 _x1
  have h12 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h11)
  have h13 : ¬ p false 3 5 := fun t => c572 h h9 h12 t h4 h3 _x20
  have h14 : ¬ p false 2 4 := fun t => c226 h h2 h12 h6 h0 t _x20
  have h15 : ¬ p false 2 3 := fun t => c236 h h9 h12 t h0 h3 _x20
  have h16 : ¬ p false 5 6 := fun t => c556 h h9 h12 h6 h4 t _x20
  have h17 : ¬ p false 4 5 := fun t => c554 h h2 h12 h6 h4 t _x20
  have h18 : p true 3 5 := Classical.byContradiction (fun t => c17 h h13 t)
  have h19 : p true 2 4 := Classical.byContradiction (fun t => c13 h h14 t)
  have h20 : p true 2 3 := Classical.byContradiction (fun t => c12 h h15 t)
  have h21 : p true 5 6 := Classical.byContradiction (fun t => c21 h h16 t)
  have h22 : p true 4 5 := Classical.byContradiction (fun t => c19 h h17 t)
  have h23 : ¬ p false 0 2 := fun t => c16325 h t h18 h20 h22 h19 _x20 h2 h4 h6 h7 h8 h9
  have h24 : p true 0 2 := Classical.byContradiction (fun t => c2 h h23 t)
  have h25 : p false 0 5 := Classical.byContradiction (fun t => c1518 h h23 h15 h14 _x15 t h13 h17 h16)
  have h26 : ¬ p true 1 6 := fun t => c429 h h24 h10 t h21 h22 h19
  have h27 : ¬ p true 1 4 := fun t => c57 h h24 h10 t h22 h18 h20
  have h28 : ¬ p false 3 6 := fun t => c608 h h25 h9 _x20 t h6 h4
  have h29 : ¬ p false 3 4 := fun t => c568 h h25 h12 t _x20 h3 h4
  have h30 : p true 0 5 := Classical.byContradiction (fun t => c890 h h11 _x25 t h1 h5 _x29 h27 h26)
  have h31 : p true 3 6 := Classical.byContradiction (fun t => c18 h h28 t)
  have h32 : p true 3 4 := Classical.byContradiction (fun t => c16 h h29 t)
  exact c659 h h30 h24 h7 h31 h32 h22
theorem c16330 (_x40 : p true 4 5) (_x31 : ¬ p true 1 5) (_x30 : ¬ p true 1 4) (_x42 : p true 5 6) (_x39 : p true 3 6) (_x33 : p true 2 3) (_x32 : ¬ p true 1 6) (_x24 : p true 0 3) (_x41 : p true 4 6) (_x27 : ¬ p true 0 6) (_x28 : ¬ p true 1 2) (_x36 : p true 2 6) (_x35 : p true 2 5) : False := by
  have h0 : ¬ p true 0 2 := fun t => c653 h _x24 t _x35 _x40 _x41 _x39
  have h1 : ¬ p true 0 5 := fun t => c679 h t _x24 _x33 _x36 _x41 _x40
  exact c10500 h _x31 h0 _x28 _x30 _x32 _x40 _x42 _x36 _x33 _x27 h1
theorem c16331 (_x13 : p false 2 4) (_x24 : p true 0 3) (_x20 : ¬ p false 4 6) (_x27 : ¬ p true 0 6) (_x11 : p false 1 6) (_x10 : p false 1 5) (_x28 : ¬ p true 1 2) (_x29 : ¬ p true 1 3) (_x15 : ¬ p false 2 6) (_x35 : p true 2 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h5 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h7 : ¬ p false 2 3 := fun t => c256 h h2 h5 _x13 t h3 _x11
  have h8 : ¬ p false 3 6 := fun t => c254 h h2 h5 _x13 h0 h3 t
  have h9 : ¬ p false 5 6 := fun t => c474 h h2 h5 _x13 h0 _x10 t
  have h10 : ¬ p true 1 6 := fun t => c16282 h _x24 t _x20 _x13 _x11 _x10 h3 _x15 _x35 h5 _x1
  have h11 : p true 2 3 := Classical.byContradiction (fun t => c12 h h7 t)
  have h12 : p true 3 6 := Classical.byContradiction (fun t => c18 h h8 t)
  have h13 : p true 5 6 := Classical.byContradiction (fun t => c21 h h9 t)
  have h14 : ¬ p true 1 4 := fun t => c175 h _x24 h6 t h1 h4 h11
  have h15 : ¬ p true 1 5 := fun t => c289 h _x24 h6 t _x35 h4 h12
  have h16 : ¬ p true 4 5 := fun t => c16330 h t h15 h14 h13 h12 h11 h10 _x24 h1 _x27 _x28 h4 _x35
  have h17 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h16)
  have h18 : ¬ p false 0 5 := fun t => c500 h h2 t h17 _x13 h0 _x11
  have h19 : p true 0 5 := Classical.byContradiction (fun t => c5 h h18 t)
  have h20 : ¬ p true 2 4 := fun t => c703 h h19 _x24 h12 h1 t _x35
  exact c16270 h h20 h16 h10 h15 _x24 h19 _x28 _x29 h4 _x35 _x25
theorem c16332 (_x12 : p false 2 3) (_x40 : p true 4 5) (_x34 : p true 2 4) (_x24 : p true 0 3) (_x41 : p true 4 6) (_x27 : ¬ p true 0 6) (_x11 : p false 1 6) (_x10 : p false 1 5) (_x28 : ¬ p true 1 2) (_x29 : ¬ p true 1 3) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x25 : ¬ p true 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h3 : ¬ p true 1 5 := fun t => c16224 h _x24 _x34 _x40 h2 _x11 t _x35 h1 _x22
  have h4 : ¬ p false 3 4 := fun t => c260 h h2 h1 t _x12 h0 _x11
  have h5 : p true 3 4 := Classical.byContradiction (fun t => c16 h h4 t)
  have h6 : ¬ p true 1 6 := fun t => c181 h _x24 _x22 t _x36 _x34 h5
  have h7 : ¬ p true 0 5 := fun t => c689 h t _x24 h5 _x41 _x36 _x35
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h7)
  have h9 : p true 0 2 := Classical.byContradiction (fun t => c894 h t _x25 h7 _x27 _x28 _x29 h3 h6)
  have h10 : ¬ p false 3 6 := fun t => c370 h h2 h8 _x10 h0 _x12 t
  have h11 : ¬ p true 3 6 := fun t => c653 h _x24 h9 _x35 _x40 _x41 t
  exact c18 h h10 h11
theorem c16333 (_x40 : p true 4 5) (_x34 : p true 2 4) (_x24 : p true 0 3) (_x41 : p true 4 6) (_x27 : ¬ p true 0 6) (_x11 : p false 1 6) (_x10 : p false 1 5) (_x28 : ¬ p true 1 2) (_x29 : ¬ p true 1 3) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x25 : ¬ p true 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h2 : ¬ p true 1 5 := fun t => c16224 h _x24 _x34 _x40 h0 _x11 t _x35 h1 _x22
  have h3 : ¬ p false 2 3 := fun t => c16332 h t _x40 _x34 _x24 _x41 _x27 _x11 _x10 _x28 _x29 _x36 _x35 _x25 _x22
  have h4 : p true 2 3 := Classical.byContradiction (fun t => c12 h h3 t)
  have h5 : ¬ p true 1 6 := fun t => c187 h _x24 _x22 t _x41 _x34 h4
  have h6 : ¬ p true 1 4 := fun t => c175 h _x24 _x22 t _x41 _x36 h4
  have h7 : ¬ p true 0 5 := fun t => c679 h t _x24 h4 _x36 _x41 _x40
  have h8 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h6)
  have h9 : p true 0 2 := Classical.byContradiction (fun t => c894 h t _x25 h7 _x27 _x28 _x29 h2 h5)
  have h10 : ¬ p true 3 5 := fun t => c665 h _x24 h9 _x36 _x41 _x40 t
  have h11 : ¬ p true 3 6 := fun t => c653 h _x24 h9 _x35 _x40 _x41 t
  have h12 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h10)
  have h13 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h11)
  exact c590 h h0 h1 h8 _x10 h12 h13
theorem c16334 (_x24 : p true 0 3) (_x29 : ¬ p true 1 3) (_x15 : ¬ p false 2 6) (_x14 : ¬ p false 2 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 4 6 := fun t => c16329 h t _x29 _x15 _x14 _x25 _x1
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c20 h h1 t)
  have h3 : ¬ p true 0 6 := fun t => c16316 h t _x29 _x15 _x14 _x25 _x1
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h3)
  have h5 : p false 1 6 := Classical.byContradiction (fun t => c16268 h t _x29 _x15 _x14 _x25 _x1)
  have h6 : p false 1 5 := Classical.byContradiction (fun t => c16236 h t _x29 _x15 _x14 _x25 _x1)
  have h7 : ¬ p true 1 2 := fun t => c16177 h t _x29 _x15 _x14 _x25 _x1
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h9 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h10 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h11 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h12 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h13 : ¬ p false 2 4 := fun t => c16331 h t _x24 h1 h3 h5 h6 h7 _x29 _x15 h10 _x25 _x1
  have h14 : p true 2 4 := Classical.byContradiction (fun t => c13 h h13 t)
  have h15 : ¬ p true 4 5 := fun t => c16333 h t h14 _x24 h2 h3 h5 h6 h7 _x29 h9 h10 _x25 h12
  have h16 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h15)
  have h17 : ¬ p false 3 5 := fun t => c604 h h4 h11 h16 t h8 h5
  have h18 : ¬ p false 3 6 := fun t => c602 h h4 h11 h16 h6 h8 t
  have h19 : p true 3 5 := Classical.byContradiction (fun t => c17 h h17 t)
  have h20 : p true 3 6 := Classical.byContradiction (fun t => c18 h h18 t)
  have h21 : ¬ p true 1 6 := fun t => c301 h _x24 h12 t h9 h10 h19
  have h22 : ¬ p true 1 4 := fun t => c49 h _x24 h12 t h14 h10 h19
  have h23 : ¬ p true 1 5 := fun t => c289 h _x24 h12 t h10 h9 h20
  have h24 : ¬ p true 0 5 := fun t => c703 h t _x24 h20 h2 h14 h10
  have h25 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h22)
  have h26 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h24)
  have h27 : p true 0 2 := Classical.byContradiction (fun t => c894 h t _x25 h24 h3 h7 _x29 h23 h21)
  have h28 : ¬ p false 3 4 := fun t => c620 h h4 h26 h16 t h8 h5
  have h29 : ¬ p true 5 6 := fun t => c645 h _x24 h27 h14 h2 t h19
  have h30 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h29)
  have h31 : ¬ p false 0 2 := fun t => c440 h h11 t h0 h5 h30 h16
  have h32 : ¬ p false 0 3 := fun t => c13387 h h31 h13 t h17 h11 h4 _x14 h16 h6 h30 h5
  exact c2661 h _x15 h25 h30 h28 _x14 h18 h17 h4 h16 h13 h32
theorem c16335 (_x13 : p false 2 4) (_x3 : p false 0 3) (_x41 : p true 4 6) (_x6 : p false 0 6) (_x11 : p false 1 6) (_x10 : p false 1 5) (_x8 : p false 1 3) (_x36 : p true 2 6) (_x4 : p false 0 4) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 3 6 := fun t => c254 h _x6 _x4 _x13 h0 _x8 t
  have h2 : ¬ p false 5 6 := fun t => c474 h _x6 _x4 _x13 h0 _x10 t
  have h3 : ¬ p false 3 4 := fun t => c244 h _x6 _x3 t _x13 h0 _x11
  have h4 : ¬ p false 3 5 := fun t => c126 h _x4 _x3 t _x10 h0 _x13
  have h5 : p true 3 6 := Classical.byContradiction (fun t => c18 h h1 t)
  have h6 : p true 5 6 := Classical.byContradiction (fun t => c21 h h2 t)
  have h7 : p true 3 4 := Classical.byContradiction (fun t => c16 h h3 t)
  have h8 : p true 3 5 := Classical.byContradiction (fun t => c17 h h4 t)
  have h9 : ¬ p true 4 5 := fun t => c2332 h h7 h8 h6 _x41 t h5
  have h10 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h9)
  have h11 : ¬ p false 0 5 := fun t => c500 h _x6 t h10 _x13 h0 _x11
  have h12 : ¬ p false 0 2 := fun t => c446 h _x6 t _x13 h10 _x10 _x11
  have h13 : p true 0 5 := Classical.byContradiction (fun t => c5 h h11 t)
  have h14 : p true 0 2 := Classical.byContradiction (fun t => c2 h h12 t)
  exact c663 h h13 h14 _x36 _x41 h7 h8
theorem c16336 (_x12 : p false 2 3) (_x18 : p false 3 6) (_x41 : p true 4 6) (_x6 : p false 0 6) (_x10 : p false 1 5) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x4 : p false 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 1 4 := fun t => c250 h _x6 _x4 t h0 _x12 _x18
  have h2 : ¬ p false 0 5 := fun t => c370 h _x6 t _x10 h0 _x12 _x18
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c9 h h1 t)
  have h4 : p true 0 5 := Classical.byContradiction (fun t => c5 h h2 t)
  exact c403 h h4 _x22 h3 _x41 _x36 _x35
theorem c16337 (_x17 : p false 3 5) (_x12 : ¬ p false 2 3) (_x19 : ¬ p false 4 5) (_x18 : p false 3 6) (_x20 : ¬ p false 4 6) (_x6 : p false 0 6) (_x11 : p false 1 6) (_x10 : p false 1 5) (_x15 : ¬ p false 2 6) (_x14 : ¬ p false 2 5) (_x4 : p false 0 4) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 3 4 := fun t => c598 h _x6 _x4 t _x17 _x10 _x11
  have h2 : ¬ p false 1 4 := fun t => c590 h _x6 _x4 t _x10 _x17 _x18
  have h3 : ¬ p false 0 2 := fun t => c314 h _x6 t h0 _x10 _x17 _x18
  exact c1467 h h3 _x12 _x14 _x15 h2 h1 _x19 _x20
theorem c16338 (_x5 : ¬ p false 0 5) (_x17 : ¬ p false 3 5) (_x18 : p false 3 6) (_x24 : ¬ p true 0 3) (_x41 : p true 4 6) (_x27 : ¬ p true 0 6) (_x11 : p false 1 6) (_x10 : p false 1 5) (_x28 : ¬ p true 1 2) (_x29 : ¬ p true 1 3) (_x15 : ¬ p false 2 6) (_x35 : p true 2 5) (_x25 : ¬ p true 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h5 : ¬ p false 2 3 := fun t => c16336 h t _x18 _x41 h4 _x10 h3 _x35 h2 _x22
  have h6 : p true 2 3 := Classical.byContradiction (fun t => c12 h h5 t)
  have h7 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h8 : ¬ p false 4 5 := fun t => c580 h h2 h7 _x18 _x11 _x10 t
  have h9 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h10 : ¬ p false 2 4 := fun t => c16335 h t h7 _x41 h4 _x11 _x10 h9 h3 h2
  have h11 : p true 2 4 := Classical.byContradiction (fun t => c13 h h10 t)
  have h12 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h13 : ¬ p true 1 6 := fun t => c423 h h12 _x22 t _x41 h11 _x35
  have h14 : ¬ p true 1 4 := fun t => c47 h h12 _x22 t h11 h6 h1
  have h15 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h14)
  have h16 : p true 0 2 := Classical.byContradiction (fun t => c905 h t _x24 _x25 _x27 _x28 _x29 h14 h13)
  have h17 : ¬ p false 5 6 := fun t => c584 h h2 h7 _x18 t _x10 h15
  have h18 : ¬ p true 3 4 := fun t => c663 h h12 h16 h3 _x41 t h1
  have h19 : p false 0 2 := Classical.byContradiction (fun t => c1518 h t h5 h10 _x15 _x5 _x17 h8 h17)
  have h20 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h18)
  exact c198 h h2 h19 h0 _x11 _x18 h20
theorem c16339 (_x18 : p false 3 6) (_x40 : p true 4 5) (_x24 : ¬ p true 0 3) (_x20 : ¬ p false 4 6) (_x27 : ¬ p true 0 6) (_x11 : p false 1 6) (_x10 : p false 1 5) (_x28 : ¬ p true 1 2) (_x29 : ¬ p true 1 3) (_x15 : ¬ p false 2 6) (_x14 : ¬ p false 2 5) (_x25 : ¬ p true 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h5 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h6 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h7 : ¬ p false 2 4 := fun t => c16335 h t h6 h5 h4 _x11 _x10 h3 h2 h1
  have h8 : p true 2 4 := Classical.byContradiction (fun t => c13 h h7 t)
  have h9 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h10 : ¬ p false 4 5 := fun t => c580 h h1 h6 _x18 _x11 _x10 t
  have h11 : ¬ p false 2 3 := fun t => c16336 h t _x18 h5 h4 _x10 h2 h9 h1 _x22
  have h12 : p true 2 3 := Classical.byContradiction (fun t => c12 h h11 t)
  have h13 : ¬ p false 3 5 := fun t => c16337 h t h11 h10 _x18 _x20 h4 _x11 _x10 _x15 _x14 h1
  have h14 : p true 3 5 := Classical.byContradiction (fun t => c17 h h13 t)
  have h15 : p false 0 5 := Classical.byContradiction (fun t => c16338 h t h13 _x18 _x24 h5 _x27 _x11 _x10 _x28 _x29 _x15 h9 _x25 _x22)
  have h16 : ¬ p false 3 4 := fun t => c600 h h15 h1 t _x18 _x11 _x10
  have h17 : p true 3 4 := Classical.byContradiction (fun t => c16 h h16 t)
  have h18 : ¬ p true 5 6 := fun t => c3002 h t h5 h12 h2 _x40 h8 h14 h17 h9
  have h19 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h18)
  have h20 : ¬ p false 0 2 := fun t => c312 h h15 t h0 h3 _x18 h19
  have h21 : ¬ p false 1 4 := fun t => c584 h h1 h6 _x18 h19 _x10 t
  exact c1467 h h20 h11 _x14 _x15 h21 h16 h10 _x20
theorem c16340 (_x12 : p false 2 3) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x3 : p false 0 3) (_x41 : p true 4 6) (_x6 : p false 0 6) (_x11 : p false 1 6) (_x10 : p false 1 5) (_x36 : p true 2 6) (_x4 : p false 0 4) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 3 4 := fun t => c260 h _x6 _x4 t _x12 h0 _x11
  have h2 : ¬ p false 5 6 := fun t => c354 h _x6 _x3 _x12 h0 _x10 t
  have h3 : p true 3 4 := Classical.byContradiction (fun t => c16 h h1 t)
  have h4 : p true 5 6 := Classical.byContradiction (fun t => c21 h h2 t)
  have h5 : ¬ p true 3 5 := fun t => c2332 h h3 t h4 _x41 _x40 _x39
  have h6 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h5)
  have h7 : ¬ p false 0 2 := fun t => c326 h _x6 t _x12 h6 _x10 _x11
  have h8 : ¬ p false 0 5 := fun t => c380 h _x6 t h6 _x12 h0 _x11
  have h9 : p true 0 2 := Classical.byContradiction (fun t => c2 h h7 t)
  have h10 : p true 0 5 := Classical.byContradiction (fun t => c5 h h8 t)
  exact c659 h h10 h9 _x36 _x39 h3 _x40
theorem c16341 (_x17 : p false 3 5) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x3 : p false 0 3) (_x20 : ¬ p false 4 6) (_x6 : p false 0 6) (_x11 : p false 1 6) (_x10 : p false 1 5) (_x8 : p false 1 3) (_x15 : ¬ p false 2 6) (_x14 : ¬ p false 2 5) (_x4 : p false 0 4) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h3 : ¬ p false 2 3 := fun t => c16340 h t _x39 _x40 _x3 h2 _x6 _x11 _x10 h1 _x4
  have h4 : p true 2 3 := Classical.byContradiction (fun t => c12 h h3 t)
  have h5 : ¬ p false 2 4 := fun t => c16335 h t _x3 h2 _x6 _x11 _x10 _x8 h1 _x4
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c13 h h5 t)
  have h7 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h8 : ¬ p false 4 5 := fun t => c604 h _x6 _x4 t _x17 _x8 _x11
  have h9 : ¬ p false 3 4 := fun t => c598 h _x6 _x4 t _x17 _x10 _x11
  have h10 : p true 3 4 := Classical.byContradiction (fun t => c16 h h9 t)
  have h11 : ¬ p true 5 6 := fun t => c3012 h _x39 h10 h4 h7 t h6 h1 h2 _x40
  have h12 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h11)
  have h13 : ¬ p false 0 2 := fun t => c310 h _x6 t h0 _x8 _x17 h12
  have h14 : ¬ p false 1 4 := fun t => c576 h _x4 _x3 _x17 h12 _x11 t
  exact c1467 h h13 h3 _x14 _x15 h14 h9 h8 _x20
theorem c16342 (_x26 : p true 0 5) (_x38 : p true 3 5) (_x33 : p true 2 3) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x34 : p true 2 4) (_x24 : ¬ p true 0 3) (_x41 : p true 4 6) (_x27 : ¬ p true 0 6) (_x29 : ¬ p true 1 3) (_x35 : p true 2 5) (_x25 : ¬ p true 0 4) (_x22 : p true 0 1) : False := by
  have h0 : ¬ p true 1 6 := fun t => c423 h _x26 _x22 t _x41 _x34 _x35
  have h1 : ¬ p true 1 4 := fun t => c47 h _x26 _x22 t _x34 _x33 _x38
  have h2 : ¬ p true 0 2 := fun t => c631 h _x26 t _x33 _x39 _x41 _x40
  exact c3018 h _x25 h0 h2 _x27 h1 _x29 _x24 _x38 _x34 _x39 _x41
theorem c16343 (_x38 : p true 3 5) (_x33 : p true 2 3) (_x22 : p true 0 1) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x34 : p true 2 4) (_x24 : ¬ p true 0 3) (_x41 : p true 4 6) (_x27 : ¬ p true 0 6) (_x29 : ¬ p true 1 3) (_x35 : p true 2 5) (_x25 : ¬ p true 0 4) : False := by
  have h0 : ¬ p true 0 5 := fun t => c16342 h t _x38 _x33 _x39 _x40 _x34 _x24 _x41 _x27 _x29 _x35 _x25 _x22
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c3016 h _x29 h0 t _x27 _x25 _x38 _x34 _x39 _x41 _x40 _x35 _x33)
  have h2 : ¬ p true 1 6 := fun t => c425 h h1 _x22 t _x41 _x40 _x35
  have h3 : ¬ p true 1 4 := fun t => c57 h h1 _x22 t _x40 _x38 _x33
  exact c3021 h h2 _x25 h0 _x27 h3 _x29 _x24 _x39 _x41 _x40 _x33
theorem c16344 (_x40 : p true 4 5) (_x24 : ¬ p true 0 3) (_x20 : ¬ p false 4 6) (_x27 : ¬ p true 0 6) (_x11 : p false 1 6) (_x10 : p false 1 5) (_x28 : ¬ p true 1 2) (_x29 : ¬ p true 1 3) (_x15 : ¬ p false 2 6) (_x14 : ¬ p false 2 5) (_x25 : ¬ p true 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h5 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h6 : ¬ p false 2 4 := fun t => c16335 h t h5 h4 h3 _x11 _x10 h2 h1 h0
  have h7 : p true 2 4 := Classical.byContradiction (fun t => c13 h h6 t)
  have h8 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h9 : ¬ p false 3 6 := fun t => c16339 h t _x40 _x24 _x20 _x27 _x11 _x10 _x28 _x29 _x15 _x14 _x25 _x22
  have h10 : p true 3 6 := Classical.byContradiction (fun t => c18 h h9 t)
  have h11 : ¬ p false 2 3 := fun t => c16340 h t h10 _x40 h5 h4 h3 _x11 _x10 h1 h0
  have h12 : p true 2 3 := Classical.byContradiction (fun t => c12 h h11 t)
  have h13 : ¬ p false 3 5 := fun t => c16341 h t h10 _x40 h5 _x20 h3 _x11 _x10 h2 _x15 _x14 h0
  have h14 : p true 3 5 := Classical.byContradiction (fun t => c17 h h13 t)
  exact c16343 h h14 h12 _x22 h10 _x40 h7 _x24 h4 _x27 _x29 h8 _x25
theorem c16345 (_x29 : ¬ p true 1 3) (_x15 : ¬ p false 2 6) (_x14 : ¬ p false 2 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h6 : ¬ p true 1 2 := fun t => c16177 h t _x29 _x15 _x14 _x25 _x1
  have h7 : p false 1 5 := Classical.byContradiction (fun t => c16236 h t _x29 _x15 _x14 _x25 _x1)
  have h8 : p false 1 6 := Classical.byContradiction (fun t => c16268 h t _x29 _x15 _x14 _x25 _x1)
  have h9 : ¬ p true 0 6 := fun t => c16316 h t _x29 _x15 _x14 _x25 _x1
  have h10 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h9)
  have h11 : ¬ p false 4 6 := fun t => c16329 h t _x29 _x15 _x14 _x25 _x1
  have h12 : p true 4 6 := Classical.byContradiction (fun t => c20 h h11 t)
  have h13 : ¬ p true 0 3 := fun t => c16334 h t _x29 _x15 _x14 _x25 _x1
  have h14 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h13)
  have h15 : ¬ p false 2 4 := fun t => c16335 h t h14 h12 h10 h8 h7 h5 h1 h3
  have h16 : p true 2 4 := Classical.byContradiction (fun t => c13 h h15 t)
  have h17 : ¬ p true 4 5 := fun t => c16344 h t h13 h11 h9 h8 h7 h6 _x29 _x15 _x14 _x25 h4
  have h18 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h17)
  have h19 : ¬ p false 3 5 := fun t => c604 h h10 h3 h18 t h5 h8
  have h20 : ¬ p false 3 6 := fun t => c602 h h10 h3 h18 h7 h5 t
  have h21 : ¬ p false 2 3 := fun t => c116 h h3 h14 t h0 h7 h18
  have h22 : ¬ p false 5 6 := fun t => c560 h h3 h14 h5 h8 t h18
  have h23 : ¬ p false 3 4 := fun t => c566 h h10 h14 t h18 h7 h8
  have h24 : p true 3 5 := Classical.byContradiction (fun t => c17 h h19 t)
  have h25 : p true 3 6 := Classical.byContradiction (fun t => c18 h h20 t)
  have h26 : p true 2 3 := Classical.byContradiction (fun t => c12 h h21 t)
  have h27 : p true 5 6 := Classical.byContradiction (fun t => c21 h h22 t)
  have h28 : p true 3 4 := Classical.byContradiction (fun t => c16 h h23 t)
  exact c2988 h h27 h16 h26 h12 h1 h25 h24 h28 h2
theorem c16346 (_x40 : p true 4 5) (_x11 : ¬ p false 1 6) (_x17 : p false 3 5) (_x27 : p true 0 6) (_x10 : ¬ p false 1 5) (_x5 : p false 0 5) (_x15 : ¬ p false 2 6) (_x14 : ¬ p false 2 5) (_x4 : p false 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h6 : ¬ p true 1 4 := fun t => c399 h _x27 h5 t _x40 h4 h3
  have h7 : ¬ p true 2 4 := fun t => c411 h _x27 h5 h2 _x40 t h3
  have h8 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h6)
  have h9 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h7)
  have h10 : ¬ p false 0 2 := fun t => c16201 h h8 _x5 t _x40 _x17 h1 h2 h3 _x4
  have h11 : ¬ p false 2 3 := fun t => c130 h _x5 _x4 h8 h0 t _x17
  have h12 : ¬ p false 1 3 := fun t => c134 h _x5 _x4 h9 h0 t _x17
  exact c1174 h _x1 h12 _x10 _x11 h10 h11 _x14 _x15
theorem c16347 (_x18 : p false 3 6) (_x12 : p false 2 3) (_x11 : ¬ p false 1 6) (_x27 : p true 0 6) (_x20 : p false 4 6) (_x10 : ¬ p false 1 5) (_x29 : p true 1 3) (_x15 : ¬ p false 2 6) (_x14 : ¬ p false 2 5) (_x4 : p false 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h6 : ¬ p true 3 5 := fun t => c279 h _x27 h4 _x29 t h3 h5
  have h7 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h6)
  have h8 : ¬ p true 4 5 := fun t => c16346 h t _x11 h7 _x27 _x10 h2 _x15 _x14 _x4 _x1
  have h9 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h8)
  have h10 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h11 : ¬ p true 0 3 := fun t => c351 h _x27 t _x29 h10 h3 h5
  have h12 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h11)
  have h13 : ¬ p false 1 4 := fun t => c114 h h2 h12 _x12 h0 t h9
  have h14 : p true 1 4 := Classical.byContradiction (fun t => c9 h h13 t)
  have h15 : ¬ p false 0 2 := fun t => c630 h h2 t _x12 _x18 _x20 h9
  have h16 : p true 0 2 := Classical.byContradiction (fun t => c2 h h15 t)
  have h17 : p false 2 4 := Classical.byContradiction (fun t => c1168 h _x1 h13 _x10 _x11 h15 t _x14 _x15)
  have h18 : ¬ p true 5 6 := fun t => c15682 h _x4 h8 h14 _x20 h6 t _x27 h16 h7 _x18 h10 _x29
  have h19 : ¬ p false 5 6 := fun t => c672 h h2 h12 _x12 h17 _x20 t
  exact c21 h h19 h18
theorem c16348 (_x12 : p false 2 3) (_x11 : ¬ p false 1 6) (_x27 : p true 0 6) (_x20 : p false 4 6) (_x10 : ¬ p false 1 5) (_x29 : p true 1 3) (_x15 : ¬ p false 2 6) (_x14 : ¬ p false 2 5) (_x4 : p false 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h6 : ¬ p true 3 5 := fun t => c279 h _x27 h4 _x29 t h3 h5
  have h7 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h6)
  have h8 : ¬ p true 4 5 := fun t => c16346 h t _x11 h7 _x27 _x10 h2 _x15 _x14 _x4 _x1
  have h9 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h8)
  have h10 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h11 : ¬ p true 0 3 := fun t => c351 h _x27 t _x29 h10 h3 h5
  have h12 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h11)
  have h13 : ¬ p false 1 4 := fun t => c114 h h2 h12 _x12 h0 t h9
  have h14 : ¬ p false 3 6 := fun t => c16347 h t _x12 _x11 _x27 _x20 _x10 _x29 _x15 _x14 _x4 _x1
  have h15 : p true 3 6 := Classical.byContradiction (fun t => c18 h h14 t)
  have h16 : ¬ p true 0 2 := fun t => c331 h _x27 t h3 h10 _x29 h15
  have h17 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h16)
  have h18 : ¬ p false 1 3 := fun t => c72 h _x4 h17 h0 t h7 h9
  have h19 : ¬ p false 5 6 := fun t => c628 h _x4 h17 _x12 h7 t _x20
  have h20 : p false 0 6 := Classical.byContradiction (fun t => c1370 h _x1 h18 h13 _x10 t _x15 h14 h19)
  exact c626 h h20 h17 _x12 h7 h9 _x20
theorem c16349 (_x13 : p false 2 4) (_x18 : p false 3 6) (_x12 : ¬ p false 2 3) (_x19 : p false 4 5) (_x3 : p false 0 3) (_x17 : p false 3 5) (_x20 : p false 4 6) (_x10 : ¬ p false 1 5) (_x5 : p false 0 5) (_x15 : ¬ p false 2 6) (_x4 : p false 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 0 2 := fun t => c642 h _x5 t _x13 _x20 _x18 _x17
  have h2 : ¬ p false 1 3 := fun t => c134 h _x5 _x4 _x13 h0 t _x17
  exact c15622 h _x13 h2 _x3 _x15 _x18 h1 _x19 _x20 _x12 _x1 _x10 _x5
theorem c16350 (_x11 : ¬ p false 1 6) (_x27 : p true 0 6) (_x20 : p false 4 6) (_x10 : ¬ p false 1 5) (_x29 : p true 1 3) (_x15 : ¬ p false 2 6) (_x14 : ¬ p false 2 5) (_x4 : p false 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h3 : ¬ p true 0 3 := fun t => c351 h _x27 t _x29 h2 h0 h1
  have h4 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h3)
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h6 : ¬ p true 3 5 := fun t => c279 h _x27 h5 _x29 t h0 h1
  have h7 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h6)
  have h8 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h8)
  have h10 : ¬ p true 4 5 := fun t => c16346 h t _x11 h7 _x27 _x10 h9 _x15 _x14 _x4 _x1
  have h11 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h10)
  have h12 : ¬ p false 2 3 := fun t => c16348 h t _x11 _x27 _x20 _x10 _x29 _x15 _x14 _x4 _x1
  have h13 : p true 2 3 := Classical.byContradiction (fun t => c12 h h12 t)
  have h14 : ¬ p true 5 6 := fun t => c275 h _x27 h5 _x29 h13 h0 t
  have h15 : ¬ p true 3 6 := fun t => c287 h _x27 h5 h2 h0 h13 t
  have h16 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h14)
  have h17 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h15)
  have h18 : ¬ p false 2 4 := fun t => c16349 h t h17 h12 h11 h4 h7 _x20 _x10 h9 _x15 _x4 _x1
  have h19 : p false 1 4 := Classical.byContradiction (fun t => c7448 h _x10 _x15 _x14 h4 _x1 h12 _x4 h11 h16 h18 t)
  have h20 : p false 1 3 := Classical.byContradiction (fun t => c1172 h _x1 t _x10 _x11 h12 h18 _x14 _x15)
  exact c552 h h9 h4 h20 h19 _x20 h16
theorem c16351 (_x27 : p true 0 6) (_x20 : p false 4 6) (_x10 : ¬ p false 1 5) (_x29 : p true 1 3) (_x15 : ¬ p false 2 6) (_x14 : ¬ p false 2 5) (_x4 : p false 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h5 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h7 : ¬ p true 3 5 := fun t => c279 h _x27 h6 _x29 t h5 h4
  have h8 : ¬ p true 0 3 := fun t => c351 h _x27 t _x29 h1 h5 h4
  have h9 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h7)
  have h10 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h8)
  have h11 : p false 1 6 := Classical.byContradiction (fun t => c16350 h t _x27 _x20 _x10 _x29 _x15 _x14 _x4 _x1)
  have h12 : ¬ p false 1 3 := fun t => c606 h h3 _x4 _x20 h11 t h9
  have h13 : ¬ p false 2 3 := fun t => c236 h _x4 h10 t h0 h11 _x20
  have h14 : p true 2 3 := Classical.byContradiction (fun t => c12 h h13 t)
  have h15 : ¬ p true 5 6 := fun t => c275 h _x27 h6 _x29 h14 h5 t
  have h16 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h15)
  have h17 : ¬ p false 0 2 := fun t => c320 h h10 t h0 h11 h16 h9
  have h18 : ¬ p false 1 4 := fun t => c576 h _x4 h10 h9 h16 h11 t
  have h19 : ¬ p false 2 4 := fun t => c476 h h3 _x4 t h0 h11 h16
  exact c1183 h _x1 h12 h18 _x10 h17 h19 _x14 _x15
theorem c16352 (_x20 : p false 4 6) (_x10 : ¬ p false 1 5) (_x29 : p true 1 3) (_x15 : ¬ p false 2 6) (_x14 : ¬ p false 2 5) (_x4 : p false 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h2 : ¬ p true 0 6 := fun t => c16351 h t _x20 _x10 _x29 _x15 _x14 _x4 _x1
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t h2 _x29)
  have h4 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t h2 _x29)
  have h5 : ¬ p false 3 6 := fun t => c11955 h _x20 _x15 t _x4 _x1 _x14 h2 _x29
  have h6 : ¬ p true 3 6 := fun t => c819 h h0 _x29 t h1 h4 h3
  exact c18 h h5 h6
theorem c16353 (_x12 : p false 2 3) (_x40 : ¬ p true 4 5) (_x27 : p true 0 6) (_x20 : ¬ p false 4 6) (_x10 : ¬ p false 1 5) (_x29 : p true 1 3) (_x15 : ¬ p false 2 6) (_x35 : p true 2 5) (_x4 : p false 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h6 : ¬ p true 3 5 := fun t => c279 h _x27 h4 _x29 t _x35 h5
  have h7 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h6)
  have h8 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h9 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h10 : ¬ p true 2 4 := fun t => c407 h _x27 h4 h9 _x35 t h8
  have h11 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h10)
  have h12 : ¬ p false 1 3 := fun t => c134 h h3 _x4 h11 h0 t h7
  have h13 : ¬ p true 0 3 := fun t => c351 h _x27 t _x29 h9 _x35 h5
  have h14 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h13)
  have h15 : ¬ p true 3 4 := fun t => c809 h h9 _x29 t h8 h5 _x35
  have h16 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h15)
  have h17 : ¬ p false 1 4 := fun t => c114 h h3 h14 _x12 h0 t h1
  have h18 : ¬ p false 0 6 := fun t => c10593 h _x40 h16 _x15 _x1 h17 h0 _x12 _x35 h10 t _x29
  have h19 : p false 5 6 := Classical.byContradiction (fun t => c1369 h _x1 h12 h17 _x10 h18 _x15 _x20 t)
  have h20 : p false 3 6 := Classical.byContradiction (fun t => c1371 h _x1 h12 h17 _x10 h18 _x15 t _x20)
  exact c708 h h3 _x4 h11 _x12 h20 h19
theorem c16354 (_x11 : ¬ p false 1 6) (_x27 : p true 0 6) (_x10 : ¬ p false 1 5) (_x29 : p true 1 3) (_x15 : ¬ p false 2 6) (_x14 : ¬ p false 2 5) (_x4 : p false 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h6 : ¬ p true 3 5 := fun t => c279 h _x27 h4 _x29 t h3 h5
  have h7 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h6)
  have h8 : ¬ p false 4 6 := fun t => c16352 h t _x10 _x29 _x15 _x14 _x4 _x1
  have h9 : p true 4 6 := Classical.byContradiction (fun t => c20 h h8 t)
  have h10 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h11 : ¬ p true 2 4 := fun t => c407 h _x27 h4 h10 h3 t h9
  have h12 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h11)
  have h13 : ¬ p false 1 3 := fun t => c134 h h2 _x4 h12 h0 t h7
  have h14 : ¬ p true 3 4 := fun t => c809 h h10 _x29 t h9 h5 h3
  have h15 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h14)
  have h16 : ¬ p true 4 5 := fun t => c16346 h t _x11 h7 _x27 _x10 h2 _x15 _x14 _x4 _x1
  have h17 : ¬ p false 2 3 := fun t => c16353 h t h16 _x27 h8 _x10 _x29 _x15 h3 _x4 _x1
  have h18 : p true 2 3 := Classical.byContradiction (fun t => c12 h h17 t)
  have h19 : p false 0 2 := Classical.byContradiction (fun t => c1174 h _x1 h13 _x10 _x11 t h17 _x14 _x15)
  have h20 : ¬ p true 5 6 := fun t => c275 h _x27 h4 _x29 h18 h3 t
  have h21 : ¬ p true 3 6 := fun t => c287 h _x27 h4 h10 h3 h18 t
  have h22 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h20)
  have h23 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h21)
  exact c636 h h2 h19 h12 h15 h23 h22
theorem c16355 (_x27 : p true 0 6) (_x10 : ¬ p false 1 5) (_x29 : p true 1 3) (_x15 : ¬ p false 2 6) (_x14 : ¬ p false 2 5) (_x4 : p false 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h4 : ¬ p false 4 6 := fun t => c16352 h t _x10 _x29 _x15 _x14 _x4 _x1
  have h5 : p true 4 6 := Classical.byContradiction (fun t => c20 h h4 t)
  have h6 : ¬ p true 3 4 := fun t => c809 h h1 _x29 t h5 h2 h3
  have h7 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h6)
  have h8 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h8)
  have h10 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h11 : ¬ p true 3 5 := fun t => c279 h _x27 h10 _x29 t h3 h2
  have h12 : ¬ p true 0 3 := fun t => c351 h _x27 t _x29 h1 h3 h2
  have h13 : ¬ p true 2 4 := fun t => c407 h _x27 h10 h1 h3 t h5
  have h14 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h11)
  have h15 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h12)
  have h16 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h13)
  have h17 : ¬ p false 1 3 := fun t => c134 h h9 _x4 h16 h0 t h14
  have h18 : p false 1 6 := Classical.byContradiction (fun t => c16354 h t _x27 _x10 _x29 _x15 _x14 _x4 _x1)
  have h19 : ¬ p false 0 6 := fun t => c244 h t h15 h7 h16 h0 h18
  have h20 : ¬ p false 3 6 := fun t => c246 h _x4 h15 t h18 h0 h16
  have h21 : p true 3 6 := Classical.byContradiction (fun t => c18 h h20 t)
  have h22 : p false 1 4 := Classical.byContradiction (fun t => c1371 h _x1 h17 t _x10 h19 _x15 h20 h4)
  have h23 : ¬ p true 0 2 := fun t => c331 h _x27 t h3 h1 _x29 h21
  have h24 : ¬ p false 0 2 := fun t => c74 h h9 t h0 h22 h7 h14
  exact c2 h h24 h23
theorem c16356 (_x10 : ¬ p false 1 5) (_x15 : ¬ p false 2 6) (_x14 : ¬ p false 2 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 1 3 := Classical.byContradiction (fun t => c16345 h t _x15 _x14 _x25 _x1)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t h1
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h5 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h6 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h8 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h9 : ¬ p false 4 6 := fun t => c16352 h t _x10 h1 _x15 _x14 h6 _x1
  have h10 : p true 4 6 := Classical.byContradiction (fun t => c20 h h9 t)
  have h11 : ¬ p true 3 4 := fun t => c809 h h8 h1 t h10 h4 h5
  have h12 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h11)
  have h13 : ¬ p true 0 6 := fun t => c16355 h t _x10 h1 _x15 _x14 h6 _x1
  have h14 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t h13 h1)
  have h15 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t h13 h1)
  have h16 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t h13 h1)
  have h17 : ¬ p true 0 2 := fun t => c413 h t h7 h8 h15 h10 h4
  have h18 : ¬ p true 2 3 := fun t => c799 h h8 h1 t h4 h10 h15
  have h19 : ¬ p true 3 6 := fun t => c819 h h8 h1 t h4 h16 h15
  have h20 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h17)
  have h21 : p true 3 5 := Classical.byContradiction (fun t => c3072 h h2 _x25 h17 h11 h18 h19 h8 t h4 h15 h16)
  have h22 : ¬ p false 1 4 := fun t => c74 h h3 h20 h0 t h12 h14
  have h23 : ¬ p true 1 4 := fun t => c813 h t h1 h21 h5 h4 h10
  exact c9 h h22 h23
theorem c16357 (_x40 : p true 4 5) (_x32 : p true 1 6) (_x27 : p true 0 6) (_x10 : p false 1 5) (_x29 : p true 1 3) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x25 : ¬ p true 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 3 5 := fun t => c279 h _x27 _x22 _x29 t _x35 _x36
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h1)
  have h3 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h5 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h6 : ¬ p true 1 4 := fun t => c399 h _x27 _x22 t _x40 _x35 _x36
  have h7 : ¬ p true 3 4 := fun t => c807 h _x32 _x29 t _x40 _x35 _x36
  have h8 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h6)
  have h9 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h7)
  have h10 : ¬ p false 2 3 := fun t => c130 h h4 h5 h8 h0 t h2
  have h11 : ¬ p false 0 2 := fun t => c74 h h4 t h0 h8 h9 h2
  have h12 : p true 2 3 := Classical.byContradiction (fun t => c12 h h10 t)
  have h13 : p true 0 2 := Classical.byContradiction (fun t => c2 h h11 t)
  have h14 : ¬ p true 5 6 := fun t => c275 h _x27 _x22 _x29 h12 _x35 t
  have h15 : ¬ p true 4 6 := fun t => c795 h _x32 _x29 h12 _x35 _x40 t
  have h16 : ¬ p true 3 6 := fun t => c15796 h h1 h6 h13 h7 h14 h15 _x25 t h12 _x22 _x27 _x29
  have h17 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h14)
  have h18 : p true 1 5 := Classical.byContradiction (fun t => c1799 h _x25 h6 h7 h15 h3 t h1 h14)
  have h19 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h16)
  have h20 : ¬ p false 2 4 := fun t => c756 h _x10 h0 t h9 h19 h17
  have h21 : ¬ p true 2 4 := fun t => c411 h _x27 _x22 h18 _x40 t _x36
  exact c13 h h20 h21
theorem c16358 (_x18 : p false 3 6) (_x11 : ¬ p false 1 6) (_x20 : p false 4 6) (_x27 : p true 0 6) (_x15 : ¬ p false 2 6) (_x14 : ¬ p false 2 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h4 : p true 1 3 := Classical.byContradiction (fun t => c16345 h t _x15 _x14 _x25 _x1)
  have h5 : p false 1 5 := Classical.byContradiction (fun t => c16356 h t _x15 _x14 _x25 _x1)
  have h6 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h7 : ¬ p true 4 5 := fun t => c16357 h t h6 _x27 h5 h4 h3 h2 _x25 h1
  have h8 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h7)
  have h9 : ¬ p true 3 5 := fun t => c279 h _x27 h1 h4 t h2 h3
  have h10 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h9)
  have h11 : ¬ p true 0 5 := fun t => c10284 h t h4
  have h12 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h11)
  have h13 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h14 : ¬ p false 2 4 := fun t => c762 h h5 h0 t _x20 _x18 h10
  have h15 : ¬ p false 1 3 := fun t => c608 h h12 h13 _x20 _x18 t h5
  have h16 : ¬ p false 2 3 := fun t => c750 h h5 h0 t _x18 _x20 h8
  have h17 : p true 2 4 := Classical.byContradiction (fun t => c13 h h14 t)
  have h18 : p false 1 4 := Classical.byContradiction (fun t => c1177 h _x1 h15 t _x11 h16 h14 _x14 _x15)
  have h19 : p true 2 3 := Classical.byContradiction (fun t => c12 h h16 t)
  have h20 : ¬ p false 0 3 := fun t => c582 h h12 t _x18 _x20 h18 h5
  have h21 : ¬ p true 5 6 := fun t => c275 h _x27 h1 h4 h19 h2 t
  have h22 : ¬ p true 4 6 := fun t => c155 h _x27 h1 h4 h19 h17 t
  have h23 : p true 0 3 := Classical.byContradiction (fun t => c3 h h20 t)
  have h24 : ¬ p true 1 4 := fun t => c231 h _x27 h23 h4 t h17 h3
  exact c15882 h h3 h24 h21 h2 h23 h22 _x25 h17 h1 _x27 h4
theorem c16359 (_x12 : p false 2 3) (_x18 : ¬ p false 3 6) (_x40 : ¬ p true 4 5) (_x11 : ¬ p false 1 6) (_x20 : p false 4 6) (_x27 : p true 0 6) (_x10 : p false 1 5) (_x29 : p true 1 3) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x4 : p false 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h4 : ¬ p true 3 5 := fun t => c279 h _x27 h3 _x29 t _x35 _x36
  have h5 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h4)
  have h6 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h6)
  have h8 : ¬ p false 3 4 := fun t => c16245 h _x12 t _x18 h2 _x20 h5 _x11 _x10 _x4 _x1
  have h9 : ¬ p false 0 3 := fun t => c116 h _x4 t _x12 h0 _x10 h2
  have h10 : ¬ p false 1 4 := fun t => c130 h h7 _x4 t h0 _x12 h5
  have h11 : p true 3 4 := Classical.byContradiction (fun t => c16 h h8 t)
  have h12 : p true 0 3 := Classical.byContradiction (fun t => c3 h h9 t)
  have h13 : p true 1 4 := Classical.byContradiction (fun t => c9 h h10 t)
  have h14 : ¬ p true 2 4 := fun t => c159 h _x27 h3 _x29 h11 t _x36
  have h15 : ¬ p false 0 6 := fun t => c10598 h _x40 h11 _x36 _x1 h10 h0 _x12 _x35 h14 t _x29
  have h16 : ¬ p true 0 2 := fun t => c173 h t h3 h13 h11 h1 _x36
  have h17 : ¬ p true 1 5 := fun t => c351 h _x27 h12 _x29 t _x35 _x36
  exact c13066 h h15 _x29 h16 h13 h8 h17 _x40
theorem c16360 (_x41 : ¬ p true 4 6) (_x34 : ¬ p true 2 4) (_x24 : p true 0 3) (_x23 : p true 0 2) (_x42 : ¬ p true 5 6) (_x33 : p true 2 3) (_x39 : p true 3 6) (_x32 : p true 1 6) (_x38 : ¬ p true 3 5) (_x27 : p true 0 6) (_x26 : ¬ p true 0 5) (_x36 : p true 2 6) (_x25 : ¬ p true 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c15799 h _x38 t _x34 _x42 _x41 _x25 _x39 _x33 _x22 _x27 _x26)
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c15792 h _x38 _x34 t _x42 _x41 _x25 _x39 _x33 _x22 _x27 _x26)
  exact c221 h _x24 _x23 _x36 _x32 h0 h1
theorem c16361 (_x24 : p true 0 3) (_x23 : p true 0 2) (_x33 : p true 2 3) (_x39 : p true 3 6) (_x32 : p true 1 6) (_x27 : p true 0 6) (_x29 : p true 1 3) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x25 : ¬ p true 0 4) (_x22 : p true 0 1) : False := by
  have h0 : ¬ p true 1 5 := fun t => c287 h _x27 _x22 t _x35 _x33 _x39
  have h1 : ¬ p true 5 6 := fun t => c275 h _x27 _x22 _x29 _x33 _x35 t
  have h2 : ¬ p true 3 5 := fun t => c279 h _x27 _x22 _x29 t _x35 _x36
  have h3 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h4 : ¬ p true 2 4 := fun t => c16246 h _x24 _x33 _x39 h0 _x23 t _x32 _x35 _x25 _x22
  have h5 : p true 4 6 := Classical.byContradiction (fun t => c16360 h t h4 _x24 _x23 h1 _x33 _x39 _x32 h2 _x27 h3 _x36 _x25 _x22)
  have h6 : ¬ p true 3 4 := fun t => c161 h _x23 _x22 _x29 t h5 _x36
  have h7 : ¬ p true 1 4 := fun t => c177 h _x23 _x22 t h5 _x39 _x33
  exact c14367 h h7 h3 h2 h0 _x32 h1 _x25 _x33 _x22 _x24 h6
theorem c16362 (_x11 : ¬ p false 1 6) (_x20 : p false 4 6) (_x27 : p true 0 6) (_x15 : ¬ p false 2 6) (_x14 : ¬ p false 2 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h4 : p true 1 3 := Classical.byContradiction (fun t => c16345 h t _x15 _x14 _x25 _x1)
  have h5 : ¬ p true 3 5 := fun t => c279 h _x27 h2 h4 t h1 h3
  have h6 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h5)
  have h7 : p false 1 5 := Classical.byContradiction (fun t => c16356 h t _x15 _x14 _x25 _x1)
  have h8 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h9 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h10 : ¬ p true 4 5 := fun t => c16357 h t h9 _x27 h7 h4 h3 h1 _x25 h2
  have h11 : ¬ p false 3 6 := fun t => c16358 h t _x11 _x20 _x27 _x15 _x14 _x25 _x1
  have h12 : p true 3 6 := Classical.byContradiction (fun t => c18 h h11 t)
  have h13 : ¬ p false 2 3 := fun t => c16359 h t h11 h10 _x11 _x20 _x27 h7 h4 h3 h1 h8 _x1
  have h14 : p true 2 3 := Classical.byContradiction (fun t => c12 h h13 t)
  have h15 : ¬ p true 5 6 := fun t => c275 h _x27 h2 h4 h14 h1 t
  have h16 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h15)
  have h17 : ¬ p false 0 2 := fun t => c436 h h8 t h0 h7 h16 _x20
  have h18 : p true 0 2 := Classical.byContradiction (fun t => c2 h h17 t)
  have h19 : ¬ p true 0 3 := fun t => c16361 h t h18 h14 h12 h9 _x27 h4 h3 h1 _x25 h2
  have h20 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h19)
  have h21 : ¬ p false 2 4 := fun t => c126 h h8 h20 h6 h7 h0 t
  have h22 : p true 2 4 := Classical.byContradiction (fun t => c13 h h21 t)
  have h23 : ¬ p true 3 4 := fun t => c159 h _x27 h2 h4 t h22 h3
  exact c15945 h h18 h5 h12 h2 h22 h1 h23 _x25 _x27 h4
theorem c16363 (_x18 : p false 3 6) (_x11 : p false 1 6) (_x20 : p false 4 6) (_x17 : p false 3 5) (_x27 : p true 0 6) (_x10 : p false 1 5) (_x29 : p true 1 3) (_x36 : p true 2 6) (_x4 : p false 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h3 : ¬ p false 2 4 := fun t => c762 h _x10 h0 t _x20 _x18 _x17
  have h4 : ¬ p false 3 4 := fun t => c600 h h2 _x4 t _x18 _x11 _x10
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c13 h h3 t)
  have h6 : p true 3 4 := Classical.byContradiction (fun t => c16 h h4 t)
  exact c159 h _x27 _x22 _x29 h6 h5 _x36
theorem c16364 (_x12 : p false 2 3) (_x11 : p false 1 6) (_x20 : p false 4 6) (_x17 : p false 3 5) (_x27 : p true 0 6) (_x10 : p false 1 5) (_x29 : p true 1 3) (_x36 : p true 2 6) (_x4 : p false 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h3 : ¬ p false 2 4 := fun t => c854 h _x11 _x10 _x17 _x12 t _x20
  have h4 : ¬ p false 3 4 := fun t => c140 h h2 _x4 t _x12 h0 _x10
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c13 h h3 t)
  have h6 : p true 3 4 := Classical.byContradiction (fun t => c16 h h4 t)
  exact c159 h _x27 _x22 _x29 h6 h5 _x36
theorem c16365 (_x20 : p false 4 6) (_x27 : p true 0 6) (_x15 : ¬ p false 2 6) (_x14 : ¬ p false 2 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h4 : p true 1 3 := Classical.byContradiction (fun t => c16345 h t _x15 _x14 _x25 _x1)
  have h5 : ¬ p true 3 5 := fun t => c279 h _x27 h2 h4 t h1 h3
  have h6 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h5)
  have h7 : p false 1 5 := Classical.byContradiction (fun t => c16356 h t _x15 _x14 _x25 _x1)
  have h8 : ¬ p true 0 5 := fun t => c10284 h t h4
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h8)
  have h10 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h11 : p false 1 6 := Classical.byContradiction (fun t => c16362 h t _x20 _x27 _x15 _x14 _x25 _x1)
  have h12 : ¬ p false 3 6 := fun t => c16363 h t h11 _x20 h6 _x27 h7 h4 h3 h10 h2
  have h13 : p true 3 6 := Classical.byContradiction (fun t => c18 h h12 t)
  have h14 : ¬ p false 2 3 := fun t => c16364 h t h11 _x20 h6 _x27 h7 h4 h3 h10 h2
  have h15 : p true 2 3 := Classical.byContradiction (fun t => c12 h h14 t)
  have h16 : ¬ p true 5 6 := fun t => c275 h _x27 h2 h4 h15 h1 t
  have h17 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h16)
  have h18 : ¬ p false 0 2 := fun t => c436 h h10 t h0 h7 h17 _x20
  have h19 : ¬ p false 2 4 := fun t => c476 h h9 h10 t h0 h11 h17
  have h20 : p true 0 2 := Classical.byContradiction (fun t => c2 h h18 t)
  have h21 : p true 2 4 := Classical.byContradiction (fun t => c13 h h19 t)
  have h22 : ¬ p true 3 4 := fun t => c159 h _x27 h2 h4 t h21 h3
  exact c15945 h h20 h5 h13 h2 h21 h1 h22 _x25 _x27 h4
theorem c16366 (_x12 : p false 2 3) (_x40 : ¬ p true 4 5) (_x41 : p true 4 6) (_x27 : p true 0 6) (_x10 : p false 1 5) (_x29 : p true 1 3) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x4 : p false 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h2 : ¬ p true 3 5 := fun t => c279 h _x27 _x22 _x29 t _x35 _x36
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h2)
  have h4 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h4)
  have h6 : ¬ p false 0 3 := fun t => c116 h _x4 t _x12 h0 _x10 h1
  have h7 : ¬ p false 3 4 := fun t => c140 h h5 _x4 t _x12 h0 _x10
  have h8 : ¬ p false 1 4 := fun t => c130 h h5 _x4 t h0 _x12 h3
  have h9 : p true 0 3 := Classical.byContradiction (fun t => c3 h h6 t)
  have h10 : p true 3 4 := Classical.byContradiction (fun t => c16 h h7 t)
  have h11 : p true 1 4 := Classical.byContradiction (fun t => c9 h h8 t)
  have h12 : ¬ p true 1 5 := fun t => c351 h _x27 h9 _x29 t _x35 _x36
  exact c13347 h h12 _x40 _x29 _x41 h11 h10 _x36 h9 _x22
theorem c16367 (_x11 : ¬ p false 1 6) (_x20 : ¬ p false 4 6) (_x27 : p true 0 6) (_x10 : p false 1 5) (_x29 : p true 1 3) (_x15 : ¬ p false 2 6) (_x35 : p true 2 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h4 : ¬ p true 3 5 := fun t => c279 h _x27 h2 _x29 t _x35 h3
  have h5 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h4)
  have h6 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h7 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h8 : ¬ p true 4 5 := fun t => c16357 h t h7 _x27 _x10 _x29 h3 _x35 _x25 h2
  have h9 : ¬ p false 2 3 := fun t => c16366 h t h8 h1 _x27 _x10 _x29 h3 _x35 h6 h2
  have h10 : p true 2 3 := Classical.byContradiction (fun t => c12 h h9 t)
  have h11 : ¬ p true 5 6 := fun t => c275 h _x27 h2 _x29 h10 _x35 t
  have h12 : ¬ p true 2 4 := fun t => c155 h _x27 h2 _x29 h10 t h1
  have h13 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h11)
  have h14 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h12)
  have h15 : ¬ p false 1 3 := fun t => c16238 h h14 h5 _x11 _x10 t _x15 _x35 h6 _x1
  have h16 : ¬ p false 0 3 := fun t => c126 h h6 t h5 _x10 h0 h14
  have h17 : ¬ p false 0 6 := fun t => c474 h t h6 h14 h0 _x10 h13
  have h18 : p false 3 4 := Classical.byContradiction (fun t => c1736 h h16 h15 h9 t h17 _x11 _x15 _x20)
  have h19 : p true 0 3 := Classical.byContradiction (fun t => c3 h h16 t)
  have h20 : ¬ p false 0 2 := fun t => c78 h h6 t h0 _x10 h5 h18
  have h21 : ¬ p false 3 6 := fun t => c756 h _x10 h0 h14 h18 t h13
  have h22 : p true 0 2 := Classical.byContradiction (fun t => c2 h h20 t)
  have h23 : p true 3 6 := Classical.byContradiction (fun t => c18 h h21 t)
  exact c16361 h h19 h22 h10 h23 h7 _x27 _x29 h3 _x35 _x25 h2
theorem c16368 (_x12 : p false 2 3) (_x41 : p true 4 6) (_x27 : p true 0 6) (_x10 : p false 1 5) (_x29 : p true 1 3) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x4 : p false 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 3 5 := fun t => c279 h _x27 _x22 _x29 t _x35 _x36
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h1)
  have h3 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h5 : ¬ p false 1 4 := fun t => c130 h h4 _x4 t h0 _x12 h2
  have h6 : p true 4 5 := Classical.byContradiction (fun t => c16366 h _x12 t _x41 _x27 _x10 _x29 _x36 _x35 _x4 _x22)
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c9 h h5 t)
  exact c399 h _x27 _x22 h7 h6 _x35 _x36
theorem c16369 (_x27 : p true 0 6) (_x15 : ¬ p false 2 6) (_x14 : ¬ p false 2 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c16356 h t _x15 _x14 _x25 _x1)
  have h2 : p true 1 3 := Classical.byContradiction (fun t => c16345 h t _x15 _x14 _x25 _x1)
  have h3 : ¬ p true 0 5 := fun t => c10284 h t h2
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h6 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h7 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h8 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h9 : ¬ p false 4 6 := fun t => c16365 h t _x27 _x15 _x14 _x25 _x1
  have h10 : p true 4 6 := Classical.byContradiction (fun t => c20 h h9 t)
  have h11 : p false 1 6 := Classical.byContradiction (fun t => c16367 h t h9 _x27 h1 h2 _x15 h6 _x25 _x1)
  have h12 : ¬ p false 2 3 := fun t => c16368 h t h10 _x27 h1 h2 h5 h6 h7 h8
  have h13 : p true 2 3 := Classical.byContradiction (fun t => c12 h h12 t)
  have h14 : ¬ p true 5 6 := fun t => c275 h _x27 h8 h2 h13 h6 t
  have h15 : ¬ p true 2 4 := fun t => c155 h _x27 h8 h2 h13 t h10
  have h16 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h14)
  have h17 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h15)
  exact c476 h h4 h7 h17 h0 h11 h16
theorem c16370 (_x20 : p false 4 6) (_x27 : ¬ p true 0 6) (_x10 : p false 1 5) (_x29 : p true 1 3) (_x15 : ¬ p false 2 6) (_x14 : ¬ p false 2 5) (_x4 : p false 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : ¬ p false 3 6 := fun t => c11955 h _x20 _x15 t _x4 _x1 _x14 _x27 _x29
  have h2 : ¬ p true 3 6 := fun t => c11960 h _x10 _x20 t _x4 h0 _x27 _x29
  exact c18 h h1 h2
theorem c16371 (_x32 : p true 1 6) (_x41 : p true 4 6) (_x40 : p true 4 5) (_x10 : p false 1 5) (_x29 : p true 1 3) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x4 : p false 0 4) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h3 : ¬ p true 2 3 := fun t => c795 h _x32 _x29 t _x35 _x40 _x41
  have h4 : ¬ p true 3 4 := fun t => c807 h _x32 _x29 t _x40 _x35 _x36
  have h5 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h3)
  have h6 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h4)
  exact c140 h h2 _x4 h6 h5 h0 _x10
theorem c16372 (_x15 : ¬ p false 2 6) (_x14 : ¬ p false 2 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h5 : p true 1 3 := Classical.byContradiction (fun t => c16345 h t _x15 _x14 _x25 _x1)
  have h6 : ¬ p true 0 5 := fun t => c10284 h t h5
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h6)
  have h8 : p false 1 5 := Classical.byContradiction (fun t => c16356 h t _x15 _x14 _x25 _x1)
  have h9 : ¬ p true 0 6 := fun t => c16369 h t _x15 _x14 _x25 _x1
  have h10 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h9)
  have h11 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t h9 h5)
  have h12 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t h9 h5)
  have h13 : p false 0 3 := Classical.byContradiction (fun t => c11931 h t h9 h5)
  have h14 : ¬ p false 4 6 := fun t => c16370 h t h9 h8 h5 _x15 _x14 h2 _x1
  have h15 : p true 4 6 := Classical.byContradiction (fun t => c20 h h14 t)
  have h16 : ¬ p true 1 6 := fun t => c16371 h t h15 h12 h8 h5 h4 h1 h2
  have h17 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h16)
  have h18 : ¬ p false 3 4 := fun t => c598 h h10 h2 t h11 h8 h17
  have h19 : ¬ p false 2 3 := fun t => c380 h h10 h7 h11 t h0 h17
  have h20 : p true 3 4 := Classical.byContradiction (fun t => c16 h h18 t)
  have h21 : p true 2 3 := Classical.byContradiction (fun t => c12 h h19 t)
  have h22 : ¬ p true 0 2 := fun t => c41 h t h3 h5 h20 h12 h1
  have h23 : ¬ p true 1 5 := fun t => c809 h t h5 h20 h15 h4 h1
  have h24 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h22)
  have h25 : ¬ p false 3 6 := fun t => c314 h h10 h24 h0 h8 h11 t
  have h26 : ¬ p false 5 6 := fun t => c320 h h13 h24 h0 h17 t h11
  have h27 : p true 3 6 := Classical.byContradiction (fun t => c18 h h25 t)
  have h28 : p true 5 6 := Classical.byContradiction (fun t => c21 h h26 t)
  exact c11916 h h28 h21 h4 h23 h22 h27 h9 h5
theorem c16373 (_x32 : p true 1 6) (_x36 : p true 2 6) (_x20 : p false 4 6) (_x27 : p true 0 6) (_x31 : p true 1 5) (_x29 : ¬ p true 1 3) (_x15 : p false 2 6) (_x35 : p true 2 5) (_x25 : ¬ p true 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : ¬ p false 0 3 := fun t => c228 h h1 t h2 h0 _x15 _x20
  have h4 : p true 0 3 := Classical.byContradiction (fun t => c3 h h3 t)
  have h5 : ¬ p true 3 6 := fun t => c289 h h4 _x22 _x31 _x35 _x36 t
  have h6 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h5)
  have h7 : ¬ p false 0 2 := fun t => c192 h h1 t h0 h2 h6 _x20
  have h8 : p true 0 2 := Classical.byContradiction (fun t => c2 h h7 t)
  have h9 : ¬ p true 3 5 := fun t => c301 h h4 _x22 _x32 _x36 _x35 t
  have h10 : ¬ p true 2 3 := fun t => c359 h _x27 h4 t _x35 _x31 _x32
  have h11 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h9)
  have h12 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h10)
  have h13 : ¬ p false 4 5 := fun t => c784 h h2 h0 _x15 _x20 t h11
  have h14 : ¬ p false 0 5 := fun t => c726 h t h1 _x20 _x15 h12 h11
  have h15 : p true 4 5 := Classical.byContradiction (fun t => c19 h h13 t)
  have h16 : p true 0 5 := Classical.byContradiction (fun t => c5 h h14 t)
  have h17 : ¬ p true 1 4 := fun t => c399 h _x27 _x22 t h15 _x35 _x36
  have h18 : ¬ p true 2 4 := fun t => c411 h _x27 _x22 _x31 h15 t _x36
  have h19 : ¬ p true 4 6 := fun t => c413 h h8 _x22 _x31 h15 t _x36
  exact c16178 h h4 h19 h17 h18 h16 _x32 _x31 _x29 _x36 _x35 _x25 _x22
theorem c16374 (_x17 : p false 3 5) (_x36 : p true 2 6) (_x20 : p false 4 6) (_x27 : p true 0 6) (_x10 : ¬ p false 1 5) (_x29 : ¬ p true 1 3) (_x14 : ¬ p false 2 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c16372 h t _x14 _x25 _x1)
  have h4 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h5 : ¬ p true 1 6 := fun t => c16373 h t _x36 _x20 _x27 h4 _x29 h3 h2 _x25 h1
  have h6 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h5)
  have h7 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h9 : ¬ p false 0 3 := fun t => c228 h h7 t h8 h0 h3 _x20
  have h10 : p true 0 3 := Classical.byContradiction (fun t => c3 h h9 t)
  have h11 : ¬ p true 3 6 := fun t => c289 h h10 h1 h4 h2 _x36 t
  have h12 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h11)
  have h13 : ¬ p false 0 2 := fun t => c192 h h7 t h0 h8 h12 _x20
  have h14 : ¬ p false 4 5 := fun t => c784 h h8 h0 h3 _x20 t _x17
  have h15 : ¬ p false 2 4 := fun t => c16221 h t _x27 h13 _x17 h6 _x10 _x29 _x36 _x14 _x25 _x1
  have h16 : p true 4 5 := Classical.byContradiction (fun t => c19 h h14 t)
  have h17 : p true 2 4 := Classical.byContradiction (fun t => c13 h h15 t)
  exact c411 h _x27 h1 h4 h16 h17 _x36
theorem c16375 (_x12 : p false 2 3) (_x13 : p false 2 4) (_x17 : ¬ p false 3 5) (_x11 : p false 1 6) (_x2 : ¬ p false 0 2) (_x3 : ¬ p false 0 3) (_x10 : ¬ p false 1 5) (_x8 : p false 1 3) (_x14 : ¬ p false 2 5) (_x4 : p false 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : ¬ p false 0 6 := fun t => c256 h t _x4 _x13 _x12 _x8 _x11
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c1081 h _x1 _x2 _x3 h0 _x10 _x14 _x17 t)
  have h2 : p false 5 6 := Classical.byContradiction (fun t => c1080 h _x1 _x2 _x3 h0 _x10 _x14 _x17 t)
  exact c790 h _x11 _x8 _x12 _x13 h1 h2
theorem c16376 (_x36 : p true 2 6) (_x20 : p false 4 6) (_x27 : p true 0 6) (_x10 : ¬ p false 1 5) (_x29 : ¬ p true 1 3) (_x14 : ¬ p false 2 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c16372 h t _x14 _x25 _x1)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h4 : ¬ p false 0 3 := fun t => c228 h h3 t h2 h0 h1 _x20
  have h5 : p true 0 3 := Classical.byContradiction (fun t => c3 h h4 t)
  have h6 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h7 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h8 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h9 : ¬ p true 3 6 := fun t => c289 h h5 h8 h6 h7 _x36 t
  have h10 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h9)
  have h11 : ¬ p false 0 2 := fun t => c192 h h3 t h0 h2 h10 _x20
  have h12 : ¬ p true 1 6 := fun t => c16373 h t _x36 _x20 _x27 h6 _x29 h1 h7 _x25 h8
  have h13 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h12)
  have h14 : ¬ p false 3 5 := fun t => c16374 h t _x36 _x20 _x27 _x10 _x29 _x14 _x25 _x1
  have h15 : p true 3 5 := Classical.byContradiction (fun t => c17 h h14 t)
  have h16 : ¬ p true 2 4 := fun t => c16233 h _x27 h11 t h14 h13 _x10 _x36 _x14 h3 _x1
  have h17 : ¬ p true 2 3 := fun t => c291 h _x27 h8 h6 h15 t _x36
  have h18 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h16)
  have h19 : ¬ p false 2 3 := fun t => c16375 h t h18 h14 h13 h11 h4 _x10 h2 _x14 h3 _x1
  exact c12 h h19 h17
theorem c16377 (_x39 : p true 3 6) (_x37 : ¬ p true 3 4) (_x26 : p true 0 5) (_x40 : p true 4 5) (_x33 : ¬ p true 2 3) (_x32 : p true 1 6) (_x36 : ¬ p true 2 6) (_x24 : p true 0 3) (_x31 : p true 1 5) (_x35 : p true 2 5) (_x25 : ¬ p true 0 4) (_x22 : p true 0 1) : False := by
  have h0 : ¬ p true 0 2 := fun t => c333 h _x24 t _x35 _x31 _x32 _x39
  have h1 : ¬ p true 4 6 := fun t => c533 h _x24 _x22 _x31 _x40 t _x39
  have h2 : ¬ p true 1 2 := fun t => c367 h _x26 _x24 _x39 _x32 t _x35
  have h3 : ¬ p true 1 4 := fun t => c579 h _x26 _x24 _x39 _x32 t _x40
  exact c1505 h h0 h2 _x33 _x36 _x25 h3 _x37 h1
theorem c16378 (_x17 : p false 3 5) (_x32 : p true 1 6) (_x36 : ¬ p true 2 6) (_x20 : p false 4 6) (_x27 : p true 0 6) (_x10 : ¬ p false 1 5) (_x8 : p false 1 3) (_x14 : ¬ p false 2 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c16372 h t _x14 _x25 _x1)
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h3 : ¬ p false 0 3 := fun t => c228 h h2 t _x8 h0 h1 _x20
  have h4 : p true 0 3 := Classical.byContradiction (fun t => c3 h h3 t)
  have h5 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h6 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h7 : ¬ p true 2 3 := fun t => c359 h _x27 h4 t h5 h6 _x32
  have h8 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h7)
  have h9 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h10 : ¬ p false 4 5 := fun t => c784 h _x8 h0 h1 _x20 t _x17
  have h11 : ¬ p false 0 5 := fun t => c726 h t h2 _x20 h1 h8 _x17
  have h12 : p true 4 5 := Classical.byContradiction (fun t => c19 h h10 t)
  have h13 : p true 0 5 := Classical.byContradiction (fun t => c5 h h11 t)
  have h14 : ¬ p true 3 4 := fun t => c567 h _x27 h4 t h12 h6 _x32
  have h15 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h14)
  have h16 : ¬ p false 0 6 := fun t => c258 h t h2 h15 _x8 h0 h1
  have h17 : ¬ p true 3 6 := fun t => c16377 h t h14 h13 h12 h7 _x32 _x36 h4 h6 h5 _x25 h9
  have h18 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h17)
  have h19 : ¬ p false 0 2 := fun t => c192 h h2 t h0 _x8 h18 _x20
  have h20 : p true 0 2 := Classical.byContradiction (fun t => c2 h h19 t)
  have h21 : p false 5 6 := Classical.byContradiction (fun t => c1079 h _x1 h19 h3 h16 _x10 _x14 h10 t)
  have h22 : ¬ p true 1 4 := fun t => c455 h _x27 h20 h5 h12 t _x32
  have h23 : ¬ p false 1 4 := fun t => c786 h t h0 h1 h21 _x17 h15
  exact c9 h h23 h22
theorem c16379 (_x40 : p true 4 5) (_x2 : ¬ p false 0 2) (_x18 : p false 3 6) (_x17 : ¬ p false 3 5) (_x32 : p true 1 6) (_x3 : ¬ p false 0 3) (_x27 : p true 0 6) (_x10 : ¬ p false 1 5) (_x8 : p false 1 3) (_x15 : p false 2 6) (_x14 : ¬ p false 2 5) (_x4 : p false 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h4 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h5 : ¬ p true 2 3 := fun t => c359 h _x27 h2 t h3 h4 _x32
  have h6 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h5)
  have h7 : ¬ p true 3 4 := fun t => c567 h _x27 h2 t _x40 h4 _x32
  have h8 : ¬ p true 1 4 := fun t => c575 h _x27 h2 h1 _x40 t _x32
  have h9 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h7)
  have h10 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h8)
  have h11 : ¬ p false 0 6 := fun t => c258 h t _x4 h9 _x8 h0 _x15
  have h12 : p false 4 5 := Classical.byContradiction (fun t => c1081 h _x1 _x2 _x3 h11 _x10 _x14 _x17 t)
  have h13 : p false 5 6 := Classical.byContradiction (fun t => c1080 h _x1 _x2 _x3 h11 _x10 _x14 _x17 t)
  exact c752 h h10 h0 h6 _x18 h13 h12
theorem c16380 (_x13 : p false 2 4) (_x19 : p false 4 5) (_x2 : ¬ p false 0 2) (_x18 : p false 3 6) (_x17 : ¬ p false 3 5) (_x3 : ¬ p false 0 3) (_x10 : ¬ p false 1 5) (_x8 : p false 1 3) (_x14 : ¬ p false 2 5) (_x4 : p false 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 0 6 := fun t => c254 h t _x4 _x13 h0 _x8 _x18
  have h2 : ¬ p false 5 6 := fun t => c760 h _x8 h0 _x13 _x19 t _x18
  exact c1080 h _x1 _x2 _x3 h1 _x10 _x14 _x17 h2
theorem c16381 (_x18 : p false 3 6) (_x17 : ¬ p false 3 5) (_x32 : p true 1 6) (_x20 : p false 4 6) (_x27 : p true 0 6) (_x10 : ¬ p false 1 5) (_x8 : p false 1 3) (_x15 : p false 2 6) (_x14 : ¬ p false 2 5) (_x4 : p false 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 0 3 := fun t => c228 h _x4 t _x8 h0 _x15 _x20
  have h2 : p true 0 3 := Classical.byContradiction (fun t => c3 h h1 t)
  have h3 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h6 : ¬ p false 0 2 := fun t => c192 h _x4 t h0 _x8 _x18 _x20
  have h7 : ¬ p true 4 5 := fun t => c16379 h t h6 _x18 _x17 _x32 h1 _x27 _x10 _x8 _x15 _x14 _x4 _x1
  have h8 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h7)
  have h9 : ¬ p false 2 4 := fun t => c16380 h t h8 h6 _x18 _x17 h1 _x10 _x8 _x14 _x4 _x1
  have h10 : p true 2 4 := Classical.byContradiction (fun t => c13 h h9 t)
  have h11 : ¬ p true 3 4 := fun t => c61 h h2 h5 h3 h4 h10 t
  have h12 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h11)
  have h13 : ¬ p false 0 6 := fun t => c258 h t _x4 h12 _x8 h0 _x15
  have h14 : ¬ p false 5 6 := fun t => c788 h _x8 h0 _x15 t h8 h12
  exact c1080 h _x1 h6 h1 h13 _x10 _x14 _x17 h14
theorem c16382 (_x40 : p true 4 5) (_x23 : ¬ p true 0 2) (_x28 : ¬ p true 1 2) (_x38 : p true 3 5) (_x33 : ¬ p true 2 3) (_x32 : p true 1 6) (_x36 : ¬ p true 2 6) (_x24 : p true 0 3) (_x27 : p true 0 6) (_x31 : p true 1 5) (_x25 : ¬ p true 0 4) (_x22 : p true 0 1) : False := by
  have h0 : ¬ p true 3 4 := fun t => c567 h _x27 _x24 t _x40 _x31 _x32
  have h1 : ¬ p true 4 6 := fun t => c545 h _x24 _x22 _x32 t _x40 _x38
  have h2 : ¬ p true 1 4 := fun t => c575 h _x27 _x24 _x38 _x40 t _x32
  exact c1505 h _x23 _x28 _x33 _x36 _x25 h2 h0 h1
theorem c16383 (_x37 : ¬ p true 3 4) (_x40 : ¬ p true 4 5) (_x23 : ¬ p true 0 2) (_x28 : ¬ p true 1 2) (_x38 : p true 3 5) (_x33 : ¬ p true 2 3) (_x36 : ¬ p true 2 6) (_x24 : p true 0 3) (_x27 : p true 0 6) (_x31 : p true 1 5) (_x25 : ¬ p true 0 4) : False := by
  have h0 : p true 4 6 := Classical.byContradiction (fun t => c1503 h _x23 _x28 _x33 _x36 _x25 _x37 _x40 t)
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c1506 h _x23 _x28 _x33 _x36 _x25 t _x37 _x40)
  exact c571 h _x27 _x24 _x38 _x31 h1 h0
theorem c16384 (_x11 : ¬ p false 1 6) (_x36 : ¬ p true 2 6) (_x20 : p false 4 6) (_x27 : p true 0 6) (_x10 : ¬ p false 1 5) (_x8 : p false 1 3) (_x14 : ¬ p false 2 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c16372 h t _x14 _x25 _x1)
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h3 : ¬ p false 0 3 := fun t => c228 h h2 t _x8 h0 h1 _x20
  have h4 : p true 0 3 := Classical.byContradiction (fun t => c3 h h3 t)
  have h5 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h6 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h8 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h9 : ¬ p true 2 3 := fun t => c359 h _x27 h4 t h6 h5 h8
  have h10 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h9)
  have h11 : ¬ p false 3 5 := fun t => c16378 h t h8 _x36 _x20 _x27 _x10 _x8 _x14 _x25 _x1
  have h12 : p true 3 5 := Classical.byContradiction (fun t => c17 h h11 t)
  have h13 : ¬ p true 1 2 := fun t => c365 h _x27 h4 h12 h6 t h8
  have h14 : ¬ p false 3 6 := fun t => c16381 h t h11 h8 _x20 _x27 _x10 _x8 h1 _x14 h2 _x1
  have h15 : p true 3 6 := Classical.byContradiction (fun t => c18 h h14 t)
  have h16 : ¬ p true 0 2 := fun t => c333 h h4 t h6 h5 h8 h15
  have h17 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h16)
  have h18 : ¬ p true 4 5 := fun t => c16382 h t h16 h13 h12 h9 h8 _x36 h4 _x27 h5 _x25 h7
  have h19 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h18)
  have h20 : p true 3 4 := Classical.byContradiction (fun t => c16383 h t h18 h16 h13 h12 h9 _x36 h4 _x27 h5 _x25)
  have h21 : ¬ p true 4 6 := fun t => c527 h _x27 h7 h5 h12 h20 t
  have h22 : p true 1 4 := Classical.byContradiction (fun t => c1504 h h16 h13 h9 _x36 _x25 t h18 h21)
  have h23 : ¬ p true 0 5 := fun t => c613 h _x27 t h5 h22 h20 h15
  have h24 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h23)
  have h25 : ¬ p false 1 4 := fun t => c82 h h24 h17 h10 _x8 t h19
  have h26 : ¬ p false 3 4 := fun t => c70 h h24 h17 h0 _x8 t h19
  exact c1218 h _x1 h25 _x10 _x11 h3 h26 h11 h14
theorem c16385 (_x39 : p true 3 6) (_x2 : ¬ p false 0 2) (_x32 : ¬ p true 1 6) (_x19 : ¬ p false 4 5) (_x17 : p false 3 5) (_x36 : ¬ p true 2 6) (_x3 : ¬ p false 0 3) (_x27 : p true 0 6) (_x10 : ¬ p false 1 5) (_x29 : ¬ p true 1 3) (_x15 : p false 2 6) (_x14 : ¬ p false 2 5) (_x4 : p false 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h2 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h3 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h5 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h7 : ¬ p true 2 3 := fun t => c287 h _x27 h6 h3 h5 t _x39
  have h8 : ¬ p true 3 4 := fun t => c531 h _x27 h6 h3 h1 t _x39
  have h9 : ¬ p true 4 6 := fun t => c533 h h2 h6 h3 h1 t _x39
  have h10 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h8)
  have h11 : ¬ p false 0 6 := fun t => c258 h t _x4 h10 h4 h0 _x15
  have h12 : p false 5 6 := Classical.byContradiction (fun t => c1079 h _x1 _x2 _x3 h11 _x10 _x14 _x19 t)
  have h13 : ¬ p false 1 4 := fun t => c786 h t h0 _x15 h12 _x17 h10
  have h14 : p true 1 4 := Classical.byContradiction (fun t => c9 h h13 t)
  have h15 : ¬ p true 5 6 := fun t => c521 h h2 h6 h14 h1 t _x39
  have h16 : ¬ p true 3 5 := fun t => c519 h _x27 h6 h14 h1 t _x39
  exact c1737 h _x29 h7 h8 h16 _x32 _x36 h9 h15
theorem c16386 (_x37 : ¬ p true 3 4) (_x33 : ¬ p true 2 3) (_x2 : ¬ p false 0 2) (_x32 : ¬ p true 1 6) (_x19 : ¬ p false 4 5) (_x17 : p false 3 5) (_x11 : p false 1 6) (_x36 : ¬ p true 2 6) (_x3 : ¬ p false 0 3) (_x27 : p true 0 6) (_x10 : ¬ p false 1 5) (_x29 : ¬ p true 1 3) (_x15 : p false 2 6) (_x14 : ¬ p false 2 5) (_x4 : p false 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h2 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h3 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h5 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h7 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h8 : ¬ p false 0 6 := fun t => c258 h t _x4 h7 h4 h0 _x15
  have h9 : p false 5 6 := Classical.byContradiction (fun t => c1079 h _x1 _x2 _x3 h8 _x10 _x14 _x19 t)
  have h10 : ¬ p false 1 4 := fun t => c786 h t h0 _x15 h9 _x17 h7
  have h11 : ¬ p false 2 4 := fun t => c754 h _x11 h0 t h7 _x17 h9
  have h12 : p true 1 4 := Classical.byContradiction (fun t => c9 h h10 t)
  have h13 : p true 2 4 := Classical.byContradiction (fun t => c13 h h11 t)
  have h14 : ¬ p true 5 6 := fun t => c395 h _x27 h6 h12 h13 h5 t
  have h15 : ¬ p true 4 6 := fun t => c451 h _x27 h1 h5 h3 h12 t
  have h16 : ¬ p true 3 5 := fun t => c93 h h2 h1 h13 h12 h3 t
  exact c1737 h _x29 _x33 _x37 h16 _x32 _x36 h15 h14
theorem c16387 (_x13 : p false 2 4) (_x18 : p false 3 6) (_x17 : p false 3 5) (_x11 : p false 1 6) (_x20 : p false 4 6) (_x10 : ¬ p false 1 5) (_x8 : p false 1 3) (_x14 : ¬ p false 2 5) (_x4 : p false 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 0 2 := fun t => c192 h _x4 t h0 _x8 _x18 _x20
  have h2 : ¬ p false 5 6 := fun t => c764 h _x8 h0 _x13 _x20 t _x17
  exact c16219 h _x18 h2 _x13 h1 _x17 _x11 _x10 _x8 _x14 _x4 _x1
theorem c16388 (_x18 : p false 3 6) (_x32 : ¬ p true 1 6) (_x17 : p false 3 5) (_x11 : p false 1 6) (_x36 : ¬ p true 2 6) (_x20 : p false 4 6) (_x27 : p true 0 6) (_x10 : ¬ p false 1 5) (_x29 : ¬ p true 1 3) (_x15 : p false 2 6) (_x14 : ¬ p false 2 5) (_x4 : p false 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : ¬ p false 4 5 := fun t => c784 h h1 h0 _x15 _x20 t _x17
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c19 h h2 t)
  have h4 : ¬ p false 0 3 := fun t => c228 h _x4 t h1 h0 _x15 _x20
  have h5 : p true 0 3 := Classical.byContradiction (fun t => c3 h h4 t)
  have h6 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h7 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h8 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h9 : ¬ p false 0 2 := fun t => c192 h _x4 t h0 h1 _x18 _x20
  have h10 : ¬ p false 2 4 := fun t => c16387 h t _x18 _x17 _x11 _x20 _x10 h1 _x14 _x4 _x1
  have h11 : p true 2 4 := Classical.byContradiction (fun t => c13 h h10 t)
  have h12 : ¬ p true 3 4 := fun t => c61 h h5 h8 h6 h7 h11 t
  have h13 : ¬ p true 2 3 := fun t => c67 h h5 h8 h6 h3 h11 t
  exact c16386 h h12 h13 h9 _x32 h2 _x17 _x11 _x36 h4 _x27 _x10 _x29 _x15 _x14 _x4 _x1
theorem c16389 (_x17 : p false 3 5) (_x20 : p false 4 6) (_x27 : p true 0 6) (_x10 : ¬ p false 1 5) (_x29 : ¬ p true 1 3) (_x14 : ¬ p false 2 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : ¬ p true 2 6 := fun t => c16376 h t _x20 _x27 _x10 _x29 _x14 _x25 _x1
  have h3 : p false 1 6 := Classical.byContradiction (fun t => c16384 h t h2 _x20 _x27 _x10 h1 _x14 _x25 _x1)
  have h4 : p false 2 6 := Classical.byContradiction (fun t => c16372 h t _x14 _x25 _x1)
  have h5 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h6 : ¬ p false 0 3 := fun t => c228 h h5 t h1 h0 h4 _x20
  have h7 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h8 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h9 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h10 : ¬ p false 4 5 := fun t => c784 h h1 h0 h4 _x20 t _x17
  have h11 : ¬ p true 1 6 := fun t => c16378 h _x17 t h2 _x20 _x27 _x10 h1 _x14 _x25 _x1
  have h12 : ¬ p false 3 6 := fun t => c16388 h t h11 _x17 h3 h2 _x20 _x27 _x10 _x29 h4 _x14 h5 _x1
  have h13 : p true 3 6 := Classical.byContradiction (fun t => c18 h h12 t)
  have h14 : ¬ p true 2 3 := fun t => c287 h _x27 h9 h7 h8 t h13
  have h15 : p false 0 2 := Classical.byContradiction (fun t => c16385 h h13 t h11 h10 _x17 h2 h6 _x27 _x10 _x29 h4 _x14 h5 _x1)
  have h16 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h14)
  exact c204 h h5 h15 h16 h1 h3 _x20
theorem c16390 (_x12 : p false 2 3) (_x40 : p true 4 5) (_x2 : ¬ p false 0 2) (_x17 : ¬ p false 3 5) (_x11 : p false 1 6) (_x3 : ¬ p false 0 3) (_x10 : ¬ p false 1 5) (_x8 : p false 1 3) (_x14 : ¬ p false 2 5) (_x4 : p false 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h5 : ¬ p false 2 4 := fun t => c16375 h _x12 t _x17 _x11 _x2 _x3 _x10 _x8 _x14 _x4 _x1
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c13 h h5 t)
  have h7 : ¬ p true 3 4 := fun t => c61 h h1 h4 h2 h3 h6 t
  have h8 : ¬ p false 0 6 := fun t => c16224 h h1 h6 _x40 t _x11 h2 h3 _x4 h4
  have h9 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h7)
  have h10 : p false 4 5 := Classical.byContradiction (fun t => c1081 h _x1 _x2 _x3 h8 _x10 _x14 _x17 t)
  have h11 : p false 5 6 := Classical.byContradiction (fun t => c1080 h _x1 _x2 _x3 h8 _x10 _x14 _x17 t)
  exact c742 h _x11 h0 _x12 h9 h10 h11
theorem c16391 (_x13 : p false 2 4) (_x2 : ¬ p false 0 2) (_x18 : p false 3 6) (_x17 : ¬ p false 3 5) (_x3 : ¬ p false 0 3) (_x10 : ¬ p false 1 5) (_x8 : p false 1 3) (_x14 : ¬ p false 2 5) (_x4 : p false 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 0 6 := fun t => c254 h t _x4 _x13 h0 _x8 _x18
  have h2 : ¬ p false 4 5 := fun t => c16380 h _x13 t _x2 _x18 _x17 _x3 _x10 _x8 _x14 _x4 _x1
  exact c1081 h _x1 _x2 _x3 h1 _x10 _x14 _x17 h2
theorem c16392 (_x18 : p false 3 6) (_x17 : ¬ p false 3 5) (_x20 : p false 4 6) (_x10 : ¬ p false 1 5) (_x8 : p false 1 3) (_x15 : p false 2 6) (_x14 : ¬ p false 2 5) (_x4 : p false 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 0 3 := fun t => c228 h _x4 t _x8 h0 _x15 _x20
  have h2 : p true 0 3 := Classical.byContradiction (fun t => c3 h h1 t)
  have h3 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h6 : ¬ p false 0 2 := fun t => c192 h _x4 t h0 _x8 _x18 _x20
  have h7 : ¬ p false 2 4 := fun t => c16391 h t h6 _x18 _x17 h1 _x10 _x8 _x14 _x4 _x1
  have h8 : p true 2 4 := Classical.byContradiction (fun t => c13 h h7 t)
  have h9 : ¬ p true 3 4 := fun t => c61 h h2 h5 h3 h4 h8 t
  have h10 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h9)
  have h11 : ¬ p false 0 6 := fun t => c258 h t _x4 h10 _x8 h0 _x15
  have h12 : p false 4 5 := Classical.byContradiction (fun t => c1081 h _x1 h6 h1 h11 _x10 _x14 _x17 t)
  have h13 : p false 5 6 := Classical.byContradiction (fun t => c1080 h _x1 h6 h1 h11 _x10 _x14 _x17 t)
  exact c788 h _x8 h0 _x15 h13 h12 h10
theorem c16393 (_x20 : p false 4 6) (_x27 : p true 0 6) (_x10 : ¬ p false 1 5) (_x29 : ¬ p true 1 3) (_x14 : ¬ p false 2 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c16372 h t _x14 _x25 _x1)
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h5 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h7 : ¬ p false 0 3 := fun t => c228 h h5 t h2 h0 h3 _x20
  have h8 : p true 0 3 := Classical.byContradiction (fun t => c3 h h7 t)
  have h9 : ¬ p true 2 6 := fun t => c16376 h t _x20 _x27 _x10 _x29 _x14 _x25 _x1
  have h10 : p false 1 6 := Classical.byContradiction (fun t => c16384 h t h9 _x20 _x27 _x10 h2 _x14 _x25 _x1)
  have h11 : ¬ p false 3 5 := fun t => c16389 h t _x20 _x27 _x10 _x29 _x14 _x25 _x1
  have h12 : ¬ p false 3 6 := fun t => c16392 h t h11 _x20 _x10 h2 h3 _x14 h5 _x1
  have h13 : p true 3 6 := Classical.byContradiction (fun t => c18 h h12 t)
  have h14 : ¬ p true 2 3 := fun t => c287 h _x27 h6 h1 h4 t h13
  have h15 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h14)
  have h16 : ¬ p false 0 2 := fun t => c204 h h5 t h15 h2 h10 _x20
  have h17 : ¬ p false 2 4 := fun t => c16375 h h15 t h11 h10 h16 h7 _x10 h2 _x14 h5 _x1
  have h18 : ¬ p true 4 5 := fun t => c16390 h h15 t h16 h11 h10 h7 _x10 h2 _x14 h5 _x1
  have h19 : p true 2 4 := Classical.byContradiction (fun t => c13 h h17 t)
  have h20 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h18)
  have h21 : ¬ p true 3 4 := fun t => c61 h h8 h6 h1 h4 h19 t
  have h22 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h21)
  have h23 : ¬ p false 0 6 := fun t => c258 h t h5 h22 h2 h0 h3
  have h24 : ¬ p false 5 6 := fun t => c788 h h2 h0 h3 t h20 h22
  exact c1080 h _x1 h16 h7 h23 _x10 _x14 h11 h24
theorem c16394 (_x9 : p false 1 4) (_x18 : p false 3 6) (_x17 : p false 3 5) (_x13 : p false 2 4) (_x10 : ¬ p false 1 5) (_x8 : p false 1 3) (_x15 : p false 2 6) (_x14 : ¬ p false 2 5) (_x4 : p false 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 0 6 := fun t => c254 h t _x4 _x13 h0 _x8 _x18
  have h2 : ¬ p false 0 3 := fun t => c248 h _x4 t _x18 _x15 h0 _x9
  have h3 : ¬ p false 0 2 := fun t => c222 h _x4 t _x15 _x18 _x8 _x9
  have h4 : ¬ p false 4 5 := fun t => c780 h _x9 h0 _x15 _x18 _x17 t
  have h5 : ¬ p false 5 6 := fun t => c816 h _x9 _x8 _x17 t _x15 _x13
  exact c1079 h _x1 h3 h2 h1 _x10 _x14 h4 h5
theorem c16395 (_x24 : p true 0 3) (_x32 : p true 1 6) (_x28 : ¬ p true 1 2) (_x23 : ¬ p true 0 2) (_x36 : ¬ p true 2 6) (_x30 : p true 1 4) (_x26 : p true 0 5) (_x34 : ¬ p true 2 4) (_x41 : p true 4 6) (_x27 : p true 0 6) (_x31 : p true 1 5) (_x29 : ¬ p true 1 3) : False := by
  have h0 : ¬ p true 3 6 := fun t => c583 h _x26 _x24 t _x41 _x30 _x31
  have h1 : ¬ p true 3 5 := fun t => c571 h _x27 _x24 t _x31 _x30 _x41
  have h2 : ¬ p true 3 4 := fun t => c569 h _x26 _x24 t _x41 _x32 _x31
  exact c1452 h _x23 _x28 _x34 _x36 _x29 h2 h1 h0
theorem c16396 (_x37 : ¬ p true 3 4) (_x24 : ¬ p true 0 3) (_x28 : ¬ p true 1 2) (_x23 : ¬ p true 0 2) (_x36 : ¬ p true 2 6) (_x30 : p true 1 4) (_x26 : p true 0 5) (_x34 : ¬ p true 2 4) (_x41 : p true 4 6) (_x29 : ¬ p true 1 3) (_x22 : p true 0 1) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c1456 h _x23 _x28 _x34 _x36 _x24 _x29 _x37 t)
  have h1 : p true 3 6 := Classical.byContradiction (fun t => c1455 h _x23 _x28 _x34 _x36 _x24 _x29 _x37 t)
  exact c523 h _x26 _x22 _x30 _x41 h1 h0
theorem c16397 (_x32 : p true 1 6) (_x40 : p true 4 5) (_x28 : ¬ p true 1 2) (_x23 : ¬ p true 0 2) (_x36 : ¬ p true 2 6) (_x30 : p true 1 4) (_x26 : p true 0 5) (_x34 : ¬ p true 2 4) (_x41 : p true 4 6) (_x27 : p true 0 6) (_x31 : p true 1 5) (_x29 : ¬ p true 1 3) (_x22 : p true 0 1) : False := by
  have h0 : ¬ p true 0 3 := fun t => c16395 h t _x32 _x28 _x23 _x36 _x30 _x26 _x34 _x41 _x27 _x31 _x29
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c16396 h t h0 _x28 _x23 _x36 _x30 _x26 _x34 _x41 _x29 _x22)
  have h2 : ¬ p true 3 6 := fun t => c531 h _x27 _x22 _x31 _x40 h1 t
  have h3 : ¬ p true 3 5 := fun t => c543 h _x26 _x22 _x32 _x41 h1 t
  exact c1454 h _x23 _x28 _x34 _x36 h0 _x29 h3 h2
theorem c16398 (_x18 : p false 3 6) (_x17 : p false 3 5) (_x20 : ¬ p false 4 6) (_x27 : p true 0 6) (_x10 : ¬ p false 1 5) (_x29 : ¬ p true 1 3) (_x15 : p false 2 6) (_x14 : ¬ p false 2 5) (_x4 : p false 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h5 : ¬ p true 2 4 := fun t => c407 h _x27 h1 h2 h3 t h4
  have h6 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h5)
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h8 : ¬ p false 0 5 := fun t => c134 h t _x4 h6 h0 h7 _x17
  have h9 : p true 0 5 := Classical.byContradiction (fun t => c5 h h8 t)
  have h10 : ¬ p false 0 6 := fun t => c254 h t _x4 h6 h0 h7 _x18
  have h11 : ¬ p false 1 4 := fun t => c16394 h t _x18 _x17 h6 _x10 h7 _x15 _x14 _x4 _x1
  have h12 : p true 1 4 := Classical.byContradiction (fun t => c9 h h11 t)
  have h13 : ¬ p true 2 6 := fun t => c403 h h9 h1 h12 h4 t h3
  have h14 : ¬ p true 0 2 := fun t => c451 h _x27 t h3 h2 h12 h4
  have h15 : ¬ p true 1 2 := fun t => c495 h _x27 h9 h3 t h12 h4
  have h16 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h14)
  have h17 : ¬ p false 4 5 := fun t => c72 h _x4 h16 h0 h7 _x17 t
  have h18 : p true 4 5 := Classical.byContradiction (fun t => c19 h h17 t)
  have h19 : ¬ p true 1 6 := fun t => c16397 h t h18 h15 h14 h13 h12 h9 h5 h4 _x27 h2 _x29 h1
  have h20 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h19)
  have h21 : ¬ p false 0 3 := fun t => c232 h _x4 t h7 h20 _x15 h6
  have h22 : ¬ p false 3 4 := fun t => c198 h _x4 h16 h0 h20 _x18 t
  exact c1018 h _x1 h21 h8 h10 h11 h22 h17 _x20
theorem c16399 (_x36 : p true 2 6) (_x12 : p false 2 3) (_x18 : ¬ p false 3 6) (_x17 : p false 3 5) (_x13 : p false 2 4) (_x20 : ¬ p false 4 6) (_x10 : ¬ p false 1 5) (_x29 : ¬ p true 1 3) (_x15 : p false 2 6) (_x14 : ¬ p false 2 5) (_x25 : ¬ p true 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : ¬ p false 0 5 := fun t => c134 h t h2 _x13 h0 h3 _x17
  have h5 : p true 0 5 := Classical.byContradiction (fun t => c5 h h4 t)
  have h6 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h7 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h8 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h9 : ¬ p true 1 4 := fun t => c403 h h5 _x22 t h6 _x36 h8
  have h10 : ¬ p true 0 3 := fun t => c289 h t _x22 h7 h8 _x36 h1
  have h11 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h9)
  have h12 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h10)
  have h13 : ¬ p false 0 6 := fun t => c252 h t h2 h11 h3 _x12 _x15
  have h14 : ¬ p false 1 6 := fun t => c232 h h2 h12 h3 t _x15 _x13
  have h15 : p false 4 5 := Classical.byContradiction (fun t => c2391 h t _x10 _x14 _x13 _x20 _x18 h13 h3 h0 h14 h12 h2)
  have h16 : p true 1 6 := Classical.byContradiction (fun t => c11 h h14 t)
  have h17 : ¬ p false 0 2 := fun t => c76 h h12 t h0 h11 h15 _x17
  have h18 : p true 0 2 := Classical.byContradiction (fun t => c2 h h17 t)
  have h19 : ¬ p true 4 5 := fun t => c413 h h18 _x22 h7 t h6 _x36
  exact c16204 h h5 h6 h1 h18 h19 h16 h7 _x29 _x36 h8 _x25 _x22
theorem c16400 (_x19 : ¬ p false 4 5) (_x3 : p false 0 3) (_x11 : ¬ p false 1 6) (_x18 : ¬ p false 3 6) (_x20 : ¬ p false 4 6) (_x27 : p true 0 6) (_x10 : ¬ p false 1 5) (_x8 : p false 1 3) (_x15 : p false 2 6) (_x14 : ¬ p false 2 5) (_x4 : p false 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h5 : ¬ p true 2 4 := fun t => c407 h _x27 _x22 h2 h3 t h4
  have h6 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h5)
  have h7 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c2391 h _x19 _x10 _x14 h6 _x20 _x18 t _x8 h0 _x11 _x3 _x4)
  have h9 : ¬ p true 3 4 := fun t => c531 h _x27 _x22 h2 h7 t h1
  have h10 : ¬ p false 3 4 := fun t => c258 h h8 _x4 t _x8 h0 _x15
  exact c16 h h10 h9
theorem c16401 (_x3 : p false 0 3) (_x11 : ¬ p false 1 6) (_x18 : ¬ p false 3 6) (_x17 : p false 3 5) (_x20 : ¬ p false 4 6) (_x27 : p true 0 6) (_x10 : ¬ p false 1 5) (_x29 : ¬ p true 1 3) (_x15 : p false 2 6) (_x14 : ¬ p false 2 5) (_x25 : ¬ p true 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h4 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h5 : ¬ p true 2 3 := fun t => c287 h _x27 _x22 h3 h2 t h4
  have h6 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h7 : ¬ p true 2 4 := fun t => c407 h _x27 _x22 h3 h2 t h6
  have h8 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h7)
  have h9 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h10 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h11 : ¬ p false 5 6 := fun t => c696 h h10 _x3 _x17 t _x15 h8
  have h12 : p true 5 6 := Classical.byContradiction (fun t => c21 h h11 t)
  have h13 : p false 4 5 := Classical.byContradiction (fun t => c16400 h t _x3 _x11 _x18 _x20 _x27 _x10 h9 _x15 _x14 h10 _x22)
  have h14 : ¬ p false 0 2 := fun t => c72 h h10 t h0 h9 _x17 h13
  have h15 : p true 0 2 := Classical.byContradiction (fun t => c2 h h14 t)
  have h16 : ¬ p true 0 3 := fun t => c333 h t h15 h2 h3 h1 h4
  have h17 : ¬ p true 4 5 := fun t => c425 h h15 _x22 h1 h6 t h2
  have h18 : ¬ p true 3 5 := fun t => c305 h h15 _x22 h1 h4 t h2
  have h19 : ¬ p true 1 4 := fun t => c405 h h15 _x22 t h6 h12 h2
  exact c1661 h h16 _x29 h5 h18 _x25 h19 h7 h17
theorem c16402 (_x11 : ¬ p false 1 6) (_x18 : ¬ p false 3 6) (_x17 : p false 3 5) (_x20 : ¬ p false 4 6) (_x27 : p true 0 6) (_x10 : ¬ p false 1 5) (_x29 : ¬ p true 1 3) (_x15 : p false 2 6) (_x14 : ¬ p false 2 5) (_x25 : ¬ p true 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h4 : ¬ p true 2 4 := fun t => c407 h _x27 _x22 h1 h2 t h3
  have h5 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h4)
  have h6 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h7 : ¬ p true 2 3 := fun t => c287 h _x27 _x22 h1 h2 t h6
  have h8 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h7)
  have h9 : ¬ p true 2 6 := fun t => c16399 h t h8 _x18 _x17 h5 _x20 _x10 _x29 _x15 _x14 _x25 _x22
  have h10 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h11 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h12 : ¬ p false 0 5 := fun t => c134 h t h10 h5 h0 h11 _x17
  have h13 : p true 0 5 := Classical.byContradiction (fun t => c5 h h12 t)
  have h14 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h15 : ¬ p false 0 3 := fun t => c16401 h t _x11 _x18 _x17 _x20 _x27 _x10 _x29 _x15 _x14 _x25 _x22
  have h16 : p true 0 3 := Classical.byContradiction (fun t => c3 h h15 t)
  have h17 : ¬ p true 1 4 := fun t => c583 h h13 h16 h6 h3 t h1
  have h18 : ¬ p true 4 5 := fun t => c533 h h16 _x22 h1 t h3 h6
  have h19 : ¬ p true 3 4 := fun t => c569 h h13 h16 t h3 h14 h1
  have h20 : ¬ p true 0 2 := fun t => c333 h h16 t h2 h1 h14 h6
  have h21 : ¬ p true 1 2 := fun t => c367 h h13 h16 h6 h14 t h2
  exact c1506 h h20 h21 h7 h9 _x25 h17 h19 h18
theorem c16403 (_x17 : p false 3 5) (_x27 : p true 0 6) (_x10 : ¬ p false 1 5) (_x29 : ¬ p true 1 3) (_x14 : ¬ p false 2 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : ¬ p false 4 6 := fun t => c16393 h t _x27 _x10 _x29 _x14 _x25 _x1
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c20 h h3 t)
  have h5 : ¬ p true 2 4 := fun t => c407 h _x27 h0 h1 h2 t h4
  have h6 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h5)
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h8 : p false 2 6 := Classical.byContradiction (fun t => c16372 h t _x14 _x25 _x1)
  have h9 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h10 : ¬ p false 3 6 := fun t => c16398 h t _x17 h3 _x27 _x10 _x29 h8 _x14 h9 _x1
  have h11 : p true 3 6 := Classical.byContradiction (fun t => c18 h h10 t)
  have h12 : p false 1 6 := Classical.byContradiction (fun t => c16402 h t h10 _x17 h3 _x27 _x10 _x29 h8 _x14 _x25 h0)
  have h13 : ¬ p false 0 3 := fun t => c232 h h9 t h7 h12 h8 h6
  have h14 : ¬ p false 4 5 := fun t => c814 h h12 h7 _x17 t h6 h8
  have h15 : p true 0 3 := Classical.byContradiction (fun t => c3 h h13 t)
  have h16 : p true 4 5 := Classical.byContradiction (fun t => c19 h h14 t)
  exact c533 h h15 h0 h1 h16 h4 h11
theorem c16404 (_x36 : p true 2 6) (_x2 : p false 0 2) (_x30 : p true 1 4) (_x18 : p false 3 6) (_x16 : p false 3 4) (_x41 : p true 4 6) (_x27 : p true 0 6) (_x15 : p false 2 6) (_x35 : p true 2 5) (_x22 : p true 0 1) : False := by
  have h0 : ¬ p true 0 5 := fun t => c403 h t _x22 _x30 _x41 _x36 _x35
  have h1 : ¬ p true 4 5 := fun t => c399 h _x27 _x22 _x30 t _x35 _x36
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h0)
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h1)
  exact c658 h h2 _x2 _x15 _x18 _x16 h3
theorem c16405 (_x40 : p true 4 5) (_x36 : ¬ p true 2 6) (_x24 : ¬ p true 0 3) (_x23 : ¬ p true 0 2) (_x30 : p true 1 4) (_x37 : ¬ p true 3 4) (_x38 : p true 3 5) (_x34 : ¬ p true 2 4) (_x41 : p true 4 6) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x35 : p true 2 5) (_x22 : p true 0 1) : False := by
  have h0 : ¬ p true 1 2 := fun t => c387 h _x27 _x22 t _x35 _x40 _x41
  have h1 : ¬ p true 3 6 := fun t => c519 h _x27 _x22 _x30 _x40 _x38 t
  exact c1455 h _x23 h0 _x34 _x36 _x24 _x29 _x37 h1
theorem c16406 (_x3 : p false 0 3) (_x18 : p false 3 6) (_x38 : p true 3 5) (_x41 : p true 4 6) (_x27 : p true 0 6) (_x31 : p true 1 5) (_x29 : ¬ p true 1 3) (_x15 : p false 2 6) (_x35 : p true 2 5) (_x4 : p false 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 3 4 := fun t => c527 h _x27 _x22 _x31 _x38 t _x41
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h1)
  have h3 : ¬ p true 2 4 := fun t => c407 h _x27 _x22 _x31 _x35 t _x41
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h3)
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h6 : ¬ p false 1 4 := fun t => c248 h _x4 _x3 _x18 _x15 h0 t
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c9 h h6 t)
  have h8 : ¬ p true 0 2 := fun t => c451 h _x27 t _x35 _x31 h7 _x41
  have h9 : ¬ p true 0 3 := fun t => c571 h _x27 t _x38 _x31 h7 _x41
  have h10 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h8)
  have h11 : ¬ p true 2 6 := fun t => c16404 h t h10 h7 _x18 h2 _x41 _x27 _x15 _x35 _x22
  have h12 : ¬ p true 4 5 := fun t => c16405 h t h11 h9 h8 h7 h1 _x38 h3 _x41 _x27 _x29 _x35 _x22
  have h13 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h12)
  have h14 : ¬ p false 0 5 := fun t => c106 h t _x3 h5 h0 h4 h13
  have h15 : p true 0 5 := Classical.byContradiction (fun t => c5 h h14 t)
  have h16 : ¬ p true 1 2 := fun t => c495 h _x27 h15 _x35 t h7 _x41
  exact c16396 h h1 h9 h16 h8 h11 h7 h15 h3 _x41 _x29 _x22
theorem c16407 (_x18 : p false 3 6) (_x17 : ¬ p false 3 5) (_x41 : p true 4 6) (_x27 : p true 0 6) (_x10 : ¬ p false 1 5) (_x29 : ¬ p true 1 3) (_x15 : p false 2 6) (_x14 : ¬ p false 2 5) (_x4 : p false 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h4 : ¬ p true 2 4 := fun t => c407 h _x27 h1 h2 h3 t _x41
  have h5 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h4)
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h7 : ¬ p false 0 3 := fun t => c16406 h t _x18 h0 _x41 _x27 h2 _x29 _x15 h3 _x4 h1
  have h8 : p true 0 3 := Classical.byContradiction (fun t => c3 h h7 t)
  have h9 : p false 0 2 := Classical.byContradiction (fun t => c16391 h h5 t _x18 _x17 h7 _x10 h6 _x14 _x4 _x1)
  have h10 : ¬ p true 1 4 := fun t => c571 h _x27 h8 h0 h2 t _x41
  have h11 : ¬ p false 1 4 := fun t => c222 h _x4 h9 _x15 _x18 h6 t
  exact c9 h h11 h10
theorem c16408 (_x3 : p false 0 3) (_x18 : ¬ p false 3 6) (_x17 : ¬ p false 3 5) (_x20 : ¬ p false 4 6) (_x27 : p true 0 6) (_x10 : ¬ p false 1 5) (_x8 : p false 1 3) (_x15 : p false 2 6) (_x14 : ¬ p false 2 5) (_x4 : p false 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h4 : ¬ p true 3 4 := fun t => c527 h _x27 _x22 h1 h3 t h2
  have h5 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h4)
  have h6 : ¬ p false 0 6 := fun t => c258 h t _x4 h5 _x8 h0 _x15
  have h7 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h8 : ¬ p true 2 4 := fun t => c407 h _x27 _x22 h1 h7 t h2
  have h9 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h8)
  have h10 : ¬ p false 1 6 := fun t => c232 h _x4 _x3 _x8 t _x15 h9
  have h11 : p false 4 5 := Classical.byContradiction (fun t => c16400 h t _x3 h10 _x18 _x20 _x27 _x10 _x8 _x15 _x14 _x4 _x22)
  have h12 : p false 0 5 := Classical.byContradiction (fun t => c1884 h t _x10 _x14 _x17 h6 h10 _x18 _x20)
  exact c106 h h12 _x3 _x8 h0 h9 h11
theorem c16409 (_x27 : p true 0 6) (_x10 : ¬ p false 1 5) (_x29 : ¬ p true 1 3) (_x14 : ¬ p false 2 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c16372 h t _x14 _x25 _x1)
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h5 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h7 : ¬ p false 4 6 := fun t => c16393 h t _x27 _x10 _x29 _x14 _x25 _x1
  have h8 : p true 4 6 := Classical.byContradiction (fun t => c20 h h7 t)
  have h9 : ¬ p false 3 5 := fun t => c16403 h t _x27 _x10 _x29 _x14 _x25 _x1
  have h10 : p true 3 5 := Classical.byContradiction (fun t => c17 h h9 t)
  have h11 : ¬ p true 3 4 := fun t => c527 h _x27 h6 h1 h10 t h8
  have h12 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h11)
  have h13 : ¬ p false 0 6 := fun t => c258 h t h5 h12 h2 h0 h3
  have h14 : ¬ p false 3 6 := fun t => c16407 h t h9 h8 _x27 _x10 _x29 h3 _x14 h5 _x1
  have h15 : p true 3 6 := Classical.byContradiction (fun t => c18 h h14 t)
  have h16 : ¬ p true 2 3 := fun t => c287 h _x27 h6 h1 h4 t h15
  have h17 : ¬ p true 1 2 := fun t => c267 h _x27 h6 t h4 h10 h15
  have h18 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h16)
  have h19 : ¬ p false 0 3 := fun t => c16408 h t h14 h9 h7 _x27 _x10 h2 h3 _x14 h5 h6
  have h20 : p true 0 3 := Classical.byContradiction (fun t => c3 h h19 t)
  have h21 : ¬ p true 1 4 := fun t => c571 h _x27 h20 h10 h1 t h8
  have h22 : ¬ p true 2 6 := fun t => c289 h h20 h6 h1 h4 t h15
  have h23 : ¬ p true 4 5 := fun t => c533 h h20 h6 h1 t h8 h15
  have h24 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h21)
  have h25 : p true 0 2 := Classical.byContradiction (fun t => c1506 h t h17 h16 h22 _x25 h21 h11 h23)
  have h26 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h23)
  have h27 : ¬ p false 5 6 := fun t => c800 h h24 h2 h18 h3 t h26
  have h28 : ¬ p true 1 6 := fun t => c333 h h20 h25 h4 h1 t h15
  have h29 : p false 0 2 := Classical.byContradiction (fun t => c1080 h _x1 t h19 h13 _x10 _x14 h9 h27)
  have h30 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h28)
  exact c218 h h5 h29 h3 h30 h2 h12
theorem c16410 (_x17 : p false 3 5) (_x13 : p false 2 4) (_x20 : p false 4 6) (_x6 : p false 0 6) (_x8 : p false 1 3) (_x15 : p false 2 6) (_x14 : ¬ p false 2 5) (_x4 : p false 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 3 6 := fun t => c254 h _x6 _x4 _x13 h0 _x8 t
  have h2 : p true 3 6 := Classical.byContradiction (fun t => c18 h h1 t)
  have h3 : ¬ p false 0 3 := fun t => c228 h _x4 t _x8 h0 _x15 _x20
  have h4 : ¬ p false 3 4 := fun t => c258 h _x6 _x4 t _x8 h0 _x15
  have h5 : p true 3 4 := Classical.byContradiction (fun t => c16 h h4 t)
  have h6 : ¬ p false 4 5 := fun t => c784 h _x8 h0 _x15 _x20 t _x17
  have h7 : ¬ p false 0 5 := fun t => c134 h t _x4 _x13 h0 _x8 _x17
  have h8 : ¬ p false 5 6 := fun t => c764 h _x8 h0 _x13 _x20 t _x17
  have h9 : p true 4 5 := Classical.byContradiction (fun t => c19 h h6 t)
  have h10 : p true 0 5 := Classical.byContradiction (fun t => c5 h h7 t)
  have h11 : p false 2 3 := Classical.byContradiction (fun t => c1668 h h3 t h4 h1 h7 _x14 h6 h8)
  have h12 : ¬ p true 1 6 := fun t => c539 h h10 _x22 t h2 h5 h9
  have h13 : ¬ p false 1 6 := fun t => c256 h _x6 _x4 _x13 h11 _x8 t
  exact c11 h h13 h12
theorem c16411 (_x11 : ¬ p false 1 6) (_x17 : ¬ p false 3 5) (_x3 : ¬ p false 0 3) (_x6 : p false 0 6) (_x10 : ¬ p false 1 5) (_x8 : p false 1 3) (_x15 : p false 2 6) (_x35 : p true 2 5) (_x4 : p false 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : ¬ p false 3 4 := fun t => c258 h _x6 _x4 t _x8 h0 _x15
  have h3 : p true 3 4 := Classical.byContradiction (fun t => c16 h h2 t)
  have h4 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h5 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h6 : ¬ p true 2 4 := fun t => c61 h h5 h1 h4 _x35 t h3
  have h7 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h6)
  have h8 : ¬ p false 3 6 := fun t => c254 h _x6 _x4 h7 h0 _x8 t
  have h9 : p true 3 6 := Classical.byContradiction (fun t => c18 h h8 t)
  have h10 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h11 : p false 1 4 := Classical.byContradiction (fun t => c1218 h _x1 t _x10 _x11 _x3 h2 _x17 h8)
  have h12 : ¬ p false 2 3 := fun t => c252 h _x6 _x4 h11 _x8 t _x15
  have h13 : p true 2 3 := Classical.byContradiction (fun t => c12 h h12 t)
  have h14 : ¬ p true 5 6 := fun t => c307 h h5 h1 h10 t _x35 h13
  have h15 : ¬ p true 0 5 := fun t => c303 h t h1 h10 h9 h13 _x35
  have h16 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h14)
  have h17 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h15)
  exact c468 h h17 _x4 h11 h0 _x15 h16
theorem c16412 (_x19 : ¬ p false 4 5) (_x9 : p false 1 4) (_x12 : ¬ p false 2 3) (_x18 : ¬ p false 3 6) (_x13 : p false 2 4) (_x3 : ¬ p false 0 3) (_x16 : ¬ p false 3 4) (_x6 : p false 0 6) (_x10 : ¬ p false 1 5) (_x15 : p false 2 6) (_x14 : ¬ p false 2 5) (_x4 : p false 0 4) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c10491 h _x18 t _x19 _x10 _x15 _x9 _x16 _x12 _x14 _x13 _x6)
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c1671 h _x3 _x12 _x16 _x18 t _x10 _x14 _x19)
  exact c468 h h2 _x4 _x9 h0 _x15 h1
theorem c16413 (_x40 : p true 4 5) (_x12 : ¬ p false 2 3) (_x11 : p false 1 6) (_x18 : ¬ p false 3 6) (_x3 : ¬ p false 0 3) (_x20 : p false 4 6) (_x16 : ¬ p false 3 4) (_x6 : p false 0 6) (_x10 : ¬ p false 1 5) (_x15 : p false 2 6) (_x14 : ¬ p false 2 5) (_x4 : p false 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h2 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h4 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h5 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h6 : ¬ p true 2 4 := fun t => c61 h h5 _x22 h4 h3 t h2
  have h7 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h6)
  have h8 : ¬ p true 1 4 := fun t => c55 h h5 _x22 t _x40 h3 h1
  have h9 : ¬ p true 0 2 := fun t => c69 h t _x22 h4 _x40 h2 h1
  have h10 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h8)
  have h11 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h9)
  have h12 : p false 4 5 := Classical.byContradiction (fun t => c16412 h t h10 _x12 _x18 h7 _x3 _x16 _x6 _x10 _x15 _x14 _x4)
  have h13 : ¬ p false 5 6 := fun t => c440 h _x4 h11 h0 _x11 t h12
  have h14 : ¬ p false 0 5 := fun t => c498 h _x6 t h12 h10 h0 _x15
  exact c9605 h _x12 _x16 _x18 h14 h13 _x10 h0 _x14 h7 _x6 _x20
theorem c16414 (_x20 : p false 4 6) (_x27 : ¬ p true 0 6) (_x10 : ¬ p false 1 5) (_x8 : p false 1 3) (_x14 : ¬ p false 2 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c16372 h t _x14 _x25 _x1)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h4 : ¬ p false 3 4 := fun t => c258 h h3 h1 t _x8 h0 h2
  have h5 : p true 3 4 := Classical.byContradiction (fun t => c16 h h4 t)
  have h6 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h7 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h8 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h9 : ¬ p false 0 3 := fun t => c228 h h1 t _x8 h0 h2 _x20
  have h10 : p true 0 3 := Classical.byContradiction (fun t => c3 h h9 t)
  have h11 : ¬ p true 2 4 := fun t => c61 h h10 h8 h6 h7 t h5
  have h12 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h11)
  have h13 : ¬ p false 3 6 := fun t => c254 h h3 h1 h12 h0 _x8 t
  have h14 : p true 3 6 := Classical.byContradiction (fun t => c18 h h13 t)
  have h15 : ¬ p true 2 6 := fun t => c289 h h10 h8 h6 h7 t h14
  have h16 : ¬ p false 3 5 := fun t => c16410 h t h12 _x20 h3 _x8 h2 _x14 h1 h8
  have h17 : p false 1 6 := Classical.byContradiction (fun t => c16411 h t h16 h9 h3 _x10 _x8 h2 h7 h1 _x1)
  have h18 : ¬ p false 2 3 := fun t => c256 h h3 h1 h12 t _x8 h17
  have h19 : p true 2 3 := Classical.byContradiction (fun t => c12 h h18 t)
  have h20 : ¬ p true 4 5 := fun t => c16413 h t h18 h17 h13 h9 _x20 h4 h3 _x10 h2 _x14 h1 h8
  have h21 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h20)
  have h22 : ¬ p false 0 5 := fun t => c500 h h3 t h21 h12 h0 h17
  have h23 : p true 0 5 := Classical.byContradiction (fun t => c5 h h22 t)
  have h24 : p false 5 6 := Classical.byContradiction (fun t => c1670 h h9 h18 h4 h13 h22 _x10 _x14 t)
  have h25 : ¬ p true 1 6 := fun t => c303 h h23 h8 t h14 h19 h7
  have h26 : ¬ p true 1 4 := fun t => c51 h h23 h8 t h5 h19 h7
  have h27 : ¬ p false 0 2 := fun t => c440 h h1 t h0 h17 h24 h21
  have h28 : p true 5 6 := Classical.byContradiction (fun t => c1855 h _x25 h26 h11 h20 _x27 h25 h15 t)
  have h29 : p true 0 2 := Classical.byContradiction (fun t => c2 h h27 t)
  exact c297 h h29 h8 h6 h28 h14 h19
theorem c16415 (_x17 : p false 3 5) (_x9 : ¬ p false 1 4) (_x13 : ¬ p false 2 4) (_x20 : ¬ p false 4 6) (_x16 : ¬ p false 3 4) (_x27 : ¬ p true 0 6) (_x10 : ¬ p false 1 5) (_x29 : ¬ p true 1 3) (_x15 : p false 2 6) (_x14 : ¬ p false 2 5) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h2 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h4 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h6 : ¬ p true 0 3 := fun t => c61 h t _x22 h4 h3 h5 h2
  have h7 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h9 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h10 : ¬ p false 0 5 := fun t => c378 h h8 t _x17 h9 h0 _x15
  have h11 : p true 0 5 := Classical.byContradiction (fun t => c5 h h10 t)
  have h12 : p false 5 6 := Classical.byContradiction (fun t => c1765 h _x9 _x13 _x16 _x20 h10 _x10 _x14 t)
  have h13 : ¬ p true 2 6 := fun t => c403 h h11 _x22 h1 h7 t h3
  have h14 : ¬ p true 2 3 := fun t => c51 h h11 _x22 h1 h2 t h3
  have h15 : ¬ p true 1 6 := fun t => c423 h h11 _x22 t h7 h5 h3
  have h16 : ¬ p false 0 2 := fun t => c310 h h8 t h0 h9 _x17 h12
  have h17 : p true 0 2 := Classical.byContradiction (fun t => c2 h h16 t)
  have h18 : ¬ p true 5 6 := fun t => c405 h h17 _x22 h1 h7 t h3
  have h19 : ¬ p true 3 5 := fun t => c53 h h17 _x22 h1 h2 t h3
  exact c1755 h h6 _x29 h14 h19 _x27 h15 h13 h18
theorem c16416 (_x18 : p false 3 6) (_x20 : ¬ p false 4 6) (_x27 : ¬ p true 0 6) (_x10 : ¬ p false 1 5) (_x29 : ¬ p true 1 3) (_x15 : p false 2 6) (_x14 : ¬ p false 2 5) (_x4 : p false 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h3 : ¬ p false 3 4 := fun t => c258 h h2 _x4 t h1 h0 _x15
  have h4 : p true 3 4 := Classical.byContradiction (fun t => c16 h h3 t)
  have h5 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h6 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h7 : ¬ p false 2 4 := fun t => c254 h h2 _x4 t h0 h1 _x18
  have h8 : p true 2 4 := Classical.byContradiction (fun t => c13 h h7 t)
  have h9 : ¬ p true 0 3 := fun t => c61 h t _x22 h5 h6 h8 h4
  have h10 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h9)
  have h11 : ¬ p false 1 4 := fun t => c248 h _x4 h10 _x18 _x15 h0 t
  have h12 : ¬ p false 3 5 := fun t => c16415 h t h11 h7 _x20 h3 _x27 _x10 _x29 _x15 _x14 _x22
  have h13 : p false 0 5 := Classical.byContradiction (fun t => c1766 h h11 h7 h3 _x20 t _x10 _x14 h12)
  have h14 : p false 5 6 := Classical.byContradiction (fun t => c1762 h h11 h7 h3 _x20 _x10 _x14 h12 t)
  exact c348 h h13 h10 h1 h0 _x15 h14
theorem c16417 (_x24 : p true 0 3) (_x26 : p true 0 5) (_x39 : p true 3 6) (_x41 : p true 4 6) (_x37 : p true 3 4) (_x27 : ¬ p true 0 6) (_x31 : p true 1 5) (_x35 : p true 2 5) (_x25 : ¬ p true 0 4) (_x22 : p true 0 1) : False := by
  have h0 : ¬ p true 2 4 := fun t => c61 h _x24 _x22 _x31 _x35 t _x37
  have h1 : ¬ p true 5 6 := fun t => c537 h _x24 _x22 _x31 t _x41 _x37
  have h2 : ¬ p true 2 6 := fun t => c289 h _x24 _x22 _x31 _x35 t _x39
  have h3 : ¬ p true 4 5 := fun t => c533 h _x24 _x22 _x31 t _x41 _x39
  have h4 : ¬ p true 1 6 := fun t => c569 h _x26 _x24 _x37 _x41 t _x31
  have h5 : ¬ p true 1 4 := fun t => c583 h _x26 _x24 _x39 _x41 t _x31
  exact c1855 h _x25 h5 h0 h3 _x27 h4 h2 h1
theorem c16418 (_x13 : p false 2 4) (_x3 : p false 0 3) (_x17 : p false 3 5) (_x39 : p true 3 6) (_x6 : p false 0 6) (_x8 : p false 1 3) (_x15 : p false 2 6) (_x4 : p false 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 0 5 := fun t => c378 h _x6 t _x17 _x8 h0 _x15
  have h2 : p true 0 5 := Classical.byContradiction (fun t => c5 h h1 t)
  have h3 : ¬ p false 3 4 := fun t => c258 h _x6 _x4 t _x8 h0 _x15
  have h4 : p true 3 4 := Classical.byContradiction (fun t => c16 h h3 t)
  have h5 : ¬ p false 5 6 := fun t => c696 h _x4 _x3 _x17 t _x15 _x13
  have h6 : ¬ p false 1 4 := fun t => c230 h _x6 _x3 _x8 t _x13 _x15
  have h7 : p true 5 6 := Classical.byContradiction (fun t => c21 h h5 t)
  have h8 : p true 1 4 := Classical.byContradiction (fun t => c9 h h6 t)
  exact c517 h h2 _x22 h8 h4 _x39 h7
theorem c16419 (_x13 : ¬ p false 2 4) (_x17 : p false 3 5) (_x20 : ¬ p false 4 6) (_x27 : ¬ p true 0 6) (_x10 : ¬ p false 1 5) (_x29 : ¬ p true 1 3) (_x15 : p false 2 6) (_x14 : ¬ p false 2 5) (_x25 : ¬ p true 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h3 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h6 : ¬ p false 3 4 := fun t => c258 h h5 h3 t h4 h0 _x15
  have h7 : p true 3 4 := Classical.byContradiction (fun t => c16 h h6 t)
  have h8 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h9 : ¬ p false 3 6 := fun t => c16416 h t _x20 _x27 _x10 _x29 _x15 _x14 h3 _x22
  have h10 : p true 3 6 := Classical.byContradiction (fun t => c18 h h9 t)
  have h11 : ¬ p false 0 5 := fun t => c378 h h5 t _x17 h4 h0 _x15
  have h12 : p true 0 5 := Classical.byContradiction (fun t => c5 h h11 t)
  have h13 : ¬ p true 0 3 := fun t => c16417 h t h12 h10 h8 h7 _x27 h2 h1 _x25 _x22
  have h14 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h15 : p false 1 4 := Classical.byContradiction (fun t => c16415 h _x17 t _x13 _x20 h6 _x27 _x10 _x29 _x15 _x14 _x22)
  have h16 : ¬ p true 1 6 := fun t => c853 h t h2 h1 h14 h7 h10
  have h17 : ¬ p false 2 3 := fun t => c252 h h5 h3 h15 h4 t _x15
  have h18 : ¬ p false 5 6 := fun t => c586 h h5 h3 h15 h4 _x17 t
  have h19 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h16)
  have h20 : p true 2 3 := Classical.byContradiction (fun t => c12 h h17 t)
  have h21 : p true 5 6 := Classical.byContradiction (fun t => c21 h h18 t)
  have h22 : ¬ p true 1 2 := fun t => c14587 h _x22 h14 h19 h20 h12 h5 h3 h7 h4 t
  have h23 : ¬ p true 1 4 := fun t => c849 h h2 t h8 h10 h20 h1
  have h24 : ¬ p true 0 2 := fun t => c13399 h _x25 h23 t h21 h8 h7 h14 _x22 _x27 h10 h13
  exact c905 h h24 h13 _x25 _x27 h22 _x29 h23 h16
theorem c16420 (_x17 : p false 3 5) (_x20 : ¬ p false 4 6) (_x27 : ¬ p true 0 6) (_x10 : ¬ p false 1 5) (_x29 : ¬ p true 1 3) (_x15 : p false 2 6) (_x14 : ¬ p false 2 5) (_x25 : ¬ p true 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h2 : ¬ p false 3 6 := fun t => c16416 h t _x20 _x27 _x10 _x29 _x15 _x14 h1 _x22
  have h3 : p true 3 6 := Classical.byContradiction (fun t => c18 h h2 t)
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h7 : ¬ p false 3 4 := fun t => c258 h h6 h1 t h5 h0 _x15
  have h8 : p true 3 4 := Classical.byContradiction (fun t => c16 h h7 t)
  have h9 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h10 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h11 : ¬ p false 0 5 := fun t => c378 h h6 t _x17 h5 h0 _x15
  have h12 : p true 0 5 := Classical.byContradiction (fun t => c5 h h11 t)
  have h13 : ¬ p true 0 3 := fun t => c16417 h t h12 h3 h4 h8 _x27 h9 h10 _x25 _x22
  have h14 : p false 2 4 := Classical.byContradiction (fun t => c16419 h t _x17 _x20 _x27 _x10 _x29 _x15 _x14 _x25 _x22)
  have h15 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h13)
  exact c16418 h h14 h15 _x17 h3 h6 h5 _x15 h1 _x22
theorem c16421 (_x24 : p true 0 3) (_x3 : p false 0 3) (_x39 : p true 3 6) (_x41 : p true 4 6) (_x27 : ¬ p true 0 6) (_x31 : p true 1 5) (_x8 : p false 1 3) (_x15 : p false 2 6) (_x35 : p true 2 5) (_x25 : ¬ p true 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h3 : ¬ p false 3 4 := fun t => c258 h h2 h1 t _x8 h0 _x15
  have h4 : p true 3 4 := Classical.byContradiction (fun t => c16 h h3 t)
  have h5 : ¬ p true 5 6 := fun t => c537 h _x24 _x22 _x31 t _x41 h4
  have h6 : ¬ p true 0 5 := fun t => c16417 h _x24 t _x39 _x41 h4 _x27 _x31 _x35 _x25 _x22
  have h7 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h5)
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h6)
  exact c348 h h8 _x3 _x8 h0 _x15 h7
theorem c16422 (_x13 : p false 2 4) (_x3 : p false 0 3) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x41 : p true 4 6) (_x27 : ¬ p true 0 6) (_x31 : p true 1 5) (_x8 : p false 1 3) (_x15 : p false 2 6) (_x35 : p true 2 5) (_x25 : ¬ p true 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 0 3 := fun t => c16421 h t _x3 _x39 _x41 _x27 _x31 _x8 _x15 _x35 _x25 _x22
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h4 : ¬ p false 3 4 := fun t => c258 h h3 h2 t _x8 h0 _x15
  have h5 : p true 3 4 := Classical.byContradiction (fun t => c16 h h4 t)
  have h6 : ¬ p false 1 6 := fun t => c232 h h2 _x3 _x8 t _x15 _x13
  have h7 : ¬ p false 1 4 := fun t => c230 h h3 _x3 _x8 t _x13 _x15
  have h8 : p true 1 6 := Classical.byContradiction (fun t => c11 h h6 t)
  have h9 : p true 1 4 := Classical.byContradiction (fun t => c9 h h7 t)
  have h10 : ¬ p true 2 4 := fun t => c853 h h8 _x31 _x35 t h5 _x39
  have h11 : ¬ p true 2 3 := fun t => c851 h h8 _x31 _x35 t h5 _x41
  have h12 : ¬ p true 0 5 := fun t => c543 h t _x22 h8 _x41 h5 _x38
  have h13 : ¬ p true 1 2 := fun t => c767 h h8 t _x35 _x38 h5 _x41
  have h14 : ¬ p true 2 6 := fun t => c839 h h8 h9 h5 _x38 _x35 t
  exact c940 h h1 _x25 h12 _x27 h13 h11 h10 h14
theorem c16423 (_x3 : p false 0 3) (_x20 : ¬ p false 4 6) (_x27 : ¬ p true 0 6) (_x10 : ¬ p false 1 5) (_x29 : ¬ p true 1 3) (_x15 : p false 2 6) (_x14 : ¬ p false 2 5) (_x25 : ¬ p true 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 3 5 := fun t => c16420 h t _x20 _x27 _x10 _x29 _x15 _x14 _x25 _x22
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h h1 t)
  have h3 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h4 : ¬ p false 3 6 := fun t => c16416 h t _x20 _x27 _x10 _x29 _x15 _x14 h3 _x22
  have h5 : p true 3 6 := Classical.byContradiction (fun t => c18 h h4 t)
  have h6 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h9 : ¬ p false 3 4 := fun t => c258 h h8 h3 t h7 h0 _x15
  have h10 : p true 3 4 := Classical.byContradiction (fun t => c16 h h9 t)
  have h11 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h12 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h13 : ¬ p true 0 3 := fun t => c16421 h t _x3 h5 h6 _x27 h11 h7 _x15 h12 _x25 _x22
  have h14 : ¬ p false 2 4 := fun t => c16422 h t _x3 h2 h5 h6 _x27 h11 h7 _x15 h12 _x25 _x22
  have h15 : p true 2 4 := Classical.byContradiction (fun t => c13 h h14 t)
  have h16 : ¬ p true 1 6 := fun t => c853 h t h11 h12 h15 h10 h5
  have h17 : ¬ p true 0 2 := fun t => c65 h t _x22 h11 h2 h10 h15
  have h18 : ¬ p true 1 2 := fun t => c763 h h11 t h15 h6 h5 h2
  have h19 : p true 1 4 := Classical.byContradiction (fun t => c905 h h17 h13 _x25 _x27 h18 _x29 t h16)
  have h20 : ¬ p true 2 3 := fun t => c849 h h11 h19 h6 h5 t h12
  have h21 : ¬ p true 0 5 := fun t => c523 h t _x22 h19 h6 h5 h2
  have h22 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h20)
  have h23 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h21)
  have h24 : ¬ p false 1 4 := fun t => c252 h h8 h3 t h7 h22 _x15
  have h25 : ¬ p false 5 6 := fun t => c348 h h23 _x3 h7 h0 _x15 t
  exact c1762 h h24 h14 h9 _x20 _x10 _x14 h1 h25
theorem c16424 (_x10 : ¬ p false 1 5) (_x29 : ¬ p true 1 3) (_x14 : ¬ p false 2 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c16372 h t _x14 _x25 _x1)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h4 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h6 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h7 : ¬ p true 0 6 := fun t => c16409 h t _x10 _x29 _x14 _x25 _x1
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h7)
  have h9 : ¬ p false 3 4 := fun t => c258 h h8 h4 t h1 h0 h2
  have h10 : p true 3 4 := Classical.byContradiction (fun t => c16 h h9 t)
  have h11 : ¬ p false 4 6 := fun t => c16414 h t h7 _x10 h1 _x14 _x25 _x1
  have h12 : p true 4 6 := Classical.byContradiction (fun t => c20 h h11 t)
  have h13 : ¬ p false 3 6 := fun t => c16416 h t h11 h7 _x10 _x29 h2 _x14 h4 h5
  have h14 : p true 3 6 := Classical.byContradiction (fun t => c18 h h13 t)
  have h15 : ¬ p false 3 5 := fun t => c16420 h t h11 h7 _x10 _x29 h2 _x14 _x25 h5
  have h16 : ¬ p false 0 3 := fun t => c16423 h t h11 h7 _x10 _x29 h2 _x14 _x25 h5
  have h17 : p true 0 3 := Classical.byContradiction (fun t => c3 h h16 t)
  have h18 : p false 1 6 := Classical.byContradiction (fun t => c16411 h t h15 h16 h8 _x10 h1 h2 h3 h4 _x1)
  have h19 : ¬ p true 2 4 := fun t => c61 h h17 h5 h6 h3 t h10
  have h20 : ¬ p true 5 6 := fun t => c537 h h17 h5 h6 t h12 h10
  have h21 : ¬ p true 0 5 := fun t => c16417 h h17 t h14 h12 h10 h7 h6 h3 _x25 h5
  have h22 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h19)
  have h23 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h20)
  have h24 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h21)
  exact c476 h h24 h4 h22 h0 h18 h23
theorem c16425 (_x18 : p false 3 6) (_x17 : p false 3 5) (_x20 : p false 4 6) (_x27 : p true 0 6) (_x10 : p false 1 5) (_x29 : ¬ p true 1 3) (_x15 : p false 2 6) (_x35 : p true 2 5) (_x4 : p false 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 3 4 := fun t => c782 h _x10 h0 _x15 _x20 t _x17
  have h2 : p true 3 4 := Classical.byContradiction (fun t => c16 h h1 t)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h5 : ¬ p false 0 3 := fun t => c228 h _x4 t h4 h0 _x15 _x20
  have h6 : p true 0 3 := Classical.byContradiction (fun t => c3 h h5 t)
  have h7 : ¬ p false 4 5 := fun t => c784 h h4 h0 _x15 _x20 t _x17
  have h8 : p true 4 5 := Classical.byContradiction (fun t => c19 h h7 t)
  have h9 : ¬ p true 1 2 := fun t => c33 h h6 h3 t _x35 h8 h2
  have h10 : ¬ p true 2 6 := fun t => c687 h _x27 h6 h2 h8 _x35 t
  have h11 : ¬ p false 0 5 := fun t => c488 h t _x4 _x20 _x15 h0 _x10
  have h12 : p true 0 5 := Classical.byContradiction (fun t => c5 h h11 t)
  have h13 : ¬ p false 2 4 := fun t => c762 h _x10 h0 t _x20 _x18 _x17
  have h14 : ¬ p false 0 2 := fun t => c192 h _x4 t h0 h4 _x18 _x20
  have h15 : p true 2 4 := Classical.byContradiction (fun t => c13 h h13 t)
  have h16 : p false 1 4 := Classical.byContradiction (fun t => c1036 h _x1 h14 h5 h11 t h13 h1 h7)
  have h17 : ¬ p true 1 5 := fun t => c61 h h6 h3 t _x35 h15 h2
  have h18 : ¬ p true 3 6 := fun t => c733 h _x27 h12 _x35 h15 h2 t
  have h19 : ¬ p true 5 6 := fun t => c683 h _x27 h6 h2 h15 _x35 t
  have h20 : ¬ p false 2 3 := fun t => c846 h _x10 h16 _x20 _x15 t _x17
  have h21 : p true 2 3 := Classical.byContradiction (fun t => c12 h h20 t)
  have h22 : ¬ p true 4 6 := fun t => c675 h _x27 h6 h21 _x35 h8 t
  have h23 : ¬ p true 1 4 := fun t => c51 h h12 h3 t h2 h21 _x35
  exact c1387 h h9 _x29 h23 h17 h10 h18 h22 h19
theorem c16426 (_x17 : p false 3 5) (_x20 : p false 4 6) (_x27 : p true 0 6) (_x10 : p false 1 5) (_x29 : ¬ p true 1 3) (_x15 : p false 2 6) (_x14 : ¬ p false 2 5) (_x4 : p false 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 0 5 := fun t => c488 h t _x4 _x20 _x15 h0 _x10
  have h2 : p true 0 5 := Classical.byContradiction (fun t => c5 h h1 t)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : ¬ p false 0 3 := fun t => c228 h _x4 t h3 h0 _x15 _x20
  have h5 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h7 : ¬ p false 4 5 := fun t => c784 h h3 h0 _x15 _x20 t _x17
  have h8 : ¬ p false 3 4 := fun t => c782 h _x10 h0 _x15 _x20 t _x17
  have h9 : p true 4 5 := Classical.byContradiction (fun t => c19 h h7 t)
  have h10 : p true 3 4 := Classical.byContradiction (fun t => c16 h h8 t)
  have h11 : ¬ p false 3 6 := fun t => c16425 h t _x17 _x20 _x27 _x10 _x29 _x15 h5 _x4 _x1
  have h12 : p true 3 6 := Classical.byContradiction (fun t => c18 h h11 t)
  have h13 : ¬ p true 2 4 := fun t => c733 h _x27 h2 h5 t h10 h12
  have h14 : ¬ p true 1 6 := fun t => c539 h h2 h6 t h12 h10 h9
  have h15 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h13)
  have h16 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h14)
  have h17 : ¬ p false 2 3 := fun t => c854 h h16 _x10 _x17 t h15 _x20
  have h18 : ¬ p false 5 6 := fun t => c764 h h3 h0 h15 _x20 t _x17
  exact c1668 h h4 h17 h8 h11 h1 _x14 h7 h18
theorem c16427 (_x16 : p false 3 4) (_x18 : p false 3 6) (_x20 : p false 4 6) (_x27 : p true 0 6) (_x10 : p false 1 5) (_x29 : ¬ p true 1 3) (_x15 : p false 2 6) (_x14 : ¬ p false 2 5) (_x4 : p false 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : ¬ p false 0 2 := fun t => c192 h _x4 t h0 h1 _x18 _x20
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c2 h h2 t)
  have h4 : ¬ p false 3 5 := fun t => c16426 h t _x20 _x27 _x10 _x29 _x15 _x14 _x4 _x1
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17 h h4 t)
  have h6 : ¬ p false 0 3 := fun t => c228 h _x4 t h1 h0 _x15 _x20
  have h7 : p true 0 3 := Classical.byContradiction (fun t => c3 h h6 t)
  have h8 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h9 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h10 : ¬ p false 0 6 := fun t => c258 h t _x4 _x16 h1 h0 _x15
  have h11 : ¬ p false 4 5 := fun t => c778 h _x10 h0 _x15 _x18 _x16 t
  have h12 : p false 5 6 := Classical.byContradiction (fun t => c1077 h _x1 h2 h6 h10 _x14 h4 h11 t)
  have h13 : p true 4 5 := Classical.byContradiction (fun t => c19 h h11 t)
  have h14 : ¬ p false 2 3 := fun t => c744 h _x10 h0 t _x16 _x20 h12
  have h15 : ¬ p false 2 4 := fun t => c804 h _x10 h1 _x16 t _x15 h12
  have h16 : ¬ p true 3 6 := fun t => c6083 h h1 _x10 h12 _x15 h0 t _x16 h3 h5 _x27
  have h17 : p true 2 3 := Classical.byContradiction (fun t => c12 h h14 t)
  have h18 : p true 2 4 := Classical.byContradiction (fun t => c13 h h15 t)
  have h19 : ¬ p true 4 6 := fun t => c675 h _x27 h7 h17 h8 h13 t
  have h20 : ¬ p true 5 6 := fun t => c671 h _x27 h7 h17 h18 h13 t
  have h21 : ¬ p true 1 4 := fun t => c55 h h7 h9 t h13 h8 h17
  have h22 : ¬ p true 1 5 := fun t => c67 h h7 h9 t h13 h18 h17
  have h23 : ¬ p true 1 2 := fun t => c29 h h7 h9 t h18 h13 h5
  have h24 : ¬ p true 2 6 := fun t => c695 h _x27 h7 h5 h13 h18 t
  exact c1387 h h23 _x29 h21 h22 h24 h16 h19 h20
theorem c16428 (_x31 : p true 1 5) (_x37 : p true 3 4) (_x2 : ¬ p false 0 2) (_x18 : p false 3 6) (_x17 : ¬ p false 3 5) (_x3 : ¬ p false 0 3) (_x10 : p false 1 5) (_x8 : p false 1 3) (_x15 : p false 2 6) (_x14 : ¬ p false 2 5) (_x4 : p false 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h5 : ¬ p true 1 4 := fun t => c53 h h3 h1 t _x37 h2 h4
  have h6 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h5)
  have h7 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h8 : ¬ p true 2 4 := fun t => c61 h h7 h1 _x31 h4 t _x37
  have h9 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h8)
  have h10 : ¬ p false 0 6 := fun t => c254 h t _x4 h9 h0 _x8 _x18
  have h11 : ¬ p false 4 5 := fun t => c818 h _x10 _x8 _x18 _x15 h9 t
  have h12 : p false 5 6 := Classical.byContradiction (fun t => c1077 h _x1 _x2 _x3 h10 _x14 _x17 h11 t)
  have h13 : p true 4 5 := Classical.byContradiction (fun t => c19 h h11 t)
  have h14 : ¬ p false 2 3 := fun t => c828 h _x10 h6 h9 t _x18 h12
  have h15 : ¬ p true 2 3 := fun t => c69 h h3 h1 _x31 h13 _x37 t
  exact c12 h h14 h15
theorem c16429 (_x13 : p false 2 4) (_x18 : p false 3 6) (_x20 : p false 4 6) (_x27 : p true 0 6) (_x10 : p false 1 5) (_x29 : ¬ p true 1 3) (_x15 : p false 2 6) (_x14 : ¬ p false 2 5) (_x4 : p false 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : ¬ p false 0 3 := fun t => c228 h _x4 t h1 h0 _x15 _x20
  have h3 : ¬ p false 3 5 := fun t => c16426 h t _x20 _x27 _x10 _x29 _x15 _x14 _x4 _x1
  have h4 : ¬ p false 0 2 := fun t => c192 h _x4 t h0 h1 _x18 _x20
  have h5 : ¬ p false 3 4 := fun t => c16427 h t _x18 _x20 _x27 _x10 _x29 _x15 _x14 _x4 _x1
  have h6 : p true 3 4 := Classical.byContradiction (fun t => c16 h h5 t)
  have h7 : ¬ p true 1 5 := fun t => c16428 h t h6 h4 _x18 h3 h2 _x10 h1 _x15 _x14 _x4 _x1
  have h8 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h9 : p true 3 5 := Classical.byContradiction (fun t => c17 h h3 t)
  have h10 : p true 0 2 := Classical.byContradiction (fun t => c2 h h4 t)
  have h11 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h12 : ¬ p true 1 4 := fun t => c53 h h10 h8 t h6 h9 h11
  have h13 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h12)
  have h14 : ¬ p true 4 6 := fun t => c647 h _x27 h10 h11 h9 h6 t
  have h15 : p true 0 3 := Classical.byContradiction (fun t => c3 h h2 t)
  have h16 : ¬ p false 0 6 := fun t => c254 h t _x4 _x13 h0 h1 _x18
  have h17 : ¬ p false 4 5 := fun t => c818 h _x10 h1 _x18 _x15 _x13 t
  have h18 : p false 5 6 := Classical.byContradiction (fun t => c1077 h _x1 h4 h2 h16 _x14 h3 h17 t)
  have h19 : p true 4 5 := Classical.byContradiction (fun t => c19 h h17 t)
  have h20 : ¬ p false 2 3 := fun t => c828 h _x10 h13 _x13 t _x18 h18
  have h21 : ¬ p true 2 6 := fun t => c687 h _x27 h15 h6 h19 h11 t
  have h22 : ¬ p true 1 2 := fun t => c33 h h15 h8 t h11 h19 h6
  have h23 : ¬ p true 3 6 := fun t => c651 h _x27 h10 h11 h19 h6 t
  have h24 : p true 2 3 := Classical.byContradiction (fun t => c12 h h20 t)
  have h25 : p true 5 6 := Classical.byContradiction (fun t => c1387 h h22 _x29 h12 h7 h21 h23 h14 t)
  exact c623 h _x27 h10 h24 h6 h19 h25
theorem c16430 (_x18 : p false 3 6) (_x20 : p false 4 6) (_x27 : p true 0 6) (_x10 : p false 1 5) (_x29 : ¬ p true 1 3) (_x15 : p false 2 6) (_x14 : ¬ p false 2 5) (_x4 : p false 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 3 5 := fun t => c16426 h t _x20 _x27 _x10 _x29 _x15 _x14 _x4 _x1
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h h1 t)
  have h3 : ¬ p false 0 5 := fun t => c488 h t _x4 _x20 _x15 h0 _x10
  have h4 : p true 0 5 := Classical.byContradiction (fun t => c5 h h3 t)
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h6 : ¬ p false 0 3 := fun t => c228 h _x4 t h5 h0 _x15 _x20
  have h7 : p true 0 3 := Classical.byContradiction (fun t => c3 h h6 t)
  have h8 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h9 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h10 : ¬ p false 0 2 := fun t => c192 h _x4 t h0 h5 _x18 _x20
  have h11 : p true 0 2 := Classical.byContradiction (fun t => c2 h h10 t)
  have h12 : ¬ p false 3 4 := fun t => c16427 h t _x18 _x20 _x27 _x10 _x29 _x15 _x14 _x4 _x1
  have h13 : p true 3 4 := Classical.byContradiction (fun t => c16 h h12 t)
  have h14 : ¬ p true 4 6 := fun t => c647 h _x27 h11 h8 h2 h13 t
  have h15 : ¬ p true 1 4 := fun t => c53 h h11 h9 t h13 h2 h8
  have h16 : ¬ p true 1 5 := fun t => c16428 h t h13 h10 _x18 h1 h6 _x10 h5 _x15 _x14 _x4 _x1
  have h17 : ¬ p false 2 4 := fun t => c16429 h t _x18 _x20 _x27 _x10 _x29 _x15 _x14 _x4 _x1
  have h18 : p true 2 4 := Classical.byContradiction (fun t => c13 h h17 t)
  have h19 : ¬ p true 3 6 := fun t => c733 h _x27 h4 h8 h18 h13 t
  have h20 : ¬ p true 5 6 := fun t => c683 h _x27 h7 h13 h18 h8 t
  have h21 : ¬ p true 2 6 := fun t => c737 h _x27 h4 h2 h13 h18 t
  have h22 : ¬ p true 1 2 := fun t => c27 h h4 h9 t h18 h13 h2
  exact c1387 h h22 _x29 h15 h16 h21 h19 h14 h20
theorem c16431 (_x31 : p true 1 5) (_x37 : ¬ p true 3 4) (_x20 : p false 4 6) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x14 : ¬ p false 2 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c16372 h t _x14 _x25 _x1)
  have h4 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h5 : ¬ p false 0 6 := fun t => c258 h t h1 h4 h2 h0 h3
  have h6 : p false 1 5 := Classical.byContradiction (fun t => c16424 h t _x29 _x14 _x25 _x1)
  have h7 : ¬ p false 3 6 := fun t => c16430 h t _x20 _x27 h6 _x29 h3 _x14 h1 _x1
  have h8 : p true 3 6 := Classical.byContradiction (fun t => c18 h h7 t)
  have h9 : ¬ p false 3 5 := fun t => c16426 h t _x20 _x27 h6 _x29 h3 _x14 h1 _x1
  have h10 : ¬ p false 0 5 := fun t => c488 h t h1 _x20 h3 h0 h6
  have h11 : p true 0 5 := Classical.byContradiction (fun t => c5 h h10 t)
  have h12 : ¬ p false 0 3 := fun t => c228 h h1 t h2 h0 h3 _x20
  have h13 : p true 0 3 := Classical.byContradiction (fun t => c3 h h12 t)
  have h14 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h15 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h16 : ¬ p true 2 6 := fun t => c289 h h13 h15 _x31 h14 t h8
  have h17 : ¬ p true 2 3 := fun t => c287 h _x27 h15 _x31 h14 t h8
  have h18 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h17)
  have h19 : ¬ p false 4 5 := fun t => c798 h h6 h2 h18 h3 _x20 t
  have h20 : ¬ p false 5 6 := fun t => c744 h h6 h0 h18 h4 _x20 t
  have h21 : p true 4 5 := Classical.byContradiction (fun t => c19 h h19 t)
  have h22 : p false 0 2 := Classical.byContradiction (fun t => c1077 h _x1 t h12 h5 _x14 h9 h19 h20)
  have h23 : ¬ p true 1 6 := fun t => c16377 h h8 _x37 h11 h21 h17 t h16 h13 _x31 h14 _x25 h15
  have h24 : ¬ p false 1 6 := fun t => c218 h h1 h22 h3 t h2 h4
  exact c11 h h24 h23
theorem c16432 (_x41 : ¬ p true 4 6) (_x34 : ¬ p true 2 4) (_x31 : ¬ p true 1 5) (_x37 : ¬ p true 3 4) (_x28 : ¬ p true 1 2) (_x39 : p true 3 6) (_x38 : p true 3 5) (_x26 : p true 0 5) (_x24 : p true 0 3) (_x29 : ¬ p true 1 3) (_x35 : p true 2 5) (_x25 : ¬ p true 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p true 1 6 := Classical.byContradiction (fun t => c1290 h _x28 _x29 _x31 t _x25 _x34 _x37 _x41)
  have h1 : ¬ p true 0 2 := fun t => c305 h t _x22 h0 _x39 _x38 _x35
  have h2 : ¬ p true 2 6 := fun t => c301 h _x24 _x22 h0 t _x35 _x38
  have h3 : ¬ p true 2 3 := fun t => c303 h _x26 _x22 h0 _x39 t _x35
  have h4 : ¬ p true 4 5 := fun t => c13369 h _x28 _x38 _x39 _x22 _x24 _x41 _x35 t _x26 h0
  exact c1503 h h1 _x28 h3 h2 _x25 _x37 h4 _x41
theorem c16433 (_x40 : p true 4 5) (_x41 : p true 4 6) (_x16 : p false 3 4) (_x39 : p true 3 6) (_x38 : p true 3 5) (_x24 : p true 0 3) (_x8 : p false 1 3) (_x15 : p false 2 6) (_x35 : p true 2 5) (_x4 : p false 0 4) (_x22 : p true 0 1) : False := by
  have h0 : ¬ p true 1 6 := fun t => c545 h _x24 _x22 t _x41 _x40 _x38
  have h1 : ¬ p true 0 2 := fun t => c653 h _x24 t _x35 _x40 _x41 _x39
  have h2 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h0)
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h1)
  exact c218 h _x4 h3 _x15 h2 _x8 _x16
theorem c16434 (_x34 : ¬ p true 2 4) (_x31 : ¬ p true 1 5) (_x37 : ¬ p true 3 4) (_x28 : ¬ p true 1 2) (_x39 : p true 3 6) (_x38 : p true 3 5) (_x20 : p false 4 6) (_x10 : p false 1 5) (_x29 : ¬ p true 1 3) (_x15 : p false 2 6) (_x35 : p true 2 5) (_x25 : ¬ p true 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h3 : ¬ p false 0 5 := fun t => c488 h t h2 _x20 _x15 h0 _x10
  have h4 : p true 0 5 := Classical.byContradiction (fun t => c5 h h3 t)
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h6 : ¬ p false 0 3 := fun t => c228 h h2 t h5 h0 _x15 _x20
  have h7 : p true 0 3 := Classical.byContradiction (fun t => c3 h h6 t)
  have h8 : p true 4 6 := Classical.byContradiction (fun t => c16432 h t _x34 _x31 _x37 _x28 _x39 _x38 h4 h7 _x29 _x35 _x25 _x22)
  have h9 : ¬ p true 4 5 := fun t => c16433 h t h8 h1 _x39 _x38 h7 h5 _x15 _x35 h2 _x22
  have h10 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h9)
  have h11 : p true 1 6 := Classical.byContradiction (fun t => c1291 h _x28 _x29 _x31 t _x25 _x34 _x37 h9)
  have h12 : ¬ p false 2 3 := fun t => c798 h _x10 h5 t _x15 _x20 h10
  have h13 : ¬ p true 2 3 := fun t => c303 h h4 _x22 h11 _x39 t _x35
  exact c12 h h12 h13
theorem c16435 (_x40 : ¬ p true 4 5) (_x41 : ¬ p true 4 6) (_x31 : ¬ p true 1 5) (_x37 : ¬ p true 3 4) (_x28 : ¬ p true 1 2) (_x39 : p true 3 6) (_x20 : p false 4 6) (_x10 : p false 1 5) (_x29 : ¬ p true 1 3) (_x15 : p false 2 6) (_x35 : p true 2 5) (_x25 : ¬ p true 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h2 : ¬ p false 0 5 := fun t => c488 h t h1 _x20 _x15 h0 _x10
  have h3 : p true 0 5 := Classical.byContradiction (fun t => c5 h h2 t)
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h6 : p true 1 6 := Classical.byContradiction (fun t => c1288 h _x28 _x29 _x31 t _x25 _x37 _x40 _x41)
  have h7 : ¬ p false 2 3 := fun t => c798 h _x10 h4 t _x15 _x20 h5
  have h8 : ¬ p true 2 3 := fun t => c303 h h3 _x22 h6 _x39 t _x35
  exact c12 h h7 h8
theorem c16436 (_x37 : ¬ p true 3 4) (_x20 : p false 4 6) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x14 : ¬ p false 2 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c16372 h t _x14 _x25 _x1)
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c16424 h t _x29 _x14 _x25 _x1)
  have h4 : ¬ p false 3 5 := fun t => c16426 h t _x20 _x27 h3 _x29 h2 _x14 h1 _x1
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17 h h4 t)
  have h6 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h8 : ¬ p false 3 6 := fun t => c16430 h t _x20 _x27 h3 _x29 h2 _x14 h1 _x1
  have h9 : p true 3 6 := Classical.byContradiction (fun t => c18 h h8 t)
  have h10 : ¬ p true 1 2 := fun t => c267 h _x27 h7 t h6 h5 h9
  have h11 : ¬ p false 0 5 := fun t => c488 h t h1 _x20 h2 h0 h3
  have h12 : p true 0 5 := Classical.byContradiction (fun t => c5 h h11 t)
  have h13 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h14 : ¬ p false 0 3 := fun t => c228 h h1 t h13 h0 h2 _x20
  have h15 : p true 0 3 := Classical.byContradiction (fun t => c3 h h14 t)
  have h16 : ¬ p true 1 5 := fun t => c16431 h t _x37 _x20 _x27 _x29 _x14 _x25 _x1
  have h17 : p true 2 4 := Classical.byContradiction (fun t => c16434 h t h16 _x37 h10 h9 h5 _x20 h3 _x29 h2 h6 _x25 h7)
  have h18 : ¬ p true 4 6 := fun t => c691 h _x27 h15 h5 h6 h17 t
  have h19 : ¬ p true 1 4 := fun t => c49 h h15 h7 t h17 h6 h5
  have h20 : p true 4 5 := Classical.byContradiction (fun t => c16435 h t h18 h16 _x37 h10 h9 _x20 h3 _x29 h2 h6 _x25 h7)
  have h21 : ¬ p true 2 6 := fun t => c695 h _x27 h15 h5 h20 h17 t
  have h22 : ¬ p true 2 3 := fun t => c739 h _x27 h12 h20 h17 t h9
  have h23 : ¬ p true 0 2 := fun t => c639 h _x27 t h17 h20 h5 h9
  exact c1505 h h23 h10 h22 h21 _x25 h19 _x37 h18
theorem c16437 (_x31 : p true 1 5) (_x37 : p true 3 4) (_x39 : p true 3 6) (_x20 : p false 4 6) (_x27 : p true 0 6) (_x10 : p false 1 5) (_x8 : p false 1 3) (_x15 : p false 2 6) (_x35 : p true 2 5) (_x22 : p true 0 1) : False := by
  have h0 : ¬ p true 4 5 := fun t => c531 h _x27 _x22 _x31 t _x37 _x39
  have h1 : ¬ p true 2 3 := fun t => c287 h _x27 _x22 _x31 _x35 t _x39
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h0)
  have h3 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h1)
  exact c798 h _x10 _x8 h3 _x15 _x20 h2
theorem c16438 (_x40 : p true 4 5) (_x37 : p true 3 4) (_x18 : ¬ p false 3 6) (_x20 : p false 4 6) (_x27 : p true 0 6) (_x10 : p false 1 5) (_x8 : p false 1 3) (_x15 : p false 2 6) (_x14 : ¬ p false 2 5) (_x4 : p false 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h2 : ¬ p false 0 5 := fun t => c488 h t _x4 _x20 _x15 h0 _x10
  have h3 : p true 0 5 := Classical.byContradiction (fun t => c5 h h2 t)
  have h4 : ¬ p false 0 3 := fun t => c228 h _x4 t _x8 h0 _x15 _x20
  have h5 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h6 : ¬ p true 0 2 := fun t => c651 h _x27 t h5 _x40 _x37 h1
  have h7 : ¬ p true 1 6 := fun t => c539 h h3 _x22 t h1 _x37 _x40
  have h8 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h6)
  have h9 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h7)
  have h10 : ¬ p false 5 6 := fun t => c436 h _x4 h8 h0 _x10 t _x20
  have h11 : ¬ p false 3 4 := fun t => c218 h _x4 h8 _x15 h9 _x8 t
  have h12 : ¬ p false 2 3 := fun t => c204 h _x4 h8 t _x8 h9 _x20
  have h13 : ¬ p false 4 5 := fun t => c460 h _x4 h8 _x15 h9 _x10 t
  exact c1668 h h4 h12 h11 _x18 h2 _x14 h13 h10
theorem c16439 (_x20 : p false 4 6) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x14 : ¬ p false 2 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c16424 h t _x29 _x14 _x25 _x1)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c16372 h t _x14 _x25 _x1)
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h5 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h7 : ¬ p false 0 5 := fun t => c488 h t h5 _x20 h3 h0 h1
  have h8 : p true 0 5 := Classical.byContradiction (fun t => c5 h h7 t)
  have h9 : ¬ p false 3 5 := fun t => c16426 h t _x20 _x27 h1 _x29 h3 _x14 h5 _x1
  have h10 : p true 3 5 := Classical.byContradiction (fun t => c17 h h9 t)
  have h11 : ¬ p false 3 6 := fun t => c16430 h t _x20 _x27 h1 _x29 h3 _x14 h5 _x1
  have h12 : p true 3 6 := Classical.byContradiction (fun t => c18 h h11 t)
  have h13 : ¬ p true 1 2 := fun t => c267 h _x27 h6 t h4 h10 h12
  have h14 : p true 3 4 := Classical.byContradiction (fun t => c16436 h t _x20 _x27 _x29 _x14 _x25 _x1)
  have h15 : ¬ p true 2 4 := fun t => c733 h _x27 h8 h4 t h14 h12
  have h16 : ¬ p true 1 5 := fun t => c16437 h t h14 h12 _x20 _x27 h1 h2 h3 h4 h6
  have h17 : ¬ p true 4 5 := fun t => c16438 h t h14 h11 _x20 _x27 h1 h2 h3 _x14 h5 h6
  have h18 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h17)
  have h19 : ¬ p false 2 3 := fun t => c798 h h1 h2 t h3 _x20 h18
  have h20 : p true 2 3 := Classical.byContradiction (fun t => c12 h h19 t)
  have h21 : ¬ p true 4 6 := fun t => c731 h _x27 h8 h4 h20 h14 t
  have h22 : ¬ p true 1 6 := fun t => c303 h h8 h6 t h12 h20 h4
  exact c1289 h h13 _x29 h16 h22 _x25 h15 h17 h21
theorem c16440 (_x3 : p false 0 3) (_x18 : p false 3 6) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x27 : p true 0 6) (_x10 : p false 1 5) (_x29 : ¬ p true 1 3) (_x15 : p false 2 6) (_x35 : p true 2 5) (_x4 : p false 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 2 4 := fun t => c407 h _x27 _x22 _x31 _x35 t _x41
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h1)
  have h3 : ¬ p false 3 5 := fun t => c126 h _x4 _x3 t _x10 h0 h2
  have h4 : ¬ p true 3 5 := fun t => c16406 h _x3 _x18 t _x41 _x27 _x31 _x29 _x15 _x35 _x4 _x22
  exact c17 h h3 h4
theorem c16441 (_x17 : p false 3 5) (_x18 : p false 3 6) (_x42 : p true 5 6) (_x13 : p false 2 4) (_x16 : p false 3 4) (_x41 : p true 4 6) (_x10 : p false 1 5) (_x15 : p false 2 6) (_x35 : p true 2 5) (_x4 : p false 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 0 2 := fun t => c78 h _x4 t h0 _x10 _x17 _x16
  have h2 : ¬ p false 1 4 := fun t => c832 h _x10 t _x13 _x15 _x18 _x17
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c2 h h1 t)
  have h4 : p true 1 4 := Classical.byContradiction (fun t => c9 h h2 t)
  exact c405 h h3 _x22 h4 _x41 _x42 _x35
theorem c16442 (_x18 : p false 3 6) (_x31 : p true 1 5) (_x16 : p false 3 4) (_x41 : p true 4 6) (_x27 : p true 0 6) (_x10 : p false 1 5) (_x29 : ¬ p true 1 3) (_x15 : p false 2 6) (_x14 : ¬ p false 2 5) (_x4 : p false 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h4 : ¬ p true 2 4 := fun t => c407 h _x27 h2 _x31 h3 t _x41
  have h5 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h4)
  have h6 : ¬ p false 5 6 := fun t => c804 h _x10 h1 _x16 h5 _x15 t
  have h7 : p true 5 6 := Classical.byContradiction (fun t => c21 h h6 t)
  have h8 : ¬ p false 0 6 := fun t => c258 h t _x4 _x16 h1 h0 _x15
  have h9 : ¬ p false 4 5 := fun t => c778 h _x10 h0 _x15 _x18 _x16 t
  have h10 : p true 4 5 := Classical.byContradiction (fun t => c19 h h9 t)
  have h11 : ¬ p false 0 3 := fun t => c16440 h t _x18 _x31 _x41 _x27 _x10 _x29 _x15 h3 _x4 h2
  have h12 : p true 0 3 := Classical.byContradiction (fun t => c3 h h11 t)
  have h13 : ¬ p false 3 5 := fun t => c16441 h t _x18 h7 h5 _x16 _x41 _x10 _x15 h3 _x4 h2
  have h14 : p true 3 5 := Classical.byContradiction (fun t => c17 h h13 t)
  have h15 : p false 0 2 := Classical.byContradiction (fun t => c1077 h _x1 t h11 h8 _x14 h13 h9 h6)
  have h16 : ¬ p true 1 6 := fun t => c545 h h12 h2 t _x41 h10 h14
  have h17 : ¬ p false 1 6 := fun t => c198 h _x4 h15 h0 t _x18 _x16
  exact c11 h h17 h16
theorem c16443 (_x17 : p false 3 5) (_x5 : ¬ p false 0 5) (_x18 : ¬ p false 3 6) (_x21 : ¬ p false 5 6) (_x13 : p false 2 4) (_x16 : p false 3 4) (_x20 : ¬ p false 4 6) (_x10 : p false 1 5) (_x15 : p false 2 6) (_x4 : p false 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 0 3 := fun t => c126 h _x4 t _x17 _x10 h0 _x13
  have h2 : ¬ p false 0 2 := fun t => c78 h _x4 t h0 _x10 _x17 _x16
  have h3 : ¬ p false 1 6 := fun t => c856 h t _x10 _x17 _x16 _x13 _x15
  exact c1128 h _x1 h2 h1 _x5 h3 _x18 _x20 _x21
theorem c16444 (_x3 : p false 0 3) (_x17 : ¬ p false 3 5) (_x5 : ¬ p false 0 5) (_x12 : p false 2 3) (_x18 : ¬ p false 3 6) (_x13 : p false 2 4) (_x6 : ¬ p false 0 6) (_x20 : ¬ p false 4 6) (_x10 : p false 1 5) (_x8 : p false 1 3) (_x15 : p false 2 6) (_x14 : ¬ p false 2 5) (_x4 : p false 0 4) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 4 5 := fun t => c116 h _x4 _x3 _x12 h0 _x10 t
  have h2 : ¬ p false 1 6 := fun t => c232 h _x4 _x3 _x8 t _x15 _x13
  exact c1869 h _x5 _x14 _x17 h1 _x6 h2 _x18 _x20
theorem c16445 (_x31 : p true 1 5) (_x37 : ¬ p true 3 4) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x14 : ¬ p false 2 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c16372 h t _x14 _x25 _x1)
  have h4 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h5 : ¬ p false 0 6 := fun t => c258 h t h1 h4 h2 h0 h3
  have h6 : ¬ p false 4 6 := fun t => c16439 h t _x27 _x29 _x14 _x25 _x1
  have h7 : p true 4 6 := Classical.byContradiction (fun t => c20 h h6 t)
  have h8 : p false 1 5 := Classical.byContradiction (fun t => c16424 h t _x29 _x14 _x25 _x1)
  have h9 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h10 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h11 : ¬ p true 2 4 := fun t => c407 h _x27 h10 _x31 h9 t h7
  have h12 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h11)
  have h13 : ¬ p false 5 6 := fun t => c804 h h8 h2 h4 h12 h3 t
  have h14 : ¬ p false 3 6 := fun t => c16442 h t _x31 h4 h7 _x27 h8 _x29 h3 _x14 h1 _x1
  have h15 : p true 3 6 := Classical.byContradiction (fun t => c18 h h14 t)
  have h16 : ¬ p true 2 3 := fun t => c287 h _x27 h10 _x31 h9 t h15
  have h17 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h16)
  have h18 : ¬ p false 0 5 := fun t => c140 h t h1 h4 h17 h0 h8
  have h19 : ¬ p false 3 5 := fun t => c16443 h t h18 h14 h13 h12 h4 h6 h8 h3 h1 _x1
  have h20 : p true 3 5 := Classical.byContradiction (fun t => c17 h h19 t)
  have h21 : ¬ p true 1 2 := fun t => c267 h _x27 h10 t h9 h20 h15
  have h22 : ¬ p false 0 3 := fun t => c16444 h t h19 h18 h17 h14 h12 h5 h6 h8 h2 h3 _x14 h1
  have h23 : p true 0 3 := Classical.byContradiction (fun t => c3 h h22 t)
  have h24 : ¬ p true 4 5 := fun t => c533 h h23 h10 _x31 t h7 h15
  have h25 : ¬ p true 2 6 := fun t => c289 h h23 h10 _x31 h9 t h15
  have h26 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h24)
  have h27 : p true 0 2 := Classical.byContradiction (fun t => c16383 h _x37 h24 t h21 h20 h16 h25 h23 _x27 _x31 _x25)
  have h28 : ¬ p false 1 6 := fun t => c860 h t h8 h26 h4 h17 h3
  have h29 : ¬ p true 1 6 := fun t => c333 h h23 h27 h9 _x31 t h15
  exact c11 h h28 h29
theorem c16446 (_x17 : p false 3 5) (_x18 : p false 3 6) (_x31 : ¬ p true 1 5) (_x6 : ¬ p false 0 6) (_x37 : ¬ p true 3 4) (_x20 : ¬ p false 4 6) (_x27 : p true 0 6) (_x10 : p false 1 5) (_x15 : p false 2 6) (_x35 : p true 2 5) (_x4 : p false 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h4 : ¬ p false 4 5 := fun t => c778 h _x10 h0 _x15 _x18 h3 t
  have h5 : p true 4 5 := Classical.byContradiction (fun t => c19 h h4 t)
  have h6 : ¬ p true 1 2 := fun t => c387 h _x27 h1 t _x35 h5 h2
  have h7 : ¬ p false 0 2 := fun t => c78 h _x4 t h0 _x10 _x17 h3
  have h8 : p true 0 2 := Classical.byContradiction (fun t => c2 h h7 t)
  have h9 : ¬ p true 1 6 := fun t => c425 h h8 h1 t h2 h5 _x35
  have h10 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h9)
  have h11 : ¬ p false 2 4 := fun t => c856 h h10 _x10 _x17 h3 t _x15
  have h12 : ¬ p false 0 5 := fun t => c600 h t _x4 h3 _x18 h10 _x10
  have h13 : p true 2 4 := Classical.byContradiction (fun t => c13 h h11 t)
  have h14 : p false 1 4 := Classical.byContradiction (fun t => c1024 h _x1 h7 h12 _x6 t h11 h4 _x20)
  have h15 : ¬ p false 0 3 := fun t => c248 h _x4 t _x18 _x15 h0 h14
  have h16 : ¬ p false 5 6 := fun t => c786 h h14 h0 _x15 t _x17 h3
  have h17 : p true 0 3 := Classical.byContradiction (fun t => c3 h h15 t)
  have h18 : p true 5 6 := Classical.byContradiction (fun t => c21 h h16 t)
  have h19 : ¬ p true 3 6 := fun t => c653 h h17 h8 _x35 h5 h2 t
  have h20 : ¬ p true 2 3 := fun t => c675 h _x27 h17 t _x35 h5 h2
  have h21 : ¬ p true 3 5 := fun t => c691 h _x27 h17 t _x35 h13 h2
  have h22 : ¬ p true 1 4 := fun t => c405 h h8 h1 t h2 h18 _x35
  exact c1237 h h6 h22 _x31 h9 h20 _x37 h21 h19
theorem c16447 (_x24 : p true 0 3) (_x30 : p true 1 4) (_x38 : p true 3 5) (_x16 : p false 3 4) (_x41 : p true 4 6) (_x27 : p true 0 6) (_x10 : p false 1 5) (_x8 : p false 1 3) (_x15 : p false 2 6) (_x35 : p true 2 5) (_x22 : p true 0 1) : False := by
  have h0 : ¬ p true 2 4 := fun t => c691 h _x27 _x24 _x38 _x35 t _x41
  have h1 : ¬ p true 5 6 := fun t => c525 h _x24 _x22 _x30 _x41 t _x38
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h0)
  have h3 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h1)
  exact c804 h _x10 _x8 _x16 h2 _x15 h3
theorem c16448 (_x34 : ¬ p true 2 4) (_x24 : ¬ p true 0 3) (_x30 : p true 1 4) (_x26 : p true 0 5) (_x28 : ¬ p true 1 2) (_x37 : ¬ p true 3 4) (_x41 : p true 4 6) (_x10 : p false 1 5) (_x29 : ¬ p true 1 3) (_x15 : p false 2 6) (_x35 : p true 2 5) (_x22 : p true 0 1) : False := by
  have h0 : ¬ p true 2 6 := fun t => c403 h _x26 _x22 _x30 _x41 t _x35
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h4 : p true 0 2 := Classical.byContradiction (fun t => c16396 h _x37 _x24 _x28 t h0 _x30 _x26 _x34 _x41 _x29 _x22)
  have h5 : ¬ p false 5 6 := fun t => c804 h _x10 h2 h1 h3 _x15 t
  have h6 : ¬ p true 5 6 := fun t => c405 h h4 _x22 _x30 _x41 t _x35
  exact c21 h h5 h6
theorem c16449 (_x3 : p false 0 3) (_x38 : p true 3 5) (_x18 : p false 3 6) (_x37 : ¬ p true 3 4) (_x41 : p true 4 6) (_x27 : p true 0 6) (_x10 : p false 1 5) (_x29 : ¬ p true 1 3) (_x15 : p false 2 6) (_x35 : p true 2 5) (_x4 : p false 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h3 : ¬ p false 4 5 := fun t => c778 h _x10 h0 _x15 _x18 h2 t
  have h4 : p true 4 5 := Classical.byContradiction (fun t => c19 h h3 t)
  have h5 : ¬ p true 1 2 := fun t => c387 h _x27 h1 t _x35 h4 _x41
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h7 : ¬ p false 0 5 := fun t => c368 h t _x3 _x18 _x15 h0 _x10
  have h8 : ¬ p false 1 4 := fun t => c248 h _x4 _x3 _x18 _x15 h0 t
  have h9 : p true 0 5 := Classical.byContradiction (fun t => c5 h h7 t)
  have h10 : p true 1 4 := Classical.byContradiction (fun t => c9 h h8 t)
  have h11 : ¬ p true 0 3 := fun t => c16447 h t h10 _x38 h2 _x41 _x27 _x10 h6 _x15 _x35 h1
  have h12 : p true 2 4 := Classical.byContradiction (fun t => c16448 h t h11 h10 h9 h5 _x37 _x41 _x10 _x29 _x15 _x35 h1)
  have h13 : ¬ p true 1 6 := fun t => c423 h h9 h1 t _x41 h12 _x35
  have h14 : ¬ p true 5 6 := fun t => c395 h _x27 h1 h10 h12 _x35 t
  have h15 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h13)
  have h16 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h14)
  have h17 : ¬ p false 2 4 := fun t => c232 h _x4 _x3 h6 h15 _x15 t
  have h18 : ¬ p false 0 2 := fun t => c198 h _x4 t h0 h15 _x18 h2
  exact c13791 h _x3 h18 h16 _x4 h3 h17 _x1 _x10 h7 _x15 _x27 h2 h6
theorem c16450 (_x18 : p false 3 6) (_x31 : ¬ p true 1 5) (_x37 : ¬ p true 3 4) (_x20 : ¬ p false 4 6) (_x27 : p true 0 6) (_x10 : p false 1 5) (_x29 : ¬ p true 1 3) (_x15 : p false 2 6) (_x14 : ¬ p false 2 5) (_x4 : p false 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h3 : ¬ p false 0 6 := fun t => c258 h t _x4 h2 h1 h0 _x15
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h5 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h7 : ¬ p false 4 5 := fun t => c778 h _x10 h0 _x15 _x18 h2 t
  have h8 : p true 4 5 := Classical.byContradiction (fun t => c19 h h7 t)
  have h9 : ¬ p false 3 5 := fun t => c16446 h t _x18 _x31 h3 _x37 _x20 _x27 _x10 _x15 h5 _x4 _x1
  have h10 : p true 3 5 := Classical.byContradiction (fun t => c17 h h9 t)
  have h11 : ¬ p false 0 3 := fun t => c16449 h t h10 _x18 _x37 h4 _x27 _x10 _x29 _x15 h5 _x4 _x1
  have h12 : p true 0 3 := Classical.byContradiction (fun t => c3 h h11 t)
  have h13 : ¬ p true 2 3 := fun t => c675 h _x27 h12 t h5 h8 h4
  have h14 : ¬ p true 2 4 := fun t => c691 h _x27 h12 h10 h5 t h4
  have h15 : ¬ p true 1 6 := fun t => c545 h h12 h6 t h4 h8 h10
  have h16 : ¬ p true 1 4 := fun t => c16447 h h12 t h10 h2 h4 _x27 _x10 h1 _x15 h5 h6
  have h17 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h13)
  have h18 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h14)
  have h19 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h15)
  have h20 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h16)
  have h21 : ¬ p false 5 6 := fun t => c828 h _x10 h20 h18 h17 _x18 t
  have h22 : ¬ p false 0 2 := fun t => c198 h _x4 t h0 h19 _x18 h2
  exact c1077 h _x1 h22 h11 h3 _x14 h9 h7 h21
theorem c16451 (_x5 : p false 0 5) (_x13 : ¬ p false 2 4) (_x3 : p false 0 3) (_x2 : ¬ p false 0 2) (_x18 : ¬ p false 3 6) (_x16 : p false 3 4) (_x20 : ¬ p false 4 6) (_x10 : p false 1 5) (_x8 : p false 1 3) (_x15 : p false 2 6) (_x14 : ¬ p false 2 5) (_x4 : p false 0 4) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 0 6 := fun t => c258 h t _x4 _x16 _x8 h0 _x15
  have h2 : ¬ p false 5 6 := fun t => c348 h _x5 _x3 _x8 h0 _x15 t
  have h3 : ¬ p false 2 3 := fun t => c140 h _x5 _x4 _x16 t h0 _x10
  exact c1568 h _x2 h3 _x13 _x14 h1 _x18 _x20 h2
theorem c16452 (_x21 : ¬ p false 5 6) (_x11 : p false 1 6) (_x13 : ¬ p false 2 4) (_x3 : p false 0 3) (_x2 : ¬ p false 0 2) (_x18 : ¬ p false 3 6) (_x6 : ¬ p false 0 6) (_x20 : ¬ p false 4 6) (_x15 : p false 2 6) (_x14 : ¬ p false 2 5) (_x4 : p false 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h4 : p false 2 3 := Classical.byContradiction (fun t => c1568 h _x2 t _x13 _x14 _x6 _x18 _x20 _x21)
  have h5 : ¬ p true 1 4 := fun t => c405 h h0 _x22 t h1 h3 h2
  have h6 : ¬ p false 1 4 := fun t => c240 h _x4 _x3 h4 _x15 _x11 t
  exact c9 h h6 h5
theorem c16453 (_x3 : p false 0 3) (_x17 : p false 3 5) (_x18 : ¬ p false 3 6) (_x16 : p false 3 4) (_x20 : ¬ p false 4 6) (_x27 : p true 0 6) (_x10 : p false 1 5) (_x8 : p false 1 3) (_x15 : p false 2 6) (_x14 : ¬ p false 2 5) (_x4 : p false 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 0 2 := fun t => c78 h _x4 t h0 _x10 _x17 _x16
  have h2 : ¬ p false 0 6 := fun t => c258 h t _x4 _x16 _x8 h0 _x15
  have h3 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h6 : ¬ p false 2 4 := fun t => c126 h _x4 _x3 _x17 _x10 h0 t
  have h7 : p true 2 4 := Classical.byContradiction (fun t => c13 h h6 t)
  have h8 : ¬ p false 0 5 := fun t => c16451 h t h6 _x3 h1 _x18 _x16 _x20 _x10 _x8 _x15 _x14 _x4
  have h9 : p true 0 5 := Classical.byContradiction (fun t => c5 h h8 t)
  have h10 : ¬ p true 1 6 := fun t => c423 h h9 h5 t h3 h7 h4
  have h11 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h10)
  have h12 : p false 5 6 := Classical.byContradiction (fun t => c16452 h t h11 h6 _x3 h1 _x18 h2 _x20 _x15 _x14 _x4 h5)
  have h13 : ¬ p false 4 5 := fun t => c788 h _x8 h0 _x15 h12 t _x16
  exact c13791 h _x3 h1 h12 _x4 h13 h6 _x1 _x10 h8 _x15 _x27 _x16 _x8
theorem c16454 (_x13 : p false 2 4) (_x21 : ¬ p false 5 6) (_x17 : p false 3 5) (_x18 : ¬ p false 3 6) (_x16 : p false 3 4) (_x20 : ¬ p false 4 6) (_x10 : p false 1 5) (_x8 : p false 1 3) (_x15 : p false 2 6) (_x4 : p false 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 0 5 := fun t => c134 h t _x4 _x13 h0 _x8 _x17
  exact c16443 h _x17 h1 _x18 _x21 _x13 _x16 _x20 _x10 _x15 _x4 _x1
theorem c16455 (_x17 : p false 3 5) (_x18 : ¬ p false 3 6) (_x16 : p false 3 4) (_x20 : ¬ p false 4 6) (_x27 : p true 0 6) (_x10 : p false 1 5) (_x8 : p false 1 3) (_x15 : p false 2 6) (_x14 : ¬ p false 2 5) (_x4 : p false 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h2 : ¬ p false 0 6 := fun t => c258 h t _x4 _x16 _x8 h0 _x15
  have h3 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h5 : ¬ p false 0 2 := fun t => c78 h _x4 t h0 _x10 _x17 _x16
  have h6 : p true 0 2 := Classical.byContradiction (fun t => c2 h h5 t)
  have h7 : ¬ p false 0 3 := fun t => c16453 h t _x17 _x18 _x16 _x20 _x27 _x10 _x8 _x15 _x14 _x4 _x1
  have h8 : p true 0 3 := Classical.byContradiction (fun t => c3 h h7 t)
  have h9 : ¬ p true 4 5 := fun t => c653 h h8 h6 h4 t h3 h1
  have h10 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h9)
  have h11 : ¬ p false 5 6 := fun t => c788 h _x8 h0 _x15 t h10 _x16
  have h12 : ¬ p false 2 4 := fun t => c16454 h t h11 _x17 _x18 _x16 _x20 _x10 _x8 _x15 _x4 _x1
  have h13 : p true 2 4 := Classical.byContradiction (fun t => c13 h h12 t)
  have h14 : p false 2 3 := Classical.byContradiction (fun t => c1568 h h5 t h12 _x14 h2 _x18 _x20 h11)
  have h15 : ¬ p true 0 5 := fun t => c703 h t h8 h1 h3 h13 h4
  have h16 : ¬ p false 0 5 := fun t => c140 h t _x4 _x16 h14 h0 _x10
  exact c5 h h16 h15
theorem c16456 (_x13 : p false 2 4) (_x3 : p false 0 3) (_x17 : ¬ p false 3 5) (_x18 : ¬ p false 3 6) (_x16 : p false 3 4) (_x20 : ¬ p false 4 6) (_x10 : p false 1 5) (_x8 : p false 1 3) (_x15 : p false 2 6) (_x14 : ¬ p false 2 5) (_x4 : p false 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h2 : ¬ p false 0 6 := fun t => c258 h t _x4 _x16 _x8 h0 _x15
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h4 : ¬ p false 1 6 := fun t => c232 h _x4 _x3 _x8 t _x15 _x13
  have h5 : ¬ p false 0 5 := fun t => c124 h t _x3 _x16 _x13 h0 _x10
  have h6 : p true 1 6 := Classical.byContradiction (fun t => c11 h h4 t)
  have h7 : p true 0 5 := Classical.byContradiction (fun t => c5 h h5 t)
  have h8 : ¬ p false 2 3 := fun t => c16444 h _x3 _x17 h5 t _x18 _x13 h2 _x20 _x10 _x8 _x15 _x14 _x4
  have h9 : ¬ p true 2 3 := fun t => c303 h h7 _x22 h6 h1 t h3
  exact c12 h h8 h9
theorem c16457 (_x26 : p true 0 5) (_x9 : p false 1 4) (_x34 : p true 2 4) (_x3 : p false 0 3) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x16 : p false 3 4) (_x41 : p true 4 6) (_x15 : p false 2 6) (_x35 : p true 2 5) (_x22 : p true 0 1) : False := by
  have h0 : ¬ p true 0 2 := fun t => c643 h _x26 t _x34 _x41 _x39 _x38
  have h1 : ¬ p true 1 6 := fun t => c423 h _x26 _x22 t _x41 _x34 _x35
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h0)
  have h3 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h1)
  exact c220 h _x3 h2 _x15 h3 _x9 _x16
theorem c16458 (_x30 : ¬ p true 1 4) (_x24 : ¬ p true 0 3) (_x13 : ¬ p false 2 4) (_x3 : p false 0 3) (_x28 : ¬ p true 1 2) (_x38 : p true 3 5) (_x18 : ¬ p false 3 6) (_x31 : ¬ p true 1 5) (_x16 : p false 3 4) (_x20 : ¬ p false 4 6) (_x10 : p false 1 5) (_x29 : ¬ p true 1 3) (_x15 : p false 2 6) (_x14 : ¬ p false 2 5) (_x25 : ¬ p true 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h1 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h5 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h6 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h7 : ¬ p true 0 5 := fun t => c16457 h t h6 h0 _x3 _x38 h1 _x16 h2 _x15 h4 _x22
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h7)
  have h9 : p true 0 2 := Classical.byContradiction (fun t => c911 h t _x24 _x25 h7 _x28 _x29 _x30 _x31)
  have h10 : p false 0 2 := Classical.byContradiction (fun t => c16451 h h8 _x13 _x3 t _x18 _x16 _x20 _x10 h3 _x15 _x14 h5)
  have h11 : ¬ p true 1 6 := fun t => c305 h h9 _x22 t h1 _x38 h4
  have h12 : ¬ p false 1 6 := fun t => c220 h _x3 h10 _x15 t h6 _x16
  exact c11 h h12 h11
theorem c16459 (_x3 : p false 0 3) (_x17 : ¬ p false 3 5) (_x18 : ¬ p false 3 6) (_x31 : ¬ p true 1 5) (_x37 : ¬ p true 3 4) (_x20 : ¬ p false 4 6) (_x27 : p true 0 6) (_x10 : p false 1 5) (_x29 : ¬ p true 1 3) (_x15 : p false 2 6) (_x14 : ¬ p false 2 5) (_x25 : ¬ p true 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : ¬ p true 1 2 := fun t => c267 h _x27 _x22 t h1 h2 h0
  have h4 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h5 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h7 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h8 : ¬ p false 2 4 := fun t => c16456 h t _x3 _x17 _x18 h4 _x20 _x10 h6 _x15 _x14 h7 _x22
  have h9 : p true 2 4 := Classical.byContradiction (fun t => c13 h h8 t)
  have h10 : ¬ p true 0 3 := fun t => c691 h _x27 t h2 h1 h9 h5
  have h11 : p true 1 4 := Classical.byContradiction (fun t => c16458 h t h10 h8 _x3 h3 h2 _x18 _x31 h4 _x20 _x10 _x29 _x15 _x14 _x25 _x22)
  have h12 : ¬ p true 4 5 := fun t => c519 h _x27 _x22 h11 t h2 h0
  have h13 : ¬ p true 0 5 := fun t => c523 h t _x22 h11 h5 h0 h2
  have h14 : ¬ p true 5 6 := fun t => c395 h _x27 _x22 h11 h9 h1 t
  have h15 : ¬ p true 2 3 := fun t => c167 h _x27 _x22 h11 h9 t h0
  exact c1709 h h10 _x29 h15 _x37 h13 _x31 h12 h14
theorem c16460 (_x37 : ¬ p true 3 4) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x14 : ¬ p false 2 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 4 6 := fun t => c16439 h t _x27 _x29 _x14 _x25 _x1
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c20 h h1 t)
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c16424 h t _x29 _x14 _x25 _x1)
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c16372 h t _x14 _x25 _x1)
  have h6 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h7 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h8 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h9 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h10 : ¬ p true 1 5 := fun t => c16445 h t _x37 _x27 _x29 _x14 _x25 _x1
  have h11 : ¬ p false 3 6 := fun t => c16450 h t h10 _x37 h1 _x27 h3 _x29 h5 _x14 h7 _x1
  have h12 : p true 3 6 := Classical.byContradiction (fun t => c18 h h11 t)
  have h13 : ¬ p false 3 5 := fun t => c16455 h t h11 h9 h1 _x27 h3 h4 h5 _x14 h7 _x1
  have h14 : p true 3 5 := Classical.byContradiction (fun t => c17 h h13 t)
  have h15 : ¬ p true 1 2 := fun t => c267 h _x27 h8 t h6 h14 h12
  have h16 : ¬ p false 0 3 := fun t => c16459 h t h13 h11 h10 _x37 h1 _x27 h3 _x29 h5 _x14 _x25 h8
  have h17 : p true 0 3 := Classical.byContradiction (fun t => c3 h h16 t)
  have h18 : ¬ p true 4 5 := fun t => c16433 h t h2 h9 h12 h14 h17 h4 h5 h6 h7 h8
  have h19 : ¬ p true 2 4 := fun t => c691 h _x27 h17 h14 h6 t h2
  have h20 : ¬ p true 1 4 := fun t => c16447 h h17 t h14 h9 h2 _x27 h3 h4 h5 h6 h8
  have h21 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h18)
  have h22 : p true 1 6 := Classical.byContradiction (fun t => c1291 h h15 _x29 h10 t _x25 h19 _x37 h18)
  have h23 : ¬ p false 5 6 := fun t => c788 h h4 h0 h5 t h21 h9
  have h24 : ¬ p true 0 2 := fun t => c305 h t h8 h22 h12 h14 h6
  have h25 : ¬ p true 2 6 := fun t => c301 h h17 h8 h22 t h6 h14
  have h26 : p true 5 6 := Classical.byContradiction (fun t => c21 h h23 t)
  have h27 : p true 2 3 := Classical.byContradiction (fun t => c1506 h h24 h15 t h25 _x25 h20 _x37 h18)
  exact c307 h h17 h8 h22 h26 h6 h27
theorem c16462 (_x3 : p false 0 3) (_x17 : p false 3 5) (_x18 : p false 3 6) (_x20 : ¬ p false 4 6) (_x10 : p false 1 5) (_x15 : p false 2 6) (_x35 : p true 2 5) (_x4 : p false 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : ¬ p false 0 5 := fun t => c368 h t _x3 _x18 _x15 h0 _x10
  have h4 : ¬ p false 1 4 := fun t => c248 h _x4 _x3 _x18 _x15 h0 t
  have h5 : ¬ p false 2 4 := fun t => c126 h _x4 _x3 _x17 _x10 h0 t
  have h6 : ¬ p false 0 6 := fun t => c362 h t _x3 _x17 _x10 h0 _x15
  have h7 : p true 0 5 := Classical.byContradiction (fun t => c5 h h3 t)
  have h8 : p true 2 4 := Classical.byContradiction (fun t => c13 h h5 t)
  have h9 : ¬ p true 1 6 := fun t => c423 h h7 h2 t h1 h8 _x35
  have h10 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h9)
  have h11 : ¬ p false 0 2 := fun t => c340 h _x3 t _x15 h10 _x10 _x17
  have h12 : ¬ p false 4 5 := fun t => c580 h _x4 _x3 _x18 h10 _x10 t
  exact c1024 h _x1 h11 h3 h6 h4 h5 h12 _x20
theorem c16463 (_x13 : p false 2 4) (_x17 : p false 3 5) (_x18 : p false 3 6) (_x20 : ¬ p false 4 6) (_x10 : p false 1 5) (_x8 : p false 1 3) (_x15 : p false 2 6) (_x35 : p true 2 5) (_x4 : p false 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 0 3 := fun t => c16462 h t _x17 _x18 _x20 _x10 _x15 _x35 _x4 _x1
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h4 : ¬ p false 0 6 := fun t => c254 h t _x4 _x13 h0 _x8 _x18
  have h5 : ¬ p false 1 4 := fun t => c832 h _x10 t _x13 _x15 _x18 _x17
  have h6 : ¬ p false 0 5 := fun t => c134 h t _x4 _x13 h0 _x8 _x17
  have h7 : ¬ p false 4 5 := fun t => c818 h _x10 _x8 _x18 _x15 _x13 t
  have h8 : p false 3 4 := Classical.byContradiction (fun t => c1018 h _x1 h1 h6 h4 h5 t h7 _x20)
  have h9 : ¬ p false 5 6 := fun t => c804 h _x10 _x8 h8 _x13 _x15 t
  have h10 : ¬ p true 5 6 := fun t => c16441 h _x17 _x18 t _x13 h8 h2 _x10 _x15 _x35 _x4 h3
  exact c21 h h9 h10
theorem c16464 (_x16 : p false 3 4) (_x21 : p false 5 6) (_x13 : ¬ p false 2 4) (_x3 : ¬ p false 0 3) (_x17 : p false 3 5) (_x18 : p false 3 6) (_x20 : ¬ p false 4 6) (_x10 : p false 1 5) (_x8 : p false 1 3) (_x15 : p false 2 6) (_x4 : p false 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 0 6 := fun t => c258 h t _x4 _x16 _x8 h0 _x15
  have h2 : ¬ p false 4 5 := fun t => c778 h _x10 h0 _x15 _x18 _x16 t
  have h3 : ¬ p false 0 2 := fun t => c78 h _x4 t h0 _x10 _x17 _x16
  have h4 : ¬ p false 1 4 := fun t => c786 h t h0 _x15 _x21 _x17 _x16
  exact c1029 h _x1 h3 _x3 h1 h4 _x13 h2 _x20
theorem c16465 (_x5 : ¬ p false 0 5) (_x12 : p false 2 3) (_x19 : ¬ p false 4 5) (_x16 : ¬ p false 3 4) (_x21 : p false 5 6) (_x13 : ¬ p false 2 4) (_x3 : ¬ p false 0 3) (_x20 : ¬ p false 4 6) (_x10 : p false 1 5) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c1017 h _x1 _x3 _x5 t _x13 _x16 _x19 _x20)
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c1032 h _x1 t _x3 _x5 _x13 _x16 _x19 _x20)
  exact c322 h h0 h1 _x12 _x8 _x10 _x21
theorem c16466 (_x5 : p false 0 5) (_x21 : p false 5 6) (_x13 : ¬ p false 2 4) (_x3 : ¬ p false 0 3) (_x17 : p false 3 5) (_x18 : p false 3 6) (_x20 : ¬ p false 4 6) (_x10 : p false 1 5) (_x8 : p false 1 3) (_x15 : p false 2 6) (_x4 : p false 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 3 4 := fun t => c16464 h t _x21 _x13 _x3 _x17 _x18 _x20 _x10 _x8 _x15 _x4 _x1
  have h2 : ¬ p false 0 6 := fun t => c378 h t _x5 _x17 _x8 h0 _x15
  have h3 : ¬ p false 0 2 := fun t => c342 h _x5 t _x15 _x18 _x8 _x10
  have h4 : ¬ p false 1 4 := fun t => c588 h _x5 _x4 t _x8 _x18 _x21
  exact c1030 h _x1 h3 _x3 h2 h4 _x13 h1 _x20
theorem c16467 (_x17 : p false 3 5) (_x18 : p false 3 6) (_x37 : p true 3 4) (_x20 : ¬ p false 4 6) (_x27 : p true 0 6) (_x10 : p false 1 5) (_x8 : p false 1 3) (_x15 : p false 2 6) (_x35 : p true 2 5) (_x4 : p false 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : ¬ p false 0 3 := fun t => c16462 h t _x17 _x18 _x20 _x10 _x15 _x35 _x4 _x1
  have h4 : p true 0 3 := Classical.byContradiction (fun t => c3 h h3 t)
  have h5 : ¬ p false 2 4 := fun t => c16463 h t _x17 _x18 _x20 _x10 _x8 _x15 _x35 _x4 _x1
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c13 h h5 t)
  have h7 : ¬ p true 5 6 := fun t => c683 h _x27 h4 _x37 h6 _x35 t
  have h8 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h7)
  have h9 : ¬ p false 3 4 := fun t => c16464 h t h8 h5 h3 _x17 _x18 _x20 _x10 _x8 _x15 _x4 _x1
  have h10 : ¬ p false 0 5 := fun t => c16466 h t h8 h5 h3 _x17 _x18 _x20 _x10 _x8 _x15 _x4 _x1
  have h11 : p true 0 5 := Classical.byContradiction (fun t => c5 h h10 t)
  have h12 : ¬ p true 1 6 := fun t => c423 h h11 h2 t h1 h6 _x35
  have h13 : ¬ p true 2 3 := fun t => c731 h _x27 h11 _x35 t _x37 h1
  have h14 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h12)
  have h15 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h13)
  have h16 : ¬ p false 4 5 := fun t => c13137 h h15 h14 h0 _x1 h8 _x17 t h3 _x10 _x18
  exact c16465 h h10 h15 h16 h9 h8 h5 h3 _x20 _x10 _x8 _x1
theorem c16468 (_x18 : p false 3 6) (_x37 : p true 3 4) (_x20 : ¬ p false 4 6) (_x27 : p true 0 6) (_x10 : p false 1 5) (_x8 : p false 1 3) (_x15 : p false 2 6) (_x35 : p true 2 5) (_x4 : p false 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : ¬ p false 3 5 := fun t => c16467 h t _x18 _x37 _x20 _x27 _x10 _x8 _x15 _x35 _x4 _x1
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h h3 t)
  have h5 : ¬ p true 0 2 := fun t => c647 h _x27 t _x35 h4 _x37 h1
  have h6 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h5)
  have h7 : ¬ p false 1 4 := fun t => c222 h _x4 h6 _x15 _x18 _x8 t
  have h8 : ¬ p false 0 5 := fun t => c342 h t h6 _x15 _x18 _x8 _x10
  have h9 : p true 1 4 := Classical.byContradiction (fun t => c9 h h7 t)
  have h10 : p true 0 5 := Classical.byContradiction (fun t => c5 h h8 t)
  have h11 : ¬ p true 2 3 := fun t => c51 h h10 h2 h9 _x37 t _x35
  have h12 : ¬ p true 5 6 := fun t => c515 h _x27 h2 h9 _x37 h4 t
  have h13 : ¬ p true 1 6 := fun t => c617 h _x27 h10 h4 _x37 h9 t
  have h14 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h11)
  have h15 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h12)
  have h16 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h13)
  have h17 : ¬ p false 4 5 := fun t => c84 h _x4 h6 h14 _x8 _x10 t
  have h18 : ¬ p false 0 6 := fun t => c322 h t h6 h14 _x8 _x10 h15
  have h19 : ¬ p false 0 3 := fun t => c316 h t h6 h0 _x10 h15 _x18
  have h20 : ¬ p false 3 4 := fun t => c198 h _x4 h6 h0 h16 _x18 t
  have h21 : ¬ p false 2 4 := fun t => c15189 h h14 _x4 h7 h20 t _x18 h16 h15 h17 _x1 h6 h19 _x8
  exact c1017 h _x1 h19 h8 h18 h21 h20 h17 _x20
theorem c16469 (_x3 : p false 0 3) (_x17 : p false 3 5) (_x18 : ¬ p false 3 6) (_x37 : p true 3 4) (_x20 : ¬ p false 4 6) (_x27 : p true 0 6) (_x10 : p false 1 5) (_x29 : ¬ p true 1 3) (_x15 : p false 2 6) (_x14 : ¬ p false 2 5) (_x25 : ¬ p true 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h5 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h6 : ¬ p false 2 4 := fun t => c126 h h5 _x3 _x17 _x10 h0 t
  have h7 : ¬ p false 0 6 := fun t => c362 h t _x3 _x17 _x10 h0 _x15
  have h8 : p true 2 4 := Classical.byContradiction (fun t => c13 h h6 t)
  have h9 : ¬ p true 1 5 := fun t => c407 h _x27 _x22 t h4 h8 h2
  have h10 : ¬ p true 1 2 := fun t => c147 h _x27 _x22 t h8 _x37 h1
  have h11 : ¬ p true 0 5 := fun t => c733 h _x27 t h4 h8 _x37 h1
  have h12 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h11)
  have h13 : ¬ p false 5 6 := fun t => c348 h h12 _x3 h3 h0 _x15 t
  have h14 : p true 5 6 := Classical.byContradiction (fun t => c21 h h13 t)
  have h15 : ¬ p true 0 3 := fun t => c683 h _x27 t _x37 h8 h4 h14
  have h16 : ¬ p true 1 4 := fun t => c395 h _x27 _x22 t h8 h4 h14
  have h17 : p true 0 2 := Classical.byContradiction (fun t => c911 h t h15 _x25 h11 h10 _x29 h16 h9)
  have h18 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h16)
  have h19 : ¬ p true 4 5 := fun t => c651 h _x27 h17 h4 t _x37 h1
  have h20 : ¬ p false 2 3 := fun t => c130 h h12 h5 h18 h0 t _x17
  have h21 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h19)
  have h22 : p false 0 2 := Classical.byContradiction (fun t => c1568 h t h20 h6 _x14 h7 _x18 _x20 h13)
  exact c72 h h5 h22 h0 h3 _x17 h21
theorem c16470 (_x42 : p true 5 6) (_x12 : p false 2 3) (_x26 : p true 0 5) (_x24 : p true 0 3) (_x17 : p false 3 5) (_x39 : p true 3 6) (_x37 : p true 3 4) (_x41 : p true 4 6) (_x10 : p false 1 5) (_x35 : p true 2 5) (_x4 : p false 0 4) (_x22 : p true 0 1) : False := by
  have h0 : ¬ p true 1 4 := fun t => c517 h _x26 _x22 t _x37 _x39 _x42
  have h1 : ¬ p true 0 2 := fun t => c657 h _x24 t _x35 _x42 _x41 _x37
  have h2 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h0)
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h1)
  exact c88 h _x4 h3 _x12 _x17 _x10 h2
theorem c16471 (_x13 : p false 2 4) (_x3 : ¬ p false 0 3) (_x16 : ¬ p false 3 4) (_x17 : p false 3 5) (_x37 : p true 3 4) (_x20 : ¬ p false 4 6) (_x27 : p true 0 6) (_x10 : p false 1 5) (_x8 : p false 1 3) (_x15 : p false 2 6) (_x35 : p true 2 5) (_x4 : p false 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h2 : ¬ p false 3 6 := fun t => c16468 h t _x37 _x20 _x27 _x10 _x8 _x15 _x35 _x4 _x1
  have h3 : p true 3 6 := Classical.byContradiction (fun t => c18 h h2 t)
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h6 : ¬ p false 0 5 := fun t => c134 h t _x4 _x13 h0 _x8 _x17
  have h7 : p true 0 5 := Classical.byContradiction (fun t => c5 h h6 t)
  have h8 : ¬ p true 2 3 := fun t => c731 h _x27 h7 _x35 t _x37 h4
  have h9 : ¬ p true 2 6 := fun t => c689 h h7 h1 _x37 h4 t _x35
  have h10 : ¬ p true 2 4 := fun t => c733 h _x27 h7 _x35 t _x37 h3
  have h11 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h8)
  have h12 : ¬ p true 5 6 := fun t => c16470 h t h11 h7 h1 _x17 h3 _x37 h4 _x10 _x35 _x4 h5
  have h13 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h12)
  have h14 : ¬ p false 0 6 := fun t => c706 h t _x4 _x13 h11 _x17 h13
  have h15 : ¬ p false 1 4 := fun t => c816 h t _x8 _x17 h13 _x15 _x13
  have h16 : p true 1 4 := Classical.byContradiction (fun t => c9 h h15 t)
  have h17 : p false 4 5 := Classical.byContradiction (fun t => c1018 h _x1 _x3 h6 h14 h15 _x16 t _x20)
  have h18 : ¬ p true 1 5 := fun t => c613 h _x27 h7 t h16 _x37 h3
  have h19 : ¬ p true 1 2 := fun t => c495 h _x27 h7 _x35 t h16 h4
  have h20 : ¬ p true 3 5 := fun t => c523 h h7 h5 h16 h4 h3 t
  have h21 : ¬ p false 0 2 := fun t => c72 h _x4 t h0 _x8 _x17 h17
  have h22 : p true 4 5 := Classical.byContradiction (fun t => c1537 h h19 h8 h10 h9 h18 h20 t h12)
  have h23 : p true 0 2 := Classical.byContradiction (fun t => c2 h h21 t)
  exact c651 h _x27 h23 _x35 h22 _x37 h3
theorem c16472 (_x17 : p false 3 5) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x14 : ¬ p false 2 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c16372 h t _x14 _x25 _x1)
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h5 : p false 1 5 := Classical.byContradiction (fun t => c16424 h t _x29 _x14 _x25 _x1)
  have h6 : ¬ p false 4 6 := fun t => c16439 h t _x27 _x29 _x14 _x25 _x1
  have h7 : p true 3 4 := Classical.byContradiction (fun t => c16460 h t _x27 _x29 _x14 _x25 _x1)
  have h8 : ¬ p false 3 6 := fun t => c16468 h t h7 h6 _x27 h5 h4 h3 h2 h1 _x1
  have h9 : p true 3 6 := Classical.byContradiction (fun t => c18 h h8 t)
  have h10 : p true 4 6 := Classical.byContradiction (fun t => c20 h h6 t)
  have h11 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h12 : ¬ p false 3 4 := fun t => c16455 h _x17 h8 t h6 _x27 h5 h4 h3 _x14 h1 _x1
  have h13 : ¬ p false 0 3 := fun t => c16469 h t _x17 h8 h7 h6 _x27 h5 _x29 h3 _x14 _x25 h11
  have h14 : p true 0 3 := Classical.byContradiction (fun t => c3 h h13 t)
  have h15 : ¬ p false 2 4 := fun t => c16471 h t h13 h12 _x17 h7 h6 _x27 h5 h4 h3 h2 h1 _x1
  have h16 : p true 2 4 := Classical.byContradiction (fun t => c13 h h15 t)
  have h17 : ¬ p true 1 5 := fun t => c407 h _x27 h11 t h2 h16 h10
  have h18 : ¬ p true 1 2 := fun t => c147 h _x27 h11 t h16 h7 h9
  have h19 : ¬ p true 0 5 := fun t => c733 h _x27 t h2 h16 h7 h9
  have h20 : ¬ p true 3 5 := fun t => c691 h _x27 h14 t h2 h16 h10
  have h21 : ¬ p true 5 6 := fun t => c683 h _x27 h14 h7 h16 h2 t
  have h22 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h19)
  have h23 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h21)
  have h24 : ¬ p false 0 6 := fun t => c378 h t h22 _x17 h4 h0 h3
  have h25 : ¬ p false 1 4 := fun t => c468 h h22 h1 t h0 h3 h23
  have h26 : p true 1 4 := Classical.byContradiction (fun t => c9 h h25 t)
  have h27 : p false 0 2 := Classical.byContradiction (fun t => c1030 h _x1 t h13 h24 h25 h15 h12 h6)
  have h28 : ¬ p true 2 3 := fun t => c167 h _x27 h11 h26 h16 t h9
  have h29 : ¬ p true 2 6 := fun t => c169 h h14 h11 h26 h16 t h9
  have h30 : ¬ p false 4 5 := fun t => c72 h h1 h27 h0 h4 _x17 t
  have h31 : p true 0 2 := Classical.byContradiction (fun t => c1555 h t h18 h28 h29 h19 h17 h20 h21)
  have h32 : p true 4 5 := Classical.byContradiction (fun t => c19 h h30 t)
  exact c651 h _x27 h31 h2 h32 h7 h9
theorem c16473 (_x3 : p false 0 3) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x37 : p true 3 4) (_x41 : p true 4 6) (_x27 : p true 0 6) (_x10 : p false 1 5) (_x29 : ¬ p true 1 3) (_x15 : p false 2 6) (_x35 : p true 2 5) (_x25 : ¬ p true 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 0 2 := fun t => c647 h _x27 t _x35 _x38 _x37 _x41
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h1)
  have h3 : ¬ p true 1 2 := fun t => c267 h _x27 _x22 t _x35 _x38 _x39
  have h4 : ¬ p true 1 5 := fun t => c527 h _x27 _x22 t _x38 _x37 _x41
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h6 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h7 : ¬ p false 5 6 := fun t => c344 h _x3 h2 _x15 t _x10 h5
  have h8 : p true 5 6 := Classical.byContradiction (fun t => c21 h h7 t)
  have h9 : ¬ p true 1 4 := fun t => c515 h _x27 _x22 t _x37 _x38 h8
  have h10 : ¬ p true 4 5 := fun t => c2332 h _x37 _x38 h8 _x41 t _x39
  have h11 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h10)
  have h12 : ¬ p false 2 3 := fun t => c116 h h6 _x3 t h0 _x10 h11
  have h13 : ¬ p false 2 4 := fun t => c96 h _x3 h2 t h11 _x10 h5
  have h14 : p true 2 3 := Classical.byContradiction (fun t => c12 h h12 t)
  have h15 : p true 2 4 := Classical.byContradiction (fun t => c13 h h13 t)
  have h16 : ¬ p true 0 5 := fun t => c731 h _x27 t _x35 h14 _x37 _x41
  have h17 : ¬ p true 0 3 := fun t => c691 h _x27 t _x38 _x35 h15 _x41
  exact c911 h h1 h17 _x25 h16 h3 _x29 h9 h4
theorem c16474 (_x42 : p true 5 6) (_x24 : p true 0 3) (_x2 : p false 0 2) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x37 : p true 3 4) (_x41 : p true 4 6) (_x10 : p false 1 5) (_x8 : p false 1 3) (_x15 : p false 2 6) (_x35 : p true 2 5) (_x4 : p false 0 4) (_x22 : p true 0 1) : False := by
  have h0 : ¬ p true 4 5 := fun t => c2332 h _x37 _x38 _x42 _x41 t _x39
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h0)
  have h2 : ¬ p false 1 6 := fun t => c460 h _x4 _x2 _x15 t _x10 h1
  have h3 : ¬ p false 2 3 := fun t => c84 h _x4 _x2 t _x8 _x10 h1
  have h4 : p true 1 6 := Classical.byContradiction (fun t => c11 h h2 t)
  have h5 : p true 2 3 := Classical.byContradiction (fun t => c12 h h3 t)
  exact c307 h _x24 _x22 h4 _x42 _x35 h5
theorem c16475 (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x14 : ¬ p false 2 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c16424 h t _x29 _x14 _x25 _x1)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c16372 h t _x14 _x25 _x1)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h4 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h6 : ¬ p false 4 6 := fun t => c16439 h t _x27 _x29 _x14 _x25 _x1
  have h7 : p true 4 6 := Classical.byContradiction (fun t => c20 h h6 t)
  have h8 : p true 3 4 := Classical.byContradiction (fun t => c16460 h t _x27 _x29 _x14 _x25 _x1)
  have h9 : ¬ p false 3 6 := fun t => c16468 h t h8 h6 _x27 h0 h1 h2 h3 h4 _x1
  have h10 : p true 3 6 := Classical.byContradiction (fun t => c18 h h9 t)
  have h11 : ¬ p false 3 5 := fun t => c16472 h t _x27 _x29 _x14 _x25 _x1
  have h12 : p true 3 5 := Classical.byContradiction (fun t => c17 h h11 t)
  have h13 : ¬ p true 1 5 := fun t => c527 h _x27 h5 t h12 h8 h7
  have h14 : ¬ p true 0 2 := fun t => c647 h _x27 t h3 h12 h8 h7
  have h15 : ¬ p true 1 2 := fun t => c267 h _x27 h5 t h3 h12 h10
  have h16 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h14)
  have h17 : ¬ p false 0 3 := fun t => c16473 h t h12 h10 h8 h7 _x27 h0 _x29 h2 h3 _x25 h5
  have h18 : p true 0 3 := Classical.byContradiction (fun t => c3 h h17 t)
  have h19 : ¬ p true 2 4 := fun t => c691 h _x27 h18 h12 h3 t h7
  have h20 : ¬ p true 5 6 := fun t => c16474 h t h18 h16 h12 h10 h8 h7 h0 h1 h2 h3 h4 h5
  have h21 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h20)
  have h22 : ¬ p false 1 4 := fun t => c464 h h4 h16 h2 h21 h0 t
  have h23 : p true 1 4 := Classical.byContradiction (fun t => c9 h h22 t)
  have h24 : ¬ p true 0 5 := fun t => c523 h t h5 h23 h7 h10 h12
  have h25 : ¬ p true 4 5 := fun t => c519 h _x27 h5 h23 t h12 h10
  have h26 : p true 2 6 := Classical.byContradiction (fun t => c1549 h h14 h15 h19 t h24 h13 h25 h20)
  have h27 : p true 2 3 := Classical.byContradiction (fun t => c1559 h h14 h15 t h19 h24 h13 h25 h20)
  exact c171 h _x27 h5 h23 h8 h27 h26
theorem c16476 (_x42 : p true 5 6) (_x41 : ¬ p true 4 6) (_x30 : ¬ p true 1 4) (_x31 : ¬ p true 1 5) (_x34 : p true 2 4) (_x23 : p true 0 2) (_x28 : ¬ p true 1 2) (_x24 : p true 0 3) (_x40 : p true 4 5) (_x37 : p true 3 4) (_x27 : ¬ p true 0 6) (_x29 : ¬ p true 1 3) : False := by
  have h0 : ¬ p true 2 6 := fun t => c669 h _x24 _x23 t _x42 _x40 _x37
  have h1 : ¬ p true 3 6 := fun t => c641 h _x24 _x23 _x34 _x40 _x42 t
  exact c1391 h _x28 _x29 _x30 _x31 _x27 h0 h1 _x41
end A5.SevenCert
