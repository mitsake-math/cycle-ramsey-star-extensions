import A5Seven024
namespace A5.SevenCert
variable {p : Coloring} (h : Bad p)
include h
theorem c5587 (_x5 : ¬ p false 0 5) (_x4 : p false 0 4) (_x35 : ¬ p true 2 5) (_x40 : ¬ p true 4 5) (_x18 : ¬ p false 3 6) (_x6 : ¬ p false 0 6) (_x31 : p true 1 5) (_x21 : p false 5 6) (_x41 : ¬ p true 4 6) (_x16 : ¬ p false 3 4) (_x19 : p false 4 5) (_x36 : ¬ p true 2 6) (_x7 : p false 1 2) (_x12 : p false 2 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h1 : ¬ p false 0 1 := fun t => c392 h _x4 t _x7 h0 _x21 _x19
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h4 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h5 : ¬ p true 1 2 := fun t => c315 h h3 _x23 t _x31 _x38 h4
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h7 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h8 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h9 : ¬ p true 1 4 := fun t => c613 h h3 h8 _x31 t h7 h4
  have h10 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h9)
  have h11 : ¬ p false 1 3 := fun t => c800 h h10 t _x12 h0 _x21 _x19
  have h12 : ¬ p false 3 5 := fun t => c748 h h10 _x7 _x12 t _x21 h6
  have h13 : p false 0 2 := Classical.byContradiction (fun t => c973 h h1 t _x5 _x6 h11 _x16 h12 _x18)
  have h14 : ¬ p false 1 6 := fun t => c456 h _x4 h13 h2 _x21 t h10
  have h15 : p true 1 6 := Classical.byContradiction (fun t => c11 h h14 t)
  have h16 : ¬ p true 0 4 := fun t => c599 h h3 t h7 _x38 _x31 h15
  have h17 : ¬ p true 2 3 := fun t => c327 h h3 _x23 t _x38 _x31 h15
  exact c1489 h h5 h17 _x35 _x36 h16 h9 _x40 _x41
theorem c5588 (_x4 : p false 0 4) (_x35 : ¬ p true 2 5) (_x40 : ¬ p true 4 5) (_x18 : ¬ p false 3 6) (_x6 : ¬ p false 0 6) (_x13 : p false 2 4) (_x10 : ¬ p false 1 5) (_x21 : p false 5 6) (_x41 : ¬ p true 4 6) (_x16 : ¬ p false 3 4) (_x19 : p false 4 5) (_x36 : ¬ p true 2 6) (_x7 : p false 1 2) (_x12 : p false 2 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h4 : ¬ p false 0 3 := fun t => c676 h _x4 t _x12 h0 _x21 h2
  have h5 : ¬ p false 0 1 := fun t => c392 h _x4 t _x7 h3 _x21 _x19
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c5587 h t _x4 _x35 _x40 _x18 _x6 h1 _x21 _x41 _x16 _x19 _x36 _x7 _x12 _x23 _x38)
  have h7 : ¬ p false 1 6 := fun t => c476 h h6 _x4 _x13 _x7 t _x21
  have h8 : ¬ p false 3 5 := fun t => c726 h h6 _x4 h2 h3 _x12 t
  have h9 : ¬ p false 1 4 := fun t => c468 h h6 _x4 t _x7 h3 _x21
  exact c1218 h h5 h9 _x10 h7 h4 _x16 h8 _x18
theorem c5589 (_x18 : ¬ p false 3 6) (_x6 : ¬ p false 0 6) (_x21 : p false 5 6) (_x16 : ¬ p false 3 4) (_x24 : p true 0 3) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c5504 h t _x24 _x12 _x29 _x23 _x38)
  have h2 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h3 : ¬ p false 1 5 := fun t => c5586 h t _x21 _x16 _x24 _x12 _x29 _x23 _x38
  have h4 : p true 1 5 := Classical.byContradiction (fun t => c10 h h3 t)
  have h5 : ¬ p true 2 4 := fun t => c65 h _x23 h1 h4 _x38 h2 t
  have h6 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h5)
  have h7 : ¬ p true 4 6 := fun t => c5577 h t _x16 _x24 _x12 _x29 _x23 _x38
  have h8 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h7)
  have h9 : p false 4 5 := Classical.byContradiction (fun t => c5560 h t _x24 _x12 _x29 _x23 _x38)
  have h10 : ¬ p true 2 6 := fun t => c5522 h t _x24 _x12 _x29 _x23 _x38
  have h11 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h10)
  have h12 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h13 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h14 : ¬ p true 4 5 := fun t => c531 h h0 h1 h4 t h2 h13
  have h15 : ¬ p true 2 5 := fun t => c331 h h0 _x23 t h4 _x29 h13
  have h16 : ¬ p false 0 4 := fun t => c5588 h t h15 h14 _x18 _x6 h6 h3 _x21 h7 _x16 h9 h10 h12 _x12 _x23 _x38
  have h17 : p true 0 4 := Classical.byContradiction (fun t => c4 h h16 t)
  have h18 : ¬ p true 1 6 := fun t => c599 h h0 h17 h2 _x38 h4 t
  have h19 : ¬ p true 1 4 := fun t => c591 h h0 h17 t h4 _x38 h13
  have h20 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h18)
  have h21 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h19)
  have h22 : ¬ p false 3 5 := fun t => c746 h h20 h12 _x12 t h9 h8
  have h23 : ¬ p false 1 3 := fun t => c790 h h20 t _x12 h6 h9 _x21
  have h24 : ¬ p false 0 5 := fun t => c5573 h h21 h16 t _x21 _x18 h20 h6 _x6 _x16 h9 h11 _x12
  exact c5571 h h16 h22 h21 h24 h23 _x21 _x18 _x6 _x16 h9 h11 h12
theorem c5590 (_x25 : p true 0 4) (_x35 : ¬ p true 2 5) (_x42 : ¬ p true 5 6) (_x30 : p true 1 4) (_x27 : p true 0 6) (_x34 : ¬ p true 2 4) (_x31 : p true 1 5) (_x41 : ¬ p true 4 6) (_x37 : p true 3 4) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 1 6 := fun t => c599 h _x27 _x25 _x37 _x38 _x31 t
  have h1 : ¬ p true 1 2 := fun t => c79 h _x25 _x23 t _x31 _x38 _x37
  have h2 : ¬ p true 3 6 := fun t => c591 h _x27 _x25 _x30 _x31 _x38 t
  have h3 : ¬ p true 2 3 := fun t => c89 h _x25 _x23 t _x38 _x31 _x30
  exact c1587 h h1 h3 _x34 _x35 h0 h2 _x41 _x42
theorem c5591 (_x6 : ¬ p false 0 6) (_x21 : p false 5 6) (_x16 : ¬ p false 3 4) (_x24 : p true 0 3) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c5504 h t _x24 _x12 _x29 _x23 _x38)
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h2 : ¬ p false 1 5 := fun t => c5586 h t _x21 _x16 _x24 _x12 _x29 _x23 _x38
  have h3 : p true 1 5 := Classical.byContradiction (fun t => c10 h h2 t)
  have h4 : ¬ p true 2 4 := fun t => c65 h _x23 h0 h3 _x38 h1 t
  have h5 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h4)
  have h6 : ¬ p true 4 6 := fun t => c5577 h t _x16 _x24 _x12 _x29 _x23 _x38
  have h7 : p false 4 5 := Classical.byContradiction (fun t => c5560 h t _x24 _x12 _x29 _x23 _x38)
  have h8 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h9 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h10 : p false 3 6 := Classical.byContradiction (fun t => c5589 h t _x6 _x21 _x16 _x24 _x12 _x29 _x23 _x38)
  have h11 : ¬ p false 1 4 := fun t => c752 h t h8 _x12 h10 _x21 h7
  have h12 : p true 1 4 := Classical.byContradiction (fun t => c9 h h11 t)
  have h13 : ¬ p true 5 6 := fun t => c563 h h9 _x24 h1 h12 h3 t
  have h14 : ¬ p true 2 5 := fun t => c53 h _x23 h0 h12 h1 _x38 t
  have h15 : ¬ p true 0 4 := fun t => c5590 h t h14 h13 h12 h9 h4 h3 h6 h1 _x23 _x38
  have h16 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h15)
  have h17 : ¬ p false 0 5 := fun t => c708 h t h16 h5 _x12 h10 _x21
  have h18 : p true 0 5 := Classical.byContradiction (fun t => c5 h h17 t)
  have h19 : ¬ p true 3 6 := fun t => c613 h h9 h18 h3 h12 h1 t
  have h20 : ¬ p true 1 6 := fun t => c617 h h9 h18 _x38 h1 h12 t
  have h21 : ¬ p true 2 3 := fun t => c87 h h18 _x23 t h1 h12 h3
  have h22 : ¬ p true 1 2 := fun t => c75 h h18 _x23 t h12 h1 _x38
  exact c1587 h h22 h21 h4 h14 h20 h19 h6 h13
theorem c5592 (_x18 : p false 3 6) (_x4 : p false 0 4) (_x6 : p false 0 6) (_x31 : p true 1 5) (_x21 : p false 5 6) (_x37 : p true 3 4) (_x19 : p false 4 5) (_x24 : p true 0 3) (_x7 : p false 1 2) (_x12 : p false 2 3) (_x23 : p true 0 2) : False := by
  have h0 : ¬ p false 2 5 := fun t => c722 h _x6 _x4 _x19 t _x12 _x18
  have h1 : ¬ p false 1 4 := fun t => c752 h t _x7 _x12 _x18 _x21 _x19
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h h0 t)
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c9 h h1 t)
  exact c101 h _x24 _x23 h2 _x31 h3 _x37
theorem c5593 (_x9 : ¬ p false 1 4) (_x18 : ¬ p false 3 6) (_x17 : ¬ p false 3 5) (_x4 : p false 0 4) (_x1 : ¬ p false 0 1) (_x3 : ¬ p false 0 3) (_x6 : p false 0 6) (_x10 : ¬ p false 1 5) (_x16 : ¬ p false 3 4) (_x19 : p false 4 5) (_x22 : p true 0 1) (_x7 : p false 1 2) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h2 : p false 1 6 := Classical.byContradiction (fun t => c1218 h _x1 _x9 _x10 t _x3 _x16 _x17 _x18)
  have h3 : ¬ p true 2 5 := fun t => c53 h _x23 _x22 h1 h0 _x38 t
  have h4 : ¬ p false 2 5 := fun t => c484 h _x6 _x4 _x19 t _x7 h2
  exact c14 h h4 h3
theorem c5594 (_x4 : p false 0 4) (_x21 : p false 5 6) (_x16 : ¬ p false 3 4) (_x24 : p true 0 3) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c5504 h t _x24 _x12 _x29 _x23 _x38)
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h2 : ¬ p false 1 5 := fun t => c5586 h t _x21 _x16 _x24 _x12 _x29 _x23 _x38
  have h3 : p true 1 5 := Classical.byContradiction (fun t => c10 h h2 t)
  have h4 : ¬ p true 2 4 := fun t => c65 h _x23 h0 h3 _x38 h1 t
  have h5 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h4)
  have h6 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h7 : p false 4 5 := Classical.byContradiction (fun t => c5560 h t _x24 _x12 _x29 _x23 _x38)
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c5591 h t _x21 _x16 _x24 _x12 _x29 _x23 _x38)
  have h9 : ¬ p false 0 1 := fun t => c382 h h8 t h6 h5 h7 _x21
  have h10 : ¬ p false 0 3 := fun t => c670 h h8 t _x12 h5 h7 _x21
  have h11 : ¬ p true 2 6 := fun t => c5522 h t _x24 _x12 _x29 _x23 _x38
  have h12 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h11)
  have h13 : ¬ p false 3 5 := fun t => c724 h h8 _x4 h7 t _x12 h12
  have h14 : ¬ p false 3 6 := fun t => c5592 h t _x4 h8 h3 _x21 h1 h7 _x24 h6 _x12 _x23
  have h15 : p true 3 6 := Classical.byContradiction (fun t => c18 h h14 t)
  have h16 : p false 1 4 := Classical.byContradiction (fun t => c5593 h t h14 h13 _x4 h9 h10 h8 h2 _x16 h7 h0 h6 _x23 _x38)
  have h17 : ¬ p false 2 5 := fun t => c466 h h8 _x4 h16 h6 t _x21
  have h18 : p true 2 5 := Classical.byContradiction (fun t => c14 h h17 t)
  have h19 : ¬ p true 5 6 := fun t => c285 h _x23 h0 _x29 h15 t h18
  have h20 : ¬ p true 1 6 := fun t => c305 h _x23 h0 t h15 _x38 h18
  have h21 : ¬ p true 4 5 := fun t => c41 h _x23 h0 _x29 h1 t h18
  have h22 : ¬ p true 0 6 := fun t => c331 h t _x23 h18 h3 _x29 h15
  exact c5562 h h20 h21 h22 h19 h4 _x4 h8 h1 h7 h11 _x24 h6 _x29 _x23
theorem c5595 (_x9 : p false 1 4) (_x4 : ¬ p false 0 4) (_x1 : ¬ p false 0 1) (_x6 : p false 0 6) (_x21 : p false 5 6) (_x20 : p false 4 6) (_x16 : ¬ p false 3 4) (_x19 : p false 4 5) (_x15 : p false 2 6) (_x7 : p false 1 2) (_x12 : p false 2 3) : False := by
  have h0 : ¬ p false 1 3 := fun t => c800 h _x9 t _x12 _x15 _x21 _x19
  have h1 : ¬ p false 0 5 := fun t => c498 h _x6 t _x19 _x9 _x7 _x15
  have h2 : ¬ p false 3 6 := fun t => c752 h _x9 _x7 _x12 t _x21 _x19
  have h3 : ¬ p false 3 5 := fun t => c748 h _x9 _x7 _x12 t _x21 _x20
  exact c5514 h _x4 h0 h1 h3 _x9 h2 _x16 _x19 _x1 _x21 _x7
theorem c5596 (_x18 : ¬ p false 3 6) (_x33 : ¬ p true 2 3) (_x9 : ¬ p false 1 4) (_x28 : ¬ p true 1 2) (_x35 : ¬ p true 2 5) (_x25 : p true 0 4) (_x1 : ¬ p false 0 1) (_x3 : ¬ p false 0 3) (_x6 : p false 0 6) (_x34 : ¬ p true 2 4) (_x10 : ¬ p false 1 5) (_x41 : ¬ p true 4 6) (_x16 : ¬ p false 3 4) (_x19 : p false 4 5) (_x22 : p true 0 1) (_x7 : p false 1 2) (_x12 : p false 2 3) (_x38 : p true 3 5) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h4 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h5 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h6 : ¬ p true 5 6 := fun t => c535 h _x25 _x22 h2 t h5 h4
  have h7 : ¬ p true 0 6 := fun t => c591 h t _x25 h0 h2 _x38 h5
  have h8 : p true 1 6 := Classical.byContradiction (fun t => c1589 h _x28 _x33 _x34 _x35 h7 t _x41 h6)
  have h9 : ¬ p true 0 5 := fun t => c601 h t _x25 h4 h5 h8 h2
  have h10 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h9)
  have h11 : ¬ p false 1 6 := fun t => c500 h _x6 h10 _x19 h1 _x7 t
  have h12 : ¬ p false 3 5 := fun t => c734 h _x6 h10 t _x12 h1 h3
  exact c1218 h _x1 _x9 _x10 h11 _x3 _x16 h12 _x18
theorem c5597 (_x39 : p true 3 6) (_x26 : p true 0 5) (_x33 : ¬ p true 2 3) (_x30 : p true 1 4) (_x28 : ¬ p true 1 2) (_x35 : ¬ p true 2 5) (_x25 : p true 0 4) (_x34 : ¬ p true 2 4) (_x31 : p true 1 5) (_x41 : ¬ p true 4 6) (_x37 : p true 3 4) (_x22 : p true 0 1) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 5 6 := fun t => c535 h _x25 _x22 _x31 t _x39 _x37
  have h1 : ¬ p true 0 6 := fun t => c591 h t _x25 _x30 _x31 _x38 _x39
  have h2 : ¬ p true 1 6 := fun t => c601 h _x26 _x25 _x37 _x39 t _x31
  exact c1589 h _x28 _x33 _x34 _x35 h1 h2 _x41 h0
theorem c5598 (_x27 : ¬ p true 0 6) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x33 : ¬ p true 2 3) (_x28 : ¬ p true 1 2) (_x35 : ¬ p true 2 5) (_x25 : p true 0 4) (_x34 : ¬ p true 2 4) (_x41 : ¬ p true 4 6) (_x37 : p true 3 4) (_x29 : p true 1 3) : False := by
  have h0 : p true 5 6 := Classical.byContradiction (fun t => c1588 h _x28 _x33 _x34 _x35 _x27 _x39 _x41 t)
  have h1 : p true 1 6 := Classical.byContradiction (fun t => c1591 h _x28 _x33 _x34 _x35 _x27 t _x39 _x41)
  exact c597 h _x26 _x25 _x37 _x29 h1 h0
theorem c5599 (_x21 : p false 5 6) (_x16 : ¬ p false 3 4) (_x24 : p true 0 3) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 4 6 := fun t => c5577 h t _x16 _x24 _x12 _x29 _x23 _x38
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h0)
  have h2 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c5560 h t _x24 _x12 _x29 _x23 _x38)
  have h4 : ¬ p true 2 6 := fun t => c5522 h t _x24 _x12 _x29 _x23 _x38
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h4)
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c5504 h t _x24 _x12 _x29 _x23 _x38)
  have h7 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h8 : ¬ p false 1 5 := fun t => c5586 h t _x21 _x16 _x24 _x12 _x29 _x23 _x38
  have h9 : p true 1 5 := Classical.byContradiction (fun t => c10 h h8 t)
  have h10 : ¬ p true 2 4 := fun t => c65 h _x23 h6 h9 _x38 h2 t
  have h11 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h10)
  have h12 : p false 0 6 := Classical.byContradiction (fun t => c5591 h t _x21 _x16 _x24 _x12 _x29 _x23 _x38)
  have h13 : ¬ p false 0 3 := fun t => c670 h h12 t _x12 h11 h3 _x21
  have h14 : ¬ p false 0 1 := fun t => c382 h h12 t h7 h11 h3 _x21
  have h15 : ¬ p false 0 4 := fun t => c5594 h t _x21 _x16 _x24 _x12 _x29 _x23 _x38
  have h16 : p true 0 4 := Classical.byContradiction (fun t => c4 h h15 t)
  have h17 : ¬ p true 2 5 := fun t => c99 h h16 _x23 t h9 _x29 h2
  have h18 : ¬ p true 1 2 := fun t => c79 h h16 _x23 t h9 _x38 h2
  have h19 : ¬ p false 1 4 := fun t => c5595 h t h15 h14 h12 _x21 h1 _x16 h3 h5 h7 _x12
  have h20 : p true 1 4 := Classical.byContradiction (fun t => c9 h h19 t)
  have h21 : ¬ p true 2 3 := fun t => c89 h h16 _x23 t _x38 h9 h20
  have h22 : p false 3 6 := Classical.byContradiction (fun t => c5596 h t h21 h19 h18 h17 h16 h14 h13 h12 h10 h8 h0 _x16 h3 h6 h7 _x12 _x38)
  have h23 : ¬ p false 0 5 := fun t => c738 h h12 t h3 h11 _x12 h22
  have h24 : p true 0 5 := Classical.byContradiction (fun t => c5 h h23 t)
  have h25 : ¬ p true 3 6 := fun t => c5597 h t h24 h21 h20 h18 h17 h16 h10 h9 h0 h2 h6 _x38
  have h26 : p true 0 6 := Classical.byContradiction (fun t => c5598 h t h25 h24 h21 h18 h17 h16 h10 h0 h2 _x29)
  have h27 : ¬ p true 5 6 := fun t => c563 h h26 _x24 h2 h20 h9 t
  exact c5590 h h16 h17 h27 h20 h26 h10 h9 h0 h2 _x23 _x38
theorem c5600 (_x31 : p true 1 5) (_x26 : p true 0 5) (_x25 : p true 0 4) (_x16 : ¬ p false 3 4) (_x24 : p true 0 3) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p false 5 6 := fun t => c5599 h t _x16 _x24 _x12 _x29 _x23 _x38
  have h1 : p true 5 6 := Classical.byContradiction (fun t => c21 h h0 t)
  have h2 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c5504 h t _x24 _x12 _x29 _x23 _x38)
  have h4 : ¬ p true 1 6 := fun t => c547 h _x25 h3 t h1 _x38 h2
  have h5 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h4)
  have h6 : ¬ p true 4 6 := fun t => c5577 h t _x16 _x24 _x12 _x29 _x23 _x38
  have h7 : p false 4 5 := Classical.byContradiction (fun t => c5560 h t _x24 _x12 _x29 _x23 _x38)
  have h8 : ¬ p true 2 4 := fun t => c65 h _x23 h3 _x31 _x38 h2 t
  have h9 : ¬ p true 2 5 := fun t => c99 h _x25 _x23 t _x31 _x29 h2
  have h10 : ¬ p true 1 2 := fun t => c79 h _x25 _x23 t _x31 _x38 h2
  have h11 : ¬ p true 0 6 := fun t => c595 h t _x25 h2 _x29 _x31 h1
  have h12 : ¬ p true 3 6 := fun t => c535 h _x25 h3 _x31 h1 t h2
  have h13 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h9)
  have h14 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h12)
  have h15 : p true 2 3 := Classical.byContradiction (fun t => c5598 h h11 h12 _x26 t h10 h9 _x25 h8 h6 h2 _x29)
  have h16 : ¬ p false 1 4 := fun t => c842 h h5 t h7 h13 _x12 h14
  have h17 : ¬ p true 1 4 := fun t => c89 h _x25 _x23 h15 _x38 _x31 t
  exact c9 h h16 h17
theorem c5601 (_x5 : ¬ p false 0 5) (_x4 : ¬ p false 0 4) (_x16 : ¬ p false 3 4) (_x24 : p true 0 3) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c5560 h t _x24 _x12 _x29 _x23 _x38)
  have h1 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h2 : ¬ p true 4 6 := fun t => c5577 h t _x16 _x24 _x12 _x29 _x23 _x38
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h2)
  have h4 : ¬ p false 5 6 := fun t => c5599 h t _x16 _x24 _x12 _x29 _x23 _x38
  have h5 : p true 5 6 := Classical.byContradiction (fun t => c21 h h4 t)
  have h6 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c5504 h t _x24 _x12 _x29 _x23 _x38)
  have h8 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h9 : ¬ p true 1 6 := fun t => c547 h h8 h7 t h5 _x38 h6
  have h10 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h9)
  have h11 : ¬ p false 3 5 := fun t => c746 h h10 h1 _x12 t h0 h3
  have h12 : ¬ p true 2 6 := fun t => c5522 h t _x24 _x12 _x29 _x23 _x38
  have h13 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h12)
  have h14 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h15 : ¬ p true 1 5 := fun t => c5600 h t h14 h8 _x16 _x24 _x12 _x29 _x23 _x38
  have h16 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h15)
  have h17 : ¬ p false 1 3 := fun t => c798 h h16 t _x12 h13 h3 h0
  have h18 : ¬ p false 3 6 := fun t => c750 h h16 h1 _x12 t h3 h0
  have h19 : ¬ p false 0 6 := fun t => c5584 h t h11 _x5 h18 h17 h16 h2 _x16 h0 h12 h7 h1 _x29 _x23 _x38
  exact c5585 h _x4 h19 h11 _x5 h18 h17 h16 h3 _x16 h0 h13
theorem c5602 (_x10 : p false 1 5) (_x4 : ¬ p false 0 4) (_x16 : ¬ p false 3 4) (_x24 : p true 0 3) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 2 6 := fun t => c5522 h t _x24 _x12 _x29 _x23 _x38
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h0)
  have h2 : ¬ p true 4 6 := fun t => c5577 h t _x16 _x24 _x12 _x29 _x23 _x38
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h2)
  have h4 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c5560 h t _x24 _x12 _x29 _x23 _x38)
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c5601 h t _x4 _x16 _x24 _x12 _x29 _x23 _x38)
  have h7 : ¬ p false 0 1 := fun t => c390 h h6 t h4 h1 h3 h5
  have h8 : ¬ p false 5 6 := fun t => c5599 h t _x16 _x24 _x12 _x29 _x23 _x38
  have h9 : p true 5 6 := Classical.byContradiction (fun t => c21 h h8 t)
  have h10 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h11 : p true 0 1 := Classical.byContradiction (fun t => c5504 h t _x24 _x12 _x29 _x23 _x38)
  have h12 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h13 : ¬ p true 1 6 := fun t => c547 h h12 h11 t h9 _x38 h10
  have h14 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h13)
  have h15 : ¬ p false 1 3 := fun t => c798 h _x10 t _x12 h1 h3 h5
  have h16 : ¬ p false 3 6 := fun t => c750 h _x10 h4 _x12 t h3 h5
  have h17 : p false 0 6 := Classical.byContradiction (fun t => c5579 h h14 t h7 _x4 h6 h16 h15 h3 _x16 h5 h4 _x12)
  have h18 : p true 3 6 := Classical.byContradiction (fun t => c18 h h16 t)
  exact c5578 h h17 h6 h18 _x10 h2 h10 h5 h0 h11 h4 _x29 _x23 _x38
theorem c5603 (_x4 : ¬ p false 0 4) (_x16 : ¬ p false 3 4) (_x24 : p true 0 3) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p false 5 6 := fun t => c5599 h t _x16 _x24 _x12 _x29 _x23 _x38
  have h1 : p true 5 6 := Classical.byContradiction (fun t => c21 h h0 t)
  have h2 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c5560 h t _x24 _x12 _x29 _x23 _x38)
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c5504 h t _x24 _x12 _x29 _x23 _x38)
  have h5 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h6 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h7 : ¬ p true 1 6 := fun t => c547 h h6 h4 t h1 _x38 h2
  have h8 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h7)
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c5601 h t _x4 _x16 _x24 _x12 _x29 _x23 _x38)
  have h10 : ¬ p false 1 5 := fun t => c5602 h t _x4 _x16 _x24 _x12 _x29 _x23 _x38
  have h11 : p true 1 5 := Classical.byContradiction (fun t => c10 h h10 t)
  have h12 : ¬ p true 2 4 := fun t => c65 h _x23 h4 h11 _x38 h2 t
  have h13 : ¬ p true 0 6 := fun t => c595 h t h6 h2 _x29 h11 h1
  have h14 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h12)
  have h15 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h13)
  exact c500 h h15 h9 h3 h14 h5 h8
theorem c5604 (_x6 : p false 0 6) (_x1 : ¬ p false 0 1) (_x17 : ¬ p false 3 5) (_x3 : ¬ p false 0 3) (_x10 : ¬ p false 1 5) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x16 : ¬ p false 3 4) (_x19 : p false 4 5) (_x15 : p false 2 6) (_x22 : p true 0 1) (_x7 : p false 1 2) (_x12 : p false 2 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h2 : ¬ p true 2 4 := fun t => c65 h _x23 _x22 h1 _x38 h0 t
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h2)
  have h4 : ¬ p false 3 6 := fun t => c738 h _x6 _x5 _x19 h3 _x12 t
  have h5 : ¬ p false 1 4 := fun t => c498 h _x6 _x5 _x19 t _x7 _x15
  exact c5593 h h5 h4 _x17 _x4 _x1 _x3 _x6 _x10 _x16 _x19 _x22 _x7 _x23 _x38
theorem c5605 (_x5 : p false 0 5) (_x16 : ¬ p false 3 4) (_x24 : p true 0 3) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p false 0 4 := Classical.byContradiction (fun t => c5603 h t _x16 _x24 _x12 _x29 _x23 _x38)
  have h1 : ¬ p false 5 6 := fun t => c5599 h t _x16 _x24 _x12 _x29 _x23 _x38
  have h2 : p true 5 6 := Classical.byContradiction (fun t => c21 h h1 t)
  have h3 : ¬ p true 4 6 := fun t => c5577 h t _x16 _x24 _x12 _x29 _x23 _x38
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h3)
  have h5 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c5560 h t _x24 _x12 _x29 _x23 _x38)
  have h7 : ¬ p true 2 6 := fun t => c5522 h t _x24 _x12 _x29 _x23 _x38
  have h8 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h7)
  have h9 : p true 0 1 := Classical.byContradiction (fun t => c5504 h t _x24 _x12 _x29 _x23 _x38)
  have h10 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h11 : ¬ p false 1 5 := fun t => c488 h _x5 h0 h4 h8 h10 t
  have h12 : ¬ p false 0 3 := fun t => c678 h _x5 t _x12 h8 h4 h6
  have h13 : ¬ p false 3 5 := fun t => c726 h _x5 h0 h4 h8 _x12 t
  have h14 : ¬ p false 0 1 := fun t => c390 h _x5 t h10 h8 h4 h6
  have h15 : p true 1 5 := Classical.byContradiction (fun t => c10 h h11 t)
  have h16 : ¬ p false 0 6 := fun t => c5604 h t h14 h13 h12 h11 _x5 h0 _x16 h6 h8 h9 h10 _x12 _x23 _x38
  have h17 : p true 0 6 := Classical.byContradiction (fun t => c6 h h16 t)
  have h18 : ¬ p true 1 4 := fun t => c563 h h17 _x24 h5 t h15 h2
  have h19 : ¬ p true 0 4 := fun t => c595 h h17 t h5 _x29 h15 h2
  have h20 : ¬ p true 4 5 := fun t => c503 h h17 h9 _x29 h5 t h2
  have h21 : ¬ p true 1 2 := fun t => c311 h h17 _x23 t _x29 _x38 h2
  have h22 : ¬ p true 2 3 := fun t => c323 h h17 _x23 t _x29 h15 h2
  have h23 : p true 2 5 := Classical.byContradiction (fun t => c1489 h h21 h22 t h7 h19 h18 h20 h3)
  have h24 : ¬ p true 3 6 := fun t => c285 h _x23 h9 _x29 t h2 h23
  have h25 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h24)
  have h26 : ¬ p false 0 2 := fun t => c630 h _x5 t _x12 h25 h4 h6
  have h27 : ¬ p false 2 5 := fun t => c728 h _x5 h0 h4 h25 _x12 t
  exact c1080 h h14 h26 h12 h16 h11 h27 h13 h1
theorem c5606 (_x6 : ¬ p false 0 6) (_x10 : ¬ p false 1 5) (_x16 : ¬ p false 3 4) (_x24 : p true 0 3) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c5504 h t _x24 _x12 _x29 _x23 _x38)
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h3 : ¬ p true 2 4 := fun t => c65 h _x23 h0 h2 _x38 h1 t
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h3)
  have h5 : ¬ p false 0 5 := fun t => c5605 h t _x16 _x24 _x12 _x29 _x23 _x38
  have h6 : p true 0 5 := Classical.byContradiction (fun t => c5 h h5 t)
  have h7 : ¬ p true 0 4 := fun t => c5600 h h2 h6 t _x16 _x24 _x12 _x29 _x23 _x38
  have h8 : p false 0 4 := Classical.byContradiction (fun t => c5603 h t _x16 _x24 _x12 _x29 _x23 _x38)
  have h9 : ¬ p false 5 6 := fun t => c5599 h t _x16 _x24 _x12 _x29 _x23 _x38
  have h10 : p true 5 6 := Classical.byContradiction (fun t => c21 h h9 t)
  have h11 : ¬ p true 4 6 := fun t => c5577 h t _x16 _x24 _x12 _x29 _x23 _x38
  have h12 : p false 4 5 := Classical.byContradiction (fun t => c5560 h t _x24 _x12 _x29 _x23 _x38)
  have h13 : ¬ p true 2 6 := fun t => c5522 h t _x24 _x12 _x29 _x23 _x38
  have h14 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h13)
  have h15 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h16 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h17 : ¬ p true 1 4 := fun t => c563 h h16 _x24 h1 t h2 h10
  have h18 : ¬ p true 4 5 := fun t => c503 h h16 h0 _x29 h1 t h10
  have h19 : ¬ p true 1 2 := fun t => c311 h h16 _x23 t _x29 _x38 h10
  have h20 : ¬ p true 2 3 := fun t => c323 h h16 _x23 t _x29 h2 h10
  have h21 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h17)
  have h22 : p true 2 5 := Classical.byContradiction (fun t => c1489 h h19 h20 t h13 h7 h17 h18 h11)
  have h23 : ¬ p true 3 6 := fun t => c285 h _x23 h0 _x29 t h10 h22
  have h24 : ¬ p true 1 6 := fun t => c335 h h16 _x23 h22 _x38 _x29 t
  have h25 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h23)
  have h26 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h24)
  have h27 : ¬ p false 0 1 := fun t => c5397 h h10 _x6 h13 h25 h18 t _x24 _x12 _x29 _x23 _x38
  have h28 : ¬ p false 0 3 := fun t => c246 h h8 t h25 h26 h15 h4
  have h29 : ¬ p false 0 2 := fun t => c208 h h8 t _x12 h25 h26 h21
  have h30 : ¬ p false 3 5 := fun t => c780 h h21 h15 h14 h25 t h12
  have h31 : ¬ p false 2 5 := fun t => c842 h h26 h21 h12 t _x12 h25
  exact c1080 h h27 h29 h28 _x6 _x10 h31 h30 h9
theorem c5607 (_x18 : p false 3 6) (_x6 : p false 0 6) (_x31 : p true 1 5) (_x4 : p false 0 4) (_x37 : p true 3 4) (_x19 : p false 4 5) (_x24 : p true 0 3) (_x7 : p false 1 2) (_x12 : p false 2 3) (_x23 : p true 0 2) : False := by
  have h0 : ¬ p false 2 5 := fun t => c722 h _x6 _x4 _x19 t _x12 _x18
  have h1 : ¬ p false 1 4 := fun t => c250 h _x6 _x4 t _x7 _x12 _x18
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h h0 t)
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c9 h h1 t)
  exact c101 h _x24 _x23 h2 _x31 h3 _x37
theorem c5608 (_x10 : ¬ p false 1 5) (_x16 : ¬ p false 3 4) (_x24 : p true 0 3) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p false 0 5 := fun t => c5605 h t _x16 _x24 _x12 _x29 _x23 _x38
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c5 h h0 t)
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c5603 h t _x16 _x24 _x12 _x29 _x23 _x38)
  have h3 : ¬ p false 5 6 := fun t => c5599 h t _x16 _x24 _x12 _x29 _x23 _x38
  have h4 : p true 5 6 := Classical.byContradiction (fun t => c21 h h3 t)
  have h5 : ¬ p true 4 6 := fun t => c5577 h t _x16 _x24 _x12 _x29 _x23 _x38
  have h6 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h7 : p false 4 5 := Classical.byContradiction (fun t => c5560 h t _x24 _x12 _x29 _x23 _x38)
  have h8 : ¬ p true 2 6 := fun t => c5522 h t _x24 _x12 _x29 _x23 _x38
  have h9 : p true 0 1 := Classical.byContradiction (fun t => c5504 h t _x24 _x12 _x29 _x23 _x38)
  have h10 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h11 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h12 : ¬ p true 0 4 := fun t => c5600 h h11 h1 t _x16 _x24 _x12 _x29 _x23 _x38
  have h13 : p false 0 6 := Classical.byContradiction (fun t => c5606 h t _x10 _x16 _x24 _x12 _x29 _x23 _x38)
  have h14 : ¬ p false 3 6 := fun t => c5607 h t h13 h11 h2 h6 h7 _x24 h10 _x12 _x23
  have h15 : p true 3 6 := Classical.byContradiction (fun t => c18 h h14 t)
  have h16 : ¬ p true 1 4 := fun t => c517 h h1 h9 t h6 h15 h4
  have h17 : ¬ p true 2 5 := fun t => c285 h _x23 h9 _x29 h15 h4 t
  have h18 : ¬ p true 2 3 := fun t => c297 h _x23 h9 h11 h4 h15 t
  have h19 : ¬ p true 1 2 := fun t => c317 h _x24 _x23 t h11 h4 h15
  have h20 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h17)
  have h21 : p true 4 5 := Classical.byContradiction (fun t => c1489 h h19 h18 h17 h8 h12 h16 t h5)
  have h22 : ¬ p false 1 6 := fun t => c484 h h13 h2 h7 h20 h10 t
  have h23 : ¬ p true 1 6 := fun t => c549 h _x24 h9 t h4 h21 h6
  exact c11 h h22 h23
theorem c5609 (_x16 : ¬ p false 3 4) (_x24 : p true 0 3) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c5560 h t _x24 _x12 _x29 _x23 _x38)
  have h1 : ¬ p true 2 6 := fun t => c5522 h t _x24 _x12 _x29 _x23 _x38
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h1)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c5504 h t _x24 _x12 _x29 _x23 _x38)
  have h4 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h5 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h6 : ¬ p true 4 6 := fun t => c5577 h t _x16 _x24 _x12 _x29 _x23 _x38
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h6)
  have h8 : ¬ p false 5 6 := fun t => c5599 h t _x16 _x24 _x12 _x29 _x23 _x38
  have h9 : p true 5 6 := Classical.byContradiction (fun t => c21 h h8 t)
  have h10 : p false 0 4 := Classical.byContradiction (fun t => c5603 h t _x16 _x24 _x12 _x29 _x23 _x38)
  have h11 : ¬ p false 0 5 := fun t => c5605 h t _x16 _x24 _x12 _x29 _x23 _x38
  have h12 : p true 0 5 := Classical.byContradiction (fun t => c5 h h11 t)
  have h13 : p false 1 5 := Classical.byContradiction (fun t => c5608 h t _x16 _x24 _x12 _x29 _x23 _x38)
  have h14 : ¬ p false 1 3 := fun t => c798 h h13 t _x12 h2 h7 h0
  have h15 : ¬ p false 3 6 := fun t => c750 h h13 h4 _x12 t h7 h0
  have h16 : ¬ p false 0 6 := fun t => c482 h t h10 h0 h13 h4 h2
  have h17 : p true 3 6 := Classical.byContradiction (fun t => c18 h h15 t)
  have h18 : p true 0 6 := Classical.byContradiction (fun t => c6 h h16 t)
  have h19 : ¬ p true 1 4 := fun t => c517 h h12 h3 t h5 h17 h9
  have h20 : ¬ p true 2 5 := fun t => c285 h _x23 h3 _x29 h17 h9 t
  have h21 : ¬ p true 1 2 := fun t => c313 h h12 _x23 t _x29 h17 h9
  have h22 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h19)
  have h23 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h20)
  have h24 : ¬ p false 3 5 := fun t => c846 h h13 h22 h7 h2 _x12 t
  have h25 : ¬ p false 0 1 := fun t => c408 h h10 t h13 h23 h2 h7
  have h26 : p false 0 2 := Classical.byContradiction (fun t => c973 h h25 t h11 h16 h14 _x16 h24 h15)
  have h27 : ¬ p false 1 6 := fun t => c460 h h10 h26 h2 t h13 h0
  have h28 : p true 1 6 := Classical.byContradiction (fun t => c11 h h27 t)
  have h29 : ¬ p true 2 3 := fun t => c309 h _x23 h3 h28 h9 _x38 t
  exact c5025 h h19 h1 h12 _x38 h3 h29 h28 h21 _x29 h9 _x24 h18 h20
theorem c5610 (_x30 : ¬ p true 1 4) (_x26 : p true 0 5) (_x27 : p true 0 6) (_x10 : p false 1 5) (_x24 : p true 0 3) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c5609 h t _x24 _x12 _x29 _x23 _x38)
  have h2 : ¬ p true 2 6 := fun t => c5522 h t _x24 _x12 _x29 _x23 _x38
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h2)
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c5560 h t _x24 _x12 _x29 _x23 _x38)
  have h5 : ¬ p false 3 6 := fun t => c778 h _x10 h0 h3 t h1 h4
  have h6 : p true 3 6 := Classical.byContradiction (fun t => c18 h h5 t)
  have h7 : ¬ p false 1 6 := fun t => c860 h t _x10 h4 h1 _x12 h3
  have h8 : p true 1 6 := Classical.byContradiction (fun t => c11 h h7 t)
  have h9 : ¬ p true 1 2 := fun t => c319 h _x26 _x23 t h8 h6 _x38
  have h10 : p true 0 1 := Classical.byContradiction (fun t => c5504 h t _x24 _x12 _x29 _x23 _x38)
  have h11 : ¬ p true 2 5 := fun t => c305 h _x23 h10 h8 h6 _x38 t
  have h12 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h13 : ¬ p false 5 6 := fun t => c836 h _x10 h12 h1 _x12 h3 t
  have h14 : p true 5 6 := Classical.byContradiction (fun t => c21 h h13 t)
  have h15 : ¬ p true 2 3 := fun t => c309 h _x23 h10 h8 h14 _x38 t
  exact c5025 h _x30 h2 _x26 _x38 h10 h15 h8 h9 _x29 h14 _x24 _x27 h11
theorem c5611 (_x10 : p false 1 5) (_x4 : p false 0 4) (_x24 : p true 0 3) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c5609 h t _x24 _x12 _x29 _x23 _x38)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c5560 h t _x24 _x12 _x29 _x23 _x38)
  have h2 : ¬ p true 2 6 := fun t => c5522 h t _x24 _x12 _x29 _x23 _x38
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h2)
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c5504 h t _x24 _x12 _x29 _x23 _x38)
  have h5 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h6 : ¬ p false 1 6 := fun t => c860 h t _x10 h1 h0 _x12 h3
  have h7 : ¬ p false 3 6 := fun t => c778 h _x10 h5 h3 t h0 h1
  have h8 : ¬ p false 0 6 := fun t => c482 h t _x4 h1 _x10 h5 h3
  have h9 : ¬ p false 0 5 := fun t => c140 h t _x4 h0 _x12 h5 _x10
  have h10 : p true 1 6 := Classical.byContradiction (fun t => c11 h h6 t)
  have h11 : p true 3 6 := Classical.byContradiction (fun t => c18 h h7 t)
  have h12 : p true 0 6 := Classical.byContradiction (fun t => c6 h h8 t)
  have h13 : p true 0 5 := Classical.byContradiction (fun t => c5 h h9 t)
  have h14 : ¬ p true 2 5 := fun t => c305 h _x23 h4 h10 h11 _x38 t
  have h15 : ¬ p true 1 2 := fun t => c319 h h13 _x23 t h10 h11 _x38
  have h16 : p true 1 4 := Classical.byContradiction (fun t => c5610 h t h13 h12 _x10 _x24 _x12 _x29 _x23 _x38)
  have h17 : ¬ p true 4 6 := fun t => c523 h h13 h4 h16 t h11 _x38
  have h18 : ¬ p true 3 4 := fun t => c617 h h12 h13 _x38 t h16 h10
  have h19 : ¬ p true 0 4 := fun t => c593 h h13 t h16 h10 h11 _x38
  have h20 : ¬ p true 4 5 := fun t => c575 h h12 _x24 _x38 t h16 h10
  have h21 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h17)
  have h22 : p true 2 3 := Classical.byContradiction (fun t => c1488 h h15 t h14 h2 h19 h18 h20 h17)
  have h23 : ¬ p false 5 6 := fun t => c744 h _x10 h5 _x12 h0 h21 t
  have h24 : ¬ p true 5 6 := fun t => c325 h h13 _x23 h22 _x29 h10 t
  exact c21 h h23 h24
theorem c5612 (_x18 : p false 3 6) (_x3 : ¬ p false 0 3) (_x11 : ¬ p false 1 6) (_x5 : ¬ p false 0 5) (_x8 : ¬ p false 1 3) (_x21 : p false 5 6) (_x6 : ¬ p false 0 6) (_x10 : ¬ p false 1 5) (_x4 : p false 0 4) (_x19 : p false 4 5) (_x7 : p false 1 2) (_x12 : p false 2 3) : False := by
  have h0 : ¬ p false 1 4 := fun t => c752 h t _x7 _x12 _x18 _x21 _x19
  have h1 : ¬ p false 0 2 := fun t => c632 h _x4 t _x12 _x18 _x21 _x19
  exact c872 h h1 _x3 _x5 _x6 _x8 h0 _x10 _x11
theorem c5613 (_x21 : p false 5 6) (_x30 : p true 1 4) (_x35 : ¬ p true 2 5) (_x37 : ¬ p true 3 4) (_x6 : ¬ p false 0 6) (_x10 : ¬ p false 1 5) (_x4 : p false 0 4) (_x16 : p false 3 4) (_x19 : p false 4 5) (_x36 : ¬ p true 2 6) (_x24 : p true 0 3) (_x7 : p false 1 2) (_x12 : p false 2 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h2 : ¬ p true 4 6 := fun t => c571 h h0 _x24 _x38 h1 _x30 t
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h2)
  have h4 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h6 : ¬ p false 1 3 := fun t => c776 h t _x7 h4 _x21 h3 _x16
  have h7 : ¬ p false 0 5 := fun t => c716 h t _x4 _x16 _x12 h5 _x21
  have h8 : ¬ p false 1 6 := fun t => c742 h t _x7 _x12 _x16 _x19 _x21
  have h9 : ¬ p false 0 3 := fun t => c676 h _x4 t _x12 h4 _x21 h3
  have h10 : p true 1 6 := Classical.byContradiction (fun t => c11 h h8 t)
  have h11 : ¬ p true 2 3 := fun t => c327 h h0 _x23 t _x38 h1 h10
  have h12 : ¬ p true 4 5 := fun t => c575 h h0 _x24 _x38 t _x30 h10
  have h13 : ¬ p false 3 6 := fun t => c5612 h t h9 h8 h7 h6 _x21 _x6 _x10 _x4 _x19 _x7 _x12
  have h14 : p true 3 6 := Classical.byContradiction (fun t => c18 h h13 t)
  have h15 : ¬ p true 1 2 := fun t => c315 h h0 _x23 t h1 _x38 h14
  have h16 : ¬ p true 0 4 := fun t => c591 h h0 t _x30 h1 _x38 h14
  exact c1488 h h15 h11 _x35 _x36 h16 _x37 h12 h2
theorem c5614 (_x30 : p true 1 4) (_x35 : ¬ p true 2 5) (_x37 : ¬ p true 3 4) (_x6 : ¬ p false 0 6) (_x4 : p false 0 4) (_x24 : p true 0 3) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h1 : ¬ p false 1 5 := fun t => c5611 h t _x4 _x24 _x12 _x29 _x23 _x38
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c10 h h1 t)
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c5609 h t _x24 _x12 _x29 _x23 _x38)
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c5560 h t _x24 _x12 _x29 _x23 _x38)
  have h5 : ¬ p true 2 6 := fun t => c5522 h t _x24 _x12 _x29 _x23 _x38
  have h6 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h7 : ¬ p true 4 6 := fun t => c571 h h0 _x24 _x38 h2 _x30 t
  have h8 : ¬ p false 5 6 := fun t => c5613 h t _x30 _x35 _x37 _x6 h1 _x4 h3 h4 h5 _x24 h6 _x12 _x23 _x38
  have h9 : p true 5 6 := Classical.byContradiction (fun t => c21 h h8 t)
  have h10 : ¬ p true 0 4 := fun t => c587 h h0 t _x30 _x29 _x38 h9
  have h11 : ¬ p true 4 5 := fun t => c551 h h0 _x24 _x29 _x30 t h9
  have h12 : ¬ p true 1 2 := fun t => c311 h h0 _x23 t _x29 _x38 h9
  have h13 : ¬ p true 2 3 := fun t => c323 h h0 _x23 t _x29 h2 h9
  exact c1488 h h12 h13 _x35 h5 h10 _x37 h11 h7
theorem c5615 (_x41 : ¬ p true 4 6) (_x33 : ¬ p true 2 3) (_x28 : ¬ p true 1 2) (_x30 : ¬ p true 1 4) (_x35 : ¬ p true 2 5) (_x37 : ¬ p true 3 4) (_x27 : p true 0 6) (_x31 : p true 1 5) (_x16 : p false 3 4) (_x19 : p false 4 5) (_x36 : ¬ p true 2 6) (_x7 : p false 1 2) (_x29 : p true 1 3) (_x38 : p true 3 5) : False := by
  have h0 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c1490 h _x28 _x33 _x35 _x36 t _x30 _x37 _x41)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c1487 h _x28 _x33 _x35 _x36 _x30 _x37 t _x41)
  have h3 : ¬ p true 3 6 := fun t => c603 h _x27 h1 h2 _x31 _x29 t
  have h4 : ¬ p true 1 6 := fun t => c605 h _x27 h1 h2 _x38 _x29 t
  have h5 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h3)
  have h6 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h4)
  exact c770 h h6 _x7 h0 _x19 _x16 h5
theorem c5616 (_x42 : p true 5 6) (_x30 : ¬ p true 1 4) (_x35 : ¬ p true 2 5) (_x37 : ¬ p true 3 4) (_x27 : p true 0 6) (_x31 : p true 1 5) (_x24 : p true 0 3) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c5609 h t _x24 _x12 _x29 _x23 _x38)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c5560 h t _x24 _x12 _x29 _x23 _x38)
  have h2 : ¬ p true 2 6 := fun t => c5522 h t _x24 _x12 _x29 _x23 _x38
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c5504 h t _x24 _x12 _x29 _x23 _x38)
  have h4 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h5 : ¬ p true 1 2 := fun t => c311 h _x27 _x23 t _x29 _x38 _x42
  have h6 : ¬ p true 2 3 := fun t => c323 h _x27 _x23 t _x29 _x31 _x42
  have h7 : p true 4 6 := Classical.byContradiction (fun t => c5615 h t h6 h5 _x30 _x35 _x37 _x27 _x31 h0 h1 h2 h4 _x29 _x38)
  have h8 : ¬ p true 4 5 := fun t => c5551 h h7 h0 _x42 t h3 _x24 h4 _x12 _x29 _x38
  have h9 : ¬ p true 0 4 := fun t => c509 h t h3 _x29 _x38 _x42 h7
  exact c1491 h h5 h6 _x35 h2 h9 _x30 _x37 h8
theorem c5617 (_x35 : ¬ p true 2 5) (_x37 : ¬ p true 3 4) (_x6 : ¬ p false 0 6) (_x4 : p false 0 4) (_x24 : p true 0 3) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h1 : ¬ p false 1 5 := fun t => c5611 h t _x4 _x24 _x12 _x29 _x23 _x38
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c10 h h1 t)
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c5609 h t _x24 _x12 _x29 _x23 _x38)
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c5560 h t _x24 _x12 _x29 _x23 _x38)
  have h5 : ¬ p true 2 6 := fun t => c5522 h t _x24 _x12 _x29 _x23 _x38
  have h6 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h5)
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c5504 h t _x24 _x12 _x29 _x23 _x38)
  have h8 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h9 : ¬ p true 1 4 := fun t => c5614 h t _x35 _x37 _x6 _x4 _x24 _x12 _x29 _x23 _x38
  have h10 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h9)
  have h11 : ¬ p true 5 6 := fun t => c5616 h t h9 _x35 _x37 h0 h2 _x24 _x12 _x29 _x23 _x38
  have h12 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h11)
  have h13 : ¬ p false 0 5 := fun t => c716 h t _x4 h3 _x12 h6 h12
  have h14 : ¬ p false 1 6 := fun t => c742 h t h8 _x12 h3 h4 h12
  have h15 : ¬ p false 3 6 := fun t => c752 h h10 h8 _x12 t h12 h4
  have h16 : p true 0 5 := Classical.byContradiction (fun t => c5 h h13 t)
  have h17 : p true 1 6 := Classical.byContradiction (fun t => c11 h h14 t)
  have h18 : p true 3 6 := Classical.byContradiction (fun t => c18 h h15 t)
  have h19 : ¬ p true 2 3 := fun t => c327 h h0 _x23 t _x38 h2 h17
  have h20 : ¬ p true 1 2 := fun t => c315 h h0 _x23 t h2 _x38 h18
  have h21 : p true 4 6 := Classical.byContradiction (fun t => c5615 h t h19 h20 h9 _x35 _x37 h0 h2 h3 h4 h5 h8 _x29 _x38)
  have h22 : p true 0 4 := Classical.byContradiction (fun t => c5023 h _x37 t h9 h5 _x38 h7 h19 h17 h20 _x24 _x35)
  exact c609 h h16 h22 h21 h18 _x29 h2
theorem c5618 (_x9 : p false 1 4) (_x14 : ¬ p false 2 5) (_x2 : ¬ p false 0 2) (_x21 : ¬ p false 5 6) (_x1 : ¬ p false 0 1) (_x18 : p false 3 6) (_x6 : ¬ p false 0 6) (_x10 : ¬ p false 1 5) (_x4 : p false 0 4) (_x19 : p false 4 5) (_x15 : p false 2 6) (_x7 : p false 1 2) : False := by
  have h0 : ¬ p false 3 5 := fun t => c780 h _x9 _x7 _x15 _x18 t _x19
  have h1 : ¬ p false 0 3 := fun t => c248 h _x4 t _x18 _x15 _x7 _x9
  exact c1080 h _x1 _x2 h1 _x6 _x10 _x14 h0 _x21
theorem c5619 (_x35 : p true 2 5) (_x6 : ¬ p false 0 6) (_x4 : p false 0 4) (_x24 : p true 0 3) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h1 : ¬ p false 1 5 := fun t => c5611 h t _x4 _x24 _x12 _x29 _x23 _x38
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c10 h h1 t)
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c5609 h t _x24 _x12 _x29 _x23 _x38)
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c5560 h t _x24 _x12 _x29 _x23 _x38)
  have h5 : ¬ p true 2 6 := fun t => c5522 h t _x24 _x12 _x29 _x23 _x38
  have h6 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h5)
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c5504 h t _x24 _x12 _x29 _x23 _x38)
  have h8 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h9 : ¬ p true 3 6 := fun t => c331 h h0 _x23 _x35 h2 _x29 t
  have h10 : ¬ p true 1 6 := fun t => c335 h h0 _x23 _x35 _x38 _x29 t
  have h11 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h9)
  have h12 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h10)
  have h13 : ¬ p false 0 1 := fun t => c150 h _x4 t h8 h6 h11 h3
  have h14 : ¬ p false 5 6 := fun t => c742 h h12 h8 _x12 h3 h4 t
  have h15 : ¬ p false 0 2 := fun t => c198 h _x4 t h8 h12 h11 h3
  have h16 : ¬ p false 2 5 := fun t => c770 h h12 h8 t h4 h3 h11
  have h17 : ¬ p false 1 4 := fun t => c5618 h t h16 h15 h14 h13 h11 _x6 h1 _x4 h4 h6 h8
  have h18 : p true 1 4 := Classical.byContradiction (fun t => c9 h h17 t)
  have h19 : ¬ p true 2 4 := fun t => c49 h _x24 h7 h18 t _x35 _x38
  have h20 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h19)
  have h21 : ¬ p false 3 5 := fun t => c758 h h12 h8 h20 h4 t h11
  have h22 : ¬ p false 0 3 := fun t => c246 h _x4 t h11 h12 h8 h20
  exact c1080 h h13 h15 h22 _x6 h1 h16 h21 h14
theorem c5620 (_x30 : p true 1 4) (_x37 : p true 3 4) (_x27 : p true 0 6) (_x31 : p true 1 5) (_x4 : p false 0 4) (_x16 : p false 3 4) (_x19 : p false 4 5) (_x15 : p false 2 6) (_x24 : p true 0 3) (_x7 : p false 1 2) (_x12 : p false 2 3) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 5 6 := fun t => c563 h _x27 _x24 _x37 _x30 _x31 t
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h0)
  have h2 : ¬ p false 0 5 := fun t => c716 h t _x4 _x16 _x12 _x15 h1
  have h3 : ¬ p false 1 6 := fun t => c742 h t _x7 _x12 _x16 _x19 h1
  have h4 : p true 0 5 := Classical.byContradiction (fun t => c5 h h2 t)
  have h5 : p true 1 6 := Classical.byContradiction (fun t => c11 h h3 t)
  exact c617 h _x27 h4 _x38 _x37 _x30 h5
theorem c5621 (_x28 : p true 1 2) (_x9 : p false 1 4) (_x27 : p true 0 6) (_x31 : p true 1 5) (_x19 : p false 4 5) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h1 : ¬ p true 5 6 := fun t => c311 h _x27 _x23 _x28 _x29 _x38 t
  have h2 : ¬ p true 3 6 := fun t => c315 h _x27 _x23 _x28 _x31 _x38 t
  have h3 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h1)
  have h4 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h2)
  exact c752 h _x9 h0 _x12 h4 h3 _x19
theorem c5622 (_x32 : p true 1 6) (_x28 : ¬ p true 1 2) (_x30 : ¬ p true 1 4) (_x41 : ¬ p true 4 6) (_x37 : p true 3 4) (_x35 : ¬ p true 2 5) (_x27 : p true 0 6) (_x31 : p true 1 5) (_x36 : ¬ p true 2 6) (_x24 : p true 0 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 0 4 := fun t => c599 h _x27 t _x37 _x38 _x31 _x32
  have h1 : ¬ p true 2 3 := fun t => c327 h _x27 _x23 t _x38 _x31 _x32
  have h2 : ¬ p true 4 5 := fun t => c567 h _x27 _x24 _x37 t _x31 _x32
  exact c1489 h _x28 h1 _x35 _x36 h0 _x30 h2 _x41
theorem c5623 (_x6 : ¬ p false 0 6) (_x4 : p false 0 4) (_x24 : p true 0 3) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p false 1 5 := fun t => c5611 h t _x4 _x24 _x12 _x29 _x23 _x38
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h h0 t)
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c5609 h t _x24 _x12 _x29 _x23 _x38)
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c5560 h t _x24 _x12 _x29 _x23 _x38)
  have h4 : ¬ p true 2 6 := fun t => c5522 h t _x24 _x12 _x29 _x23 _x38
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h4)
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c5504 h t _x24 _x12 _x29 _x23 _x38)
  have h7 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h8 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h9 : ¬ p true 2 5 := fun t => c5619 h t _x6 _x4 _x24 _x12 _x29 _x23 _x38
  have h10 : p true 3 4 := Classical.byContradiction (fun t => c5617 h h9 t _x6 _x4 _x24 _x12 _x29 _x23 _x38)
  have h11 : ¬ p true 4 6 := fun t => c527 h h8 h6 h1 _x38 h10 t
  have h12 : ¬ p true 1 4 := fun t => c5620 h t h10 h8 h1 _x4 h2 h3 h5 _x24 h7 _x12 _x38
  have h13 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h12)
  have h14 : ¬ p true 1 2 := fun t => c5621 h t h13 h8 h1 h3 _x12 _x29 _x23 _x38
  have h15 : ¬ p true 1 6 := fun t => c5622 h t h14 h12 h11 h10 h9 h8 h1 h4 _x24 _x23 _x38
  have h16 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h15)
  have h17 : ¬ p false 5 6 := fun t => c742 h h16 h7 _x12 h2 h3 t
  have h18 : p true 5 6 := Classical.byContradiction (fun t => c21 h h17 t)
  have h19 : ¬ p true 4 5 := fun t => c503 h h8 h6 _x29 h10 t h18
  have h20 : ¬ p true 0 4 := fun t => c595 h h8 t h10 _x29 h1 h18
  have h21 : ¬ p true 2 3 := fun t => c323 h h8 _x23 t _x29 h1 h18
  exact c1489 h h14 h21 h9 h4 h20 h12 h19 h11
theorem c5624 (_x25 : ¬ p true 0 4) (_x41 : ¬ p true 4 6) (_x33 : ¬ p true 2 3) (_x35 : ¬ p true 2 5) (_x28 : ¬ p true 1 2) (_x39 : p true 3 6) (_x30 : ¬ p true 1 4) (_x32 : p true 1 6) (_x26 : p true 0 5) (_x36 : ¬ p true 2 6) (_x22 : p true 0 1) (_x24 : p true 0 3) (_x38 : p true 3 5) : False := by
  have h0 : p true 3 4 := Classical.byContradiction (fun t => c5023 h t _x25 _x30 _x36 _x38 _x22 _x33 _x32 _x28 _x24 _x35)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c1489 h _x28 _x33 _x35 _x36 _x25 _x30 t _x41)
  exact c539 h _x26 _x22 _x32 _x39 h0 h1
theorem c5625 (_x41 : ¬ p true 4 6) (_x42 : p true 5 6) (_x33 : ¬ p true 2 3) (_x35 : ¬ p true 2 5) (_x28 : ¬ p true 1 2) (_x39 : p true 3 6) (_x30 : ¬ p true 1 4) (_x32 : p true 1 6) (_x26 : p true 0 5) (_x36 : ¬ p true 2 6) (_x22 : p true 0 1) (_x24 : p true 0 3) (_x38 : p true 3 5) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c5624 h t _x41 _x33 _x35 _x28 _x39 _x30 _x32 _x26 _x36 _x22 _x24 _x38)
  have h1 : ¬ p true 3 4 := fun t => c547 h h0 _x22 _x32 _x42 _x38 t
  have h2 : ¬ p true 4 5 := fun t => c541 h h0 _x22 _x32 _x39 _x38 t
  exact c1487 h _x28 _x33 _x35 _x36 _x30 h1 h2 _x41
theorem c5626 (_x30 : ¬ p true 1 4) (_x4 : p false 0 4) (_x24 : p true 0 3) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c5609 h t _x24 _x12 _x29 _x23 _x38)
  have h1 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c5623 h t _x4 _x24 _x12 _x29 _x23 _x38)
  have h3 : ¬ p false 1 6 := fun t => c260 h h2 _x4 h0 _x12 h1 t
  have h4 : p true 1 6 := Classical.byContradiction (fun t => c11 h h3 t)
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c5560 h t _x24 _x12 _x29 _x23 _x38)
  have h6 : ¬ p true 2 6 := fun t => c5522 h t _x24 _x12 _x29 _x23 _x38
  have h7 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h6)
  have h8 : ¬ p false 0 5 := fun t => c740 h h2 t h5 h0 _x12 h7
  have h9 : p true 0 5 := Classical.byContradiction (fun t => c5 h h8 t)
  have h10 : ¬ p false 1 5 := fun t => c5611 h t _x4 _x24 _x12 _x29 _x23 _x38
  have h11 : p true 1 5 := Classical.byContradiction (fun t => c10 h h10 t)
  have h12 : p true 0 1 := Classical.byContradiction (fun t => c5504 h t _x24 _x12 _x29 _x23 _x38)
  have h13 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h14 : ¬ p false 3 6 := fun t => c250 h h2 _x4 h13 h1 _x12 t
  have h15 : p true 3 6 := Classical.byContradiction (fun t => c18 h h14 t)
  have h16 : ¬ p true 1 2 := fun t => c319 h h9 _x23 t h4 h15 _x38
  have h17 : ¬ p true 2 5 := fun t => c305 h _x23 h12 h4 h15 _x38 t
  have h18 : ¬ p true 2 3 := fun t => c329 h h9 _x23 t h15 h4 h11
  have h19 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h17)
  have h20 : ¬ p false 5 6 := fun t => c714 h h2 _x4 h0 _x12 h19 t
  have h21 : p true 5 6 := Classical.byContradiction (fun t => c21 h h20 t)
  have h22 : p true 4 6 := Classical.byContradiction (fun t => c5625 h t h21 h18 h17 h16 h15 _x30 h4 h9 h6 h12 _x24 _x38)
  have h23 : ¬ p true 4 5 := fun t => c5551 h h22 h0 h21 t h12 _x24 h1 _x12 _x29 _x38
  have h24 : ¬ p true 3 4 := fun t => c543 h h9 h12 h4 h22 t _x38
  have h25 : ¬ p true 0 4 := fun t => c509 h t h12 _x29 _x38 h21 h22
  exact c1491 h h16 h18 h17 h6 h25 _x30 h24 h23
theorem c5627 (_x35 : ¬ p true 2 5) (_x30 : p true 1 4) (_x32 : p true 1 6) (_x6 : p false 0 6) (_x31 : p true 1 5) (_x4 : p false 0 4) (_x16 : p false 3 4) (_x19 : p false 4 5) (_x36 : ¬ p true 2 6) (_x22 : p true 0 1) (_x24 : p true 0 3) (_x12 : p false 2 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h1 : ¬ p false 0 5 := fun t => c740 h _x6 t _x19 _x16 _x12 h0
  have h2 : p true 0 5 := Classical.byContradiction (fun t => c5 h h1 t)
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h4 : ¬ p false 3 6 := fun t => c722 h _x6 _x4 _x19 h3 _x12 t
  have h5 : ¬ p false 5 6 := fun t => c714 h _x6 _x4 _x16 _x12 h3 t
  have h6 : p true 3 6 := Classical.byContradiction (fun t => c18 h h4 t)
  have h7 : p true 5 6 := Classical.byContradiction (fun t => c21 h h5 t)
  have h8 : ¬ p true 1 2 := fun t => c319 h h2 _x23 t _x32 h6 _x38
  have h9 : ¬ p true 0 4 := fun t => c593 h h2 t _x30 _x32 h6 _x38
  have h10 : ¬ p true 2 3 := fun t => c329 h h2 _x23 t h6 _x32 _x31
  have h11 : ¬ p true 4 6 := fun t => c523 h h2 _x22 _x30 t h6 _x38
  have h12 : ¬ p true 4 5 := fun t => c579 h h2 _x24 h6 _x32 _x30 t
  have h13 : ¬ p true 3 4 := fun t => c565 h h2 _x24 t _x30 _x32 h7
  exact c1488 h h8 h10 _x35 _x36 h9 h13 h12 h11
theorem c5628 (_x4 : p false 0 4) (_x24 : p true 0 3) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c5609 h t _x24 _x12 _x29 _x23 _x38)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c5560 h t _x24 _x12 _x29 _x23 _x38)
  have h2 : ¬ p true 2 6 := fun t => c5522 h t _x24 _x12 _x29 _x23 _x38
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c5504 h t _x24 _x12 _x29 _x23 _x38)
  have h4 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h5 : ¬ p false 1 5 := fun t => c5611 h t _x4 _x24 _x12 _x29 _x23 _x38
  have h6 : p true 1 5 := Classical.byContradiction (fun t => c10 h h5 t)
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c5623 h t _x4 _x24 _x12 _x29 _x23 _x38)
  have h8 : ¬ p false 1 6 := fun t => c260 h h7 _x4 h0 _x12 h4 t
  have h9 : p true 1 6 := Classical.byContradiction (fun t => c11 h h8 t)
  have h10 : p true 1 4 := Classical.byContradiction (fun t => c5626 h t _x4 _x24 _x12 _x29 _x23 _x38)
  have h11 : ¬ p true 2 4 := fun t => c93 h _x24 _x23 t h10 h6 _x38
  have h12 : p true 2 5 := Classical.byContradiction (fun t => c5627 h t h10 h9 h7 h6 _x4 h0 h1 h2 h3 _x24 _x12 _x23 _x38)
  have h13 : ¬ p true 3 4 := fun t => c101 h _x24 _x23 h12 h6 h10 t
  have h14 : ¬ p true 0 6 := fun t => c335 h t _x23 h12 _x38 _x29 h9
  have h15 : ¬ p true 5 6 := fun t => c337 h _x24 _x23 h12 t h9 _x29
  have h16 : ¬ p true 3 6 := fun t => c305 h _x23 h3 h9 t _x38 h12
  have h17 : ¬ p true 0 4 := fun t => c103 h t _x23 h12 _x38 _x29 h10
  have h18 : ¬ p true 4 5 := fun t => c105 h _x24 _x23 h12 t h10 _x29
  exact c1843 h h17 h11 h13 h18 h14 h2 h16 h15
theorem c5629 (_x6 : p false 0 6) (_x9 : ¬ p false 1 4) (_x10 : ¬ p false 1 5) (_x8 : ¬ p false 1 3) (_x11 : ¬ p false 1 6) (_x21 : p false 5 6) (_x14 : p false 2 5) (_x4 : ¬ p false 0 4) (_x16 : p false 3 4) (_x19 : p false 4 5) (_x15 : p false 2 6) (_x12 : p false 2 3) : False := by
  have h0 : ¬ p false 0 5 := fun t => c740 h _x6 t _x19 _x16 _x12 _x15
  have h1 : ¬ p false 0 3 := fun t => c686 h _x6 t _x16 _x19 _x14 _x15
  have h2 : ¬ p false 0 2 := fun t => c622 h _x6 t _x12 _x16 _x19 _x21
  exact c882 h h2 h1 _x4 h0 _x8 _x9 _x10 _x11
theorem c5630 (_x5 : ¬ p false 0 5) (_x6 : ¬ p false 0 6) (_x9 : ¬ p false 1 4) (_x10 : ¬ p false 1 5) (_x8 : ¬ p false 1 3) (_x11 : ¬ p false 1 6) (_x21 : p false 5 6) (_x4 : ¬ p false 0 4) (_x16 : p false 3 4) (_x19 : p false 4 5) (_x15 : p false 2 6) : False := by
  have h0 : p false 0 3 := Classical.byContradiction (fun t => c862 h t _x4 _x5 _x6 _x8 _x9 _x10 _x11)
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c867 h t _x4 _x5 _x6 _x8 _x9 _x10 _x11)
  exact c668 h h0 h1 _x15 _x21 _x19 _x16
theorem c5631 (_x18 : p false 3 6) (_x21 : p false 5 6) (_x20 : p false 4 6) (_x14 : p false 2 5) (_x4 : ¬ p false 0 4) (_x16 : p false 3 4) (_x19 : p false 4 5) (_x15 : p false 2 6) (_x7 : p false 1 2) (_x12 : p false 2 3) : False := by
  have h0 : ¬ p false 1 5 := fun t => c744 h t _x7 _x12 _x16 _x20 _x21
  have h1 : ¬ p false 1 3 := fun t => c788 h t _x7 _x15 _x21 _x19 _x16
  have h2 : ¬ p false 1 6 := fun t => c742 h t _x7 _x12 _x16 _x19 _x21
  have h3 : ¬ p false 1 4 := fun t => c752 h t _x7 _x12 _x18 _x21 _x19
  have h4 : ¬ p false 0 6 := fun t => c5629 h t h3 h0 h1 h2 _x21 _x14 _x4 _x16 _x19 _x15 _x12
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c5630 h t h4 h3 h0 h1 h2 _x21 _x4 _x16 _x19 _x15)
  have h6 : ¬ p false 0 2 := fun t => c658 h h5 t _x15 _x18 _x16 _x19
  have h7 : ¬ p false 0 3 := fun t => c678 h h5 t _x12 _x15 _x20 _x19
  exact c877 h h6 h7 _x4 h4 h1 h3 h0 h2
theorem c5632 (_x32 : p true 1 6) (_x31 : p true 1 5) (_x14 : p false 2 5) (_x30 : p true 1 4) (_x4 : ¬ p false 0 4) (_x16 : p false 3 4) (_x19 : p false 4 5) (_x15 : p false 2 6) (_x24 : p true 0 3) (_x7 : p false 1 2) (_x12 : p false 2 3) (_x38 : p true 3 5) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h1 : ¬ p true 4 6 := fun t => c573 h h0 _x24 _x38 _x31 _x32 t
  have h2 : ¬ p true 5 6 := fun t => c577 h h0 _x24 _x38 t _x32 _x30
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h1)
  have h4 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h2)
  have h5 : ¬ p false 3 6 := fun t => c5631 h t h4 h3 _x14 _x4 _x16 _x19 _x15 _x7 _x12
  have h6 : p true 3 6 := Classical.byContradiction (fun t => c18 h h5 t)
  have h7 : ¬ p true 0 5 := fun t => c593 h t h0 _x30 _x32 h6 _x38
  have h8 : ¬ p true 0 6 := fun t => c591 h t h0 _x30 _x31 _x38 h6
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h7)
  have h10 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h8)
  exact c740 h h10 h9 _x19 _x16 _x12 _x15
theorem c5633 (_x31 : p true 1 5) (_x14 : p false 2 5) (_x30 : p true 1 4) (_x4 : ¬ p false 0 4) (_x16 : p false 3 4) (_x19 : p false 4 5) (_x15 : p false 2 6) (_x24 : p true 0 3) (_x7 : p false 1 2) (_x12 : p false 2 3) (_x38 : p true 3 5) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h1 : ¬ p true 1 6 := fun t => c5632 h t _x31 _x14 _x30 _x4 _x16 _x19 _x15 _x24 _x7 _x12 _x38
  have h2 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h1)
  have h3 : ¬ p false 5 6 := fun t => c742 h h2 _x7 _x12 _x16 _x19 t
  have h4 : ¬ p false 3 6 := fun t => c770 h h2 _x7 _x14 _x19 _x16 t
  have h5 : p true 5 6 := Classical.byContradiction (fun t => c21 h h3 t)
  have h6 : p true 3 6 := Classical.byContradiction (fun t => c18 h h4 t)
  exact c585 h h0 _x24 h6 h5 _x31 _x30
theorem c5634 (_x30 : p true 1 4) (_x24 : p true 0 3) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p false 0 4 := fun t => c5628 h t _x24 _x12 _x29 _x23 _x38
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c4 h h0 t)
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c5609 h t _x24 _x12 _x29 _x23 _x38)
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c5560 h t _x24 _x12 _x29 _x23 _x38)
  have h4 : ¬ p true 2 6 := fun t => c5522 h t _x24 _x12 _x29 _x23 _x38
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h4)
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c5504 h t _x24 _x12 _x29 _x23 _x38)
  have h7 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h8 : ¬ p true 2 5 := fun t => c103 h h1 _x23 t _x38 _x29 _x30
  have h9 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h8)
  have h10 : ¬ p true 1 5 := fun t => c5633 h t h9 _x30 h0 h2 h3 h5 _x24 h7 _x12 _x38
  have h11 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h10)
  have h12 : ¬ p false 1 6 := fun t => c860 h t h11 h3 h2 _x12 h5
  have h13 : ¬ p false 3 6 := fun t => c778 h h11 h7 h5 t h2 h3
  have h14 : p true 1 6 := Classical.byContradiction (fun t => c11 h h12 t)
  have h15 : p true 3 6 := Classical.byContradiction (fun t => c18 h h13 t)
  have h16 : ¬ p true 4 5 := fun t => c541 h h1 h6 h14 h15 _x38 t
  have h17 : ¬ p true 2 4 := fun t => c213 h _x24 _x23 t _x30 h14 h15
  have h18 : ¬ p true 5 6 := fun t => c577 h h1 _x24 _x38 t h14 _x30
  have h19 : ¬ p true 0 5 := fun t => c593 h t h1 _x30 h14 h15 _x38
  have h20 : ¬ p true 2 3 := fun t => c209 h h1 _x23 t h15 h14 _x30
  have h21 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h18)
  have h22 : p true 1 2 := Classical.byContradiction (fun t => c1539 h t h20 h17 h4 h19 h10 h16 h18)
  have h23 : ¬ p false 4 6 := fun t => c744 h h11 h7 _x12 h2 t h21
  have h24 : ¬ p true 4 6 := fun t => c193 h h1 _x23 h22 _x29 h15 t
  exact c20 h h23 h24
theorem c5635 (_x27 : p true 0 6) (_x21 : p false 5 6) (_x24 : p true 0 3) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c5609 h t _x24 _x12 _x29 _x23 _x38)
  have h1 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c5560 h t _x24 _x12 _x29 _x23 _x38)
  have h3 : ¬ p false 1 6 := fun t => c742 h t h1 _x12 h0 h2 _x21
  have h4 : p true 1 6 := Classical.byContradiction (fun t => c11 h h3 t)
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c5504 h t _x24 _x12 _x29 _x23 _x38)
  have h6 : ¬ p true 1 4 := fun t => c5634 h t _x24 _x12 _x29 _x23 _x38
  have h7 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h6)
  have h8 : ¬ p false 3 6 := fun t => c752 h h7 h1 _x12 t _x21 h2
  have h9 : p true 3 6 := Classical.byContradiction (fun t => c18 h h8 t)
  have h10 : ¬ p true 2 5 := fun t => c305 h _x23 h5 h4 h9 _x38 t
  have h11 : ¬ p false 0 4 := fun t => c5628 h t _x24 _x12 _x29 _x23 _x38
  have h12 : p true 0 4 := Classical.byContradiction (fun t => c4 h h11 t)
  have h13 : ¬ p true 4 5 := fun t => c541 h h12 h5 h4 h9 _x38 t
  have h14 : ¬ p true 2 6 := fun t => c5522 h t _x24 _x12 _x29 _x23 _x38
  have h15 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h14)
  have h16 : ¬ p false 1 5 := fun t => c836 h t h7 h0 _x12 h15 _x21
  have h17 : p true 1 5 := Classical.byContradiction (fun t => c10 h h16 t)
  have h18 : ¬ p true 4 6 := fun t => c573 h h12 _x24 _x38 h17 h4 t
  have h19 : ¬ p true 2 3 := fun t => c327 h _x27 _x23 t _x38 h17 h4
  have h20 : ¬ p true 1 2 := fun t => c5621 h t h7 _x27 h17 h2 _x12 _x29 _x23 _x38
  have h21 : ¬ p true 3 4 := fun t => c599 h _x27 h12 t _x38 h17 h4
  exact c1487 h h20 h19 h10 h14 h6 h21 h13 h18
theorem c5636 (_x21 : p false 5 6) (_x24 : p true 0 3) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 1 4 := fun t => c5634 h t _x24 _x12 _x29 _x23 _x38
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h0)
  have h2 : ¬ p false 0 4 := fun t => c5628 h t _x24 _x12 _x29 _x23 _x38
  have h3 : p true 0 4 := Classical.byContradiction (fun t => c4 h h2 t)
  have h4 : p false 3 4 := Classical.byContradiction (fun t => c5609 h t _x24 _x12 _x29 _x23 _x38)
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c5560 h t _x24 _x12 _x29 _x23 _x38)
  have h6 : ¬ p true 2 6 := fun t => c5522 h t _x24 _x12 _x29 _x23 _x38
  have h7 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h6)
  have h8 : p true 0 1 := Classical.byContradiction (fun t => c5504 h t _x24 _x12 _x29 _x23 _x38)
  have h9 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h10 : ¬ p false 1 6 := fun t => c742 h t h9 _x12 h4 h5 _x21
  have h11 : ¬ p false 1 5 := fun t => c836 h t h1 h4 _x12 h7 _x21
  have h12 : ¬ p false 3 6 := fun t => c752 h h1 h9 _x12 t _x21 h5
  have h13 : p true 1 6 := Classical.byContradiction (fun t => c11 h h10 t)
  have h14 : p true 1 5 := Classical.byContradiction (fun t => c10 h h11 t)
  have h15 : p true 3 6 := Classical.byContradiction (fun t => c18 h h12 t)
  have h16 : ¬ p true 4 6 := fun t => c573 h h3 _x24 _x38 h14 h13 t
  have h17 : ¬ p true 4 5 := fun t => c541 h h3 h8 h13 h15 _x38 t
  have h18 : ¬ p true 2 5 := fun t => c305 h _x23 h8 h13 h15 _x38 t
  have h19 : ¬ p true 0 6 := fun t => c5635 h t _x21 _x24 _x12 _x29 _x23 _x38
  have h20 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h19)
  have h21 : ¬ p false 0 5 := fun t => c740 h h20 t h5 h4 _x12 h7
  have h22 : p true 0 5 := Classical.byContradiction (fun t => c5 h h21 t)
  have h23 : ¬ p true 1 2 := fun t => c319 h h22 _x23 t h13 h15 _x38
  have h24 : ¬ p true 3 4 := fun t => c601 h h22 h3 t h15 h13 h14
  have h25 : ¬ p true 2 3 := fun t => c329 h h22 _x23 t h15 h13 h14
  exact c1487 h h23 h25 h18 h6 h0 h24 h17 h16
theorem c5637 (_x32 : p true 1 6) (_x35 : ¬ p true 2 5) (_x42 : p true 5 6) (_x30 : ¬ p true 1 4) (_x25 : p true 0 4) (_x36 : ¬ p true 2 6) (_x22 : p true 0 1) (_x24 : p true 0 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 4 6 := fun t => c509 h _x25 _x22 _x29 _x38 _x42 t
  have h1 : ¬ p true 1 2 := fun t => c321 h _x24 _x23 t _x32 _x42 _x38
  have h2 : ¬ p true 2 3 := fun t => c309 h _x23 _x22 _x32 _x42 _x38 t
  have h3 : ¬ p true 4 5 := fun t => c561 h _x25 _x24 _x29 _x32 _x42 t
  have h4 : ¬ p true 3 4 := fun t => c547 h _x25 _x22 _x32 _x42 _x38 t
  exact c1487 h h1 h2 _x35 _x36 _x30 h4 h3 h0
theorem c5638 (_x31 : p true 1 5) (_x40 : ¬ p true 4 5) (_x39 : p true 3 6) (_x35 : ¬ p true 2 5) (_x41 : ¬ p true 4 6) (_x42 : p true 5 6) (_x30 : ¬ p true 1 4) (_x25 : p true 0 4) (_x36 : ¬ p true 2 6) (_x22 : p true 0 1) (_x24 : p true 0 3) (_x23 : p true 0 2) : False := by
  have h0 : ¬ p true 3 4 := fun t => c535 h _x25 _x22 _x31 _x42 _x39 t
  have h1 : ¬ p true 1 2 := fun t => c317 h _x24 _x23 t _x31 _x42 _x39
  have h2 : ¬ p true 2 3 := fun t => c297 h _x23 _x22 _x31 _x42 _x39 t
  exact c1487 h h1 h2 _x35 _x36 _x30 h0 _x40 _x41
theorem c5639 (_x35 : ¬ p true 2 5) (_x24 : p true 0 3) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c5504 h t _x24 _x12 _x29 _x23 _x38)
  have h1 : ¬ p false 0 4 := fun t => c5628 h t _x24 _x12 _x29 _x23 _x38
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c4 h h1 t)
  have h3 : ¬ p false 5 6 := fun t => c5636 h t _x24 _x12 _x29 _x23 _x38
  have h4 : p true 5 6 := Classical.byContradiction (fun t => c21 h h3 t)
  have h5 : ¬ p true 4 6 := fun t => c509 h h2 h0 _x29 _x38 h4 t
  have h6 : ¬ p true 1 4 := fun t => c5634 h t _x24 _x12 _x29 _x23 _x38
  have h7 : p false 3 4 := Classical.byContradiction (fun t => c5609 h t _x24 _x12 _x29 _x23 _x38)
  have h8 : p false 4 5 := Classical.byContradiction (fun t => c5560 h t _x24 _x12 _x29 _x23 _x38)
  have h9 : ¬ p true 2 6 := fun t => c5522 h t _x24 _x12 _x29 _x23 _x38
  have h10 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h9)
  have h11 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h12 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h13 : ¬ p true 1 6 := fun t => c5637 h t _x35 h4 h6 h2 h9 h0 _x24 _x29 _x23 _x38
  have h14 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h13)
  have h15 : ¬ p false 1 5 := fun t => c860 h h14 t h8 h7 _x12 h10
  have h16 : ¬ p false 3 6 := fun t => c770 h h14 h11 h12 h8 h7 t
  have h17 : p true 3 6 := Classical.byContradiction (fun t => c18 h h16 t)
  have h18 : ¬ p true 4 5 := fun t => c513 h h2 h0 _x29 h17 h4 t
  have h19 : ¬ p true 1 5 := fun t => c5638 h t h18 h17 _x35 h5 h4 h6 h2 h9 h0 _x24 _x23
  exact c10 h h15 h19
theorem c5640 (_x6 : p false 0 6) (_x14 : ¬ p false 2 5) (_x17 : ¬ p false 3 5) (_x10 : ¬ p false 1 5) (_x13 : p false 2 4) (_x11 : p false 1 6) (_x20 : p false 4 6) (_x21 : ¬ p false 5 6) (_x9 : p false 1 4) (_x4 : ¬ p false 0 4) (_x16 : p false 3 4) (_x7 : p false 1 2) (_x12 : p false 2 3) : False := by
  have h0 : ¬ p false 0 1 := fun t => c142 h _x6 t _x7 _x12 _x16 _x20
  have h1 : ¬ p false 0 3 := fun t => c244 h _x6 t _x16 _x13 _x7 _x11
  have h2 : ¬ p false 0 2 := fun t => c206 h _x6 t _x12 _x16 _x9 _x11
  exact c1085 h h0 h2 h1 _x4 _x10 _x14 _x17 _x21
theorem c5641 (_x1 : ¬ p false 0 1) (_x6 : ¬ p false 0 6) (_x14 : ¬ p false 2 5) (_x17 : ¬ p false 3 5) (_x10 : ¬ p false 1 5) (_x11 : p false 1 6) (_x21 : ¬ p false 5 6) (_x9 : p false 1 4) (_x4 : ¬ p false 0 4) (_x16 : p false 3 4) (_x15 : p false 2 6) : False := by
  have h0 : p false 0 2 := Classical.byContradiction (fun t => c1075 h _x1 t _x4 _x6 _x10 _x14 _x17 _x21)
  have h1 : p false 0 3 := Classical.byContradiction (fun t => c1070 h _x1 t _x4 _x6 _x10 _x14 _x17 _x21)
  exact c220 h h1 h0 _x15 _x11 _x9 _x16
theorem c5642 (_x24 : p true 0 3) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c5504 h t _x24 _x12 _x29 _x23 _x38)
  have h2 : ¬ p true 2 6 := fun t => c5522 h t _x24 _x12 _x29 _x23 _x38
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h2)
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c5560 h t _x24 _x12 _x29 _x23 _x38)
  have h5 : p false 3 4 := Classical.byContradiction (fun t => c5609 h t _x24 _x12 _x29 _x23 _x38)
  have h6 : ¬ p false 0 4 := fun t => c5628 h t _x24 _x12 _x29 _x23 _x38
  have h7 : p true 0 4 := Classical.byContradiction (fun t => c4 h h6 t)
  have h8 : ¬ p true 1 4 := fun t => c5634 h t _x24 _x12 _x29 _x23 _x38
  have h9 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h8)
  have h10 : ¬ p false 5 6 := fun t => c5636 h t _x24 _x12 _x29 _x23 _x38
  have h11 : p true 5 6 := Classical.byContradiction (fun t => c21 h h10 t)
  have h12 : ¬ p true 4 6 := fun t => c509 h h7 h1 _x29 _x38 h11 t
  have h13 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h12)
  have h14 : p true 2 5 := Classical.byContradiction (fun t => c5639 h t _x24 _x12 _x29 _x23 _x38)
  have h15 : ¬ p true 1 6 := fun t => c337 h _x24 _x23 h14 h11 t _x29
  have h16 : ¬ p true 3 6 := fun t => c285 h _x23 h1 _x29 t h11 h14
  have h17 : ¬ p true 2 4 := fun t => c43 h h7 h1 _x29 _x38 h14 t
  have h18 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h15)
  have h19 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h16)
  have h20 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h17)
  have h21 : ¬ p false 1 5 := fun t => c860 h h18 t h4 h5 _x12 h3
  have h22 : ¬ p false 3 5 := fun t => c758 h h18 h0 h20 h4 t h19
  have h23 : ¬ p false 2 5 := fun t => c770 h h18 h0 t h4 h5 h19
  have h24 : ¬ p false 0 6 := fun t => c5640 h t h23 h22 h21 h20 h18 h13 h10 h9 h6 h5 h0 _x12
  have h25 : p false 0 1 := Classical.byContradiction (fun t => c5641 h t h24 h23 h22 h21 h18 h10 h9 h6 h5 h3)
  have h26 : ¬ p false 0 3 := fun t => c148 h t h25 h0 h20 h13 h19
  have h27 : ¬ p false 0 2 := fun t => c176 h t h25 h9 h13 h19 _x12
  exact c5480 h h10 h18 h21 h24 h26 h27 h6 h19 h20 h9 h13 h0 _x12
theorem c5643 (_x15 : p false 2 6) (_x16 : p false 3 4) (_x19 : p false 4 5) (_x32 : ¬ p true 1 6) (_x18 : p false 3 6) (_x30 : ¬ p true 1 4) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h1 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h2 : ¬ p false 2 5 := fun t => c842 h h1 h0 _x19 t _x12 _x18
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h h2 t)
  have h4 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h5 : ¬ p false 5 6 := fun t => c752 h h0 h4 _x12 _x18 t _x19
  have h6 : p true 5 6 := Classical.byContradiction (fun t => c21 h h5 t)
  have h7 : ¬ p true 0 3 := fun t => c5642 h t _x12 _x29 _x23 _x38
  have h8 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h7)
  have h9 : ¬ p false 3 5 := fun t => c780 h h0 h4 _x15 _x18 t _x19
  have h10 : ¬ p false 0 4 := fun t => c248 h t h8 _x18 _x15 h4 h0
  have h11 : ¬ p false 0 2 := fun t => c220 h h8 t _x15 h1 h0 _x16
  have h12 : ¬ p false 0 6 := fun t => c242 h t h8 _x16 h0 h4 _x15
  have h13 : ¬ p false 1 5 := fun t => c778 h t h4 _x15 _x18 _x16 _x19
  have h14 : p true 0 4 := Classical.byContradiction (fun t => c4 h h10 t)
  have h15 : p true 0 6 := Classical.byContradiction (fun t => c6 h h12 t)
  have h16 : p false 0 1 := Classical.byContradiction (fun t => c1075 h t h11 h10 h12 h13 h2 h9 h5)
  have h17 : p true 1 5 := Classical.byContradiction (fun t => c10 h h13 t)
  have h18 : ¬ p true 1 2 := fun t => c5621 h t h0 h15 h17 _x19 _x12 _x29 _x23 _x38
  have h19 : ¬ p true 3 6 := fun t => c331 h h15 _x23 h3 h17 _x29 t
  have h20 : ¬ p true 2 3 := fun t => c323 h h15 _x23 t _x29 h17 h6
  have h21 : ¬ p true 3 4 := fun t => c595 h h15 h14 t _x29 h17 h6
  have h22 : ¬ p false 4 6 := fun t => c174 h h8 h16 h0 t _x15 _x12
  have h23 : p true 0 1 := Classical.byContradiction (fun t => c1255 h t h18 _x30 _x32 h7 h20 h21 h19)
  have h24 : p true 4 6 := Classical.byContradiction (fun t => c20 h h22 t)
  exact c509 h h14 h23 _x29 _x38 h6 h24
theorem c5644 (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x39 : ¬ p true 3 6) (_x31 : p true 1 5) (_x22 : ¬ p true 0 1) (_x42 : p true 5 6) (_x19 : p false 4 5) (_x32 : ¬ p true 1 6) (_x30 : ¬ p true 1 4) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h1 : ¬ p true 0 3 := fun t => c5642 h t _x12 _x29 _x23 _x38
  have h2 : ¬ p true 1 2 := fun t => c5621 h t h0 _x27 _x31 _x19 _x12 _x29 _x23 _x38
  have h3 : ¬ p true 2 3 := fun t => c323 h _x27 _x23 t _x29 _x31 _x42
  exact c1255 h _x22 h2 _x30 _x32 h1 h3 _x37 _x39
theorem c5645 (_x25 : p true 0 4) (_x31 : p true 1 5) (_x36 : p true 2 6) (_x16 : p false 3 4) (_x42 : p true 5 6) (_x19 : p false 4 5) (_x32 : ¬ p true 1 6) (_x30 : ¬ p true 1 4) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 0 3 := fun t => c5642 h t _x12 _x29 _x23 _x38
  have h1 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h0)
  have h2 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h3 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h4 : ¬ p false 0 5 := fun t => c114 h t h1 _x12 h3 h2 _x19
  have h5 : p true 0 5 := Classical.byContradiction (fun t => c5 h h4 t)
  have h6 : ¬ p true 3 6 := fun t => c343 h h5 _x23 _x36 t _x29 _x31
  have h7 : ¬ p true 0 1 := fun t => c281 h _x23 t _x29 _x38 _x42 _x36
  have h8 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h7)
  have h9 : ¬ p true 3 4 := fun t => c667 h _x25 _x23 _x36 _x42 _x38 t
  have h10 : ¬ p true 0 6 := fun t => c5644 h t h9 h6 _x31 h7 _x42 _x19 _x32 _x30 _x12 _x29 _x23 _x38
  have h11 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h10)
  have h12 : ¬ p false 4 6 := fun t => c142 h h11 h8 h3 _x12 _x16 t
  have h13 : p true 4 6 := Classical.byContradiction (fun t => c20 h h12 t)
  have h14 : ¬ p true 1 2 := fun t => c437 h _x25 _x23 t _x31 _x42 h13
  have h15 : ¬ p true 2 3 := fun t => c629 h _x25 _x23 t _x38 _x42 h13
  exact c1255 h h7 h14 _x30 _x32 h0 h15 h9 h6
theorem c5646 (_x31 : p true 1 5) (_x16 : p false 3 4) (_x19 : p false 4 5) (_x32 : ¬ p true 1 6) (_x18 : p false 3 6) (_x30 : ¬ p true 1 4) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h2 : ¬ p false 5 6 := fun t => c752 h h1 h0 _x12 _x18 t _x19
  have h3 : p true 5 6 := Classical.byContradiction (fun t => c21 h h2 t)
  have h4 : ¬ p false 2 6 := fun t => c5643 h t _x16 _x19 _x32 _x18 _x30 _x12 _x29 _x23 _x38
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c15 h h4 t)
  have h6 : ¬ p true 0 1 := fun t => c281 h _x23 t _x29 _x38 h3 h5
  have h7 : ¬ p true 0 3 := fun t => c5642 h t _x12 _x29 _x23 _x38
  have h8 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h7)
  have h9 : ¬ p false 0 5 := fun t => c114 h t h8 _x12 h0 h1 _x19
  have h10 : p true 0 5 := Classical.byContradiction (fun t => c5 h h9 t)
  have h11 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h12 : ¬ p true 3 6 := fun t => c343 h h10 _x23 h5 t _x29 _x31
  have h13 : ¬ p true 0 4 := fun t => c5645 h t _x31 h5 _x16 h3 _x19 _x32 _x30 _x12 _x29 _x23 _x38
  have h14 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h13)
  have h15 : ¬ p false 4 6 := fun t => c236 h h14 h8 _x12 h0 h11 t
  have h16 : ¬ p false 0 6 := fun t => c250 h t h14 h1 h0 _x12 _x18
  have h17 : p true 4 6 := Classical.byContradiction (fun t => c20 h h15 t)
  have h18 : p true 0 6 := Classical.byContradiction (fun t => c6 h h16 t)
  have h19 : ¬ p true 3 4 := fun t => c663 h h10 _x23 h5 h17 t _x38
  exact c5644 h h18 h19 h12 _x31 h6 h3 _x19 _x32 _x30 _x12 _x29 _x23 _x38
theorem c5647 (_x16 : p false 3 4) (_x19 : p false 4 5) (_x32 : ¬ p true 1 6) (_x18 : p false 3 6) (_x30 : ¬ p true 1 4) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h1 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h2 : ¬ p false 2 5 := fun t => c842 h h1 h0 _x19 t _x12 _x18
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h h2 t)
  have h4 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h5 : ¬ p false 5 6 := fun t => c752 h h0 h4 _x12 _x18 t _x19
  have h6 : p true 5 6 := Classical.byContradiction (fun t => c21 h h5 t)
  have h7 : ¬ p true 0 3 := fun t => c5642 h t _x12 _x29 _x23 _x38
  have h8 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h7)
  have h9 : ¬ p false 0 5 := fun t => c114 h t h8 _x12 h4 h0 _x19
  have h10 : p true 0 5 := Classical.byContradiction (fun t => c5 h h9 t)
  have h11 : ¬ p false 2 6 := fun t => c5643 h t _x16 _x19 _x32 _x18 _x30 _x12 _x29 _x23 _x38
  have h12 : p true 2 6 := Classical.byContradiction (fun t => c15 h h11 t)
  have h13 : ¬ p true 0 1 := fun t => c281 h _x23 t _x29 _x38 h6 h12
  have h14 : ¬ p true 1 5 := fun t => c5646 h t _x16 _x19 _x32 _x18 _x30 _x12 _x29 _x23 _x38
  have h15 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h14)
  have h16 : ¬ p false 4 6 := fun t => c750 h h15 h4 _x12 _x18 t _x19
  have h17 : ¬ p false 0 4 := fun t => c116 h t h8 _x12 h4 h15 _x19
  have h18 : p true 4 6 := Classical.byContradiction (fun t => c20 h h16 t)
  have h19 : p true 0 4 := Classical.byContradiction (fun t => c4 h h17 t)
  have h20 : ¬ p true 3 4 := fun t => c663 h h10 _x23 h12 h18 t _x38
  have h21 : ¬ p true 3 6 := fun t => c649 h h19 _x23 h3 _x38 t h18
  have h22 : ¬ p true 2 3 := fun t => c629 h h19 _x23 t _x38 h6 h18
  exact c1245 h h13 _x30 h14 _x32 h7 h22 h20 h21
theorem c5648 (_x10 : p false 1 5) (_x16 : ¬ p false 3 4) (_x19 : p false 4 5) (_x11 : p false 1 6) (_x18 : p false 3 6) (_x9 : p false 1 4) (_x3 : p false 0 3) (_x7 : p false 1 2) (_x12 : p false 2 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h1 : ¬ p false 0 5 := fun t => c114 h t _x3 _x12 _x7 _x9 _x19
  have h2 : p true 0 5 := Classical.byContradiction (fun t => c5 h h1 t)
  have h3 : ¬ p false 2 5 := fun t => c842 h _x11 _x9 _x19 t _x12 _x18
  have h4 : ¬ p false 5 6 := fun t => c752 h _x9 _x7 _x12 _x18 t _x19
  have h5 : ¬ p false 4 6 := fun t => c750 h _x10 _x7 _x12 _x18 t _x19
  have h6 : ¬ p false 2 4 := fun t => c858 h _x11 _x10 _x19 t _x12 _x18
  have h7 : ¬ p false 0 4 := fun t => c116 h t _x3 _x12 _x7 _x10 _x19
  have h8 : p true 4 6 := Classical.byContradiction (fun t => c20 h h5 t)
  have h9 : p false 3 5 := Classical.byContradiction (fun t => c1768 h h7 h6 _x16 h5 h1 h3 t h4)
  have h10 : ¬ p true 2 6 := fun t => c663 h h2 _x23 t h8 h0 _x38
  have h11 : ¬ p false 2 6 := fun t => c844 h _x11 _x9 _x19 h9 _x12 t
  exact c15 h h11 h10
theorem c5649 (_x19 : p false 4 5) (_x32 : ¬ p true 1 6) (_x18 : p false 3 6) (_x30 : ¬ p true 1 4) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h2 : ¬ p true 0 3 := fun t => c5642 h t _x12 _x29 _x23 _x38
  have h3 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h2)
  have h4 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h5 : ¬ p false 0 5 := fun t => c114 h t h3 _x12 h4 h1 _x19
  have h6 : ¬ p false 2 5 := fun t => c842 h h0 h1 _x19 t _x12 _x18
  have h7 : p true 0 5 := Classical.byContradiction (fun t => c5 h h5 t)
  have h8 : p true 2 5 := Classical.byContradiction (fun t => c14 h h6 t)
  have h9 : ¬ p false 3 4 := fun t => c5647 h t _x19 _x32 _x18 _x30 _x12 _x29 _x23 _x38
  have h10 : p true 3 4 := Classical.byContradiction (fun t => c16 h h9 t)
  have h11 : ¬ p false 1 5 := fun t => c5648 h t h9 _x19 h0 _x18 h1 h3 h4 _x12 _x23 _x38
  have h12 : p true 1 5 := Classical.byContradiction (fun t => c10 h h11 t)
  have h13 : ¬ p true 2 4 := fun t => c95 h h7 _x23 t h10 _x29 h12
  have h14 : ¬ p true 0 4 := fun t => c99 h t _x23 h8 h12 _x29 h10
  have h15 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h13)
  have h16 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h14)
  exact c246 h h16 h3 _x18 h0 h4 h15
theorem c5650 (_x4 : p false 0 4) (_x37 : p true 3 4) (_x31 : p true 1 5) (_x11 : p false 1 6) (_x18 : p false 3 6) (_x9 : p false 1 4) (_x3 : p false 0 3) (_x7 : p false 1 2) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) : False := by
  have h0 : ¬ p false 2 6 := fun t => c240 h _x4 _x3 _x12 t _x11 _x9
  have h1 : ¬ p false 4 6 := fun t => c236 h _x4 _x3 _x12 _x7 _x11 t
  have h2 : ¬ p false 2 4 := fun t => c246 h _x4 _x3 _x18 _x11 _x7 t
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c15 h h0 t)
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c20 h h1 t)
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c13 h h2 t)
  have h6 : ¬ p true 0 1 := fun t => c161 h _x23 t _x29 _x37 h4 h3
  have h7 : ¬ p true 2 5 := fun t => c809 h _x31 _x29 _x37 h4 h3 t
  have h8 : ¬ p true 5 6 := fun t => c805 h _x31 _x29 _x37 h5 h3 t
  have h9 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h6)
  have h10 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h7)
  have h11 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h8)
  exact c306 h _x3 h9 _x11 h11 h10 _x12
theorem c5651 (_x37 : p true 3 4) (_x31 : p true 1 5) (_x40 : p true 4 5) (_x32 : ¬ p true 1 6) (_x18 : p false 3 6) (_x9 : p false 1 4) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h1 : ¬ p true 0 3 := fun t => c5642 h t _x12 _x29 _x23 _x38
  have h2 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h1)
  have h3 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h4 : ¬ p false 0 4 := fun t => c5650 h t _x37 _x31 h0 _x18 _x9 h2 h3 _x12 _x29 _x23
  have h5 : p true 0 4 := Classical.byContradiction (fun t => c4 h h4 t)
  have h6 : ¬ p true 2 5 := fun t => c99 h h5 _x23 t _x31 _x29 _x37
  have h7 : ¬ p true 1 2 := fun t => c73 h h5 _x23 t _x29 _x38 _x40
  have h8 : ¬ p true 2 3 := fun t => c85 h h5 _x23 t _x29 _x31 _x40
  have h9 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h6)
  have h10 : ¬ p false 0 5 := fun t => c366 h t h2 _x18 h0 h3 h9
  have h11 : p true 0 5 := Classical.byContradiction (fun t => c5 h h10 t)
  have h12 : ¬ p true 2 4 := fun t => c95 h h11 _x23 t _x37 _x29 _x31
  have h13 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h12)
  have h14 : ¬ p false 0 6 := fun t => c238 h t h2 _x12 h13 _x9 h0
  have h15 : p true 0 6 := Classical.byContradiction (fun t => c6 h h14 t)
  have h16 : ¬ p true 5 6 := fun t => c595 h h15 h5 _x37 _x29 _x31 t
  have h17 : ¬ p true 4 6 := fun t => c611 h h15 h11 _x31 _x29 _x37 t
  have h18 : ¬ p true 3 6 := fun t => c603 h h15 h5 _x40 _x31 _x29 t
  exact c1587 h h7 h8 h12 h6 _x32 h18 h17 h16
theorem c5652 (_x13 : p false 2 4) (_x14 : p false 2 5) (_x4 : ¬ p false 0 4) (_x10 : ¬ p false 1 5) (_x32 : ¬ p true 1 6) (_x18 : p false 3 6) (_x30 : ¬ p true 1 4) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h1 : ¬ p false 4 5 := fun t => c5649 h t _x32 _x18 _x30 _x12 _x29 _x23 _x38
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c19 h h1 t)
  have h3 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h4 : ¬ p true 3 4 := fun t => c5651 h t h3 h2 _x32 _x18 h0 _x12 _x29 _x23 _x38
  have h5 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h4)
  have h6 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h7 : ¬ p false 5 6 := fun t => c774 h h0 h6 _x14 t _x18 h5
  have h8 : p true 5 6 := Classical.byContradiction (fun t => c21 h h7 t)
  have h9 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h10 : ¬ p true 2 3 := fun t => c85 h h9 _x23 t _x29 h3 h2
  have h11 : ¬ p true 1 2 := fun t => c73 h h9 _x23 t _x29 _x38 h2
  have h12 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h13 : ¬ p true 0 3 := fun t => c5642 h t _x12 _x29 _x23 _x38
  have h14 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h13)
  have h15 : ¬ p false 0 6 := fun t => c238 h t h14 _x12 _x13 h0 h12
  have h16 : ¬ p false 0 2 := fun t => c212 h h14 t _x13 h0 h12 _x18
  have h17 : ¬ p false 3 5 := fun t => c830 h h12 h0 _x13 _x14 t _x18
  have h18 : p true 0 6 := Classical.byContradiction (fun t => c6 h h15 t)
  have h19 : p false 0 1 := Classical.byContradiction (fun t => c1073 h t h16 _x4 h15 _x10 h17 h1 h7)
  have h20 : ¬ p true 3 6 := fun t => c603 h h18 h9 h2 h3 _x29 t
  have h21 : ¬ p false 2 6 := fun t => c168 h h14 h19 h0 _x13 t _x18
  have h22 : p true 0 1 := Classical.byContradiction (fun t => c1255 h t h11 _x30 _x32 h13 h10 h4 h20)
  have h23 : p true 2 6 := Classical.byContradiction (fun t => c15 h h21 t)
  exact c281 h _x23 h22 _x29 _x38 h8 h23
theorem c5653 (_x39 : p true 3 6) (_x25 : p true 0 4) (_x16 : p false 3 4) (_x31 : p true 1 5) (_x40 : p true 4 5) (_x9 : p false 1 4) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 0 3 := fun t => c5642 h t _x12 _x29 _x23 _x38
  have h1 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h0)
  have h2 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h3 : ¬ p true 2 6 := fun t => c661 h _x25 _x23 t _x39 _x38 _x40
  have h4 : ¬ p true 0 6 := fun t => c603 h t _x25 _x40 _x31 _x29 _x39
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h3)
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h4)
  exact c242 h h6 h1 _x16 _x9 h2 h5
theorem c5654 (_x4 : ¬ p false 0 4) (_x10 : ¬ p false 1 5) (_x32 : ¬ p true 1 6) (_x18 : p false 3 6) (_x30 : ¬ p true 1 4) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h1 : ¬ p false 4 5 := fun t => c5649 h t _x32 _x18 _x30 _x12 _x29 _x23 _x38
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c19 h h1 t)
  have h3 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h4 : ¬ p true 3 4 := fun t => c5651 h t h3 h2 _x32 _x18 h0 _x12 _x29 _x23 _x38
  have h5 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h4)
  have h6 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h7 : ¬ p true 0 3 := fun t => c5642 h t _x12 _x29 _x23 _x38
  have h8 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h7)
  have h9 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h10 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h11 : ¬ p true 1 2 := fun t => c73 h h10 _x23 t _x29 _x38 h2
  have h12 : ¬ p true 2 3 := fun t => c85 h h10 _x23 t _x29 h3 h2
  have h13 : ¬ p true 3 6 := fun t => c5653 h t h10 h5 h3 h2 h0 _x12 _x29 _x23 _x38
  have h14 : p true 0 1 := Classical.byContradiction (fun t => c1255 h t h11 _x30 _x32 h7 h12 h4 h13)
  have h15 : ¬ p true 2 4 := fun t => c45 h _x23 h14 _x29 _x38 h2 t
  have h16 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h15)
  have h17 : ¬ p false 0 6 := fun t => c238 h t h8 _x12 h16 h0 h6
  have h18 : ¬ p false 2 5 := fun t => c5652 h h16 t _x4 _x10 _x32 _x18 _x30 _x12 _x29 _x23 _x38
  have h19 : p true 0 6 := Classical.byContradiction (fun t => c6 h h17 t)
  have h20 : p true 2 5 := Classical.byContradiction (fun t => c14 h h18 t)
  have h21 : ¬ p true 4 6 := fun t => c507 h h19 h14 _x29 _x38 h2 t
  have h22 : ¬ p true 2 6 := fun t => c279 h h19 h14 _x29 _x38 h20 t
  have h23 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h21)
  have h24 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h22)
  exact c5549 h h23 h6 _x12 h5 h0 _x18 h18 h16 h1 h24 h9
theorem c5655 (_x10 : ¬ p false 1 5) (_x32 : ¬ p true 1 6) (_x18 : p false 3 6) (_x30 : ¬ p true 1 4) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p false 4 5 := fun t => c5649 h t _x32 _x18 _x30 _x12 _x29 _x23 _x38
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c19 h h0 t)
  have h2 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h3 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h4 : ¬ p true 0 3 := fun t => c5642 h t _x12 _x29 _x23 _x38
  have h5 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h4)
  have h6 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h7 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h8 : ¬ p true 3 4 := fun t => c5651 h t h7 h1 _x32 _x18 h3 _x12 _x29 _x23 _x38
  have h9 : p false 0 4 := Classical.byContradiction (fun t => c5654 h t _x10 _x32 _x18 _x30 _x12 _x29 _x23 _x38)
  have h10 : ¬ p false 2 6 := fun t => c240 h h9 h5 _x12 t h2 h3
  have h11 : ¬ p false 4 6 := fun t => c236 h h9 h5 _x12 h6 h2 t
  have h12 : ¬ p false 2 4 := fun t => c246 h h9 h5 _x18 h2 h6 t
  have h13 : p true 2 6 := Classical.byContradiction (fun t => c15 h h10 t)
  have h14 : p true 4 6 := Classical.byContradiction (fun t => c20 h h11 t)
  have h15 : p true 2 4 := Classical.byContradiction (fun t => c13 h h12 t)
  have h16 : ¬ p true 3 6 := fun t => c819 h h7 _x29 t h13 h15 h1
  have h17 : ¬ p true 0 1 := fun t => c413 h _x23 t h7 h1 h14 h13
  have h18 : ¬ p true 1 2 := fun t => c785 h _x29 t h13 h14 h1 _x38
  have h19 : ¬ p true 2 3 := fun t => c799 h h7 _x29 t h13 h14 h1
  exact c1255 h h17 h18 _x30 _x32 h4 h19 h8 h16
theorem c5656 (_x4 : p false 0 4) (_x37 : ¬ p true 3 4) (_x32 : ¬ p true 1 6) (_x18 : p false 3 6) (_x30 : ¬ p true 1 4) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c5655 h t _x32 _x18 _x30 _x12 _x29 _x23 _x38)
  have h2 : ¬ p false 4 5 := fun t => c5649 h t _x32 _x18 _x30 _x12 _x29 _x23 _x38
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c19 h h2 t)
  have h4 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h5 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h6 : ¬ p true 0 3 := fun t => c5642 h t _x12 _x29 _x23 _x38
  have h7 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h6)
  have h8 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h9 : ¬ p false 2 6 := fun t => c240 h _x4 h7 _x12 t h4 h5
  have h10 : ¬ p false 4 6 := fun t => c236 h _x4 h7 _x12 h8 h4 t
  have h11 : ¬ p false 2 4 := fun t => c246 h _x4 h7 _x18 h4 h8 t
  have h12 : ¬ p false 0 6 := fun t => c250 h t _x4 h5 h8 _x12 _x18
  have h13 : ¬ p false 0 5 := fun t => c140 h t _x4 h0 _x12 h8 h1
  have h14 : p true 2 6 := Classical.byContradiction (fun t => c15 h h9 t)
  have h15 : p true 4 6 := Classical.byContradiction (fun t => c20 h h10 t)
  have h16 : p true 2 4 := Classical.byContradiction (fun t => c13 h h11 t)
  have h17 : p true 0 6 := Classical.byContradiction (fun t => c6 h h12 t)
  have h18 : p true 0 5 := Classical.byContradiction (fun t => c5 h h13 t)
  have h19 : ¬ p true 1 2 := fun t => c785 h _x29 t h14 h15 h3 _x38
  have h20 : ¬ p true 3 6 := fun t => c643 h h18 _x23 h16 h15 t _x38
  have h21 : ¬ p true 0 1 := fun t => c45 h _x23 t _x29 _x38 h3 h16
  have h22 : ¬ p true 2 3 := fun t => c735 h h17 h18 _x38 t h16 h15
  exact c1255 h h21 h19 _x30 _x32 h6 h22 _x37 h20
theorem c5657 (_x22 : p true 0 1) (_x25 : p true 0 4) (_x16 : p false 3 4) (_x10 : p false 1 5) (_x19 : ¬ p false 4 5) (_x11 : p false 1 6) (_x18 : p false 3 6) (_x9 : p false 1 4) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h1 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h2 : ¬ p true 2 4 := fun t => c45 h _x23 _x22 _x29 _x38 h0 t
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h2)
  have h4 : ¬ p false 5 6 := fun t => c828 h _x10 _x9 h3 _x12 _x18 t
  have h5 : ¬ p false 2 5 := fun t => c852 h _x11 _x10 t h3 _x16 _x18
  have h6 : p true 5 6 := Classical.byContradiction (fun t => c21 h h4 t)
  have h7 : ¬ p true 2 6 := fun t => c281 h _x23 _x22 _x29 _x38 h6 t
  have h8 : ¬ p true 4 6 := fun t => c509 h _x25 _x22 _x29 _x38 h6 t
  have h9 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h7)
  have h10 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h8)
  exact c5549 h h10 _x11 _x12 _x16 _x9 _x18 h5 h3 _x19 h9 h1
theorem c5658 (_x15 : p false 2 6) (_x33 : p true 2 3) (_x1 : p false 0 1) (_x16 : p false 3 4) (_x40 : p true 4 5) (_x9 : p false 1 4) (_x3 : p false 0 3) (_x7 : p false 1 2) (_x12 : p false 2 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p false 0 6 := fun t => c242 h t _x3 _x16 _x9 _x7 _x15
  have h1 : ¬ p false 4 6 := fun t => c174 h _x3 _x1 _x9 t _x15 _x12
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c6 h h0 t)
  have h3 : p true 4 6 := Classical.byContradiction (fun t => c20 h h1 t)
  exact c627 h h2 _x23 _x33 _x38 _x40 h3
theorem c5659 (_x33 : p true 2 3) (_x1 : p false 0 1) (_x25 : p true 0 4) (_x16 : p false 3 4) (_x10 : p false 1 5) (_x40 : p true 4 5) (_x9 : p false 1 4) (_x3 : p false 0 3) (_x7 : p false 1 2) (_x12 : p false 2 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p false 2 6 := fun t => c5658 h t _x33 _x1 _x16 _x40 _x9 _x3 _x7 _x12 _x23 _x38
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c15 h h0 t)
  have h2 : ¬ p true 0 6 := fun t => c725 h t _x25 _x40 _x38 _x33 h1
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h2)
  have h4 : ¬ p false 5 6 := fun t => c354 h h3 _x3 _x12 _x7 _x10 t
  have h5 : ¬ p false 4 6 := fun t => c142 h h3 _x1 _x7 _x12 _x16 t
  have h6 : p true 5 6 := Classical.byContradiction (fun t => c21 h h4 t)
  have h7 : p true 4 6 := Classical.byContradiction (fun t => c20 h h5 t)
  exact c629 h _x25 _x23 _x33 _x38 h6 h7
theorem c5660 (_x37 : ¬ p true 3 4) (_x32 : ¬ p true 1 6) (_x18 : p false 3 6) (_x30 : ¬ p true 1 4) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c5655 h t _x32 _x18 _x30 _x12 _x29 _x23 _x38)
  have h1 : ¬ p false 4 5 := fun t => c5649 h t _x32 _x18 _x30 _x12 _x29 _x23 _x38
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c19 h h1 t)
  have h3 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h4 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h5 : ¬ p true 0 3 := fun t => c5642 h t _x12 _x29 _x23 _x38
  have h6 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h5)
  have h7 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h8 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h9 : ¬ p false 0 4 := fun t => c5656 h t _x37 _x32 _x18 _x30 _x12 _x29 _x23 _x38
  have h10 : p true 0 4 := Classical.byContradiction (fun t => c4 h h9 t)
  have h11 : ¬ p true 1 2 := fun t => c73 h h10 _x23 t _x29 _x38 h2
  have h12 : ¬ p true 0 1 := fun t => c5657 h t h10 h8 h0 h1 h3 _x18 h4 _x12 _x29 _x23 _x38
  have h13 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h12)
  have h14 : ¬ p true 2 3 := fun t => c5659 h t h13 h10 h8 h0 h2 h4 h6 h7 _x12 _x23 _x38
  have h15 : p true 3 6 := Classical.byContradiction (fun t => c1255 h h12 h11 _x30 _x32 h5 h14 _x37 t)
  have h16 : ¬ p true 2 6 := fun t => c661 h h10 _x23 t h15 _x38 h2
  have h17 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h16)
  have h18 : ¬ p false 2 5 := fun t => c840 h h0 h4 h8 _x18 h17 t
  have h19 : ¬ p false 4 6 := fun t => c174 h h6 h13 h4 t h17 _x12
  have h20 : p true 2 5 := Classical.byContradiction (fun t => c14 h h18 t)
  have h21 : p true 4 6 := Classical.byContradiction (fun t => c20 h h19 t)
  exact c649 h h10 _x23 h20 _x38 h15 h21
theorem c5664 (_x41 : p true 4 6) (_x36 : p true 2 6) (_x37 : p true 3 4) (_x10 : p false 1 5) (_x11 : p false 1 6) (_x18 : p false 3 6) (_x3 : p false 0 3) (_x7 : p false 1 2) (_x12 : p false 2 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 0 5 := fun t => c663 h t _x23 _x36 _x41 _x37 _x38
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h0)
  have h2 : ¬ p false 2 5 := fun t => c366 h h1 _x3 _x18 _x11 _x7 t
  have h3 : ¬ p false 0 6 := fun t => c370 h t h1 _x10 _x7 _x12 _x18
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c14 h h2 t)
  have h5 : p true 0 6 := Classical.byContradiction (fun t => c6 h h3 t)
  exact c647 h h5 _x23 h4 _x38 _x37 _x41
theorem c5665 (_x36 : p true 2 6) (_x37 : p true 3 4) (_x10 : p false 1 5) (_x11 : p false 1 6) (_x18 : p false 3 6) (_x9 : p false 1 4) (_x3 : p false 0 3) (_x7 : p false 1 2) (_x12 : p false 2 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 4 6 := fun t => c5664 h t _x36 _x37 _x10 _x11 _x18 _x3 _x7 _x12 _x23 _x38
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h0)
  have h2 : ¬ p false 0 6 := fun t => c234 h t _x3 _x12 _x7 _x9 h1
  have h3 : ¬ p false 0 4 := fun t => c236 h t _x3 _x12 _x7 _x11 h1
  have h4 : ¬ p false 2 5 := fun t => c848 h _x10 _x9 h1 _x18 _x12 t
  have h5 : p true 0 6 := Classical.byContradiction (fun t => c6 h h2 t)
  have h6 : p true 0 4 := Classical.byContradiction (fun t => c4 h h3 t)
  have h7 : p true 2 5 := Classical.byContradiction (fun t => c14 h h4 t)
  exact c719 h h5 h6 _x37 _x38 h7 _x36
theorem c5666 (_x20 : p false 4 6) (_x15 : p false 2 6) (_x37 : p true 3 4) (_x10 : p false 1 5) (_x40 : p true 4 5) (_x18 : p false 3 6) (_x9 : p false 1 4) (_x3 : p false 0 3) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) : False := by
  have h0 : ¬ p false 2 5 := fun t => c848 h _x10 _x9 _x20 _x18 _x12 t
  have h1 : ¬ p false 0 1 := fun t => c174 h _x3 t _x9 _x20 _x15 _x12
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h h0 t)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h h1 t)
  exact c41 h _x23 h3 _x29 _x37 _x40 h2
theorem c5667 (_x14 : ¬ p false 2 5) (_x15 : p false 2 6) (_x37 : p true 3 4) (_x10 : p false 1 5) (_x40 : p true 4 5) (_x18 : p false 3 6) (_x9 : p false 1 4) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 0 3 := fun t => c5642 h t _x12 _x29 _x23 _x38
  have h1 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h0)
  have h2 : ¬ p false 4 6 := fun t => c5666 h t _x15 _x37 _x10 _x40 _x18 _x9 h1 _x12 _x29 _x23
  have h3 : p true 4 6 := Classical.byContradiction (fun t => c20 h h2 t)
  have h4 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h5 : ¬ p false 0 5 := fun t => c368 h t h1 _x18 _x15 h4 _x10
  have h6 : ¬ p false 0 4 := fun t => c248 h t h1 _x18 _x15 h4 _x9
  have h7 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h8 : ¬ p true 0 1 := fun t => c41 h _x23 t _x29 _x37 _x40 h7
  have h9 : ¬ p true 0 6 := fun t => c647 h t _x23 h7 _x38 _x37 h3
  have h10 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h8)
  have h11 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h9)
  have h12 : ¬ p false 2 4 := fun t => c168 h h1 h10 _x9 t _x15 _x18
  have h13 : ¬ p false 5 6 := fun t => c294 h h1 h10 _x10 t _x15 _x12
  have h14 : ¬ p false 3 4 := fun t => c242 h h11 h1 t _x9 h4 _x15
  have h15 : ¬ p false 3 5 := fun t => c362 h h11 h1 t _x10 h4 _x15
  exact c1768 h h6 h12 h14 h2 h5 _x14 h15 h13
theorem c5668 (_x32 : ¬ p true 1 6) (_x18 : p false 3 6) (_x30 : ¬ p true 1 4) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h1 : ¬ p true 0 3 := fun t => c5642 h t _x12 _x29 _x23 _x38
  have h2 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h1)
  have h3 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h4 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h5 : ¬ p false 4 5 := fun t => c5649 h t _x32 _x18 _x30 _x12 _x29 _x23 _x38
  have h6 : p true 4 5 := Classical.byContradiction (fun t => c19 h h5 t)
  have h7 : p false 1 5 := Classical.byContradiction (fun t => c5655 h t _x32 _x18 _x30 _x12 _x29 _x23 _x38)
  have h8 : p true 3 4 := Classical.byContradiction (fun t => c5660 h t _x32 _x18 _x30 _x12 _x29 _x23 _x38)
  have h9 : ¬ p true 2 6 := fun t => c5665 h t h8 h7 h4 _x18 h0 h2 h3 _x12 _x23 _x38
  have h10 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h9)
  have h11 : ¬ p false 4 6 := fun t => c5666 h t h10 h8 h7 h6 _x18 h0 h2 _x12 _x29 _x23
  have h12 : p true 4 6 := Classical.byContradiction (fun t => c20 h h11 t)
  have h13 : p false 2 5 := Classical.byContradiction (fun t => c5667 h t h10 h8 h7 h6 _x18 h0 _x12 _x29 _x23 _x38)
  have h14 : ¬ p false 0 6 := fun t => c358 h t h2 _x12 h13 h7 h4
  have h15 : ¬ p false 0 1 := fun t => c288 h h2 t h7 h13 h10 _x18
  have h16 : p true 0 6 := Classical.byContradiction (fun t => c6 h h14 t)
  have h17 : p true 0 1 := Classical.byContradiction (fun t => c1 h h15 t)
  exact c507 h h16 h17 _x29 _x38 h6 h12
theorem c5669 (_x41 : p true 4 6) (_x36 : ¬ p true 2 6) (_x37 : p true 3 4) (_x32 : p true 1 6) (_x18 : p false 3 6) (_x9 : p false 1 4) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 0 3 := fun t => c5642 h t _x12 _x29 _x23 _x38
  have h1 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h0)
  have h2 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h4 : ¬ p false 0 4 := fun t => c248 h t h1 _x18 h3 h2 _x9
  have h5 : p true 0 4 := Classical.byContradiction (fun t => c4 h h4 t)
  have h6 : ¬ p true 2 3 := fun t => c205 h h5 _x23 t _x29 _x32 _x41
  have h7 : ¬ p true 0 5 := fun t => c607 h t h5 _x41 _x32 _x29 _x38
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h7)
  have h9 : ¬ p false 1 5 := fun t => c368 h h8 h1 _x18 h3 h2 t
  have h10 : ¬ p false 4 5 := fun t => c114 h h8 h1 _x12 h2 _x9 t
  have h11 : p true 1 5 := Classical.byContradiction (fun t => c10 h h9 t)
  have h12 : ¬ p true 2 5 := fun t => c99 h h5 _x23 t h11 _x29 _x37
  have h13 : ¬ p true 1 2 := fun t => c79 h h5 _x23 t h11 _x38 _x37
  have h14 : ¬ p true 0 6 := fun t => c599 h t h5 _x37 _x38 h11 _x32
  have h15 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h12)
  have h16 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h14)
  have h17 : p true 0 1 := Classical.byContradiction (fun t => c949 h t h0 h7 h14 h13 h6 h12 _x36)
  have h18 : ¬ p false 1 6 := fun t => c366 h h8 h1 _x18 t h2 h15
  have h19 : ¬ p false 3 4 := fun t => c122 h h8 h1 t _x9 h2 h15
  have h20 : ¬ p false 4 6 := fun t => c234 h h16 h1 _x12 h2 _x9 t
  have h21 : ¬ p false 1 3 := fun t => c374 h h16 h8 h15 h2 t _x18
  have h22 : ¬ p true 2 4 := fun t => c65 h _x23 h17 h11 _x38 _x37 t
  have h23 : p false 0 1 := Classical.byContradiction (fun t => c1268 h t h21 h9 h18 h4 h19 h10 h20)
  have h24 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h22)
  exact c168 h h1 h23 _x9 h24 h3 _x18
theorem c5670 (_x36 : ¬ p true 2 6) (_x37 : p true 3 4) (_x32 : p true 1 6) (_x18 : p false 3 6) (_x9 : p false 1 4) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 0 3 := fun t => c5642 h t _x12 _x29 _x23 _x38
  have h1 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h0)
  have h2 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h4 : ¬ p false 0 4 := fun t => c248 h t h1 _x18 h3 h2 _x9
  have h5 : p true 0 4 := Classical.byContradiction (fun t => c4 h h4 t)
  have h6 : ¬ p true 4 6 := fun t => c5669 h t _x36 _x37 _x32 _x18 _x9 _x12 _x29 _x23 _x38
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h6)
  have h8 : ¬ p false 0 6 := fun t => c234 h t h1 _x12 h2 _x9 h7
  have h9 : p true 0 6 := Classical.byContradiction (fun t => c6 h h8 t)
  have h10 : ¬ p true 2 5 := fun t => c335 h h9 _x23 t _x38 _x29 _x32
  have h11 : ¬ p true 1 5 := fun t => c599 h h9 h5 _x37 _x38 t _x32
  have h12 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h10)
  have h13 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h11)
  exact c848 h h13 _x9 h7 _x18 _x12 h12
theorem c5671 (_x37 : p true 3 4) (_x32 : p true 1 6) (_x18 : p false 3 6) (_x9 : p false 1 4) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 0 3 := fun t => c5642 h t _x12 _x29 _x23 _x38
  have h1 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h0)
  have h2 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c5670 h t _x37 _x32 _x18 _x9 _x12 _x29 _x23 _x38)
  have h4 : ¬ p true 0 4 := fun t => c219 h t _x23 h3 _x32 _x29 _x37
  have h5 : ¬ p true 0 5 := fun t => c339 h t _x23 h3 _x32 _x29 _x38
  have h6 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h4)
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h5)
  have h8 : ¬ p false 0 6 := fun t => c250 h t h6 _x9 h2 _x12 _x18
  have h9 : ¬ p false 4 5 := fun t => c114 h h7 h1 _x12 h2 _x9 t
  have h10 : p true 0 6 := Classical.byContradiction (fun t => c6 h h8 t)
  have h11 : p true 4 5 := Classical.byContradiction (fun t => c19 h h9 t)
  have h12 : ¬ p true 2 5 := fun t => c335 h h10 _x23 t _x38 _x29 _x32
  have h13 : ¬ p true 2 4 := fun t => c215 h h10 _x23 t _x37 _x29 _x32
  have h14 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h12)
  have h15 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h13)
  have h16 : ¬ p false 1 5 := fun t => c120 h h6 h1 _x12 h14 t _x9
  have h17 : ¬ p false 5 6 := fun t => c704 h h6 h1 _x18 t h14 h15
  have h18 : p true 1 5 := Classical.byContradiction (fun t => c10 h h16 t)
  have h19 : p true 5 6 := Classical.byContradiction (fun t => c21 h h17 t)
  exact c4192 h h18 h4 h13 _x32 _x37 h11 _x29 h3 h19 h10
theorem c5672 (_x36 : p true 2 6) (_x32 : p true 1 6) (_x18 : p false 3 6) (_x9 : p false 1 4) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 3 4 := fun t => c5671 h t _x32 _x18 _x9 _x12 _x29 _x23 _x38
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h0)
  have h2 : ¬ p true 0 3 := fun t => c5642 h t _x12 _x29 _x23 _x38
  have h3 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h2)
  have h4 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h5 : ¬ p true 0 5 := fun t => c339 h t _x23 _x36 _x32 _x29 _x38
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h5)
  have h7 : ¬ p false 4 5 := fun t => c114 h h6 h3 _x12 h4 _x9 t
  have h8 : ¬ p false 2 5 := fun t => c122 h h6 h3 h1 _x9 h4 t
  have h9 : p true 4 5 := Classical.byContradiction (fun t => c19 h h7 t)
  have h10 : p true 2 5 := Classical.byContradiction (fun t => c14 h h8 t)
  have h11 : ¬ p true 2 4 := fun t => c815 h _x32 _x29 _x38 h9 t _x36
  have h12 : ¬ p true 0 6 := fun t => c335 h t _x23 h10 _x38 _x29 _x32
  have h13 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h11)
  have h14 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h12)
  have h15 : ¬ p false 1 5 := fun t => c118 h h6 h3 _x12 h13 _x9 t
  have h16 : ¬ p false 0 4 := fun t => c250 h h14 t _x9 h4 _x12 _x18
  have h17 : p true 1 5 := Classical.byContradiction (fun t => c10 h h15 t)
  have h18 : p true 0 4 := Classical.byContradiction (fun t => c4 h h16 t)
  exact c461 h h18 _x23 _x36 _x32 h17 h9
theorem c5673 (_x18 : p false 3 6) (_x30 : ¬ p true 1 4) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h1 : ¬ p true 0 3 := fun t => c5642 h t _x12 _x29 _x23 _x38
  have h2 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h1)
  have h3 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h4 : p true 1 6 := Classical.byContradiction (fun t => c5668 h t _x18 _x30 _x12 _x29 _x23 _x38)
  have h5 : ¬ p true 3 4 := fun t => c5671 h t h4 _x18 h0 _x12 _x29 _x23 _x38
  have h6 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h5)
  have h7 : ¬ p true 2 6 := fun t => c5672 h t h4 _x18 h0 _x12 _x29 _x23 _x38
  have h8 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h7)
  have h9 : ¬ p false 0 4 := fun t => c248 h t h2 _x18 h8 h3 h0
  have h10 : ¬ p false 0 6 := fun t => c242 h t h2 h6 h0 h3 h8
  have h11 : p true 0 4 := Classical.byContradiction (fun t => c4 h h9 t)
  have h12 : p true 0 6 := Classical.byContradiction (fun t => c6 h h10 t)
  have h13 : ¬ p true 2 5 := fun t => c335 h h12 _x23 t _x38 _x29 h4
  have h14 : ¬ p true 4 5 := fun t => c605 h h12 h11 t _x38 _x29 h4
  have h15 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h13)
  have h16 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h14)
  have h17 : ¬ p false 0 5 := fun t => c122 h t h2 h6 h0 h3 h15
  have h18 : ¬ p false 1 5 := fun t => c840 h t h0 h6 _x18 h8 h15
  have h19 : p true 0 5 := Classical.byContradiction (fun t => c5 h h17 t)
  have h20 : p true 1 5 := Classical.byContradiction (fun t => c10 h h18 t)
  have h21 : ¬ p true 4 6 := fun t => c607 h h19 h11 t h4 _x29 _x38
  have h22 : ¬ p true 2 3 := fun t => c327 h h12 _x23 t _x38 h20 h4
  have h23 : ¬ p true 1 2 := fun t => c5621 h t h0 h12 h20 h16 _x12 _x29 _x23 _x38
  exact c5615 h h21 h22 h23 _x30 h13 h5 h12 h20 h6 h16 h7 h3 _x29 _x38
theorem c5674 (_x25 : p true 0 4) (_x33 : ¬ p true 2 3) (_x28 : ¬ p true 1 2) (_x35 : ¬ p true 2 5) (_x27 : p true 0 6) (_x31 : p true 1 5) (_x36 : ¬ p true 2 6) (_x32 : p true 1 6) (_x39 : p true 3 6) (_x30 : ¬ p true 1 4) (_x3 : p false 0 3) (_x7 : p false 1 2) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x38 : p true 3 5) : False := by
  have h0 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h1 : ¬ p true 4 5 := fun t => c603 h _x27 _x25 t _x31 _x29 _x39
  have h2 : ¬ p true 3 4 := fun t => c599 h _x27 _x25 t _x38 _x31 _x32
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h1)
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c1487 h _x28 _x33 _x35 _x36 _x30 h2 h1 t)
  have h5 : ¬ p false 0 5 := fun t => c114 h t _x3 _x12 _x7 h0 h3
  have h6 : ¬ p true 0 5 := fun t => c607 h t _x25 h4 _x32 _x29 _x38
  exact c5 h h5 h6
theorem c5675 (_x40 : ¬ p true 4 5) (_x22 : p true 0 1) (_x26 : p true 0 5) (_x25 : ¬ p true 0 4) (_x33 : ¬ p true 2 3) (_x28 : ¬ p true 1 2) (_x35 : ¬ p true 2 5) (_x36 : ¬ p true 2 6) (_x32 : p true 1 6) (_x30 : ¬ p true 1 4) (_x38 : p true 3 5) : False := by
  have h0 : p true 3 4 := Classical.byContradiction (fun t => c1491 h _x28 _x33 _x35 _x36 _x25 _x30 t _x40)
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c1489 h _x28 _x33 _x35 _x36 _x25 _x30 _x40 t)
  exact c543 h _x26 _x22 _x32 h1 h0 _x38
theorem c5676 (_x19 : p false 4 5) (_x25 : ¬ p true 0 4) (_x33 : ¬ p true 2 3) (_x28 : ¬ p true 1 2) (_x35 : ¬ p true 2 5) (_x14 : p false 2 5) (_x36 : ¬ p true 2 6) (_x32 : p true 1 6) (_x39 : p true 3 6) (_x30 : ¬ p true 1 4) (_x3 : p false 0 3) (_x7 : p false 1 2) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x38 : p true 3 5) : False := by
  have h0 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h1 : ¬ p false 0 5 := fun t => c114 h t _x3 _x12 _x7 h0 _x19
  have h2 : ¬ p false 0 1 := fun t => c54 h _x3 t h0 _x19 _x14 _x12
  have h3 : p true 0 5 := Classical.byContradiction (fun t => c5 h h1 t)
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h h2 t)
  have h5 : p true 4 5 := Classical.byContradiction (fun t => c5675 h t h4 h3 _x25 _x33 _x28 _x35 _x36 _x32 _x30 _x38)
  have h6 : ¬ p true 3 4 := fun t => c539 h h3 h4 _x32 _x39 t h5
  have h7 : ¬ p true 4 6 := fun t => c511 h h3 h4 _x29 _x39 t h5
  exact c1490 h _x28 _x33 _x35 _x36 _x25 _x30 h6 h7
theorem c5677 (_x5 : ¬ p false 0 5) (_x19 : ¬ p false 4 5) (_x17 : ¬ p false 3 5) (_x25 : ¬ p true 0 4) (_x33 : ¬ p true 2 3) (_x28 : ¬ p true 1 2) (_x35 : ¬ p true 2 5) (_x6 : ¬ p false 0 6) (_x10 : ¬ p false 1 5) (_x36 : ¬ p true 2 6) (_x32 : p true 1 6) (_x18 : ¬ p false 3 6) (_x30 : ¬ p true 1 4) (_x3 : p false 0 3) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x38 : p true 3 5) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h2 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h3 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h4 : ¬ p false 1 6 := fun t => c240 h h3 _x3 _x12 h1 t h2
  have h5 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h6 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c1874 h _x5 _x10 _x17 _x19 _x6 h4 _x18 t)
  have h8 : ¬ p true 3 4 := fun t => c621 h h5 h6 h0 t _x29 _x32
  have h9 : ¬ p false 0 1 := fun t => c174 h _x3 t h2 h7 h1 _x12
  have h10 : p true 4 6 := Classical.byContradiction (fun t => c1490 h _x28 _x33 _x35 _x36 _x25 _x30 h8 t)
  have h11 : p true 0 1 := Classical.byContradiction (fun t => c1 h h9 t)
  exact c507 h h5 h11 _x29 _x38 h0 h10
theorem c5678 (_x6 : ¬ p false 0 6) (_x14 : p false 2 5) (_x10 : ¬ p false 1 5) (_x36 : ¬ p true 2 6) (_x32 : p true 1 6) (_x30 : ¬ p true 1 4) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h2 : ¬ p false 3 6 := fun t => c5673 h t _x30 _x12 _x29 _x23 _x38
  have h3 : p true 3 6 := Classical.byContradiction (fun t => c18 h h2 t)
  have h4 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h5 : ¬ p true 0 3 := fun t => c5642 h t _x12 _x29 _x23 _x38
  have h6 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h5)
  have h7 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h8 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h9 : ¬ p true 2 5 := fun t => c335 h h8 _x23 t _x38 _x29 _x32
  have h10 : ¬ p true 1 2 := fun t => c315 h h8 _x23 t h0 _x38 h3
  have h11 : ¬ p true 2 3 := fun t => c327 h h8 _x23 t _x38 h0 _x32
  have h12 : ¬ p true 0 4 := fun t => c5674 h t h11 h10 h9 h8 h0 _x36 _x32 h3 _x30 h6 h7 _x12 _x29 _x38
  have h13 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h12)
  have h14 : ¬ p false 3 5 := fun t => c128 h h13 h6 t _x14 h7 h4
  have h15 : ¬ p false 4 5 := fun t => c5676 h t h12 h11 h10 h9 _x14 _x36 _x32 h3 _x30 h6 h7 _x12 _x29 _x38
  have h16 : p true 4 5 := Classical.byContradiction (fun t => c19 h h15 t)
  have h17 : ¬ p true 2 4 := fun t => c447 h h8 _x23 t h16 h0 _x32
  have h18 : p false 0 5 := Classical.byContradiction (fun t => c5677 h t h15 h14 h12 h11 h10 h9 _x6 _x10 _x36 _x32 h2 _x30 h6 _x12 _x29 _x38)
  have h19 : ¬ p false 3 4 := fun t => c122 h h18 h6 t h4 h7 _x14
  have h20 : ¬ p false 5 6 := fun t => c468 h h18 h13 h4 h7 h1 t
  have h21 : p true 3 4 := Classical.byContradiction (fun t => c16 h h19 t)
  have h22 : p true 5 6 := Classical.byContradiction (fun t => c21 h h20 t)
  have h23 : ¬ p true 0 5 := fun t => c621 h h8 t h16 h21 _x29 _x32
  exact c2071 h h23 h5 h11 h17 h10 _x29 h12 h9 h21 h16 h22
theorem c5679 (_x27 : p true 0 6) (_x41 : p true 4 6) (_x37 : p true 3 4) (_x31 : p true 1 5) (_x32 : p true 1 6) (_x39 : p true 3 6) (_x24 : ¬ p true 0 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 2 5 := fun t => c335 h _x27 _x23 t _x38 _x29 _x32
  have h1 : ¬ p true 1 2 := fun t => c315 h _x27 _x23 t _x31 _x38 _x39
  have h2 : ¬ p true 2 3 := fun t => c327 h _x27 _x23 t _x38 _x31 _x32
  have h3 : ¬ p true 0 4 := fun t => c599 h _x27 t _x37 _x38 _x31 _x32
  have h4 : ¬ p true 2 4 := fun t => c215 h _x27 _x23 t _x37 _x29 _x32
  exact c3220 h h3 _x24 h2 _x31 h1 _x38 h4 _x37 _x32 _x41 h0 _x29
theorem c5680 (_x19 : p false 4 5) (_x41 : p true 4 6) (_x37 : p true 3 4) (_x14 : p false 2 5) (_x32 : p true 1 6) (_x9 : p false 1 4) (_x3 : p false 0 3) (_x7 : p false 1 2) (_x12 : p false 2 3) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p false 0 5 := fun t => c114 h t _x3 _x12 _x7 _x9 _x19
  have h1 : ¬ p false 0 1 := fun t => c54 h _x3 t _x9 _x19 _x14 _x12
  have h2 : p true 0 5 := Classical.byContradiction (fun t => c5 h h0 t)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h h1 t)
  exact c543 h h2 h3 _x32 _x41 _x37 _x38
theorem c5681 (_x14 : p false 2 5) (_x10 : ¬ p false 1 5) (_x36 : ¬ p true 2 6) (_x32 : p true 1 6) (_x30 : ¬ p true 1 4) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h2 : ¬ p false 3 6 := fun t => c5673 h t _x30 _x12 _x29 _x23 _x38
  have h3 : p true 3 6 := Classical.byContradiction (fun t => c18 h h2 t)
  have h4 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h5 : ¬ p true 0 3 := fun t => c5642 h t _x12 _x29 _x23 _x38
  have h6 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h5)
  have h7 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c5678 h t _x14 _x10 _x36 _x32 _x30 _x12 _x29 _x23 _x38)
  have h9 : ¬ p false 3 4 := fun t => c242 h h8 h6 t h4 h7 h1
  have h10 : ¬ p false 4 6 := fun t => c234 h h8 h6 _x12 h7 h4 t
  have h11 : p true 3 4 := Classical.byContradiction (fun t => c16 h h9 t)
  have h12 : p true 4 6 := Classical.byContradiction (fun t => c20 h h10 t)
  have h13 : ¬ p true 0 6 := fun t => c5679 h t h12 h11 h0 _x32 h3 h5 _x29 _x23 _x38
  have h14 : ¬ p false 4 5 := fun t => c5680 h t h12 h11 _x14 _x32 h4 h6 h7 _x12 _x38
  have h15 : p true 4 5 := Classical.byContradiction (fun t => c19 h h14 t)
  have h16 : ¬ p true 5 6 := fun t => c2332 h h11 _x38 t h12 h15 h3
  have h17 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h16)
  have h18 : ¬ p false 0 4 := fun t => c466 h h8 t h4 h7 _x14 h17
  have h19 : p true 0 4 := Classical.byContradiction (fun t => c4 h h18 t)
  have h20 : ¬ p true 1 2 := fun t => c199 h h19 _x23 t _x32 h3 h11
  have h21 : ¬ p true 0 5 := fun t => c601 h t h19 h11 h3 _x32 h0
  have h22 : ¬ p true 2 3 := fun t => c205 h h19 _x23 t _x29 _x32 h12
  have h23 : ¬ p true 0 1 := fun t => c529 h h19 t h0 _x38 h3 h12
  have h24 : p true 2 5 := Classical.byContradiction (fun t => c949 h h23 h5 h21 h13 h20 h22 t _x36)
  exact c99 h h19 _x23 h24 h0 _x29 h11
theorem c5682 (_x10 : ¬ p false 1 5) (_x36 : ¬ p true 2 6) (_x32 : p true 1 6) (_x30 : ¬ p true 1 4) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h1 : ¬ p false 3 6 := fun t => c5673 h t _x30 _x12 _x29 _x23 _x38
  have h2 : p true 3 6 := Classical.byContradiction (fun t => c18 h h1 t)
  have h3 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h4 : ¬ p true 0 3 := fun t => c5642 h t _x12 _x29 _x23 _x38
  have h5 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h4)
  have h6 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h7 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h8 : ¬ p false 2 5 := fun t => c5681 h t _x10 _x36 _x32 _x30 _x12 _x29 _x23 _x38
  have h9 : p true 2 5 := Classical.byContradiction (fun t => c14 h h8 t)
  have h10 : ¬ p true 0 6 := fun t => c335 h t _x23 h9 _x38 _x29 _x32
  have h11 : ¬ p true 0 1 := fun t => c305 h _x23 t _x32 h2 _x38 h9
  have h12 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h10)
  have h13 : ¬ p false 3 4 := fun t => c242 h h12 h5 t h3 h6 h0
  have h14 : ¬ p false 4 6 := fun t => c234 h h12 h5 _x12 h6 h3 t
  have h15 : p true 3 4 := Classical.byContradiction (fun t => c16 h h13 t)
  have h16 : p true 4 6 := Classical.byContradiction (fun t => c20 h h14 t)
  have h17 : ¬ p true 0 4 := fun t => c99 h t _x23 h9 h7 _x29 h15
  have h18 : ¬ p true 2 4 := fun t => c853 h _x32 h7 h9 t h15 h2
  have h19 : ¬ p true 2 3 := fun t => c851 h _x32 h7 h9 t h15 h16
  have h20 : ¬ p true 1 2 := fun t => c767 h _x32 t h9 _x38 h15 h16
  exact c955 h h11 h4 h17 h10 h20 h19 h18 _x36
theorem c5683 (_x35 : p true 2 5) (_x41 : p true 4 6) (_x37 : p true 3 4) (_x36 : ¬ p true 2 6) (_x32 : p true 1 6) (_x30 : ¬ p true 1 4) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c5682 h t _x36 _x32 _x30 _x12 _x29 _x23 _x38)
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h2 : ¬ p false 3 6 := fun t => c5673 h t _x30 _x12 _x29 _x23 _x38
  have h3 : p true 3 6 := Classical.byContradiction (fun t => c18 h h2 t)
  have h4 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h5 : ¬ p true 0 3 := fun t => c5642 h t _x12 _x29 _x23 _x38
  have h6 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h7 : ¬ p true 0 6 := fun t => c335 h t _x23 _x35 _x38 _x29 _x32
  have h8 : ¬ p true 0 1 := fun t => c305 h _x23 t _x32 h3 _x38 _x35
  have h9 : ¬ p true 2 4 := fun t => c811 h _x32 _x29 _x38 _x35 t _x41
  have h10 : ¬ p true 0 4 := fun t => c649 h t _x23 _x35 _x38 h3 _x41
  have h11 : ¬ p true 1 2 := fun t => c767 h _x32 t _x35 _x38 _x37 _x41
  have h12 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h7)
  have h13 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h8)
  have h14 : p true 2 3 := Classical.byContradiction (fun t => c955 h h8 h5 h10 h7 h11 t h9 _x36)
  have h15 : ¬ p false 4 5 := fun t => c5441 h h1 h0 h4 _x41 h12 h3 t h13 h6 _x23 _x38
  have h16 : ¬ p true 4 5 := fun t => c795 h _x32 _x29 h14 _x35 t _x41
  exact c19 h h15 h16
theorem c5684 (_x41 : p true 4 6) (_x37 : p true 3 4) (_x36 : ¬ p true 2 6) (_x32 : p true 1 6) (_x30 : ¬ p true 1 4) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c5682 h t _x36 _x32 _x30 _x12 _x29 _x23 _x38)
  have h1 : ¬ p false 3 6 := fun t => c5673 h t _x30 _x12 _x29 _x23 _x38
  have h2 : p true 3 6 := Classical.byContradiction (fun t => c18 h h1 t)
  have h3 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h4 : ¬ p true 0 3 := fun t => c5642 h t _x12 _x29 _x23 _x38
  have h5 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h4)
  have h6 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h7 : ¬ p true 2 5 := fun t => c5683 h t _x41 _x37 _x36 _x32 _x30 _x12 _x29 _x23 _x38
  have h8 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h7)
  have h9 : ¬ p false 0 4 := fun t => c120 h t h5 _x12 h8 h0 h3
  have h10 : ¬ p false 4 5 := fun t => c5680 h t _x41 _x37 h8 _x32 h3 h5 h6 _x12 _x38
  have h11 : p true 0 4 := Classical.byContradiction (fun t => c4 h h9 t)
  have h12 : p true 4 5 := Classical.byContradiction (fun t => c19 h h10 t)
  have h13 : ¬ p true 1 2 := fun t => c199 h h11 _x23 t _x32 h2 _x37
  have h14 : ¬ p true 2 3 := fun t => c205 h h11 _x23 t _x29 _x32 _x41
  have h15 : ¬ p true 0 5 := fun t => c607 h t h11 _x41 _x32 _x29 _x38
  have h16 : ¬ p true 0 1 := fun t => c541 h h11 t _x32 h2 _x38 h12
  have h17 : ¬ p true 0 6 := fun t => c605 h t h11 h12 _x38 _x29 _x32
  exact c949 h h16 h4 h15 h17 h13 h14 h7 _x36
theorem c5685 (_x37 : p true 3 4) (_x36 : ¬ p true 2 6) (_x32 : p true 1 6) (_x30 : ¬ p true 1 4) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c5682 h t _x36 _x32 _x30 _x12 _x29 _x23 _x38)
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h2 : ¬ p false 3 6 := fun t => c5673 h t _x30 _x12 _x29 _x23 _x38
  have h3 : p true 3 6 := Classical.byContradiction (fun t => c18 h h2 t)
  have h4 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h5 : ¬ p true 0 3 := fun t => c5642 h t _x12 _x29 _x23 _x38
  have h6 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h5)
  have h7 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h8 : ¬ p true 4 6 := fun t => c5684 h t _x37 _x36 _x32 _x30 _x12 _x29 _x23 _x38
  have h9 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h8)
  have h10 : ¬ p false 0 6 := fun t => c234 h t h6 _x12 h7 h4 h9
  have h11 : ¬ p false 0 1 := fun t => c174 h h6 t h4 h9 h1 _x12
  have h12 : p true 0 6 := Classical.byContradiction (fun t => c6 h h10 t)
  have h13 : p true 0 1 := Classical.byContradiction (fun t => c1 h h11 t)
  have h14 : ¬ p true 2 5 := fun t => c335 h h12 _x23 t _x38 _x29 _x32
  have h15 : ¬ p true 2 4 := fun t => c215 h h12 _x23 t _x37 _x29 _x32
  have h16 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h14)
  have h17 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h15)
  have h18 : ¬ p false 0 4 := fun t => c120 h t h6 _x12 h16 h0 h4
  have h19 : ¬ p false 0 5 := fun t => c118 h t h6 _x12 h17 h4 h0
  have h20 : p true 0 4 := Classical.byContradiction (fun t => c4 h h18 t)
  have h21 : ¬ p true 4 5 := fun t => c541 h h20 h13 _x32 h3 _x38 t
  have h22 : ¬ p true 5 6 := fun t => c547 h h20 h13 _x32 t _x38 _x37
  have h23 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h21)
  have h24 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h22)
  have h25 : p false 3 4 := Classical.byContradiction (fun t => c5583 h _x32 h19 h0 h24 h9 t h23 h1 h13 h7 _x12 _x23 _x38)
  exact c836 h h0 h4 h25 _x12 h1 h24
theorem c5686 (_x36 : ¬ p true 2 6) (_x32 : p true 1 6) (_x30 : ¬ p true 1 4) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h1 : ¬ p true 0 3 := fun t => c5642 h t _x12 _x29 _x23 _x38
  have h2 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h1)
  have h3 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h4 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h5 : p false 1 5 := Classical.byContradiction (fun t => c5682 h t _x36 _x32 _x30 _x12 _x29 _x23 _x38)
  have h6 : ¬ p true 3 4 := fun t => c5685 h t _x36 _x32 _x30 _x12 _x29 _x23 _x38
  have h7 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h6)
  have h8 : ¬ p false 0 6 := fun t => c242 h t h2 h7 h0 h3 h4
  have h9 : ¬ p false 5 6 := fun t => c836 h h5 h0 h7 _x12 h4 t
  have h10 : p true 0 6 := Classical.byContradiction (fun t => c6 h h8 t)
  have h11 : p true 5 6 := Classical.byContradiction (fun t => c21 h h9 t)
  have h12 : ¬ p true 2 5 := fun t => c335 h h10 _x23 t _x38 _x29 _x32
  have h13 : ¬ p true 1 2 := fun t => c311 h h10 _x23 t _x29 _x38 h11
  have h14 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h12)
  have h15 : ¬ p false 0 4 := fun t => c120 h t h2 _x12 h14 h5 h0
  have h16 : ¬ p false 0 5 := fun t => c122 h t h2 h7 h0 h3 h14
  have h17 : p true 0 4 := Classical.byContradiction (fun t => c4 h h15 t)
  have h18 : p true 0 5 := Classical.byContradiction (fun t => c5 h h16 t)
  have h19 : ¬ p true 4 5 := fun t => c605 h h10 h17 t _x38 _x29 _x32
  have h20 : ¬ p true 4 6 := fun t => c607 h h18 h17 t _x32 _x29 _x38
  have h21 : ¬ p true 2 3 := fun t => c325 h h18 _x23 t _x29 _x32 h11
  exact c1487 h h13 h21 h12 _x36 _x30 h6 h19 h20
theorem c5687 (_x16 : p false 3 4) (_x32 : p true 1 6) (_x30 : ¬ p true 1 4) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c5686 h t _x32 _x30 _x12 _x29 _x23 _x38)
  have h1 : ¬ p false 3 6 := fun t => c5673 h t _x30 _x12 _x29 _x23 _x38
  have h2 : p true 3 6 := Classical.byContradiction (fun t => c18 h h1 t)
  have h3 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h4 : ¬ p true 0 3 := fun t => c5642 h t _x12 _x29 _x23 _x38
  have h5 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h4)
  have h6 : ¬ p true 0 5 := fun t => c339 h t _x23 h0 _x32 _x29 _x38
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h6)
  have h8 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h9 : ¬ p false 4 5 := fun t => c114 h h7 h5 _x12 h8 h3 t
  have h10 : p true 4 5 := Classical.byContradiction (fun t => c19 h h9 t)
  have h11 : ¬ p true 2 4 := fun t => c815 h _x32 _x29 _x38 h10 t h0
  have h12 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h11)
  have h13 : ¬ p false 1 5 := fun t => c118 h h7 h5 _x12 h12 h3 t
  have h14 : p true 1 5 := Classical.byContradiction (fun t => c10 h h13 t)
  have h15 : ¬ p true 0 1 := fun t => c293 h _x23 t h14 _x38 h2 h0
  have h16 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h15)
  have h17 : ¬ p false 2 5 := fun t => c122 h h7 h5 _x16 h3 h8 t
  have h18 : p true 2 5 := Classical.byContradiction (fun t => c14 h h17 t)
  have h19 : ¬ p true 0 6 := fun t => c335 h t _x23 h18 _x38 _x29 _x32
  have h20 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h19)
  have h21 : ¬ p false 2 6 := fun t => c242 h h20 h5 _x16 h3 h8 t
  have h22 : ¬ p false 4 6 := fun t => c234 h h20 h5 _x12 h8 h3 t
  exact c3049 h h12 h17 h9 h21 h22 _x16 h1 h8 h20 h7 h5 h16
theorem c5688 (_x32 : p true 1 6) (_x30 : ¬ p true 1 4) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p false 3 6 := fun t => c5673 h t _x30 _x12 _x29 _x23 _x38
  have h1 : p true 3 6 := Classical.byContradiction (fun t => c18 h h0 t)
  have h2 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h3 : ¬ p true 0 3 := fun t => c5642 h t _x12 _x29 _x23 _x38
  have h4 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h3)
  have h5 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h6 : p true 2 6 := Classical.byContradiction (fun t => c5686 h t _x32 _x30 _x12 _x29 _x23 _x38)
  have h7 : ¬ p true 0 5 := fun t => c339 h t _x23 h6 _x32 _x29 _x38
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h7)
  have h9 : ¬ p false 4 5 := fun t => c114 h h8 h4 _x12 h5 h2 t
  have h10 : p true 4 5 := Classical.byContradiction (fun t => c19 h h9 t)
  have h11 : ¬ p true 2 4 := fun t => c815 h _x32 _x29 _x38 h10 t h6
  have h12 : ¬ p true 0 4 := fun t => c661 h t _x23 h6 h1 _x38 h10
  have h13 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h11)
  have h14 : ¬ p false 1 5 := fun t => c118 h h8 h4 _x12 h13 h2 t
  have h15 : p true 1 5 := Classical.byContradiction (fun t => c10 h h14 t)
  have h16 : ¬ p true 0 1 := fun t => c293 h _x23 t h15 _x38 h1 h6
  have h17 : ¬ p false 3 4 := fun t => c5687 h t _x32 _x30 _x12 _x29 _x23 _x38
  have h18 : p true 3 4 := Classical.byContradiction (fun t => c16 h h17 t)
  have h19 : ¬ p true 2 5 := fun t => c807 h _x32 _x29 h18 h10 t h6
  have h20 : ¬ p true 1 2 := fun t => c779 h h15 t h6 h1 h18 h10
  have h21 : ¬ p true 2 3 := fun t => c861 h _x32 h15 h10 h18 t h6
  exact c961 h h16 h3 h12 h7 h20 h21 h11 h19
theorem c5689 (_x5 : p false 0 5) (_x35 : ¬ p true 2 5) (_x37 : p true 3 4) (_x30 : ¬ p true 1 4) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h1 : ¬ p true 1 6 := fun t => c5688 h t _x30 _x12 _x29 _x23 _x38
  have h2 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h1)
  have h3 : ¬ p false 3 6 := fun t => c5673 h t _x30 _x12 _x29 _x23 _x38
  have h4 : p true 3 6 := Classical.byContradiction (fun t => c18 h h3 t)
  have h5 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h6 : ¬ p true 0 3 := fun t => c5642 h t _x12 _x29 _x23 _x38
  have h7 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h6)
  have h8 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h9 : ¬ p false 4 5 := fun t => c114 h _x5 h7 _x12 h8 h5 t
  have h10 : ¬ p false 5 6 := fun t => c356 h _x5 h7 _x12 h8 h2 t
  have h11 : p true 4 5 := Classical.byContradiction (fun t => c19 h h9 t)
  have h12 : p true 5 6 := Classical.byContradiction (fun t => c21 h h10 t)
  have h13 : ¬ p true 4 6 := fun t => c2332 h _x37 _x38 h12 t h11 h4
  have h14 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h13)
  have h15 : ¬ p false 0 6 := fun t => c234 h t h7 _x12 h8 h5 h14
  have h16 : ¬ p false 0 4 := fun t => c486 h _x5 t h14 h2 h8 h0
  have h17 : p true 0 6 := Classical.byContradiction (fun t => c6 h h15 t)
  have h18 : p true 0 4 := Classical.byContradiction (fun t => c4 h h16 t)
  have h19 : ¬ p true 2 4 := fun t => c639 h h17 _x23 t h11 _x38 h4
  have h20 : ¬ p true 0 1 := fun t => c503 h h17 t _x29 _x37 h11 h12
  have h21 : ¬ p true 2 3 := fun t => c623 h h17 _x23 t _x37 h11 h12
  have h22 : ¬ p true 2 6 := fun t => c661 h h18 _x23 t h4 _x38 h11
  have h23 : ¬ p true 1 5 := fun t => c595 h h17 h18 _x37 _x29 t h12
  exact c1192 h h20 _x30 h23 h1 h21 h19 _x35 h22
theorem c5690 (_x1 : p false 0 1) (_x15 : p false 2 6) (_x40 : p true 4 5) (_x14 : p false 2 5) (_x37 : p true 3 4) (_x11 : p false 1 6) (_x39 : p true 3 6) (_x9 : p false 1 4) (_x3 : p false 0 3) (_x12 : p false 2 3) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p false 5 6 := fun t => c306 h _x3 _x1 _x11 t _x14 _x12
  have h1 : ¬ p false 4 6 := fun t => c174 h _x3 _x1 _x9 t _x15 _x12
  have h2 : p true 5 6 := Classical.byContradiction (fun t => c21 h h0 t)
  have h3 : p true 4 6 := Classical.byContradiction (fun t => c20 h h1 t)
  exact c2332 h _x37 _x38 h2 h3 _x40 _x39
theorem c5691 (_x40 : p true 4 5) (_x16 : ¬ p false 3 4) (_x35 : ¬ p true 2 5) (_x37 : p true 3 4) (_x30 : ¬ p true 1 4) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p false 0 5 := fun t => c5689 h t _x35 _x37 _x30 _x12 _x29 _x23 _x38
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c5 h h0 t)
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h3 : ¬ p true 1 6 := fun t => c5688 h t _x30 _x12 _x29 _x23 _x38
  have h4 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h3)
  have h5 : ¬ p false 3 6 := fun t => c5673 h t _x30 _x12 _x29 _x23 _x38
  have h6 : p true 3 6 := Classical.byContradiction (fun t => c18 h h5 t)
  have h7 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h8 : ¬ p true 0 3 := fun t => c5642 h t _x12 _x29 _x23 _x38
  have h9 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h8)
  have h10 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h11 : ¬ p true 2 6 := fun t => c659 h h1 _x23 t h6 _x37 _x40
  have h12 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h11)
  have h13 : ¬ p false 0 4 := fun t => c240 h t h9 _x12 h12 h4 h7
  have h14 : p true 0 4 := Classical.byContradiction (fun t => c4 h h13 t)
  have h15 : ¬ p false 0 1 := fun t => c5690 h t h12 _x40 h2 _x37 h4 h6 h7 h9 _x12 _x38
  have h16 : p true 0 1 := Classical.byContradiction (fun t => c1 h h15 t)
  have h17 : ¬ p true 4 6 := fun t => c511 h h1 h16 _x29 h6 t _x40
  have h18 : ¬ p true 5 6 := fun t => c513 h h14 h16 _x29 h6 t _x40
  have h19 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h17)
  have h20 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h18)
  have h21 : ¬ p false 0 6 := fun t => c234 h t h9 _x12 h10 h7 h19
  have h22 : ¬ p false 1 3 := fun t => c796 h h7 t _x12 h2 h20 h19
  have h23 : ¬ p false 3 5 := fun t => c748 h h7 h10 _x12 t h20 h19
  exact c968 h h15 h13 h0 h21 h22 _x16 h23 h5
theorem c5692 (_x20 : p false 4 6) (_x15 : p false 2 6) (_x19 : p false 4 5) (_x16 : ¬ p false 3 4) (_x5 : ¬ p false 0 5) (_x14 : p false 2 5) (_x11 : p false 1 6) (_x18 : ¬ p false 3 6) (_x9 : p false 1 4) (_x3 : p false 0 3) (_x7 : p false 1 2) (_x12 : p false 2 3) : False := by
  have h0 : ¬ p false 3 5 := fun t => c844 h _x11 _x9 _x19 t _x12 _x15
  have h1 : ¬ p false 0 4 := fun t => c240 h t _x3 _x12 _x15 _x11 _x9
  have h2 : ¬ p false 0 6 := fun t => c234 h t _x3 _x12 _x7 _x9 _x20
  have h3 : ¬ p false 1 3 := fun t => c794 h _x11 t _x12 _x14 _x19 _x20
  exact c2865 h h0 _x19 _x18 _x16 h3 _x5 _x20 h2 _x14 h1 _x11
theorem c5693 (_x15 : p false 2 6) (_x19 : p false 4 5) (_x16 : ¬ p false 3 4) (_x5 : ¬ p false 0 5) (_x14 : p false 2 5) (_x30 : ¬ p true 1 4) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h1 : ¬ p true 0 3 := fun t => c5642 h t _x12 _x29 _x23 _x38
  have h2 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h1)
  have h3 : ¬ p false 0 1 := fun t => c54 h h2 t h0 _x19 _x14 _x12
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h h3 t)
  have h5 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h6 : ¬ p true 1 6 := fun t => c5688 h t _x30 _x12 _x29 _x23 _x38
  have h7 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h6)
  have h8 : ¬ p false 3 6 := fun t => c5673 h t _x30 _x12 _x29 _x23 _x38
  have h9 : p true 3 6 := Classical.byContradiction (fun t => c18 h h8 t)
  have h10 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h11 : ¬ p false 0 4 := fun t => c240 h t h2 _x12 _x15 h7 h0
  have h12 : p true 0 4 := Classical.byContradiction (fun t => c4 h h11 t)
  have h13 : ¬ p false 4 6 := fun t => c5692 h t _x15 _x19 _x16 _x5 _x14 h7 h8 h0 h2 h10 _x12
  have h14 : p true 4 6 := Classical.byContradiction (fun t => c20 h h13 t)
  have h15 : ¬ p true 1 5 := fun t => c609 h h5 h12 h14 h9 _x29 t
  have h16 : ¬ p true 5 6 := fun t => c509 h h12 h4 _x29 _x38 t h14
  have h17 : ¬ p true 2 4 := fun t => c643 h h5 _x23 t h14 h9 _x38
  have h18 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h15)
  have h19 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h16)
  have h20 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h17)
  have h21 : ¬ p false 0 6 := fun t => c358 h t h2 _x12 _x14 h18 h7
  exact c5572 h _x5 h19 h7 h20 h18 h21 h14 _x16 _x19 _x15 h10 _x12 _x29 _x38
theorem c5694 (_x16 : ¬ p false 3 4) (_x35 : ¬ p true 2 5) (_x37 : p true 3 4) (_x30 : ¬ p true 1 4) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p false 0 5 := fun t => c5689 h t _x35 _x37 _x30 _x12 _x29 _x23 _x38
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c5 h h0 t)
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h3 : ¬ p false 3 6 := fun t => c5673 h t _x30 _x12 _x29 _x23 _x38
  have h4 : p true 3 6 := Classical.byContradiction (fun t => c18 h h3 t)
  have h5 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h6 : ¬ p true 0 3 := fun t => c5642 h t _x12 _x29 _x23 _x38
  have h7 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h6)
  have h8 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h9 : ¬ p true 4 5 := fun t => c5691 h t _x16 _x35 _x37 _x30 _x12 _x29 _x23 _x38
  have h10 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h9)
  have h11 : ¬ p false 0 1 := fun t => c54 h h7 t h5 h10 h2 _x12
  have h12 : p true 0 1 := Classical.byContradiction (fun t => c1 h h11 t)
  have h13 : ¬ p false 2 6 := fun t => c5693 h t h10 _x16 h0 h2 _x30 _x12 _x29 _x23 _x38
  have h14 : p true 2 6 := Classical.byContradiction (fun t => c15 h h13 t)
  have h15 : ¬ p true 5 6 := fun t => c281 h _x23 h12 _x29 _x38 t h14
  have h16 : ¬ p true 4 6 := fun t => c663 h h1 _x23 h14 t _x37 _x38
  have h17 : ¬ p true 1 5 := fun t => c343 h h1 _x23 h14 h4 _x29 t
  have h18 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h15)
  have h19 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h16)
  have h20 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h17)
  exact c5515 h h0 h5 h20 _x16 h10 h19 h11 h18 h14 h12 h8 _x12 _x29
theorem c5695 (_x19 : p false 4 5) (_x35 : ¬ p true 2 5) (_x37 : p true 3 4) (_x30 : ¬ p true 1 4) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 0 3 := fun t => c5642 h t _x12 _x29 _x23 _x38
  have h1 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h0)
  have h2 : ¬ p true 1 6 := fun t => c5688 h t _x30 _x12 _x29 _x23 _x38
  have h3 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h2)
  have h4 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h5 : ¬ p false 0 5 := fun t => c5689 h t _x35 _x37 _x30 _x12 _x29 _x23 _x38
  have h6 : p true 0 5 := Classical.byContradiction (fun t => c5 h h5 t)
  have h7 : ¬ p false 3 6 := fun t => c5673 h t _x30 _x12 _x29 _x23 _x38
  have h8 : p true 3 6 := Classical.byContradiction (fun t => c18 h h7 t)
  have h9 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h10 : p false 3 4 := Classical.byContradiction (fun t => c5694 h t _x35 _x37 _x30 _x12 _x29 _x23 _x38)
  have h11 : ¬ p false 5 6 := fun t => c834 h h3 h4 h10 _x12 h9 t
  have h12 : p true 5 6 := Classical.byContradiction (fun t => c21 h h11 t)
  have h13 : ¬ p true 2 4 := fun t => c637 h h6 _x23 t _x37 h8 h12
  have h14 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h13)
  have h15 : ¬ p false 0 6 := fun t => c238 h t h1 _x12 h14 h4 h3
  have h16 : p true 0 6 := Classical.byContradiction (fun t => c6 h h15 t)
  have h17 : ¬ p false 0 1 := fun t => c54 h h1 t h4 _x19 h9 _x12
  have h18 : p true 0 1 := Classical.byContradiction (fun t => c1 h h17 t)
  have h19 : ¬ p true 2 6 := fun t => c281 h _x23 h18 _x29 _x38 h12 t
  have h20 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h19)
  have h21 : ¬ p false 0 4 := fun t => c240 h t h1 _x12 h20 h3 h4
  have h22 : ¬ p false 1 5 := fun t => c860 h h3 t _x19 h10 _x12 h20
  have h23 : p true 0 4 := Classical.byContradiction (fun t => c4 h h21 t)
  have h24 : p true 1 5 := Classical.byContradiction (fun t => c10 h h22 t)
  exact c595 h h16 h23 _x37 _x29 h24 h12
theorem c5696 (_x35 : ¬ p true 2 5) (_x37 : p true 3 4) (_x30 : ¬ p true 1 4) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 1 6 := fun t => c5688 h t _x30 _x12 _x29 _x23 _x38
  have h1 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h0)
  have h2 : ¬ p false 3 6 := fun t => c5673 h t _x30 _x12 _x29 _x23 _x38
  have h3 : p true 3 6 := Classical.byContradiction (fun t => c18 h h2 t)
  have h4 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h5 : ¬ p true 0 3 := fun t => c5642 h t _x12 _x29 _x23 _x38
  have h6 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h5)
  have h7 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h8 : ¬ p false 0 5 := fun t => c5689 h t _x35 _x37 _x30 _x12 _x29 _x23 _x38
  have h9 : p true 0 5 := Classical.byContradiction (fun t => c5 h h8 t)
  have h10 : p false 3 4 := Classical.byContradiction (fun t => c5694 h t _x35 _x37 _x30 _x12 _x29 _x23 _x38)
  have h11 : ¬ p false 5 6 := fun t => c834 h h1 h4 h10 _x12 h7 t
  have h12 : p true 5 6 := Classical.byContradiction (fun t => c21 h h11 t)
  have h13 : ¬ p true 2 4 := fun t => c637 h h9 _x23 t _x37 h3 h12
  have h14 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h13)
  have h15 : ¬ p false 0 6 := fun t => c238 h t h6 _x12 h14 h4 h1
  have h16 : p true 0 6 := Classical.byContradiction (fun t => c6 h h15 t)
  have h17 : ¬ p false 4 5 := fun t => c5695 h t _x35 _x37 _x30 _x12 _x29 _x23 _x38
  have h18 : p true 4 5 := Classical.byContradiction (fun t => c19 h h17 t)
  have h19 : ¬ p true 2 6 := fun t => c659 h h9 _x23 t h3 _x37 h18
  have h20 : ¬ p true 0 1 := fun t => c503 h h16 t _x29 _x37 h18 h12
  have h21 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h19)
  have h22 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h20)
  exact c180 h h6 h22 h1 h21 h14 h10
theorem c5697 (_x40 : p true 4 5) (_x37 : p true 3 4) (_x30 : ¬ p true 1 4) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c5696 h t _x37 _x30 _x12 _x29 _x23 _x38)
  have h1 : ¬ p true 1 6 := fun t => c5688 h t _x30 _x12 _x29 _x23 _x38
  have h2 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h1)
  have h3 : ¬ p false 3 6 := fun t => c5673 h t _x30 _x12 _x29 _x23 _x38
  have h4 : p true 3 6 := Classical.byContradiction (fun t => c18 h h3 t)
  have h5 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h6 : ¬ p true 0 3 := fun t => c5642 h t _x12 _x29 _x23 _x38
  have h7 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h6)
  have h8 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h9 : ¬ p true 0 6 := fun t => c651 h t _x23 h0 _x40 _x37 h4
  have h10 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h9)
  have h11 : ¬ p false 4 6 := fun t => c234 h h10 h7 _x12 h8 h5 t
  have h12 : ¬ p false 2 4 := fun t => c238 h h10 h7 _x12 t h5 h2
  have h13 : p true 4 6 := Classical.byContradiction (fun t => c20 h h11 t)
  have h14 : p true 2 4 := Classical.byContradiction (fun t => c13 h h12 t)
  have h15 : ¬ p true 1 2 := fun t => c773 h _x29 t h0 _x40 h13 h4
  have h16 : ¬ p true 0 4 := fun t => c649 h t _x23 h0 _x38 h4 h13
  have h17 : ¬ p true 0 5 := fun t => c643 h t _x23 h14 h13 h4 _x38
  have h18 : ¬ p true 1 5 := fun t => c823 h t _x29 h4 h13 h14 h0
  exact c888 h h6 h16 h17 h9 h15 _x30 h18 h1
theorem c5698 (_x6 : p false 0 6) (_x26 : p true 0 5) (_x11 : p false 1 6) (_x39 : p true 3 6) (_x9 : p false 1 4) (_x3 : p false 0 3) (_x7 : p false 1 2) (_x12 : p false 2 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p false 4 6 := fun t => c234 h _x6 _x3 _x12 _x7 _x9 t
  have h1 : ¬ p false 2 4 := fun t => c238 h _x6 _x3 _x12 t _x9 _x11
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c20 h h0 t)
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c13 h h1 t)
  exact c643 h _x26 _x23 h3 h2 _x39 _x38
theorem c5699 (_x37 : p true 3 4) (_x30 : ¬ p true 1 4) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 1 6 := fun t => c5688 h t _x30 _x12 _x29 _x23 _x38
  have h1 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h0)
  have h2 : ¬ p false 3 6 := fun t => c5673 h t _x30 _x12 _x29 _x23 _x38
  have h3 : p true 3 6 := Classical.byContradiction (fun t => c18 h h2 t)
  have h4 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h5 : ¬ p true 0 3 := fun t => c5642 h t _x12 _x29 _x23 _x38
  have h6 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h5)
  have h7 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h8 : p true 2 5 := Classical.byContradiction (fun t => c5696 h t _x37 _x30 _x12 _x29 _x23 _x38)
  have h9 : ¬ p true 4 5 := fun t => c5697 h t _x37 _x30 _x12 _x29 _x23 _x38
  have h10 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h9)
  have h11 : ¬ p false 0 5 := fun t => c114 h t h6 _x12 h7 h4 h10
  have h12 : p true 0 5 := Classical.byContradiction (fun t => c5 h h11 t)
  have h13 : ¬ p false 0 6 := fun t => c5698 h t h12 h1 h3 h4 h6 h7 _x12 _x23 _x38
  have h14 : p true 0 6 := Classical.byContradiction (fun t => c6 h h13 t)
  have h15 : ¬ p true 1 5 := fun t => c331 h h14 _x23 h8 t _x29 h3
  have h16 : ¬ p true 4 6 := fun t => c647 h h14 _x23 h8 _x38 _x37 t
  have h17 : ¬ p true 2 4 := fun t => c733 h h14 h12 h8 t _x37 h3
  have h18 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h15)
  have h19 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h16)
  have h20 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h17)
  have h21 : ¬ p false 3 5 := fun t => c854 h h1 h18 t _x12 h20 h19
  have h22 : ¬ p false 0 4 := fun t => c116 h t h6 _x12 h7 h18 h10
  have h23 : p true 0 4 := Classical.byContradiction (fun t => c4 h h22 t)
  have h24 : ¬ p true 2 6 := fun t => c721 h h12 h23 _x37 h3 t h8
  have h25 : ¬ p true 5 6 := fun t => c655 h h23 _x23 h8 t h3 _x37
  have h26 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h24)
  have h27 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h25)
  have h28 : ¬ p false 3 4 := fun t => c860 h h1 h18 h10 t _x12 h26
  have h29 : p false 1 3 := Classical.byContradiction (fun t => c5540 h h13 h22 h1 h28 h2 h18 t h21 h19 h4 h27 h20 h26)
  exact c798 h h18 h29 _x12 h26 h19 h10
theorem c5700 (_x35 : p true 2 5) (_x22 : p true 0 1) (_x27 : p true 0 6) (_x30 : ¬ p true 1 4) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 3 4 := fun t => c5699 h t _x30 _x12 _x29 _x23 _x38
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h0)
  have h2 : ¬ p false 3 6 := fun t => c5673 h t _x30 _x12 _x29 _x23 _x38
  have h3 : p true 3 6 := Classical.byContradiction (fun t => c18 h h2 t)
  have h4 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h5 : ¬ p true 1 5 := fun t => c331 h _x27 _x23 _x35 t _x29 h3
  have h6 : ¬ p true 2 6 := fun t => c279 h _x27 _x22 _x29 _x38 _x35 t
  have h7 : ¬ p true 5 6 := fun t => c285 h _x23 _x22 _x29 h3 t _x35
  have h8 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h5)
  have h9 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h6)
  have h10 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h7)
  exact c836 h h8 h4 h1 _x12 h9 h10
theorem c5701 (_x20 : p false 4 6) (_x13 : p false 2 4) (_x26 : p true 0 5) (_x27 : p true 0 6) (_x30 : ¬ p true 1 4) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h1 : ¬ p true 0 3 := fun t => c5642 h t _x12 _x29 _x23 _x38
  have h2 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h1)
  have h3 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h4 : ¬ p false 3 6 := fun t => c5673 h t _x30 _x12 _x29 _x23 _x38
  have h5 : p true 3 6 := Classical.byContradiction (fun t => c18 h h4 t)
  have h6 : ¬ p true 1 6 := fun t => c5688 h t _x30 _x12 _x29 _x23 _x38
  have h7 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h6)
  have h8 : ¬ p false 0 6 := fun t => c5698 h t _x26 h7 h5 h3 h2 h0 _x12 _x23 _x38
  have h9 : ¬ p true 3 4 := fun t => c5699 h t _x30 _x12 _x29 _x23 _x38
  have h10 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h9)
  have h11 : ¬ p false 0 4 := fun t => c236 h t h2 _x12 h0 h7 _x20
  have h12 : ¬ p false 0 1 := fun t => c186 h h2 t h7 _x20 _x13 _x12
  have h13 : ¬ p false 0 2 := fun t => c200 h h2 t h0 h7 _x20 h10
  have h14 : p true 0 4 := Classical.byContradiction (fun t => c4 h h11 t)
  have h15 : p true 0 1 := Classical.byContradiction (fun t => c1 h h12 t)
  have h16 : ¬ p true 2 5 := fun t => c5700 h t h15 _x27 _x30 _x12 _x29 _x23 _x38
  have h17 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h16)
  have h18 : ¬ p false 1 5 := fun t => c850 h h7 t h17 _x12 h10 _x20
  have h19 : ¬ p false 5 6 := fun t => c834 h h7 h3 h10 _x12 h17 t
  have h20 : ¬ p false 3 5 := fun t => c766 h h7 h0 h17 t h10 _x20
  have h21 : p true 1 5 := Classical.byContradiction (fun t => c10 h h18 t)
  have h22 : p true 5 6 := Classical.byContradiction (fun t => c21 h h19 t)
  have h23 : p false 4 5 := Classical.byContradiction (fun t => c1073 h h12 h13 h11 h8 h18 h20 t h19)
  have h24 : ¬ p true 2 6 := fun t => c343 h _x26 _x23 t h5 _x29 h21
  have h25 : ¬ p true 2 3 := fun t => c323 h _x27 _x23 t _x29 h21 h22
  have h26 : ¬ p true 1 2 := fun t => c315 h _x27 _x23 t h21 _x38 h5
  have h27 : p true 4 6 := Classical.byContradiction (fun t => c5615 h t h25 h26 _x30 h16 h9 _x27 h21 h10 h23 h24 h0 _x29 _x38)
  exact c529 h h14 h15 h21 _x38 h5 h27
theorem c5702 (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x11 : p false 1 6) (_x39 : p true 3 6) (_x9 : p false 1 4) (_x3 : p false 0 3) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) : False := by
  have h0 : ¬ p true 2 6 := fun t => c343 h _x26 _x23 t _x39 _x29 _x31
  have h1 : ¬ p true 0 4 := fun t => c609 h _x26 t _x41 _x39 _x29 _x31
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h0)
  have h3 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h1)
  exact c240 h h3 _x3 _x12 h2 _x11 _x9
theorem c5703 (_x14 : p false 2 5) (_x10 : p false 1 5) (_x41 : p true 4 6) (_x13 : p false 2 4) (_x16 : p false 3 4) (_x11 : p false 1 6) (_x9 : p false 1 4) (_x3 : p false 0 3) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p false 5 6 := fun t => c834 h _x11 _x9 _x16 _x12 _x14 t
  have h1 : p true 5 6 := Classical.byContradiction (fun t => c21 h h0 t)
  have h2 : ¬ p false 0 1 := fun t => c60 h _x3 t _x10 _x14 _x13 _x16
  have h3 : ¬ p false 0 4 := fun t => c120 h t _x3 _x12 _x14 _x10 _x9
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h h2 t)
  have h5 : p true 0 4 := Classical.byContradiction (fun t => c4 h h3 t)
  exact c509 h h5 h4 _x29 _x38 h1 _x41
theorem c5704 (_x13 : p false 2 4) (_x26 : p true 0 5) (_x27 : p true 0 6) (_x30 : ¬ p true 1 4) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h1 : ¬ p true 0 3 := fun t => c5642 h t _x12 _x29 _x23 _x38
  have h2 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h1)
  have h3 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h4 : ¬ p false 3 6 := fun t => c5673 h t _x30 _x12 _x29 _x23 _x38
  have h5 : p true 3 6 := Classical.byContradiction (fun t => c18 h h4 t)
  have h6 : ¬ p true 1 6 := fun t => c5688 h t _x30 _x12 _x29 _x23 _x38
  have h7 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h6)
  have h8 : ¬ p false 0 6 := fun t => c5698 h t _x26 h7 h5 h3 h2 h0 _x12 _x23 _x38
  have h9 : ¬ p true 3 4 := fun t => c5699 h t _x30 _x12 _x29 _x23 _x38
  have h10 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h9)
  have h11 : ¬ p false 4 6 := fun t => c5701 h t _x13 _x26 _x27 _x30 _x12 _x29 _x23 _x38
  have h12 : p true 4 6 := Classical.byContradiction (fun t => c20 h h11 t)
  have h13 : ¬ p true 1 5 := fun t => c5702 h t h12 _x26 h7 h5 h3 h2 _x12 _x29 _x23
  have h14 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h13)
  have h15 : ¬ p false 2 5 := fun t => c5703 h t h14 h12 _x13 h10 h7 h3 h2 _x12 _x29 _x38
  have h16 : ¬ p false 0 5 := fun t => c118 h t h2 _x12 _x13 h3 h14
  have h17 : p true 2 5 := Classical.byContradiction (fun t => c14 h h15 t)
  have h18 : ¬ p true 0 4 := fun t => c649 h t _x23 h17 _x38 h5 h12
  have h19 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h18)
  have h20 : ¬ p false 4 5 := fun t => c116 h h19 h2 _x12 h0 h14 t
  have h21 : ¬ p false 2 6 := fun t => c240 h h19 h2 _x12 t h7 h3
  have h22 : ¬ p false 3 5 := fun t => c126 h h19 h2 t h14 h0 _x13
  exact c1868 h h16 h15 h22 h20 h8 h21 h4 h11
theorem c5705 (_x26 : p true 0 5) (_x27 : p true 0 6) (_x30 : ¬ p true 1 4) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 3 4 := fun t => c5699 h t _x30 _x12 _x29 _x23 _x38
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h0)
  have h2 : ¬ p true 1 6 := fun t => c5688 h t _x30 _x12 _x29 _x23 _x38
  have h3 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h2)
  have h4 : ¬ p false 3 6 := fun t => c5673 h t _x30 _x12 _x29 _x23 _x38
  have h5 : p true 3 6 := Classical.byContradiction (fun t => c18 h h4 t)
  have h6 : ¬ p true 0 3 := fun t => c5642 h t _x12 _x29 _x23 _x38
  have h7 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h6)
  have h8 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h9 : ¬ p false 2 4 := fun t => c5704 h t _x26 _x27 _x30 _x12 _x29 _x23 _x38
  have h10 : p true 2 4 := Classical.byContradiction (fun t => c13 h h9 t)
  have h11 : ¬ p true 4 6 := fun t => c643 h _x26 _x23 h10 t h5 _x38
  have h12 : ¬ p true 4 5 := fun t => c639 h _x27 _x23 h10 t _x38 h5
  have h13 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h11)
  have h14 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h12)
  have h15 : ¬ p false 0 4 := fun t => c236 h t h7 _x12 h8 h3 h13
  have h16 : ¬ p false 5 6 := fun t => c742 h h3 h8 _x12 h1 h14 t
  have h17 : p true 0 4 := Classical.byContradiction (fun t => c4 h h15 t)
  have h18 : p true 5 6 := Classical.byContradiction (fun t => c21 h h16 t)
  have h19 : ¬ p true 2 6 := fun t => c713 h _x26 h17 h10 t h5 _x38
  have h20 : ¬ p true 1 2 := fun t => c255 h _x27 h17 h10 t _x29 h5
  have h21 : ¬ p true 2 5 := fun t => c711 h _x27 h17 h10 t _x38 h5
  have h22 : ¬ p true 2 3 := fun t => c707 h _x27 h17 h10 t _x38 h18
  exact c1487 h h20 h22 h21 h19 _x30 h0 h12 h11
theorem c5706 (_x27 : p true 0 6) (_x30 : ¬ p true 1 4) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 3 4 := fun t => c5699 h t _x30 _x12 _x29 _x23 _x38
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h0)
  have h2 : ¬ p false 3 6 := fun t => c5673 h t _x30 _x12 _x29 _x23 _x38
  have h3 : p true 3 6 := Classical.byContradiction (fun t => c18 h h2 t)
  have h4 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h5 : ¬ p true 0 3 := fun t => c5642 h t _x12 _x29 _x23 _x38
  have h6 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h5)
  have h7 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h8 : ¬ p true 0 5 := fun t => c5705 h t _x27 _x30 _x12 _x29 _x23 _x38
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h8)
  have h10 : ¬ p false 4 5 := fun t => c114 h h9 h6 _x12 h7 h4 t
  have h11 : ¬ p false 2 5 := fun t => c122 h h9 h6 h1 h4 h7 t
  have h12 : p true 4 5 := Classical.byContradiction (fun t => c19 h h10 t)
  have h13 : p true 2 5 := Classical.byContradiction (fun t => c14 h h11 t)
  have h14 : ¬ p true 2 4 := fun t => c639 h _x27 _x23 t h12 _x38 h3
  have h15 : ¬ p true 1 5 := fun t => c331 h _x27 _x23 h13 t _x29 h3
  have h16 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h14)
  have h17 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h15)
  exact c118 h h9 h6 _x12 h16 h4 h17
theorem c5707 (_x30 : ¬ p true 1 4) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 0 3 := fun t => c5642 h t _x12 _x29 _x23 _x38
  have h1 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h0)
  have h2 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h3 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h4 : ¬ p false 3 6 := fun t => c5673 h t _x30 _x12 _x29 _x23 _x38
  have h5 : p true 3 6 := Classical.byContradiction (fun t => c18 h h4 t)
  have h6 : ¬ p true 1 6 := fun t => c5688 h t _x30 _x12 _x29 _x23 _x38
  have h7 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h6)
  have h8 : ¬ p true 3 4 := fun t => c5699 h t _x30 _x12 _x29 _x23 _x38
  have h9 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h8)
  have h10 : ¬ p true 0 6 := fun t => c5706 h t _x30 _x12 _x29 _x23 _x38
  have h11 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h10)
  have h12 : ¬ p true 0 5 := fun t => c5698 h h11 t h7 h5 h3 h1 h2 _x12 _x23 _x38
  have h13 : ¬ p false 2 6 := fun t => c242 h h11 h1 h9 h3 h2 t
  have h14 : ¬ p false 0 4 := fun t => c260 h h11 t h9 _x12 h2 h7
  have h15 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h12)
  have h16 : p true 2 6 := Classical.byContradiction (fun t => c15 h h13 t)
  have h17 : p true 0 4 := Classical.byContradiction (fun t => c4 h h14 t)
  have h18 : ¬ p false 4 5 := fun t => c114 h h15 h1 _x12 h2 h3 t
  have h19 : ¬ p true 4 5 := fun t => c661 h h17 _x23 h16 h5 _x38 t
  exact c19 h h18 h19
theorem c5709 (_x36 : p true 2 6) (_x40 : p true 4 5) (_x27 : ¬ p true 0 6) (_x5 : p false 0 5) (_x39 : p true 3 6) (_x16 : p false 3 4) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c5707 h t _x12 _x29 _x23 _x38)
  have h2 : ¬ p true 0 3 := fun t => c5642 h t _x12 _x29 _x23 _x38
  have h3 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h4 : ¬ p true 2 5 := fun t => c821 h h1 _x29 _x39 _x36 t _x40
  have h5 : ¬ p true 0 4 := fun t => c223 h t _x23 _x36 _x39 _x29 h1
  have h6 : ¬ p true 1 2 := fun t => c781 h h1 t _x36 _x39 _x38 _x40
  have h7 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h4)
  have h8 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h5)
  have h9 : ¬ p false 5 6 := fun t => c714 h h0 h8 _x16 _x12 h7 t
  have h10 : ¬ p false 4 6 := fun t => c730 h h0 _x5 h7 _x12 _x16 t
  have h11 : ¬ p false 1 6 := fun t => c260 h h0 h8 _x16 _x12 h3 t
  have h12 : p true 5 6 := Classical.byContradiction (fun t => c21 h h9 t)
  have h13 : p true 4 6 := Classical.byContradiction (fun t => c20 h h10 t)
  have h14 : p true 1 6 := Classical.byContradiction (fun t => c11 h h11 t)
  have h15 : ¬ p true 2 4 := fun t => c817 h h1 _x29 _x38 h12 _x36 t
  have h16 : ¬ p true 0 1 := fun t => c281 h _x23 t _x29 _x38 h12 _x36
  have h17 : ¬ p true 2 3 := fun t => c801 h h1 _x29 t _x36 h12 _x40
  exact c3190 h h16 _x27 h2 h17 h6 _x38 h14 h15 h13 h4 _x29
theorem c5710 (_x34 : ¬ p true 2 4) (_x42 : p true 5 6) (_x31 : p true 1 5) (_x32 : p true 1 6) (_x41 : p true 4 6) (_x35 : ¬ p true 2 5) (_x36 : ¬ p true 2 6) (_x40 : p true 4 5) (_x27 : ¬ p true 0 6) (_x39 : p true 3 6) (_x30 : p true 1 4) (_x29 : p true 1 3) (_x38 : p true 3 5) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c2290 h _x29 _x31 t _x34 _x27 _x30 _x36 _x39 _x40 _x41 _x42)
  exact c3882 h _x40 _x34 _x39 _x30 _x38 _x32 _x41 _x42 _x35 h0
theorem c5711 (_x25 : ¬ p true 0 4) (_x32 : p true 1 6) (_x35 : ¬ p true 2 5) (_x40 : p true 4 5) (_x27 : ¬ p true 0 6) (_x26 : ¬ p true 0 5) (_x39 : p true 3 6) (_x16 : p false 3 4) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h3 : ¬ p false 4 6 := fun t => c730 h h0 h1 h2 _x12 _x16 t
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c20 h h3 t)
  have h5 : ¬ p true 2 6 := fun t => c5709 h t _x40 _x27 h1 _x39 _x16 _x12 _x29 _x23 _x38
  have h6 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h5)
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c5707 h t _x12 _x29 _x23 _x38)
  have h8 : ¬ p true 0 3 := fun t => c5642 h t _x12 _x29 _x23 _x38
  have h9 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h10 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h11 : ¬ p false 1 5 := fun t => c140 h h1 h10 _x16 _x12 h9 t
  have h12 : ¬ p false 5 6 := fun t => c716 h h1 h10 _x16 _x12 h6 t
  have h13 : p true 1 5 := Classical.byContradiction (fun t => c10 h h11 t)
  have h14 : p true 5 6 := Classical.byContradiction (fun t => c21 h h12 t)
  have h15 : p true 2 4 := Classical.byContradiction (fun t => c5710 h t h14 h13 _x32 h4 _x35 h5 _x40 _x27 _x39 h7 _x29 _x38)
  have h16 : ¬ p true 2 3 := fun t => c859 h _x32 h13 _x40 h15 t _x39
  have h17 : ¬ p true 0 1 := fun t => c429 h _x23 t _x32 h14 _x40 h15
  exact c2344 h h15 _x26 h8 _x25 _x29 _x35 h16 h17 h7 _x38 h4 h14
theorem c5712 (_x32 : p true 1 6) (_x35 : ¬ p true 2 5) (_x40 : p true 4 5) (_x27 : ¬ p true 0 6) (_x26 : ¬ p true 0 5) (_x39 : p true 3 6) (_x16 : p false 3 4) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h3 : ¬ p false 4 6 := fun t => c730 h h0 h1 h2 _x12 _x16 t
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c20 h h3 t)
  have h5 : ¬ p true 2 6 := fun t => c5709 h t _x40 _x27 h1 _x39 _x16 _x12 _x29 _x23 _x38
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c5707 h t _x12 _x29 _x23 _x38)
  have h7 : ¬ p true 0 3 := fun t => c5642 h t _x12 _x29 _x23 _x38
  have h8 : p true 0 4 := Classical.byContradiction (fun t => c5711 h t _x32 _x35 _x40 _x27 _x26 _x39 _x16 _x12 _x29 _x23 _x38)
  have h9 : ¬ p true 0 1 := fun t => c541 h h8 t _x32 _x39 _x38 _x40
  have h10 : ¬ p true 1 2 := fun t => c193 h h8 _x23 t _x29 _x39 h4
  have h11 : ¬ p true 2 3 := fun t => c209 h h8 _x23 t _x39 _x32 h6
  exact c949 h h9 h7 _x26 _x27 h10 h11 _x35 h5
theorem c5713 (_x35 : ¬ p true 2 5) (_x40 : p true 4 5) (_x27 : ¬ p true 0 6) (_x26 : ¬ p true 0 5) (_x39 : p true 3 6) (_x16 : p false 3 4) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h1 : ¬ p true 2 6 := fun t => c5709 h t _x40 _x27 h0 _x39 _x16 _x12 _x29 _x23 _x38
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h3 : ¬ p true 0 3 := fun t => c5642 h t _x12 _x29 _x23 _x38
  have h4 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h3)
  have h5 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h6 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h7 : ¬ p false 4 6 := fun t => c730 h h2 h0 h6 _x12 _x16 t
  have h8 : p true 4 6 := Classical.byContradiction (fun t => c20 h h7 t)
  have h9 : ¬ p true 1 6 := fun t => c5712 h t _x35 _x40 _x27 _x26 _x39 _x16 _x12 _x29 _x23 _x38
  have h10 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h9)
  have h11 : ¬ p false 5 6 := fun t => c356 h h0 h4 _x12 h5 h10 t
  have h12 : ¬ p false 2 4 := fun t => c244 h h2 h4 _x16 t h5 h10
  have h13 : ¬ p false 0 4 := fun t => c260 h h2 t _x16 _x12 h5 h10
  have h14 : ¬ p false 1 5 := fun t => c358 h h2 h4 _x12 h6 t h10
  have h15 : p true 5 6 := Classical.byContradiction (fun t => c21 h h11 t)
  have h16 : p true 2 4 := Classical.byContradiction (fun t => c13 h h12 t)
  have h17 : p true 0 4 := Classical.byContradiction (fun t => c4 h h13 t)
  have h18 : p true 1 5 := Classical.byContradiction (fun t => c10 h h14 t)
  exact c2253 h h18 _x26 h17 _x29 h16 _x27 h1 _x38 _x39 h8 h15
theorem c5714 (_x40 : p true 4 5) (_x27 : ¬ p true 0 6) (_x26 : ¬ p true 0 5) (_x39 : p true 3 6) (_x16 : p false 3 4) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c5707 h t _x12 _x29 _x23 _x38)
  have h3 : ¬ p true 0 3 := fun t => c5642 h t _x12 _x29 _x23 _x38
  have h4 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h3)
  have h5 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h6 : ¬ p true 2 6 := fun t => c5709 h t _x40 _x27 h1 _x39 _x16 _x12 _x29 _x23 _x38
  have h7 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h6)
  have h8 : p true 2 5 := Classical.byContradiction (fun t => c5713 h t _x40 _x27 _x26 _x39 _x16 _x12 _x29 _x23 _x38)
  have h9 : ¬ p true 0 4 := fun t => c103 h t _x23 h8 _x38 _x29 h2
  have h10 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h9)
  have h11 : ¬ p false 1 5 := fun t => c140 h h1 h10 _x16 _x12 h5 t
  have h12 : ¬ p false 1 6 := fun t => c260 h h0 h10 _x16 _x12 h5 t
  have h13 : p true 1 5 := Classical.byContradiction (fun t => c10 h h11 t)
  have h14 : p true 1 6 := Classical.byContradiction (fun t => c11 h h12 t)
  have h15 : ¬ p true 2 4 := fun t => c831 h h14 h2 t h8 _x38 _x39
  have h16 : ¬ p true 0 1 := fun t => c305 h _x23 t h14 _x39 _x38 h8
  have h17 : ¬ p true 4 6 := fun t => c4768 h h8 h2 _x38 h15 h14 _x39 h13 t _x40 _x29
  have h18 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h16)
  have h19 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h17)
  exact c152 h h4 h18 h5 h7 h19 _x16
theorem c5715 (_x27 : ¬ p true 0 6) (_x26 : ¬ p true 0 5) (_x39 : p true 3 6) (_x16 : p false 3 4) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c5707 h t _x12 _x29 _x23 _x38)
  have h2 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h4 : ¬ p true 4 5 := fun t => c5714 h t _x27 _x26 _x39 _x16 _x12 _x29 _x23 _x38
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h4)
  have h6 : ¬ p false 2 6 := fun t => c740 h h3 h0 h5 _x16 _x12 t
  have h7 : ¬ p false 0 1 := fun t => c22 h h0 t h2 _x12 _x16 h5
  have h8 : p true 2 6 := Classical.byContradiction (fun t => c15 h h6 t)
  have h9 : p true 0 1 := Classical.byContradiction (fun t => c1 h h7 t)
  have h10 : ¬ p true 0 4 := fun t => c223 h t _x23 h8 _x39 _x29 h1
  have h11 : ¬ p true 1 5 := fun t => c293 h _x23 h9 t _x38 _x39 h8
  have h12 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h10)
  have h13 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h11)
  exact c140 h h0 h12 _x16 _x12 h2 h13
theorem c5716 (_x19 : p false 4 5) (_x4 : p false 0 4) (_x14 : p false 2 5) (_x13 : p false 2 4) (_x5 : p false 0 5) (_x39 : p true 3 6) (_x16 : p false 3 4) (_x3 : p false 0 3) (_x7 : p false 1 2) (_x12 : p false 2 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p false 1 3 := fun t => c138 h _x5 _x4 _x16 t _x7 _x14
  have h1 : ¬ p false 1 4 := fun t => c122 h _x5 _x3 _x16 t _x7 _x14
  have h2 : ¬ p false 1 5 := fun t => c124 h _x5 _x3 _x16 _x13 _x7 t
  have h3 : p true 1 5 := Classical.byContradiction (fun t => c10 h h2 t)
  have h4 : ¬ p false 0 1 := fun t => c22 h _x5 t _x7 _x12 _x16 _x19
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h h4 t)
  have h6 : ¬ p true 2 6 := fun t => c293 h _x23 h5 h3 _x38 _x39 t
  have h7 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h6)
  have h8 : ¬ p false 0 6 := fun t => c686 h t _x3 _x16 _x19 _x14 h7
  have h9 : ¬ p false 5 6 := fun t => c684 h _x5 _x3 _x16 _x13 h7 t
  have h10 : ¬ p false 4 6 := fun t => c688 h _x5 _x3 _x16 t h7 _x14
  have h11 : ¬ p false 3 6 := fun t => c720 h _x5 _x4 _x16 t h7 _x14
  exact c1368 h h4 h0 h1 h2 h8 h11 h10 h9
theorem c5717 (_x26 : ¬ p true 0 5) (_x39 : p true 3 6) (_x16 : p false 3 4) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c5707 h t _x12 _x29 _x23 _x38)
  have h1 : ¬ p true 0 3 := fun t => c5642 h t _x12 _x29 _x23 _x38
  have h2 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h1)
  have h3 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h5 : p true 0 6 := Classical.byContradiction (fun t => c5715 h t _x26 _x39 _x16 _x12 _x29 _x23 _x38)
  have h6 : ¬ p true 2 4 := fun t => c211 h h5 _x23 t h0 _x29 _x39
  have h7 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h6)
  have h8 : ¬ p false 1 5 := fun t => c124 h h4 h2 _x16 h7 h3 t
  have h9 : p true 1 5 := Classical.byContradiction (fun t => c10 h h8 t)
  have h10 : ¬ p true 1 2 := fun t => c315 h h5 _x23 t h9 _x38 _x39
  have h11 : ¬ p true 2 5 := fun t => c331 h h5 _x23 t h9 _x29 _x39
  have h12 : ¬ p true 0 4 := fun t => c591 h h5 t h0 h9 _x38 _x39
  have h13 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h11)
  have h14 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h12)
  have h15 : ¬ p false 4 5 := fun t => c5716 h t h14 h13 h7 h4 _x39 _x16 h2 h3 _x12 _x23 _x38
  have h16 : p true 4 5 := Classical.byContradiction (fun t => c19 h h15 t)
  have h17 : ¬ p true 0 1 := fun t => c519 h h5 t h0 h16 _x38 _x39
  have h18 : p true 2 3 := Classical.byContradiction (fun t => c961 h h17 h1 h12 _x26 h10 t h6 h11)
  have h19 : p true 2 6 := Classical.byContradiction (fun t => c958 h h17 h1 h12 _x26 h10 h6 h11 t)
  have h20 : ¬ p true 4 6 := fun t => c847 h h9 h0 t h19 h18 _x38
  have h21 : ¬ p true 1 6 := fun t => c845 h t h0 h16 _x38 h18 h19
  have h22 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h20)
  have h23 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h21)
  exact c236 h h14 h2 _x12 h3 h23 h22
theorem c5718 (_x19 : ¬ p false 4 5) (_x39 : p true 3 6) (_x16 : p false 3 4) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c5707 h t _x12 _x29 _x23 _x38)
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c5717 h t _x39 _x16 _x12 _x29 _x23 _x38)
  have h2 : ¬ p true 2 4 := fun t => c91 h h1 _x23 t h0 _x29 _x38
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h2)
  have h4 : ¬ p true 0 3 := fun t => c5642 h t _x12 _x29 _x23 _x38
  have h5 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h4)
  have h6 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h7 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h8 : ¬ p true 2 3 := fun t => c83 h h1 _x23 t _x29 h0 h7
  have h9 : ¬ p true 0 6 := fun t => c619 h t h1 h7 h0 _x29 _x39
  have h10 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h9)
  have h11 : ¬ p false 1 6 := fun t => c244 h h10 h5 _x16 h3 h6 t
  have h12 : p true 1 6 := Classical.byContradiction (fun t => c11 h h11 t)
  have h13 : ¬ p true 0 4 := fun t => c593 h h1 t h0 h12 _x39 _x38
  have h14 : ¬ p true 2 6 := fun t => c339 h h1 _x23 t h12 _x29 _x38
  have h15 : ¬ p true 1 2 := fun t => c319 h h1 _x23 t h12 _x39 _x38
  have h16 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h13)
  have h17 : p true 0 1 := Classical.byContradiction (fun t => c955 h t h4 h13 h9 h15 h8 h2 h14)
  have h18 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h14)
  have h19 : ¬ p false 1 3 := fun t => c258 h h10 h16 _x16 t h6 h18
  have h20 : ¬ p true 4 6 := fun t => c523 h h1 h17 h0 t _x39 _x38
  have h21 : ¬ p true 2 5 := fun t => c305 h _x23 h17 h12 _x39 _x38 t
  have h22 : ¬ p false 1 4 := fun t => c242 h h10 h5 _x16 t h6 h18
  have h23 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h20)
  have h24 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h21)
  have h25 : ¬ p false 0 1 := fun t => c142 h h10 t h6 _x12 _x16 h23
  have h26 : ¬ p false 3 5 := fun t => c690 h h10 h5 t h24 h3 h23
  have h27 : ¬ p false 5 6 := fun t => c676 h h16 h5 _x12 h24 t h23
  have h28 : ¬ p false 0 5 := fun t => c730 h h10 t h24 _x12 _x16 h23
  exact c1318 h h25 h19 h22 h11 h28 h26 _x19 h27
theorem c5719 (_x22 : p true 0 1) (_x25 : ¬ p true 0 4) (_x36 : ¬ p true 2 6) (_x19 : p false 4 5) (_x26 : p true 0 5) (_x39 : p true 3 6) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 0 3 := fun t => c5642 h t _x12 _x29 _x23 _x38
  have h1 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h0)
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h3 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h4 : ¬ p false 5 6 := fun t => c680 h h3 h1 _x12 h2 t _x19
  have h5 : p true 5 6 := Classical.byContradiction (fun t => c21 h h4 t)
  have h6 : ¬ p true 1 2 := fun t => c313 h _x26 _x23 t _x29 _x39 h5
  have h7 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h8 : ¬ p false 1 5 := fun t => c116 h h3 h1 _x12 h7 t _x19
  have h9 : p true 1 5 := Classical.byContradiction (fun t => c10 h h8 t)
  have h10 : p true 1 4 := Classical.byContradiction (fun t => c5707 h t _x12 _x29 _x23 _x38)
  have h11 : ¬ p true 4 6 := fun t => c523 h _x26 _x22 h10 t _x39 _x38
  have h12 : ¬ p true 3 4 := fun t => c517 h _x26 _x22 h10 t _x39 h5
  have h13 : ¬ p true 2 5 := fun t => c285 h _x23 _x22 _x29 _x39 h5 t
  have h14 : ¬ p true 2 3 := fun t => c297 h _x23 _x22 h9 h5 _x39 t
  have h15 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h11)
  have h16 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h13)
  have h17 : p true 4 5 := Classical.byContradiction (fun t => c1488 h h6 h14 h13 _x36 _x25 h12 t h11)
  have h18 : ¬ p false 0 6 := fun t => c674 h t h1 _x12 h16 _x19 h15
  have h19 : ¬ p true 0 6 := fun t => c619 h t _x26 h17 h10 _x29 _x39
  exact c6 h h18 h19
theorem c5720 (_x25 : ¬ p true 0 4) (_x36 : ¬ p true 2 6) (_x39 : p true 3 6) (_x16 : p false 3 4) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c5718 h t _x39 _x16 _x12 _x29 _x23 _x38)
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c5707 h t _x12 _x29 _x23 _x38)
  have h3 : p true 0 5 := Classical.byContradiction (fun t => c5717 h t _x39 _x16 _x12 _x29 _x23 _x38)
  have h4 : ¬ p true 2 4 := fun t => c91 h h3 _x23 t h2 _x29 _x38
  have h5 : ¬ p true 0 3 := fun t => c5642 h t _x12 _x29 _x23 _x38
  have h6 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h5)
  have h7 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h8 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h9 : ¬ p false 1 5 := fun t => c116 h h8 h6 _x12 h7 t h1
  have h10 : ¬ p false 5 6 := fun t => c680 h h8 h6 _x12 h0 t h1
  have h11 : p true 1 5 := Classical.byContradiction (fun t => c10 h h9 t)
  have h12 : p true 5 6 := Classical.byContradiction (fun t => c21 h h10 t)
  have h13 : ¬ p true 1 2 := fun t => c313 h h3 _x23 t _x29 _x39 h12
  have h14 : ¬ p true 0 1 := fun t => c5719 h t _x25 _x36 h1 h3 _x39 _x12 _x29 _x23 _x38
  have h15 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h14)
  have h16 : ¬ p false 2 5 := fun t => c32 h h6 h15 h7 t h1 _x16
  have h17 : ¬ p false 4 6 := fun t => c152 h h6 h15 h7 h0 t _x16
  have h18 : p true 2 5 := Classical.byContradiction (fun t => c14 h h16 t)
  have h19 : p true 4 6 := Classical.byContradiction (fun t => c20 h h17 t)
  have h20 : ¬ p true 0 6 := fun t => c331 h t _x23 h18 h11 _x29 _x39
  have h21 : ¬ p true 2 3 := fun t => c797 h h2 _x29 t h18 h12 h19
  exact c955 h h14 h5 _x25 h20 h13 h21 h4 _x36
theorem c5721 (_x25 : p true 0 4) (_x19 : p false 4 5) (_x26 : p true 0 5) (_x39 : p true 3 6) (_x16 : p false 3 4) (_x30 : p true 1 4) (_x7 : p false 1 2) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 1 6 := fun t => c593 h _x26 _x25 _x30 t _x39 _x38
  have h1 : ¬ p true 5 6 := fun t => c589 h _x26 _x25 _x30 _x29 _x39 t
  have h2 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h0)
  have h3 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h1)
  exact c742 h h2 _x7 _x12 _x16 _x19 h3
theorem c5722 (_x39 : p true 3 6) (_x16 : p false 3 4) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c5707 h t _x12 _x29 _x23 _x38)
  have h1 : ¬ p true 0 3 := fun t => c5642 h t _x12 _x29 _x23 _x38
  have h2 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h1)
  have h3 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h4 : p true 0 5 := Classical.byContradiction (fun t => c5717 h t _x39 _x16 _x12 _x29 _x23 _x38)
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c5718 h t _x39 _x16 _x12 _x29 _x23 _x38)
  have h6 : ¬ p true 0 4 := fun t => c5721 h t h5 h4 _x39 _x16 h0 h3 _x12 _x29 _x38
  have h7 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h6)
  have h8 : p true 2 6 := Classical.byContradiction (fun t => c5720 h h6 t _x39 _x16 _x12 _x29 _x23 _x38)
  have h9 : ¬ p false 1 5 := fun t => c116 h h7 h2 _x12 h3 t h5
  have h10 : ¬ p true 1 5 := fun t => c343 h h4 _x23 h8 _x39 _x29 t
  exact c10 h h9 h10
theorem c5723 (_x26 : p true 0 5) (_x36 : p true 2 6) (_x19 : p false 4 5) (_x16 : p false 3 4) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 3 6 := fun t => c5722 h t _x16 _x12 _x29 _x23 _x38
  have h1 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h0)
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c5707 h t _x12 _x29 _x23 _x38)
  have h3 : ¬ p true 0 3 := fun t => c5642 h t _x12 _x29 _x23 _x38
  have h4 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h3)
  have h5 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h6 : ¬ p true 2 4 := fun t => c91 h _x26 _x23 t h2 _x29 _x38
  have h7 : ¬ p true 1 6 := fun t => c339 h _x26 _x23 _x36 t _x29 _x38
  have h8 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h6)
  have h9 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h7)
  have h10 : ¬ p false 2 5 := fun t => c770 h h9 h5 t _x19 _x16 h1
  have h11 : ¬ p false 0 4 := fun t => c246 h t h4 h1 h9 h5 h8
  have h12 : p true 2 5 := Classical.byContradiction (fun t => c14 h h10 t)
  have h13 : p true 0 4 := Classical.byContradiction (fun t => c4 h h11 t)
  exact c103 h h13 _x23 h12 _x38 _x29 h2
theorem c5724 (_x31 : p true 1 5) (_x35 : ¬ p true 2 5) (_x37 : ¬ p true 3 4) (_x25 : p true 0 4) (_x32 : p true 1 6) (_x42 : ¬ p true 5 6) (_x26 : ¬ p true 0 5) (_x36 : p true 2 6) (_x39 : ¬ p true 3 6) (_x30 : p true 1 4) (_x24 : ¬ p true 0 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 2 3 := fun t => c89 h _x25 _x23 t _x38 _x31 _x30
  have h1 : ¬ p true 4 5 := fun t => c461 h _x25 _x23 _x36 _x32 _x31 t
  exact c1693 h _x24 h0 _x37 _x39 _x26 _x35 h1 _x42
theorem c5725 (_x25 : p true 0 4) (_x42 : ¬ p true 5 6) (_x26 : ¬ p true 0 5) (_x36 : p true 2 6) (_x39 : ¬ p true 3 6) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 0 3 := fun t => c5642 h t _x12 _x29 _x23 _x38
  have h1 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h0)
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h3 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h4 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h5 : ¬ p false 1 6 := fun t => c356 h h2 h1 _x12 h3 t h4
  have h6 : p true 1 6 := Classical.byContradiction (fun t => c11 h h5 t)
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c5707 h t _x12 _x29 _x23 _x38)
  have h8 : ¬ p true 3 4 := fun t => c219 h _x25 _x23 _x36 h6 _x29 t
  have h9 : ¬ p true 2 5 := fun t => c103 h _x25 _x23 t _x38 _x29 h7
  have h10 : ¬ p true 1 5 := fun t => c5724 h t h9 h8 _x25 h6 _x42 _x26 _x36 _x39 h7 h0 _x23 _x38
  have h11 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h10)
  have h12 : p true 2 3 := Classical.byContradiction (fun t => c1695 h h0 t h8 _x39 _x26 h10 h9 _x42)
  have h13 : ¬ p false 0 6 := fun t => c354 h t h1 _x12 h3 h11 h4
  have h14 : ¬ p true 0 6 := fun t => c253 h t _x25 h7 _x29 h12 _x36
  exact c6 h h13 h14
theorem c5726 (_x36 : p true 2 6) (_x19 : p false 4 5) (_x16 : p false 3 4) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 3 6 := fun t => c5722 h t _x16 _x12 _x29 _x23 _x38
  have h1 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h0)
  have h2 : ¬ p true 0 3 := fun t => c5642 h t _x12 _x29 _x23 _x38
  have h3 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h2)
  have h4 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h5 : ¬ p true 0 5 := fun t => c5723 h t _x36 _x19 _x16 _x12 _x29 _x23 _x38
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h5)
  have h7 : ¬ p false 1 4 := fun t => c114 h h6 h3 _x12 h4 t _x19
  have h8 : ¬ p false 0 1 := fun t => c22 h h6 t h4 _x12 _x16 _x19
  have h9 : p true 0 1 := Classical.byContradiction (fun t => c1 h h8 t)
  have h10 : ¬ p true 5 6 := fun t => c281 h _x23 h9 _x29 _x38 t _x36
  have h11 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h10)
  have h12 : ¬ p false 1 6 := fun t => c356 h h6 h3 _x12 h4 t h11
  have h13 : p true 1 6 := Classical.byContradiction (fun t => c11 h h12 t)
  have h14 : ¬ p true 0 4 := fun t => c5725 h t h10 h5 _x36 h0 _x12 _x29 _x23 _x38
  have h15 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h14)
  have h16 : ¬ p false 1 5 := fun t => c116 h h15 h3 _x12 h4 t _x19
  have h17 : ¬ p false 2 6 := fun t => c716 h h6 h15 _x16 _x12 t h11
  have h18 : ¬ p false 2 4 := fun t => c708 h h6 h15 t _x12 h1 h11
  have h19 : ¬ p false 0 2 := fun t => c632 h h15 t _x12 h1 h11 _x19
  have h20 : p true 1 5 := Classical.byContradiction (fun t => c10 h h16 t)
  have h21 : p true 2 4 := Classical.byContradiction (fun t => c13 h h18 t)
  have h22 : p false 2 5 := Classical.byContradiction (fun t => c1168 h h8 h7 h16 h12 h19 h18 t h17)
  have h23 : ¬ p true 4 5 := fun t => c815 h h13 _x29 _x38 t h21 _x36
  have h24 : ¬ p true 3 4 := fun t => c857 h h13 h20 _x38 t h21 _x36
  have h25 : ¬ p false 0 6 := fun t => c722 h t h15 _x19 h22 _x12 h1
  have h26 : p true 0 6 := Classical.byContradiction (fun t => c6 h h25 t)
  have h27 : ¬ p true 2 5 := fun t => c335 h h26 _x23 t _x38 _x29 h13
  have h28 : ¬ p true 2 3 := fun t => c291 h h26 h9 h20 _x38 t _x36
  exact c1693 h h2 h28 h24 h0 h5 h27 h23 h10
theorem c5727 (_x26 : ¬ p true 0 5) (_x19 : p false 4 5) (_x16 : p false 3 4) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h1 : ¬ p true 3 6 := fun t => c5722 h t _x16 _x12 _x29 _x23 _x38
  have h2 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h1)
  have h3 : ¬ p true 2 6 := fun t => c5726 h t _x19 _x16 _x12 _x29 _x23 _x38
  have h4 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h3)
  have h5 : ¬ p false 1 5 := fun t => c778 h t h0 h4 h2 _x16 _x19
  have h6 : p true 1 5 := Classical.byContradiction (fun t => c10 h h5 t)
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c5707 h t _x12 _x29 _x23 _x38)
  have h8 : ¬ p true 0 3 := fun t => c5642 h t _x12 _x29 _x23 _x38
  have h9 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h8)
  have h10 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h11 : ¬ p false 0 1 := fun t => c22 h h10 t h0 _x12 _x16 _x19
  have h12 : ¬ p false 2 4 := fun t => c698 h h10 h9 h2 h4 t _x19
  have h13 : ¬ p false 0 6 := fun t => c740 h t h10 _x19 _x16 _x12 h4
  have h14 : ¬ p false 4 6 := fun t => c678 h h10 h9 _x12 h4 t _x19
  have h15 : p true 0 1 := Classical.byContradiction (fun t => c1 h h11 t)
  have h16 : p true 2 4 := Classical.byContradiction (fun t => c13 h h12 t)
  have h17 : p true 0 6 := Classical.byContradiction (fun t => c6 h h13 t)
  have h18 : p true 4 6 := Classical.byContradiction (fun t => c20 h h14 t)
  have h19 : ¬ p true 5 6 := fun t => c443 h h17 _x23 h16 h7 h6 t
  have h20 : ¬ p true 4 5 := fun t => c45 h _x23 h15 _x29 _x38 t h16
  have h21 : ¬ p true 3 4 := fun t => c65 h _x23 h15 h6 _x38 t h16
  have h22 : ¬ p true 2 3 := fun t => c155 h h17 h15 _x29 t h16 h18
  have h23 : ¬ p true 2 5 := fun t => c451 h h17 _x23 t h6 h7 h18
  exact c1693 h h8 h22 h21 h1 _x26 h23 h20 h19
theorem c5728 (_x14 : p false 2 5) (_x26 : p true 0 5) (_x15 : p false 2 6) (_x19 : p false 4 5) (_x18 : p false 3 6) (_x16 : p false 3 4) (_x30 : p true 1 4) (_x3 : p false 0 3) (_x7 : p false 1 2) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p false 1 6 := fun t => c770 h t _x7 _x14 _x19 _x16 _x18
  have h1 : ¬ p false 0 4 := fun t => c700 h t _x3 _x18 _x15 _x14 _x19
  have h2 : ¬ p false 0 6 := fun t => c686 h t _x3 _x16 _x19 _x14 _x15
  have h3 : p true 1 6 := Classical.byContradiction (fun t => c11 h h0 t)
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c4 h h1 t)
  have h5 : p true 0 6 := Classical.byContradiction (fun t => c6 h h2 t)
  have h6 : ¬ p true 4 6 := fun t => c607 h _x26 h4 t h3 _x29 _x38
  have h7 : ¬ p true 5 6 := fun t => c587 h h5 h4 _x30 _x29 _x38 t
  have h8 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h6)
  have h9 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h7)
  exact c5631 h _x18 h9 h8 _x14 h1 _x16 _x19 _x15 _x7 _x12
theorem c5729 (_x19 : p false 4 5) (_x16 : p false 3 4) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 3 6 := fun t => c5722 h t _x16 _x12 _x29 _x23 _x38
  have h1 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h0)
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c5707 h t _x12 _x29 _x23 _x38)
  have h3 : ¬ p true 0 3 := fun t => c5642 h t _x12 _x29 _x23 _x38
  have h4 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h3)
  have h5 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h6 : ¬ p true 2 6 := fun t => c5726 h t _x19 _x16 _x12 _x29 _x23 _x38
  have h7 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h6)
  have h8 : p true 0 5 := Classical.byContradiction (fun t => c5727 h t _x19 _x16 _x12 _x29 _x23 _x38)
  have h9 : ¬ p true 2 4 := fun t => c91 h h8 _x23 t h2 _x29 _x38
  have h10 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h9)
  have h11 : ¬ p false 0 5 := fun t => c698 h t h4 h1 h7 h10 _x19
  have h12 : ¬ p false 2 5 := fun t => c5728 h t h8 h7 _x19 h1 _x16 h2 h4 h5 _x12 _x29 _x38
  have h13 : p true 2 5 := Classical.byContradiction (fun t => c14 h h12 t)
  have h14 : ¬ p true 0 4 := fun t => c103 h t _x23 h13 _x38 _x29 h2
  have h15 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h14)
  have h16 : ¬ p false 1 4 := fun t => c248 h h15 h4 h1 h7 h5 t
  have h17 : ¬ p false 1 6 := fun t => c246 h h15 h4 h1 t h5 h10
  have h18 : ¬ p false 5 6 := fun t => c680 h h15 h4 _x12 h7 t _x19
  have h19 : ¬ p false 0 1 := fun t => c150 h h15 t h5 h7 h1 _x16
  have h20 : p true 1 6 := Classical.byContradiction (fun t => c11 h h17 t)
  have h21 : ¬ p true 0 6 := fun t => c335 h t _x23 h13 _x38 _x29 h20
  have h22 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h21)
  have h23 : ¬ p false 3 5 := fun t => c694 h h22 h4 t _x19 h10 h7
  have h24 : ¬ p false 1 3 := fun t => c258 h h22 h15 _x16 t h5 h7
  exact c1320 h h19 h24 h16 h17 h11 h12 h23 h18
theorem c5730 (_x14 : ¬ p false 2 5) (_x21 : ¬ p false 5 6) (_x8 : ¬ p false 1 3) (_x1 : ¬ p false 0 1) (_x9 : ¬ p false 1 4) (_x6 : p false 0 6) (_x15 : p false 2 6) (_x11 : ¬ p false 1 6) (_x13 : p false 2 4) (_x19 : ¬ p false 4 5) (_x16 : p false 3 4) : False := by
  have h0 : p false 0 5 := Classical.byContradiction (fun t => c1319 h _x1 _x8 _x9 _x11 t _x14 _x19 _x21)
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c1317 h _x1 _x8 _x9 _x11 _x14 t _x19 _x21)
  exact c736 h _x6 h0 h1 _x16 _x13 _x15
theorem c5731 (_x21 : ¬ p false 5 6) (_x20 : p false 4 6) (_x8 : ¬ p false 1 3) (_x1 : ¬ p false 0 1) (_x9 : ¬ p false 1 4) (_x6 : p false 0 6) (_x15 : p false 2 6) (_x11 : ¬ p false 1 6) (_x4 : p false 0 4) (_x13 : p false 2 4) (_x19 : ¬ p false 4 5) (_x18 : p false 3 6) (_x16 : p false 3 4) (_x12 : p false 2 3) : False := by
  have h0 : p false 2 5 := Classical.byContradiction (fun t => c5730 h t _x21 _x8 _x1 _x9 _x6 _x15 _x11 _x13 _x19 _x16)
  have h1 : ¬ p false 0 5 := fun t => c728 h t _x4 _x20 _x18 _x12 h0
  have h2 : ¬ p false 3 5 := fun t => c718 h _x6 _x4 _x16 t h0 _x15
  exact c1318 h _x1 _x8 _x9 _x11 h1 h2 _x19 _x21
theorem c5732 (_x35 : p true 2 5) (_x26 : p true 0 5) (_x16 : p false 3 4) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c5707 h t _x12 _x29 _x23 _x38)
  have h1 : ¬ p true 2 4 := fun t => c91 h _x26 _x23 t h0 _x29 _x38
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h1)
  have h3 : ¬ p false 4 5 := fun t => c5729 h t _x16 _x12 _x29 _x23 _x38
  have h4 : p true 4 5 := Classical.byContradiction (fun t => c19 h h3 t)
  have h5 : ¬ p true 3 6 := fun t => c5722 h t _x16 _x12 _x29 _x23 _x38
  have h6 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h5)
  have h7 : ¬ p true 0 3 := fun t => c5642 h t _x12 _x29 _x23 _x38
  have h8 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h7)
  have h9 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h10 : ¬ p true 0 4 := fun t => c103 h t _x23 _x35 _x38 _x29 h0
  have h11 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h10)
  have h12 : ¬ p false 1 6 := fun t => c246 h h11 h8 h6 t h9 h2
  have h13 : p true 1 6 := Classical.byContradiction (fun t => c11 h h12 t)
  have h14 : ¬ p true 2 6 := fun t => c339 h _x26 _x23 t h13 _x29 _x38
  have h15 : ¬ p true 0 6 := fun t => c335 h t _x23 _x35 _x38 _x29 h13
  have h16 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h14)
  have h17 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h15)
  have h18 : ¬ p false 1 4 := fun t => c248 h h11 h8 h6 h16 h9 t
  have h19 : ¬ p false 0 1 := fun t => c150 h h11 t h9 h16 h6 _x16
  have h20 : ¬ p false 1 3 := fun t => c258 h h17 h11 _x16 t h9 h16
  have h21 : p true 0 1 := Classical.byContradiction (fun t => c1 h h19 t)
  have h22 : ¬ p true 4 6 := fun t => c425 h _x23 h21 h13 t h4 _x35
  have h23 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h22)
  have h24 : p false 5 6 := Classical.byContradiction (fun t => c5731 h t h23 h20 h19 h18 h17 h16 h12 h11 h2 h3 h6 _x16 _x12)
  have h25 : ¬ p false 0 5 := fun t => c684 h t h8 _x16 h2 h16 h24
  have h26 : ¬ p false 2 5 := fun t => c704 h h11 h8 h6 h24 t h2
  have h27 : ¬ p false 3 5 := fun t => c696 h h11 h8 t h24 h16 h2
  exact c1321 h h19 h20 h18 h12 h25 h26 h27 h3
theorem c5733 (_x4 : p false 0 4) (_x9 : ¬ p false 1 4) (_x15 : p false 2 6) (_x21 : ¬ p false 5 6) (_x5 : ¬ p false 0 5) (_x1 : ¬ p false 0 1) (_x11 : ¬ p false 1 6) (_x6 : p false 0 6) (_x14 : p false 2 5) (_x19 : ¬ p false 4 5) (_x16 : p false 3 4) (_x7 : p false 1 2) : False := by
  have h0 : ¬ p false 1 3 := fun t => c258 h _x6 _x4 _x16 t _x7 _x15
  have h1 : ¬ p false 3 5 := fun t => c718 h _x6 _x4 _x16 t _x14 _x15
  exact c1318 h _x1 h0 _x9 _x11 _x5 h1 _x19 _x21
theorem c5734 (_x6 : p false 0 6) (_x26 : p true 0 5) (_x16 : p false 3 4) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 2 5 := fun t => c5732 h t _x26 _x16 _x12 _x29 _x23 _x38
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h0)
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c5707 h t _x12 _x29 _x23 _x38)
  have h3 : ¬ p true 2 4 := fun t => c91 h _x26 _x23 t h2 _x29 _x38
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h3)
  have h5 : ¬ p false 4 5 := fun t => c5729 h t _x16 _x12 _x29 _x23 _x38
  have h6 : ¬ p true 3 6 := fun t => c5722 h t _x16 _x12 _x29 _x23 _x38
  have h7 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h6)
  have h8 : ¬ p true 0 3 := fun t => c5642 h t _x12 _x29 _x23 _x38
  have h9 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h8)
  have h10 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h11 : ¬ p false 1 6 := fun t => c244 h _x6 h9 _x16 h4 h10 t
  have h12 : ¬ p false 0 1 := fun t => c146 h _x6 t h10 h4 _x16 h7
  have h13 : ¬ p false 0 5 := fun t => c732 h _x6 t h1 h4 _x16 h7
  have h14 : ¬ p false 5 6 := fun t => c682 h _x6 h9 _x16 h4 h1 t
  have h15 : p true 1 6 := Classical.byContradiction (fun t => c11 h h11 t)
  have h16 : ¬ p true 2 6 := fun t => c339 h _x26 _x23 t h15 _x29 _x38
  have h17 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h16)
  have h18 : ¬ p false 1 4 := fun t => c242 h _x6 h9 _x16 t h10 h17
  have h19 : ¬ p false 0 4 := fun t => c5733 h t h18 h17 h14 h13 h12 h11 _x6 h1 h5 _x16 h10
  have h20 : p true 0 4 := Classical.byContradiction (fun t => c4 h h19 t)
  have h21 : ¬ p true 4 6 := fun t => c607 h _x26 h20 t h15 _x29 _x38
  have h22 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h21)
  have h23 : ¬ p false 1 3 := fun t => c226 h _x6 h9 t h10 h4 h22
  have h24 : ¬ p false 3 5 := fun t => c690 h _x6 h9 t h1 h4 h22
  exact c1318 h h12 h23 h18 h11 h13 h24 h5 h14
theorem c5735 (_x21 : ¬ p false 5 6) (_x15 : p false 2 6) (_x20 : p false 4 6) (_x27 : p true 0 6) (_x14 : p false 2 5) (_x13 : p false 2 4) (_x19 : ¬ p false 4 5) (_x18 : p false 3 6) (_x30 : p true 1 4) (_x3 : p false 0 3) (_x7 : p false 1 2) (_x29 : p true 1 3) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p false 0 5 := fun t => c702 h t _x3 _x18 _x20 _x13 _x14
  have h1 : ¬ p false 0 1 := fun t => c148 h _x3 t _x7 _x13 _x20 _x18
  have h2 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h3 : ¬ p true 0 4 := fun t => c587 h _x27 t _x30 _x29 _x38 h2
  have h4 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h3)
  have h5 : ¬ p false 1 6 := fun t => c246 h h4 _x3 _x18 t _x7 _x13
  have h6 : ¬ p false 1 4 := fun t => c248 h h4 _x3 _x18 _x15 _x7 t
  have h7 : ¬ p false 1 3 := fun t => c228 h h4 _x3 t _x7 _x15 _x20
  have h8 : ¬ p false 3 5 := fun t => c692 h h4 _x3 t _x14 _x15 _x20
  exact c1318 h h1 h7 h6 h5 h0 h8 _x19 _x21
theorem c5736 (_x25 : p true 0 4) (_x41 : ¬ p true 4 6) (_x27 : p true 0 6) (_x35 : ¬ p true 2 5) (_x33 : ¬ p true 2 3) (_x34 : ¬ p true 2 4) (_x40 : p true 4 5) (_x39 : ¬ p true 3 6) (_x30 : p true 1 4) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 1 2 := fun t => c73 h _x25 _x23 t _x29 _x38 _x40
  have h1 : ¬ p true 1 6 := fun t => c605 h _x27 _x25 _x40 _x38 _x29 t
  have h2 : ¬ p true 5 6 := fun t => c587 h _x27 _x25 _x30 _x29 _x38 t
  exact c1587 h h0 _x33 _x34 _x35 h1 _x39 _x41 h2
theorem c5737 (_x26 : p true 0 5) (_x16 : p false 3 4) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p false 4 5 := fun t => c5729 h t _x16 _x12 _x29 _x23 _x38
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c19 h h0 t)
  have h2 : ¬ p true 3 6 := fun t => c5722 h t _x16 _x12 _x29 _x23 _x38
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h2)
  have h4 : p true 1 4 := Classical.byContradiction (fun t => c5707 h t _x12 _x29 _x23 _x38)
  have h5 : ¬ p true 0 3 := fun t => c5642 h t _x12 _x29 _x23 _x38
  have h6 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h5)
  have h7 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h8 : ¬ p true 2 4 := fun t => c91 h _x26 _x23 t h4 _x29 _x38
  have h9 : ¬ p true 2 3 := fun t => c83 h _x26 _x23 t _x29 h4 h1
  have h10 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h8)
  have h11 : ¬ p true 2 5 := fun t => c5732 h t _x26 _x16 _x12 _x29 _x23 _x38
  have h12 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h11)
  have h13 : ¬ p false 0 6 := fun t => c5734 h t _x26 _x16 _x12 _x29 _x23 _x38
  have h14 : p true 0 6 := Classical.byContradiction (fun t => c6 h h13 t)
  have h15 : ¬ p true 4 6 := fun t => c615 h h14 _x26 _x38 _x29 h4 t
  have h16 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h15)
  have h17 : ¬ p true 0 4 := fun t => c5736 h t h15 h14 h11 h9 h8 h1 h2 h4 _x29 _x23 _x38
  have h18 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h17)
  have h19 : ¬ p false 1 6 := fun t => c246 h h18 h6 h3 t h7 h10
  have h20 : ¬ p false 5 6 := fun t => c704 h h18 h6 h3 t h12 h10
  have h21 : p true 1 6 := Classical.byContradiction (fun t => c11 h h19 t)
  have h22 : ¬ p false 2 6 := fun t => c5735 h h20 t h16 h14 h12 h10 h0 h3 h4 h6 h7 _x29 _x38
  have h23 : ¬ p true 2 6 := fun t => c339 h _x26 _x23 t h21 _x29 _x38
  exact c15 h h22 h23
theorem c5738 (_x20 : p false 4 6) (_x4 : p false 0 4) (_x27 : p true 0 6) (_x16 : p false 3 4) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 0 5 := fun t => c5737 h t _x16 _x12 _x29 _x23 _x38
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h0)
  have h2 : ¬ p true 3 6 := fun t => c5722 h t _x16 _x12 _x29 _x23 _x38
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h2)
  have h4 : ¬ p true 0 3 := fun t => c5642 h t _x12 _x29 _x23 _x38
  have h5 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h4)
  have h6 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h7 : ¬ p false 2 5 := fun t => c728 h h1 _x4 _x20 h3 _x12 t
  have h8 : ¬ p false 1 6 := fun t => c236 h _x4 h5 _x12 h6 t _x20
  have h9 : p true 2 5 := Classical.byContradiction (fun t => c14 h h7 t)
  have h10 : p true 1 6 := Classical.byContradiction (fun t => c11 h h8 t)
  exact c335 h _x27 _x23 h9 _x38 _x29 h10
theorem c5739 (_x4 : p false 0 4) (_x27 : p true 0 6) (_x16 : p false 3 4) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 0 5 := fun t => c5737 h t _x16 _x12 _x29 _x23 _x38
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h0)
  have h2 : ¬ p false 4 5 := fun t => c5729 h t _x16 _x12 _x29 _x23 _x38
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c19 h h2 t)
  have h4 : ¬ p true 3 6 := fun t => c5722 h t _x16 _x12 _x29 _x23 _x38
  have h5 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h4)
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c5707 h t _x12 _x29 _x23 _x38)
  have h7 : ¬ p true 0 3 := fun t => c5642 h t _x12 _x29 _x23 _x38
  have h8 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h7)
  have h9 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h10 : ¬ p false 1 5 := fun t => c140 h h1 _x4 _x16 _x12 h9 t
  have h11 : p true 1 5 := Classical.byContradiction (fun t => c10 h h10 t)
  have h12 : ¬ p false 4 6 := fun t => c5738 h t _x4 _x27 _x16 _x12 _x29 _x23 _x38
  have h13 : p true 4 6 := Classical.byContradiction (fun t => c20 h h12 t)
  have h14 : ¬ p true 2 3 := fun t => c203 h _x27 _x23 t _x29 h6 h13
  have h15 : ¬ p true 2 5 := fun t => c451 h _x27 _x23 t h11 h6 h13
  have h16 : ¬ p true 1 2 := fun t => c435 h _x27 _x23 t h11 h3 h13
  have h17 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h15)
  have h18 : ¬ p false 2 6 := fun t => c720 h h1 _x4 _x16 h5 t h17
  have h19 : ¬ p false 1 6 := fun t => c366 h h1 h8 h5 t h9 h17
  have h20 : p true 1 6 := Classical.byContradiction (fun t => c11 h h19 t)
  have h21 : p true 2 6 := Classical.byContradiction (fun t => c15 h h18 t)
  have h22 : ¬ p true 2 4 := fun t => c447 h _x27 _x23 t h3 h11 h20
  have h23 : ¬ p true 0 4 := fun t => c605 h _x27 t h3 _x38 _x29 h20
  exact c4195 h h13 h16 h14 h23 h7 h22 h6 h3 _x29 h21 _x38 _x27
theorem c5740 (_x27 : p true 0 6) (_x16 : p false 3 4) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 0 5 := fun t => c5737 h t _x16 _x12 _x29 _x23 _x38
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h0)
  have h2 : ¬ p false 4 5 := fun t => c5729 h t _x16 _x12 _x29 _x23 _x38
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c19 h h2 t)
  have h4 : ¬ p true 3 6 := fun t => c5722 h t _x16 _x12 _x29 _x23 _x38
  have h5 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h4)
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c5707 h t _x12 _x29 _x23 _x38)
  have h7 : ¬ p true 0 3 := fun t => c5642 h t _x12 _x29 _x23 _x38
  have h8 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h7)
  have h9 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h10 : ¬ p false 0 4 := fun t => c5739 h t _x27 _x16 _x12 _x29 _x23 _x38
  have h11 : p true 0 4 := Classical.byContradiction (fun t => c4 h h10 t)
  have h12 : ¬ p true 2 5 := fun t => c103 h h11 _x23 t _x38 _x29 h6
  have h13 : ¬ p true 1 6 := fun t => c605 h _x27 h11 h3 _x38 _x29 t
  have h14 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h12)
  have h15 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h13)
  exact c366 h h1 h8 h5 h15 h9 h14
theorem c5741 (_x25 : p true 0 4) (_x16 : p false 3 4) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 0 5 := fun t => c5737 h t _x16 _x12 _x29 _x23 _x38
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h0)
  have h2 : ¬ p true 3 6 := fun t => c5722 h t _x16 _x12 _x29 _x23 _x38
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h2)
  have h4 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h5 : ¬ p true 0 6 := fun t => c5740 h t _x16 _x12 _x29 _x23 _x38
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h5)
  have h7 : ¬ p false 1 5 := fun t => c370 h h6 h1 t h4 _x12 h3
  have h8 : p true 1 5 := Classical.byContradiction (fun t => c10 h h7 t)
  have h9 : ¬ p false 4 5 := fun t => c5729 h t _x16 _x12 _x29 _x23 _x38
  have h10 : p true 4 5 := Classical.byContradiction (fun t => c19 h h9 t)
  have h11 : p true 1 4 := Classical.byContradiction (fun t => c5707 h t _x12 _x29 _x23 _x38)
  have h12 : ¬ p true 0 3 := fun t => c5642 h t _x12 _x29 _x23 _x38
  have h13 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h12)
  have h14 : ¬ p true 2 5 := fun t => c103 h _x25 _x23 t _x38 _x29 h11
  have h15 : ¬ p true 1 2 := fun t => c73 h _x25 _x23 t _x29 _x38 h10
  have h16 : ¬ p true 2 3 := fun t => c89 h _x25 _x23 t _x38 h8 h11
  have h17 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h14)
  have h18 : ¬ p false 2 4 := fun t => c732 h h6 h1 h17 t _x16 h3
  have h19 : ¬ p false 1 6 := fun t => c366 h h1 h13 h3 t h4 h17
  have h20 : p true 2 4 := Classical.byContradiction (fun t => c13 h h18 t)
  have h21 : p true 1 6 := Classical.byContradiction (fun t => c11 h h19 t)
  have h22 : ¬ p true 0 1 := fun t => c45 h _x23 t _x29 _x38 h10 h20
  have h23 : ¬ p true 2 6 := fun t => c815 h h21 _x29 _x38 h10 h20 t
  exact c949 h h22 h12 h0 h5 h15 h16 h14 h23
theorem c5742 (_x14 : p false 2 5) (_x32 : p true 1 6) (_x4 : p false 0 4) (_x6 : p false 0 6) (_x5 : p false 0 5) (_x40 : p true 4 5) (_x18 : p false 3 6) (_x16 : p false 3 4) (_x29 : p true 1 3) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p false 2 6 := fun t => c720 h _x5 _x4 _x16 _x18 t _x14
  have h1 : ¬ p false 2 4 := fun t => c732 h _x6 _x5 _x14 t _x16 _x18
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h h0 t)
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c13 h h1 t)
  exact c815 h _x32 _x29 _x38 _x40 h3 h2
theorem c5743 (_x34 : p true 2 4) (_x32 : p true 1 6) (_x4 : p false 0 4) (_x40 : p true 4 5) (_x18 : p false 3 6) (_x16 : p false 3 4) (_x7 : p false 1 2) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 0 1 := fun t => c45 h _x23 t _x29 _x38 _x40 _x34
  have h1 : ¬ p true 2 6 := fun t => c815 h _x32 _x29 _x38 _x40 _x34 t
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h0)
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h1)
  exact c150 h _x4 h2 _x7 h3 _x18 _x16
theorem c5744 (_x16 : p false 3 4) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h1 : ¬ p true 3 6 := fun t => c5722 h t _x16 _x12 _x29 _x23 _x38
  have h2 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h1)
  have h3 : ¬ p false 4 5 := fun t => c5729 h t _x16 _x12 _x29 _x23 _x38
  have h4 : p true 4 5 := Classical.byContradiction (fun t => c19 h h3 t)
  have h5 : ¬ p true 0 5 := fun t => c5737 h t _x16 _x12 _x29 _x23 _x38
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h5)
  have h7 : ¬ p true 0 6 := fun t => c5740 h t _x16 _x12 _x29 _x23 _x38
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h7)
  have h9 : ¬ p true 0 4 := fun t => c5741 h t _x16 _x12 _x29 _x23 _x38
  have h10 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h9)
  have h11 : ¬ p false 1 4 := fun t => c250 h h8 h10 t h0 _x12 h2
  have h12 : ¬ p false 1 6 := fun t => c260 h h8 h10 _x16 _x12 h0 t
  have h13 : p true 1 6 := Classical.byContradiction (fun t => c11 h h12 t)
  have h14 : ¬ p false 2 5 := fun t => c5742 h t h13 h10 h8 h6 h4 h2 _x16 _x29 _x38
  have h15 : ¬ p true 2 4 := fun t => c5743 h t h13 h10 h4 h2 _x16 h0 _x29 _x23 _x38
  have h16 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h15)
  have h17 : ¬ p false 5 6 := fun t => c708 h h6 h10 h16 _x12 h2 t
  have h18 : ¬ p false 0 1 := fun t => c146 h h8 t h0 h16 _x16 h2
  have h19 : ¬ p false 1 3 := fun t => c254 h h8 h10 h16 h0 t h2
  have h20 : p true 5 6 := Classical.byContradiction (fun t => c21 h h17 t)
  have h21 : p true 0 1 := Classical.byContradiction (fun t => c1 h h18 t)
  have h22 : ¬ p false 2 6 := fun t => c5730 h h14 h17 h19 h18 h11 h8 t h12 h16 h3 _x16
  have h23 : ¬ p true 2 6 := fun t => c281 h _x23 h21 _x29 _x38 h20 t
  exact c15 h h22 h23
theorem c5745 (_x22 : p true 0 1) (_x19 : ¬ p false 4 5) (_x36 : ¬ p true 2 6) (_x34 : ¬ p true 2 4) (_x40 : p true 4 5) (_x11 : ¬ p false 1 6) (_x18 : p false 3 6) (_x32 : p true 1 6) (_x4 : p false 0 4) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : ¬ p false 3 4 := fun t => c5744 h t _x12 _x29 _x23 _x38
  have h2 : p true 3 4 := Classical.byContradiction (fun t => c16 h h1 t)
  have h3 : ¬ p false 1 4 := fun t => c5671 h h2 _x32 _x18 t _x12 _x29 _x23 _x38
  have h4 : p true 1 4 := Classical.byContradiction (fun t => c5707 h t _x12 _x29 _x23 _x38)
  have h5 : ¬ p true 0 3 := fun t => c5642 h t _x12 _x29 _x23 _x38
  have h6 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h5)
  have h7 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h8 : ¬ p true 2 5 := fun t => c53 h _x23 _x22 h4 h2 _x38 t
  have h9 : ¬ p true 2 3 := fun t => c57 h _x23 _x22 h4 _x40 _x38 t
  have h10 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h8)
  have h11 : ¬ p false 5 6 := fun t => c704 h _x4 h6 _x18 t h10 h0
  have h12 : p true 5 6 := Classical.byContradiction (fun t => c21 h h11 t)
  have h13 : ¬ p true 0 6 := fun t => c515 h t _x22 h4 h2 _x38 h12
  have h14 : ¬ p true 4 6 := fun t => c3257 h h13 h9 _x29 h12 _x38 _x32 h2 _x34 h4 _x40 _x36 t h8
  have h15 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h13)
  have h16 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h14)
  have h17 : ¬ p false 1 3 := fun t => c254 h h15 _x4 h0 h7 t _x18
  have h18 : ¬ p false 3 5 := fun t => c710 h h15 _x4 h0 h10 t _x18
  have h19 : ¬ p false 0 1 := fun t => c144 h _x4 t h7 _x12 _x18 h16
  have h20 : ¬ p false 0 5 := fun t => c728 h t _x4 h16 _x18 _x12 h10
  exact c1318 h h19 h17 h3 _x11 h20 h18 _x19 h11
theorem c5746 (_x14 : p false 2 5) (_x27 : ¬ p true 0 6) (_x41 : p true 4 6) (_x1 : p false 0 1) (_x36 : ¬ p true 2 6) (_x34 : ¬ p true 2 4) (_x40 : p true 4 5) (_x25 : ¬ p true 0 4) (_x18 : p false 3 6) (_x32 : p true 1 6) (_x4 : p false 0 4) (_x37 : p true 3 4) (_x30 : p true 1 4) (_x3 : p false 0 3) (_x29 : p true 1 3) (_x38 : p true 3 5) : False := by
  have h0 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h2 : ¬ p false 5 6 := fun t => c704 h _x4 _x3 _x18 t _x14 h1
  have h3 : ¬ p false 1 5 := fun t => c288 h _x3 _x1 t _x14 h0 _x18
  have h4 : p true 5 6 := Classical.byContradiction (fun t => c21 h h2 t)
  have h5 : p true 1 5 := Classical.byContradiction (fun t => c10 h h3 t)
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c2203 h _x32 t h4 h5 _x34 _x25 _x27 _x29 _x36 _x37 _x40 _x41)
  have h7 : ¬ p true 2 5 := fun t => c767 h _x32 h6 t _x38 _x37 _x41
  have h8 : ¬ p true 2 3 := fun t => c745 h h5 h6 t _x37 _x41 h4
  exact c3267 h _x27 h8 h6 _x38 _x34 _x30 h4 _x37 _x32 _x36 _x41 h7 _x29
theorem c5747 (_x35 : p true 2 5) (_x41 : p true 4 6) (_x22 : ¬ p true 0 1) (_x36 : ¬ p true 2 6) (_x34 : ¬ p true 2 4) (_x40 : p true 4 5) (_x25 : ¬ p true 0 4) (_x32 : p true 1 6) (_x37 : p true 3 4) (_x24 : ¬ p true 0 3) (_x29 : p true 1 3) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 0 5 := fun t => c4569 h _x40 _x38 _x32 _x41 _x35 _x29 _x34 _x37 t
  have h1 : ¬ p true 2 3 := fun t => c795 h _x32 _x29 t _x35 _x40 _x41
  have h2 : ¬ p true 1 2 := fun t => c767 h _x32 t _x35 _x38 _x37 _x41
  exact c960 h _x22 _x24 _x25 h0 h2 h1 _x34 _x36
theorem c5748 (_x22 : ¬ p true 0 1) (_x36 : ¬ p true 2 6) (_x34 : ¬ p true 2 4) (_x40 : p true 4 5) (_x25 : ¬ p true 0 4) (_x18 : p false 3 6) (_x32 : p true 1 6) (_x4 : p false 0 4) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : ¬ p false 3 4 := fun t => c5744 h t _x12 _x29 _x23 _x38
  have h2 : p true 3 4 := Classical.byContradiction (fun t => c16 h h1 t)
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c5707 h t _x12 _x29 _x23 _x38)
  have h4 : ¬ p true 0 3 := fun t => c5642 h t _x12 _x29 _x23 _x38
  have h5 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h4)
  have h6 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h7 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h8 : ¬ p false 4 6 := fun t => c144 h _x4 h7 h6 _x12 _x18 t
  have h9 : p true 4 6 := Classical.byContradiction (fun t => c20 h h8 t)
  have h10 : ¬ p true 2 5 := fun t => c5747 h t h9 _x22 _x36 _x34 _x40 _x25 _x32 h2 h4 _x29 _x38
  have h11 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h10)
  have h12 : ¬ p false 5 6 := fun t => c704 h _x4 h5 _x18 t h11 h0
  have h13 : p true 0 6 := Classical.byContradiction (fun t => c5746 h h11 t h9 h7 _x36 _x34 _x40 _x25 _x18 _x32 _x4 h2 h3 h5 _x29 _x38)
  have h14 : p true 5 6 := Classical.byContradiction (fun t => c21 h h12 t)
  have h15 : ¬ p true 0 5 := fun t => c615 h h13 t _x38 _x29 h3 h9
  have h16 : ¬ p true 1 2 := fun t => c311 h h13 _x23 t _x29 _x38 h14
  exact c2323 h _x29 h10 h16 _x34 h15 _x22 h13 h3 _x36 _x38 _x40 h14
theorem c5749 (_x36 : ¬ p true 2 6) (_x34 : ¬ p true 2 4) (_x40 : p true 4 5) (_x25 : ¬ p true 0 4) (_x11 : ¬ p false 1 6) (_x18 : p false 3 6) (_x32 : p true 1 6) (_x4 : p false 0 4) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p false 3 4 := fun t => c5744 h t _x12 _x29 _x23 _x38
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c16 h h0 t)
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c5707 h t _x12 _x29 _x23 _x38)
  have h3 : ¬ p true 0 3 := fun t => c5642 h t _x12 _x29 _x23 _x38
  have h4 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h3)
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c5748 h t _x36 _x34 _x40 _x25 _x18 _x32 _x4 _x12 _x29 _x23 _x38)
  have h7 : ¬ p true 2 5 := fun t => c53 h _x23 h6 h2 h1 _x38 t
  have h8 : p false 4 5 := Classical.byContradiction (fun t => c5745 h h6 t _x36 _x34 _x40 _x11 _x18 _x32 _x4 _x12 _x29 _x23 _x38)
  have h9 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h7)
  exact c700 h _x4 h4 _x18 h5 h9 h8
theorem c5750 (_x34 : ¬ p true 2 4) (_x40 : p true 4 5) (_x25 : ¬ p true 0 4) (_x11 : ¬ p false 1 6) (_x18 : p false 3 6) (_x32 : p true 1 6) (_x4 : p false 0 4) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p false 3 4 := fun t => c5744 h t _x12 _x29 _x23 _x38
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c16 h h0 t)
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c5707 h t _x12 _x29 _x23 _x38)
  have h3 : ¬ p true 0 3 := fun t => c5642 h t _x12 _x29 _x23 _x38
  have h4 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h3)
  have h5 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h6 : p true 2 6 := Classical.byContradiction (fun t => c5749 h t _x34 _x40 _x25 _x11 _x18 _x32 _x4 _x12 _x29 _x23 _x38)
  have h7 : ¬ p true 0 5 := fun t => c339 h t _x23 h6 _x32 _x29 _x38
  have h8 : ¬ p true 2 3 := fun t => c845 h _x32 h2 _x40 _x38 t h6
  have h9 : ¬ p true 2 5 := fun t => c839 h _x32 h2 h1 _x38 t h6
  have h10 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h7)
  have h11 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h9)
  have h12 : ¬ p false 5 6 := fun t => c708 h h10 _x4 h5 _x12 _x18 t
  have h13 : ¬ p true 1 2 := fun t => c4194 h t h5 h2 _x40 _x29 h6 h11 _x38 h10 h4
  have h14 : p true 5 6 := Classical.byContradiction (fun t => c21 h h12 t)
  exact c2071 h h7 h3 h8 _x34 h13 _x29 _x25 h9 h1 _x40 h14
theorem c5751 (_x40 : p true 4 5) (_x25 : ¬ p true 0 4) (_x11 : ¬ p false 1 6) (_x18 : p false 3 6) (_x32 : p true 1 6) (_x4 : p false 0 4) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p false 3 4 := fun t => c5744 h t _x12 _x29 _x23 _x38
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c16 h h0 t)
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c5707 h t _x12 _x29 _x23 _x38)
  have h3 : ¬ p true 0 3 := fun t => c5642 h t _x12 _x29 _x23 _x38
  have h4 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c5750 h t _x40 _x25 _x11 _x18 _x32 _x4 _x12 _x29 _x23 _x38)
  have h6 : ¬ p true 0 5 := fun t => c91 h t _x23 h5 h2 _x29 _x38
  have h7 : ¬ p true 0 1 := fun t => c45 h _x23 t _x29 _x38 _x40 h5
  have h8 : ¬ p true 0 6 := fun t => c215 h t _x23 h5 h1 _x29 _x32
  have h9 : ¬ p true 2 6 := fun t => c815 h _x32 _x29 _x38 _x40 h5 t
  have h10 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h6)
  have h11 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h7)
  have h12 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h8)
  have h13 : ¬ p false 5 6 := fun t => c264 h h10 h11 h4 _x12 _x18 t
  have h14 : ¬ p false 4 6 := fun t => c144 h _x4 h11 h4 _x12 _x18 t
  have h15 : ¬ p false 1 5 := fun t => c370 h h12 h10 t h4 _x12 _x18
  have h16 : p true 5 6 := Classical.byContradiction (fun t => c21 h h13 t)
  have h17 : p true 4 6 := Classical.byContradiction (fun t => c20 h h14 t)
  have h18 : p true 1 5 := Classical.byContradiction (fun t => c10 h h15 t)
  have h19 : ¬ p true 2 5 := fun t => c803 h _x32 _x29 h1 h5 t h16
  exact c3238 h h8 h3 h1 h18 h16 _x38 _x32 h5 _x40 h9 h17 h19 _x29
theorem c5752 (_x34 : p true 2 4) (_x19 : p false 4 5) (_x18 : p false 3 6) (_x32 : p true 1 6) (_x4 : p false 0 4) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h1 : ¬ p true 0 3 := fun t => c5642 h t _x12 _x29 _x23 _x38
  have h2 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h1)
  have h3 : ¬ p false 1 5 := fun t => c116 h _x4 h2 _x12 h0 t _x19
  have h4 : p true 1 5 := Classical.byContradiction (fun t => c10 h h3 t)
  have h5 : ¬ p false 3 4 := fun t => c5744 h t _x12 _x29 _x23 _x38
  have h6 : p true 3 4 := Classical.byContradiction (fun t => c16 h h5 t)
  have h7 : ¬ p false 1 4 := fun t => c5671 h h6 _x32 _x18 t _x12 _x29 _x23 _x38
  have h8 : p true 1 4 := Classical.byContradiction (fun t => c5707 h t _x12 _x29 _x23 _x38)
  have h9 : ¬ p true 0 5 := fun t => c91 h t _x23 _x34 h8 _x29 _x38
  have h10 : ¬ p true 0 1 := fun t => c65 h _x23 t h4 _x38 h6 _x34
  have h11 : ¬ p true 0 6 := fun t => c215 h t _x23 _x34 h6 _x29 _x32
  have h12 : ¬ p true 2 6 := fun t => c857 h _x32 h4 _x38 h6 _x34 t
  have h13 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h9)
  have h14 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h10)
  have h15 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h11)
  have h16 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h12)
  have h17 : ¬ p false 5 6 := fun t => c264 h h13 h14 h0 _x12 _x18 t
  have h18 : ¬ p false 4 6 := fun t => c678 h h13 h2 _x12 h16 t _x19
  have h19 : ¬ p false 3 5 := fun t => c270 h h13 h14 h0 h16 _x18 t
  have h20 : ¬ p false 2 4 := fun t => c738 h h15 h13 _x19 t _x12 _x18
  have h21 : ¬ p false 2 5 := fun t => c722 h h15 _x4 _x19 t _x12 _x18
  exact c1762 h h7 h20 h5 h18 h3 h21 h19 h17
theorem c5753 (_x36 : ¬ p true 2 6) (_x34 : ¬ p true 2 4) (_x31 : p true 1 5) (_x19 : p false 4 5) (_x25 : ¬ p true 0 4) (_x18 : p false 3 6) (_x32 : p true 1 6) (_x4 : p false 0 4) (_x37 : p true 3 4) (_x30 : p true 1 4) (_x24 : ¬ p true 0 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h3 : ¬ p false 0 5 := fun t => c698 h t h1 _x18 h2 h0 _x19
  have h4 : ¬ p false 2 5 := fun t => c700 h _x4 h1 _x18 h2 t _x19
  have h5 : p true 0 5 := Classical.byContradiction (fun t => c5 h h3 t)
  have h6 : p true 2 5 := Classical.byContradiction (fun t => c14 h h4 t)
  have h7 : ¬ p true 1 2 := fun t => c75 h h5 _x23 t _x30 _x37 _x38
  have h8 : ¬ p true 0 6 := fun t => c617 h t h5 _x38 _x37 _x30 _x32
  have h9 : ¬ p true 2 3 := fun t => c87 h h5 _x23 t _x37 _x30 _x31
  have h10 : ¬ p true 0 1 := fun t => c53 h _x23 t _x30 _x37 _x38 h6
  exact c955 h h10 _x24 _x25 h8 h7 h9 _x34 _x36
theorem c5754 (_x25 : ¬ p true 0 4) (_x11 : ¬ p false 1 6) (_x18 : p false 3 6) (_x32 : p true 1 6) (_x4 : p false 0 4) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p false 3 4 := fun t => c5744 h t _x12 _x29 _x23 _x38
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c16 h h0 t)
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c5707 h t _x12 _x29 _x23 _x38)
  have h3 : ¬ p true 0 3 := fun t => c5642 h t _x12 _x29 _x23 _x38
  have h4 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h3)
  have h5 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h6 : ¬ p true 4 5 := fun t => c5751 h t _x25 _x11 _x18 _x32 _x4 _x12 _x29 _x23 _x38
  have h7 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h6)
  have h8 : ¬ p false 1 5 := fun t => c116 h _x4 h4 _x12 h5 t h7
  have h9 : p true 1 5 := Classical.byContradiction (fun t => c10 h h8 t)
  have h10 : ¬ p true 2 4 := fun t => c5752 h t h7 _x18 _x32 _x4 _x12 _x29 _x23 _x38
  have h11 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h10)
  have h12 : p true 2 6 := Classical.byContradiction (fun t => c5753 h t h10 h9 h7 _x25 _x18 _x32 _x4 h1 h2 h3 _x23 _x38)
  have h13 : ¬ p true 0 5 := fun t => c339 h t _x23 h12 _x32 _x29 _x38
  have h14 : ¬ p true 2 5 := fun t => c839 h _x32 h2 h1 _x38 t h12
  have h15 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h13)
  have h16 : ¬ p false 5 6 := fun t => c708 h h15 _x4 h11 _x12 _x18 t
  have h17 : ¬ p false 0 6 := fun t => c738 h t h15 h7 h11 _x12 _x18
  have h18 : p true 5 6 := Classical.byContradiction (fun t => c21 h h16 t)
  have h19 : p true 0 6 := Classical.byContradiction (fun t => c6 h h17 t)
  have h20 : ¬ p true 1 2 := fun t => c787 h h2 t h12 h18 _x38 h1
  have h21 : ¬ p true 0 1 := fun t => c281 h _x23 t _x29 _x38 h18 h12
  exact c4205 h h9 h13 h14 h21 _x25 h20 h2 h10 h1 h12 h18 h19
theorem c5755 (_x34 : ¬ p true 2 4) (_x11 : ¬ p false 1 6) (_x18 : p false 3 6) (_x32 : p true 1 6) (_x4 : p false 0 4) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c5754 h t _x11 _x18 _x32 _x4 _x12 _x29 _x23 _x38)
  have h1 : ¬ p true 0 3 := fun t => c5642 h t _x12 _x29 _x23 _x38
  have h2 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h1)
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c5707 h t _x12 _x29 _x23 _x38)
  have h4 : ¬ p true 2 5 := fun t => c103 h h0 _x23 t _x38 _x29 h3
  have h5 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h4)
  have h6 : ¬ p false 3 4 := fun t => c5744 h t _x12 _x29 _x23 _x38
  have h7 : p true 3 4 := Classical.byContradiction (fun t => c16 h h6 t)
  have h8 : ¬ p true 2 6 := fun t => c219 h h0 _x23 t _x32 _x29 h7
  have h9 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h8)
  have h10 : ¬ p false 4 5 := fun t => c700 h _x4 h2 _x18 h9 h5 t
  have h11 : p true 4 5 := Classical.byContradiction (fun t => c19 h h10 t)
  have h12 : ¬ p true 0 6 := fun t => c605 h t h0 h11 _x38 _x29 _x32
  have h13 : ¬ p true 1 2 := fun t => c73 h h0 _x23 t _x29 _x38 h11
  have h14 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h15 : ¬ p true 0 1 := fun t => c5745 h t h10 h8 _x34 h11 _x11 _x18 _x32 _x4 _x12 _x29 _x23 _x38
  have h16 : ¬ p false 5 6 := fun t => c704 h _x4 h2 _x18 t h5 h14
  have h17 : p true 0 5 := Classical.byContradiction (fun t => c948 h h15 h1 t h12 h13 _x34 h4 h8)
  have h18 : p true 5 6 := Classical.byContradiction (fun t => c21 h h16 t)
  exact c597 h h17 h0 h7 _x29 _x32 h18
theorem c5756 (_x11 : ¬ p false 1 6) (_x18 : p false 3 6) (_x32 : p true 1 6) (_x4 : p false 0 4) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p false 3 4 := fun t => c5744 h t _x12 _x29 _x23 _x38
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c16 h h0 t)
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c5707 h t _x12 _x29 _x23 _x38)
  have h3 : ¬ p true 0 3 := fun t => c5642 h t _x12 _x29 _x23 _x38
  have h4 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h3)
  have h5 : p true 0 4 := Classical.byContradiction (fun t => c5754 h t _x11 _x18 _x32 _x4 _x12 _x29 _x23 _x38)
  have h6 : ¬ p true 2 5 := fun t => c103 h h5 _x23 t _x38 _x29 h2
  have h7 : ¬ p true 2 6 := fun t => c219 h h5 _x23 t _x32 _x29 h1
  have h8 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h6)
  have h9 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h7)
  have h10 : ¬ p false 4 5 := fun t => c700 h _x4 h4 _x18 h9 h8 t
  have h11 : p true 4 5 := Classical.byContradiction (fun t => c19 h h10 t)
  have h12 : ¬ p true 1 2 := fun t => c73 h h5 _x23 t _x29 _x38 h11
  have h13 : ¬ p true 0 6 := fun t => c605 h t h5 h11 _x38 _x29 _x32
  have h14 : p true 2 4 := Classical.byContradiction (fun t => c5755 h t _x11 _x18 _x32 _x4 _x12 _x29 _x23 _x38)
  have h15 : ¬ p true 0 5 := fun t => c91 h t _x23 h14 h2 _x29 _x38
  have h16 : ¬ p true 0 1 := fun t => c45 h _x23 t _x29 _x38 h11 h14
  have h17 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h15)
  have h18 : p true 2 3 := Classical.byContradiction (fun t => c949 h h16 h3 h15 h13 h12 t h6 h7)
  have h19 : ¬ p false 4 6 := fun t => c728 h h17 _x4 t _x18 _x12 h8
  have h20 : ¬ p true 4 6 := fun t => c205 h h5 _x23 h18 _x29 _x32 t
  exact c20 h h19 h20
theorem c5757 (_x18 : p false 3 6) (_x32 : p true 1 6) (_x4 : p false 0 4) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c5707 h t _x12 _x29 _x23 _x38)
  have h1 : ¬ p true 0 3 := fun t => c5642 h t _x12 _x29 _x23 _x38
  have h2 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h1)
  have h3 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h4 : p false 1 6 := Classical.byContradiction (fun t => c5756 h t _x18 _x32 _x4 _x12 _x29 _x23 _x38)
  have h5 : ¬ p false 2 4 := fun t => c246 h _x4 h2 _x18 h4 h3 t
  have h6 : ¬ p false 4 6 := fun t => c236 h _x4 h2 _x12 h3 h4 t
  have h7 : p true 2 4 := Classical.byContradiction (fun t => c13 h h5 t)
  have h8 : p true 4 6 := Classical.byContradiction (fun t => c20 h h6 t)
  have h9 : ¬ p true 0 5 := fun t => c91 h t _x23 h7 h0 _x29 _x38
  have h10 : ¬ p true 2 5 := fun t => c811 h _x32 _x29 _x38 t h7 h8
  have h11 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h9)
  have h12 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h10)
  exact c366 h h11 h2 _x18 h4 h3 h12
theorem c5759 (_x40 : p true 4 5) (_x41 : p true 4 6) (_x35 : ¬ p true 2 5) (_x22 : ¬ p true 0 1) (_x27 : ¬ p true 0 6) (_x26 : ¬ p true 0 5) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x32 : p true 1 6) (_x37 : p true 3 4) (_x24 : ¬ p true 0 3) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x38 : p true 3 5) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h1 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h2 : ¬ p true 2 6 := fun t => c815 h _x32 _x29 _x38 _x40 _x34 t
  have h3 : ¬ p true 1 2 := fun t => c759 h _x32 t _x34 _x40 _x38 _x39
  have h4 : ¬ p true 5 6 := fun t => c2314 h _x27 _x37 _x38 _x39 _x40 _x41 t
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h2)
  have h6 : p true 2 3 := Classical.byContradiction (fun t => c949 h _x22 _x24 _x26 _x27 h3 t _x35 h2)
  have h7 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h4)
  have h8 : ¬ p true 1 5 := fun t => c855 h _x32 t _x38 h6 _x34 _x41
  have h9 : ¬ p false 1 5 := fun t => c294 h h1 h0 t h7 h5 _x12
  exact c10 h h9 h8
theorem c5760 (_x41 : p true 4 6) (_x35 : ¬ p true 2 5) (_x22 : ¬ p true 0 1) (_x27 : ¬ p true 0 6) (_x26 : ¬ p true 0 5) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x32 : p true 1 6) (_x4 : p false 0 4) (_x37 : p true 3 4) (_x24 : ¬ p true 0 3) (_x7 : p false 1 2) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x38 : p true 3 5) : False := by
  have h0 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h1 : ¬ p true 4 5 := fun t => c5759 h t _x41 _x35 _x22 _x27 _x26 _x34 _x39 _x32 _x37 _x24 _x12 _x29 _x38
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h1)
  have h3 : ¬ p false 1 5 := fun t => c116 h _x4 h0 _x12 _x7 t h2
  have h4 : p true 1 5 := Classical.byContradiction (fun t => c10 h h3 t)
  have h5 : ¬ p true 2 6 := fun t => c857 h _x32 h4 _x38 _x37 _x34 t
  have h6 : ¬ p true 2 3 := fun t => c855 h _x32 h4 _x38 t _x34 _x41
  have h7 : ¬ p true 1 2 := fun t => c763 h h4 t _x34 _x41 _x39 _x38
  exact c949 h _x22 _x24 _x26 _x27 h7 h6 _x35 h5
theorem c5761 (_x34 : p true 2 4) (_x32 : p true 1 6) (_x4 : p false 0 4) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p false 3 6 := fun t => c5757 h t _x32 _x4 _x12 _x29 _x23 _x38
  have h1 : p true 3 6 := Classical.byContradiction (fun t => c18 h h0 t)
  have h2 : ¬ p false 3 4 := fun t => c5744 h t _x12 _x29 _x23 _x38
  have h3 : p true 3 4 := Classical.byContradiction (fun t => c16 h h2 t)
  have h4 : p true 1 4 := Classical.byContradiction (fun t => c5707 h t _x12 _x29 _x23 _x38)
  have h5 : ¬ p true 0 3 := fun t => c5642 h t _x12 _x29 _x23 _x38
  have h6 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h5)
  have h7 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h8 : ¬ p true 0 5 := fun t => c91 h t _x23 _x34 h4 _x29 _x38
  have h9 : ¬ p true 0 6 := fun t => c215 h t _x23 _x34 h3 _x29 _x32
  have h10 : ¬ p true 0 1 := fun t => c185 h _x23 t _x32 h1 h3 _x34
  have h11 : ¬ p true 2 5 := fun t => c831 h _x32 h4 _x34 t _x38 h1
  have h12 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h8)
  have h13 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h9)
  have h14 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h10)
  have h15 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h11)
  have h16 : ¬ p true 4 6 := fun t => c5760 h t h11 h10 h9 h8 _x34 h1 _x32 _x4 h3 h5 h7 _x12 _x29 _x38
  have h17 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h16)
  have h18 : ¬ p false 4 5 := fun t => c674 h h13 h6 _x12 h15 t h17
  have h19 : ¬ p true 2 6 := fun t => c3273 h t h17 h11 _x29 h7 h13 h12 _x4 h6 h14
  have h20 : ¬ p false 5 6 := fun t => c676 h _x4 h6 _x12 h15 t h17
  have h21 : p true 4 5 := Classical.byContradiction (fun t => c19 h h18 t)
  have h22 : p true 5 6 := Classical.byContradiction (fun t => c21 h h20 t)
  have h23 : ¬ p true 1 2 := fun t => c759 h _x32 t _x34 h21 _x38 h1
  have h24 : ¬ p true 2 3 := fun t => c827 h _x32 h4 _x34 t _x38 h22
  exact c3275 h h10 h9 h1 h23 h24 h3 h19 _x32 h22 h21 h4 h11 _x29
theorem c5762 (_x27 : ¬ p true 0 6) (_x40 : p true 4 5) (_x42 : p true 5 6) (_x20 : p false 4 6) (_x35 : ¬ p true 2 5) (_x5 : p false 0 5) (_x34 : ¬ p true 2 4) (_x39 : p true 3 6) (_x32 : p true 1 6) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : ¬ p false 3 4 := fun t => c5744 h t _x12 _x29 _x23 _x38
  have h2 : p true 3 4 := Classical.byContradiction (fun t => c16 h h1 t)
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c5707 h t _x12 _x29 _x23 _x38)
  have h4 : ¬ p true 0 3 := fun t => c5642 h t _x12 _x29 _x23 _x38
  have h5 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h4)
  have h6 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h8 : ¬ p false 1 5 := fun t => c490 h h7 _x5 t h6 h0 _x20
  have h9 : p true 1 5 := Classical.byContradiction (fun t => c10 h h8 t)
  have h10 : p true 2 6 := Classical.byContradiction (fun t => c3284 h _x39 _x29 _x34 h9 _x38 h2 t _x32 _x42 _x40 h3 _x35)
  have h11 : ¬ p true 0 1 := fun t => c173 h _x23 t h3 h2 _x39 h10
  exact c4631 h h10 _x42 h6 _x38 h11 _x27 _x32 _x39 h9 _x40 _x20 _x29 h2 h5
theorem c5763 (_x40 : p true 4 5) (_x42 : p true 5 6) (_x20 : p false 4 6) (_x35 : ¬ p true 2 5) (_x26 : ¬ p true 0 5) (_x34 : ¬ p true 2 4) (_x39 : p true 3 6) (_x32 : p true 1 6) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h1 : ¬ p false 3 4 := fun t => c5744 h t _x12 _x29 _x23 _x38
  have h2 : p true 3 4 := Classical.byContradiction (fun t => c16 h h1 t)
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c5707 h t _x12 _x29 _x23 _x38)
  have h4 : ¬ p true 0 3 := fun t => c5642 h t _x12 _x29 _x23 _x38
  have h5 : p true 0 6 := Classical.byContradiction (fun t => c5762 h t _x40 _x42 _x20 _x35 h0 _x34 _x39 _x32 _x12 _x29 _x23 _x38)
  have h6 : ¬ p true 1 2 := fun t => c195 h h5 _x23 t h3 h2 _x39
  have h7 : ¬ p true 0 4 := fun t => c605 h h5 t _x40 _x38 _x29 _x32
  have h8 : ¬ p true 2 3 := fun t => c207 h h5 _x23 t h2 h3 _x32
  exact c2071 h _x26 h4 h8 _x34 h6 _x29 h7 _x35 h2 _x40 _x42
theorem c5764 (_x20 : p false 4 6) (_x35 : ¬ p true 2 5) (_x26 : ¬ p true 0 5) (_x32 : p true 1 6) (_x4 : p false 0 4) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h1 : ¬ p true 2 4 := fun t => c5761 h t _x32 _x4 _x12 _x29 _x23 _x38
  have h2 : ¬ p false 3 6 := fun t => c5757 h t _x32 _x4 _x12 _x29 _x23 _x38
  have h3 : p true 3 6 := Classical.byContradiction (fun t => c18 h h2 t)
  have h4 : ¬ p false 3 4 := fun t => c5744 h t _x12 _x29 _x23 _x38
  have h5 : p true 3 4 := Classical.byContradiction (fun t => c16 h h4 t)
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c5707 h t _x12 _x29 _x23 _x38)
  have h7 : ¬ p true 0 3 := fun t => c5642 h t _x12 _x29 _x23 _x38
  have h8 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h7)
  have h9 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h10 : ¬ p false 5 6 := fun t => c676 h _x4 h8 _x12 h0 t _x20
  have h11 : p true 5 6 := Classical.byContradiction (fun t => c21 h h10 t)
  have h12 : ¬ p true 4 5 := fun t => c5763 h t h11 _x20 _x35 _x26 h1 h3 _x32 _x12 _x29 _x23 _x38
  have h13 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h12)
  have h14 : ¬ p false 1 5 := fun t => c116 h _x4 h8 _x12 h9 t h13
  have h15 : ¬ p false 0 6 := fun t => c674 h t h8 _x12 h0 h13 _x20
  have h16 : p true 1 5 := Classical.byContradiction (fun t => c10 h h14 t)
  have h17 : p true 0 6 := Classical.byContradiction (fun t => c6 h h15 t)
  have h18 : ¬ p true 0 4 := fun t => c599 h h17 t h5 _x38 h16 _x32
  have h19 : ¬ p true 1 2 := fun t => c315 h h17 _x23 t h16 _x38 h3
  have h20 : ¬ p true 2 3 := fun t => c327 h h17 _x23 t _x38 h16 _x32
  have h21 : ¬ p true 0 1 := fun t => c515 h h17 t h6 h5 _x38 h11
  exact c961 h h21 h7 h18 _x26 h19 h20 h1 _x35
theorem c5765 (_x19 : p false 4 5) (_x35 : ¬ p true 2 5) (_x26 : ¬ p true 0 5) (_x32 : p true 1 6) (_x4 : p false 0 4) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p false 4 6 := fun t => c5764 h t _x35 _x26 _x32 _x4 _x12 _x29 _x23 _x38
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c20 h h0 t)
  have h2 : ¬ p true 2 4 := fun t => c5761 h t _x32 _x4 _x12 _x29 _x23 _x38
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h2)
  have h4 : ¬ p false 3 6 := fun t => c5757 h t _x32 _x4 _x12 _x29 _x23 _x38
  have h5 : p true 3 6 := Classical.byContradiction (fun t => c18 h h4 t)
  have h6 : ¬ p false 3 4 := fun t => c5744 h t _x12 _x29 _x23 _x38
  have h7 : p true 3 4 := Classical.byContradiction (fun t => c16 h h6 t)
  have h8 : p true 1 4 := Classical.byContradiction (fun t => c5707 h t _x12 _x29 _x23 _x38)
  have h9 : ¬ p true 0 3 := fun t => c5642 h t _x12 _x29 _x23 _x38
  have h10 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h9)
  have h11 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h12 : ¬ p false 1 5 := fun t => c116 h _x4 h10 _x12 h11 t _x19
  have h13 : p true 1 5 := Classical.byContradiction (fun t => c10 h h12 t)
  have h14 : ¬ p true 0 6 := fun t => c5679 h t h1 h7 h13 _x32 h5 h9 _x29 _x23 _x38
  have h15 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h14)
  have h16 : ¬ p false 5 6 := fun t => c670 h h15 h10 _x12 h3 _x19 t
  have h17 : p true 5 6 := Classical.byContradiction (fun t => c21 h h16 t)
  have h18 : p true 2 6 := Classical.byContradiction (fun t => c3268 h _x38 h2 _x29 _x35 h13 h8 h17 h5 h7 _x32 t h1)
  have h19 : ¬ p true 0 4 := fun t => c223 h t _x23 h18 h5 _x29 h8
  have h20 : ¬ p true 2 3 := fun t => c847 h h13 h8 h1 h18 t _x38
  have h21 : ¬ p true 0 1 := fun t => c161 h _x23 t _x29 h7 h1 h18
  have h22 : ¬ p true 1 2 := fun t => c783 h h13 t h18 h1 h7 _x38
  exact c961 h h21 h9 h19 _x26 h22 h20 h2 _x35
theorem c5766 (_x31 : p true 1 5) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x35 : ¬ p true 2 5) (_x34 : ¬ p true 2 4) (_x39 : p true 3 6) (_x32 : p true 1 6) (_x37 : p true 3 4) (_x30 : p true 1 4) (_x24 : ¬ p true 0 3) (_x29 : p true 1 3) (_x38 : p true 3 5) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c3247 h _x38 _x32 _x29 _x39 _x37 _x31 _x34 _x30 _x40 t _x41 _x35)
  have h1 : ¬ p true 2 3 := fun t => c845 h _x32 _x30 _x40 _x38 t h0
  exact c3189 h _x37 _x24 _x31 h1 _x38 _x32 _x39 _x34 _x40 h0 _x41 _x35 _x29
theorem c5767 (_x35 : ¬ p true 2 5) (_x26 : ¬ p true 0 5) (_x32 : p true 1 6) (_x4 : p false 0 4) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h1 : ¬ p true 2 4 := fun t => c5761 h t _x32 _x4 _x12 _x29 _x23 _x38
  have h2 : ¬ p false 3 6 := fun t => c5757 h t _x32 _x4 _x12 _x29 _x23 _x38
  have h3 : p true 3 6 := Classical.byContradiction (fun t => c18 h h2 t)
  have h4 : ¬ p false 3 4 := fun t => c5744 h t _x12 _x29 _x23 _x38
  have h5 : p true 3 4 := Classical.byContradiction (fun t => c16 h h4 t)
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c5707 h t _x12 _x29 _x23 _x38)
  have h7 : ¬ p true 0 3 := fun t => c5642 h t _x12 _x29 _x23 _x38
  have h8 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h7)
  have h9 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h10 : ¬ p false 4 6 := fun t => c5764 h t _x35 _x26 _x32 _x4 _x12 _x29 _x23 _x38
  have h11 : p true 4 6 := Classical.byContradiction (fun t => c20 h h10 t)
  have h12 : ¬ p false 4 5 := fun t => c5765 h t _x35 _x26 _x32 _x4 _x12 _x29 _x23 _x38
  have h13 : p true 4 5 := Classical.byContradiction (fun t => c19 h h12 t)
  have h14 : ¬ p true 5 6 := fun t => c2332 h h5 _x38 t h11 h13 h3
  have h15 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h14)
  have h16 : ¬ p true 1 5 := fun t => c5766 h t h13 h11 _x35 h1 h3 _x32 h5 h6 h7 _x29 _x38
  have h17 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h16)
  have h18 : ¬ p false 0 6 := fun t => c354 h t h8 _x12 h9 h17 h15
  have h19 : ¬ p true 1 2 := fun t => c5161 h h1 h5 h8 h0 h17 h6 h15 t _x12 _x29 _x23 _x38
  have h20 : p true 0 6 := Classical.byContradiction (fun t => c6 h h18 t)
  have h21 : ¬ p true 0 1 := fun t => c519 h h20 t h6 h13 _x38 h3
  have h22 : ¬ p true 0 4 := fun t => c605 h h20 t h13 _x38 _x29 _x32
  have h23 : ¬ p true 2 3 := fun t => c207 h h20 _x23 t h5 h6 _x32
  exact c961 h h21 h7 h22 _x26 h19 h23 h1 _x35
theorem c5768 (_x40 : p true 4 5) (_x36 : ¬ p true 2 6) (_x22 : ¬ p true 0 1) (_x27 : ¬ p true 0 6) (_x25 : ¬ p true 0 4) (_x35 : p true 2 5) (_x34 : ¬ p true 2 4) (_x39 : p true 3 6) (_x32 : p true 1 6) (_x37 : p true 3 4) (_x30 : p true 1 4) (_x24 : ¬ p true 0 3) : False := by
  have h0 : ¬ p true 1 2 := fun t => c771 h _x32 t _x35 _x40 _x37 _x39
  have h1 : ¬ p true 2 3 := fun t => c843 h _x32 _x30 _x40 _x35 t _x39
  exact c955 h _x22 _x24 _x25 _x27 h0 h1 _x34 _x36
theorem c5769 (_x26 : ¬ p true 0 5) (_x32 : p true 1 6) (_x4 : p false 0 4) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 2 4 := fun t => c5761 h t _x32 _x4 _x12 _x29 _x23 _x38
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h0)
  have h2 : ¬ p false 3 6 := fun t => c5757 h t _x32 _x4 _x12 _x29 _x23 _x38
  have h3 : p true 3 6 := Classical.byContradiction (fun t => c18 h h2 t)
  have h4 : ¬ p false 3 4 := fun t => c5744 h t _x12 _x29 _x23 _x38
  have h5 : p true 3 4 := Classical.byContradiction (fun t => c16 h h4 t)
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c5707 h t _x12 _x29 _x23 _x38)
  have h7 : ¬ p true 0 3 := fun t => c5642 h t _x12 _x29 _x23 _x38
  have h8 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h7)
  have h9 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h10 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h11 : p true 2 5 := Classical.byContradiction (fun t => c5767 h t _x26 _x32 _x4 _x12 _x29 _x23 _x38)
  have h12 : ¬ p true 0 4 := fun t => c103 h t _x23 h11 _x38 _x29 h6
  have h13 : ¬ p true 0 6 := fun t => c335 h t _x23 h11 _x38 _x29 _x32
  have h14 : ¬ p true 0 1 := fun t => c53 h _x23 t h6 h5 _x38 h11
  have h15 : ¬ p true 2 6 := fun t => c839 h _x32 h6 h5 _x38 h11 t
  have h16 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h13)
  have h17 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h15)
  have h18 : ¬ p true 4 5 := fun t => c5768 h t h15 h14 h13 h12 h11 h0 h3 _x32 h5 h6 h7
  have h19 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h18)
  have h20 : ¬ p false 1 5 := fun t => c116 h _x4 h8 _x12 h9 t h19
  have h21 : ¬ p false 4 6 := fun t => c678 h h10 h8 _x12 h17 t h19
  have h22 : ¬ p false 5 6 := fun t => c670 h h16 h8 _x12 h1 h19 t
  have h23 : p true 1 5 := Classical.byContradiction (fun t => c10 h h20 t)
  have h24 : p true 4 6 := Classical.byContradiction (fun t => c20 h h21 t)
  have h25 : p true 5 6 := Classical.byContradiction (fun t => c21 h h22 t)
  have h26 : ¬ p true 2 3 := fun t => c849 h h23 h6 h24 h3 t h11
  have h27 : p true 1 2 := Classical.byContradiction (fun t => c3122 h h14 h5 _x29 t h26 h23 h6 h15 h25 _x32 h0 h3 h24)
  exact c769 h h6 h27 h11 _x38 h3 h24
theorem c5770 (_x35 : p true 2 5) (_x36 : ¬ p true 2 6) (_x26 : p true 0 5) (_x34 : ¬ p true 2 4) (_x39 : p true 3 6) (_x32 : p true 1 6) (_x4 : p false 0 4) (_x37 : p true 3 4) (_x30 : p true 1 4) (_x24 : ¬ p true 0 3) (_x7 : p false 1 2) (_x12 : p false 2 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 0 4 := fun t => c593 h _x26 t _x30 _x32 _x39 _x38
  have h1 : ¬ p true 0 6 := fun t => c617 h t _x26 _x38 _x37 _x30 _x32
  have h2 : ¬ p true 1 2 := fun t => c75 h _x26 _x23 t _x30 _x37 _x38
  have h3 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h4 : ¬ p true 0 1 := fun t => c53 h _x23 t _x30 _x37 _x38 _x35
  have h5 : p true 2 3 := Classical.byContradiction (fun t => c955 h h4 _x24 h0 h1 h2 t _x34 _x36)
  have h6 : ¬ p true 4 5 := fun t => c5768 h t _x36 h4 h1 h0 _x35 _x34 _x39 _x32 _x37 _x30 _x24
  have h7 : ¬ p true 1 5 := fun t => c329 h _x26 _x23 h5 _x39 _x32 t
  have h8 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h6)
  have h9 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h7)
  exact c116 h _x4 h3 _x12 _x7 h9 h8
theorem c5771 (_x32 : p true 1 6) (_x4 : p false 0 4) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p false 3 4 := fun t => c5744 h t _x12 _x29 _x23 _x38
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c16 h h0 t)
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c5707 h t _x12 _x29 _x23 _x38)
  have h3 : ¬ p true 0 3 := fun t => c5642 h t _x12 _x29 _x23 _x38
  have h4 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h5 : ¬ p false 3 6 := fun t => c5757 h t _x32 _x4 _x12 _x29 _x23 _x38
  have h6 : p true 3 6 := Classical.byContradiction (fun t => c18 h h5 t)
  have h7 : ¬ p true 2 4 := fun t => c5761 h t _x32 _x4 _x12 _x29 _x23 _x38
  have h8 : p true 0 5 := Classical.byContradiction (fun t => c5769 h t _x32 _x4 _x12 _x29 _x23 _x38)
  have h9 : ¬ p true 1 2 := fun t => c75 h h8 _x23 t h2 h1 _x38
  have h10 : ¬ p true 0 6 := fun t => c617 h t h8 _x38 h1 h2 _x32
  have h11 : ¬ p true 2 6 := fun t => c339 h h8 _x23 t _x32 _x29 _x38
  have h12 : ¬ p true 0 4 := fun t => c593 h h8 t h2 _x32 h6 _x38
  have h13 : ¬ p true 2 5 := fun t => c5770 h t h11 h8 h7 h6 _x32 _x4 h1 h2 h3 h4 _x12 _x23 _x38
  have h14 : p true 0 1 := Classical.byContradiction (fun t => c953 h t h3 h12 h10 h9 h7 h13 h11)
  have h15 : ¬ p false 4 5 := fun t => c5719 h h14 h12 h11 t h8 h6 _x12 _x29 _x23 _x38
  have h16 : ¬ p true 4 5 := fun t => c539 h h8 h14 _x32 h6 h1 t
  exact c19 h h15 h16
theorem c5772 (_x19 : p false 4 5) (_x35 : ¬ p true 2 5) (_x34 : ¬ p true 2 4) (_x4 : p false 0 4) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h1 : ¬ p true 1 6 := fun t => c5771 h t _x4 _x12 _x29 _x23 _x38
  have h2 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h1)
  have h3 : ¬ p true 0 3 := fun t => c5642 h t _x12 _x29 _x23 _x38
  have h4 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h3)
  have h5 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h6 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h7 : ¬ p false 3 6 := fun t => c246 h _x4 h4 t h2 h5 h6
  have h8 : p true 3 6 := Classical.byContradiction (fun t => c18 h h7 t)
  have h9 : ¬ p false 4 6 := fun t => c236 h _x4 h4 _x12 h5 h2 t
  have h10 : p true 4 6 := Classical.byContradiction (fun t => c20 h h9 t)
  have h11 : ¬ p false 3 4 := fun t => c5744 h t _x12 _x29 _x23 _x38
  have h12 : p true 3 4 := Classical.byContradiction (fun t => c16 h h11 t)
  have h13 : p true 1 4 := Classical.byContradiction (fun t => c5707 h t _x12 _x29 _x23 _x38)
  have h14 : ¬ p false 1 5 := fun t => c116 h _x4 h4 _x12 h5 t _x19
  have h15 : ¬ p false 0 6 := fun t => c484 h t _x4 _x19 h0 h5 h2
  have h16 : p true 1 5 := Classical.byContradiction (fun t => c10 h h14 t)
  have h17 : p true 0 6 := Classical.byContradiction (fun t => c6 h h15 t)
  have h18 : ¬ p true 1 2 := fun t => c195 h h17 _x23 t h13 h12 h8
  have h19 : ¬ p true 2 3 := fun t => c203 h h17 _x23 t _x29 h13 h10
  have h20 : ¬ p true 0 1 := fun t => c527 h h17 t h16 _x38 h12 h10
  have h21 : ¬ p true 0 4 := fun t => c591 h h17 t h13 h16 _x38 h8
  exact c3219 h h20 h21 h3 h19 h16 h18 _x34 h12 h10 _x35 _x29
theorem c5773 (_x35 : ¬ p true 2 5) (_x34 : ¬ p true 2 4) (_x4 : p false 0 4) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 1 6 := fun t => c5771 h t _x4 _x12 _x29 _x23 _x38
  have h1 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h0)
  have h2 : ¬ p true 0 3 := fun t => c5642 h t _x12 _x29 _x23 _x38
  have h3 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h2)
  have h4 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h5 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h6 : ¬ p false 3 6 := fun t => c246 h _x4 h3 t h1 h4 h5
  have h7 : p true 3 6 := Classical.byContradiction (fun t => c18 h h6 t)
  have h8 : ¬ p false 4 6 := fun t => c236 h _x4 h3 _x12 h4 h1 t
  have h9 : p true 4 6 := Classical.byContradiction (fun t => c20 h h8 t)
  have h10 : ¬ p false 3 4 := fun t => c5744 h t _x12 _x29 _x23 _x38
  have h11 : p true 3 4 := Classical.byContradiction (fun t => c16 h h10 t)
  have h12 : p true 1 4 := Classical.byContradiction (fun t => c5707 h t _x12 _x29 _x23 _x38)
  have h13 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h14 : ¬ p false 4 5 := fun t => c5772 h t _x35 _x34 _x4 _x12 _x29 _x23 _x38
  have h15 : p true 4 5 := Classical.byContradiction (fun t => c19 h h14 t)
  have h16 : ¬ p true 5 6 := fun t => c2332 h h11 _x38 t h9 h15 h7
  have h17 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h16)
  have h18 : ¬ p false 0 5 := fun t => c356 h t h3 _x12 h4 h1 h17
  have h19 : ¬ p false 0 1 := fun t => c306 h h3 t h1 h17 h13 _x12
  have h20 : p true 0 5 := Classical.byContradiction (fun t => c5 h h18 t)
  have h21 : p true 0 1 := Classical.byContradiction (fun t => c1 h h19 t)
  exact c523 h h20 h21 h12 h9 h7 _x38
theorem c5774 (_x34 : ¬ p true 2 4) (_x4 : p false 0 4) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h1 : ¬ p true 0 3 := fun t => c5642 h t _x12 _x29 _x23 _x38
  have h2 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h1)
  have h3 : ¬ p true 1 6 := fun t => c5771 h t _x4 _x12 _x29 _x23 _x38
  have h4 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h3)
  have h5 : ¬ p false 4 6 := fun t => c236 h _x4 h2 _x12 h0 h4 t
  have h6 : p true 4 6 := Classical.byContradiction (fun t => c20 h h5 t)
  have h7 : ¬ p false 3 4 := fun t => c5744 h t _x12 _x29 _x23 _x38
  have h8 : p true 3 4 := Classical.byContradiction (fun t => c16 h h7 t)
  have h9 : p true 1 4 := Classical.byContradiction (fun t => c5707 h t _x12 _x29 _x23 _x38)
  have h10 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h11 : ¬ p false 3 6 := fun t => c246 h _x4 h2 t h4 h0 h10
  have h12 : p true 3 6 := Classical.byContradiction (fun t => c18 h h11 t)
  have h13 : p true 2 5 := Classical.byContradiction (fun t => c5773 h t _x34 _x4 _x12 _x29 _x23 _x38)
  have h14 : ¬ p true 0 4 := fun t => c103 h t _x23 h13 _x38 _x29 h9
  have h15 : ¬ p true 0 1 := fun t => c53 h _x23 t h9 h8 _x38 h13
  have h16 : ¬ p true 0 6 := fun t => c647 h t _x23 h13 _x38 h8 h6
  have h17 : ¬ p true 2 6 := fun t => c813 h h9 _x29 _x38 h13 t h6
  have h18 : ¬ p true 1 2 := fun t => c769 h h9 t h13 _x38 h12 h6
  have h19 : p true 2 3 := Classical.byContradiction (fun t => c955 h h15 h1 h14 h16 h18 t _x34 h17)
  have h20 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h16)
  have h21 : ¬ p true 5 6 := fun t => c797 h h9 _x29 h19 h13 t h6
  have h22 : ¬ p true 1 5 := fun t => c849 h t h9 h6 h12 h19 h13
  have h23 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h21)
  have h24 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h22)
  exact c354 h h20 h2 _x12 h0 h24 h23
theorem c5775 (_x4 : p false 0 4) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p false 3 4 := fun t => c5744 h t _x12 _x29 _x23 _x38
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c16 h h0 t)
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c5707 h t _x12 _x29 _x23 _x38)
  have h3 : ¬ p true 0 3 := fun t => c5642 h t _x12 _x29 _x23 _x38
  have h4 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h3)
  have h5 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h6 : ¬ p true 1 6 := fun t => c5771 h t _x4 _x12 _x29 _x23 _x38
  have h7 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h6)
  have h8 : ¬ p false 4 6 := fun t => c236 h _x4 h4 _x12 h5 h7 t
  have h9 : p true 4 6 := Classical.byContradiction (fun t => c20 h h8 t)
  have h10 : p true 2 4 := Classical.byContradiction (fun t => c5774 h t _x4 _x12 _x29 _x23 _x38)
  have h11 : ¬ p true 0 5 := fun t => c91 h t _x23 h10 h2 _x29 _x38
  have h12 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h11)
  have h13 : ¬ p false 5 6 := fun t => c356 h h12 h4 _x12 h5 h7 t
  have h14 : p true 5 6 := Classical.byContradiction (fun t => c21 h h13 t)
  have h15 : ¬ p true 2 6 := fun t => c817 h h2 _x29 _x38 h14 t h10
  have h16 : ¬ p true 0 6 := fun t => c635 h t _x23 h10 h1 _x38 h14
  have h17 : ¬ p true 1 2 := fun t => c765 h _x29 t h10 h9 h14 _x38
  have h18 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h15)
  have h19 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h16)
  have h20 : ¬ p false 1 4 := fun t => c240 h _x4 h4 _x12 h18 h7 t
  have h21 : ¬ p false 1 5 := fun t => c360 h h12 h4 _x12 h18 h7 t
  have h22 : ¬ p false 3 5 := fun t => c380 h h19 h12 t _x12 h5 h7
  have h23 : p true 1 5 := Classical.byContradiction (fun t => c10 h h21 t)
  have h24 : ¬ p true 0 1 := fun t => c65 h _x23 t h23 _x38 h1 h10
  have h25 : ¬ p true 2 3 := fun t => c793 h h23 _x29 t h10 h9 h14
  have h26 : p true 2 5 := Classical.byContradiction (fun t => c949 h h24 h3 h11 h16 h17 h25 t h15)
  have h27 : ¬ p true 3 6 := fun t => c823 h h23 _x29 t h9 h10 h26
  have h28 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h27)
  have h29 : ¬ p false 2 4 := fun t => c246 h _x4 h4 h28 h7 h5 t
  have h30 : ¬ p false 2 5 := fun t => c366 h h12 h4 h28 h7 h5 t
  exact c1762 h h20 h29 h0 h8 h21 h30 h22 h13
theorem c5776 (_x18 : p false 3 6) (_x34 : p true 2 4) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c5707 h t _x12 _x29 _x23 _x38)
  have h1 : ¬ p true 0 5 := fun t => c91 h t _x23 _x34 h0 _x29 _x38
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h3 : ¬ p false 0 4 := fun t => c5775 h t _x12 _x29 _x23 _x38
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c4 h h3 t)
  have h5 : ¬ p true 2 5 := fun t => c103 h h4 _x23 t _x38 _x29 h0
  have h6 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h5)
  have h7 : ¬ p false 3 4 := fun t => c5744 h t _x12 _x29 _x23 _x38
  have h8 : p true 3 4 := Classical.byContradiction (fun t => c16 h h7 t)
  have h9 : ¬ p true 0 3 := fun t => c5642 h t _x12 _x29 _x23 _x38
  have h10 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h9)
  have h11 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h12 : ¬ p false 1 6 := fun t => c366 h h2 h10 _x18 t h11 h6
  have h13 : p true 1 6 := Classical.byContradiction (fun t => c11 h h12 t)
  have h14 : ¬ p true 2 6 := fun t => c219 h h4 _x23 t h13 _x29 h8
  have h15 : ¬ p true 0 6 := fun t => c215 h t _x23 _x34 h8 _x29 h13
  have h16 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h14)
  have h17 : ¬ p false 1 5 := fun t => c368 h h2 h10 _x18 h16 h11 t
  have h18 : p true 1 5 := Classical.byContradiction (fun t => c10 h h17 t)
  have h19 : ¬ p true 0 1 := fun t => c65 h _x23 t h18 _x38 h8 _x34
  have h20 : ¬ p true 1 2 := fun t => c79 h h4 _x23 t h18 _x38 h8
  have h21 : ¬ p true 2 3 := fun t => c89 h h4 _x23 t _x38 h18 h0
  exact c949 h h19 h9 h1 h15 h20 h21 h5 h14
theorem c5777 (_x32 : p true 1 6) (_x22 : ¬ p true 0 1) (_x36 : ¬ p true 2 6) (_x27 : ¬ p true 0 6) (_x39 : p true 3 6) (_x26 : ¬ p true 0 5) (_x35 : ¬ p true 2 5) (_x25 : p true 0 4) (_x37 : p true 3 4) (_x30 : p true 1 4) (_x24 : ¬ p true 0 3) (_x23 : p true 0 2) : False := by
  have h0 : ¬ p true 2 3 := fun t => c209 h _x25 _x23 t _x39 _x32 _x30
  have h1 : ¬ p true 1 2 := fun t => c199 h _x25 _x23 t _x32 _x39 _x37
  exact c949 h _x22 _x24 _x26 _x27 h1 h0 _x35 _x36
theorem c5778 (_x22 : ¬ p true 0 1) (_x34 : p true 2 4) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c5707 h t _x12 _x29 _x23 _x38)
  have h1 : ¬ p false 3 6 := fun t => c5776 h t _x34 _x12 _x29 _x23 _x38
  have h2 : p true 3 6 := Classical.byContradiction (fun t => c18 h h1 t)
  have h3 : ¬ p true 0 6 := fun t => c211 h t _x23 _x34 h0 _x29 h2
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h3)
  have h5 : ¬ p false 0 4 := fun t => c5775 h t _x12 _x29 _x23 _x38
  have h6 : p true 0 4 := Classical.byContradiction (fun t => c4 h h5 t)
  have h7 : ¬ p true 2 6 := fun t => c223 h h6 _x23 t h2 _x29 h0
  have h8 : ¬ p true 0 5 := fun t => c91 h t _x23 _x34 h0 _x29 _x38
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h8)
  have h10 : ¬ p true 2 5 := fun t => c103 h h6 _x23 t _x38 _x29 h0
  have h11 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h10)
  have h12 : ¬ p false 3 4 := fun t => c5744 h t _x12 _x29 _x23 _x38
  have h13 : p true 3 4 := Classical.byContradiction (fun t => c16 h h12 t)
  have h14 : ¬ p true 0 3 := fun t => c5642 h t _x12 _x29 _x23 _x38
  have h15 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h14)
  have h16 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h17 : ¬ p true 1 6 := fun t => c5777 h t _x22 h7 h3 h2 h8 h10 h6 h13 h0 h14 _x23
  have h18 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h17)
  have h19 : ¬ p false 5 6 := fun t => c356 h h9 h15 _x12 h16 h18 t
  have h20 : ¬ p false 1 5 := fun t => c358 h h4 h15 _x12 h11 t h18
  have h21 : p true 5 6 := Classical.byContradiction (fun t => c21 h h19 t)
  have h22 : p true 1 5 := Classical.byContradiction (fun t => c10 h h20 t)
  have h23 : ¬ p true 1 2 := fun t => c5067 h h2 h3 h21 t h8 h0 _x29 _x12 _x38 _x34
  have h24 : ¬ p true 2 3 := fun t => c829 h h22 h0 _x34 t h2 h21
  exact c949 h _x22 h14 h8 h3 h23 h24 h10 h7
theorem c5779 (_x34 : p true 2 4) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c5707 h t _x12 _x29 _x23 _x38)
  have h1 : ¬ p false 0 4 := fun t => c5775 h t _x12 _x29 _x23 _x38
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c4 h h1 t)
  have h3 : ¬ p true 2 5 := fun t => c103 h h2 _x23 t _x38 _x29 h0
  have h4 : ¬ p false 3 4 := fun t => c5744 h t _x12 _x29 _x23 _x38
  have h5 : p true 3 4 := Classical.byContradiction (fun t => c16 h h4 t)
  have h6 : ¬ p true 0 5 := fun t => c91 h t _x23 _x34 h0 _x29 _x38
  have h7 : ¬ p false 3 6 := fun t => c5776 h t _x34 _x12 _x29 _x23 _x38
  have h8 : p true 3 6 := Classical.byContradiction (fun t => c18 h h7 t)
  have h9 : ¬ p true 0 6 := fun t => c211 h t _x23 _x34 h0 _x29 h8
  have h10 : ¬ p true 2 6 := fun t => c223 h h2 _x23 t h8 _x29 h0
  have h11 : p true 0 1 := Classical.byContradiction (fun t => c5778 h t _x34 _x12 _x29 _x23 _x38)
  have h12 : ¬ p true 4 5 := fun t => c45 h _x23 h11 _x29 _x38 t _x34
  have h13 : ¬ p true 1 5 := fun t => c65 h _x23 h11 t _x38 h5 _x34
  have h14 : ¬ p true 1 6 := fun t => c185 h _x23 h11 t h8 h5 _x34
  have h15 : ¬ p true 4 6 := fun t => c165 h _x23 h11 _x29 h8 t _x34
  exact c1905 h h6 h13 h3 h12 h9 h14 h10 h15
theorem c5780 (_x11 : p false 1 6) (_x5 : p false 0 5) (_x6 : p false 0 6) (_x22 : p true 0 1) (_x39 : p true 3 6) (_x13 : p false 2 4) (_x25 : p true 0 4) (_x3 : p false 0 3) (_x7 : p false 1 2) (_x12 : p false 2 3) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 5 6 := fun t => c356 h _x5 _x3 _x12 _x7 _x11 t
  have h1 : ¬ p false 4 5 := fun t => c500 h _x6 _x5 t _x13 _x7 _x11
  have h2 : p true 5 6 := Classical.byContradiction (fun t => c21 h h0 t)
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c19 h h1 t)
  exact c513 h _x25 _x22 _x29 _x39 h2 h3
theorem c5781 (_x32 : p true 1 6) (_x6 : p false 0 6) (_x22 : p true 0 1) (_x39 : p true 3 6) (_x13 : p false 2 4) (_x25 : p true 0 4) (_x37 : p true 3 4) (_x3 : p false 0 3) (_x12 : p false 2 3) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 5 6 := fun t => c547 h _x25 _x22 _x32 t _x38 _x37
  have h1 : ¬ p true 4 5 := fun t => c541 h _x25 _x22 _x32 _x39 _x38 t
  have h2 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h0)
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h1)
  exact c670 h _x6 _x3 _x12 _x13 h3 h2
theorem c5782 (_x6 : p false 0 6) (_x22 : p true 0 1) (_x39 : p true 3 6) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 2 4 := fun t => c5779 h t _x12 _x29 _x23 _x38
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h0)
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c5707 h t _x12 _x29 _x23 _x38)
  have h3 : ¬ p false 0 4 := fun t => c5775 h t _x12 _x29 _x23 _x38
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c4 h h3 t)
  have h5 : ¬ p true 2 5 := fun t => c103 h h4 _x23 t _x38 _x29 h2
  have h6 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h5)
  have h7 : ¬ p false 3 4 := fun t => c5744 h t _x12 _x29 _x23 _x38
  have h8 : p true 3 4 := Classical.byContradiction (fun t => c16 h h7 t)
  have h9 : ¬ p true 0 3 := fun t => c5642 h t _x12 _x29 _x23 _x38
  have h10 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h9)
  have h11 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h12 : ¬ p true 1 6 := fun t => c5781 h t _x6 _x22 _x39 h1 h4 h8 h10 _x12 _x38
  have h13 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h12)
  have h14 : ¬ p false 1 5 := fun t => c358 h _x6 h10 _x12 h6 t h13
  have h15 : ¬ p false 0 5 := fun t => c5780 h h13 t _x6 _x22 _x39 h1 h4 h10 h11 _x12 _x29
  have h16 : p true 1 5 := Classical.byContradiction (fun t => c10 h h14 t)
  have h17 : p true 0 5 := Classical.byContradiction (fun t => c5 h h15 t)
  have h18 : ¬ p true 1 2 := fun t => c79 h h4 _x23 t h16 _x38 h8
  have h19 : ¬ p true 2 3 := fun t => c89 h h4 _x23 t _x38 h16 h2
  have h20 : ¬ p true 4 6 := fun t => c529 h h4 _x22 h16 _x38 _x39 t
  exact c5597 h _x39 h17 h19 h2 h18 h5 h4 h0 h16 h20 h8 _x22 _x38
theorem c5783 (_x22 : p true 0 1) (_x39 : p true 3 6) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p false 0 4 := fun t => c5775 h t _x12 _x29 _x23 _x38
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c4 h h0 t)
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c5707 h t _x12 _x29 _x23 _x38)
  have h3 : ¬ p true 2 6 := fun t => c223 h h1 _x23 t _x39 _x29 h2
  have h4 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h3)
  have h5 : ¬ p true 2 4 := fun t => c5779 h t _x12 _x29 _x23 _x38
  have h6 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h5)
  have h7 : ¬ p false 3 4 := fun t => c5744 h t _x12 _x29 _x23 _x38
  have h8 : p true 3 4 := Classical.byContradiction (fun t => c16 h h7 t)
  have h9 : ¬ p true 0 3 := fun t => c5642 h t _x12 _x29 _x23 _x38
  have h10 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h9)
  have h11 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h12 : ¬ p false 0 6 := fun t => c5782 h t _x22 _x39 _x12 _x29 _x23 _x38
  have h13 : p true 0 6 := Classical.byContradiction (fun t => c6 h h12 t)
  have h14 : ¬ p true 4 5 := fun t => c519 h h13 _x22 h2 t _x38 _x39
  have h15 : ¬ p true 1 5 := fun t => c591 h h13 h1 h2 t _x38 _x39
  have h16 : ¬ p true 5 6 := fun t => c587 h h13 h1 h2 _x29 _x38 t
  have h17 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h14)
  have h18 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h15)
  have h19 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h16)
  have h20 : ¬ p true 1 6 := fun t => c5580 h h2 h16 h14 h5 t h13 h1 _x39 h8 h3 _x23 _x38
  have h21 : ¬ p false 0 1 := fun t => c66 h h10 t h18 h17 h6 _x12
  have h22 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h20)
  have h23 : ¬ p false 0 5 := fun t => c360 h t h10 _x12 h4 h22 h18
  have h24 : ¬ p false 3 6 := fun t => c858 h h22 h18 h17 h6 _x12 t
  have h25 : ¬ p false 1 3 := fun t => c790 h h22 t _x12 h6 h17 h19
  have h26 : ¬ p true 4 6 := fun t => c5572 h h23 h19 h22 h6 h18 h12 t h7 h17 h4 h11 _x12 _x29 _x38
  have h27 : p false 3 5 := Classical.byContradiction (fun t => c968 h h21 h0 h23 h12 h25 h7 t h24)
  have h28 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h26)
  exact c746 h h22 h11 _x12 h27 h17 h28
theorem c5784 (_x27 : p true 0 6) (_x1 : p false 0 1) (_x15 : p false 2 6) (_x39 : p true 3 6) (_x25 : p true 0 4) (_x30 : p true 1 4) (_x3 : p false 0 3) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 1 5 := fun t => c591 h _x27 _x25 _x30 t _x38 _x39
  have h1 : ¬ p true 5 6 := fun t => c587 h _x27 _x25 _x30 _x29 _x38 t
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h0)
  have h3 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h1)
  exact c294 h _x3 _x1 h2 h3 _x15 _x12
theorem c5785 (_x10 : p false 1 5) (_x6 : p false 0 6) (_x1 : p false 0 1) (_x15 : p false 2 6) (_x39 : p true 3 6) (_x13 : p false 2 4) (_x14 : p false 2 5) (_x37 : p true 3 4) (_x3 : p false 0 3) (_x12 : p false 2 3) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p false 4 5 := fun t => c66 h _x3 _x1 _x10 t _x13 _x12
  have h1 : ¬ p false 5 6 := fun t => c294 h _x3 _x1 _x10 t _x15 _x12
  have h2 : ¬ p false 4 6 := fun t => c406 h _x6 _x1 _x10 _x14 _x13 t
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c19 h h0 t)
  have h4 : p true 5 6 := Classical.byContradiction (fun t => c21 h h1 t)
  have h5 : p true 4 6 := Classical.byContradiction (fun t => c20 h h2 t)
  exact c2332 h _x37 _x38 h4 h5 h3 _x39
theorem c5786 (_x39 : p true 3 6) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 2 4 := fun t => c5779 h t _x12 _x29 _x23 _x38
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h0)
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c5707 h t _x12 _x29 _x23 _x38)
  have h3 : ¬ p false 0 4 := fun t => c5775 h t _x12 _x29 _x23 _x38
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c4 h h3 t)
  have h5 : ¬ p true 2 5 := fun t => c103 h h4 _x23 t _x38 _x29 h2
  have h6 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h5)
  have h7 : ¬ p false 3 4 := fun t => c5744 h t _x12 _x29 _x23 _x38
  have h8 : p true 3 4 := Classical.byContradiction (fun t => c16 h h7 t)
  have h9 : ¬ p true 0 3 := fun t => c5642 h t _x12 _x29 _x23 _x38
  have h10 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h9)
  have h11 : ¬ p true 2 6 := fun t => c223 h h4 _x23 t _x39 _x29 h2
  have h12 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h11)
  have h13 : ¬ p true 0 1 := fun t => c5783 h t _x39 _x12 _x29 _x23 _x38
  have h14 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h13)
  have h15 : ¬ p true 0 6 := fun t => c5784 h t h14 h12 _x39 h4 h2 h10 _x12 _x29 _x38
  have h16 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h15)
  have h17 : ¬ p false 1 5 := fun t => c5785 h t h16 h14 h12 _x39 h1 h6 h8 h10 _x12 _x38
  have h18 : p true 1 5 := Classical.byContradiction (fun t => c10 h h17 t)
  have h19 : ¬ p true 1 2 := fun t => c79 h h4 _x23 t h18 _x38 h8
  have h20 : ¬ p true 5 6 := fun t => c2286 h h13 h5 h9 _x29 h19 h0 h15 h2 h11 _x39 t
  have h21 : p true 0 5 := Classical.byContradiction (fun t => c948 h h13 h9 t h15 h19 h0 h5 h11)
  have h22 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h20)
  have h23 : ¬ p true 1 6 := fun t => c593 h h21 h4 h2 t _x39 _x38
  have h24 : ¬ p false 1 6 := fun t => c306 h h10 h14 t h22 h6 _x12
  exact c11 h h24 h23
theorem c5787 (_x22 : ¬ p true 0 1) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 3 6 := fun t => c5786 h t _x12 _x29 _x23 _x38
  have h1 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h0)
  have h2 : ¬ p true 2 4 := fun t => c5779 h t _x12 _x29 _x23 _x38
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h2)
  have h4 : p true 1 4 := Classical.byContradiction (fun t => c5707 h t _x12 _x29 _x23 _x38)
  have h5 : ¬ p false 0 4 := fun t => c5775 h t _x12 _x29 _x23 _x38
  have h6 : p true 0 4 := Classical.byContradiction (fun t => c4 h h5 t)
  have h7 : ¬ p true 2 5 := fun t => c103 h h6 _x23 t _x38 _x29 h4
  have h8 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h7)
  have h9 : ¬ p false 3 4 := fun t => c5744 h t _x12 _x29 _x23 _x38
  have h10 : p true 3 4 := Classical.byContradiction (fun t => c16 h h9 t)
  have h11 : ¬ p true 0 3 := fun t => c5642 h t _x12 _x29 _x23 _x38
  have h12 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h11)
  have h13 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h14 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h15 : ¬ p false 4 6 := fun t => c148 h h12 h14 h13 h3 t h1
  have h16 : ¬ p false 5 6 := fun t => c268 h h12 h14 h13 h8 t h1
  have h17 : p true 4 6 := Classical.byContradiction (fun t => c20 h h15 t)
  have h18 : p true 5 6 := Classical.byContradiction (fun t => c21 h h16 t)
  have h19 : ¬ p true 0 6 := fun t => c587 h t h6 h4 _x29 _x38 h18
  have h20 : ¬ p true 2 3 := fun t => c629 h h6 _x23 t _x38 h18 h17
  have h21 : ¬ p true 2 6 := fun t => c667 h h6 _x23 t h18 _x38 h10
  have h22 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h19)
  have h23 : p true 0 5 := Classical.byContradiction (fun t => c947 h _x22 h11 t h19 h20 h2 h7 h21)
  have h24 : ¬ p false 1 4 := fun t => c166 h h22 h14 t h3 _x12 h1
  have h25 : ¬ p false 3 5 := fun t => c266 h h22 h14 h13 h8 t h1
  have h26 : ¬ p false 1 5 := fun t => c286 h h22 h14 t h8 _x12 h1
  have h27 : ¬ p true 1 6 := fun t => c607 h h23 h6 h17 t _x29 _x38
  have h28 : p false 0 5 := Classical.byContradiction (fun t => c1774 h h5 h24 h9 h15 t h26 h25 h16)
  have h29 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h27)
  exact c366 h h28 h12 h1 h29 h13 h8
theorem c5788 (_x42 : p true 5 6) (_x33 : ¬ p true 2 3) (_x28 : ¬ p true 1 2) (_x27 : ¬ p true 0 6) (_x22 : p true 0 1) (_x39 : ¬ p true 3 6) (_x34 : ¬ p true 2 4) (_x35 : ¬ p true 2 5) (_x25 : p true 0 4) (_x37 : p true 3 4) (_x29 : p true 1 3) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 1 6 := fun t => c547 h _x25 _x22 t _x42 _x38 _x37
  have h1 : ¬ p true 4 6 := fun t => c509 h _x25 _x22 _x29 _x38 _x42 t
  exact c1591 h _x28 _x33 _x34 _x35 _x27 h0 _x39 h1
theorem c5789 (_x10 : ¬ p false 1 5) (_x27 : ¬ p true 0 6) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c5787 h t _x12 _x29 _x23 _x38)
  have h2 : ¬ p true 3 6 := fun t => c5786 h t _x12 _x29 _x23 _x38
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h2)
  have h4 : ¬ p true 2 4 := fun t => c5779 h t _x12 _x29 _x23 _x38
  have h5 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h4)
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c5707 h t _x12 _x29 _x23 _x38)
  have h7 : ¬ p false 0 4 := fun t => c5775 h t _x12 _x29 _x23 _x38
  have h8 : p true 0 4 := Classical.byContradiction (fun t => c4 h h7 t)
  have h9 : ¬ p true 2 5 := fun t => c103 h h8 _x23 t _x38 _x29 h6
  have h10 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h9)
  have h11 : ¬ p false 3 4 := fun t => c5744 h t _x12 _x29 _x23 _x38
  have h12 : p true 3 4 := Classical.byContradiction (fun t => c16 h h11 t)
  have h13 : ¬ p true 0 3 := fun t => c5642 h t _x12 _x29 _x23 _x38
  have h14 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h13)
  have h15 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h16 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h17 : ¬ p true 1 2 := fun t => c79 h h8 _x23 t h16 _x38 h12
  have h18 : ¬ p true 2 3 := fun t => c89 h h8 _x23 t _x38 h16 h6
  have h19 : ¬ p true 5 6 := fun t => c5788 h t h18 h17 _x27 h1 h2 h4 h9 h8 h12 _x29 _x38
  have h20 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h19)
  have h21 : p true 4 6 := Classical.byContradiction (fun t => c1588 h h17 h18 h4 h9 _x27 h2 t h19)
  have h22 : p true 1 6 := Classical.byContradiction (fun t => c1590 h h17 h18 h4 h9 _x27 t h2 h19)
  have h23 : ¬ p false 4 5 := fun t => c670 h h0 h14 _x12 h5 t h20
  have h24 : ¬ p false 1 3 := fun t => c346 h h0 h14 t h15 h10 h20
  have h25 : ¬ p false 0 1 := fun t => c268 h h14 t h15 h10 h20 h3
  have h26 : ¬ p true 0 5 := fun t => c607 h t h8 h21 h22 _x29 _x38
  have h27 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h26)
  have h28 : ¬ p false 1 6 := fun t => c366 h h27 h14 h3 t h15 h10
  have h29 : ¬ p false 4 6 := fun t => c672 h h27 h14 _x12 h5 t h20
  exact c1268 h h25 h24 _x10 h28 h7 h11 h23 h29
theorem c5790 (_x27 : ¬ p true 0 6) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c5787 h t _x12 _x29 _x23 _x38)
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c5707 h t _x12 _x29 _x23 _x38)
  have h2 : ¬ p false 0 4 := fun t => c5775 h t _x12 _x29 _x23 _x38
  have h3 : p true 0 4 := Classical.byContradiction (fun t => c4 h h2 t)
  have h4 : ¬ p true 2 5 := fun t => c103 h h3 _x23 t _x38 _x29 h1
  have h5 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h4)
  have h6 : ¬ p false 3 4 := fun t => c5744 h t _x12 _x29 _x23 _x38
  have h7 : p true 3 4 := Classical.byContradiction (fun t => c16 h h6 t)
  have h8 : ¬ p true 0 3 := fun t => c5642 h t _x12 _x29 _x23 _x38
  have h9 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h8)
  have h10 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h11 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h12 : p false 1 5 := Classical.byContradiction (fun t => c5789 h t _x27 _x12 _x29 _x23 _x38)
  have h13 : ¬ p false 1 6 := fun t => c358 h h11 h9 _x12 h5 h12 t
  have h14 : ¬ p false 5 6 := fun t => c354 h h11 h9 _x12 h10 h12 t
  have h15 : p true 1 6 := Classical.byContradiction (fun t => c11 h h13 t)
  have h16 : p true 5 6 := Classical.byContradiction (fun t => c21 h h14 t)
  exact c547 h h3 h0 h15 h16 _x38 h7
theorem c5791 (_x32 : p true 1 6) (_x12 : p false 2 3) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c5790 h t _x12 _x29 _x23 _x38)
  have h1 : ¬ p true 3 6 := fun t => c5786 h t _x12 _x29 _x23 _x38
  have h2 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h1)
  have h3 : ¬ p true 2 4 := fun t => c5779 h t _x12 _x29 _x23 _x38
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h3)
  have h5 : ¬ p false 0 4 := fun t => c5775 h t _x12 _x29 _x23 _x38
  have h6 : p true 0 4 := Classical.byContradiction (fun t => c4 h h5 t)
  have h7 : ¬ p false 3 4 := fun t => c5744 h t _x12 _x29 _x23 _x38
  have h8 : p true 3 4 := Classical.byContradiction (fun t => c16 h h7 t)
  have h9 : p true 1 4 := Classical.byContradiction (fun t => c5707 h t _x12 _x29 _x23 _x38)
  have h10 : ¬ p true 0 3 := fun t => c5642 h t _x12 _x29 _x23 _x38
  have h11 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h10)
  have h12 : ¬ p true 2 6 := fun t => c219 h h6 _x23 t _x32 _x29 h8
  have h13 : ¬ p true 0 5 := fun t => c617 h h0 t _x38 h8 h9 _x32
  have h14 : ¬ p true 4 5 := fun t => c605 h h0 h6 t _x38 _x29 _x32
  have h15 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h12)
  have h16 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h13)
  have h17 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h14)
  exact c698 h h16 h11 h2 h15 h4 h17
end A5.SevenCert
