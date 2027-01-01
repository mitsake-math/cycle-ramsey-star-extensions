import A5Seven045
namespace A5.SevenCert
variable {p : Coloring} (h : Bad p)
include h
theorem c10138 (_x12 : ¬ p false 2 3) (_x18 : ¬ p false 3 6) (_x4 : p false 0 4) (_x9 : p false 1 4) (_x11 : p false 1 6) (_x14 : ¬ p false 2 5) (_x15 : p false 2 6) (_x16 : ¬ p false 3 4) (_x1 : p false 0 1) (_x6 : p false 0 6) (_x13 : p false 2 4) (_x2 : p false 0 2) (_x20 : p false 4 6) : False := by
  have h0 : ¬ p false 0 3 := fun t => c4881 h _x4 t _x1 _x2
  have h1 : ¬ p false 5 6 := fun t => c10137 h t _x12 _x18 h0 _x9 _x14 _x15 _x16 _x1 _x13 _x2 _x20
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c6363 h h1 t _x18 _x16 _x1 _x15 _x20 h0 _x14 _x12 _x2)
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c8208 h _x16 h1 _x12 _x11 _x6 _x9 h0 t _x15 _x18 _x13 _x4)
  exact c458 h h2 _x2 _x15 _x11 _x9 h3
theorem c10139 (_x21 : p false 5 6) (_x8 : ¬ p false 1 3) (_x18 : ¬ p false 3 6) (_x3 : ¬ p false 0 3) (_x9 : p false 1 4) (_x14 : ¬ p false 2 5) (_x15 : p false 2 6) (_x16 : ¬ p false 3 4) (_x1 : p false 0 1) (_x13 : p false 2 4) (_x2 : p false 0 2) (_x20 : p false 4 6) : False := by
  have h0 : ¬ p false 1 5 := fun t => c416 h _x2 _x1 t _x21 _x20 _x13
  have h1 : ¬ p false 4 5 := fun t => c400 h _x2 _x1 _x9 t _x21 _x15
  have h2 : ¬ p false 0 5 := fun t => c396 h t _x1 _x9 _x13 _x15 _x21
  exact c1676 h _x3 _x8 _x16 _x18 h2 h0 _x14 h1
theorem c10140 (_x10 : p false 1 5) (_x21 : ¬ p false 5 6) (_x8 : ¬ p false 1 3) (_x18 : ¬ p false 3 6) (_x3 : ¬ p false 0 3) (_x9 : p false 1 4) (_x11 : p false 1 6) (_x14 : ¬ p false 2 5) (_x16 : ¬ p false 3 4) (_x6 : p false 0 6) (_x13 : p false 2 4) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c10112 h t _x26 _x29)
  have h2 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h2)
  have h4 : ¬ p false 4 5 := fun t => c8873 h h0 _x13 _x9 _x6 h1 _x10 t _x26 _x29
  have h5 : ¬ p false 0 5 := fun t => c448 h t h1 _x13 h3 _x11 _x10
  exact c1673 h _x3 _x8 _x16 _x18 h5 _x14 h4 _x21
theorem c10141 (_x14 : ¬ p false 2 5) (_x16 : ¬ p false 3 4) (_x42 : p true 5 6) (_x1 : p false 0 1) (_x28 : p true 1 2) (_x6 : p false 0 6) (_x13 : p false 2 4) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h2 : ¬ p true 2 6 := fun t => c789 h _x29 _x28 t _x42 h0 h1
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h2)
  have h4 : p false 0 2 := Classical.byContradiction (fun t => c10112 h t _x26 _x29)
  have h5 : p true 3 6 := Classical.byContradiction (fun t => c10020 h t _x26 _x29)
  have h6 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h6)
  have h8 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h9 : ¬ p true 1 6 := fun t => c771 h t _x28 h8 h0 h1 h5
  have h10 : ¬ p true 1 4 := fun t => c775 h t _x28 h8 _x42 h5 h1
  have h11 : ¬ p true 0 4 := fun t => c139 h _x26 t h1 _x29 _x28 h8
  have h12 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h9)
  have h13 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h10)
  have h14 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h11)
  have h15 : ¬ p false 0 3 := fun t => c4881 h h14 t _x1 h4
  have h16 : ¬ p false 3 6 := fun t => c9739 h h3 h14 _x14 _x1 _x13 h13 _x28 h15 h4 _x6 t h7 _x26
  have h17 : p false 2 3 := Classical.byContradiction (fun t => c10138 h t h16 h14 h13 h12 _x14 h3 _x16 _x1 _x6 _x13 h4 h7)
  have h18 : ¬ p false 1 3 := fun t => c154 h _x6 _x1 t h17 _x13 h7
  have h19 : ¬ p false 5 6 := fun t => c10139 h t h18 h16 h15 h13 _x14 h3 _x16 _x1 _x13 h4 h7
  have h20 : ¬ p false 1 5 := fun t => c10140 h t h19 h18 h16 h15 h13 h12 _x14 _x16 _x6 _x13 _x26 _x29
  have h21 : p false 0 5 := Classical.byContradiction (fun t => c1675 h h15 h18 _x16 h16 t h20 _x14 h19)
  have h22 : p false 4 5 := Classical.byContradiction (fun t => c1672 h h15 h18 _x16 h16 h20 _x14 t h19)
  exact c458 h h21 h4 h3 h12 h13 h22
theorem c10142 (_x12 : ¬ p false 2 3) (_x14 : p false 2 5) (_x15 : p false 2 6) (_x16 : ¬ p false 3 4) (_x42 : p true 5 6) (_x1 : p false 0 1) (_x28 : p true 1 2) (_x6 : p false 0 6) (_x13 : p false 2 4) (_x2 : p false 0 2) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x20 : p false 4 6) (_x26 : p true 0 5) : False := by
  have h0 : ¬ p false 1 5 := fun t => c406 h _x6 _x1 t _x14 _x13 _x20
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h h0 t)
  have h2 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h4 : ¬ p true 1 4 := fun t => c753 h t _x28 h3 _x39 _x42 _x40
  have h5 : ¬ p true 1 6 := fun t => c743 h t _x28 h3 h2 _x40 _x42
  have h6 : ¬ p true 0 4 := fun t => c141 h _x26 t h2 h3 _x28 h1
  have h7 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h4)
  have h8 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h5)
  have h9 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h6)
  have h10 : ¬ p false 5 6 := fun t => c404 h _x2 _x1 h7 _x20 t _x14
  have h11 : ¬ p false 0 5 := fun t => c402 h t _x1 h7 _x20 _x15 _x14
  have h12 : ¬ p false 4 5 := fun t => c398 h _x6 _x1 h7 t _x14 _x15
  have h13 : ¬ p false 0 3 := fun t => c4881 h h9 t _x1 _x2
  have h14 : p false 1 3 := Classical.byContradiction (fun t => c1684 h h13 t _x12 _x16 h11 h0 h12 h10)
  have h15 : p false 3 6 := Classical.byContradiction (fun t => c8208 h _x16 h10 _x12 h8 _x6 h7 h13 h12 _x15 t _x13 h9)
  exact c164 h _x2 _x1 h14 h15 _x20 _x13
theorem c10143 (_x21 : p false 5 6) (_x12 : p false 2 3) (_x14 : p false 2 5) (_x42 : p true 5 6) (_x1 : p false 0 1) (_x28 : p true 1 2) (_x6 : p false 0 6) (_x13 : p false 2 4) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 2 := Classical.byContradiction (fun t => c10112 h t _x26 _x29)
  have h1 : p true 3 6 := Classical.byContradiction (fun t => c10020 h t _x26 _x29)
  have h2 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h2)
  have h4 : ¬ p false 1 4 := fun t => c394 h _x6 _x1 t _x13 _x14 _x21
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c9 h h4 t)
  have h6 : p false 3 5 := Classical.byContradiction (fun t => c7932 h _x28 _x29 h4 t)
  have h7 : ¬ p true 0 4 := fun t => c589 h _x26 t h5 _x29 h1 _x42
  have h8 : ¬ p false 0 4 := fun t => c628 h t h0 _x12 h6 _x21 h3
  exact c4 h h8 h7
theorem c10144 (_x9 : p false 1 4) (_x3 : ¬ p false 0 3) (_x21 : ¬ p false 5 6) (_x8 : ¬ p false 1 3) (_x12 : p false 2 3) (_x10 : ¬ p false 1 5) (_x14 : p false 2 5) (_x15 : p false 2 6) (_x16 : ¬ p false 3 4) (_x1 : p false 0 1) (_x6 : p false 0 6) (_x2 : p false 0 2) (_x20 : p false 4 6) : False := by
  have h0 : ¬ p false 0 5 := fun t => c402 h t _x1 _x9 _x20 _x15 _x14
  have h1 : ¬ p false 4 5 := fun t => c398 h _x6 _x1 _x9 t _x14 _x15
  have h2 : ¬ p false 3 6 := fun t => c176 h _x2 _x1 _x9 _x20 t _x12
  exact c1674 h _x3 _x8 _x16 h2 h0 _x10 h1 _x21
theorem c10145 (_x3 : ¬ p false 0 3) (_x16 : ¬ p false 3 4) (_x42 : p true 5 6) (_x1 : p false 0 1) (_x28 : p true 1 2) (_x6 : p false 0 6) (_x34 : ¬ p true 2 4) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c10141 h t _x16 _x42 _x1 _x28 _x6 h0 _x26 _x29)
  have h2 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h2)
  have h4 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h5 : p true 3 6 := Classical.byContradiction (fun t => c10020 h t _x26 _x29)
  have h6 : p false 0 2 := Classical.byContradiction (fun t => c10112 h t _x26 _x29)
  have h7 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h8 : ¬ p true 2 6 := fun t => c789 h _x29 _x28 t _x42 h4 h7
  have h9 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h8)
  have h10 : p false 2 3 := Classical.byContradiction (fun t => c10142 h t h1 h9 _x16 _x42 _x1 _x28 _x6 h0 h6 h5 h4 h3 _x26)
  have h11 : ¬ p false 5 6 := fun t => c10143 h t h10 h1 _x42 _x1 _x28 _x6 h0 _x26 _x29
  have h12 : ¬ p false 1 3 := fun t => c154 h _x6 _x1 t h10 h0 h3
  have h13 : ¬ p false 1 5 := fun t => c406 h _x6 _x1 t h1 h0 h3
  have h14 : ¬ p true 0 2 := fun t => c313 h _x26 t _x28 _x29 h5 _x42
  have h15 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h16 : ¬ p false 1 4 := fun t => c10144 h t _x3 h11 h12 h10 h13 h1 h9 _x16 _x1 _x6 h6 h3
  have h17 : p true 1 4 := Classical.byContradiction (fun t => c9 h h16 t)
  have h18 : p false 3 5 := Classical.byContradiction (fun t => c7932 h _x28 _x29 h16 t)
  have h19 : ¬ p true 0 4 := fun t => c589 h _x26 t h17 _x29 h5 _x42
  have h20 : ¬ p true 2 5 := fun t => c775 h h17 _x28 t _x42 h5 h7
  have h21 : ¬ p true 1 6 := fun t => c565 h _x26 h15 h7 h17 t _x42
  have h22 : ¬ p false 0 5 := fun t => c734 h _x6 t h18 h10 h0 h3
  have h23 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h19)
  exact c7743 h h4 h11 h14 _x16 h23 h21 h2 _x42 h20 h22 _x3 _x34 _x28 h0 _x6 h17
theorem c10146 (_x7 : ¬ p false 1 2) (_x27 : ¬ p true 0 6) (_x34 : ¬ p true 2 4) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c10112 h t _x26 _x29)
  have h3 : p true 3 6 := Classical.byContradiction (fun t => c10020 h t _x26 _x29)
  have h4 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h5 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h5)
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h8 : p false 0 1 := Classical.byContradiction (fun t => c10122 h t _x7 _x27 _x34 _x26 _x29)
  have h9 : p true 5 6 := Classical.byContradiction (fun t => c10130 h t _x7 _x27 _x34 _x26 _x29)
  have h10 : ¬ p false 3 4 := fun t => c10136 h t _x7 _x27 _x34 _x26 _x29
  have h11 : p true 3 4 := Classical.byContradiction (fun t => c16 h h10 t)
  have h12 : ¬ p true 2 6 := fun t => c789 h _x29 h7 t h9 h4 h11
  have h13 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h12)
  have h14 : p false 2 5 := Classical.byContradiction (fun t => c10141 h t h10 h9 h8 h7 h0 h1 _x26 _x29)
  have h15 : p false 2 3 := Classical.byContradiction (fun t => c10142 h t h14 h13 h10 h9 h8 h7 h0 h1 h2 h3 h4 h6 _x26)
  have h16 : p false 0 3 := Classical.byContradiction (fun t => c10145 h t h10 h9 h8 h7 h0 _x34 _x26 _x29)
  have h17 : ¬ p false 3 5 := fun t => c690 h h0 h16 t h14 h1 h6
  have h18 : ¬ p false 1 4 := fun t => c174 h h16 h8 t h6 h13 h15
  exact c7932 h h7 _x29 h18 h17
theorem c10147 (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x8 : ¬ p false 1 3) (_x16 : p false 3 4) (_x21 : p false 5 6) (_x22 : p true 0 1) (_x7 : p false 1 2) (_x13 : p false 2 4) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c10112 h t _x26 _x29)
  have h2 : p true 3 6 := Classical.byContradiction (fun t => c10020 h t _x26 _x29)
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h4 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h4)
  have h6 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h7 : ¬ p true 0 4 := fun t => c37 h t _x22 _x29 h6 h0 h3
  have h8 : ¬ p true 1 6 := fun t => c303 h _x26 _x22 t h2 h6 h0
  have h9 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h7)
  have h10 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h8)
  have h11 : ¬ p false 1 5 := fun t => c436 h h9 h1 _x7 t _x21 h5
  have h12 : ¬ p false 0 3 := fun t => c200 h t h1 _x7 h10 h5 _x16
  have h13 : ¬ p false 4 5 := fun t => c440 h h9 h1 _x7 h10 _x21 t
  have h14 : ¬ p false 3 6 := fun t => c198 h h9 h1 _x7 h10 t _x16
  have h15 : ¬ p false 0 5 := fun t => c476 h t h9 _x13 _x7 h10 _x21
  exact c1681 h h12 _x8 _x12 h14 h15 h11 _x14 h13
theorem c10148 (_x28 : p true 1 2) (_x12 : p false 2 3) (_x15 : p false 2 6) (_x35 : p true 2 5) (_x17 : ¬ p false 3 5) (_x16 : p false 3 4) (_x7 : p false 1 2) (_x6 : p false 0 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 2 := Classical.byContradiction (fun t => c10112 h t _x26 _x29)
  have h1 : p true 3 6 := Classical.byContradiction (fun t => c10020 h t _x26 _x29)
  have h2 : p false 1 4 := Classical.byContradiction (fun t => c7932 h _x28 _x29 t _x17)
  have h3 : ¬ p false 0 3 := fun t => c242 h _x6 t _x16 h2 _x7 _x15
  have h4 : ¬ p false 1 6 := fun t => c206 h _x6 h0 _x12 _x16 h2 t
  have h5 : p true 0 3 := Classical.byContradiction (fun t => c3 h h3 t)
  have h6 : p true 1 6 := Classical.byContradiction (fun t => c11 h h4 t)
  exact c367 h _x26 h5 h1 h6 _x28 _x35
theorem c10149 (_x32 : p true 1 6) (_x24 : p true 0 3) (_x28 : ¬ p true 1 2) (_x23 : ¬ p true 0 2) (_x36 : ¬ p true 2 6) (_x35 : p true 2 5) (_x38 : p true 3 5) (_x22 : p true 0 1) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x41 : ¬ p true 4 6) (_x26 : p true 0 5) : False := by
  have h0 : ¬ p true 3 4 := fun t => c539 h _x26 _x22 _x32 _x39 t _x40
  have h1 : ¬ p true 0 4 := fun t => c541 h t _x22 _x32 _x39 _x38 _x40
  have h2 : ¬ p true 2 3 := fun t => c303 h _x26 _x22 _x32 _x39 t _x35
  have h3 : ¬ p true 1 4 := fun t => c579 h _x26 _x24 _x39 _x32 t _x40
  exact c1505 h _x23 _x28 h2 _x36 h1 h3 h0 _x41
theorem c10150 (_x32 : ¬ p true 1 6) (_x14 : ¬ p false 2 5) (_x16 : p false 3 4) (_x42 : ¬ p true 5 6) (_x22 : p true 0 1) (_x27 : ¬ p true 0 6) (_x34 : ¬ p true 2 4) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h1 : p false 1 2 := Classical.byContradiction (fun t => c10146 h t _x27 _x34 _x26 _x29)
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c10112 h t _x26 _x29)
  have h3 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h5 : ¬ p false 3 5 := fun t => c634 h h0 h2 h4 _x16 t h3
  have h6 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h7 : p true 3 6 := Classical.byContradiction (fun t => c10020 h t _x26 _x29)
  have h8 : ¬ p true 2 6 := fun t => c283 h _x26 _x22 _x29 h7 t h6
  have h9 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h8)
  have h10 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h11 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h10)
  have h12 : ¬ p false 1 3 := fun t => c190 h h0 h2 h1 t _x16 h11
  have h13 : p false 2 3 := Classical.byContradiction (fun t => c10147 h t _x14 h12 _x16 h3 _x22 h1 h4 _x26 _x29)
  have h14 : ¬ p true 1 2 := fun t => c10148 h t h13 h9 h6 h5 _x16 h1 h0 _x26 _x29
  have h15 : p true 3 5 := Classical.byContradiction (fun t => c17 h h5 t)
  have h16 : ¬ p true 0 2 := fun t => c5792 h h13 _x29 h15 t
  have h17 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h18 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h19 : p true 2 3 := Classical.byContradiction (fun t => c1609 h h16 h14 t _x34 _x27 _x32 h10 _x42)
  have h20 : ¬ p false 0 4 := fun t => c260 h h0 t _x16 h13 h1 h18
  have h21 : ¬ p true 0 4 := fun t => c37 h t _x22 _x29 h19 h6 h17
  exact c4 h h20 h21
theorem c10151 (_x14 : ¬ p false 2 5) (_x16 : p false 3 4) (_x42 : ¬ p true 5 6) (_x1 : ¬ p false 0 1) (_x27 : ¬ p true 0 6) (_x34 : ¬ p true 2 4) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 2 := Classical.byContradiction (fun t => c10112 h t _x26 _x29)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h2 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h4 : ¬ p false 3 5 := fun t => c634 h h1 h0 h3 _x16 t h2
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17 h h4 t)
  have h6 : p false 1 2 := Classical.byContradiction (fun t => c10146 h t _x27 _x34 _x26 _x29)
  have h7 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h8 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h7)
  have h9 : ¬ p false 1 3 := fun t => c190 h h1 h0 h6 t _x16 h8
  have h10 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h11 : p true 3 6 := Classical.byContradiction (fun t => c10020 h t _x26 _x29)
  have h12 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h13 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h14 : ¬ p true 2 6 := fun t => c283 h _x26 h10 _x29 h11 t h13
  have h15 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h14)
  have h16 : p false 2 3 := Classical.byContradiction (fun t => c10147 h t _x14 h9 _x16 h2 h10 h6 h3 _x26 _x29)
  have h17 : ¬ p true 0 2 := fun t => c5792 h h16 _x29 h5 t
  have h18 : ¬ p false 4 5 := fun t => c622 h h1 h0 h16 _x16 t h2
  have h19 : ¬ p false 0 5 := fun t => c624 h t h0 h16 _x16 h8 h2
  have h20 : ¬ p true 1 2 := fun t => c10148 h t h16 h15 h13 h4 _x16 h6 h1 _x26 _x29
  have h21 : p true 1 6 := Classical.byContradiction (fun t => c10150 h t _x14 _x16 _x42 h10 _x27 _x34 _x26 _x29)
  have h22 : ¬ p true 0 4 := fun t => c541 h t h10 h21 h11 h5 h12
  have h23 : ¬ p true 0 3 := fun t => c10149 h h21 t h20 h17 h14 h13 h5 h10 h11 h12 h7 _x26
  have h24 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h22)
  have h25 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h23)
  have h26 : p false 1 4 := Classical.byContradiction (fun t => c7807 h _x16 h19 h16 _x1 h18 _x14 h24 h15 _x29 t h4)
  exact c242 h h1 h25 _x16 h26 h6 h15
theorem c10152 (_x28 : p true 1 2) (_x33 : p true 2 3) (_x14 : p false 2 5) (_x17 : ¬ p false 3 5) (_x21 : p false 5 6) (_x22 : p true 0 1) (_x7 : p false 1 2) (_x6 : p false 0 6) (_x40 : p true 4 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c7932 h _x28 _x29 t _x17)
  have h2 : ¬ p true 0 4 := fun t => c25 h t _x22 _x28 _x33 h0 _x40
  have h3 : ¬ p false 0 4 := fun t => c466 h _x6 t h1 _x7 _x14 _x21
  exact c4 h h3 h2
theorem c10153 (_x9 : p false 1 4) (_x28 : ¬ p true 1 2) (_x33 : p true 2 3) (_x14 : p false 2 5) (_x38 : p true 3 5) (_x42 : ¬ p true 5 6) (_x22 : p true 0 1) (_x27 : ¬ p true 0 6) (_x34 : ¬ p true 2 4) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h1 : p false 1 2 := Classical.byContradiction (fun t => c10146 h t _x27 _x34 _x26 _x29)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h4 : p false 0 2 := Classical.byContradiction (fun t => c10112 h t _x26 _x29)
  have h5 : p true 3 6 := Classical.byContradiction (fun t => c10020 h t _x26 _x29)
  have h6 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h7 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h8 : ¬ p false 1 5 := fun t => c442 h h2 h4 h3 _x9 t h0
  have h9 : ¬ p false 0 4 := fun t => c466 h h2 t _x9 h1 _x14 h0
  have h10 : p true 1 5 := Classical.byContradiction (fun t => c10 h h8 t)
  have h11 : p true 0 4 := Classical.byContradiction (fun t => c4 h h9 t)
  have h12 : ¬ p true 0 2 := fun t => c85 h h11 t _x33 _x29 h10 h6
  have h13 : ¬ p true 1 6 := fun t => c541 h h11 _x22 t h5 _x38 h6
  have h14 : ¬ p true 2 5 := fun t => c37 h h11 _x22 _x29 _x33 t h6
  exact c1599 h h12 _x28 _x34 h14 _x27 h13 h7 _x42
theorem c10154 (_x33 : p true 2 3) (_x24 : p true 0 3) (_x14 : p false 2 5) (_x17 : ¬ p false 3 5) (_x42 : ¬ p true 5 6) (_x22 : p true 0 1) (_x27 : ¬ p true 0 6) (_x34 : ¬ p true 2 4) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h2 : p false 1 2 := Classical.byContradiction (fun t => c10146 h t _x27 _x34 _x26 _x29)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h4 : p true 3 6 := Classical.byContradiction (fun t => c10020 h t _x26 _x29)
  have h5 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h6 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h7 : ¬ p true 1 2 := fun t => c10152 h t _x33 _x14 _x17 h1 _x22 h2 h3 h5 _x29
  have h8 : ¬ p false 1 4 := fun t => c10153 h t h7 _x33 _x14 h0 _x42 _x22 _x27 _x34 _x26 _x29
  have h9 : p true 1 4 := Classical.byContradiction (fun t => c9 h h8 t)
  have h10 : ¬ p true 0 2 := fun t => c83 h _x26 t _x33 _x29 h9 h5
  have h11 : ¬ p true 1 6 := fun t => c579 h _x26 _x24 h4 t h9 h5
  have h12 : ¬ p true 2 5 := fun t => c55 h _x24 _x22 h9 h5 t _x33
  exact c1599 h h10 h7 _x34 h12 _x27 h11 h6 _x42
theorem c10155 (_x16 : p false 3 4) (_x42 : ¬ p true 5 6) (_x1 : ¬ p false 0 1) (_x27 : ¬ p true 0 6) (_x34 : ¬ p true 2 4) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p false 1 2 := Classical.byContradiction (fun t => c10146 h t _x27 _x34 _x26 _x29)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h5 : p false 0 2 := Classical.byContradiction (fun t => c10112 h t _x26 _x29)
  have h6 : p true 3 6 := Classical.byContradiction (fun t => c10020 h t _x26 _x29)
  have h7 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h8 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h9 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h8)
  have h10 : ¬ p false 3 5 := fun t => c634 h h3 h5 h4 _x16 t h0
  have h11 : p true 3 5 := Classical.byContradiction (fun t => c17 h h10 t)
  have h12 : p false 2 5 := Classical.byContradiction (fun t => c10151 h t _x16 _x42 _x1 _x27 _x34 _x26 _x29)
  have h13 : ¬ p false 0 3 := fun t => c656 h t h5 h12 h0 h9 _x16
  have h14 : p true 0 3 := Classical.byContradiction (fun t => c3 h h13 t)
  have h15 : ¬ p true 2 3 := fun t => c10154 h t h14 h12 h10 _x42 h1 _x27 _x34 _x26 _x29
  have h16 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h15)
  have h17 : ¬ p true 0 2 := fun t => c5792 h h16 _x29 h11 t
  have h18 : ¬ p false 0 4 := fun t => c714 h h3 t _x16 h16 h12 h0
  have h19 : ¬ p false 1 5 := fun t => c744 h t h2 h16 _x16 h9 h0
  have h20 : p true 0 4 := Classical.byContradiction (fun t => c4 h h18 t)
  have h21 : p true 1 5 := Classical.byContradiction (fun t => c10 h h19 t)
  have h22 : ¬ p true 1 6 := fun t => c541 h h20 h1 t h6 h11 h7
  have h23 : p true 1 2 := Classical.byContradiction (fun t => c6914 h h15 h8 _x42 h17 t h14 _x27 _x29 h21 h20 _x16)
  have h24 : p true 2 5 := Classical.byContradiction (fun t => c1594 h h17 h15 _x34 t _x27 h22 h8 _x42)
  exact c109 h h20 h14 _x29 h23 h24 h7
theorem c10156 (_x3 : ¬ p false 0 3) (_x5 : ¬ p false 0 5) (_x19 : ¬ p false 4 5) (_x9 : p false 1 4) (_x4 : p false 0 4) (_x12 : ¬ p false 2 3) (_x15 : p false 2 6) (_x14 : ¬ p false 2 5) (_x16 : ¬ p false 3 4) (_x21 : p false 5 6) (_x7 : p false 1 2) (_x6 : p false 0 6) (_x2 : p false 0 2) (_x20 : p false 4 6) : False := by
  have h0 : ¬ p false 1 5 := fun t => c436 h _x4 _x2 _x7 t _x21 _x20
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8164 h _x21 _x14 t _x12 _x9 _x6 _x16 _x15 _x3 _x2 _x7 _x4)
  have h2 : p false 3 6 := Classical.byContradiction (fun t => c1671 h _x3 _x12 _x16 t _x5 h0 _x14 _x19)
  exact c192 h _x4 _x2 _x7 h1 h2 _x20
theorem c10157 (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x16 : ¬ p false 3 4) (_x21 : p false 5 6) (_x22 : p true 0 1) (_x7 : p false 1 2) (_x6 : p false 0 6) (_x13 : p false 2 4) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 6 := Classical.byContradiction (fun t => c10020 h t _x26 _x29)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : ¬ p true 2 6 := fun t => c283 h _x26 _x22 _x29 h0 t h1
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h2)
  have h4 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h5 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h6 : ¬ p true 1 6 := fun t => c539 h _x26 _x22 t h0 h5 h4
  have h7 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h6)
  have h8 : p false 0 2 := Classical.byContradiction (fun t => c10112 h t _x26 _x29)
  have h9 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h10 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h9)
  have h11 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h12 : ¬ p true 0 4 := fun t => c37 h t _x22 _x29 h11 h1 h4
  have h13 : ¬ p true 1 4 := fun t => c51 h _x26 _x22 t h5 h11 h1
  have h14 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h12)
  have h15 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h13)
  have h16 : ¬ p false 1 5 := fun t => c436 h h14 h8 _x7 t _x21 h10
  have h17 : ¬ p false 4 5 := fun t => c440 h h14 h8 _x7 h7 _x21 t
  have h18 : ¬ p false 0 5 := fun t => c476 h t h14 _x13 _x7 h7 _x21
  have h19 : p false 0 3 := Classical.byContradiction (fun t => c10156 h t h18 h17 h15 h14 _x12 h3 _x14 _x16 _x21 _x7 _x6 h8 h10)
  have h20 : ¬ p false 1 3 := fun t => c226 h _x6 h19 t _x7 _x13 h10
  have h21 : ¬ p false 3 6 := fun t => c246 h h14 h19 t h7 _x7 _x13
  exact c1666 h h20 _x12 _x16 h21 h18 h16 _x14 h17
theorem c10158 (_x3 : ¬ p false 0 3) (_x14 : ¬ p false 2 5) (_x16 : ¬ p false 3 4) (_x42 : ¬ p true 5 6) (_x22 : p true 0 1) (_x27 : ¬ p true 0 6) (_x34 : ¬ p true 2 4) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h2 : p false 1 2 := Classical.byContradiction (fun t => c10146 h t _x27 _x34 _x26 _x29)
  have h3 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h4 : p false 2 3 := Classical.byContradiction (fun t => c10157 h t _x14 _x16 h3 _x22 h2 h1 h0 _x26 _x29)
  have h5 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h6 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h7 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h8 : ¬ p true 0 2 := fun t => c41 h t _x22 _x29 h6 h5 h7
  have h9 : p true 3 6 := Classical.byContradiction (fun t => c10020 h t _x26 _x29)
  have h10 : ¬ p true 1 6 := fun t => c539 h _x26 _x22 t h9 h6 h5
  have h11 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h10)
  have h12 : p false 0 2 := Classical.byContradiction (fun t => c10112 h t _x26 _x29)
  have h13 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h14 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h13)
  have h15 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h16 : ¬ p true 1 2 := fun t => c33 h h15 _x22 t h7 h5 h6
  have h17 : p true 2 3 := Classical.byContradiction (fun t => c1609 h h8 h16 t _x34 _x27 h10 h13 _x42)
  have h18 : ¬ p true 0 4 := fun t => c37 h t _x22 _x29 h17 h7 h5
  have h19 : ¬ p true 1 4 := fun t => c51 h _x26 _x22 t h6 h17 h7
  have h20 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h18)
  have h21 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h19)
  have h22 : ¬ p false 1 5 := fun t => c436 h h20 h12 h2 t h3 h14
  have h23 : ¬ p false 4 5 := fun t => c440 h h20 h12 h2 h11 h3 t
  have h24 : ¬ p false 0 5 := fun t => c476 h t h20 h0 h2 h11 h3
  have h25 : ¬ p false 1 3 := fun t => c204 h h20 h12 h4 t h11 h14
  have h26 : ¬ p false 3 6 := fun t => c208 h h20 h12 h4 t h11 h21
  exact c1676 h _x3 h25 _x16 h26 h24 h22 _x14 h23
theorem c10159 (_x14 : ¬ p false 2 5) (_x16 : ¬ p false 3 4) (_x42 : ¬ p true 5 6) (_x22 : p true 0 1) (_x27 : ¬ p true 0 6) (_x34 : ¬ p true 2 4) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h1 : p true 3 6 := Classical.byContradiction (fun t => c10020 h t _x26 _x29)
  have h2 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h3 : ¬ p true 1 6 := fun t => c539 h _x26 _x22 t h1 h2 h0
  have h4 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h3)
  have h5 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h6 : p false 1 2 := Classical.byContradiction (fun t => c10146 h t _x27 _x34 _x26 _x29)
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h8 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h9 : p false 0 2 := Classical.byContradiction (fun t => c10112 h t _x26 _x29)
  have h10 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h11 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h10)
  have h12 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h13 : p false 2 3 := Classical.byContradiction (fun t => c10157 h t _x14 _x16 h5 _x22 h6 h7 h8 _x26 _x29)
  have h14 : p false 0 3 := Classical.byContradiction (fun t => c10158 h t _x14 _x16 _x42 _x22 _x27 _x34 _x26 _x29)
  have h15 : ¬ p false 1 5 := fun t => c354 h h7 h14 h13 h6 t h5
  have h16 : ¬ p false 0 4 := fun t => c236 h t h14 h13 h6 h4 h11
  have h17 : ¬ p false 3 5 := fun t => c320 h h14 h9 h6 h4 h5 t
  have h18 : ¬ p false 1 4 := fun t => c234 h h7 h14 h13 h6 t h11
  have h19 : p true 1 5 := Classical.byContradiction (fun t => c10 h h15 t)
  have h20 : p true 0 4 := Classical.byContradiction (fun t => c4 h h16 t)
  have h21 : p true 3 5 := Classical.byContradiction (fun t => c17 h h17 t)
  have h22 : p true 1 4 := Classical.byContradiction (fun t => c9 h h18 t)
  have h23 : ¬ p true 1 2 := fun t => c7932 h t _x29 h18 h17
  have h24 : ¬ p true 2 3 := fun t => c37 h h20 _x22 _x29 t h12 h0
  exact c9553 h h1 h24 h23 h21 h22 h16 h20 _x22 h19 _x26 _x29
theorem c10160 (_x9 : p false 1 4) (_x33 : p true 2 3) (_x14 : p false 2 5) (_x37 : p true 3 4) (_x42 : ¬ p true 5 6) (_x22 : p true 0 1) (_x27 : ¬ p true 0 6) (_x34 : ¬ p true 2 4) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h1 : ¬ p true 1 2 := fun t => c23 h _x26 _x22 t _x33 _x37 h0
  have h2 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h3 : p false 1 2 := Classical.byContradiction (fun t => c10146 h t _x27 _x34 _x26 _x29)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h5 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h6 : p false 0 2 := Classical.byContradiction (fun t => c10112 h t _x26 _x29)
  have h7 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h8 : ¬ p false 1 5 := fun t => c442 h h4 h6 h5 _x9 t h2
  have h9 : ¬ p false 0 4 := fun t => c466 h h4 t _x9 h3 _x14 h2
  have h10 : p true 1 5 := Classical.byContradiction (fun t => c10 h h8 t)
  have h11 : p true 0 4 := Classical.byContradiction (fun t => c4 h h9 t)
  have h12 : ¬ p true 0 2 := fun t => c69 h t _x22 h10 h0 _x37 _x33
  have h13 : ¬ p true 2 5 := fun t => c37 h h11 _x22 _x29 _x33 t h0
  exact c2765 h _x27 h11 h7 _x42 _x37 h10 h12 h1 h13 _x34 _x26
theorem c10161 (_x33 : p true 2 3) (_x14 : p false 2 5) (_x37 : p true 3 4) (_x42 : ¬ p true 5 6) (_x22 : p true 0 1) (_x27 : ¬ p true 0 6) (_x34 : ¬ p true 2 4) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h1 : p true 3 6 := Classical.byContradiction (fun t => c10020 h t _x26 _x29)
  have h2 : ¬ p true 1 6 := fun t => c539 h _x26 _x22 t h1 _x37 h0
  have h3 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h4 : ¬ p true 1 2 := fun t => c23 h _x26 _x22 t _x33 _x37 h0
  have h5 : ¬ p false 1 4 := fun t => c10160 h t _x33 _x14 _x37 _x42 _x22 _x27 _x34 _x26 _x29
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c9 h h5 t)
  have h7 : ¬ p true 0 2 := fun t => c83 h _x26 t _x33 _x29 h6 h0
  have h8 : p true 2 5 := Classical.byContradiction (fun t => c1599 h h7 h4 _x34 t _x27 h2 h3 _x42)
  exact c51 h _x26 _x22 h6 _x37 _x33 h8
theorem c10162 (_x28 : p true 1 2) (_x33 : ¬ p true 2 3) (_x37 : p true 3 4) (_x42 : ¬ p true 5 6) (_x22 : p true 0 1) (_x27 : ¬ p true 0 6) (_x34 : ¬ p true 2 4) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h2 : p true 3 6 := Classical.byContradiction (fun t => c10020 h t _x26 _x29)
  have h3 : ¬ p true 1 6 := fun t => c539 h _x26 _x22 t h2 _x37 h1
  have h4 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h3)
  have h5 : p false 1 2 := Classical.byContradiction (fun t => c10146 h t _x27 _x34 _x26 _x29)
  have h6 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h6)
  have h8 : ¬ p true 0 2 := fun t => c10113 h t _x22 _x28 _x27 _x34 _x26 _x29
  have h9 : p true 2 5 := Classical.byContradiction (fun t => c1594 h h8 _x33 _x34 t _x27 h3 h6 _x42)
  have h10 : ¬ p true 0 3 := fun t => c33 h t _x22 _x28 h9 h1 _x37
  have h11 : ¬ p true 0 4 := fun t => c139 h _x26 t _x37 _x29 _x28 h9
  have h12 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h10)
  have h13 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h11)
  exact c236 h h13 h12 h0 h5 h4 h7
theorem c10163 (_x42 : ¬ p true 5 6) (_x1 : ¬ p false 0 1) (_x27 : ¬ p true 0 6) (_x34 : ¬ p true 2 4) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p true 3 6 := Classical.byContradiction (fun t => c10020 h t _x26 _x29)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h3 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h4 : ¬ p false 3 4 := fun t => c10155 h t _x42 _x1 _x27 _x34 _x26 _x29
  have h5 : p true 3 4 := Classical.byContradiction (fun t => c16 h h4 t)
  have h6 : ¬ p true 1 6 := fun t => c539 h _x26 h0 t h1 h5 h2
  have h7 : p false 2 5 := Classical.byContradiction (fun t => c10159 h t h4 _x42 h0 _x27 _x34 _x26 _x29)
  have h8 : ¬ p true 2 3 := fun t => c10161 h t h7 h5 _x42 h0 _x27 _x34 _x26 _x29
  have h9 : ¬ p true 1 2 := fun t => c10162 h t h8 h5 _x42 h0 _x27 _x34 _x26 _x29
  have h10 : p true 0 2 := Classical.byContradiction (fun t => c1609 h t h9 h8 _x34 _x27 h6 h3 _x42)
  have h11 : p true 2 5 := Classical.byContradiction (fun t => c1589 h h9 h8 _x34 t _x27 h6 h3 _x42)
  exact c41 h h10 h0 _x29 h5 h2 h11
theorem c10164 (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x16 : p false 3 4) (_x42 : p true 5 6) (_x22 : p true 0 1) (_x7 : p false 1 2) (_x6 : p false 0 6) (_x13 : p false 2 4) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 6 := Classical.byContradiction (fun t => c10020 h t _x26 _x29)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : ¬ p true 2 6 := fun t => c283 h _x26 _x22 _x29 h0 t h1
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h2)
  have h4 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h4)
  have h6 : p false 0 2 := Classical.byContradiction (fun t => c10112 h t _x26 _x29)
  have h7 : ¬ p false 1 3 := fun t => c190 h _x6 h6 _x7 t _x16 h5
  have h8 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h9 : ¬ p true 0 4 := fun t => c513 h t _x22 _x29 h0 _x42 h8
  have h10 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h9)
  have h11 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h12 : ¬ p false 5 6 := fun t => c10147 h _x12 _x14 h7 _x16 t _x22 _x7 _x13 _x26 _x29
  have h13 : ¬ p true 1 6 := fun t => c303 h _x26 _x22 t h0 h11 h1
  have h14 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h13)
  have h15 : ¬ p false 0 3 := fun t => c200 h t h6 _x7 h14 h5 _x16
  have h16 : ¬ p false 3 6 := fun t => c198 h h10 h6 _x7 h14 t _x16
  have h17 : p true 0 3 := Classical.byContradiction (fun t => c3 h h15 t)
  have h18 : ¬ p true 1 4 := fun t => c521 h h17 _x22 t h8 _x42 h0
  have h19 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h18)
  have h20 : ¬ p false 4 5 := fun t => c9604 h _x16 h16 h3 h14 h12 _x7 h6 h19 _x6 t h5
  have h21 : p false 0 5 := Classical.byContradiction (fun t => c2177 h h7 _x12 h15 h20 _x7 t _x14 h12 _x6 h6 h19)
  have h22 : p false 1 5 := Classical.byContradiction (fun t => c8209 h t h7 h12 _x12 h14 h19 h15 h20 h3 h16 h10)
  exact c488 h h21 h10 h5 h3 _x7 h22
theorem c10165 (_x28 : p true 1 2) (_x14 : ¬ p false 2 5) (_x16 : p false 3 4) (_x42 : p true 5 6) (_x1 : ¬ p false 0 1) (_x7 : p false 1 2) (_x6 : p false 0 6) (_x13 : p false 2 4) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 6 := Classical.byContradiction (fun t => c10020 h t _x26 _x29)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : ¬ p true 0 4 := fun t => c513 h t h2 _x29 h0 _x42 h1
  have h4 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h3)
  have h5 : p false 2 3 := Classical.byContradiction (fun t => c10164 h t _x14 _x16 _x42 h2 _x7 _x6 _x13 _x26 _x29)
  have h6 : ¬ p false 1 6 := fun t => c260 h _x6 h4 _x16 h5 _x7 t
  have h7 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h8 : ¬ p true 2 6 := fun t => c283 h _x26 h2 _x29 h0 t h7
  have h9 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h8)
  have h10 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h11 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h10)
  have h12 : p false 0 2 := Classical.byContradiction (fun t => c10112 h t _x26 _x29)
  have h13 : ¬ p false 1 3 := fun t => c190 h _x6 h12 _x7 t _x16 h11
  have h14 : ¬ p true 0 3 := fun t => c269 h t h2 _x28 h7 _x42 h0
  have h15 : p false 3 5 := Classical.byContradiction (fun t => c10148 h _x28 h5 h9 h7 t _x16 _x7 _x6 _x26 _x29)
  have h16 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h14)
  have h17 : ¬ p false 5 6 := fun t => c634 h _x6 h12 _x13 _x16 h15 t
  have h18 : ¬ p false 4 5 := fun t => c664 h h16 h12 h9 h11 t h15
  have h19 : ¬ p false 1 4 := fun t => c242 h _x6 h16 _x16 t _x7 h9
  exact c5730 h _x14 h17 h13 _x1 h19 _x6 h9 h6 _x13 h18 _x16
theorem c10166 (_x21 : p false 5 6) (_x9 : ¬ p false 1 4) (_x3 : p false 0 3) (_x11 : ¬ p false 1 6) (_x12 : p false 2 3) (_x14 : ¬ p false 2 5) (_x16 : p false 3 4) (_x1 : ¬ p false 0 1) (_x6 : p false 0 6) (_x13 : p false 2 4) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 2 := Classical.byContradiction (fun t => c10112 h t _x26 _x29)
  have h1 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h1)
  have h3 : ¬ p false 3 5 := fun t => c634 h _x6 h0 _x13 _x16 t _x21
  have h4 : ¬ p false 4 5 := fun t => c622 h _x6 h0 _x12 _x16 t _x21
  have h5 : ¬ p false 0 5 := fun t => c624 h t h0 _x12 _x16 h2 _x21
  exact c7810 h _x1 h2 _x11 h5 _x14 h4 _x3 _x29 _x9 h3
theorem c10167 (_x14 : ¬ p false 2 5) (_x16 : p false 3 4) (_x42 : p true 5 6) (_x1 : ¬ p false 0 1) (_x7 : p false 1 2) (_x6 : p false 0 6) (_x13 : p false 2 4) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h0)
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c10112 h t _x26 _x29)
  have h3 : ¬ p false 1 3 := fun t => c190 h _x6 h2 _x7 t _x16 h1
  have h4 : p true 3 6 := Classical.byContradiction (fun t => c10020 h t _x26 _x29)
  have h5 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h7 : ¬ p true 0 4 := fun t => c513 h t h6 _x29 h4 _x42 h5
  have h8 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h7)
  have h9 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h10 : ¬ p true 0 2 := fun t => c285 h t h6 _x29 h4 _x42 h9
  have h11 : ¬ p true 2 6 := fun t => c283 h _x26 h6 _x29 h4 t h9
  have h12 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h11)
  have h13 : p false 2 3 := Classical.byContradiction (fun t => c10164 h t _x14 _x16 _x42 h6 _x7 _x6 _x13 _x26 _x29)
  have h14 : ¬ p false 1 6 := fun t => c260 h _x6 h8 _x16 h13 _x7 t
  have h15 : p true 1 6 := Classical.byContradiction (fun t => c11 h h14 t)
  have h16 : ¬ p true 3 4 := fun t => c539 h _x26 h6 h15 h4 t h5
  have h17 : ¬ p true 2 3 := fun t => c303 h _x26 h6 h15 h4 t h9
  have h18 : ¬ p true 1 2 := fun t => c10165 h t _x14 _x16 _x42 _x1 _x7 _x6 _x13 _x26 _x29
  have h19 : p true 1 4 := Classical.byContradiction (fun t => c1505 h h10 h18 h17 h11 h7 t h16 h0)
  have h20 : ¬ p true 0 3 := fun t => c521 h t h6 h19 h5 _x42 h4
  have h21 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h20)
  have h22 : ¬ p false 1 4 := fun t => c242 h _x6 h21 _x16 t _x7 h12
  have h23 : ¬ p false 5 6 := fun t => c10166 h t h22 h21 h14 h13 _x14 _x16 _x1 _x6 _x13 _x26 _x29
  have h24 : p false 4 5 := Classical.byContradiction (fun t => c5730 h _x14 h23 h3 _x1 h22 _x6 h12 h14 _x13 t _x16)
  have h25 : ¬ p false 0 5 := fun t => c740 h _x6 t h24 _x16 h13 h12
  have h26 : ¬ p false 3 5 := fun t => c724 h _x6 h8 h24 t h13 h12
  exact c6890 h h3 _x14 _x6 h23 h26 h21 h25 h2 h1 h12 _x1 _x16
theorem c10168 (_x11 : p false 1 6) (_x12 : ¬ p false 2 3) (_x18 : ¬ p false 3 6) (_x14 : p false 2 5) (_x16 : p false 3 4) (_x4 : p false 0 4) (_x42 : p true 5 6) (_x22 : p true 0 1) (_x7 : p false 1 2) (_x6 : p false 0 6) (_x13 : p false 2 4) (_x2 : p false 0 2) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x20 : p false 4 6) : False := by
  have h0 : ¬ p false 1 3 := fun t => c190 h _x6 _x2 _x7 t _x16 _x20
  have h1 : ¬ p false 0 3 := fun t => c200 h t _x2 _x7 _x11 _x20 _x16
  have h2 : ¬ p false 4 5 := fun t => c484 h _x6 _x4 t _x14 _x7 _x11
  have h3 : ¬ p false 1 5 := fun t => c478 h _x6 _x4 _x13 _x14 t _x11
  have h4 : ¬ p false 0 5 := fun t => c486 h t _x4 _x20 _x11 _x7 _x14
  have h5 : p true 0 3 := Classical.byContradiction (fun t => c3 h h1 t)
  have h6 : p false 5 6 := Classical.byContradiction (fun t => c1679 h h1 h0 _x12 _x18 h4 h3 h2 t)
  have h7 : ¬ p true 1 4 := fun t => c521 h h5 _x22 t _x40 _x42 _x39
  have h8 : ¬ p false 1 4 := fun t => c466 h _x6 _x4 t _x7 _x14 h6
  exact c9 h h8 h7
theorem c10169 (_x12 : ¬ p false 2 3) (_x16 : p false 3 4) (_x42 : p true 5 6) (_x1 : ¬ p false 0 1) (_x7 : p false 1 2) (_x6 : p false 0 6) (_x13 : p false 2 4) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c10112 h t _x26 _x29)
  have h2 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h2)
  have h4 : p false 2 5 := Classical.byContradiction (fun t => c10167 h t _x16 _x42 _x1 _x7 _x6 _x13 _x26 _x29)
  have h5 : ¬ p false 3 5 := fun t => c646 h _x6 h1 h4 t _x16 h3
  have h6 : ¬ p false 1 3 := fun t => c190 h _x6 h1 _x7 t _x16 h3
  have h7 : p true 3 6 := Classical.byContradiction (fun t => c10020 h t _x26 _x29)
  have h8 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h9 : ¬ p true 0 4 := fun t => c513 h t h8 _x29 h7 _x42 h0
  have h10 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h9)
  have h11 : ¬ p false 3 6 := fun t => c9752 h _x16 h6 h10 h4 _x1 _x7 h1 h5 t h0 _x29
  have h12 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h13 : ¬ p true 1 2 := fun t => c265 h _x26 h8 t h12 h7 _x42
  have h14 : ¬ p true 2 6 := fun t => c277 h _x26 h8 _x29 h12 t _x42
  have h15 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h14)
  have h16 : ¬ p false 1 6 := fun t => c10168 h t _x12 h11 h4 _x16 h10 _x42 h8 _x7 _x6 _x13 h1 h7 h0 h3
  have h17 : p true 1 6 := Classical.byContradiction (fun t => c11 h h16 t)
  have h18 : ¬ p true 0 2 := fun t => c325 h _x26 t h12 _x29 h17 _x42
  have h19 : ¬ p true 3 4 := fun t => c539 h _x26 h8 h17 h7 t h0
  have h20 : ¬ p true 2 5 := fun t => c303 h _x26 h8 h17 h7 h12 t
  have h21 : p true 1 4 := Classical.byContradiction (fun t => c1500 h h18 h13 h20 h14 h9 t h19 h2)
  have h22 : ¬ p true 0 3 := fun t => c521 h t h8 h21 h0 _x42 h7
  have h23 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h22)
  have h24 : ¬ p false 0 5 := fun t => c688 h t h23 _x16 h3 h15 h4
  have h25 : ¬ p false 4 5 := fun t => c686 h _x6 h23 _x16 t h4 h15
  have h26 : p false 1 4 := Classical.byContradiction (fun t => c9801 h _x16 h24 t h25 h4 _x1 h23 h1 h5 h3 _x29)
  exact c242 h _x6 h23 _x16 h26 _x7 h15
theorem c10170 (_x35 : p true 2 5) (_x32 : p true 1 6) (_x12 : p false 2 3) (_x14 : p false 2 5) (_x16 : p false 3 4) (_x1 : ¬ p false 0 1) (_x7 : p false 1 2) (_x6 : p false 0 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 2 := Classical.byContradiction (fun t => c10112 h t _x26 _x29)
  have h1 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h1)
  have h3 : ¬ p false 3 5 := fun t => c646 h _x6 h0 _x14 t _x16 h2
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h h3 t)
  have h5 : ¬ p true 0 2 := fun t => c5792 h _x12 _x29 h4 t
  have h6 : ¬ p false 0 5 := fun t => c730 h _x6 t _x14 _x12 _x16 h2
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h8 : p true 3 6 := Classical.byContradiction (fun t => c10020 h t _x26 _x29)
  have h9 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h10 : ¬ p true 2 6 := fun t => c283 h _x26 h7 _x29 h8 t _x35
  have h11 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h10)
  have h12 : ¬ p true 1 2 := fun t => c10148 h t _x12 h11 _x35 h3 _x16 _x7 _x6 _x26 _x29
  have h13 : ¬ p true 0 3 := fun t => c10149 h _x32 t h12 h5 h10 _x35 h4 h7 h8 h9 h1 _x26
  have h14 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h13)
  have h15 : ¬ p false 4 5 := fun t => c674 h _x6 h14 _x12 _x14 t h2
  have h16 : p false 1 4 := Classical.byContradiction (fun t => c9801 h _x16 h6 t h15 _x14 _x1 h14 h0 h3 h2 _x29)
  exact c242 h _x6 h14 _x16 h16 _x7 h11
theorem c10171 (_x28 : p true 1 2) (_x30 : ¬ p true 1 4) (_x35 : ¬ p true 2 5) (_x37 : ¬ p true 3 4) (_x23 : ¬ p true 0 2) (_x38 : p true 3 5) (_x25 : ¬ p true 0 4) (_x42 : p true 5 6) (_x22 : p true 0 1) (_x39 : p true 3 6) (_x41 : ¬ p true 4 6) (_x26 : p true 0 5) : False := by
  have h0 : ¬ p true 2 3 := fun t => c265 h _x26 _x22 _x28 t _x39 _x42
  have h1 : ¬ p true 2 6 := fun t => c271 h _x26 _x22 _x28 t _x39 _x38
  exact c1495 h _x23 h0 _x35 h1 _x25 _x30 _x37 _x41
theorem c10172 (_x30 : ¬ p true 1 4) (_x35 : ¬ p true 2 5) (_x37 : ¬ p true 3 4) (_x23 : ¬ p true 0 2) (_x38 : p true 3 5) (_x42 : p true 5 6) (_x22 : p true 0 1) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 6 := Classical.byContradiction (fun t => c10020 h t _x26 _x29)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h2 : ¬ p true 0 4 := fun t => c513 h t _x22 _x29 h0 _x42 h1
  have h3 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h4 : ¬ p true 1 2 := fun t => c10171 h t _x30 _x35 _x37 _x23 _x38 h2 _x42 _x22 h0 h3 _x26
  have h5 : p true 2 3 := Classical.byContradiction (fun t => c1510 h _x23 h4 t _x35 h2 _x30 _x37 h3)
  have h6 : p true 2 6 := Classical.byContradiction (fun t => c1500 h _x23 h4 _x35 t h2 _x30 _x37 h3)
  exact c277 h _x26 _x22 _x29 h5 h6 _x42
theorem c10173 (_x16 : p false 3 4) (_x42 : p true 5 6) (_x1 : ¬ p false 0 1) (_x7 : p false 1 2) (_x6 : p false 0 6) (_x13 : p false 2 4) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 6 := Classical.byContradiction (fun t => c10020 h t _x26 _x29)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : ¬ p true 0 4 := fun t => c513 h t h2 _x29 h0 _x42 h1
  have h4 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h3)
  have h5 : p false 0 2 := Classical.byContradiction (fun t => c10112 h t _x26 _x29)
  have h6 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h6)
  have h8 : p false 2 5 := Classical.byContradiction (fun t => c10167 h t _x16 _x42 _x1 _x7 _x6 _x13 _x26 _x29)
  have h9 : ¬ p false 3 5 := fun t => c646 h _x6 h5 h8 t _x16 h7
  have h10 : p true 3 5 := Classical.byContradiction (fun t => c17 h h9 t)
  have h11 : p false 2 3 := Classical.byContradiction (fun t => c10169 h t _x16 _x42 _x1 _x7 _x6 _x13 _x26 _x29)
  have h12 : ¬ p false 0 5 := fun t => c730 h _x6 t h8 h11 _x16 h7
  have h13 : ¬ p false 1 6 := fun t => c260 h _x6 h4 _x16 h11 _x7 t
  have h14 : ¬ p true 0 2 := fun t => c5792 h h11 _x29 h10 t
  have h15 : p true 1 6 := Classical.byContradiction (fun t => c11 h h13 t)
  have h16 : ¬ p true 3 4 := fun t => c539 h _x26 h2 h15 h0 t h1
  have h17 : ¬ p true 2 5 := fun t => c10170 h t h15 h11 h8 _x16 _x1 _x7 _x6 _x26 _x29
  have h18 : p true 1 4 := Classical.byContradiction (fun t => c10172 h t h17 h16 h14 h10 _x42 h2 _x26 _x29)
  have h19 : ¬ p true 0 3 := fun t => c521 h t h2 h18 h1 _x42 h0
  have h20 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h19)
  have h21 : ¬ p false 4 5 := fun t => c674 h _x6 h20 h11 h8 t h7
  have h22 : p false 1 4 := Classical.byContradiction (fun t => c9801 h _x16 h12 t h21 h8 _x1 h20 h5 h9 h7 _x29)
  exact c234 h _x6 h20 h11 _x7 h22 h7
theorem c10174 (_x3 : ¬ p false 0 3) (_x21 : ¬ p false 5 6) (_x12 : ¬ p false 2 3) (_x15 : p false 2 6) (_x14 : ¬ p false 2 5) (_x11 : p false 1 6) (_x9 : p false 1 4) (_x16 : ¬ p false 3 4) (_x4 : p false 0 4) (_x7 : p false 1 2) (_x6 : p false 0 6) (_x13 : p false 2 4) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 2 := Classical.byContradiction (fun t => c10112 h t _x26 _x29)
  have h1 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h1)
  have h3 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c9769 h _x13 _x21 h2 _x11 t _x14 _x12 _x16 _x7 _x3 h0 _x6)
  have h5 : ¬ p false 3 6 := fun t => c192 h _x4 h0 _x7 h4 t h2
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c8208 h _x16 _x21 _x12 _x11 _x6 _x9 _x3 t _x15 h5 _x13 _x4)
  have h7 : ¬ p false 1 5 := fun t => c8873 h h3 _x13 _x9 _x6 h0 t h6 _x26 _x29
  have h8 : ¬ p false 0 5 := fun t => c438 h t h0 _x7 _x11 h2 h6
  exact c1670 h _x3 _x12 _x16 h5 h8 h7 _x14 _x21
theorem c10175 (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x1 : ¬ p false 0 1) (_x27 : ¬ p true 0 6) (_x34 : ¬ p true 2 4) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p true 3 6 := Classical.byContradiction (fun t => c10020 h t _x26 _x29)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : ¬ p true 2 6 := fun t => c283 h _x26 h0 _x29 h1 t h2
  have h4 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h3)
  have h5 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h6 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h8 : p false 1 2 := Classical.byContradiction (fun t => c10146 h t _x27 _x34 _x26 _x29)
  have h9 : p true 5 6 := Classical.byContradiction (fun t => c10163 h t _x1 _x27 _x34 _x26 _x29)
  have h10 : ¬ p false 3 4 := fun t => c10173 h t h9 _x1 h8 h7 h6 _x26 _x29
  have h11 : p true 3 4 := Classical.byContradiction (fun t => c16 h h10 t)
  have h12 : ¬ p true 1 6 := fun t => c539 h _x26 h0 t h1 h11 h5
  have h13 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h12)
  have h14 : ¬ p true 1 4 := fun t => c517 h _x26 h0 t h11 h1 h9
  have h15 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h14)
  have h16 : ¬ p true 0 4 := fun t => c513 h t h0 _x29 h1 h9 h5
  have h17 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h16)
  have h18 : p false 0 2 := Classical.byContradiction (fun t => c10112 h t _x26 _x29)
  have h19 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h20 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h19)
  have h21 : ¬ p false 5 6 := fun t => c10157 h _x12 _x14 h10 t h0 h8 h7 h6 _x26 _x29
  have h22 : p false 0 3 := Classical.byContradiction (fun t => c10174 h t h21 _x12 h4 _x14 h13 h15 h10 h17 h8 h7 h6 _x26 _x29)
  have h23 : ¬ p false 1 3 := fun t => c226 h h7 h22 t h8 h6 h20
  have h24 : ¬ p false 3 6 := fun t => c246 h h17 h22 t h13 h8 h6
  have h25 : p false 0 5 := Classical.byContradiction (fun t => c4574 h _x12 h10 h18 h13 h24 h19 h8 _x14 h23 _x34 h11 t h17)
  have h26 : ¬ p false 1 5 := fun t => c488 h h25 h17 h20 h4 h8 t
  have h27 : ¬ p false 4 5 := fun t => c458 h h25 h18 h4 h13 h15 t
  exact c7945 h _x12 _x14 h27 h13 h21 h17 h4 h26 h20 h18 h8 h6 h7
theorem c10176 (_x21 : p false 5 6) (_x18 : ¬ p false 3 6) (_x12 : p false 2 3) (_x14 : ¬ p false 2 5) (_x16 : ¬ p false 3 4) (_x4 : p false 0 4) (_x1 : ¬ p false 0 1) (_x7 : p false 1 2) (_x6 : p false 0 6) (_x13 : p false 2 4) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 2 := Classical.byContradiction (fun t => c10112 h t _x26 _x29)
  have h1 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h1)
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h5 : p true 3 6 := Classical.byContradiction (fun t => c10020 h t _x26 _x29)
  have h6 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h7 : ¬ p true 1 6 := fun t => c539 h _x26 h4 t h5 h6 h3
  have h8 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h7)
  have h9 : ¬ p false 1 3 := fun t => c204 h _x4 h0 _x12 t h8 h2
  have h10 : ¬ p false 0 3 := fun t => c236 h _x4 t _x12 _x7 h8 h2
  have h11 : ¬ p false 1 5 := fun t => c436 h _x4 h0 _x7 t _x21 h2
  have h12 : ¬ p false 3 5 := fun t => c706 h _x6 _x4 _x13 _x12 t _x21
  have h13 : ¬ p false 4 5 := fun t => c9294 h _x21 _x12 _x4 h0 h12 _x7 h11 _x6 _x1 t _x29
  have h14 : ¬ p false 0 5 := fun t => c476 h t _x4 _x13 _x7 h8 _x21
  exact c1676 h h10 h9 _x16 _x18 h14 h11 _x14 h13
theorem c10177 (_x14 : ¬ p false 2 5) (_x1 : ¬ p false 0 1) (_x27 : ¬ p true 0 6) (_x34 : ¬ p true 2 4) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p true 3 6 := Classical.byContradiction (fun t => c10020 h t _x26 _x29)
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h5 : p false 1 2 := Classical.byContradiction (fun t => c10146 h t _x27 _x34 _x26 _x29)
  have h6 : p true 5 6 := Classical.byContradiction (fun t => c10163 h t _x1 _x27 _x34 _x26 _x29)
  have h7 : ¬ p false 3 4 := fun t => c10173 h t h6 _x1 h5 h4 h3 _x26 _x29
  have h8 : p true 3 4 := Classical.byContradiction (fun t => c16 h h7 t)
  have h9 : ¬ p true 1 6 := fun t => c539 h _x26 h1 t h2 h8 h0
  have h10 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h9)
  have h11 : ¬ p true 1 4 := fun t => c517 h _x26 h1 t h8 h2 h6
  have h12 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h11)
  have h13 : ¬ p true 0 4 := fun t => c513 h t h1 _x29 h2 h6 h0
  have h14 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h13)
  have h15 : p false 0 2 := Classical.byContradiction (fun t => c10112 h t _x26 _x29)
  have h16 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h17 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h16)
  have h18 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h19 : ¬ p true 2 6 := fun t => c283 h _x26 h1 _x29 h2 t h18
  have h20 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h19)
  have h21 : p false 2 3 := Classical.byContradiction (fun t => c10175 h t _x14 _x1 _x27 _x34 _x26 _x29)
  have h22 : ¬ p false 0 3 := fun t => c236 h h14 t h21 h5 h10 h17
  have h23 : ¬ p false 1 3 := fun t => c204 h h14 h15 h21 t h10 h17
  have h24 : ¬ p false 3 6 := fun t => c208 h h14 h15 h21 t h10 h12
  have h25 : ¬ p false 5 6 := fun t => c10176 h t h24 h21 _x14 h7 h14 _x1 h5 h4 h3 _x26 _x29
  have h26 : ¬ p false 1 5 := fun t => c10140 h t h25 h23 h24 h22 h12 h10 _x14 h7 h4 h3 _x26 _x29
  have h27 : p false 0 5 := Classical.byContradiction (fun t => c1675 h h22 h23 h7 h24 t h26 _x14 h25)
  have h28 : p false 4 5 := Classical.byContradiction (fun t => c1672 h h22 h23 h7 h24 h26 _x14 t h25)
  exact c458 h h27 h15 h20 h10 h12 h28
theorem c10178 (_x3 : ¬ p false 0 3) (_x15 : p false 2 6) (_x14 : p false 2 5) (_x11 : p false 1 6) (_x9 : p false 1 4) (_x16 : ¬ p false 3 4) (_x4 : p false 0 4) (_x22 : p true 0 1) (_x7 : p false 1 2) (_x6 : p false 0 6) (_x13 : p false 2 4) (_x2 : p false 0 2) (_x40 : p true 4 5) (_x20 : p false 4 6) : False := by
  have h0 : ¬ p false 4 5 := fun t => c454 h _x6 _x2 _x14 t _x9 _x11
  have h1 : ¬ p false 2 3 := fun t => c2042 h _x6 t _x13 _x2 _x11 _x9 _x4 _x14
  have h2 : ¬ p false 5 6 := fun t => c466 h _x6 _x4 _x9 _x7 _x14 t
  have h3 : ¬ p false 3 6 := fun t => c9753 h _x9 _x16 _x4 _x14 _x22 _x7 _x3 _x2 _x6 t _x40 _x20
  exact c8208 h _x16 h2 h1 _x11 _x6 _x9 _x3 h0 _x15 h3 _x13 _x4
theorem c10179 (_x1 : ¬ p false 0 1) (_x27 : ¬ p true 0 6) (_x34 : ¬ p true 2 4) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c10146 h t _x27 _x34 _x26 _x29)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c10112 h t _x26 _x29)
  have h4 : p true 3 6 := Classical.byContradiction (fun t => c10020 h t _x26 _x29)
  have h5 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h6 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h6)
  have h8 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h9 : p true 5 6 := Classical.byContradiction (fun t => c10163 h t _x1 _x27 _x34 _x26 _x29)
  have h10 : ¬ p true 0 4 := fun t => c513 h t h8 _x29 h4 h9 h5
  have h11 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h10)
  have h12 : ¬ p false 3 4 := fun t => c10173 h t h9 _x1 h0 h1 h2 _x26 _x29
  have h13 : p true 3 4 := Classical.byContradiction (fun t => c16 h h12 t)
  have h14 : ¬ p true 1 4 := fun t => c517 h _x26 h8 t h13 h4 h9
  have h15 : ¬ p true 1 6 := fun t => c539 h _x26 h8 t h4 h13 h5
  have h16 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h14)
  have h17 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h15)
  have h18 : p false 2 5 := Classical.byContradiction (fun t => c10177 h t _x1 _x27 _x34 _x26 _x29)
  have h19 : ¬ p false 0 5 := fun t => c494 h h1 t h18 h0 h16 h7
  have h20 : ¬ p false 5 6 := fun t => c466 h h1 h11 h16 h0 h18 t
  have h21 : ¬ p false 1 5 := fun t => c450 h h1 h3 h18 t h16 h7
  have h22 : ¬ p false 2 3 := fun t => c2042 h h1 t h2 h3 h17 h16 h11 h18
  have h23 : ¬ p false 4 5 := fun t => c454 h h1 h3 h18 t h16 h17
  have h24 : p true 2 3 := Classical.byContradiction (fun t => c12 h h22 t)
  have h25 : ¬ p true 2 6 := fun t => c277 h _x26 h8 _x29 h24 t h9
  have h26 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h25)
  have h27 : p false 0 3 := Classical.byContradiction (fun t => c10178 h t h26 h18 h17 h16 h12 h11 h8 h0 h1 h2 h3 h5 h7)
  have h28 : ¬ p false 1 3 := fun t => c226 h h1 h27 t h0 h2 h7
  have h29 : ¬ p false 3 5 := fun t => c692 h h11 h27 t h18 h26 h7
  have h30 : ¬ p false 3 6 := fun t => c9797 h h2 h20 h16 h18 _x1 h27 h3 h1 h29 t h7
  exact c1664 h h28 h22 h12 h30 h19 h21 h23 h20
theorem c10180 (_x22 : p true 0 1) (_x14 : ¬ p false 2 5) (_x12 : ¬ p false 2 3) (_x16 : p false 3 4) (_x7 : p false 1 2) (_x6 : p false 0 6) (_x13 : p false 2 4) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h0)
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c10112 h t _x26 _x29)
  have h3 : ¬ p false 1 3 := fun t => c190 h _x6 h2 _x7 t _x16 h1
  have h4 : ¬ p false 5 6 := fun t => c10147 h _x12 _x14 h3 _x16 t _x22 _x7 _x13 _x26 _x29
  have h5 : ¬ p true 5 6 := fun t => c10164 h _x12 _x14 _x16 t _x22 _x7 _x6 _x13 _x26 _x29
  exact c21 h h4 h5
theorem c10181 (_x21 : p false 5 6) (_x14 : ¬ p false 2 5) (_x16 : p false 3 4) (_x27 : ¬ p true 0 6) (_x34 : ¬ p true 2 4) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h2 : p false 1 2 := Classical.byContradiction (fun t => c10146 h t _x27 _x34 _x26 _x29)
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c10179 h t _x27 _x34 _x26 _x29)
  have h4 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h4)
  have h6 : ¬ p false 2 3 := fun t => c142 h h1 h3 h2 t _x16 h5
  have h7 : ¬ p true 0 1 := fun t => c10180 h t _x14 h6 _x16 h2 h1 h0 _x26 _x29
  have h8 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h9 : p true 2 3 := Classical.byContradiction (fun t => c12 h h6 t)
  have h10 : ¬ p false 3 6 := fun t => c146 h h1 h3 h2 h0 _x16 t
  have h11 : p false 0 2 := Classical.byContradiction (fun t => c10112 h t _x26 _x29)
  have h12 : ¬ p false 1 3 := fun t => c190 h h1 h11 h2 t _x16 h5
  have h13 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h14 : ¬ p false 0 5 := fun t => c384 h t h3 h2 h0 h5 _x21
  have h15 : ¬ p false 4 5 := fun t => c382 h h1 h3 h2 h0 t _x21
  have h16 : ¬ p false 1 5 := fun t => c416 h h11 h3 t _x21 h5 h0
  have h17 : ¬ p false 3 5 := fun t => c634 h h1 h11 h0 _x16 t _x21
  have h18 : p false 0 3 := Classical.byContradiction (fun t => c1681 h t h12 h6 h10 h14 h16 _x14 h15)
  have h19 : p true 1 5 := Classical.byContradiction (fun t => c10 h h16 t)
  have h20 : ¬ p false 0 4 := fun t => c4880 h _x14 t h18 h11 h3
  have h21 : ¬ p false 1 6 := fun t => c244 h h1 h18 _x16 h0 h2 t
  have h22 : ¬ p false 2 6 := fun t => c152 h h18 h3 h2 t h5 _x16
  have h23 : p true 0 4 := Classical.byContradiction (fun t => c4 h h20 t)
  have h24 : p true 1 6 := Classical.byContradiction (fun t => c11 h h21 t)
  have h25 : p true 2 6 := Classical.byContradiction (fun t => c15 h h22 t)
  have h26 : ¬ p true 3 4 := fun t => c4579 h h22 h17 h16 h21 h10 h4 h2 _x14 _x29 _x34 t h14 h18
  have h27 : ¬ p true 0 2 := fun t => c85 h h23 t h9 _x29 h19 h13
  have h28 : ¬ p true 1 4 := fun t => c133 h _x26 h23 t _x29 h9 h8
  exact c3480 h h27 h7 h19 h28 h4 h9 h26 h24 _x29 _x34 h25 h8
theorem c10182 (_x32 : p true 1 6) (_x3 : ¬ p false 0 3) (_x21 : ¬ p false 5 6) (_x14 : ¬ p false 2 5) (_x16 : p false 3 4) (_x1 : p false 0 1) (_x7 : p false 1 2) (_x6 : p false 0 6) (_x13 : p false 2 4) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h1 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h3)
  have h5 : ¬ p false 2 3 := fun t => c142 h _x6 _x1 _x7 t _x16 h4
  have h6 : p true 2 3 := Classical.byContradiction (fun t => c12 h h5 t)
  have h7 : p true 3 6 := Classical.byContradiction (fun t => c10020 h t _x26 _x29)
  have h8 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h9 : ¬ p true 0 4 := fun t => c561 h t h0 _x29 _x32 h1 h8
  have h10 : ¬ p true 1 4 := fun t => c843 h _x32 t h8 h2 h6 h7
  have h11 : ¬ p true 2 6 := fun t => c353 h _x26 h0 _x29 _x32 t h2
  have h12 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h9)
  have h13 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h10)
  have h14 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h11)
  have h15 : p false 0 5 := Classical.byContradiction (fun t => c10092 h t h14 _x3 _x16 _x14 h12 h5 _x1 _x6 _x21 _x13 _x7 h4)
  have h16 : ¬ p false 4 5 := fun t => c498 h _x6 h15 t h13 _x7 h14
  exact c7722 h _x7 _x14 _x1 h16 h5 h14 h4 _x16 h12 h15 _x3 _x13 _x6
theorem c10183 (_x19 : p false 4 5) (_x9 : p false 1 4) (_x4 : p false 0 4) (_x24 : p true 0 3) (_x16 : p false 3 4) (_x1 : p false 0 1) (_x7 : p false 1 2) (_x6 : p false 0 6) (_x13 : p false 2 4) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h0)
  have h2 : ¬ p false 2 3 := fun t => c142 h _x6 _x1 _x7 t _x16 h1
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c12 h h2 t)
  have h4 : p false 0 2 := Classical.byContradiction (fun t => c10112 h t _x26 _x29)
  have h5 : ¬ p false 1 5 := fun t => c8873 h _x24 _x13 _x9 _x6 h4 t _x19 _x26 _x29
  have h6 : ¬ p true 1 5 := fun t => c9588 h _x16 _x7 h4 _x4 _x6 h3 _x1 t _x19 h1 _x26
  exact c10 h h5 h6
theorem c10184 (_x4 : p false 0 4) (_x3 : ¬ p false 0 3) (_x21 : ¬ p false 5 6) (_x14 : ¬ p false 2 5) (_x16 : p false 3 4) (_x1 : p false 0 1) (_x7 : p false 1 2) (_x6 : p false 0 6) (_x13 : p false 2 4) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 1 6 := fun t => c10182 h t _x3 _x21 _x14 _x16 _x1 _x7 _x6 _x13 _x26 _x29
  have h1 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h0)
  have h2 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h3 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h4 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h4)
  have h6 : ¬ p false 2 3 := fun t => c142 h _x6 _x1 _x7 t _x16 h5
  have h7 : p true 2 3 := Classical.byContradiction (fun t => c12 h h6 t)
  have h8 : ¬ p false 3 6 := fun t => c146 h _x6 _x1 _x7 _x13 _x16 t
  have h9 : p false 0 2 := Classical.byContradiction (fun t => c10112 h t _x26 _x29)
  have h10 : ¬ p false 1 3 := fun t => c190 h _x6 h9 _x7 t _x16 h5
  have h11 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h12 : ¬ p false 2 6 := fun t => c10093 h t _x16 _x14 h1 _x4 h6 _x1 _x6 _x21 _x13 _x7 h5
  have h13 : p true 2 6 := Classical.byContradiction (fun t => c15 h h12 t)
  have h14 : ¬ p true 1 4 := fun t => c801 h t _x29 h7 h13 h3 h11
  have h15 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h14)
  have h16 : ¬ p false 4 5 := fun t => c10183 h t h15 _x4 h2 _x16 _x1 _x7 _x6 _x13 _x26 _x29
  have h17 : p false 1 5 := Classical.byContradiction (fun t => c1677 h _x3 h10 h6 h8 t _x14 h16 _x21)
  have h18 : p false 0 5 := Classical.byContradiction (fun t => c2177 h h10 h6 _x3 h16 _x7 t _x14 _x21 _x6 h9 h15)
  exact c448 h h18 h9 _x13 h5 h1 h17
theorem c10185 (_x3 : ¬ p false 0 3) (_x21 : ¬ p false 5 6) (_x14 : ¬ p false 2 5) (_x16 : p false 3 4) (_x1 : p false 0 1) (_x7 : p false 1 2) (_x6 : p false 0 6) (_x13 : p false 2 4) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h1 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h1)
  have h3 : ¬ p false 2 3 := fun t => c142 h _x6 _x1 _x7 t _x16 h2
  have h4 : p true 2 3 := Classical.byContradiction (fun t => c12 h h3 t)
  have h5 : ¬ p false 3 6 := fun t => c146 h _x6 _x1 _x7 _x13 _x16 t
  have h6 : p false 0 2 := Classical.byContradiction (fun t => c10112 h t _x26 _x29)
  have h7 : ¬ p false 1 3 := fun t => c190 h _x6 h6 _x7 t _x16 h2
  have h8 : p true 3 6 := Classical.byContradiction (fun t => c10020 h t _x26 _x29)
  have h9 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h10 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h11 : ¬ p true 1 6 := fun t => c10182 h t _x3 _x21 _x14 _x16 _x1 _x7 _x6 _x13 _x26 _x29
  have h12 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h11)
  have h13 : ¬ p false 0 4 := fun t => c10184 h t _x3 _x21 _x14 _x16 _x1 _x7 _x6 _x13 _x26 _x29
  have h14 : p true 0 4 := Classical.byContradiction (fun t => c4 h h13 t)
  have h15 : ¬ p true 1 4 := fun t => c589 h _x26 h14 t _x29 h8 h0
  have h16 : ¬ p true 2 6 := fun t => c681 h h14 h10 h4 t h0 h9
  have h17 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h15)
  have h18 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h16)
  have h19 : ¬ p false 4 5 := fun t => c9585 h _x16 h12 h18 h17 _x3 h6 _x6 _x1 t
  have h20 : p false 1 5 := Classical.byContradiction (fun t => c1677 h _x3 h7 h3 h5 t _x14 h19 _x21)
  have h21 : p false 0 5 := Classical.byContradiction (fun t => c2177 h h7 h3 _x3 h19 _x7 t _x14 _x21 _x6 h6 h17)
  exact c448 h h21 h6 _x13 h2 h12 h20
theorem c10186 (_x14 : ¬ p false 2 5) (_x16 : p false 3 4) (_x27 : ¬ p true 0 6) (_x34 : ¬ p true 2 4) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c10179 h t _x27 _x34 _x26 _x29)
  have h1 : p false 1 2 := Classical.byContradiction (fun t => c10146 h t _x27 _x34 _x26 _x29)
  have h2 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h2)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h5 : ¬ p false 2 3 := fun t => c142 h h4 h0 h1 t _x16 h3
  have h6 : p true 2 3 := Classical.byContradiction (fun t => c12 h h5 t)
  have h7 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h8 : p false 0 2 := Classical.byContradiction (fun t => c10112 h t _x26 _x29)
  have h9 : p true 3 6 := Classical.byContradiction (fun t => c10020 h t _x26 _x29)
  have h10 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h11 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h12 : ¬ p false 5 6 := fun t => c10181 h t _x14 _x16 _x27 _x34 _x26 _x29
  have h13 : p true 5 6 := Classical.byContradiction (fun t => c21 h h12 t)
  have h14 : p false 0 3 := Classical.byContradiction (fun t => c10185 h t h12 _x14 _x16 h0 h1 h4 h7 _x26 _x29)
  have h15 : ¬ p false 0 4 := fun t => c4880 h _x14 t h14 h8 h0
  have h16 : ¬ p false 1 6 := fun t => c244 h h4 h14 _x16 h7 h1 t
  have h17 : ¬ p false 2 6 := fun t => c152 h h14 h0 h1 t h3 _x16
  have h18 : p true 0 4 := Classical.byContradiction (fun t => c4 h h15 t)
  have h19 : p true 1 6 := Classical.byContradiction (fun t => c11 h h16 t)
  have h20 : p true 2 6 := Classical.byContradiction (fun t => c15 h h17 t)
  have h21 : ¬ p true 0 2 := fun t => c633 h h18 t h6 h9 h13 h10
  have h22 : ¬ p true 3 4 := fun t => c597 h _x26 h18 t _x29 h19 h13
  have h23 : ¬ p true 0 3 := fun t => c561 h h18 t _x29 h19 h13 h10
  exact c4794 h h11 h21 h23 _x27 h2 h20 _x34 h9 h10 _x29 h22 _x26
theorem c10187 (_x42 : ¬ p true 5 6) (_x14 : p false 2 5) (_x16 : p false 3 4) (_x1 : p false 0 1) (_x7 : p false 1 2) (_x27 : ¬ p true 0 6) (_x13 : p false 2 4) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 2 := Classical.byContradiction (fun t => c10112 h t _x26 _x29)
  have h1 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h1)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h4 : ¬ p false 3 5 := fun t => c646 h h3 h0 _x14 t _x16 h2
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17 h h4 t)
  have h6 : ¬ p false 1 5 := fun t => c406 h h3 _x1 t _x14 _x13 h2
  have h7 : p true 1 5 := Classical.byContradiction (fun t => c10 h h6 t)
  have h8 : ¬ p false 2 3 := fun t => c142 h h3 _x1 _x7 t _x16 h2
  have h9 : p true 2 3 := Classical.byContradiction (fun t => c12 h h8 t)
  have h10 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h11 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h12 : ¬ p false 0 3 := fun t => c656 h t h0 _x14 h11 h2 _x16
  have h13 : ¬ p false 0 4 := fun t => c388 h t _x1 _x7 _x14 h11 h2
  have h14 : ¬ p false 1 4 := fun t => c394 h h3 _x1 t _x13 _x14 h11
  have h15 : p true 0 3 := Classical.byContradiction (fun t => c3 h h12 t)
  have h16 : ¬ p true 1 2 := fun t => c10126 h h12 h8 _x16 h11 _x1 t h3 _x13 _x26 _x29
  have h17 : p true 0 4 := Classical.byContradiction (fun t => c4 h h13 t)
  have h18 : p true 1 4 := Classical.byContradiction (fun t => c9 h h14 t)
  have h19 : ¬ p true 0 2 := fun t => c85 h h17 t h9 _x29 h7 h10
  exact c6915 h h1 _x42 h19 h16 h15 _x27 _x29 h5 _x26 h7 h18 h17 _x16
theorem c10188 (_x4 : p false 0 4) (_x3 : ¬ p false 0 3) (_x10 : ¬ p false 1 5) (_x14 : p false 2 5) (_x18 : ¬ p false 3 6) (_x12 : ¬ p false 2 3) (_x8 : ¬ p false 1 3) (_x1 : p false 0 1) (_x7 : p false 1 2) (_x6 : p false 0 6) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x20 : p false 4 6) (_x26 : p true 0 5) : False := by
  have h0 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h1 : ¬ p false 4 5 := fun t => c386 h _x6 _x1 _x7 _x14 t _x20
  have h2 : ¬ p false 5 6 := fun t => c388 h _x4 _x1 _x7 _x14 t _x20
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c1679 h _x3 _x8 _x12 _x18 t _x10 h1 h2)
  have h4 : ¬ p false 1 4 := fun t => c494 h _x6 h3 _x14 _x7 t _x20
  have h5 : ¬ p false 1 6 := fun t => c486 h h3 _x4 _x20 t _x7 _x14
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c9 h h4 t)
  have h7 : p true 1 6 := Classical.byContradiction (fun t => c11 h h5 t)
  exact c579 h _x26 h0 _x39 h7 h6 _x40
theorem c10189 (_x3 : ¬ p false 0 3) (_x42 : p true 5 6) (_x10 : ¬ p false 1 5) (_x14 : p false 2 5) (_x18 : ¬ p false 3 6) (_x12 : ¬ p false 2 3) (_x8 : ¬ p false 1 3) (_x1 : p false 0 1) (_x7 : p false 1 2) (_x6 : p false 0 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h0)
  have h2 : ¬ p false 4 5 := fun t => c386 h _x6 _x1 _x7 _x14 t h1
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c10112 h t _x26 _x29)
  have h4 : p true 3 6 := Classical.byContradiction (fun t => c10020 h t _x26 _x29)
  have h5 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h6 : ¬ p false 0 4 := fun t => c10188 h t _x3 _x10 _x14 _x18 _x12 _x8 _x1 _x7 _x6 h4 h5 h1 _x26
  have h7 : p true 0 4 := Classical.byContradiction (fun t => c4 h h6 t)
  have h8 : ¬ p true 1 4 := fun t => c589 h _x26 h7 t _x29 h4 _x42
  have h9 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h8)
  have h10 : ¬ p false 5 6 := fun t => c404 h h3 _x1 h9 h1 t _x14
  have h11 : ¬ p false 0 5 := fun t => c494 h _x6 t _x14 _x7 h9 h1
  exact c1679 h _x3 _x8 _x12 _x18 h11 _x10 h2 h10
theorem c10190 (_x16 : p false 3 4) (_x27 : ¬ p true 0 6) (_x34 : ¬ p true 2 4) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c10179 h t _x27 _x34 _x26 _x29)
  have h1 : p false 1 2 := Classical.byContradiction (fun t => c10146 h t _x27 _x34 _x26 _x29)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h4 : p false 0 2 := Classical.byContradiction (fun t => c10112 h t _x26 _x29)
  have h5 : p true 3 6 := Classical.byContradiction (fun t => c10020 h t _x26 _x29)
  have h6 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h7 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h8 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h7)
  have h9 : ¬ p false 1 3 := fun t => c190 h h2 h4 h1 t _x16 h8
  have h10 : ¬ p false 2 3 := fun t => c142 h h2 h0 h1 t _x16 h8
  have h11 : ¬ p false 3 6 := fun t => c146 h h2 h0 h1 h3 _x16 t
  have h12 : p true 2 3 := Classical.byContradiction (fun t => c12 h h10 t)
  have h13 : p false 2 5 := Classical.byContradiction (fun t => c10186 h t _x16 _x27 _x34 _x26 _x29)
  have h14 : ¬ p false 1 5 := fun t => c406 h h2 h0 t h13 h3 h8
  have h15 : p true 5 6 := Classical.byContradiction (fun t => c10187 h t h13 _x16 h0 h1 _x27 h3 _x26 _x29)
  have h16 : p false 0 3 := Classical.byContradiction (fun t => c10189 h t h15 h14 h13 h11 h10 h9 h0 h1 h2 _x26 _x29)
  have h17 : ¬ p false 0 4 := fun t => c4881 h t h16 h0 h4
  have h18 : ¬ p false 1 6 := fun t => c244 h h2 h16 _x16 h3 h1 t
  have h19 : p true 0 4 := Classical.byContradiction (fun t => c4 h h17 t)
  have h20 : p true 1 6 := Classical.byContradiction (fun t => c11 h h18 t)
  have h21 : ¬ p true 0 1 := fun t => c513 h h19 t _x29 h5 h15 h6
  have h22 : ¬ p true 0 2 := fun t => c633 h h19 t h12 h5 h15 h6
  have h23 : ¬ p true 1 4 := fun t => c589 h _x26 h19 t _x29 h5 h15
  have h24 : ¬ p true 0 3 := fun t => c561 h h19 t _x29 h20 h15 h6
  have h25 : ¬ p true 3 4 := fun t => c597 h _x26 h19 t _x29 h20 h15
  exact c1055 h h21 h22 h24 _x27 h23 _x34 h25 h7
theorem c10191 (_x21 : p false 5 6) (_x3 : ¬ p false 0 3) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x16 : ¬ p false 3 4) (_x1 : p false 0 1) (_x7 : p false 1 2) (_x6 : p false 0 6) (_x13 : p false 2 4) (_x2 : p false 0 2) (_x20 : p false 4 6) : False := by
  have h0 : ¬ p false 0 5 := fun t => c384 h t _x1 _x7 _x13 _x20 _x21
  have h1 : ¬ p false 4 5 := fun t => c382 h _x6 _x1 _x7 _x13 t _x21
  have h2 : ¬ p false 1 5 := fun t => c416 h _x2 _x1 t _x21 _x20 _x13
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c1671 h _x3 _x12 _x16 t h0 h2 _x14 h1)
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c1686 h _x3 t _x12 _x16 h0 h2 _x14 h1)
  exact c164 h _x2 _x1 h4 h3 _x20 _x13
theorem c10192 (_x15 : p false 2 6) (_x18 : ¬ p false 3 6) (_x9 : p false 1 4) (_x4 : p false 0 4) (_x21 : ¬ p false 5 6) (_x3 : ¬ p false 0 3) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x16 : ¬ p false 3 4) (_x1 : p false 0 1) (_x7 : p false 1 2) (_x6 : p false 0 6) (_x2 : p false 0 2) (_x20 : p false 4 6) : False := by
  have h0 : p false 0 5 := Classical.byContradiction (fun t => c6363 h _x21 t _x18 _x16 _x1 _x15 _x20 _x3 _x14 _x12 _x2)
  have h1 : ¬ p false 1 5 := fun t => c488 h h0 _x4 _x20 _x15 _x7 t
  have h2 : ¬ p false 4 5 := fun t => c498 h _x6 h0 t _x9 _x7 _x15
  exact c1667 h _x3 _x12 _x16 _x18 h1 _x14 h2 _x21
theorem c10193 (_x19 : p false 4 5) (_x11 : p false 1 6) (_x18 : ¬ p false 3 6) (_x9 : p false 1 4) (_x21 : ¬ p false 5 6) (_x24 : p true 0 3) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x16 : ¬ p false 3 4) (_x7 : p false 1 2) (_x6 : p false 0 6) (_x13 : p false 2 4) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 2 := Classical.byContradiction (fun t => c10112 h t _x26 _x29)
  have h1 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h1)
  have h3 : ¬ p false 1 5 := fun t => c8873 h _x24 _x13 _x9 _x6 h0 t _x19 _x26 _x29
  have h4 : ¬ p false 0 5 := fun t => c438 h t h0 _x7 _x11 h2 _x19
  exact c9605 h _x12 _x16 _x18 h4 _x21 h3 _x7 _x14 _x13 _x6 h2
theorem c10194 (_x9 : p false 1 4) (_x4 : p false 0 4) (_x3 : ¬ p false 0 3) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x16 : ¬ p false 3 4) (_x1 : p false 0 1) (_x7 : p false 1 2) (_x6 : p false 0 6) (_x13 : p false 2 4) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h0)
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c10112 h t _x26 _x29)
  have h3 : ¬ p false 5 6 := fun t => c10191 h t _x3 _x12 _x14 _x16 _x1 _x7 _x6 _x13 h2 h1
  have h4 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h5 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h6 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h7 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h8 : ¬ p false 3 6 := fun t => c9770 h _x4 _x14 _x9 _x1 _x7 _x3 h2 _x6 t _x26 _x29
  have h9 : ¬ p false 2 6 := fun t => c10192 h t h8 _x9 _x4 h3 _x3 _x12 _x14 _x16 _x1 _x7 _x6 h2 h1
  have h10 : p true 2 6 := Classical.byContradiction (fun t => c15 h h9 t)
  have h11 : ¬ p true 1 6 := fun t => c807 h t _x29 h6 h7 h5 h10
  have h12 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h11)
  have h13 : ¬ p false 4 5 := fun t => c10193 h t h12 h8 _x9 h3 h4 _x12 _x14 _x16 _x7 _x6 _x13 _x26 _x29
  have h14 : p false 0 5 := Classical.byContradiction (fun t => c1668 h _x3 _x12 _x16 h8 t _x14 h13 h3)
  have h15 : p false 1 5 := Classical.byContradiction (fun t => c1667 h _x3 _x12 _x16 h8 t _x14 h13 h3)
  exact c490 h _x6 h14 h15 _x7 _x13 h1
theorem c10195 (_x4 : p false 0 4) (_x3 : ¬ p false 0 3) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x16 : ¬ p false 3 4) (_x1 : p false 0 1) (_x7 : p false 1 2) (_x6 : p false 0 6) (_x13 : p false 2 4) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h0)
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c10112 h t _x26 _x29)
  have h3 : ¬ p false 5 6 := fun t => c10191 h t _x3 _x12 _x14 _x16 _x1 _x7 _x6 _x13 h2 h1
  have h4 : p true 5 6 := Classical.byContradiction (fun t => c21 h h3 t)
  have h5 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h6 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h7 : p true 3 6 := Classical.byContradiction (fun t => c10020 h t _x26 _x29)
  have h8 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h9 : ¬ p false 1 4 := fun t => c10194 h t _x4 _x3 _x12 _x14 _x16 _x1 _x7 _x6 _x13 _x26 _x29
  have h10 : p true 1 4 := Classical.byContradiction (fun t => c9 h h9 t)
  have h11 : ¬ p true 2 6 := fun t => c801 h h10 _x29 h5 t h4 h8
  have h12 : ¬ p false 3 6 := fun t => c9776 h _x4 _x14 _x13 h10 _x1 _x7 _x3 h2 _x6 t h1
  have h13 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h11)
  have h14 : p false 0 5 := Classical.byContradiction (fun t => c6363 h h3 t h12 _x16 _x1 h13 h1 _x3 _x14 _x12 h2)
  exact c7946 h h8 h3 _x4 h5 h6 h13 h1 h2 h14 h7 _x7 _x13 _x6 h10
theorem c10196 (_x3 : ¬ p false 0 3) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x16 : ¬ p false 3 4) (_x1 : p false 0 1) (_x7 : p false 1 2) (_x6 : p false 0 6) (_x13 : p false 2 4) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c10112 h t _x26 _x29)
  have h3 : p true 3 6 := Classical.byContradiction (fun t => c10020 h t _x26 _x29)
  have h4 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h4)
  have h6 : ¬ p false 5 6 := fun t => c10191 h t _x3 _x12 _x14 _x16 _x1 _x7 _x6 _x13 h2 h5
  have h7 : p true 5 6 := Classical.byContradiction (fun t => c21 h h6 t)
  have h8 : ¬ p false 0 4 := fun t => c10195 h t _x3 _x12 _x14 _x16 _x1 _x7 _x6 _x13 _x26 _x29
  have h9 : p true 0 4 := Classical.byContradiction (fun t => c4 h h8 t)
  have h10 : ¬ p true 1 4 := fun t => c589 h _x26 h9 t _x29 h3 h7
  have h11 : ¬ p true 1 6 := fun t => c597 h _x26 h9 h1 _x29 t h7
  have h12 : ¬ p true 2 6 := fun t => c717 h _x26 h9 h1 h0 t h7
  have h13 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h10)
  have h14 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h11)
  have h15 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h12)
  have h16 : p false 1 3 := Classical.byContradiction (fun t => c9769 h _x13 h6 h5 h14 t _x14 _x12 _x16 _x7 _x3 h2 _x6)
  have h17 : ¬ p false 3 6 := fun t => c164 h h2 _x1 h16 t h5 _x13
  have h18 : ¬ p false 0 5 := fun t => c6362 h t h17 _x16 h14 _x13 h13 _x1 _x7 h15 h5 _x3 _x14 _x12 h2
  exact c6363 h h6 h18 h17 _x16 _x1 h15 h5 _x3 _x14 _x12 h2
theorem c10197 (_x21 : p false 5 6) (_x18 : ¬ p false 3 6) (_x8 : ¬ p false 1 3) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x16 : ¬ p false 3 4) (_x1 : p false 0 1) (_x7 : p false 1 2) (_x6 : p false 0 6) (_x13 : p false 2 4) (_x2 : p false 0 2) (_x20 : p false 4 6) : False := by
  have h0 : ¬ p false 0 5 := fun t => c384 h t _x1 _x7 _x13 _x20 _x21
  have h1 : ¬ p false 4 5 := fun t => c382 h _x6 _x1 _x7 _x13 t _x21
  have h2 : ¬ p false 1 5 := fun t => c416 h _x2 _x1 t _x21 _x20 _x13
  exact c1666 h _x8 _x12 _x16 _x18 h0 h2 _x14 h1
theorem c10198 (_x5 : ¬ p false 0 5) (_x11 : p false 1 6) (_x21 : ¬ p false 5 6) (_x18 : ¬ p false 3 6) (_x8 : ¬ p false 1 3) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x16 : ¬ p false 3 4) (_x7 : p false 1 2) (_x6 : p false 0 6) (_x13 : p false 2 4) (_x2 : p false 0 2) (_x20 : p false 4 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c9605 h _x12 _x16 _x18 _x5 _x21 t _x7 _x14 _x13 _x6 _x20)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c1663 h _x8 _x12 _x16 _x18 _x5 _x14 t _x21)
  exact c446 h _x6 _x2 _x13 h1 h0 _x11
theorem c10199 (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x16 : ¬ p false 3 4) (_x1 : p false 0 1) (_x7 : p false 1 2) (_x6 : p false 0 6) (_x13 : p false 2 4) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c10112 h t _x26 _x29)
  have h3 : p true 3 6 := Classical.byContradiction (fun t => c10020 h t _x26 _x29)
  have h4 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h4)
  have h6 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h7 : p false 0 3 := Classical.byContradiction (fun t => c10196 h t _x12 _x14 _x16 _x1 _x7 _x6 _x13 _x26 _x29)
  have h8 : ¬ p false 0 4 := fun t => c4880 h _x14 t h7 h2 _x1
  have h9 : ¬ p false 1 3 := fun t => c226 h _x6 h7 t _x7 _x13 h5
  have h10 : ¬ p false 3 6 := fun t => c148 h h7 _x1 _x7 _x13 h5 t
  have h11 : p true 0 4 := Classical.byContradiction (fun t => c4 h h8 t)
  have h12 : ¬ p true 2 6 := fun t => c721 h _x26 h11 h1 h3 t h0
  have h13 : ¬ p true 1 4 := fun t => c133 h _x26 h11 t _x29 h6 h0
  have h14 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h12)
  have h15 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h13)
  have h16 : ¬ p false 5 6 := fun t => c10197 h t h10 h9 _x12 _x14 _x16 _x1 _x7 _x6 _x13 h2 h5
  have h17 : p true 5 6 := Classical.byContradiction (fun t => c21 h h16 t)
  have h18 : ¬ p true 1 6 := fun t => c597 h _x26 h11 h1 _x29 t h17
  have h19 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h18)
  have h20 : p false 0 5 := Classical.byContradiction (fun t => c10198 h t h19 h16 h10 h9 _x12 _x14 _x16 _x7 _x6 _x13 h2 h5)
  have h21 : ¬ p false 1 5 := fun t => c490 h _x6 h20 t _x7 _x13 h5
  have h22 : ¬ p false 4 5 := fun t => c458 h h20 h2 h14 h19 h15 t
  exact c1662 h h9 _x12 _x16 h10 h21 _x14 h22 h16
theorem c10200 (_x21 : p false 5 6) (_x3 : ¬ p false 0 3) (_x14 : ¬ p false 2 5) (_x27 : ¬ p true 0 6) (_x34 : ¬ p true 2 4) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h1 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h1)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h5 : p false 0 1 := Classical.byContradiction (fun t => c10179 h t _x27 _x34 _x26 _x29)
  have h6 : p false 1 2 := Classical.byContradiction (fun t => c10146 h t _x27 _x34 _x26 _x29)
  have h7 : ¬ p false 3 4 := fun t => c10190 h t _x27 _x34 _x26 _x29
  have h8 : p false 2 3 := Classical.byContradiction (fun t => c10199 h t _x14 h7 h5 h6 h3 h4 _x26 _x29)
  have h9 : ¬ p false 1 3 := fun t => c154 h h3 h5 t h8 h4 h2
  have h10 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h11 : p false 0 2 := Classical.byContradiction (fun t => c10112 h t _x26 _x29)
  have h12 : p true 3 6 := Classical.byContradiction (fun t => c10020 h t _x26 _x29)
  have h13 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h14 : ¬ p false 0 5 := fun t => c384 h t h5 h6 h4 h2 _x21
  have h15 : ¬ p false 4 5 := fun t => c382 h h3 h5 h6 h4 t _x21
  have h16 : ¬ p false 1 5 := fun t => c416 h h11 h5 t _x21 h2 h4
  have h17 : ¬ p false 3 5 := fun t => c262 h h3 h5 h6 h8 t _x21
  have h18 : p false 3 6 := Classical.byContradiction (fun t => c1676 h _x3 h9 h7 t h14 h16 _x14 h15)
  have h19 : p true 3 5 := Classical.byContradiction (fun t => c17 h h17 t)
  have h20 : ¬ p false 1 4 := fun t => c166 h h3 h5 t h4 h8 h18
  have h21 : ¬ p false 0 4 := fun t => c144 h t h5 h6 h8 h18 h2
  have h22 : ¬ p true 0 2 := fun t => c5792 h h8 _x29 h19 t
  have h23 : p true 1 4 := Classical.byContradiction (fun t => c9 h h20 t)
  have h24 : ¬ p true 1 2 := fun t => c7932 h t _x29 h20 h17
  have h25 : p true 0 4 := Classical.byContradiction (fun t => c4 h h21 t)
  have h26 : ¬ p true 5 6 := fun t => c589 h _x26 h25 h23 _x29 h12 t
  have h27 : ¬ p true 1 6 := fun t => c579 h _x26 h0 h12 t h23 h13
  have h28 : p true 2 3 := Classical.byContradiction (fun t => c1609 h h22 h24 t _x34 _x27 h27 h1 h26)
  exact c133 h _x26 h25 h23 _x29 h28 h10
theorem c10201 (_x5 : ¬ p false 0 5) (_x18 : ¬ p false 3 6) (_x21 : ¬ p false 5 6) (_x3 : ¬ p false 0 3) (_x8 : ¬ p false 1 3) (_x14 : ¬ p false 2 5) (_x16 : ¬ p false 3 4) (_x1 : p false 0 1) (_x7 : p false 1 2) (_x6 : p false 0 6) (_x2 : p false 0 2) (_x20 : p false 4 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c5475 h _x5 t _x21 _x8 _x16 _x3 _x6 _x18 _x20 _x1 _x7)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c1673 h _x3 _x8 _x16 _x18 _x5 _x14 t _x21)
  exact c434 h _x6 _x2 _x7 h0 h1 _x20
theorem c10202 (_x18 : ¬ p false 3 6) (_x21 : ¬ p false 5 6) (_x3 : ¬ p false 0 3) (_x14 : ¬ p false 2 5) (_x16 : ¬ p false 3 4) (_x1 : p false 0 1) (_x7 : p false 1 2) (_x6 : p false 0 6) (_x13 : p false 2 4) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h1 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h1)
  have h3 : p false 2 3 := Classical.byContradiction (fun t => c10199 h t _x14 _x16 _x1 _x7 _x6 _x13 _x26 _x29)
  have h4 : ¬ p false 1 3 := fun t => c154 h _x6 _x1 t h3 _x13 h2
  have h5 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h6 : p false 0 2 := Classical.byContradiction (fun t => c10112 h t _x26 _x29)
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c10201 h t _x18 _x21 _x3 h4 _x14 _x16 _x1 _x7 _x6 h6 h2)
  have h8 : ¬ p false 1 5 := fun t => c490 h _x6 h7 t _x7 _x13 h2
  have h9 : p false 4 5 := Classical.byContradiction (fun t => c1672 h _x3 h4 _x16 _x18 h8 _x14 t _x21)
  have h10 : ¬ p false 1 6 := fun t => c438 h h7 h6 _x7 t h2 h9
  have h11 : ¬ p false 2 6 := fun t => c390 h h7 _x1 _x7 t h2 h9
  have h12 : p true 1 6 := Classical.byContradiction (fun t => c11 h h10 t)
  have h13 : p true 2 6 := Classical.byContradiction (fun t => c15 h h11 t)
  exact c353 h _x26 h0 _x29 h12 h13 h5
theorem c10203 (_x3 : ¬ p false 0 3) (_x14 : ¬ p false 2 5) (_x27 : ¬ p true 0 6) (_x34 : ¬ p true 2 4) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h2 : p false 1 2 := Classical.byContradiction (fun t => c10146 h t _x27 _x34 _x26 _x29)
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c10179 h t _x27 _x34 _x26 _x29)
  have h4 : ¬ p false 3 4 := fun t => c10190 h t _x27 _x34 _x26 _x29
  have h5 : p false 2 3 := Classical.byContradiction (fun t => c10199 h t _x14 h4 h3 h2 h1 h0 _x26 _x29)
  have h6 : p true 3 6 := Classical.byContradiction (fun t => c10020 h t _x26 _x29)
  have h7 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h8 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h7)
  have h9 : ¬ p false 5 6 := fun t => c10200 h t _x3 _x14 _x27 _x34 _x26 _x29
  have h10 : p true 5 6 := Classical.byContradiction (fun t => c21 h h9 t)
  have h11 : p false 3 6 := Classical.byContradiction (fun t => c10202 h t h9 _x3 _x14 h4 h3 h2 h1 h0 _x26 _x29)
  have h12 : ¬ p false 1 4 := fun t => c166 h h1 h3 t h0 h5 h11
  have h13 : ¬ p false 0 4 := fun t => c144 h t h3 h2 h5 h11 h8
  have h14 : p true 1 4 := Classical.byContradiction (fun t => c9 h h12 t)
  have h15 : p true 0 4 := Classical.byContradiction (fun t => c4 h h13 t)
  exact c589 h _x26 h15 h14 _x29 h6 h10
theorem c10204 (_x14 : ¬ p false 2 5) (_x27 : ¬ p true 0 6) (_x34 : ¬ p true 2 4) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 3 4 := fun t => c10190 h t _x27 _x34 _x26 _x29
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c16 h h0 t)
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c10179 h t _x27 _x34 _x26 _x29)
  have h3 : p false 1 2 := Classical.byContradiction (fun t => c10146 h t _x27 _x34 _x26 _x29)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h5 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h6 : p false 0 2 := Classical.byContradiction (fun t => c10112 h t _x26 _x29)
  have h7 : p true 3 6 := Classical.byContradiction (fun t => c10020 h t _x26 _x29)
  have h8 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h9 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h8)
  have h10 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h11 : p false 2 3 := Classical.byContradiction (fun t => c10199 h t _x14 h0 h2 h3 h4 h5 _x26 _x29)
  have h12 : p false 0 3 := Classical.byContradiction (fun t => c10203 h t _x14 _x27 _x34 _x26 _x29)
  have h13 : ¬ p false 0 4 := fun t => c4880 h _x14 t h12 h6 h2
  have h14 : ¬ p false 1 6 := fun t => c186 h h12 h2 t h9 h5 h11
  have h15 : ¬ p false 1 4 := fun t => c234 h h4 h12 h11 h3 t h9
  have h16 : p true 0 4 := Classical.byContradiction (fun t => c4 h h13 t)
  have h17 : p true 1 6 := Classical.byContradiction (fun t => c11 h h14 t)
  have h18 : p true 1 4 := Classical.byContradiction (fun t => c9 h h15 t)
  have h19 : ¬ p true 2 6 := fun t => c721 h _x26 h16 h1 h7 t h10
  have h20 : ¬ p true 5 6 := fun t => c597 h _x26 h16 h1 _x29 h17 t
  have h21 : ¬ p true 3 5 := fun t => c7874 h h2 _x26 h9 h6 h11 h7 h12 h5 h18 t
  have h22 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h19)
  have h23 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h20)
  have h24 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h21)
  exact c272 h h12 h2 h3 h22 h23 h24
theorem c10205 (_x21 : p false 5 6) (_x33 : p true 2 3) (_x27 : ¬ p true 0 6) (_x34 : ¬ p true 2 4) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c10179 h t _x27 _x34 _x26 _x29)
  have h3 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h3)
  have h5 : p false 2 5 := Classical.byContradiction (fun t => c10204 h t _x27 _x34 _x26 _x29)
  have h6 : ¬ p false 1 5 := fun t => c406 h h1 h2 t h5 h0 h4
  have h7 : p true 1 5 := Classical.byContradiction (fun t => c10 h h6 t)
  have h8 : ¬ p false 3 4 := fun t => c10190 h t _x27 _x34 _x26 _x29
  have h9 : p true 3 4 := Classical.byContradiction (fun t => c16 h h8 t)
  have h10 : p false 1 2 := Classical.byContradiction (fun t => c10146 h t _x27 _x34 _x26 _x29)
  have h11 : p true 3 6 := Classical.byContradiction (fun t => c10020 h t _x26 _x29)
  have h12 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h13 : ¬ p false 0 4 := fun t => c388 h t h2 h10 h5 _x21 h4
  have h14 : ¬ p false 1 4 := fun t => c394 h h1 h2 t h0 h5 _x21
  have h15 : p true 0 4 := Classical.byContradiction (fun t => c4 h h13 t)
  have h16 : p true 1 4 := Classical.byContradiction (fun t => c9 h h14 t)
  have h17 : ¬ p true 1 2 := fun t => c141 h _x26 h15 h9 _x33 t h7
  have h18 : ¬ p true 0 2 := fun t => c85 h h15 t _x33 _x29 h7 h12
  have h19 : ¬ p true 1 6 := fun t => c601 h _x26 h15 h9 h11 t h7
  have h20 : ¬ p true 5 6 := fun t => c589 h _x26 h15 h16 _x29 h11 t
  have h21 : ¬ p true 2 5 := fun t => c133 h _x26 h15 h16 _x29 _x33 t
  exact c1599 h h18 h17 _x34 h21 _x27 h19 h3 h20
theorem c10206 (_x5 : ¬ p false 0 5) (_x3 : ¬ p false 0 3) (_x21 : ¬ p false 5 6) (_x12 : ¬ p false 2 3) (_x19 : ¬ p false 4 5) (_x10 : ¬ p false 1 5) (_x16 : ¬ p false 3 4) (_x1 : p false 0 1) (_x13 : p false 2 4) (_x2 : p false 0 2) (_x20 : p false 4 6) : False := by
  have h0 : p false 3 6 := Classical.byContradiction (fun t => c1669 h _x3 _x12 _x16 t _x5 _x10 _x19 _x21)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c1684 h _x3 t _x12 _x16 _x5 _x10 _x19 _x21)
  exact c164 h _x2 _x1 h1 h0 _x20 _x13
theorem c10207 (_x3 : ¬ p false 0 3) (_x21 : ¬ p false 5 6) (_x12 : ¬ p false 2 3) (_x14 : p false 2 5) (_x16 : ¬ p false 3 4) (_x1 : p false 0 1) (_x7 : p false 1 2) (_x6 : p false 0 6) (_x13 : p false 2 4) (_x2 : p false 0 2) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x20 : p false 4 6) (_x26 : p true 0 5) : False := by
  have h0 : ¬ p false 4 5 := fun t => c386 h _x6 _x1 _x7 _x14 t _x20
  have h1 : ¬ p false 1 5 := fun t => c406 h _x6 _x1 t _x14 _x13 _x20
  have h2 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c10206 h t _x3 _x21 _x12 h0 h1 _x16 _x1 _x13 _x2 _x20)
  have h4 : ¬ p false 1 4 := fun t => c494 h _x6 h3 _x14 _x7 t _x20
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c9 h h4 t)
  have h6 : ¬ p true 1 6 := fun t => c579 h _x26 h2 _x39 t h5 _x40
  have h7 : ¬ p false 1 6 := fun t => c422 h h3 _x1 t _x20 _x13 _x14
  exact c11 h h7 h6
theorem c10208 (_x12 : ¬ p false 2 3) (_x27 : ¬ p true 0 6) (_x34 : ¬ p true 2 4) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c10179 h t _x27 _x34 _x26 _x29)
  have h3 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h3)
  have h5 : p false 2 5 := Classical.byContradiction (fun t => c10204 h t _x27 _x34 _x26 _x29)
  have h6 : ¬ p false 1 5 := fun t => c406 h h1 h2 t h5 h0 h4
  have h7 : p true 1 5 := Classical.byContradiction (fun t => c10 h h6 t)
  have h8 : p false 1 2 := Classical.byContradiction (fun t => c10146 h t _x27 _x34 _x26 _x29)
  have h9 : ¬ p false 4 5 := fun t => c386 h h1 h2 h8 h5 t h4
  have h10 : ¬ p false 3 4 := fun t => c10190 h t _x27 _x34 _x26 _x29
  have h11 : p true 3 4 := Classical.byContradiction (fun t => c16 h h10 t)
  have h12 : p false 0 2 := Classical.byContradiction (fun t => c10112 h t _x26 _x29)
  have h13 : p true 3 6 := Classical.byContradiction (fun t => c10020 h t _x26 _x29)
  have h14 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h15 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h16 : ¬ p false 5 6 := fun t => c10205 h t h15 _x27 _x34 _x26 _x29
  have h17 : p false 0 3 := Classical.byContradiction (fun t => c10207 h t h16 _x12 h5 h10 h2 h8 h1 h0 h12 h13 h14 h4 _x26)
  have h18 : ¬ p false 0 4 := fun t => c4881 h t h17 h2 h12
  have h19 : ¬ p false 1 3 := fun t => c226 h h1 h17 t h8 h0 h4
  have h20 : ¬ p false 3 6 := fun t => c148 h h17 h2 h8 h0 h4 t
  have h21 : p true 0 4 := Classical.byContradiction (fun t => c4 h h18 t)
  have h22 : p false 0 5 := Classical.byContradiction (fun t => c1664 h h19 _x12 h10 h20 t h6 h9 h16)
  have h23 : ¬ p true 1 6 := fun t => c601 h _x26 h21 h11 h13 t h7
  have h24 : ¬ p false 1 6 := fun t => c422 h h22 h2 t h4 h0 h5
  exact c11 h h24 h23
theorem c10209 (_x21 : p false 5 6) (_x24 : p true 0 3) (_x27 : ¬ p true 0 6) (_x34 : ¬ p true 2 4) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 3 := Classical.byContradiction (fun t => c10208 h t _x27 _x34 _x26 _x29)
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c10179 h t _x27 _x34 _x26 _x29)
  have h4 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h4)
  have h6 : p false 2 5 := Classical.byContradiction (fun t => c10204 h t _x27 _x34 _x26 _x29)
  have h7 : ¬ p false 1 5 := fun t => c406 h h2 h3 t h6 h1 h5
  have h8 : p true 1 5 := Classical.byContradiction (fun t => c10 h h7 t)
  have h9 : ¬ p false 3 4 := fun t => c10190 h t _x27 _x34 _x26 _x29
  have h10 : p true 3 4 := Classical.byContradiction (fun t => c16 h h9 t)
  have h11 : p false 1 2 := Classical.byContradiction (fun t => c10146 h t _x27 _x34 _x26 _x29)
  have h12 : p true 3 6 := Classical.byContradiction (fun t => c10020 h t _x26 _x29)
  have h13 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h14 : ¬ p false 0 4 := fun t => c388 h t h3 h11 h6 _x21 h5
  have h15 : ¬ p false 1 4 := fun t => c394 h h2 h3 t h1 h6 _x21
  have h16 : ¬ p false 3 5 := fun t => c262 h h2 h3 h11 h0 t _x21
  have h17 : ¬ p true 2 3 := fun t => c10205 h _x21 t _x27 _x34 _x26 _x29
  have h18 : p true 0 4 := Classical.byContradiction (fun t => c4 h h14 t)
  have h19 : p true 1 4 := Classical.byContradiction (fun t => c9 h h15 t)
  have h20 : ¬ p true 1 2 := fun t => c7932 h t _x29 h15 h16
  have h21 : p true 2 5 := Classical.byContradiction (fun t => c5502 h h10 _x26 _x21 h17 h20 h18 h8 _x34 t h4 h13 h3 _x24 _x29)
  have h22 : ¬ p true 0 2 := fun t => c99 h h18 t h21 h8 _x29 h10
  have h23 : p true 5 6 := Classical.byContradiction (fun t => c6913 h _x34 h13 h17 h4 t h22 h20 _x24 _x27 h8 h18)
  exact c589 h _x26 h18 h19 _x29 h12 h23
theorem c10210 (_x5 : p false 0 5) (_x24 : p true 0 3) (_x14 : p false 2 5) (_x1 : p false 0 1) (_x7 : p false 1 2) (_x6 : p false 0 6) (_x13 : p false 2 4) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x20 : p false 4 6) (_x26 : p true 0 5) : False := by
  have h0 : ¬ p false 1 4 := fun t => c494 h _x6 _x5 _x14 _x7 t _x20
  have h1 : ¬ p false 1 6 := fun t => c422 h _x5 _x1 t _x20 _x13 _x14
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c9 h h0 t)
  have h3 : p true 1 6 := Classical.byContradiction (fun t => c11 h h1 t)
  exact c579 h _x26 _x24 _x39 h3 h2 _x40
theorem c10211 (_x3 : ¬ p false 0 3) (_x27 : ¬ p true 0 6) (_x34 : ¬ p true 2 4) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h0)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h4 : p false 0 1 := Classical.byContradiction (fun t => c10179 h t _x27 _x34 _x26 _x29)
  have h5 : p false 2 3 := Classical.byContradiction (fun t => c10208 h t _x27 _x34 _x26 _x29)
  have h6 : ¬ p false 1 3 := fun t => c154 h h2 h4 t h5 h3 h1
  have h7 : p false 1 2 := Classical.byContradiction (fun t => c10146 h t _x27 _x34 _x26 _x29)
  have h8 : p false 2 5 := Classical.byContradiction (fun t => c10204 h t _x27 _x34 _x26 _x29)
  have h9 : ¬ p false 4 5 := fun t => c386 h h2 h4 h7 h8 t h1
  have h10 : ¬ p false 1 5 := fun t => c406 h h2 h4 t h8 h3 h1
  have h11 : ¬ p false 3 4 := fun t => c10190 h t _x27 _x34 _x26 _x29
  have h12 : p true 3 6 := Classical.byContradiction (fun t => c10020 h t _x26 _x29)
  have h13 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h14 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h15 : ¬ p false 5 6 := fun t => c10209 h t h14 _x27 _x34 _x26 _x29
  have h16 : p true 5 6 := Classical.byContradiction (fun t => c21 h h15 t)
  have h17 : ¬ p false 0 5 := fun t => c10210 h t h14 h8 h4 h7 h2 h3 h12 h13 h1 _x26
  have h18 : p false 3 6 := Classical.byContradiction (fun t => c1674 h _x3 h6 h11 t h17 h10 h9 h15)
  have h19 : ¬ p false 1 4 := fun t => c166 h h2 h4 t h3 h5 h18
  have h20 : ¬ p false 0 4 := fun t => c144 h t h4 h7 h5 h18 h1
  have h21 : p true 1 4 := Classical.byContradiction (fun t => c9 h h19 t)
  have h22 : p true 0 4 := Classical.byContradiction (fun t => c4 h h20 t)
  exact c589 h _x26 h22 h21 _x29 h12 h16
theorem c10212 (_x27 : ¬ p true 0 6) (_x34 : ¬ p true 2 4) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c10112 h t _x26 _x29)
  have h2 : p true 3 6 := Classical.byContradiction (fun t => c10020 h t _x26 _x29)
  have h3 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h3)
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h6 : p false 0 1 := Classical.byContradiction (fun t => c10179 h t _x27 _x34 _x26 _x29)
  have h7 : ¬ p false 3 4 := fun t => c10190 h t _x27 _x34 _x26 _x29
  have h8 : p true 3 4 := Classical.byContradiction (fun t => c16 h h7 t)
  have h9 : p false 2 5 := Classical.byContradiction (fun t => c10204 h t _x27 _x34 _x26 _x29)
  have h10 : ¬ p false 1 5 := fun t => c406 h h5 h6 t h9 h0 h4
  have h11 : p true 1 5 := Classical.byContradiction (fun t => c10 h h10 t)
  have h12 : p false 2 3 := Classical.byContradiction (fun t => c10208 h t _x27 _x34 _x26 _x29)
  have h13 : p false 0 3 := Classical.byContradiction (fun t => c10211 h t _x27 _x34 _x26 _x29)
  have h14 : ¬ p false 0 4 := fun t => c4881 h t h13 h6 h1
  have h15 : ¬ p false 1 6 := fun t => c186 h h13 h6 t h4 h0 h12
  have h16 : p true 0 4 := Classical.byContradiction (fun t => c4 h h14 t)
  have h17 : p true 1 6 := Classical.byContradiction (fun t => c11 h h15 t)
  exact c601 h _x26 h16 h8 h2 h17 h11
theorem c10213 (_x12 : ¬ p false 2 3) (_x6 : p false 0 6) (_x14 : ¬ p false 2 5) (_x22 : p true 0 1) (_x34 : ¬ p true 2 4) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c10212 h t _x34 _x26 _x29)
  have h1 : p true 3 6 := Classical.byContradiction (fun t => c10020 h t _x26 _x29)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : ¬ p true 1 2 := fun t => c375 h h0 _x26 h2 t _x29 h1
  have h4 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h3)
  have h5 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h6 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h7 : ¬ p false 3 4 := fun t => c10180 h _x22 _x14 _x12 t h4 _x6 h5 _x26 _x29
  have h8 : ¬ p true 5 6 := fun t => c275 h h0 _x22 _x29 h6 h2 t
  have h9 : ¬ p false 5 6 := fun t => c10157 h _x12 _x14 h7 t _x22 h4 _x6 h5 _x26 _x29
  exact c21 h h9 h8
theorem c10214 (_x16 : p false 3 4) (_x12 : p false 2 3) (_x6 : p false 0 6) (_x35 : p true 2 5) (_x1 : ¬ p false 0 1) (_x34 : ¬ p true 2 4) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c10212 h t _x34 _x26 _x29)
  have h1 : p true 3 6 := Classical.byContradiction (fun t => c10020 h t _x26 _x29)
  have h2 : ¬ p true 1 2 := fun t => c375 h h0 _x26 _x35 t _x29 h1
  have h3 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h2)
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h5 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h6 : ¬ p true 1 4 := fun t => c619 h h0 _x26 h5 t _x29 h1
  have h7 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h6)
  have h8 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h9 : p false 0 2 := Classical.byContradiction (fun t => c10112 h t _x26 _x29)
  have h10 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h11 : ¬ p true 5 6 := fun t => c10173 h _x16 t _x1 h3 _x6 h8 _x26 _x29
  have h12 : ¬ p false 1 6 := fun t => c206 h _x6 h9 _x12 _x16 h7 t
  have h13 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h11)
  have h14 : p true 1 6 := Classical.byContradiction (fun t => c11 h h12 t)
  have h15 : ¬ p false 3 5 := fun t => c634 h _x6 h9 h8 _x16 t h13
  have h16 : ¬ p true 2 3 := fun t => c377 h h0 _x26 _x35 t _x29 h14
  have h17 : p true 3 5 := Classical.byContradiction (fun t => c17 h h15 t)
  have h18 : p true 0 2 := Classical.byContradiction (fun t => c6535 h h5 h10 h2 h14 h16 h6 _x26 h4 t h17 h0 _x29)
  exact c335 h h0 h18 _x35 h17 _x29 h14
theorem c10215 (_x6 : p false 0 6) (_x14 : ¬ p false 2 5) (_x1 : ¬ p false 0 1) (_x34 : ¬ p true 2 4) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h3 : p true 3 6 := Classical.byContradiction (fun t => c10020 h t _x26 _x29)
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c10212 h t _x34 _x26 _x29)
  have h5 : ¬ p true 1 4 := fun t => c619 h h4 _x26 h2 t _x29 h3
  have h6 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h5)
  have h7 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h8 : p false 0 2 := Classical.byContradiction (fun t => c10112 h t _x26 _x29)
  have h9 : p false 2 3 := Classical.byContradiction (fun t => c10213 h t _x6 _x14 h1 _x34 _x26 _x29)
  have h10 : ¬ p false 3 4 := fun t => c10214 h t h9 _x6 h0 _x1 _x34 _x26 _x29
  have h11 : p true 3 4 := Classical.byContradiction (fun t => c16 h h10 t)
  have h12 : ¬ p true 5 6 := fun t => c503 h h4 h1 _x29 h11 h2 t
  have h13 : ¬ p true 1 5 := fun t => c531 h h4 h1 t h2 h11 h3
  have h14 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h12)
  have h15 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h13)
  exact c442 h _x6 h8 h7 h6 h15 h14
theorem c10216 (_x33 : p true 2 3) (_x35 : p true 2 5) (_x22 : p true 0 1) (_x27 : p true 0 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 6 := Classical.byContradiction (fun t => c10020 h t _x26 _x29)
  have h1 : ¬ p true 1 2 := fun t => c375 h _x27 _x26 _x35 t _x29 h0
  have h2 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h1)
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c10112 h t _x26 _x29)
  have h4 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h5 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h5)
  have h7 : ¬ p true 0 4 := fun t => c723 h _x27 t h4 _x35 _x33 h0
  have h8 : ¬ p true 1 5 := fun t => c287 h _x27 _x22 t _x35 _x33 h0
  have h9 : ¬ p true 5 6 := fun t => c275 h _x27 _x22 _x29 _x33 _x35 t
  have h10 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h7)
  have h11 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h8)
  have h12 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h9)
  exact c436 h h10 h3 h2 h11 h12 h6
theorem c10217 (_x14 : ¬ p false 2 5) (_x1 : ¬ p false 0 1) (_x34 : ¬ p true 2 4) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h2 : p true 3 6 := Classical.byContradiction (fun t => c10020 h t _x26 _x29)
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c10212 h t _x34 _x26 _x29)
  have h4 : ¬ p true 1 4 := fun t => c619 h h3 _x26 h1 t _x29 h2
  have h5 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h4)
  have h6 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h6)
  have h8 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h9 : ¬ p true 1 2 := fun t => c375 h h3 _x26 h8 t _x29 h2
  have h10 : ¬ p true 2 6 := fun t => c283 h _x26 h0 _x29 h2 t h8
  have h11 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h9)
  have h12 : ¬ p false 0 6 := fun t => c10215 h t _x14 _x1 _x34 _x26 _x29
  have h13 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t h12 _x29)
  have h14 : ¬ p true 2 3 := fun t => c10216 h t h8 h0 h3 _x26 _x29
  have h15 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h14)
  have h16 : ¬ p false 5 6 := fun t => c748 h h5 h11 h15 h13 t h7
  have h17 : p true 5 6 := Classical.byContradiction (fun t => c21 h h16 t)
  have h18 : ¬ p true 3 4 := fun t => c503 h h3 h0 _x29 t h1 h17
  have h19 : ¬ p true 0 4 := fun t => c513 h t h0 _x29 h2 h17 h1
  have h20 : ¬ p true 0 2 := fun t => c285 h t h0 _x29 h2 h17 h8
  exact c1505 h h20 h9 h14 h10 h19 h4 h18 h6
theorem c10218 (_x6 : p false 0 6) (_x33 : p true 2 3) (_x1 : ¬ p false 0 1) (_x34 : ¬ p true 2 4) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 5 := Classical.byContradiction (fun t => c10217 h t _x1 _x34 _x26 _x29)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h3 : p true 3 6 := Classical.byContradiction (fun t => c10020 h t _x26 _x29)
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c10212 h t _x34 _x26 _x29)
  have h5 : ¬ p true 1 4 := fun t => c619 h h4 _x26 h2 t _x29 h3
  have h6 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h5)
  have h7 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h8 : p false 0 2 := Classical.byContradiction (fun t => c10112 h t _x26 _x29)
  have h9 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h10 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h9)
  have h11 : ¬ p false 1 5 := fun t => c450 h _x6 h8 h0 t h6 h10
  have h12 : p true 1 5 := Classical.byContradiction (fun t => c10 h h11 t)
  have h13 : ¬ p true 3 4 := fun t => c531 h h4 h1 h12 h2 t h3
  have h14 : ¬ p true 0 4 := fun t => c603 h h4 t h2 h12 _x29 h3
  have h15 : ¬ p true 1 2 := fun t => c371 h h4 _x26 h12 t _x33 h3
  have h16 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h13)
  have h17 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h14)
  have h18 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h15)
  have h19 : ¬ p true 5 6 := fun t => c10173 h h16 t _x1 h18 _x6 h7 _x26 _x29
  have h20 : ¬ p false 5 6 := fun t => c466 h _x6 h17 h6 h18 h0 t
  exact c21 h h20 h19
theorem c10219 (_x28 : p true 1 2) (_x33 : p true 2 3) (_x1 : ¬ p false 0 1) (_x34 : ¬ p true 2 4) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 0 6 := fun t => c10218 h t _x33 _x1 _x34 _x26 _x29
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t h0 _x29)
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c10212 h t _x34 _x26 _x29)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h4 : ¬ p true 2 5 := fun t => c10216 h _x33 t h3 h2 _x26 _x29
  have h5 : p false 2 5 := Classical.byContradiction (fun t => c10217 h t _x1 _x34 _x26 _x29)
  have h6 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h7 : p true 3 6 := Classical.byContradiction (fun t => c10020 h t _x26 _x29)
  have h8 : ¬ p true 1 4 := fun t => c619 h h2 _x26 h6 t _x29 h7
  have h9 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h8)
  have h10 : p false 0 2 := Classical.byContradiction (fun t => c10112 h t _x26 _x29)
  have h11 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h12 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h11)
  have h13 : ¬ p true 5 6 := fun t => c265 h _x26 h3 _x28 _x33 h7 t
  have h14 : ¬ p true 1 5 := fun t => c371 h h2 _x26 t _x28 _x33 h7
  have h15 : ¬ p true 2 6 := fun t => c8886 h _x28 h8 h4 h13 t _x34 h2 h14 _x26 _x29
  have h16 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h15)
  have h17 : ¬ p false 1 3 := fun t => c812 h h9 t h1 h5 h16 h12
  exact c8897 h h13 h8 h17 h9 h16 _x1 _x34 h1 h0 h10 h14 h11 _x26
theorem c10220 (_x16 : p false 3 4) (_x21 : p false 5 6) (_x33 : p true 2 3) (_x1 : ¬ p false 0 1) (_x34 : ¬ p true 2 4) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 1 2 := fun t => c10219 h t _x33 _x1 _x34 _x26 _x29
  have h1 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h0)
  have h2 : ¬ p false 0 6 := fun t => c10218 h t _x33 _x1 _x34 _x26 _x29
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t h2 _x29)
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c10212 h t _x34 _x26 _x29)
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h6 : ¬ p true 2 5 := fun t => c10216 h _x33 t h5 h4 _x26 _x29
  have h7 : p false 2 5 := Classical.byContradiction (fun t => c10217 h t _x1 _x34 _x26 _x29)
  have h8 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h9 : p true 3 6 := Classical.byContradiction (fun t => c10020 h t _x26 _x29)
  have h10 : ¬ p true 1 4 := fun t => c619 h h4 _x26 h8 t _x29 h9
  have h11 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h10)
  have h12 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h13 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h12)
  have h14 : ¬ p false 1 6 := fun t => c766 h t h1 h7 h3 _x16 h13
  have h15 : ¬ p false 2 6 := fun t => c786 h h11 h1 t _x21 h3 _x16
  have h16 : p true 1 6 := Classical.byContradiction (fun t => c11 h h14 t)
  have h17 : p true 2 6 := Classical.byContradiction (fun t => c15 h h15 t)
  have h18 : ¬ p true 3 4 := fun t => c539 h _x26 h5 h16 h9 t h8
  have h19 : ¬ p true 1 5 := fun t => c373 h h4 _x26 t _x29 _x33 h17
  have h20 : ¬ p true 5 6 := fun t => c277 h _x26 h5 _x29 _x33 h17 t
  have h21 : ¬ p true 3 5 := fun t => c299 h _x26 h5 h16 h17 _x33 t
  exact c1787 h h10 _x34 h18 h12 h19 h6 h21 h20
theorem c10221 (_x21 : p false 5 6) (_x12 : ¬ p false 2 3) (_x1 : ¬ p false 0 1) (_x34 : ¬ p true 2 4) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 5 := Classical.byContradiction (fun t => c10217 h t _x1 _x34 _x26 _x29)
  have h1 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h1)
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h4 : ¬ p false 0 6 := fun t => c10218 h t h3 _x1 _x34 _x26 _x29
  have h5 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t h4 _x29)
  have h6 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h7 : p true 3 6 := Classical.byContradiction (fun t => c10020 h t _x26 _x29)
  have h8 : p true 0 6 := Classical.byContradiction (fun t => c10212 h t _x34 _x26 _x29)
  have h9 : ¬ p true 1 4 := fun t => c619 h h8 _x26 h6 t _x29 h7
  have h10 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h9)
  have h11 : ¬ p true 1 2 := fun t => c10219 h t h3 _x1 _x34 _x26 _x29
  have h12 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h11)
  have h13 : ¬ p false 3 6 := fun t => c768 h h10 h12 h0 h5 t h2
  have h14 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h15 : p false 0 2 := Classical.byContradiction (fun t => c10112 h t _x26 _x29)
  have h16 : ¬ p false 0 5 := fun t => c432 h t h15 h12 h10 h2 _x21
  have h17 : ¬ p false 1 3 := fun t => c764 h t h12 h14 h2 _x21 h5
  have h18 : ¬ p false 3 4 := fun t => c10220 h t _x21 h3 _x1 _x34 _x26 _x29
  have h19 : p true 3 4 := Classical.byContradiction (fun t => c16 h h18 t)
  have h20 : p false 0 4 := Classical.byContradiction (fun t => c970 h _x1 t h16 h4 h17 _x12 h18 h13)
  have h21 : ¬ p true 1 6 := fun t => c621 h h8 _x26 h6 h19 _x29 t
  have h22 : ¬ p false 1 6 := fun t => c456 h h20 h15 h0 _x21 t h10
  exact c11 h h22 h21
theorem c10222 (_x12 : ¬ p false 2 3) (_x1 : ¬ p false 0 1) (_x34 : ¬ p true 2 4) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 5 := Classical.byContradiction (fun t => c10217 h t _x1 _x34 _x26 _x29)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h3 : p true 3 6 := Classical.byContradiction (fun t => c10020 h t _x26 _x29)
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c10212 h t _x34 _x26 _x29)
  have h5 : ¬ p true 1 4 := fun t => c619 h h4 _x26 h2 t _x29 h3
  have h6 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h6)
  have h8 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h9 : ¬ p true 2 5 := fun t => c10216 h h8 t h1 h4 _x26 _x29
  have h10 : ¬ p false 0 6 := fun t => c10218 h t h8 _x1 _x34 _x26 _x29
  have h11 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t h10 _x29)
  have h12 : ¬ p true 1 2 := fun t => c10219 h t h8 _x1 _x34 _x26 _x29
  have h13 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h12)
  have h14 : ¬ p false 5 6 := fun t => c10221 h t _x12 _x1 _x34 _x26 _x29
  have h15 : p true 5 6 := Classical.byContradiction (fun t => c21 h h14 t)
  have h16 : ¬ p true 3 4 := fun t => c503 h h4 h1 _x29 t h2 h15
  have h17 : ¬ p true 0 4 := fun t => c513 h t h1 _x29 h3 h15 h2
  have h18 : ¬ p true 2 6 := fun t => c277 h _x26 h1 _x29 h8 t h15
  have h19 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h16)
  have h20 : p true 0 2 := Classical.byContradiction (fun t => c1500 h t h12 h9 h18 h17 h5 h16 h6)
  have h21 : ¬ p false 1 6 := fun t => c766 h t h13 h0 h11 h19 h7
  have h22 : ¬ p true 1 6 := fun t => c325 h _x26 h20 h8 _x29 t h15
  exact c11 h h21 h22
theorem c10223 (_x6 : p false 0 6) (_x33 : ¬ p true 2 3) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) (_x14 : p false 2 5) (_x1 : ¬ p false 0 1) (_x27 : p true 0 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 6 := Classical.byContradiction (fun t => c10020 h t _x26 _x29)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : ¬ p true 2 5 := fun t => c375 h _x27 _x26 t h1 _x29 h0
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h4 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h5 : ¬ p true 1 4 := fun t => c619 h _x27 _x26 h4 t _x29 h0
  have h6 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h5)
  have h7 : p false 0 2 := Classical.byContradiction (fun t => c10112 h t _x26 _x29)
  have h8 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h9 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h8)
  have h10 : ¬ p false 1 5 := fun t => c450 h _x6 h7 _x14 t h6 h9
  have h11 : ¬ p false 1 3 := fun t => c202 h _x6 h7 _x12 t h6 h9
  have h12 : p true 1 5 := Classical.byContradiction (fun t => c10 h h10 t)
  have h13 : ¬ p true 3 4 := fun t => c531 h _x27 h3 h12 h4 t h0
  have h14 : ¬ p true 0 4 := fun t => c603 h _x27 t h4 h12 _x29 h0
  have h15 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h13)
  have h16 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h14)
  have h17 : ¬ p false 1 6 := fun t => c206 h _x6 h7 _x12 h15 h6 t
  have h18 : ¬ p false 0 5 := fun t => c730 h _x6 t _x14 _x12 h15 h9
  have h19 : ¬ p false 3 5 := fun t => c646 h _x6 h7 _x14 t h15 h9
  have h20 : ¬ p false 5 6 := fun t => c714 h _x6 h16 h15 _x12 _x14 t
  have h21 : p true 1 6 := Classical.byContradiction (fun t => c11 h h17 t)
  have h22 : p false 4 5 := Classical.byContradiction (fun t => c1328 h _x1 _x7 h11 h17 h18 h19 t h20)
  have h23 : p true 3 5 := Classical.byContradiction (fun t => c17 h h19 t)
  have h24 : ¬ p true 0 2 := fun t => c5621 h h1 h6 _x27 h12 h22 _x12 _x29 t h23
  have h25 : ¬ p true 2 6 := fun t => c379 h _x27 _x26 h23 _x29 h1 t
  exact c6417 h h8 h2 h21 h13 h25 h5 _x33 h24 h23 _x27 _x29
theorem c10224 (_x21 : p false 5 6) (_x7 : ¬ p false 1 2) (_x1 : ¬ p false 0 1) (_x34 : ¬ p true 2 4) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c10212 h t _x34 _x26 _x29)
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c10217 h t _x1 _x34 _x26 _x29)
  have h2 : p false 2 3 := Classical.byContradiction (fun t => c10222 h t _x1 _x34 _x26 _x29)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : ¬ p true 2 3 := fun t => c10219 h h3 t _x1 _x34 _x26 _x29
  have h5 : ¬ p false 0 6 := fun t => c10223 h t h4 _x7 h2 h1 _x1 h0 _x26 _x29
  have h6 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t h5 _x29)
  have h7 : p true 3 6 := Classical.byContradiction (fun t => c10020 h t _x26 _x29)
  have h8 : ¬ p true 2 5 := fun t => c375 h h0 _x26 t h3 _x29 h7
  have h9 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h10 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h11 : ¬ p true 1 4 := fun t => c619 h h0 _x26 h10 t _x29 h7
  have h12 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h11)
  have h13 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h14 : p false 0 2 := Classical.byContradiction (fun t => c10112 h t _x26 _x29)
  have h15 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h16 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h15)
  have h17 : ¬ p false 1 6 := fun t => c826 h t h12 h13 h2 h6 _x21
  have h18 : ¬ p false 0 4 := fun t => c628 h t h14 h2 h6 _x21 h16
  have h19 : p true 1 6 := Classical.byContradiction (fun t => c11 h h17 t)
  have h20 : p true 0 4 := Classical.byContradiction (fun t => c4 h h18 t)
  have h21 : ¬ p true 3 4 := fun t => c539 h _x26 h9 h19 h7 t h10
  have h22 : ¬ p true 1 5 := fun t => c603 h h0 h20 h10 t _x29 h7
  have h23 : ¬ p true 3 5 := fun t => c605 h h0 h20 h10 t _x29 h19
  have h24 : ¬ p true 5 6 := fun t => c513 h h20 h9 _x29 h7 t h10
  exact c1787 h h11 _x34 h21 h15 h22 h8 h23 h24
theorem c10225 (_x7 : ¬ p false 1 2) (_x1 : ¬ p false 0 1) (_x34 : ¬ p true 2 4) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 3 := Classical.byContradiction (fun t => c10222 h t _x1 _x34 _x26 _x29)
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c10217 h t _x1 _x34 _x26 _x29)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h4 : p true 3 6 := Classical.byContradiction (fun t => c10020 h t _x26 _x29)
  have h5 : p true 0 6 := Classical.byContradiction (fun t => c10212 h t _x34 _x26 _x29)
  have h6 : ¬ p true 1 4 := fun t => c619 h h5 _x26 h3 t _x29 h4
  have h7 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h6)
  have h8 : p false 0 2 := Classical.byContradiction (fun t => c10112 h t _x26 _x29)
  have h9 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h10 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h9)
  have h11 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h12 : ¬ p true 2 5 := fun t => c375 h h5 _x26 t h11 _x29 h4
  have h13 : ¬ p true 2 3 := fun t => c10219 h h11 t _x1 _x34 _x26 _x29
  have h14 : ¬ p false 0 6 := fun t => c10223 h t h13 _x7 h0 h1 _x1 h5 _x26 _x29
  have h15 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t h14 _x29)
  have h16 : ¬ p false 5 6 := fun t => c10224 h t _x7 _x1 _x34 _x26 _x29
  have h17 : p true 5 6 := Classical.byContradiction (fun t => c21 h h16 t)
  have h18 : ¬ p true 3 4 := fun t => c503 h h5 h2 _x29 t h3 h17
  have h19 : ¬ p true 0 4 := fun t => c513 h t h2 _x29 h4 h17 h3
  have h20 : ¬ p true 0 2 := fun t => c313 h _x26 t h11 _x29 h4 h17
  have h21 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h19)
  have h22 : p true 2 6 := Classical.byContradiction (fun t => c1495 h h20 h13 h12 t h19 h6 h18 h9)
  have h23 : ¬ p false 1 5 := fun t => c88 h h21 h8 h0 h15 t h7
  have h24 : ¬ p false 1 3 := fun t => c102 h h21 h8 h1 h15 t h7
  have h25 : ¬ p false 3 6 := fun t => c648 h h21 h8 h1 h15 t h10
  have h26 : ¬ p true 0 3 := fun t => c349 h _x26 t _x29 h11 h22 h17
  have h27 : p false 2 6 := Classical.byContradiction (fun t => c1380 h _x1 _x7 h24 h23 h14 t h25 h16)
  have h28 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h26)
  exact c692 h h21 h28 h15 h1 h27 h10
theorem c10226 (_x21 : p false 5 6) (_x7 : p false 1 2) (_x12 : p false 2 3) (_x14 : p false 2 5) (_x27 : p true 0 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h1 : p true 3 6 := Classical.byContradiction (fun t => c10020 h t _x26 _x29)
  have h2 : ¬ p true 1 4 := fun t => c619 h _x27 _x26 h0 t _x29 h1
  have h3 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h2)
  have h4 : p false 0 2 := Classical.byContradiction (fun t => c10112 h t _x26 _x29)
  have h5 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h5)
  have h7 : ¬ p false 3 5 := fun t => c748 h h3 _x7 _x12 t _x21 h6
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6727 h h7 t _x29)
  have h9 : ¬ p false 1 5 := fun t => c450 h h8 h4 _x14 t h3 h6
  have h10 : ¬ p false 0 4 := fun t => c466 h h8 t h3 _x7 _x14 _x21
  have h11 : p true 1 5 := Classical.byContradiction (fun t => c10 h h9 t)
  have h12 : p true 0 4 := Classical.byContradiction (fun t => c4 h h10 t)
  exact c603 h _x27 h12 h0 h11 _x29 h1
theorem c10227 (_x33 : p true 2 3) (_x1 : ¬ p false 0 1) (_x34 : ¬ p true 2 4) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c10212 h t _x34 _x26 _x29)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c10217 h t _x1 _x34 _x26 _x29)
  have h4 : p false 2 3 := Classical.byContradiction (fun t => c10222 h t _x1 _x34 _x26 _x29)
  have h5 : p false 1 2 := Classical.byContradiction (fun t => c10225 h t _x1 _x34 _x26 _x29)
  have h6 : ¬ p false 5 6 := fun t => c10226 h t h5 h4 h3 h0 _x26 _x29
  have h7 : p true 5 6 := Classical.byContradiction (fun t => c21 h h6 t)
  have h8 : ¬ p true 3 4 := fun t => c503 h h0 h2 _x29 t h1 h7
  have h9 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h8)
  have h10 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h11 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h10)
  have h12 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h13 : ¬ p false 0 6 := fun t => c10173 h h9 h7 _x1 h5 t h12 _x26 _x29
  have h14 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t h13 _x29)
  have h15 : ¬ p false 1 6 := fun t => c766 h t h5 h3 h14 h9 h11
  have h16 : p true 1 6 := Classical.byContradiction (fun t => c11 h h15 t)
  have h17 : p true 3 6 := Classical.byContradiction (fun t => c10020 h t _x26 _x29)
  have h18 : ¬ p true 0 4 := fun t => c513 h t h2 _x29 h17 h7 h1
  have h19 : ¬ p true 1 4 := fun t => c619 h h0 _x26 h1 t _x29 h17
  have h20 : ¬ p true 2 5 := fun t => c10216 h _x33 t h2 h0 _x26 _x29
  have h21 : ¬ p true 1 2 := fun t => c10219 h t _x33 _x1 _x34 _x26 _x29
  have h22 : ¬ p true 2 6 := fun t => c277 h _x26 h2 _x29 _x33 t h7
  have h23 : ¬ p true 0 2 := fun t => c325 h _x26 t _x33 _x29 h16 h7
  exact c1500 h h23 h21 h20 h22 h18 h19 h8 h10
theorem c10228 (_x35 : p true 2 5) (_x33 : ¬ p true 2 3) (_x42 : p true 5 6) (_x22 : p true 0 1) (_x27 : p true 0 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 6 := Classical.byContradiction (fun t => c10020 h t _x26 _x29)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h2 : ¬ p true 0 4 := fun t => c513 h t _x22 _x29 h0 _x42 h1
  have h3 : ¬ p true 3 4 := fun t => c503 h _x27 _x22 _x29 t h1 _x42
  have h4 : ¬ p true 1 4 := fun t => c619 h _x27 _x26 h1 t _x29 h0
  have h5 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h6 : ¬ p true 1 2 := fun t => c375 h _x27 _x26 _x35 t _x29 h0
  have h7 : ¬ p true 2 6 := fun t => c283 h _x26 _x22 _x29 h0 t _x35
  have h8 : ¬ p true 0 2 := fun t => c285 h t _x22 _x29 h0 _x42 _x35
  exact c1505 h h8 h6 _x33 h7 h2 h4 h3 h5
theorem c10229 (_x36 : ¬ p true 2 6) (_x35 : ¬ p true 2 5) (_x33 : ¬ p true 2 3) (_x25 : ¬ p true 0 4) (_x37 : ¬ p true 3 4) (_x42 : p true 5 6) (_x30 : ¬ p true 1 4) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 6 := Classical.byContradiction (fun t => c10020 h t _x26 _x29)
  have h1 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c1495 h t _x33 _x35 _x36 _x25 _x30 _x37 h1)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c1490 h t _x33 _x35 _x36 _x25 _x30 _x37 h1)
  exact c313 h _x26 h2 h3 _x29 h0 _x42
theorem c10230 (_x1 : ¬ p false 0 1) (_x34 : ¬ p true 2 4) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h1 : p true 3 6 := Classical.byContradiction (fun t => c10020 h t _x26 _x29)
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c10212 h t _x34 _x26 _x29)
  have h3 : ¬ p true 1 4 := fun t => c619 h h2 _x26 h0 t _x29 h1
  have h4 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h3)
  have h5 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h6 : p false 0 2 := Classical.byContradiction (fun t => c10112 h t _x26 _x29)
  have h7 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h8 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h9 : p false 2 5 := Classical.byContradiction (fun t => c10217 h t _x1 _x34 _x26 _x29)
  have h10 : p false 2 3 := Classical.byContradiction (fun t => c10222 h t _x1 _x34 _x26 _x29)
  have h11 : p false 1 2 := Classical.byContradiction (fun t => c10225 h t _x1 _x34 _x26 _x29)
  have h12 : ¬ p false 5 6 := fun t => c10226 h t h11 h10 h9 h2 _x26 _x29
  have h13 : p true 5 6 := Classical.byContradiction (fun t => c21 h h12 t)
  have h14 : ¬ p true 3 4 := fun t => c503 h h2 h8 _x29 t h0 h13
  have h15 : ¬ p true 0 4 := fun t => c513 h t h8 _x29 h1 h13 h0
  have h16 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h14)
  have h17 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h15)
  have h18 : ¬ p false 0 6 := fun t => c10173 h h16 h13 _x1 h11 t h5 _x26 _x29
  have h19 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t h18 _x29)
  have h20 : ¬ p false 1 5 := fun t => c88 h h17 h6 h10 h19 t h4
  have h21 : ¬ p false 0 3 := fun t => c128 h h17 t h19 h9 h11 h4
  have h22 : p true 1 5 := Classical.byContradiction (fun t => c10 h h20 t)
  have h23 : p true 0 3 := Classical.byContradiction (fun t => c3 h h21 t)
  have h24 : ¬ p true 2 3 := fun t => c10227 h t _x1 _x34 _x26 _x29
  have h25 : ¬ p true 2 5 := fun t => c10228 h t h24 h13 h8 h2 _x26 _x29
  have h26 : p true 2 6 := Classical.byContradiction (fun t => c10229 h t h25 h24 h15 h14 h13 h3 _x26 _x29)
  have h27 : ¬ p true 1 2 := fun t => c349 h _x26 h23 _x29 t h26 h13
  have h28 : ¬ p true 0 2 := fun t => c343 h _x26 t h26 h1 _x29 h22
  exact c1510 h h28 h27 h24 h25 h15 h3 h14 h7
theorem c10231 (_x21 : p false 5 6) (_x14 : ¬ p false 2 5) (_x12 : ¬ p false 2 3) (_x34 : ¬ p true 2 4) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c10230 h t _x34 _x26 _x29)
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c10112 h t _x26 _x29)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h3 : p true 3 6 := Classical.byContradiction (fun t => c10020 h t _x26 _x29)
  have h4 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h5 : p true 0 6 := Classical.byContradiction (fun t => c10212 h t _x34 _x26 _x29)
  have h6 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h7 : ¬ p true 0 4 := fun t => c723 h h5 t h2 h6 h4 h3
  have h8 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h7)
  have h9 : ¬ p false 0 3 := fun t => c4881 h h8 t h0 h1
  have h10 : ¬ p true 1 6 := fun t => c377 h h5 _x26 h6 h4 _x29 t
  have h11 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h10)
  have h12 : ¬ p true 1 2 := fun t => c375 h h5 _x26 h6 t _x29 h3
  have h13 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h12)
  have h14 : ¬ p true 1 4 := fun t => c619 h h5 _x26 h2 t _x29 h3
  have h15 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h14)
  have h16 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h17 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h18 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h17)
  have h19 : ¬ p false 1 5 := fun t => c416 h h1 h0 t _x21 h18 h16
  have h20 : p true 1 5 := Classical.byContradiction (fun t => c10 h h19 t)
  have h21 : ¬ p true 2 6 := fun t => c373 h h5 _x26 h20 _x29 h4 t
  have h22 : ¬ p true 0 2 := fun t => c331 h h5 t h6 h20 _x29 h3
  have h23 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h21)
  have h24 : p false 3 5 := Classical.byContradiction (fun t => c6375 h h12 h21 h9 h2 _x14 _x12 h22 t h5 _x29)
  have h25 : ¬ p false 3 4 := fun t => c786 h h15 h13 h23 _x21 h24 t
  exact c6364 h h8 h25 h1 h11 h16 h15 h0 h13 h23 h18 h9 _x14 _x12
theorem c10232 (_x14 : ¬ p false 2 5) (_x12 : ¬ p false 2 3) (_x34 : ¬ p true 2 4) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c10230 h t _x34 _x26 _x29)
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c10212 h t _x34 _x26 _x29)
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c10112 h t _x26 _x29)
  have h4 : p true 3 6 := Classical.byContradiction (fun t => c10020 h t _x26 _x29)
  have h5 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h6 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h7 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h8 : ¬ p true 1 2 := fun t => c375 h h2 _x26 h7 t _x29 h4
  have h9 : ¬ p true 0 1 := fun t => c10216 h h0 h7 t h2 _x26 _x29
  have h10 : ¬ p true 1 6 := fun t => c377 h h2 _x26 h7 h0 _x29 t
  have h11 : ¬ p true 0 4 := fun t => c723 h h2 t h5 h7 h0 h4
  have h12 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h11)
  have h13 : ¬ p false 0 3 := fun t => c4881 h h12 t h1 h3
  have h14 : ¬ p false 5 6 := fun t => c10231 h t _x14 _x12 _x34 _x26 _x29
  have h15 : p true 5 6 := Classical.byContradiction (fun t => c21 h h14 t)
  have h16 : ¬ p false 2 6 := fun t => c6367 h h15 h8 t h13 h5 _x14 _x12 h3 h2 _x29
  have h17 : p true 2 6 := Classical.byContradiction (fun t => c15 h h16 t)
  have h18 : ¬ p true 1 5 := fun t => c373 h h2 _x26 t _x29 h0 h17
  have h19 : ¬ p true 3 4 := fun t => c741 h h2 _x26 h5 t h0 h17
  exact c1300 h h9 h8 h18 h10 h11 _x34 h19 h6
theorem c10233 (_x28 : p true 1 2) (_x12 : ¬ p false 2 3) (_x34 : ¬ p true 2 4) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c10230 h t _x34 _x26 _x29)
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c10112 h t _x26 _x29)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h3 : p true 3 6 := Classical.byContradiction (fun t => c10020 h t _x26 _x29)
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c10212 h t _x34 _x26 _x29)
  have h5 : ¬ p true 1 4 := fun t => c619 h h4 _x26 h2 t _x29 h3
  have h6 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h5)
  have h7 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h8 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h7)
  have h9 : p false 2 5 := Classical.byContradiction (fun t => c10232 h t _x12 _x34 _x26 _x29)
  have h10 : ¬ p false 5 6 := fun t => c404 h h1 h0 h6 h8 t h9
  have h11 : p true 5 6 := Classical.byContradiction (fun t => c21 h h10 t)
  have h12 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h13 : ¬ p true 2 5 := fun t => c375 h h4 _x26 t _x28 _x29 h3
  have h14 : ¬ p true 0 1 := fun t => c265 h _x26 t _x28 h12 h3 h11
  have h15 : ¬ p true 1 5 := fun t => c371 h h4 _x26 t _x28 h12 h3
  have h16 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h15)
  have h17 : ¬ p true 3 4 := fun t => c4602 h h2 h13 _x28 h15 h4 h3 h14 h11 _x29 _x34 t _x26
  have h18 : ¬ p false 0 6 := fun t => c450 h t h1 h9 h16 h6 h8
  have h19 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h17)
  have h20 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t h18 _x29)
  exact c52 h h1 h0 h6 h19 h20 h9
theorem c10234 (_x35 : p true 2 5) (_x12 : ¬ p false 2 3) (_x34 : ¬ p true 2 4) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 1 2 := fun t => c10233 h t _x12 _x34 _x26 _x29
  have h1 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h0)
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c10230 h t _x34 _x26 _x29)
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c10112 h t _x26 _x29)
  have h4 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h5 : p true 3 6 := Classical.byContradiction (fun t => c10020 h t _x26 _x29)
  have h6 : p true 0 6 := Classical.byContradiction (fun t => c10212 h t _x34 _x26 _x29)
  have h7 : ¬ p true 1 4 := fun t => c619 h h6 _x26 h4 t _x29 h5
  have h8 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h7)
  have h9 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h10 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h9)
  have h11 : p false 2 5 := Classical.byContradiction (fun t => c10232 h t _x12 _x34 _x26 _x29)
  have h12 : ¬ p false 5 6 := fun t => c404 h h3 h2 h8 h10 t h11
  have h13 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h14 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h15 : ¬ p true 1 6 := fun t => c377 h h6 _x26 _x35 h13 _x29 t
  have h16 : ¬ p true 0 4 := fun t => c723 h h6 t h4 _x35 h13 h5
  have h17 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h15)
  have h18 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h16)
  have h19 : ¬ p false 0 5 := fun t => c422 h t h2 h17 h10 h14 h11
  have h20 : ¬ p false 4 5 := fun t => c424 h h3 h2 h17 h10 t h11
  have h21 : ¬ p false 0 3 := fun t => c4881 h h18 t h2 h3
  have h22 : ¬ p false 1 5 := fun t => c452 h h18 h3 h11 t h17 h10
  have h23 : p false 3 4 := Classical.byContradiction (fun t => c10206 h h19 h21 h12 _x12 h20 h22 t h2 h14 h3 h10)
  have h24 : ¬ p false 3 5 := fun t => c52 h h3 h2 h8 h23 t h11
  have h25 : ¬ p false 3 6 := fun t => c184 h h3 h2 h17 t h23 h14
  have h26 : p false 0 6 := Classical.byContradiction (fun t => c6727 h h24 t _x29)
  have h27 : p false 1 3 := Classical.byContradiction (fun t => c1679 h h21 t _x12 h25 h19 h22 h20 h12)
  exact c190 h h26 h3 h1 h27 h23 h10
theorem c10235 (_x6 : p false 0 6) (_x12 : ¬ p false 2 3) (_x34 : ¬ p true 2 4) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 2 5 := fun t => c10234 h t _x12 _x34 _x26 _x29
  have h1 : ¬ p true 1 2 := fun t => c10233 h t _x12 _x34 _x26 _x29
  have h2 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h1)
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c10230 h t _x34 _x26 _x29)
  have h4 : p false 0 2 := Classical.byContradiction (fun t => c10112 h t _x26 _x29)
  have h5 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h6 : p true 3 6 := Classical.byContradiction (fun t => c10020 h t _x26 _x29)
  have h7 : p true 0 6 := Classical.byContradiction (fun t => c10212 h t _x34 _x26 _x29)
  have h8 : ¬ p true 1 4 := fun t => c619 h h7 _x26 h5 t _x29 h6
  have h9 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h8)
  have h10 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h11 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h10)
  have h12 : p false 2 5 := Classical.byContradiction (fun t => c10232 h t _x12 _x34 _x26 _x29)
  have h13 : ¬ p false 5 6 := fun t => c404 h h4 h3 h9 h11 t h12
  have h14 : p true 5 6 := Classical.byContradiction (fun t => c21 h h13 t)
  have h15 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h16 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h17 : ¬ p false 1 5 := fun t => c450 h _x6 h4 h12 t h9 h11
  have h18 : ¬ p false 4 5 := fun t => c386 h _x6 h3 h2 h12 t h11
  have h19 : p true 1 5 := Classical.byContradiction (fun t => c10 h h17 t)
  have h20 : ¬ p true 0 4 := fun t => c603 h h7 t h5 h19 _x29 h6
  have h21 : ¬ p true 2 6 := fun t => c373 h h7 _x26 h19 _x29 h15 t
  have h22 : ¬ p true 0 2 := fun t => c323 h h7 t h15 _x29 h19 h14
  have h23 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h20)
  have h24 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h21)
  have h25 : p true 3 4 := Classical.byContradiction (fun t => c1500 h h22 h1 h0 h21 h20 h8 t h10)
  have h26 : ¬ p false 0 3 := fun t => c4881 h h23 t h3 h4
  have h27 : ¬ p true 1 6 := fun t => c621 h h7 _x26 h5 h25 _x29 t
  have h28 : p false 3 4 := Classical.byContradiction (fun t => c10207 h h26 h13 _x12 h12 t h3 h2 _x6 h16 h4 h6 h5 h11 _x26)
  have h29 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h27)
  exact c10099 h h28 h18 h17 h24 h29 h23 _x12 h9 h3 _x6 h13 h16 h2
theorem c10236 (_x12 : ¬ p false 2 3) (_x34 : ¬ p true 2 4) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c10230 h t _x34 _x26 _x29)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h2 : p true 3 6 := Classical.byContradiction (fun t => c10020 h t _x26 _x29)
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c10212 h t _x34 _x26 _x29)
  have h4 : ¬ p true 1 4 := fun t => c619 h h3 _x26 h1 t _x29 h2
  have h5 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h4)
  have h6 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h7 : p false 0 2 := Classical.byContradiction (fun t => c10112 h t _x26 _x29)
  have h8 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h9 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h8)
  have h10 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h11 : p false 2 5 := Classical.byContradiction (fun t => c10232 h t _x12 _x34 _x26 _x29)
  have h12 : ¬ p false 5 6 := fun t => c404 h h7 h0 h5 h9 t h11
  have h13 : p true 5 6 := Classical.byContradiction (fun t => c21 h h12 t)
  have h14 : ¬ p true 1 2 := fun t => c10233 h t _x12 _x34 _x26 _x29
  have h15 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h14)
  have h16 : ¬ p true 2 5 := fun t => c10234 h t _x12 _x34 _x26 _x29
  have h17 : ¬ p false 0 6 := fun t => c10235 h t _x12 _x34 _x26 _x29
  have h18 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t h17 _x29)
  have h19 : ¬ p false 0 3 := fun t => c48 h t h0 h5 h6 h11 h18
  have h20 : ¬ p false 3 4 := fun t => c52 h h7 h0 h5 t h18 h11
  have h21 : ¬ p false 3 6 := fun t => c768 h h5 h15 h11 h18 t h9
  have h22 : p true 3 4 := Classical.byContradiction (fun t => c16 h h20 t)
  have h23 : ¬ p true 0 1 := fun t => c503 h h3 t _x29 h22 h1 h13
  have h24 : ¬ p true 1 6 := fun t => c621 h h3 _x26 h1 h22 _x29 t
  have h25 : ¬ p true 0 2 := fun t => c623 h h3 t h10 h22 h1 h13
  have h26 : ¬ p true 2 6 := fun t => c741 h h3 _x26 h1 h22 h10 t
  have h27 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h24)
  have h28 : p true 1 5 := Classical.byContradiction (fun t => c1193 h h23 h4 t h24 h25 _x34 h16 h26)
  have h29 : ¬ p false 0 5 := fun t => c422 h t h0 h27 h9 h6 h11
  have h30 : ¬ p false 4 5 := fun t => c424 h h7 h0 h27 h9 t h11
  have h31 : ¬ p true 0 4 := fun t => c603 h h3 t h1 h28 _x29 h2
  have h32 : p false 1 5 := Classical.byContradiction (fun t => c1669 h h19 _x12 h20 h21 h29 t h30 h12)
  have h33 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h31)
  exact c452 h h33 h7 h11 h32 h27 h9
theorem c10237 (_x21 : p false 5 6) (_x14 : ¬ p false 2 5) (_x34 : ¬ p true 2 4) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c10212 h t _x34 _x26 _x29)
  have h1 : p true 3 6 := Classical.byContradiction (fun t => c10020 h t _x26 _x29)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : ¬ p true 1 2 := fun t => c375 h h0 _x26 h2 t _x29 h1
  have h4 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h3)
  have h5 : p false 0 2 := Classical.byContradiction (fun t => c10112 h t _x26 _x29)
  have h6 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h7 : ¬ p true 1 4 := fun t => c619 h h0 _x26 h6 t _x29 h1
  have h8 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h7)
  have h9 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h10 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h9)
  have h11 : p false 0 1 := Classical.byContradiction (fun t => c10230 h t _x34 _x26 _x29)
  have h12 : p false 2 3 := Classical.byContradiction (fun t => c10236 h t _x34 _x26 _x29)
  have h13 : ¬ p false 3 6 := fun t => c176 h h5 h11 h8 h10 t h12
  have h14 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h15 : ¬ p false 0 5 := fun t => c384 h t h11 h4 h14 h10 _x21
  have h16 : ¬ p false 1 5 := fun t => c416 h h5 h11 t _x21 h10 h14
  have h17 : ¬ p false 3 5 := fun t => c748 h h8 h4 h12 t _x21 h10
  have h18 : p false 0 6 := Classical.byContradiction (fun t => c6727 h h17 t _x29)
  have h19 : ¬ p false 1 3 := fun t => c202 h h18 h5 h12 t h8 h10
  have h20 : ¬ p false 0 3 := fun t => c234 h h18 t h12 h4 h8 h10
  have h21 : ¬ p false 4 5 := fun t => c430 h h18 h5 h4 h8 t _x21
  have h22 : ¬ p false 3 4 := fun t => c142 h h18 h11 h4 h12 t h10
  exact c1676 h h20 h19 h22 h13 h15 h16 _x14 h21
theorem c10238 (_x6 : p false 0 6) (_x14 : ¬ p false 2 5) (_x34 : ¬ p true 2 4) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 5 6 := fun t => c10237 h t _x14 _x34 _x26 _x29
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c10212 h t _x34 _x26 _x29)
  have h2 : p true 3 6 := Classical.byContradiction (fun t => c10020 h t _x26 _x29)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h4 : ¬ p true 1 2 := fun t => c375 h h1 _x26 h3 t _x29 h2
  have h5 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h4)
  have h6 : p false 0 2 := Classical.byContradiction (fun t => c10112 h t _x26 _x29)
  have h7 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h8 : ¬ p true 1 4 := fun t => c619 h h1 _x26 h7 t _x29 h2
  have h9 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h8)
  have h10 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h11 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h10)
  have h12 : p false 0 1 := Classical.byContradiction (fun t => c10230 h t _x34 _x26 _x29)
  have h13 : p false 2 3 := Classical.byContradiction (fun t => c10236 h t _x34 _x26 _x29)
  have h14 : ¬ p false 3 6 := fun t => c176 h h6 h12 h9 h11 t h13
  have h15 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h16 : ¬ p false 0 3 := fun t => c234 h _x6 t h13 h5 h9 h11
  have h17 : ¬ p false 3 4 := fun t => c10185 h h16 h0 _x14 t h12 h5 _x6 h15 _x26 _x29
  exact c10202 h h14 h0 h16 _x14 h17 h12 h5 _x6 h15 _x26 _x29
theorem c10239 (_x16 : p false 3 4) (_x14 : ¬ p false 2 5) (_x34 : ¬ p true 2 4) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h1 : p true 3 6 := Classical.byContradiction (fun t => c10020 h t _x26 _x29)
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c10212 h t _x34 _x26 _x29)
  have h3 : ¬ p true 1 4 := fun t => c619 h h2 _x26 h0 t _x29 h1
  have h4 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h3)
  have h5 : p false 0 1 := Classical.byContradiction (fun t => c10230 h t _x34 _x26 _x29)
  have h6 : p false 0 2 := Classical.byContradiction (fun t => c10112 h t _x26 _x29)
  have h7 : p false 2 3 := Classical.byContradiction (fun t => c10236 h t _x34 _x26 _x29)
  have h8 : ¬ p false 0 6 := fun t => c10238 h t _x14 _x34 _x26 _x29
  have h9 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t h8 _x29)
  have h10 : ¬ p false 4 5 := fun t => c56 h h6 h5 h4 t h9 h7
  have h11 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h12 : ¬ p false 0 5 := fun t => c46 h t h5 h4 h11 h7 h9
  have h13 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h14 : ¬ p true 1 2 := fun t => c375 h h2 _x26 h13 t _x29 h1
  have h15 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h16 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h15)
  have h17 : ¬ p false 3 6 := fun t => c176 h h6 h5 h4 h16 t h7
  have h18 : ¬ p false 1 6 := fun t => c188 h h6 h5 t h16 _x16 h7
  have h19 : ¬ p false 1 5 := fun t => c64 h h6 h5 t h9 _x16 h11
  have h20 : p true 1 6 := Classical.byContradiction (fun t => c11 h h18 t)
  have h21 : p true 1 5 := Classical.byContradiction (fun t => c10 h h19 t)
  have h22 : p false 2 6 := Classical.byContradiction (fun t => c1881 h h12 h19 _x14 h10 h8 h18 t h17)
  have h23 : ¬ p true 3 4 := fun t => c621 h h2 _x26 h0 t _x29 h20
  have h24 : ¬ p true 2 3 := fun t => c377 h h2 _x26 h13 t _x29 h20
  have h25 : ¬ p true 0 4 := fun t => c603 h h2 t h0 h21 _x29 h1
  have h26 : ¬ p true 0 2 := fun t => c331 h h2 t h13 h21 _x29 h1
  have h27 : ¬ p false 0 3 := fun t => c174 h t h5 h4 h16 h22 h7
  have h28 : p true 2 6 := Classical.byContradiction (fun t => c1505 h h26 h14 h24 t h25 h3 h23 h15)
  have h29 : p true 0 3 := Classical.byContradiction (fun t => c3 h h27 t)
  exact c351 h h2 h29 _x29 h21 h13 h28
theorem c10240 (_x14 : ¬ p false 2 5) (_x34 : ¬ p true 2 4) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 3 := Classical.byContradiction (fun t => c10236 h t _x34 _x26 _x29)
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c10230 h t _x34 _x26 _x29)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h3 : p true 3 6 := Classical.byContradiction (fun t => c10020 h t _x26 _x29)
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c10212 h t _x34 _x26 _x29)
  have h5 : ¬ p true 1 4 := fun t => c619 h h4 _x26 h2 t _x29 h3
  have h6 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h5)
  have h7 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h8 : p false 0 2 := Classical.byContradiction (fun t => c10112 h t _x26 _x29)
  have h9 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h10 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h9)
  have h11 : ¬ p false 5 6 := fun t => c10237 h t _x14 _x34 _x26 _x29
  have h12 : ¬ p false 0 6 := fun t => c10238 h t _x14 _x34 _x26 _x29
  have h13 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t h12 _x29)
  have h14 : ¬ p false 0 5 := fun t => c46 h t h1 h6 h7 h0 h13
  have h15 : ¬ p false 3 4 := fun t => c10239 h t _x14 _x34 _x26 _x29
  have h16 : p true 3 4 := Classical.byContradiction (fun t => c16 h h15 t)
  have h17 : ¬ p true 1 6 := fun t => c621 h h4 _x26 h2 h16 _x29 t
  have h18 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h17)
  have h19 : ¬ p false 1 5 := fun t => c854 h h18 t h13 h0 h7 h10
  have h20 : ¬ p false 0 4 := fun t => c6669 h h2 h18 h19 t h11 h14 h1 h0 h8 h4 _x29
  have h21 : p true 1 5 := Classical.byContradiction (fun t => c10 h h19 t)
  have h22 : p true 0 4 := Classical.byContradiction (fun t => c4 h h20 t)
  exact c603 h h4 h22 h2 h21 _x29 h3
theorem c10241 (_x6 : p false 0 6) (_x28 : p true 1 2) (_x34 : ¬ p true 2 4) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c10230 h t _x34 _x26 _x29)
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c10112 h t _x26 _x29)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h3 : p true 3 6 := Classical.byContradiction (fun t => c10020 h t _x26 _x29)
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c10212 h t _x34 _x26 _x29)
  have h5 : ¬ p true 1 4 := fun t => c619 h h4 _x26 h2 t _x29 h3
  have h6 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h5)
  have h7 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h8 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h7)
  have h9 : p false 2 5 := Classical.byContradiction (fun t => c10240 h t _x34 _x26 _x29)
  have h10 : ¬ p false 5 6 := fun t => c404 h h1 h0 h6 h8 t h9
  have h11 : p true 5 6 := Classical.byContradiction (fun t => c21 h h10 t)
  have h12 : ¬ p true 0 2 := fun t => c313 h _x26 t _x28 _x29 h3 h11
  have h13 : p false 2 3 := Classical.byContradiction (fun t => c10236 h t _x34 _x26 _x29)
  have h14 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h15 : ¬ p false 1 5 := fun t => c450 h _x6 h1 h9 t h6 h8
  have h16 : p true 1 5 := Classical.byContradiction (fun t => c10 h h15 t)
  have h17 : ¬ p true 0 4 := fun t => c603 h h4 t h2 h16 _x29 h3
  have h18 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h17)
  have h19 : ¬ p false 0 3 := fun t => c4881 h h18 t h0 h1
  have h20 : ¬ p false 1 6 := fun t => c2042 h _x6 h13 h14 h1 t h6 h18 h9
  have h21 : p true 0 3 := Classical.byContradiction (fun t => c3 h h19 t)
  have h22 : p true 1 6 := Classical.byContradiction (fun t => c11 h h20 t)
  have h23 : ¬ p true 2 6 := fun t => c349 h _x26 h21 _x29 _x28 t h11
  have h24 : ¬ p true 3 4 := fun t => c621 h h4 _x26 h2 t _x29 h22
  exact c6680 h h23 h17 _x29 h2 h24 h5 h7 h22 h16 h21 h11 _x26 h12 h4
theorem c10242 (_x28 : p true 1 2) (_x34 : ¬ p true 2 4) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c10230 h t _x34 _x26 _x29)
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c10112 h t _x26 _x29)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h3 : p true 3 6 := Classical.byContradiction (fun t => c10020 h t _x26 _x29)
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c10212 h t _x34 _x26 _x29)
  have h5 : ¬ p true 1 4 := fun t => c619 h h4 _x26 h2 t _x29 h3
  have h6 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h5)
  have h7 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h8 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h7)
  have h9 : p false 2 5 := Classical.byContradiction (fun t => c10240 h t _x34 _x26 _x29)
  have h10 : ¬ p false 5 6 := fun t => c404 h h1 h0 h6 h8 t h9
  have h11 : p true 5 6 := Classical.byContradiction (fun t => c21 h h10 t)
  have h12 : p false 2 3 := Classical.byContradiction (fun t => c10236 h t _x34 _x26 _x29)
  have h13 : ¬ p false 3 6 := fun t => c176 h h1 h0 h6 h8 t h12
  have h14 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h15 : ¬ p true 2 5 := fun t => c375 h h4 _x26 t _x28 _x29 h3
  have h16 : ¬ p false 0 6 := fun t => c10241 h t _x28 _x34 _x26 _x29
  have h17 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t h16 _x29)
  have h18 : ¬ p false 0 3 := fun t => c48 h t h0 h6 h14 h9 h17
  have h19 : ¬ p false 3 4 := fun t => c52 h h1 h0 h6 t h17 h9
  have h20 : p true 0 3 := Classical.byContradiction (fun t => c3 h h18 t)
  have h21 : p true 3 4 := Classical.byContradiction (fun t => c16 h h19 t)
  have h22 : ¬ p true 2 6 := fun t => c349 h _x26 h20 _x29 _x28 t h11
  have h23 : ¬ p true 0 1 := fun t => c503 h h4 t _x29 h21 h2 h11
  have h24 : p true 1 5 := Classical.byContradiction (fun t => c4602 h h2 h15 _x28 t h4 h3 h23 h11 _x29 _x34 h21 _x26)
  have h25 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h22)
  have h26 : ¬ p true 0 4 := fun t => c603 h h4 t h2 h24 _x29 h3
  have h27 : ¬ p false 0 4 := fun t => c5493 h h4 h19 h25 h10 h13 t h24 h9 h8 h2 h0 h20 h12 _x29
  exact c4 h h27 h26
theorem c10243 (_x6 : p false 0 6) (_x7 : p false 1 2) (_x14 : p false 2 5) (_x12 : p false 2 3) (_x1 : p false 0 1) (_x9 : p false 1 4) (_x2 : p false 0 2) (_x20 : p false 4 6) : False := by
  have h0 : ¬ p false 5 6 := fun t => c404 h _x2 _x1 _x9 _x20 t _x14
  have h1 : ¬ p false 3 6 := fun t => c176 h _x2 _x1 _x9 _x20 t _x12
  have h2 : ¬ p false 1 5 := fun t => c450 h _x6 _x2 _x14 t _x9 _x20
  have h3 : ¬ p false 1 3 := fun t => c202 h _x6 _x2 _x12 t _x9 _x20
  have h4 : ¬ p false 0 3 := fun t => c234 h _x6 t _x12 _x7 _x9 _x20
  have h5 : ¬ p false 0 5 := fun t => c494 h _x6 t _x14 _x7 _x9 _x20
  have h6 : ¬ p false 4 5 := fun t => c386 h _x6 _x1 _x7 _x14 t _x20
  have h7 : ¬ p false 3 4 := fun t => c142 h _x6 _x1 _x7 _x12 t _x20
  exact c1674 h h4 h3 h7 h1 h5 h2 h6 h0
theorem c10244 (_x34 : ¬ p true 2 4) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 2 := Classical.byContradiction (fun t => c10112 h t _x26 _x29)
  have h1 : p true 3 6 := Classical.byContradiction (fun t => c10020 h t _x26 _x29)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h3 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h3)
  have h5 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h6 : p true 0 6 := Classical.byContradiction (fun t => c10212 h t _x34 _x26 _x29)
  have h7 : ¬ p true 1 4 := fun t => c619 h h6 _x26 h2 t _x29 h1
  have h8 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h7)
  have h9 : p false 0 1 := Classical.byContradiction (fun t => c10230 h t _x34 _x26 _x29)
  have h10 : p false 2 3 := Classical.byContradiction (fun t => c10236 h t _x34 _x26 _x29)
  have h11 : ¬ p false 3 6 := fun t => c176 h h0 h9 h8 h4 t h10
  have h12 : p false 2 5 := Classical.byContradiction (fun t => c10240 h t _x34 _x26 _x29)
  have h13 : ¬ p false 5 6 := fun t => c404 h h0 h9 h8 h4 t h12
  have h14 : ¬ p true 1 2 := fun t => c10242 h t _x34 _x26 _x29
  have h15 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h14)
  have h16 : ¬ p false 0 6 := fun t => c10243 h t h15 h12 h10 h9 h8 h0 h4
  have h17 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t h16 _x29)
  have h18 : ¬ p false 0 3 := fun t => c48 h t h9 h8 h5 h12 h17
  have h19 : ¬ p false 0 5 := fun t => c46 h t h9 h8 h5 h10 h17
  have h20 : ¬ p false 3 4 := fun t => c52 h h0 h9 h8 t h17 h12
  have h21 : ¬ p false 4 5 := fun t => c56 h h0 h9 h8 t h17 h10
  have h22 : p true 3 4 := Classical.byContradiction (fun t => c16 h h20 t)
  have h23 : ¬ p true 1 6 := fun t => c621 h h6 _x26 h2 h22 _x29 t
  have h24 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h23)
  have h25 : ¬ p false 1 5 := fun t => c854 h h24 t h17 h10 h5 h4
  have h26 : ¬ p false 1 3 := fun t => c810 h h24 t h17 h12 h5 h4
  exact c1674 h h18 h26 h20 h11 h19 h25 h21 h13
theorem c10245 (_x28 : p true 1 2) (_x27 : ¬ p true 0 6) (_x14 : ¬ p false 2 5) (_x22 : p true 0 1) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 6 := Classical.byContradiction (fun t => c10020 h t _x26 _x29)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : ¬ p true 2 6 := fun t => c283 h _x26 _x22 _x29 h0 t h1
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h2)
  have h4 : p true 2 4 := Classical.byContradiction (fun t => c10244 h t _x26 _x29)
  have h5 : ¬ p true 3 4 := fun t => c39 h _x26 _x22 _x29 t h4 h1
  have h6 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h5)
  have h7 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h8 : ¬ p true 2 3 := fun t => c35 h _x26 _x22 _x29 t h4 h7
  have h9 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h8)
  have h10 : p false 0 2 := Classical.byContradiction (fun t => c10112 h t _x26 _x29)
  have h11 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h12 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h11)
  have h13 : ¬ p true 0 3 := fun t => c107 h _x26 t _x29 _x28 h4 h7
  have h14 : ¬ p true 5 6 := fun t => c761 h _x29 _x28 h4 h7 t h0
  have h15 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h13)
  have h16 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h14)
  have h17 : p true 3 5 := Classical.byContradiction (fun t => c1743 h h13 h8 h5 t _x27 h2 h11 h14)
  have h18 : ¬ p false 4 5 := fun t => c668 h h15 h10 h3 h16 t h6
  have h19 : ¬ p false 0 5 := fun t => c624 h t h10 h9 h6 h12 h16
  have h20 : ¬ p true 0 4 := fun t => c43 h t _x22 _x29 h17 h1 h4
  have h21 : ¬ p true 1 6 := fun t => c759 h t _x28 h4 h7 h17 h0
  have h22 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h20)
  have h23 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h21)
  have h24 : ¬ p false 3 5 := fun t => c666 h h22 h10 h3 h16 t h6
  exact c6478 h h23 h19 _x14 h22 h3 h12 h18 h15 h9 h10 h24
theorem c10246 (_x9 : p false 1 4) (_x21 : p false 5 6) (_x28 : ¬ p true 1 2) (_x6 : p false 0 6) (_x35 : p true 2 5) (_x22 : p true 0 1) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h1 : p true 3 6 := Classical.byContradiction (fun t => c10020 h t _x26 _x29)
  have h2 : ¬ p true 2 6 := fun t => c283 h _x26 _x22 _x29 h1 t _x35
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h2)
  have h4 : p true 2 4 := Classical.byContradiction (fun t => c10244 h t _x26 _x29)
  have h5 : ¬ p true 3 4 := fun t => c39 h _x26 _x22 _x29 t h4 _x35
  have h6 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h5)
  have h7 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h8 : ¬ p true 2 3 := fun t => c35 h _x26 _x22 _x29 t h4 h7
  have h9 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h8)
  have h10 : p false 0 2 := Classical.byContradiction (fun t => c10112 h t _x26 _x29)
  have h11 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h12 : ¬ p false 3 5 := fun t => c786 h _x9 h0 h3 _x21 t h6
  have h13 : ¬ p false 1 6 := fun t => c206 h _x6 h10 h9 h6 _x9 t
  have h14 : ¬ p false 0 3 := fun t => c242 h _x6 t h6 _x9 h0 h3
  have h15 : p true 3 5 := Classical.byContradiction (fun t => c17 h h12 t)
  have h16 : p true 1 6 := Classical.byContradiction (fun t => c11 h h13 t)
  have h17 : p true 0 3 := Classical.byContradiction (fun t => c3 h h14 t)
  have h18 : ¬ p true 0 2 := fun t => c45 h t _x22 _x29 h15 h7 h4
  exact c10149 h h16 h17 _x28 h18 h2 _x35 h15 _x22 h1 h7 h11 _x26
theorem c10247 (_x30 : p true 1 4) (_x7 : p false 1 2) (_x27 : ¬ p true 0 6) (_x36 : ¬ p true 2 6) (_x37 : ¬ p true 3 4) (_x35 : p true 2 5) (_x33 : ¬ p true 2 3) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c10244 h t _x26 _x29)
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c10112 h t _x26 _x29)
  have h3 : p true 3 6 := Classical.byContradiction (fun t => c10020 h t _x26 _x29)
  have h4 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h4)
  have h6 : ¬ p true 5 6 := fun t => c825 h _x30 _x29 h3 t _x35 h1
  have h7 : ¬ p true 0 3 := fun t => c111 h _x26 t _x29 _x30 h1 _x35
  have h8 : p true 3 5 := Classical.byContradiction (fun t => c1743 h h7 _x33 _x37 t _x27 _x36 h4 h6)
  have h9 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h7)
  have h10 : ¬ p true 1 6 := fun t => c831 h t _x30 h1 _x35 h8 h3
  have h11 : ¬ p false 1 6 := fun t => c200 h h9 h2 _x7 t h5 h0
  exact c11 h h11 h10
theorem c10248 (_x27 : ¬ p true 0 6) (_x14 : ¬ p false 2 5) (_x22 : p true 0 1) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 6 := Classical.byContradiction (fun t => c10020 h t _x26 _x29)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : ¬ p true 2 6 := fun t => c283 h _x26 _x22 _x29 h0 t h1
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h2)
  have h4 : p true 2 4 := Classical.byContradiction (fun t => c10244 h t _x26 _x29)
  have h5 : ¬ p true 3 4 := fun t => c39 h _x26 _x22 _x29 t h4 h1
  have h6 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h5)
  have h7 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h8 : ¬ p true 2 3 := fun t => c35 h _x26 _x22 _x29 t h4 h7
  have h9 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h8)
  have h10 : p false 0 2 := Classical.byContradiction (fun t => c10112 h t _x26 _x29)
  have h11 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h12 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h13 : ¬ p true 1 2 := fun t => c10245 h t _x27 _x14 _x22 _x26 _x29
  have h14 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h13)
  have h15 : ¬ p true 1 4 := fun t => c10247 h t h14 _x27 h2 h5 h1 h8 _x26 _x29
  have h16 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h15)
  have h17 : ¬ p false 1 6 := fun t => c206 h h12 h10 h9 h6 h16 t
  have h18 : ¬ p false 0 3 := fun t => c242 h h12 t h6 h16 h14 h3
  have h19 : ¬ p false 5 6 := fun t => c10246 h h16 t h13 h12 h1 _x22 _x26 _x29
  have h20 : p true 1 6 := Classical.byContradiction (fun t => c11 h h17 t)
  have h21 : p true 0 3 := Classical.byContradiction (fun t => c3 h h18 t)
  have h22 : p true 5 6 := Classical.byContradiction (fun t => c21 h h19 t)
  have h23 : ¬ p true 0 4 := fun t => c427 h t _x22 h20 h22 h1 h4
  have h24 : ¬ p true 0 2 := fun t => c337 h h21 t h1 h22 h20 _x29
  exact c1505 h h24 h13 h8 h2 h23 h15 h5 h11
theorem c10249 (_x14 : ¬ p false 2 5) (_x22 : p true 0 1) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c10244 h t _x26 _x29)
  have h2 : ¬ p true 2 3 := fun t => c35 h _x26 _x22 _x29 t h1 h0
  have h3 : p true 3 6 := Classical.byContradiction (fun t => c10020 h t _x26 _x29)
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h5 : ¬ p true 3 4 := fun t => c39 h _x26 _x22 _x29 t h1 h4
  have h6 : ¬ p true 2 6 := fun t => c283 h _x26 _x22 _x29 h3 t h4
  have h7 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h5)
  have h8 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h6)
  have h9 : p true 0 6 := Classical.byContradiction (fun t => c10248 h t _x14 _x22 _x26 _x29)
  have h10 : ¬ p true 1 4 := fun t => c619 h h9 _x26 h0 t _x29 h3
  have h11 : ¬ p true 5 6 := fun t => c10228 h h4 h2 t _x22 h9 _x26 _x29
  have h12 : ¬ p true 1 2 := fun t => c375 h h9 _x26 h4 t _x29 h3
  have h13 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h10)
  have h14 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h11)
  have h15 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h12)
  have h16 : ¬ p false 0 6 := fun t => c10246 h h13 h14 h12 t h4 _x22 _x26 _x29
  have h17 : ¬ p false 3 5 := fun t => c786 h h13 h15 h8 h14 t h7
  exact c6727 h h17 h16 _x29
theorem c10250 (_x7 : ¬ p false 1 2) (_x6 : p false 0 6) (_x1 : ¬ p false 0 1) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c10249 h t h0 _x26 _x29)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c10244 h t _x26 _x29)
  have h4 : ¬ p true 2 3 := fun t => c35 h _x26 h0 _x29 t h3 h2
  have h5 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h4)
  have h6 : p false 0 2 := Classical.byContradiction (fun t => c10112 h t _x26 _x29)
  have h7 : p true 3 6 := Classical.byContradiction (fun t => c10020 h t _x26 _x29)
  have h8 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h9 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h8)
  have h10 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h11 : ¬ p true 0 3 := fun t => c107 h _x26 t _x29 h10 h3 h2
  have h12 : ¬ p true 5 6 := fun t => c761 h _x29 h10 h3 h2 t h7
  have h13 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h11)
  have h14 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h12)
  have h15 : ¬ p false 0 4 := fun t => c676 h t h13 h5 h1 h14 h9
  have h16 : ¬ p false 3 4 := fun t => c656 h h13 h6 h1 h14 h9 t
  have h17 : p true 0 4 := Classical.byContradiction (fun t => c4 h h15 t)
  have h18 : p true 3 4 := Classical.byContradiction (fun t => c16 h h16 t)
  have h19 : ¬ p true 2 6 := fun t => c163 h h17 h0 _x29 h7 t h3
  have h20 : ¬ p true 3 5 := fun t => c135 h _x26 h17 h3 h10 _x29 t
  have h21 : ¬ p true 1 6 := fun t => c539 h _x26 h0 t h7 h18 h2
  have h22 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h19)
  have h23 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h20)
  have h24 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h21)
  have h25 : ¬ p false 2 4 := fun t => c690 h _x6 h13 h23 h1 t h9
  have h26 : ¬ p false 1 3 := fun t => c334 h _x6 h6 h1 h23 t h24
  have h27 : ¬ p false 1 5 := fun t => c326 h _x6 h6 h5 h23 t h24
  exact c8022 h h15 h25 h26 _x1 _x7 h6 h13 h22 h27 h16 h23
theorem c10251 (_x16 : p false 3 4) (_x21 : p false 5 6) (_x7 : p false 1 2) (_x27 : ¬ p true 0 6) (_x22 : p true 0 1) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c10249 h t _x22 _x26 _x29)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c10244 h t _x26 _x29)
  have h4 : ¬ p true 2 3 := fun t => c35 h _x26 _x22 _x29 t h3 h2
  have h5 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h4)
  have h6 : p false 0 2 := Classical.byContradiction (fun t => c10112 h t _x26 _x29)
  have h7 : p true 3 6 := Classical.byContradiction (fun t => c10020 h t _x26 _x29)
  have h8 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h9 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h8)
  have h10 : ¬ p false 3 5 := fun t => c646 h h0 h6 h1 t _x16 h9
  have h11 : ¬ p false 0 3 := fun t => c656 h t h6 h1 _x21 h9 _x16
  have h12 : ¬ p false 1 5 := fun t => c744 h t _x7 h5 _x16 h9 _x21
  have h13 : ¬ p false 0 4 := fun t => c714 h h0 t _x16 h5 h1 _x21
  have h14 : p true 3 5 := Classical.byContradiction (fun t => c17 h h10 t)
  have h15 : p true 0 3 := Classical.byContradiction (fun t => c3 h h11 t)
  have h16 : p true 1 5 := Classical.byContradiction (fun t => c10 h h12 t)
  have h17 : p true 0 4 := Classical.byContradiction (fun t => c4 h h13 t)
  have h18 : ¬ p true 0 2 := fun t => c45 h t _x22 _x29 h14 h2 h3
  have h19 : ¬ p true 1 2 := fun t => c107 h _x26 h15 _x29 t h3 h2
  have h20 : ¬ p true 5 6 := fun t => c513 h h17 _x22 _x29 h7 t h2
  exact c6914 h h4 h8 h20 h18 h19 h15 _x27 _x29 h16 h17 _x16
theorem c10252 (_x9 : p false 1 4) (_x21 : p false 5 6) (_x7 : p false 1 2) (_x27 : ¬ p true 0 6) (_x22 : p true 0 1) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h1 : p true 3 6 := Classical.byContradiction (fun t => c10020 h t _x26 _x29)
  have h2 : ¬ p false 3 4 := fun t => c10251 h t _x21 _x7 _x27 _x22 _x26 _x29
  have h3 : p true 3 4 := Classical.byContradiction (fun t => c16 h h2 t)
  have h4 : ¬ p true 1 6 := fun t => c539 h _x26 _x22 t h1 h3 h0
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c10244 h t _x26 _x29)
  have h6 : ¬ p true 2 5 := fun t => c39 h _x26 _x22 _x29 h3 h5 t
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h8 : p false 2 5 := Classical.byContradiction (fun t => c10249 h t _x22 _x26 _x29)
  have h9 : ¬ p true 2 3 := fun t => c35 h _x26 _x22 _x29 t h5 h0
  have h10 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h9)
  have h11 : p false 0 2 := Classical.byContradiction (fun t => c10112 h t _x26 _x29)
  have h12 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h13 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h12)
  have h14 : ¬ p false 1 5 := fun t => c450 h h7 h11 h8 t _x9 h13
  have h15 : ¬ p false 0 4 := fun t => c466 h h7 t _x9 _x7 h8 _x21
  have h16 : ¬ p false 3 5 := fun t => c748 h _x9 _x7 h10 t _x21 h13
  have h17 : p true 1 5 := Classical.byContradiction (fun t => c10 h h14 t)
  have h18 : p true 0 4 := Classical.byContradiction (fun t => c4 h h15 t)
  have h19 : p true 3 5 := Classical.byContradiction (fun t => c17 h h16 t)
  have h20 : ¬ p true 0 2 := fun t => c95 h _x26 t h5 h3 _x29 h17
  have h21 : ¬ p true 1 2 := fun t => c135 h _x26 h18 h5 t _x29 h19
  have h22 : ¬ p true 5 6 := fun t => c513 h h18 _x22 _x29 h1 t h0
  exact c1604 h h20 h21 h9 h6 _x27 h4 h12 h22
theorem c10253 (_x28 : p true 1 2) (_x9 : ¬ p false 1 4) (_x11 : p false 1 6) (_x21 : p false 5 6) (_x7 : p false 1 2) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 4 := Classical.byContradiction (fun t => c10244 h t _x26 _x29)
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c10112 h t _x26 _x29)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h3 : ¬ p true 0 3 := fun t => c107 h _x26 t _x29 _x28 h0 h2
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c7932 h _x28 _x29 _x9 t)
  have h5 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h3)
  exact c320 h h5 h1 _x7 _x11 _x21 h4
theorem c10254 (_x21 : p false 5 6) (_x7 : p false 1 2) (_x27 : ¬ p true 0 6) (_x22 : p true 0 1) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c10244 h t _x26 _x29)
  have h3 : ¬ p true 2 3 := fun t => c35 h _x26 _x22 _x29 t h2 h1
  have h4 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h3)
  have h5 : p false 0 2 := Classical.byContradiction (fun t => c10112 h t _x26 _x29)
  have h6 : p true 3 6 := Classical.byContradiction (fun t => c10020 h t _x26 _x29)
  have h7 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h8 : ¬ p false 3 4 := fun t => c10251 h t _x21 _x7 _x27 _x22 _x26 _x29
  have h9 : p true 3 4 := Classical.byContradiction (fun t => c16 h h8 t)
  have h10 : ¬ p true 2 5 := fun t => c39 h _x26 _x22 _x29 h9 h2 t
  have h11 : ¬ p true 1 6 := fun t => c539 h _x26 _x22 t h6 h9 h1
  have h12 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h11)
  have h13 : ¬ p false 1 4 := fun t => c10252 h t _x21 _x7 _x27 _x22 _x26 _x29
  have h14 : p true 1 4 := Classical.byContradiction (fun t => c9 h h13 t)
  have h15 : ¬ p true 5 6 := fun t => c517 h _x26 _x22 h14 h9 h6 t
  have h16 : ¬ p true 1 2 := fun t => c10253 h t h13 h12 _x21 _x7 _x26 _x29
  have h17 : p true 0 2 := Classical.byContradiction (fun t => c1604 h t h16 h3 h10 _x27 h11 h7 h15)
  have h18 : ¬ p true 3 5 := fun t => c5792 h h4 _x29 t h17
  have h19 : ¬ p true 1 5 := fun t => c95 h _x26 h17 h2 h9 _x29 t
  have h20 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h18)
  have h21 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h19)
  exact c326 h h0 h5 h4 h20 h21 h12
theorem c10255 (_x9 : p false 1 4) (_x21 : ¬ p false 5 6) (_x7 : p false 1 2) (_x6 : p false 0 6) (_x22 : p true 0 1) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 6 := Classical.byContradiction (fun t => c10020 h t _x26 _x29)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h2 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h3 : ¬ p true 0 4 := fun t => c513 h t _x22 _x29 h0 h2 h1
  have h4 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h3)
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c10244 h t _x26 _x29)
  have h6 : ¬ p true 1 2 := fun t => c761 h _x29 t h5 h1 h2 h0
  have h7 : p false 2 5 := Classical.byContradiction (fun t => c10249 h t _x22 _x26 _x29)
  have h8 : ¬ p true 2 3 := fun t => c35 h _x26 _x22 _x29 t h5 h1
  have h9 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h8)
  have h10 : p false 0 2 := Classical.byContradiction (fun t => c10112 h t _x26 _x29)
  have h11 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h12 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h11)
  have h13 : ¬ p false 0 5 := fun t => c494 h _x6 t h7 _x7 _x9 h12
  have h14 : ¬ p false 1 5 := fun t => c450 h _x6 h10 h7 t _x9 h12
  have h15 : ¬ p false 1 3 := fun t => c202 h _x6 h10 h9 t _x9 h12
  have h16 : ¬ p false 0 3 := fun t => c234 h _x6 t h9 _x7 _x9 h12
  have h17 : ¬ p false 3 6 := fun t => c250 h _x6 h4 _x9 _x7 h9 t
  have h18 : p true 1 5 := Classical.byContradiction (fun t => c10 h h14 t)
  have h19 : p true 0 3 := Classical.byContradiction (fun t => c3 h h16 t)
  have h20 : ¬ p true 2 6 := fun t => c819 h h18 _x29 h0 t h5 h1
  have h21 : ¬ p true 0 2 := fun t => c97 h h19 t h5 h1 h18 _x29
  have h22 : ¬ p true 1 4 := fun t => c521 h h19 _x22 t h1 h2 h0
  have h23 : p true 3 4 := Classical.byContradiction (fun t => c1505 h h21 h6 h8 h20 h3 h22 t h11)
  have h24 : ¬ p true 1 6 := fun t => c539 h _x26 _x22 t h0 h23 h1
  have h25 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h24)
  have h26 : ¬ p false 3 4 := fun t => c260 h _x6 h4 t h9 _x7 h25
  have h27 : ¬ p false 4 5 := fun t => c484 h _x6 h4 t h7 _x7 h25
  exact c1674 h h16 h15 h26 h17 h13 h14 h27 _x21
theorem c10256 (_x27 : ¬ p true 0 6) (_x1 : ¬ p false 0 1) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c10249 h t h0 _x26 _x29)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c10244 h t _x26 _x29)
  have h4 : ¬ p true 2 3 := fun t => c35 h _x26 h0 _x29 t h3 h2
  have h5 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h4)
  have h6 : p false 0 2 := Classical.byContradiction (fun t => c10112 h t _x26 _x29)
  have h7 : p true 3 6 := Classical.byContradiction (fun t => c10020 h t _x26 _x29)
  have h8 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h9 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h8)
  have h10 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h11 : p false 1 2 := Classical.byContradiction (fun t => c10250 h t h10 _x1 _x26 _x29)
  have h12 : ¬ p false 5 6 := fun t => c10254 h t h11 _x27 h0 _x26 _x29
  have h13 : p true 5 6 := Classical.byContradiction (fun t => c21 h h12 t)
  have h14 : ¬ p false 1 4 := fun t => c10255 h t h12 h11 h10 h0 _x26 _x29
  have h15 : p true 1 4 := Classical.byContradiction (fun t => c9 h h14 t)
  have h16 : ¬ p true 3 4 := fun t => c517 h _x26 h0 h15 t h7 h13
  have h17 : ¬ p true 0 3 := fun t => c521 h t h0 h15 h2 h13 h7
  have h18 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h16)
  have h19 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h17)
  have h20 : ¬ p false 0 5 := fun t => c730 h h10 t h1 h5 h18 h9
  have h21 : ¬ p false 3 5 := fun t => c646 h h10 h6 h1 t h18 h9
  have h22 : ¬ p false 4 5 := fun t => c674 h h10 h19 h5 h1 t h9
  exact c9801 h h18 h20 h14 h22 h1 _x1 h19 h6 h21 h9 _x29
theorem c10257 (_x7 : ¬ p false 1 2) (_x1 : ¬ p false 0 1) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c10256 h t _x1 _x26 _x29)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c10249 h t h1 _x26 _x29)
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h4 : p true 2 4 := Classical.byContradiction (fun t => c10244 h t _x26 _x29)
  have h5 : ¬ p true 2 3 := fun t => c35 h _x26 h1 _x29 t h4 h3
  have h6 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h5)
  have h7 : p false 0 2 := Classical.byContradiction (fun t => c10112 h t _x26 _x29)
  have h8 : p true 3 6 := Classical.byContradiction (fun t => c10020 h t _x26 _x29)
  have h9 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h10 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h9)
  have h11 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h12 : ¬ p false 0 6 := fun t => c10223 h t h5 _x7 h6 h2 _x1 h0 _x26 _x29
  have h13 : ¬ p true 0 3 := fun t => c107 h _x26 t _x29 h11 h4 h3
  have h14 : ¬ p true 3 4 := fun t => c147 h h0 h1 h11 h4 t h8
  have h15 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t h12 _x29)
  have h16 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h13)
  have h17 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h14)
  exact c9896 h h17 h4 h2 h11 h7 h16 h1 h15 h3 h10
theorem c10258 (_x1 : ¬ p false 0 1) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 4 := Classical.byContradiction (fun t => c10244 h t _x26 _x29)
  have h1 : p true 3 6 := Classical.byContradiction (fun t => c10020 h t _x26 _x29)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h3 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h3)
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h6 : ¬ p true 2 3 := fun t => c35 h _x26 h5 _x29 t h0 h2
  have h7 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h6)
  have h8 : p false 2 5 := Classical.byContradiction (fun t => c10249 h t h5 _x26 _x29)
  have h9 : p true 0 6 := Classical.byContradiction (fun t => c10256 h t _x1 _x26 _x29)
  have h10 : ¬ p true 1 4 := fun t => c619 h h9 _x26 h2 t _x29 h1
  have h11 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h10)
  have h12 : p false 1 2 := Classical.byContradiction (fun t => c10257 h t _x1 _x26 _x29)
  have h13 : ¬ p false 5 6 := fun t => c10226 h t h12 h7 h8 h9 _x26 _x29
  have h14 : p true 5 6 := Classical.byContradiction (fun t => c21 h h13 t)
  have h15 : ¬ p false 0 6 := fun t => c10255 h h11 h13 h12 t h5 _x26 _x29
  have h16 : ¬ p true 1 2 := fun t => c761 h _x29 t h0 h2 h14 h1
  have h17 : ¬ p true 3 4 := fun t => c503 h h9 h5 _x29 t h2 h14
  have h18 : ¬ p true 0 4 := fun t => c513 h t h5 _x29 h1 h14 h2
  have h19 : ¬ p true 2 5 := fun t => c10228 h t h6 h14 h5 h9 _x26 _x29
  have h20 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t h15 _x29)
  have h21 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h17)
  have h22 : p true 0 2 := Classical.byContradiction (fun t => c1510 h t h16 h6 h19 h18 h10 h17 h3)
  have h23 : ¬ p false 1 6 := fun t => c766 h t h12 h8 h20 h21 h4
  have h24 : ¬ p true 1 6 := fun t => c429 h h22 h5 t h14 h2 h0
  exact c11 h h23 h24
theorem c10259 (_x35 : p true 2 5) (_x28 : p true 1 2) (_x27 : ¬ p true 0 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 6 := Classical.byContradiction (fun t => c10020 h t _x26 _x29)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c10244 h t _x26 _x29)
  have h3 : ¬ p true 5 6 := fun t => c761 h _x29 _x28 h2 h1 t h0
  have h4 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h3)
  have h5 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h5)
  have h7 : ¬ p true 0 3 := fun t => c107 h _x26 t _x29 _x28 h2 h1
  have h8 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h7)
  have h9 : p false 0 1 := Classical.byContradiction (fun t => c10258 h t _x26 _x29)
  have h10 : p false 0 2 := Classical.byContradiction (fun t => c10112 h t _x26 _x29)
  have h11 : ¬ p false 0 4 := fun t => c4881 h t h8 h9 h10
  have h12 : p true 0 4 := Classical.byContradiction (fun t => c4 h h11 t)
  have h13 : ¬ p true 3 5 := fun t => c135 h _x26 h12 h2 _x28 _x29 t
  have h14 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h13)
  have h15 : ¬ p false 1 4 := fun t => c524 h h8 h9 t h6 h4 h14
  have h16 : p true 1 4 := Classical.byContradiction (fun t => c9 h h15 t)
  have h17 : ¬ p true 3 4 := fun t => c139 h _x26 h12 t _x29 _x28 _x35
  have h18 : ¬ p true 2 3 := fun t => c133 h _x26 h12 h16 _x29 t _x35
  have h19 : ¬ p true 2 6 := fun t => c821 h h16 _x29 h0 t _x35 h1
  exact c1743 h h7 h18 h17 h13 _x27 h19 h5 h3
theorem c10260 (_x33 : p true 2 3) (_x28 : p true 1 2) (_x27 : ¬ p true 0 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h1 : p true 3 6 := Classical.byContradiction (fun t => c10020 h t _x26 _x29)
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c10244 h t _x26 _x29)
  have h3 : ¬ p true 5 6 := fun t => c761 h _x29 _x28 h2 h0 t h1
  have h4 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h3)
  have h5 : p false 0 2 := Classical.byContradiction (fun t => c10112 h t _x26 _x29)
  have h6 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h6)
  have h8 : ¬ p true 0 3 := fun t => c107 h _x26 t _x29 _x28 h2 h0
  have h9 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h8)
  have h10 : ¬ p true 2 5 := fun t => c10259 h t _x28 _x27 _x26 _x29
  have h11 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h10)
  have h12 : ¬ p false 3 4 := fun t => c656 h h9 h5 h11 h4 h7 t
  have h13 : p true 3 4 := Classical.byContradiction (fun t => c16 h h12 t)
  have h14 : ¬ p true 0 2 := fun t => c71 h _x26 t _x28 _x29 h13 h0
  have h15 : p false 0 1 := Classical.byContradiction (fun t => c10258 h t _x26 _x29)
  have h16 : ¬ p false 0 4 := fun t => c4881 h t h9 h15 h5
  have h17 : p true 0 4 := Classical.byContradiction (fun t => c4 h h16 t)
  have h18 : ¬ p true 3 5 := fun t => c135 h _x26 h17 h2 _x28 _x29 t
  have h19 : ¬ p true 0 1 := fun t => c35 h _x26 t _x29 _x33 h2 h0
  have h20 : ¬ p true 1 5 := fun t => c137 h _x26 h17 h2 _x33 _x29 t
  exact c1105 h h19 h14 h8 _x27 h20 h10 h18 h3
theorem c10261 (_x28 : p true 1 2) (_x27 : ¬ p true 0 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c10258 h t _x26 _x29)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c10244 h t _x26 _x29)
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c10112 h t _x26 _x29)
  have h3 : p true 3 6 := Classical.byContradiction (fun t => c10020 h t _x26 _x29)
  have h4 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h5 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h5)
  have h7 : ¬ p true 0 3 := fun t => c107 h _x26 t _x29 _x28 h1 h4
  have h8 : ¬ p true 5 6 := fun t => c761 h _x29 _x28 h1 h4 t h3
  have h9 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h7)
  have h10 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h8)
  have h11 : ¬ p false 0 4 := fun t => c4881 h t h9 h0 h2
  have h12 : p true 0 4 := Classical.byContradiction (fun t => c4 h h11 t)
  have h13 : ¬ p true 3 5 := fun t => c135 h _x26 h12 h1 _x28 _x29 t
  have h14 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h13)
  have h15 : ¬ p true 2 5 := fun t => c10259 h t _x28 _x27 _x26 _x29
  have h16 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h15)
  have h17 : ¬ p false 3 4 := fun t => c656 h h9 h2 h16 h10 h6 t
  have h18 : p true 3 4 := Classical.byContradiction (fun t => c16 h h17 t)
  have h19 : ¬ p true 0 2 := fun t => c71 h _x26 t _x28 _x29 h18 h4
  have h20 : ¬ p true 2 3 := fun t => c10260 h t _x28 _x27 _x26 _x29
  have h21 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h20)
  have h22 : ¬ p false 1 6 := fun t => c308 h h2 h0 t h10 h14 h21
  have h23 : p true 1 6 := Classical.byContradiction (fun t => c11 h h22 t)
  have h24 : ¬ p true 0 1 := fun t => c539 h _x26 t h23 h3 h18 h4
  have h25 : ¬ p true 1 5 := fun t => c601 h _x26 h12 h18 h3 h23 t
  exact c1105 h h24 h19 h7 _x27 h25 h15 h13 h8
theorem c10262 (_x3 : ¬ p false 0 3) (_x18 : ¬ p false 3 6) (_x19 : ¬ p false 4 5) (_x5 : ¬ p false 0 5) (_x42 : ¬ p true 5 6) (_x8 : ¬ p false 1 3) (_x21 : p false 5 6) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x27 : ¬ p true 0 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h1 : ¬ p true 0 1 := fun t => c10249 h _x14 t _x26 _x29
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : ¬ p true 1 2 := fun t => c10261 h t _x27 _x26 _x29
  have h4 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h3)
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c10244 h t _x26 _x29)
  have h6 : p false 0 2 := Classical.byContradiction (fun t => c10112 h t _x26 _x29)
  have h7 : p true 3 6 := Classical.byContradiction (fun t => c10020 h t _x26 _x29)
  have h8 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h9 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h10 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h9)
  have h11 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h12 : p false 1 5 := Classical.byContradiction (fun t => c1681 h _x3 _x8 _x12 _x18 _x5 t _x14 _x19)
  have h13 : ¬ p true 2 6 := fun t => c699 h _x26 h11 h7 t h5 h8
  have h14 : ¬ p true 1 4 := fun t => c111 h _x26 h11 _x29 t h5 h2
  have h15 : ¬ p false 0 4 := fun t => c436 h t h6 h4 h12 _x21 h10
  have h16 : p true 1 5 := Classical.byContradiction (fun t => c1399 h h1 h3 h14 t _x27 h13 h9 _x42)
  have h17 : p true 0 4 := Classical.byContradiction (fun t => c4 h h15 t)
  exact c137 h _x26 h17 h5 h0 _x29 h16
theorem c10263 (_x3 : p false 0 3) (_x16 : p false 3 4) (_x21 : p false 5 6) (_x33 : p true 2 3) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c10258 h t _x26 _x29)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c10244 h t _x26 _x29)
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c10112 h t _x26 _x29)
  have h3 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h3)
  have h5 : ¬ p false 0 4 := fun t => c4881 h t _x3 h0 h2
  have h6 : ¬ p false 1 5 := fun t => c536 h _x3 h0 t _x21 h4 _x16
  have h7 : p true 0 4 := Classical.byContradiction (fun t => c4 h h5 t)
  have h8 : p true 1 5 := Classical.byContradiction (fun t => c10 h h6 t)
  exact c137 h _x26 h7 h1 _x33 _x29 h8
theorem c10264 (_x16 : p false 3 4) (_x21 : p false 5 6) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x27 : ¬ p true 0 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : ¬ p true 1 2 := fun t => c10261 h t _x27 _x26 _x29
  have h3 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h2)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h5 : p false 0 1 := Classical.byContradiction (fun t => c10258 h t _x26 _x29)
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c10244 h t _x26 _x29)
  have h7 : p false 0 2 := Classical.byContradiction (fun t => c10112 h t _x26 _x29)
  have h8 : p true 3 6 := Classical.byContradiction (fun t => c10020 h t _x26 _x29)
  have h9 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h10 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h11 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h10)
  have h12 : ¬ p false 1 3 := fun t => c190 h h4 h7 h3 t _x16 h11
  have h13 : ¬ p false 0 3 := fun t => c10263 h t _x16 _x21 h0 _x26 _x29
  have h14 : p true 0 3 := Classical.byContradiction (fun t => c3 h h13 t)
  have h15 : ¬ p true 2 6 := fun t => c699 h _x26 h14 h8 t h6 h9
  have h16 : ¬ p true 1 4 := fun t => c111 h _x26 h14 _x29 t h6 h1
  have h17 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h15)
  have h18 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h16)
  have h19 : ¬ p false 4 5 := fun t => c400 h h7 h5 h18 t _x21 h17
  have h20 : ¬ p false 3 6 := fun t => c172 h h7 h5 h18 _x16 t h17
  have h21 : ¬ p false 0 5 := fun t => c432 h t h7 h3 h18 h11 _x21
  have h22 : p true 5 6 := Classical.byContradiction (fun t => c10262 h h13 h20 h19 h21 t h12 _x21 _x12 _x14 _x27 _x26 _x29)
  have h23 : ¬ p true 0 4 := fun t => c705 h t h14 h8 h22 h1 h6
  have h24 : ¬ p false 0 4 := fun t => c6366 h h21 t h19 _x16 h18 h5 h17 h11 h13 _x14 _x12 h7
  exact c4 h h24 h23
theorem c10265 (_x3 : ¬ p false 0 3) (_x9 : p false 1 4) (_x42 : ¬ p true 5 6) (_x21 : p false 5 6) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x27 : ¬ p true 0 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 1 2 := fun t => c10261 h t _x27 _x26 _x29
  have h1 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h0)
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c10112 h t _x26 _x29)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h4 : ¬ p false 4 5 := fun t => c430 h h3 h2 h1 _x9 t _x21
  have h5 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h5)
  have h7 : ¬ p false 0 5 := fun t => c432 h t h2 h1 _x9 h6 _x21
  have h8 : ¬ p false 3 4 := fun t => c10264 h t _x21 _x12 _x14 _x27 _x26 _x29
  have h9 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h10 : ¬ p true 0 1 := fun t => c10249 h _x14 t _x26 _x29
  have h11 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h12 : p true 2 4 := Classical.byContradiction (fun t => c10244 h t _x26 _x29)
  have h13 : p true 3 6 := Classical.byContradiction (fun t => c10020 h t _x26 _x29)
  have h14 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h15 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h16 : ¬ p true 2 6 := fun t => c699 h _x26 h15 h13 t h12 h14
  have h17 : ¬ p true 1 4 := fun t => c111 h _x26 h15 _x29 t h12 h11
  have h18 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h16)
  have h19 : p true 1 5 := Classical.byContradiction (fun t => c1399 h h10 h0 h17 t _x27 h16 h5 _x42)
  have h20 : ¬ p false 0 4 := fun t => c10156 h _x3 h7 h4 _x9 t _x12 h18 _x14 h8 _x21 h1 h3 h2 h6
  have h21 : ¬ p true 0 4 := fun t => c137 h _x26 t h12 h9 _x29 h19
  exact c4 h h20 h21
theorem c10266 (_x9 : p false 1 4) (_x42 : ¬ p true 5 6) (_x21 : p false 5 6) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x27 : ¬ p true 0 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h1 : ¬ p true 0 1 := fun t => c10249 h _x14 t _x26 _x29
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : ¬ p true 1 2 := fun t => c10261 h t _x27 _x26 _x29
  have h4 : p false 0 1 := Classical.byContradiction (fun t => c10258 h t _x26 _x29)
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c10244 h t _x26 _x29)
  have h6 : p false 0 2 := Classical.byContradiction (fun t => c10112 h t _x26 _x29)
  have h7 : p true 3 6 := Classical.byContradiction (fun t => c10020 h t _x26 _x29)
  have h8 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h9 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h8)
  have h10 : p false 0 3 := Classical.byContradiction (fun t => c10265 h t _x9 _x42 _x21 _x12 _x14 _x27 _x26 _x29)
  have h11 : ¬ p false 0 4 := fun t => c4881 h t h10 h4 h6
  have h12 : ¬ p false 3 5 := fun t => c524 h h10 h4 _x9 h9 _x21 t
  have h13 : p true 0 4 := Classical.byContradiction (fun t => c4 h h11 t)
  have h14 : p true 3 5 := Classical.byContradiction (fun t => c17 h h12 t)
  have h15 : ¬ p true 1 5 := fun t => c137 h _x26 h13 h5 h0 _x29 t
  have h16 : ¬ p true 1 4 := fun t => c133 h _x26 h13 t _x29 h0 h2
  have h17 : ¬ p true 2 6 := fun t => c713 h _x26 h13 h5 t h7 h14
  exact c1399 h h1 h3 h16 h15 _x27 h17 h8 _x42
theorem c10267 (_x42 : ¬ p true 5 6) (_x21 : p false 5 6) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x27 : ¬ p true 0 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h1 : ¬ p true 0 1 := fun t => c10249 h _x14 t _x26 _x29
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c10244 h t _x26 _x29)
  have h4 : p true 3 6 := Classical.byContradiction (fun t => c10020 h t _x26 _x29)
  have h5 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h6 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h7 : ¬ p false 1 4 := fun t => c10266 h t _x42 _x21 _x12 _x14 _x27 _x26 _x29
  have h8 : p true 1 4 := Classical.byContradiction (fun t => c9 h h7 t)
  have h9 : ¬ p true 0 3 := fun t => c111 h _x26 t _x29 h8 h3 h2
  have h10 : ¬ p true 0 4 := fun t => c133 h _x26 t h8 _x29 h0 h2
  have h11 : ¬ p true 2 6 := fun t => c821 h h8 _x29 h4 t h2 h5
  have h12 : ¬ p true 0 2 := fun t => c83 h _x26 t h0 _x29 h8 h5
  have h13 : ¬ p true 1 6 := fun t => c843 h t h8 h5 h2 h0 h4
  exact c1159 h h1 h12 h9 h10 h13 h11 h6 _x42
theorem c10268 (_x21 : p false 5 6) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x27 : ¬ p true 0 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : ¬ p true 1 2 := fun t => c10261 h t _x27 _x26 _x29
  have h3 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h2)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h5 : p false 0 1 := Classical.byContradiction (fun t => c10258 h t _x26 _x29)
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c10244 h t _x26 _x29)
  have h7 : p false 0 2 := Classical.byContradiction (fun t => c10112 h t _x26 _x29)
  have h8 : p true 3 6 := Classical.byContradiction (fun t => c10020 h t _x26 _x29)
  have h9 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h10 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h9)
  have h11 : ¬ p false 3 4 := fun t => c10264 h t _x21 _x12 _x14 _x27 _x26 _x29
  have h12 : p true 5 6 := Classical.byContradiction (fun t => c10267 h t _x21 _x12 _x14 _x27 _x26 _x29)
  have h13 : ¬ p true 1 4 := fun t => c825 h t _x29 h8 h12 h1 h6
  have h14 : ¬ p true 0 4 := fun t => c709 h _x26 t h6 h0 h8 h12
  have h15 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h13)
  have h16 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h14)
  have h17 : ¬ p false 0 5 := fun t => c432 h t h7 h3 h15 h10 _x21
  have h18 : ¬ p false 4 5 := fun t => c430 h h4 h7 h3 h15 t _x21
  have h19 : ¬ p false 0 3 := fun t => c4881 h h16 t h5 h7
  have h20 : ¬ p false 1 5 := fun t => c436 h h16 h7 h3 t _x21 h10
  have h21 : ¬ p false 3 6 := fun t => c9770 h h16 _x14 h15 h5 h3 h19 h7 h4 t _x26 _x29
  exact c1671 h h19 _x12 h11 h21 h17 h20 _x14 h18
theorem c10269 (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x27 : ¬ p true 0 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : ¬ p true 1 2 := fun t => c10261 h t _x27 _x26 _x29
  have h2 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h1)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h4 : p false 0 1 := Classical.byContradiction (fun t => c10258 h t _x26 _x29)
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c10244 h t _x26 _x29)
  have h6 : p false 0 2 := Classical.byContradiction (fun t => c10112 h t _x26 _x29)
  have h7 : p true 3 6 := Classical.byContradiction (fun t => c10020 h t _x26 _x29)
  have h8 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h9 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h10 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h9)
  have h11 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h12 : ¬ p false 5 6 := fun t => c10268 h t _x12 _x14 _x27 _x26 _x29
  have h13 : p true 5 6 := Classical.byContradiction (fun t => c21 h h12 t)
  have h14 : ¬ p true 1 4 := fun t => c825 h t _x29 h7 h13 h0 h5
  have h15 : ¬ p true 1 6 := fun t => c791 h t _x29 h11 h5 h8 h13
  have h16 : ¬ p true 0 4 := fun t => c709 h _x26 t h5 h11 h7 h13
  have h17 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h14)
  have h18 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h15)
  have h19 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h16)
  have h20 : ¬ p false 0 3 := fun t => c4881 h h19 t h4 h6
  have h21 : ¬ p false 3 6 := fun t => c9770 h h19 _x14 h17 h4 h2 h20 h6 h3 t _x26 _x29
  have h22 : p true 0 3 := Classical.byContradiction (fun t => c3 h h20 t)
  have h23 : ¬ p true 2 6 := fun t => c699 h _x26 h22 h7 t h5 h8
  have h24 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h23)
  have h25 : p false 3 4 := Classical.byContradiction (fun t => c10192 h h24 h21 h17 h19 h12 h20 _x12 _x14 t h4 h2 h3 h6 h10)
  have h26 : ¬ p false 1 3 := fun t => c218 h h19 h6 h24 h18 t h25
  have h27 : ¬ p false 4 5 := fun t => c9585 h h25 h18 h24 h17 h20 h6 h3 h4 t
  have h28 : p false 0 5 := Classical.byContradiction (fun t => c6357 h h25 h12 t h27 h17 h4 h24 h10 h20 _x14 _x12 h6)
  have h29 : p false 1 5 := Classical.byContradiction (fun t => c8209 h t h26 h12 _x12 h18 h17 h20 h27 h24 h21 h19)
  exact c462 h h28 h6 h24 h10 h17 h29
theorem c10272 (_x9 : p false 1 4) (_x42 : ¬ p true 5 6) (_x21 : p false 5 6) (_x14 : ¬ p false 2 5) (_x27 : ¬ p true 0 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c10258 h t _x26 _x29)
  have h1 : ¬ p true 1 2 := fun t => c10261 h t _x27 _x26 _x29
  have h2 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h1)
  have h3 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h3)
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h6 : p false 2 3 := Classical.byContradiction (fun t => c10269 h t _x14 _x27 _x26 _x29)
  have h7 : ¬ p false 3 4 := fun t => c142 h h5 h0 h2 h6 t h4
  have h8 : ¬ p true 0 1 := fun t => c10249 h _x14 t _x26 _x29
  have h9 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h10 : p true 2 4 := Classical.byContradiction (fun t => c10244 h t _x26 _x29)
  have h11 : p false 0 2 := Classical.byContradiction (fun t => c10112 h t _x26 _x29)
  have h12 : p true 3 6 := Classical.byContradiction (fun t => c10020 h t _x26 _x29)
  have h13 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h14 : ¬ p false 1 3 := fun t => c202 h h5 h11 h6 t _x9 h4
  have h15 : ¬ p false 0 5 := fun t => c432 h t h11 h2 _x9 h4 _x21
  have h16 : ¬ p false 4 5 := fun t => c430 h h5 h11 h2 _x9 t _x21
  have h17 : ¬ p false 0 3 := fun t => c234 h h5 t h6 h2 _x9 h4
  have h18 : ¬ p false 3 6 := fun t => c176 h h11 h0 _x9 h4 t h6
  have h19 : p false 1 5 := Classical.byContradiction (fun t => c1676 h h17 h14 h7 h18 h15 t _x14 h16)
  have h20 : p true 0 3 := Classical.byContradiction (fun t => c3 h h17 t)
  have h21 : ¬ p false 0 4 := fun t => c436 h t h11 h2 h19 _x21 h4
  have h22 : ¬ p true 2 6 := fun t => c699 h _x26 h20 h12 t h10 h13
  have h23 : ¬ p true 1 4 := fun t => c111 h _x26 h20 _x29 t h10 h9
  have h24 : p true 0 4 := Classical.byContradiction (fun t => c4 h h21 t)
  have h25 : p true 1 5 := Classical.byContradiction (fun t => c1399 h h8 h1 h23 t _x27 h22 h3 _x42)
  exact c113 h h24 h20 _x29 h25 h9 h10
theorem c10273 (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) (_x12 : p false 2 3) (_x35 : p true 2 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c10258 h t _x26 _x29)
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c10244 h t _x26 _x29)
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c10112 h t _x26 _x29)
  have h4 : p true 3 6 := Classical.byContradiction (fun t => c10020 h t _x26 _x29)
  have h5 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h5)
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h8 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h9 : ¬ p true 0 3 := fun t => c111 h _x26 t _x29 h7 h2 _x35
  have h10 : ¬ p false 0 3 := fun t => c7874 h h1 _x26 h6 h3 _x12 h4 t h8 h7 h0
  exact c3 h h10 h9
theorem c10274 (_x21 : p false 5 6) (_x14 : ¬ p false 2 5) (_x27 : ¬ p true 0 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c10258 h t _x26 _x29)
  have h1 : ¬ p true 1 2 := fun t => c10261 h t _x27 _x26 _x29
  have h2 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h1)
  have h3 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h3)
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h6 : p false 2 3 := Classical.byContradiction (fun t => c10269 h t _x14 _x27 _x26 _x29)
  have h7 : ¬ p false 3 4 := fun t => c142 h h5 h0 h2 h6 t h4
  have h8 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h9 : p true 2 4 := Classical.byContradiction (fun t => c10244 h t _x26 _x29)
  have h10 : p false 0 2 := Classical.byContradiction (fun t => c10112 h t _x26 _x29)
  have h11 : p true 3 6 := Classical.byContradiction (fun t => c10020 h t _x26 _x29)
  have h12 : ¬ p false 3 5 := fun t => c262 h h5 h0 h2 h6 t _x21
  have h13 : p false 1 4 := Classical.byContradiction (fun t => c10273 h t h12 h6 h8 _x26 _x29)
  have h14 : ¬ p false 1 3 := fun t => c202 h h5 h10 h6 t h13 h4
  have h15 : ¬ p false 0 5 := fun t => c432 h t h10 h2 h13 h4 _x21
  have h16 : ¬ p false 4 5 := fun t => c430 h h5 h10 h2 h13 t _x21
  have h17 : ¬ p false 0 3 := fun t => c234 h h5 t h6 h2 h13 h4
  have h18 : ¬ p false 3 6 := fun t => c176 h h10 h0 h13 h4 t h6
  have h19 : p true 5 6 := Classical.byContradiction (fun t => c10272 h h13 t _x21 _x14 _x27 _x26 _x29)
  have h20 : p false 1 5 := Classical.byContradiction (fun t => c1676 h h17 h14 h7 h18 h15 t _x14 h16)
  have h21 : p true 0 3 := Classical.byContradiction (fun t => c3 h h17 t)
  have h22 : ¬ p false 0 4 := fun t => c436 h t h10 h2 h20 _x21 h4
  have h23 : ¬ p true 0 4 := fun t => c705 h t h21 h11 h19 h8 h9
  exact c4 h h22 h23
theorem c10275 (_x14 : ¬ p false 2 5) (_x27 : ¬ p true 0 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 1 2 := fun t => c10261 h t _x27 _x26 _x29
  have h1 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h0)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c10258 h t _x26 _x29)
  have h4 : p true 2 4 := Classical.byContradiction (fun t => c10244 h t _x26 _x29)
  have h5 : p false 0 2 := Classical.byContradiction (fun t => c10112 h t _x26 _x29)
  have h6 : p true 3 6 := Classical.byContradiction (fun t => c10020 h t _x26 _x29)
  have h7 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h8 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h9 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h8)
  have h10 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h11 : p false 2 3 := Classical.byContradiction (fun t => c10269 h t _x14 _x27 _x26 _x29)
  have h12 : ¬ p false 3 4 := fun t => c142 h h2 h3 h1 h11 t h9
  have h13 : p true 3 4 := Classical.byContradiction (fun t => c16 h h12 t)
  have h14 : ¬ p false 5 6 := fun t => c10274 h t _x14 _x27 _x26 _x29
  have h15 : p true 5 6 := Classical.byContradiction (fun t => c21 h h14 t)
  have h16 : ¬ p true 1 4 := fun t => c825 h t _x29 h6 h15 h10 h4
  have h17 : ¬ p true 1 6 := fun t => c803 h t _x29 h13 h4 h10 h15
  have h18 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h16)
  have h19 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h17)
  have h20 : ¬ p false 1 3 := fun t => c202 h h2 h5 h11 t h18 h9
  have h21 : ¬ p false 0 3 := fun t => c234 h h2 t h11 h1 h18 h9
  have h22 : ¬ p false 3 6 := fun t => c176 h h5 h3 h18 h9 t h11
  have h23 : p true 0 3 := Classical.byContradiction (fun t => c3 h h21 t)
  have h24 : p false 0 5 := Classical.byContradiction (fun t => c10201 h t h22 h14 h21 h20 _x14 h12 h3 h1 h2 h5 h9)
  have h25 : ¬ p true 2 6 := fun t => c699 h _x26 h23 h6 t h4 h7
  have h26 : ¬ p false 4 5 := fun t => c438 h h24 h5 h1 h19 h9 t
  have h27 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h25)
  have h28 : p false 1 5 := Classical.byContradiction (fun t => c1672 h h21 h20 h12 h22 t _x14 h26 h14)
  exact c462 h h24 h5 h27 h9 h18 h28
theorem c10276 (_x12 : ¬ p false 2 3) (_x21 : p false 5 6) (_x27 : ¬ p true 0 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 5 := Classical.byContradiction (fun t => c10275 h t _x27 _x26 _x29)
  have h1 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h1)
  have h3 : ¬ p true 1 2 := fun t => c10261 h t _x27 _x26 _x29
  have h4 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h3)
  have h5 : p false 0 1 := Classical.byContradiction (fun t => c10258 h t _x26 _x29)
  have h6 : ¬ p false 0 4 := fun t => c388 h t h5 h4 h0 _x21 h2
  have h7 : p true 0 4 := Classical.byContradiction (fun t => c4 h h6 t)
  have h8 : p true 3 6 := Classical.byContradiction (fun t => c10020 h t _x26 _x29)
  have h9 : p false 0 2 := Classical.byContradiction (fun t => c10112 h t _x26 _x29)
  have h10 : ¬ p false 1 4 := fun t => c404 h h9 h5 t h2 _x21 h0
  have h11 : p true 1 4 := Classical.byContradiction (fun t => c9 h h10 t)
  have h12 : ¬ p true 5 6 := fun t => c589 h _x26 h7 h11 _x29 h8 t
  have h13 : ¬ p true 0 1 := fun t => c10254 h _x21 h4 _x27 t _x26 _x29
  have h14 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h15 : ¬ p false 4 5 := fun t => c386 h h14 h5 h4 h0 t h2
  have h16 : p true 2 4 := Classical.byContradiction (fun t => c10244 h t _x26 _x29)
  have h17 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h18 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h19 : ¬ p true 1 5 := fun t => c137 h _x26 h7 h16 h18 _x29 t
  have h20 : ¬ p true 2 5 := fun t => c133 h _x26 h7 h11 _x29 h18 t
  have h21 : ¬ p true 0 2 := fun t => c83 h _x26 t h18 _x29 h11 h17
  have h22 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h19)
  have h23 : ¬ p false 2 4 := fun t => c416 h h9 h5 h22 _x21 h2 t
  have h24 : p false 3 5 := Classical.byContradiction (fun t => c7543 h h23 _x29 h10 t)
  have h25 : ¬ p false 3 6 := fun t => c266 h h14 h5 h4 h0 h24 t
  have h26 : ¬ p false 1 3 := fun t => c310 h h14 h9 h4 t h24 _x21
  have h27 : p false 0 3 := Classical.byContradiction (fun t => c1631 h t h26 _x12 h25 h6 h10 h23 h15)
  have h28 : ¬ p false 2 6 := fun t => c272 h h27 h5 h4 t _x21 h24
  have h29 : ¬ p false 1 6 := fun t => c320 h h27 h9 h4 t _x21 h24
  have h30 : p true 2 6 := Classical.byContradiction (fun t => c15 h h28 t)
  have h31 : p true 1 6 := Classical.byContradiction (fun t => c11 h h29 t)
  have h32 : ¬ p true 0 3 := fun t => c699 h _x26 t h8 h30 h16 h17
  have h33 : ¬ p true 3 5 := fun t => c713 h _x26 h7 h16 h30 h8 t
  exact c3178 h h21 h13 h32 h12 h18 h33 h31 h19 h16 h20 _x29
theorem c10277 (_x21 : p false 5 6) (_x27 : ¬ p true 0 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 5 := Classical.byContradiction (fun t => c10275 h t _x27 _x26 _x29)
  have h1 : ¬ p true 1 2 := fun t => c10261 h t _x27 _x26 _x29
  have h2 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h1)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h4 : p false 0 1 := Classical.byContradiction (fun t => c10258 h t _x26 _x29)
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c10244 h t _x26 _x29)
  have h6 : p false 0 2 := Classical.byContradiction (fun t => c10112 h t _x26 _x29)
  have h7 : p true 3 6 := Classical.byContradiction (fun t => c10020 h t _x26 _x29)
  have h8 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h9 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h8)
  have h10 : ¬ p false 0 4 := fun t => c388 h t h4 h2 h0 _x21 h9
  have h11 : ¬ p false 1 4 := fun t => c404 h h6 h4 t h9 _x21 h0
  have h12 : p true 0 4 := Classical.byContradiction (fun t => c4 h h10 t)
  have h13 : p true 1 4 := Classical.byContradiction (fun t => c9 h h11 t)
  have h14 : ¬ p true 5 6 := fun t => c589 h _x26 h12 h13 _x29 h7 t
  have h15 : p false 2 3 := Classical.byContradiction (fun t => c10276 h t _x21 _x27 _x26 _x29)
  have h16 : ¬ p false 3 5 := fun t => c262 h h3 h4 h2 h15 t _x21
  have h17 : p true 3 5 := Classical.byContradiction (fun t => c17 h h16 t)
  have h18 : ¬ p true 2 5 := fun t => c10273 h h11 h16 h15 t _x26 _x29
  have h19 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 h11 h16)
  have h20 : ¬ p true 0 2 := fun t => c5792 h h15 _x29 h17 t
  have h21 : ¬ p true 1 6 := fun t => c593 h _x26 h12 h13 t h7 h17
  have h22 : ¬ p false 1 5 := fun t => c406 h h3 h4 t h0 h19 h9
  have h23 : p true 2 3 := Classical.byContradiction (fun t => c1604 h h20 h1 t h18 _x27 h21 h8 h14)
  have h24 : p true 1 5 := Classical.byContradiction (fun t => c10 h h22 t)
  exact c137 h _x26 h12 h5 h23 _x29 h24
theorem c10278 (_x16 : p false 3 4) (_x9 : p false 1 4) (_x10 : ¬ p false 1 5) (_x4 : p false 0 4) (_x12 : ¬ p false 2 3) (_x14 : p false 2 5) (_x7 : p false 1 2) (_x6 : p false 0 6) (_x1 : p false 0 1) (_x2 : p false 0 2) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x20 : p false 4 6) (_x26 : p true 0 5) : False := by
  have h0 : ¬ p false 0 3 := fun t => c4881 h _x4 t _x1 _x2
  have h1 : ¬ p false 1 3 := fun t => c190 h _x6 _x2 _x7 t _x16 _x20
  have h2 : ¬ p false 3 6 := fun t => c194 h _x6 _x2 _x7 _x9 _x16 t
  exact c10188 h _x4 h0 _x10 _x14 h2 _x12 h1 _x1 _x7 _x6 _x39 _x40 _x20 _x26
theorem c10279 (_x12 : ¬ p false 2 3) (_x27 : ¬ p true 0 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 5 6 := fun t => c10277 h t _x27 _x26 _x29
  have h1 : p true 5 6 := Classical.byContradiction (fun t => c21 h h0 t)
  have h2 : ¬ p true 1 2 := fun t => c10261 h t _x27 _x26 _x29
  have h3 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h2)
  have h4 : p false 0 1 := Classical.byContradiction (fun t => c10258 h t _x26 _x29)
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h6 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h6)
  have h8 : p false 2 5 := Classical.byContradiction (fun t => c10275 h t _x27 _x26 _x29)
  have h9 : ¬ p false 4 5 := fun t => c386 h h5 h4 h3 h8 t h7
  have h10 : p true 2 4 := Classical.byContradiction (fun t => c10244 h t _x26 _x29)
  have h11 : p false 0 2 := Classical.byContradiction (fun t => c10112 h t _x26 _x29)
  have h12 : p true 3 6 := Classical.byContradiction (fun t => c10020 h t _x26 _x29)
  have h13 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h14 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h15 : ¬ p true 1 6 := fun t => c791 h t _x29 h14 h10 h13 h1
  have h16 : ¬ p true 0 4 := fun t => c709 h _x26 t h10 h14 h12 h1
  have h17 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h15)
  have h18 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h16)
  have h19 : ¬ p false 1 5 := fun t => c452 h h18 h11 h8 t h17 h7
  have h20 : ¬ p false 0 5 := fun t => c486 h t h18 h7 h17 h3 h8
  have h21 : ¬ p false 0 3 := fun t => c4881 h h18 t h4 h11
  have h22 : p true 1 5 := Classical.byContradiction (fun t => c10 h h19 t)
  have h23 : ¬ p true 1 4 := fun t => c829 h h22 t h10 h14 h12 h1
  have h24 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h23)
  have h25 : ¬ p false 3 4 := fun t => c10278 h t h24 h19 h18 _x12 h8 h3 h5 h4 h11 h12 h13 h7 _x26
  have h26 : p false 3 6 := Classical.byContradiction (fun t => c1669 h h21 _x12 h25 t h20 h19 h9 h0)
  have h27 : p false 1 3 := Classical.byContradiction (fun t => c1684 h h21 t _x12 h25 h20 h19 h9 h0)
  exact c192 h h18 h11 h3 h27 h26 h7
theorem c10280 (_x27 : ¬ p true 0 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c10258 h t _x26 _x29)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c10244 h t _x26 _x29)
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c10112 h t _x26 _x29)
  have h3 : p true 3 6 := Classical.byContradiction (fun t => c10020 h t _x26 _x29)
  have h4 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h5 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h5)
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h8 : ¬ p true 1 2 := fun t => c10261 h t _x27 _x26 _x29
  have h9 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h8)
  have h10 : p false 2 5 := Classical.byContradiction (fun t => c10275 h t _x27 _x26 _x29)
  have h11 : ¬ p false 4 5 := fun t => c386 h h7 h0 h9 h10 t h6
  have h12 : ¬ p false 5 6 := fun t => c10277 h t _x27 _x26 _x29
  have h13 : p true 5 6 := Classical.byContradiction (fun t => c21 h h12 t)
  have h14 : p false 2 3 := Classical.byContradiction (fun t => c10279 h t _x27 _x26 _x29)
  have h15 : ¬ p false 3 4 := fun t => c142 h h7 h0 h9 h14 t h6
  have h16 : ¬ p false 1 4 := fun t => c10243 h h7 h9 h10 h14 h0 t h2 h6
  have h17 : p true 3 4 := Classical.byContradiction (fun t => c16 h h15 t)
  have h18 : p true 1 4 := Classical.byContradiction (fun t => c9 h h16 t)
  have h19 : ¬ p true 0 4 := fun t => c589 h _x26 t h18 _x29 h3 h13
  have h20 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h19)
  have h21 : ¬ p false 0 3 := fun t => c4881 h h20 t h0 h2
  have h22 : ¬ p false 3 6 := fun t => c144 h h20 h0 h9 h14 t h6
  have h23 : p true 0 3 := Classical.byContradiction (fun t => c3 h h21 t)
  have h24 : ¬ p true 2 6 := fun t => c699 h _x26 h23 h3 t h1 h4
  have h25 : ¬ p true 1 6 := fun t => c565 h _x26 h23 h17 h18 t h13
  have h26 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h24)
  have h27 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h25)
  have h28 : ¬ p false 1 5 := fun t => c408 h h20 h0 t h10 h26 h6
  have h29 : ¬ p false 1 3 := fun t => c156 h h20 h0 t h14 h26 h6
  have h30 : ¬ p false 0 5 := fun t => c486 h t h20 h6 h27 h9 h10
  exact c1674 h h21 h29 h15 h22 h30 h28 h11 h12
theorem c10281 (_x24 : p true 0 3) (_x42 : p true 5 6) (_x28 : ¬ p true 1 2) (_x37 : ¬ p true 3 4) (_x35 : p true 2 5) (_x33 : ¬ p true 2 3) (_x30 : ¬ p true 1 4) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x41 : ¬ p true 4 6) (_x26 : p true 0 5) : False := by
  have h0 : ¬ p true 2 6 := fun t => c699 h _x26 _x24 _x39 t _x34 _x40
  have h1 : ¬ p true 0 2 := fun t => c641 h _x24 t _x34 _x40 _x42 _x39
  have h2 : ¬ p true 0 4 := fun t => c705 h t _x24 _x39 _x42 _x35 _x34
  exact c1505 h h1 _x28 _x33 h0 h2 _x30 _x37 _x41
theorem c10282 (_x14 : ¬ p false 2 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h1 : p true 3 6 := Classical.byContradiction (fun t => c10020 h t _x26 _x29)
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c10244 h t _x26 _x29)
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c10280 h t _x26 _x29)
  have h4 : ¬ p true 2 3 := fun t => c739 h h3 _x26 h0 h2 t h1
  have h5 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h4)
  have h6 : ¬ p true 1 4 := fun t => c619 h h3 _x26 h0 t _x29 h1
  have h7 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h6)
  have h8 : p false 0 1 := Classical.byContradiction (fun t => c10258 h t _x26 _x29)
  have h9 : p false 0 2 := Classical.byContradiction (fun t => c10112 h t _x26 _x29)
  have h10 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h11 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h10)
  have h12 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h13 : ¬ p true 0 1 := fun t => c10249 h _x14 t _x26 _x29
  have h14 : ¬ p true 3 4 := fun t => c733 h h3 _x26 h12 h2 t h1
  have h15 : ¬ p true 1 2 := fun t => c375 h h3 _x26 h12 t _x29 h1
  have h16 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h14)
  have h17 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h15)
  have h18 : ¬ p false 1 6 := fun t => c188 h h9 h8 t h11 h16 h5
  have h19 : ¬ p false 0 6 := fun t => c142 h t h8 h17 h5 h16 h11
  have h20 : p true 1 6 := Classical.byContradiction (fun t => c11 h h18 t)
  have h21 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t h19 _x29)
  have h22 : ¬ p false 5 6 := fun t => c748 h h7 h17 h5 h21 t h11
  have h23 : p true 5 6 := Classical.byContradiction (fun t => c21 h h22 t)
  have h24 : ¬ p true 0 3 := fun t => c10281 h t h23 h15 h14 h12 h4 h6 h2 h1 h0 h10 _x26
  have h25 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h24)
  have h26 : ¬ p false 0 4 := fun t => c4881 h t h25 h8 h9
  have h27 : p true 0 4 := Classical.byContradiction (fun t => c4 h h26 t)
  have h28 : ¬ p true 1 5 := fun t => c603 h h3 h27 h0 t _x29 h1
  have h29 : ¬ p true 3 5 := fun t => c605 h h3 h27 h0 t _x29 h20
  exact c1261 h h13 h15 h6 h28 h24 h4 h14 h29
theorem c10283 (_x3 : ¬ p false 0 3) (_x16 : ¬ p false 3 4) (_x19 : ¬ p false 4 5) (_x17 : p false 3 5) (_x21 : ¬ p false 5 6) (_x14 : p false 2 5) (_x18 : ¬ p false 3 6) (_x12 : p false 2 3) (_x9 : p false 1 4) (_x1 : p false 0 1) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x20 : p false 4 6) (_x26 : p true 0 5) : False := by
  have h0 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h1 : ¬ p true 2 6 := fun t => c699 h _x26 h0 _x39 t _x34 _x40
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h1)
  have h3 : ¬ p false 0 5 := fun t => c402 h t _x1 _x9 _x20 h2 _x14
  have h4 : ¬ p false 1 5 := fun t => c846 h t _x9 _x20 h2 _x12 _x17
  have h5 : ¬ p false 1 3 := fun t => c812 h _x9 t _x17 _x14 h2 _x20
  exact c1674 h _x3 h5 _x16 _x18 h3 h4 _x19 _x21
theorem c10284 (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h0)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h3 : p true 3 6 := Classical.byContradiction (fun t => c10020 h t _x26 _x29)
  have h4 : p false 0 2 := Classical.byContradiction (fun t => c10112 h t _x26 _x29)
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c10244 h t _x26 _x29)
  have h6 : p false 0 1 := Classical.byContradiction (fun t => c10258 h t _x26 _x29)
  have h7 : p true 0 6 := Classical.byContradiction (fun t => c10280 h t _x26 _x29)
  have h8 : ¬ p true 1 4 := fun t => c619 h h7 _x26 h2 t _x29 h3
  have h9 : ¬ p true 2 3 := fun t => c739 h h7 _x26 h2 h5 t h3
  have h10 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h8)
  have h11 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h9)
  have h12 : ¬ p false 3 6 := fun t => c176 h h4 h6 h10 h1 t h11
  have h13 : p false 2 5 := Classical.byContradiction (fun t => c10282 h t _x26 _x29)
  have h14 : ¬ p false 5 6 := fun t => c404 h h4 h6 h10 h1 t h13
  have h15 : p true 5 6 := Classical.byContradiction (fun t => c21 h h14 t)
  have h16 : ¬ p true 1 2 := fun t => c761 h _x29 t h5 h2 h15 h3
  have h17 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h16)
  have h18 : ¬ p false 0 6 := fun t => c10243 h t h17 h13 h11 h6 h10 h4 h1
  have h19 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t h18 _x29)
  have h20 : ¬ p false 4 5 := fun t => c56 h h4 h6 h10 t h19 h11
  have h21 : ¬ p false 3 4 := fun t => c52 h h4 h6 h10 t h19 h13
  have h22 : p true 3 4 := Classical.byContradiction (fun t => c16 h h21 t)
  have h23 : ¬ p true 1 6 := fun t => c621 h h7 _x26 h2 h22 _x29 t
  have h24 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h23)
  have h25 : p false 0 3 := Classical.byContradiction (fun t => c10283 h t h21 h20 h19 h14 h13 h12 h11 h10 h6 h5 h3 h2 h1 _x26)
  have h26 : ¬ p false 0 4 := fun t => c4881 h t h25 h6 h4
  have h27 : ¬ p false 2 4 := fun t => c186 h h25 h6 h24 h1 t h11
  have h28 : ¬ p false 2 6 := fun t => c174 h h25 h6 h10 h1 t h11
  exact c1818 h h26 h27 h21 h20 h18 h28 h12 h14
theorem c10285 (_x16 : p false 3 4) (_x30 : p true 1 4) (_x40 : ¬ p true 4 5) (_x24 : p true 0 3) (_x2 : ¬ p false 0 2) (_x1 : ¬ p false 0 1) (_x42 : ¬ p true 5 6) (_x9 : p false 1 4) (_x21 : p false 5 6) (_x39 : ¬ p true 3 6) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x5 : p false 0 5) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h4 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h5 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h6 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h8 : ¬ p false 1 5 := fun t => c612 h h7 _x5 t _x9 _x16 h3
  have h9 : p true 1 5 := Classical.byContradiction (fun t => c10 h h8 t)
  have h10 : ¬ p true 3 4 := fun t => c101 h _x24 h1 h5 h9 _x30 t
  have h11 : ¬ p true 0 4 := fun t => c121 h t _x24 h4 h5 h9 _x30
  have h12 : p true 1 6 := Classical.byContradiction (fun t => c1844 h h11 _x34 h10 _x40 _x27 t _x39 _x42)
  have h13 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h11)
  have h14 : p true 2 6 := Classical.byContradiction (fun t => c1843 h h11 _x34 h10 _x40 _x27 t _x39 _x42)
  have h15 : ¬ p true 3 5 := fun t => c301 h _x24 h2 h12 h14 h5 t
  have h16 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h15)
  have h17 : ¬ p false 2 6 := fun t => c736 h h7 _x5 h16 _x16 h6 t
  have h18 : ¬ p false 1 6 := fun t => c592 h _x5 h13 _x9 t h3 h16
  exact c9254 h h18 _x12 _x21 h13 _x2 h17 h16 h3 h8 h7 _x14 _x1 h0
theorem c10286 (_x30 : p true 1 4) (_x40 : ¬ p true 4 5) (_x24 : p true 0 3) (_x2 : ¬ p false 0 2) (_x1 : ¬ p false 0 1) (_x42 : ¬ p true 5 6) (_x9 : p false 1 4) (_x21 : p false 5 6) (_x39 : ¬ p true 3 6) (_x28 : p true 1 2) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h4 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h5 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h6 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h8 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h8)
  have h10 : ¬ p false 3 4 := fun t => c10285 h t _x30 _x40 _x24 _x2 _x1 _x42 _x9 _x21 _x39 _x12 _x14 _x34 _x27 h9
  have h11 : p true 3 4 := Classical.byContradiction (fun t => c16 h h10 t)
  have h12 : ¬ p true 1 5 := fun t => c101 h _x24 h1 h5 t _x30 h11
  have h13 : ¬ p true 3 5 := fun t => c53 h h1 h2 _x30 h11 t h5
  have h14 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h12)
  have h15 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h13)
  have h16 : ¬ p false 0 4 := fun t => c590 h h7 t _x9 h14 h15 h3
  have h17 : ¬ p false 2 6 := fun t => c492 h h7 h9 h14 _x9 h6 t
  have h18 : p true 0 4 := Classical.byContradiction (fun t => c4 h h16 t)
  have h19 : p true 2 6 := Classical.byContradiction (fun t => c15 h h17 t)
  have h20 : ¬ p true 1 6 := fun t => c7637 h h19 t h0 h18 h9 _x24 _x28 h6 h7 _x30
  have h21 : ¬ p true 4 6 := fun t => c157 h h18 h2 _x29 h4 h19 t
  exact c1899 h h8 h12 h13 _x40 _x27 h20 _x39 h21
theorem c10287 (_x25 : ¬ p true 0 4) (_x16 : p false 3 4) (_x30 : ¬ p true 1 4) (_x40 : ¬ p true 4 5) (_x24 : p true 0 3) (_x2 : ¬ p false 0 2) (_x1 : ¬ p false 0 1) (_x42 : ¬ p true 5 6) (_x9 : p false 1 4) (_x21 : p false 5 6) (_x39 : ¬ p true 3 6) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h1 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : ¬ p false 1 5 := fun t => c612 h h0 h3 t _x9 _x16 h1
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h6 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h8 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h9 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h10 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h11 : p true 2 6 := Classical.byContradiction (fun t => c8180 h _x30 _x34 _x42 _x27 t h6 h7 _x39 h8 _x25 _x29)
  have h12 : p true 1 6 := Classical.byContradiction (fun t => c1854 h _x25 _x30 _x34 _x40 _x27 t _x39 _x42)
  have h13 : ¬ p true 3 5 := fun t => c301 h _x24 h7 h12 h11 h8 t
  have h14 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h13)
  have h15 : ¬ p false 2 6 := fun t => c736 h h0 h3 h14 _x16 h9 t
  have h16 : ¬ p false 1 6 := fun t => c592 h h3 h10 _x9 t h1 h14
  exact c9254 h h16 _x12 _x21 h10 _x2 h15 h14 h1 h4 h0 _x14 _x1 h5
theorem c10288 (_x16 : p false 3 4) (_x30 : ¬ p true 1 4) (_x40 : ¬ p true 4 5) (_x24 : p true 0 3) (_x2 : ¬ p false 0 2) (_x1 : ¬ p false 0 1) (_x42 : ¬ p true 5 6) (_x9 : p false 1 4) (_x21 : p false 5 6) (_x39 : ¬ p true 3 6) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h1 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h5 : ¬ p false 1 3 := fun t => c618 h h0 h3 h4 _x9 t h1
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h7 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h8 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h9 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h10 : ¬ p false 1 5 := fun t => c612 h h0 h3 t _x9 _x16 h1
  have h11 : p true 1 5 := Classical.byContradiction (fun t => c10 h h10 t)
  have h12 : p true 0 4 := Classical.byContradiction (fun t => c10287 h t _x16 _x30 _x40 _x24 _x2 _x1 _x42 _x9 _x21 _x39 _x12 _x14 _x34 _x27 _x29)
  have h13 : ¬ p true 3 4 := fun t => c59 h h12 h6 h11 h8 h7 t
  have h14 : p true 2 6 := Classical.byContradiction (fun t => c1838 h _x30 _x34 h13 _x40 _x27 t _x39 _x42)
  have h15 : p true 1 6 := Classical.byContradiction (fun t => c1839 h _x30 _x34 h13 _x40 _x27 t _x39 _x42)
  have h16 : ¬ p true 3 5 := fun t => c301 h _x24 h6 h15 h14 h8 t
  have h17 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h16)
  have h18 : ¬ p false 2 6 := fun t => c736 h h0 h3 h17 _x16 h9 t
  have h19 : ¬ p false 1 6 := fun t => c616 h h0 h3 h17 _x16 _x9 t
  exact c1174 h _x1 h5 h10 h19 _x2 _x12 _x14 h18
theorem c10289 (_x25 : ¬ p true 0 4) (_x30 : ¬ p true 1 4) (_x40 : ¬ p true 4 5) (_x24 : p true 0 3) (_x2 : ¬ p false 0 2) (_x1 : ¬ p false 0 1) (_x42 : ¬ p true 5 6) (_x9 : p false 1 4) (_x21 : p false 5 6) (_x39 : ¬ p true 3 6) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h5 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h7 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h7)
  have h9 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h10 : p true 2 6 := Classical.byContradiction (fun t => c8180 h _x30 _x34 _x42 _x27 t h1 h2 _x39 h4 _x25 _x29)
  have h11 : p true 1 6 := Classical.byContradiction (fun t => c1854 h _x25 _x30 _x34 _x40 _x27 t _x39 _x42)
  have h12 : ¬ p true 3 5 := fun t => c301 h _x24 h2 h11 h10 h4 t
  have h13 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h12)
  have h14 : ¬ p false 2 6 := fun t => c712 h h8 h9 h5 t h3 h13
  have h15 : ¬ p false 1 5 := fun t => c590 h h6 h9 _x9 t h13 h3
  have h16 : ¬ p false 1 6 := fun t => c592 h h8 h9 _x9 t h3 h13
  exact c9254 h h16 _x12 _x21 h9 _x2 h14 h13 h3 h15 h6 _x14 _x1 h0
theorem c10290 (_x40 : ¬ p true 4 5) (_x24 : p true 0 3) (_x2 : ¬ p false 0 2) (_x1 : ¬ p false 0 1) (_x42 : ¬ p true 5 6) (_x9 : p false 1 4) (_x21 : p false 5 6) (_x39 : ¬ p true 3 6) (_x28 : p true 1 2) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h6 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h6)
  have h8 : ¬ p true 1 4 := fun t => c10286 h t _x40 _x24 _x2 _x1 _x42 _x9 _x21 _x39 _x28 _x12 _x14 _x34 _x27 _x29
  have h9 : ¬ p false 3 4 := fun t => c10288 h t h8 _x40 _x24 _x2 _x1 _x42 _x9 _x21 _x39 _x12 _x14 _x34 _x27 _x29
  have h10 : p true 3 4 := Classical.byContradiction (fun t => c16 h h9 t)
  have h11 : p true 0 4 := Classical.byContradiction (fun t => c10289 h t h8 _x40 _x24 _x2 _x1 _x42 _x9 _x21 _x39 _x12 _x14 _x34 _x27 _x29)
  have h12 : ¬ p true 1 5 := fun t => c59 h h11 h1 t h3 h2 h10
  have h13 : ¬ p true 3 5 := fun t => c31 h h11 h1 _x28 h3 t h10
  have h14 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h12)
  have h15 : ¬ p false 2 6 := fun t => c492 h h5 h7 h14 _x9 h4 t
  have h16 : p true 2 6 := Classical.byContradiction (fun t => c15 h h15 t)
  have h17 : ¬ p true 4 6 := fun t => c157 h h11 h1 _x29 h2 h16 t
  have h18 : ¬ p true 1 6 := fun t => c219 h h11 h0 h16 t _x29 h10
  exact c1899 h h6 h12 h13 _x40 _x27 h18 _x39 h17
theorem c10291 (_x24 : p true 0 3) (_x2 : ¬ p false 0 2) (_x1 : ¬ p false 0 1) (_x42 : ¬ p true 5 6) (_x9 : p false 1 4) (_x21 : p false 5 6) (_x39 : ¬ p true 3 6) (_x28 : p true 1 2) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h5 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h7 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h7)
  have h9 : p true 4 5 := Classical.byContradiction (fun t => c10290 h t _x24 _x2 _x1 _x42 _x9 _x21 _x39 _x28 _x12 _x14 _x34 _x27 _x29)
  have h10 : ¬ p true 0 4 := fun t => c37 h t h1 _x29 h3 h4 h9
  have h11 : ¬ p true 3 4 := fun t => c41 h h0 h1 _x29 t h9 h4
  have h12 : ¬ p true 1 4 := fun t => c55 h _x24 h1 t h9 h4 h3
  have h13 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h10)
  have h14 : p true 2 6 := Classical.byContradiction (fun t => c8180 h h12 _x34 _x42 _x27 t h0 h1 _x39 h4 h10 _x29)
  have h15 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h11)
  have h16 : p true 1 6 := Classical.byContradiction (fun t => c1859 h h10 h12 _x34 h11 _x27 t _x39 _x42)
  have h17 : ¬ p false 1 3 := fun t => c588 h h8 h13 _x9 t h2 _x21
  have h18 : ¬ p true 3 5 := fun t => c301 h _x24 h1 h16 h14 h4 t
  have h19 : ¬ p false 1 5 := fun t => c612 h h6 h8 t _x9 h15 h2
  have h20 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h18)
  have h21 : ¬ p false 2 6 := fun t => c736 h h6 h8 h20 h15 h5 t
  have h22 : ¬ p false 1 6 := fun t => c616 h h6 h8 h20 h15 _x9 t
  exact c1174 h _x1 h17 h19 h22 _x2 _x12 _x14 h21
theorem c10292 (_x19 : p false 4 5) (_x10 : ¬ p false 1 5) (_x8 : ¬ p false 1 3) (_x3 : p false 0 3) (_x2 : ¬ p false 0 2) (_x1 : ¬ p false 0 1) (_x9 : p false 1 4) (_x18 : p false 3 6) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x13 : p false 2 4) (_x5 : p false 0 5) : False := by
  have h0 : ¬ p false 1 6 := fun t => c578 h _x5 _x3 _x18 t _x9 _x19
  have h1 : ¬ p false 2 6 := fun t => c698 h _x5 _x3 _x18 t _x13 _x19
  exact c1174 h _x1 _x8 _x10 h0 _x2 _x12 _x14 h1
theorem c10293 (_x2 : ¬ p false 0 2) (_x20 : p false 4 6) (_x1 : ¬ p false 0 1) (_x42 : ¬ p true 5 6) (_x9 : p false 1 4) (_x21 : p false 5 6) (_x39 : ¬ p true 3 6) (_x28 : p true 1 2) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h4 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h4)
  have h6 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h7 : ¬ p true 0 3 := fun t => c10291 h t _x2 _x1 _x42 _x9 _x21 _x39 _x28 _x12 _x14 _x34 _x27 _x29
  have h8 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h7)
  have h9 : ¬ p false 1 3 := fun t => c552 h h5 h8 t _x9 _x20 _x21
  have h10 : ¬ p false 1 5 := fun t => c582 h h5 h8 h1 _x20 _x9 t
  have h11 : ¬ p false 4 5 := fun t => c10292 h t h10 h9 h8 _x2 _x1 _x9 h1 _x12 _x14 h3 h5
  have h12 : p true 4 5 := Classical.byContradiction (fun t => c19 h h11 t)
  have h13 : ¬ p true 3 4 := fun t => c41 h h6 h0 _x29 t h12 h2
  have h14 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h13)
  have h15 : ¬ p false 1 6 := fun t => c564 h h5 h8 h14 _x9 t _x21
  have h16 : ¬ p false 2 6 := fun t => c684 h h5 h8 h14 h3 t _x21
  exact c1174 h _x1 h9 h10 h15 _x2 _x12 _x14 h16
theorem c10294 (_x20 : p false 4 6) (_x1 : ¬ p false 0 1) (_x42 : ¬ p true 5 6) (_x9 : p false 1 4) (_x21 : p false 5 6) (_x39 : ¬ p true 3 6) (_x7 : ¬ p false 1 2) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h5 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h7 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h7)
  have h9 : p false 0 2 := Classical.byContradiction (fun t => c10293 h t _x20 _x1 _x42 _x9 _x21 _x39 h2 _x12 _x14 _x34 _x27 _x29)
  have h10 : ¬ p false 3 4 := fun t => c636 h h8 h9 h5 t h1 _x21
  have h11 : ¬ p false 3 5 := fun t => c642 h h8 h9 h5 _x20 h1 t
  have h12 : ¬ p false 1 5 := fun t => c442 h h6 h9 h5 _x9 t _x21
  have h13 : ¬ p false 1 6 := fun t => c444 h h8 h9 h5 _x9 t _x21
  have h14 : p true 3 4 := Classical.byContradiction (fun t => c16 h h10 t)
  have h15 : p true 3 5 := Classical.byContradiction (fun t => c17 h h11 t)
  have h16 : p false 0 3 := Classical.byContradiction (fun t => c1226 h _x1 _x7 h12 h13 t _x12 h10 h11)
  have h17 : p true 1 5 := Classical.byContradiction (fun t => c10 h h12 t)
  have h18 : p true 1 6 := Classical.byContradiction (fun t => c11 h h13 t)
  have h19 : ¬ p true 0 4 := fun t => c59 h t h0 h17 h4 h3 h14
  have h20 : ¬ p true 4 6 := fun t => c767 h h18 h2 h4 h15 h14 t
  have h21 : ¬ p false 4 5 := fun t => c640 h h16 h9 h5 t _x21 h1
  have h22 : p true 4 5 := Classical.byContradiction (fun t => c19 h h21 t)
  have h23 : ¬ p true 0 2 := fun t => c41 h t h0 _x29 h14 h22 h4
  have h24 : ¬ p true 0 3 := fun t => c33 h t h0 h2 h4 h22 h14
  have h25 : ¬ p true 2 6 := fun t => c807 h h18 _x29 h14 h22 h4 t
  exact c1137 h h23 h24 h19 h7 h25 _x39 h20 _x42
theorem c10295 (_x19 : p false 4 5) (_x3 : p false 0 3) (_x2 : ¬ p false 0 2) (_x41 : p true 4 6) (_x1 : ¬ p false 0 1) (_x9 : p false 1 4) (_x21 : p false 5 6) (_x18 : p false 3 6) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x13 : p false 2 4) (_x6 : p false 0 6) (_x5 : p false 0 5) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h3 : ¬ p false 1 6 := fun t => c578 h _x5 _x3 _x18 t _x9 _x19
  have h4 : ¬ p false 1 3 := fun t => c550 h _x6 _x3 t _x9 _x19 _x21
  have h5 : p false 1 5 := Classical.byContradiction (fun t => c10292 h _x19 t h4 _x3 _x2 _x1 _x9 _x18 _x12 _x14 _x13 _x5)
  have h6 : p true 1 6 := Classical.byContradiction (fun t => c11 h h3 t)
  have h7 : ¬ p false 3 4 := fun t => c562 h _x6 _x3 t _x9 h5 _x21
  have h8 : ¬ p true 3 4 := fun t => c189 h h0 h1 h6 _x41 t h2
  exact c16 h h7 h8
theorem c10296 (_x2 : ¬ p false 0 2) (_x41 : p true 4 6) (_x1 : ¬ p false 0 1) (_x42 : ¬ p true 5 6) (_x9 : p false 1 4) (_x21 : p false 5 6) (_x39 : ¬ p true 3 6) (_x28 : p true 1 2) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h6 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h6)
  have h8 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h9 : ¬ p true 0 3 := fun t => c10291 h t _x2 _x1 _x42 _x9 _x21 _x39 _x28 _x12 _x14 _x34 _x27 _x29
  have h10 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h9)
  have h11 : ¬ p false 4 5 := fun t => c10295 h t h10 _x2 _x41 _x1 _x9 _x21 h1 _x12 _x14 h4 h5 h7
  have h12 : p true 4 5 := Classical.byContradiction (fun t => c19 h h11 t)
  have h13 : ¬ p true 3 4 := fun t => c41 h h8 h0 _x29 t h12 h3
  have h14 : ¬ p true 1 6 := fun t => c795 h t _x29 h2 h3 h12 _x41
  have h15 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h13)
  have h16 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h14)
  exact c564 h h7 h10 h15 _x9 h16 _x21
theorem c10297 (_x1 : ¬ p false 0 1) (_x42 : ¬ p true 5 6) (_x9 : p false 1 4) (_x21 : p false 5 6) (_x39 : ¬ p true 3 6) (_x7 : ¬ p false 1 2) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h6 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h6)
  have h8 : ¬ p false 4 6 := fun t => c10294 h t _x1 _x42 _x9 _x21 _x39 _x7 _x12 _x14 _x34 _x27 _x29
  have h9 : p true 4 6 := Classical.byContradiction (fun t => c20 h h8 t)
  have h10 : p false 0 2 := Classical.byContradiction (fun t => c10296 h t h9 _x1 _x42 _x9 _x21 _x39 h1 _x12 _x14 _x34 _x27 _x29)
  have h11 : ¬ p false 3 4 := fun t => c636 h h7 h10 h4 t h0 _x21
  have h12 : ¬ p false 1 5 := fun t => c442 h h5 h10 h4 _x9 t _x21
  have h13 : ¬ p false 1 6 := fun t => c444 h h7 h10 h4 _x9 t _x21
  have h14 : p true 3 4 := Classical.byContradiction (fun t => c16 h h11 t)
  have h15 : p true 1 5 := Classical.byContradiction (fun t => c10 h h12 t)
  have h16 : p true 1 6 := Classical.byContradiction (fun t => c11 h h13 t)
  exact c851 h h16 h15 h3 h2 h14 h9
theorem c10298 (_x19 : p false 4 5) (_x3 : ¬ p false 0 3) (_x2 : ¬ p false 0 2) (_x16 : ¬ p false 3 4) (_x15 : ¬ p false 2 6) (_x1 : p false 0 1) (_x9 : p false 1 4) (_x18 : p false 3 6) (_x7 : ¬ p false 1 2) (_x14 : ¬ p false 2 5) (_x6 : p false 0 6) (_x5 : p false 0 5) : False := by
  have h0 : ¬ p false 3 5 := fun t => c518 h _x6 _x1 _x9 _x19 t _x18
  have h1 : ¬ p false 1 3 := fun t => c618 h _x6 _x5 _x19 _x9 t _x18
  exact c1426 h _x2 _x7 _x14 _x15 _x3 h1 _x16 h0
theorem c10299 (_x3 : ¬ p false 0 3) (_x2 : ¬ p false 0 2) (_x15 : ¬ p false 2 6) (_x1 : p false 0 1) (_x9 : p false 1 4) (_x21 : p false 5 6) (_x18 : p false 3 6) (_x7 : ¬ p false 1 2) (_x14 : ¬ p false 2 5) (_x6 : p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h3 : ¬ p false 3 4 := fun t => c516 h h2 _x1 _x9 t _x18 _x21
  have h4 : p true 3 4 := Classical.byContradiction (fun t => c16 h h3 t)
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h6 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h7 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h8 : ¬ p false 4 5 := fun t => c10298 h t _x3 _x2 h3 _x15 _x1 _x9 _x18 _x7 _x14 _x6 h2
  have h9 : p true 4 5 := Classical.byContradiction (fun t => c19 h h8 t)
  have h10 : ¬ p true 0 4 := fun t => c109 h t h7 _x29 h5 h6 h9
  have h11 : ¬ p true 1 5 := fun t => c81 h h7 h0 h5 t h9 h4
  have h12 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h10)
  have h13 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h11)
  have h14 : ¬ p false 1 3 := fun t => c588 h h2 h12 _x9 t _x18 _x21
  have h15 : ¬ p false 3 5 := fun t => c590 h _x6 h12 _x9 h13 t _x18
  exact c1426 h _x2 _x7 _x14 _x15 _x3 h14 h3 h15
theorem c10300 (_x24 : p true 0 3) (_x40 : p true 4 5) (_x3 : p false 0 3) (_x23 : p true 0 2) (_x37 : p true 3 4) (_x9 : p false 1 4) (_x21 : p false 5 6) (_x18 : p false 3 6) (_x28 : p true 1 2) (_x35 : p true 2 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 4 := fun t => c109 h t _x24 _x29 _x28 _x35 _x40
  have h1 : ¬ p true 1 5 := fun t => c81 h _x24 _x23 _x28 t _x40 _x37
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h0)
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h1)
  exact c584 h h2 _x3 _x18 _x21 h3 _x9
theorem c10301 (_x10 : p false 1 5) (_x19 : ¬ p false 4 5) (_x3 : p false 0 3) (_x2 : ¬ p false 0 2) (_x16 : ¬ p false 3 4) (_x15 : ¬ p false 2 6) (_x9 : p false 1 4) (_x21 : p false 5 6) (_x18 : p false 3 6) (_x7 : ¬ p false 1 2) (_x12 : ¬ p false 2 3) (_x5 : p false 0 5) : False := by
  have h0 : ¬ p false 4 6 := fun t => c582 h _x5 _x3 _x18 t _x9 _x10
  have h1 : ¬ p false 0 4 := fun t => c584 h t _x3 _x18 _x21 _x10 _x9
  exact c1478 h _x2 _x7 _x12 _x15 h1 _x16 _x19 h0
theorem c10302 (_x2 : ¬ p false 0 2) (_x15 : ¬ p false 2 6) (_x1 : p false 0 1) (_x42 : ¬ p true 5 6) (_x9 : p false 1 4) (_x21 : p false 5 6) (_x39 : ¬ p true 3 6) (_x7 : ¬ p false 1 2) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x6 : p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h3 : ¬ p false 3 4 := fun t => c516 h h2 _x1 _x9 t h0 _x21
  have h4 : p true 3 4 := Classical.byContradiction (fun t => c16 h h3 t)
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h7 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h8 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h9 : p false 0 3 := Classical.byContradiction (fun t => c10299 h t _x2 _x15 _x1 _x9 _x21 h0 _x7 _x14 _x6 _x29)
  have h10 : ¬ p false 4 5 := fun t => c520 h h9 _x1 _x9 t _x21 h0
  have h11 : p true 4 5 := Classical.byContradiction (fun t => c19 h h10 t)
  have h12 : ¬ p true 0 1 := fun t => c41 h h8 t _x29 h4 h11 h7
  have h13 : ¬ p true 1 6 := fun t => c807 h t _x29 h4 h11 h7 h5
  have h14 : ¬ p true 0 3 := fun t => c10300 h t h11 h9 h8 h4 _x9 _x21 h0 h6 h7 _x29
  have h15 : ¬ p false 1 5 := fun t => c10301 h t h10 h9 _x2 h3 _x15 _x9 _x21 h0 _x7 _x12 h2
  have h16 : p true 1 5 := Classical.byContradiction (fun t => c10 h h15 t)
  have h17 : ¬ p true 4 6 := fun t => c809 h h16 _x29 h4 t h5 h7
  exact c3149 h h1 h14 h12 h13 h4 h16 _x42 _x39 h17 h7 _x29
theorem c10303 (_x42 : ¬ p true 5 6) (_x9 : p false 1 4) (_x21 : p false 5 6) (_x39 : ¬ p true 3 6) (_x7 : ¬ p false 1 2) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h5 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h5)
  have h7 : p false 0 1 := Classical.byContradiction (fun t => c10297 h t _x42 _x9 _x21 _x39 _x7 _x12 _x14 _x34 _x27 _x29)
  have h8 : ¬ p false 2 6 := fun t => c396 h h6 h7 _x9 h3 t _x21
  have h9 : ¬ p false 3 4 := fun t => c516 h h6 h7 _x9 t h0 _x21
  have h10 : p true 2 6 := Classical.byContradiction (fun t => c15 h h8 t)
  have h11 : p true 3 4 := Classical.byContradiction (fun t => c16 h h9 t)
  have h12 : p false 0 2 := Classical.byContradiction (fun t => c10302 h t h8 h7 _x42 _x9 _x21 _x39 _x7 _x12 _x14 h4 _x29)
  have h13 : ¬ p false 1 5 := fun t => c442 h h4 h12 h3 _x9 t _x21
  have h14 : ¬ p false 1 6 := fun t => c444 h h6 h12 h3 _x9 t _x21
  have h15 : p true 1 5 := Classical.byContradiction (fun t => c10 h h13 t)
  have h16 : p true 1 6 := Classical.byContradiction (fun t => c11 h h14 t)
  have h17 : ¬ p true 4 6 := fun t => c809 h h15 _x29 h11 t h10 h2
  have h18 : ¬ p true 4 5 := fun t => c861 h h16 h15 t h11 h1 h10
  have h19 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h17)
  have h20 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h18)
  have h21 : ¬ p false 3 5 := fun t => c522 h h6 h7 _x9 h19 h0 t
  have h22 : ¬ p false 0 3 := fun t => c640 h t h12 h3 h20 _x21 h0
  have h23 : p true 3 5 := Classical.byContradiction (fun t => c17 h h21 t)
  have h24 : p true 0 3 := Classical.byContradiction (fun t => c3 h h22 t)
  have h25 : ¬ p true 1 4 := fun t => c839 h h16 t h11 h23 h2 h10
  have h26 : ¬ p true 0 1 := fun t => c301 h h24 t h16 h10 h2 h23
  have h27 : ¬ p true 0 2 := fun t => c341 h h24 t h10 h16 h15 h23
  exact c1049 h h26 h27 h5 _x27 h25 _x34 h18 h17
theorem c10304 (_x37 : ¬ p true 3 4) (_x36 : ¬ p true 2 6) (_x38 : p true 3 5) (_x31 : p true 1 5) (_x40 : ¬ p true 4 5) (_x32 : ¬ p true 1 6) (_x24 : p true 0 3) (_x23 : p true 0 2) (_x22 : p true 0 1) (_x39 : ¬ p true 3 6) (_x33 : p true 2 3) (_x35 : p true 2 5) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c9315 h _x39 t _x37 _x23 _x34 _x32 _x38 _x35 _x22 _x40 _x29)
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c1846 h t _x34 _x37 _x40 _x27 _x32 _x36 _x39)
  exact c121 h h1 _x24 _x33 _x35 _x31 h0
theorem c10305 (_x16 : p false 3 4) (_x40 : ¬ p true 4 5) (_x24 : p true 0 3) (_x23 : p true 0 2) (_x22 : p true 0 1) (_x42 : p true 5 6) (_x9 : p false 1 4) (_x39 : ¬ p true 3 6) (_x28 : p true 1 2) (_x33 : p true 2 3) (_x35 : p true 2 5) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 1 6 := fun t => c337 h _x24 _x23 _x35 _x42 t _x29
  have h1 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h0)
  have h2 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h4 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h4)
  have h6 : ¬ p false 1 5 := fun t => c612 h h3 h5 t _x9 _x16 h2
  have h7 : ¬ p false 3 5 := fun t => c616 h h3 h5 t _x16 _x9 h1
  have h8 : p true 1 5 := Classical.byContradiction (fun t => c10 h h6 t)
  have h9 : p true 3 5 := Classical.byContradiction (fun t => c17 h h7 t)
  have h10 : ¬ p true 2 6 := fun t => c345 h _x24 _x23 t _x42 h8 _x29
  have h11 : p true 3 4 := Classical.byContradiction (fun t => c10304 h t h10 h9 h8 _x40 h0 _x24 _x23 _x22 _x39 _x33 _x35 _x34 _x27 _x29)
  have h12 : ¬ p true 0 4 := fun t => c59 h t _x22 h8 _x35 _x33 h11
  have h13 : ¬ p true 1 4 := fun t => c101 h _x24 _x23 _x35 h8 t h11
  exact c5299 h h0 _x34 _x40 h8 _x24 h12 h10 h13 _x28 _x29 _x23 h9
theorem c10306 (_x36 : p true 2 6) (_x41 : ¬ p true 4 6) (_x40 : ¬ p true 4 5) (_x32 : ¬ p true 1 6) (_x24 : p true 0 3) (_x23 : p true 0 2) (_x22 : p true 0 1) (_x42 : p true 5 6) (_x39 : ¬ p true 3 6) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h1 : ¬ p true 1 5 := fun t => c345 h _x24 _x23 _x36 _x42 t _x29
  have h2 : ¬ p true 3 5 := fun t => c281 h _x23 _x22 _x29 t _x42 _x36
  exact c1899 h h0 h1 h2 _x40 _x27 _x32 _x39 _x41
theorem c10307 (_x40 : ¬ p true 4 5) (_x24 : p true 0 3) (_x23 : p true 0 2) (_x22 : p true 0 1) (_x42 : p true 5 6) (_x9 : p false 1 4) (_x39 : ¬ p true 3 6) (_x28 : p true 1 2) (_x33 : p true 2 3) (_x35 : p true 2 5) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 1 6 := fun t => c337 h _x24 _x23 _x35 _x42 t _x29
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h3 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h5 : ¬ p false 3 4 := fun t => c10305 h t _x40 _x24 _x23 _x22 _x42 _x9 _x39 _x28 _x33 _x35 _x34 _x27 _x29
  have h6 : p true 3 4 := Classical.byContradiction (fun t => c16 h h5 t)
  have h7 : ¬ p true 4 6 := fun t => c777 h _x29 _x28 _x35 _x42 t h6
  have h8 : ¬ p true 2 6 := fun t => c10306 h t h7 _x40 h0 _x24 _x23 _x22 _x42 _x39 _x27 _x29
  have h9 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h8)
  have h10 : ¬ p false 1 5 := fun t => c492 h h2 h4 t _x9 h1 h9
  have h11 : p true 1 5 := Classical.byContradiction (fun t => c10 h h10 t)
  have h12 : ¬ p true 0 4 := fun t => c59 h t _x22 h11 _x35 _x33 h6
  have h13 : ¬ p true 1 4 := fun t => c101 h _x24 _x23 _x35 h11 t h6
  exact c1856 h h12 h13 _x34 _x40 _x27 h0 h8 _x39
theorem c10308 (_x24 : p true 0 3) (_x23 : p true 0 2) (_x22 : p true 0 1) (_x42 : p true 5 6) (_x9 : p false 1 4) (_x39 : ¬ p true 3 6) (_x28 : p true 1 2) (_x33 : p true 2 3) (_x35 : p true 2 5) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : ¬ p true 1 6 := fun t => c337 h _x24 _x23 _x35 _x42 t _x29
  have h5 : p true 4 5 := Classical.byContradiction (fun t => c10307 h t _x24 _x23 _x22 _x42 _x9 _x39 _x28 _x33 _x35 _x34 _x27 _x29)
  have h6 : ¬ p true 3 4 := fun t => c41 h _x23 _x22 _x29 t h5 _x35
  have h7 : ¬ p true 1 4 := fun t => c55 h _x24 _x22 t h5 _x35 _x33
  have h8 : ¬ p true 0 4 := fun t => c37 h t _x22 _x29 _x33 _x35 h5
  have h9 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h6)
  have h10 : p true 2 6 := Classical.byContradiction (fun t => c9676 h t _x24 h4 _x34 h8 h6 _x28 _x35 h7 _x39 _x29)
  have h11 : ¬ p false 1 5 := fun t => c612 h h1 h3 t _x9 h9 h0
  have h12 : ¬ p true 1 5 := fun t => c345 h _x24 _x23 h10 _x42 t _x29
  exact c10 h h11 h12
theorem c10309 (_x19 : p false 4 5) (_x3 : p false 0 3) (_x2 : ¬ p false 0 2) (_x1 : ¬ p false 0 1) (_x9 : p false 1 4) (_x21 : p false 5 6) (_x18 : p false 3 6) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x13 : p false 2 4) (_x6 : p false 0 6) (_x5 : p false 0 5) : False := by
  have h0 : ¬ p false 1 3 := fun t => c550 h _x6 _x3 t _x9 _x19 _x21
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c10292 h _x19 t h0 _x3 _x2 _x1 _x9 _x18 _x12 _x14 _x13 _x5)
  have h2 : ¬ p true 4 6 := fun t => c10295 h _x19 _x3 _x2 t _x1 _x9 _x21 _x18 _x12 _x14 _x13 _x6 _x5
  have h3 : ¬ p false 4 6 := fun t => c582 h _x5 _x3 _x18 t _x9 h1
  exact c20 h h3 h2
theorem c10310 (_x2 : ¬ p false 0 2) (_x1 : ¬ p false 0 1) (_x42 : p true 5 6) (_x9 : p false 1 4) (_x21 : p false 5 6) (_x39 : ¬ p true 3 6) (_x28 : p true 1 2) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h6 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h6)
  have h8 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h9 : ¬ p true 0 3 := fun t => c10308 h t h8 h0 _x42 _x9 _x39 _x28 h2 h3 _x34 _x27 _x29
  have h10 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h9)
  have h11 : ¬ p false 4 5 := fun t => c10309 h t h10 _x2 _x1 _x9 _x21 h1 _x12 _x14 h4 h5 h7
  have h12 : p true 4 5 := Classical.byContradiction (fun t => c19 h h11 t)
  have h13 : ¬ p true 3 4 := fun t => c41 h h8 h0 _x29 t h12 h3
  have h14 : ¬ p true 0 4 := fun t => c37 h t h0 _x29 h2 h3 h12
  have h15 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h13)
  have h16 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h14)
  have h17 : ¬ p false 1 6 := fun t => c564 h h7 h10 h15 _x9 t _x21
  have h18 : ¬ p false 2 6 := fun t => c684 h h7 h10 h15 h4 t _x21
  have h19 : ¬ p false 1 5 := fun t => c612 h h5 h7 t _x9 h15 h1
  have h20 : ¬ p false 1 3 := fun t => c588 h h7 h16 _x9 t h1 _x21
  exact c1174 h _x1 h20 h19 h17 _x2 _x12 _x14 h18
theorem c10311 (_x1 : ¬ p false 0 1) (_x42 : p true 5 6) (_x9 : p false 1 4) (_x21 : p false 5 6) (_x39 : ¬ p true 3 6) (_x28 : p true 1 2) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h4 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h4)
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h7 : p false 0 2 := Classical.byContradiction (fun t => c10310 h t _x1 _x42 _x9 _x21 _x39 _x28 _x12 _x14 _x34 _x27 _x29)
  have h8 : ¬ p false 3 4 := fun t => c636 h h5 h7 h3 t h0 _x21
  have h9 : ¬ p false 1 6 := fun t => c444 h h5 h7 h3 _x9 t _x21
  have h10 : p true 3 4 := Classical.byContradiction (fun t => c16 h h8 t)
  have h11 : p true 1 6 := Classical.byContradiction (fun t => c11 h h9 t)
  have h12 : ¬ p true 4 5 := fun t => c743 h h11 _x28 h1 h10 t _x42
  have h13 : ¬ p true 0 3 := fun t => c307 h t h6 h11 _x42 h2 h1
  have h14 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h12)
  have h15 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h13)
  exact c640 h h15 h7 h3 h14 _x21 h0
theorem c10312 (_x9 : p false 1 4) (_x21 : p false 5 6) (_x39 : ¬ p true 3 6) (_x7 : ¬ p false 1 2) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h6 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h6)
  have h8 : p true 5 6 := Classical.byContradiction (fun t => c10303 h t _x9 _x21 _x39 _x7 _x12 _x14 _x34 _x27 _x29)
  have h9 : p false 0 1 := Classical.byContradiction (fun t => c10311 h t h8 _x9 _x21 _x39 h1 _x12 _x14 _x34 _x27 _x29)
  have h10 : ¬ p false 2 6 := fun t => c396 h h7 h9 _x9 h4 t _x21
  have h11 : ¬ p false 3 4 := fun t => c516 h h7 h9 _x9 t h0 _x21
  have h12 : p true 2 6 := Classical.byContradiction (fun t => c15 h h10 t)
  have h13 : p true 3 4 := Classical.byContradiction (fun t => c16 h h11 t)
  have h14 : ¬ p true 4 5 := fun t => c789 h _x29 h1 h12 h8 t h13
  have h15 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h14)
  have h16 : ¬ p false 0 3 := fun t => c520 h t h9 _x9 h15 _x21 h0
  have h17 : ¬ p false 3 5 := fun t => c518 h h5 h9 _x9 h15 t h0
  have h18 : p false 0 2 := Classical.byContradiction (fun t => c10299 h h16 t h10 h9 _x9 _x21 h0 _x7 _x14 h5 _x29)
  have h19 : p true 3 5 := Classical.byContradiction (fun t => c17 h h17 t)
  have h20 : ¬ p false 1 6 := fun t => c444 h h7 h18 h4 _x9 t _x21
  have h21 : ¬ p true 1 6 := fun t => c3555 h h13 h2 t _x29 h8 h19 _x34 h12 h3 h1
  exact c11 h h20 h21
theorem c10313 (_x25 : p true 0 4) (_x41 : ¬ p true 4 6) (_x36 : p true 2 6) (_x40 : ¬ p true 4 5) (_x24 : p true 0 3) (_x30 : p true 1 4) (_x39 : ¬ p true 3 6) (_x28 : p true 1 2) (_x33 : p true 2 3) (_x35 : p true 2 5) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x26 : ¬ p true 0 5) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h3 : ¬ p true 1 5 := fun t => c121 h _x25 _x24 _x33 _x35 t _x30
  have h4 : ¬ p true 3 5 := fun t => c129 h _x25 _x24 t _x35 _x28 _x30
  have h5 : ¬ p true 1 6 := fun t => c7637 h _x36 t h0 _x25 h2 _x24 _x28 _x13 h1 _x30
  exact c1899 h _x26 h3 h4 _x40 _x27 h5 _x39 _x41
theorem c10314 (_x10 : p false 1 5) (_x4 : p false 0 4) (_x20 : p false 4 6) (_x15 : ¬ p false 2 6) (_x16 : p false 3 4) (_x2 : ¬ p false 0 2) (_x1 : ¬ p false 0 1) (_x9 : ¬ p false 1 4) (_x18 : p false 3 6) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x6 : p false 0 6) (_x5 : p false 0 5) : False := by
  have h0 : ¬ p false 1 3 := fun t => c610 h _x6 _x5 _x10 t _x16 _x20
  have h1 : ¬ p false 1 6 := fun t => c600 h _x5 _x4 _x16 _x18 t _x10
  exact c1179 h _x1 h0 _x9 h1 _x2 _x12 _x14 _x15
theorem c10315 (_x16 : p false 3 4) (_x24 : p true 0 3) (_x2 : ¬ p false 0 2) (_x1 : ¬ p false 0 1) (_x17 : p false 3 5) (_x9 : ¬ p false 1 4) (_x21 : p false 5 6) (_x39 : ¬ p true 3 6) (_x28 : p true 1 2) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x26 : ¬ p true 0 5) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h4 : ¬ p true 4 5 := fun t => c55 h _x24 h1 h3 t h0 h2
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h4)
  have h6 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h9 : ¬ p false 2 6 := fun t => c736 h h7 h8 _x17 _x16 _x13 t
  have h10 : p true 2 6 := Classical.byContradiction (fun t => c15 h h9 t)
  have h11 : ¬ p true 4 6 := fun t => c175 h _x24 h1 h3 t h10 h2
  have h12 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h11)
  have h13 : ¬ p true 0 4 := fun t => c10313 h t h11 h10 h4 _x24 h3 _x39 _x28 h2 h0 _x13 _x27 _x26
  have h14 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h13)
  have h15 : ¬ p false 1 5 := fun t => c10314 h t h14 h12 h9 _x16 _x2 _x1 _x9 h6 _x12 _x14 h7 h8
  have h16 : p false 1 3 := Classical.byContradiction (fun t => c1184 h _x1 t _x9 h15 _x2 _x12 _x14 h9)
  have h17 : p false 1 6 := Classical.byContradiction (fun t => c9254 h t _x12 _x21 h14 _x2 h9 _x17 h6 h15 h7 _x14 _x1 h5)
  exact c596 h h8 h14 _x16 h16 h17 _x21
theorem c10316 (_x32 : p true 1 6) (_x25 : p true 0 4) (_x31 : ¬ p true 1 5) (_x38 : ¬ p true 3 5) (_x37 : p true 3 4) (_x40 : ¬ p true 4 5) (_x23 : p true 0 2) (_x22 : p true 0 1) (_x39 : ¬ p true 3 6) (_x33 : p true 2 3) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h1 : ¬ p true 4 6 := fun t => c205 h _x25 _x23 _x33 _x29 _x32 t
  have h2 : ¬ p true 2 6 := fun t => c179 h _x25 _x22 _x32 t _x33 _x37
  exact c1898 h h0 _x31 _x38 _x40 _x27 h2 _x39 h1
theorem c10317 (_x25 : p true 0 4) (_x31 : ¬ p true 1 5) (_x38 : ¬ p true 3 5) (_x37 : p true 3 4) (_x40 : ¬ p true 4 5) (_x23 : p true 0 2) (_x22 : p true 0 1) (_x39 : ¬ p true 3 6) (_x33 : p true 2 3) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h1 : ¬ p true 1 6 := fun t => c10316 h t _x25 _x31 _x38 _x37 _x40 _x23 _x22 _x39 _x33 _x27 _x29
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c1899 h h0 _x31 _x38 _x40 _x27 h1 _x39 t)
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c1901 h h0 _x31 _x38 _x40 _x27 h1 t _x39)
  exact c157 h _x25 _x22 _x29 _x33 h3 h2
theorem c10318 (_x24 : p true 0 3) (_x2 : ¬ p false 0 2) (_x1 : ¬ p false 0 1) (_x9 : ¬ p false 1 4) (_x21 : p false 5 6) (_x39 : ¬ p true 3 6) (_x28 : p true 1 2) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c7932 h _x28 _x29 _x9 t)
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h4 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h5 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h6 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h7 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h7)
  have h9 : ¬ p true 4 5 := fun t => c55 h _x24 h1 h3 t h6 h5
  have h10 : ¬ p false 3 4 := fun t => c10315 h t _x24 _x2 _x1 h2 _x9 _x21 _x39 _x28 _x12 _x14 _x13 _x27 h7
  have h11 : p true 3 4 := Classical.byContradiction (fun t => c16 h h10 t)
  have h12 : ¬ p true 3 5 := fun t => c53 h h0 h1 h3 h11 t h6
  have h13 : ¬ p true 1 5 := fun t => c101 h _x24 h0 h6 t h3 h11
  have h14 : ¬ p true 0 4 := fun t => c10317 h t h13 h12 h11 h9 h0 h1 _x39 h5 _x27 _x29
  have h15 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h14)
  have h16 : ¬ p false 2 6 := fun t => c712 h h8 h15 _x13 t h4 h2
  have h17 : p true 2 6 := Classical.byContradiction (fun t => c15 h h16 t)
  have h18 : ¬ p true 4 6 := fun t => c175 h _x24 h1 h3 t h17 h5
  have h19 : ¬ p true 1 6 := fun t => c221 h _x24 h0 h17 t h3 h11
  exact c1899 h h7 h13 h12 h9 _x27 h19 _x39 h18
theorem c10319 (_x10 : p false 1 5) (_x16 : p false 3 4) (_x15 : ¬ p false 2 6) (_x19 : p false 4 5) (_x3 : p false 0 3) (_x2 : ¬ p false 0 2) (_x1 : ¬ p false 0 1) (_x9 : ¬ p false 1 4) (_x21 : p false 5 6) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x6 : p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h3 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h5 : ¬ p false 1 6 := fun t => c566 h _x6 _x3 _x16 _x19 _x10 t
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c1179 h _x1 t _x9 h5 _x2 _x12 _x14 _x15)
  have h7 : ¬ p false 0 4 := fun t => c594 h _x6 t _x16 h6 _x10 _x21
  have h8 : ¬ p false 4 6 := fun t => c610 h _x6 h4 _x10 h6 _x16 t
  have h9 : p true 0 4 := Classical.byContradiction (fun t => c4 h h7 t)
  have h10 : p true 4 6 := Classical.byContradiction (fun t => c20 h h8 t)
  exact c157 h h9 h1 _x29 h2 h0 h10
theorem c10320 (_x16 : p false 3 4) (_x15 : ¬ p false 2 6) (_x19 : p false 4 5) (_x3 : p false 0 3) (_x2 : ¬ p false 0 2) (_x1 : ¬ p false 0 1) (_x9 : ¬ p false 1 4) (_x21 : p false 5 6) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x6 : p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h0)
  have h2 : ¬ p false 1 5 := fun t => c10319 h t _x16 _x15 _x19 _x3 _x2 _x1 _x9 _x21 _x12 _x14 _x6 _x29
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c1184 h _x1 t _x9 h2 _x2 _x12 _x14 _x15)
  have h4 : p false 1 6 := Classical.byContradiction (fun t => c1169 h _x1 _x9 h2 t _x2 _x12 _x14 _x15)
  exact c620 h _x6 h1 _x19 _x16 h3 h4
theorem c10321 (_x25 : p true 0 4) (_x38 : ¬ p true 3 5) (_x37 : p true 3 4) (_x40 : ¬ p true 4 5) (_x23 : p true 0 2) (_x22 : p true 0 1) (_x39 : ¬ p true 3 6) (_x33 : p true 2 3) (_x35 : p true 2 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 1 5 := fun t => c59 h _x25 _x22 t _x35 _x33 _x37
  exact c10317 h _x25 h0 _x38 _x37 _x40 _x23 _x22 _x39 _x33 _x27 _x29
theorem c10322 (_x10 : p false 1 5) (_x4 : p false 0 4) (_x20 : p false 4 6) (_x15 : ¬ p false 2 6) (_x19 : p false 4 5) (_x3 : p false 0 3) (_x2 : ¬ p false 0 2) (_x1 : ¬ p false 0 1) (_x9 : ¬ p false 1 4) (_x18 : p false 3 6) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p false 1 3 := fun t => c554 h _x6 _x3 t _x10 _x19 _x20
  have h1 : ¬ p false 1 6 := fun t => c580 h _x4 _x3 _x18 t _x10 _x19
  exact c1179 h _x1 h0 _x9 h1 _x2 _x12 _x14 _x15
theorem c10323 (_x40 : ¬ p true 4 5) (_x3 : p false 0 3) (_x2 : ¬ p false 0 2) (_x1 : ¬ p false 0 1) (_x17 : p false 3 5) (_x9 : ¬ p false 1 4) (_x21 : p false 5 6) (_x39 : ¬ p true 3 6) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h4 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h5 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h7 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h7)
  have h9 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h10 : ¬ p false 2 6 := fun t => c698 h h8 _x3 h3 t _x13 h9
  have h11 : p true 2 6 := Classical.byContradiction (fun t => c15 h h10 t)
  have h12 : ¬ p false 3 4 := fun t => c10320 h t h10 h9 _x3 _x2 _x1 _x9 _x21 _x12 _x14 h6 _x29
  have h13 : p true 3 4 := Classical.byContradiction (fun t => c16 h h12 t)
  have h14 : ¬ p true 3 5 := fun t => c53 h h0 h1 h2 h13 t h5
  have h15 : ¬ p true 4 6 := fun t => c161 h h0 h1 _x29 h13 t h11
  have h16 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h15)
  have h17 : ¬ p true 0 4 := fun t => c10321 h t h14 h13 _x40 h0 h1 _x39 h4 h5 _x27 _x29
  have h18 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h17)
  have h19 : ¬ p false 1 5 := fun t => c10322 h t h18 h16 h10 h9 _x3 _x2 _x1 _x9 h3 _x12 _x14 h6
  have h20 : p true 1 5 := Classical.byContradiction (fun t => c10 h h19 t)
  exact c9255 h _x12 _x21 h4 h18 _x2 _x3 h10 _x17 h3 h19 h6 _x14 _x1 h20 h9 _x29
theorem c10324 (_x10 : p false 1 5) (_x15 : ¬ p false 2 6) (_x4 : p false 0 4) (_x16 : p false 3 4) (_x2 : ¬ p false 0 2) (_x1 : ¬ p false 0 1) (_x9 : ¬ p false 1 4) (_x21 : p false 5 6) (_x18 : p false 3 6) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x6 : p false 0 6) (_x5 : p false 0 5) : False := by
  have h0 : ¬ p false 1 3 := fun t => c594 h _x6 _x4 _x16 t _x10 _x21
  have h1 : ¬ p false 1 6 := fun t => c600 h _x5 _x4 _x16 _x18 t _x10
  exact c1179 h _x1 h0 _x9 h1 _x2 _x12 _x14 _x15
theorem c10325 (_x15 : ¬ p false 2 6) (_x4 : p false 0 4) (_x5 : p false 0 5) (_x16 : p false 3 4) (_x2 : ¬ p false 0 2) (_x1 : ¬ p false 0 1) (_x9 : ¬ p false 1 4) (_x21 : p false 5 6) (_x18 : p false 3 6) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p false 1 5 := fun t => c10324 h t _x15 _x4 _x16 _x2 _x1 _x9 _x21 _x18 _x12 _x14 _x6 _x5
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c1184 h _x1 t _x9 h0 _x2 _x12 _x14 _x15)
  have h2 : p false 1 6 := Classical.byContradiction (fun t => c1169 h _x1 _x9 h0 t _x2 _x12 _x14 _x15)
  exact c596 h _x5 _x4 _x16 h1 h2 _x21
theorem c10326 (_x2 : ¬ p false 0 2) (_x1 : ¬ p false 0 1) (_x9 : ¬ p false 1 4) (_x21 : p false 5 6) (_x39 : ¬ p true 3 6) (_x28 : p true 1 2) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c7932 h _x28 _x29 _x9 t)
  have h2 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h6 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h6)
  have h8 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h9 : ¬ p true 0 3 := fun t => c10318 h t _x2 _x1 _x9 _x21 _x39 _x28 _x12 _x14 _x13 _x27 _x29
  have h10 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h9)
  have h11 : p true 4 5 := Classical.byContradiction (fun t => c10323 h t h10 _x2 _x1 h1 _x9 _x21 _x39 _x12 _x14 _x13 _x27 _x29)
  have h12 : ¬ p true 3 4 := fun t => c41 h h8 h0 _x29 t h11 h4
  have h13 : ¬ p true 0 4 := fun t => c37 h t h0 _x29 h3 h4 h11
  have h14 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h12)
  have h15 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h13)
  have h16 : ¬ p false 2 6 := fun t => c684 h h7 h10 h14 _x13 t _x21
  exact c10325 h h16 h15 h7 h14 _x2 _x1 _x9 _x21 h2 _x12 _x14 h5
theorem c10327 (_x1 : ¬ p false 0 1) (_x9 : ¬ p false 1 4) (_x21 : p false 5 6) (_x39 : ¬ p true 3 6) (_x7 : ¬ p false 1 2) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c7932 h h0 _x29 _x9 t)
  have h2 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h6 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h6)
  have h8 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h9 : p false 0 2 := Classical.byContradiction (fun t => c10326 h t _x1 _x9 _x21 _x39 h0 _x12 _x14 _x13 _x27 _x29)
  have h10 : ¬ p false 3 4 := fun t => c636 h h7 h9 _x13 t h2 _x21
  have h11 : ¬ p false 4 5 := fun t => c638 h h5 h9 _x13 t h1 h2
  have h12 : ¬ p false 4 6 := fun t => c642 h h7 h9 _x13 t h2 h1
  have h13 : p true 4 5 := Classical.byContradiction (fun t => c19 h h11 t)
  have h14 : p false 2 6 := Classical.byContradiction (fun t => c1462 h _x7 _x12 _x14 t _x9 h10 h11 h12)
  have h15 : ¬ p true 0 4 := fun t => c37 h t h8 _x29 h3 h4 h13
  have h16 : ¬ p false 0 4 := fun t => c712 h h7 t _x13 h14 h2 h1
  exact c4 h h16 h15
theorem c10328 (_x16 : p false 3 4) (_x19 : p false 4 5) (_x2 : ¬ p false 0 2) (_x1 : p false 0 1) (_x17 : p false 3 5) (_x9 : ¬ p false 1 4) (_x21 : p false 5 6) (_x18 : p false 3 6) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x13 : p false 2 4) (_x6 : p false 0 6) (_x5 : p false 0 5) : False := by
  have h0 : ¬ p false 1 3 := fun t => c502 h _x6 _x1 t _x16 _x19 _x21
  have h1 : ¬ p false 1 6 := fun t => c538 h _x5 _x1 t _x18 _x16 _x19
  have h2 : ¬ p false 1 5 := fun t => c530 h _x6 _x1 t _x19 _x16 _x18
  have h3 : ¬ p false 2 6 := fun t => c736 h _x6 _x5 _x17 _x16 _x13 t
  exact c1164 h h0 _x9 h2 h1 _x2 _x12 _x14 h3
theorem c10329 (_x24 : p true 0 3) (_x37 : p true 3 4) (_x40 : ¬ p true 4 5) (_x23 : p true 0 2) (_x1 : p false 0 1) (_x17 : p false 3 5) (_x30 : p true 1 4) (_x39 : ¬ p true 3 6) (_x28 : p true 1 2) (_x33 : p true 2 3) (_x35 : p true 2 5) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h1 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h3 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h4 : ¬ p true 1 5 := fun t => c101 h _x24 _x23 _x35 t _x30 _x37
  have h5 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h4)
  have h6 : ¬ p false 2 6 := fun t => c410 h h2 _x1 h5 h0 _x13 t
  have h7 : p true 2 6 := Classical.byContradiction (fun t => c15 h h6 t)
  have h8 : ¬ p true 4 6 := fun t => c225 h _x24 _x23 h7 t _x30 _x29
  have h9 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h8)
  have h10 : ¬ p true 0 4 := fun t => c10313 h t h8 h7 _x40 _x24 _x30 _x39 _x28 _x33 _x35 _x13 _x27 h3
  have h11 : ¬ p false 0 4 := fun t => c528 h t _x1 h5 _x17 h1 h9
  exact c4 h h11 h10
theorem c10330 (_x20 : ¬ p false 4 6) (_x36 : p true 2 6) (_x24 : ¬ p true 0 3) (_x16 : ¬ p false 3 4) (_x40 : ¬ p true 4 5) (_x2 : ¬ p false 0 2) (_x1 : p false 0 1) (_x9 : ¬ p false 1 4) (_x18 : p false 3 6) (_x7 : ¬ p false 1 2) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c7932 h h3 _x29 _x9 t)
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h6 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h7 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h8 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h9 : p false 0 4 := Classical.byContradiction (fun t => c1485 h _x2 _x7 _x12 _x14 t _x9 _x16 _x20)
  have h10 : ¬ p true 5 6 := fun t => c797 h h5 _x29 h6 h7 t h8
  have h11 : ¬ p true 0 1 := fun t => c161 h h2 t _x29 h0 h8 _x36
  have h12 : ¬ p true 1 5 := fun t => c809 h t _x29 h0 h8 _x36 h7
  have h13 : ¬ p true 3 5 := fun t => c813 h h5 _x29 t h7 _x36 h8
  have h14 : ¬ p false 1 6 := fun t => c540 h h9 _x1 t _x18 h4 h1
  have h15 : p true 0 4 := Classical.byContradiction (fun t => c1093 h h11 _x24 t _x27 h12 h13 _x40 h10)
  have h16 : p true 1 6 := Classical.byContradiction (fun t => c11 h h14 t)
  exact c219 h h15 h2 _x36 h16 _x29 h0
theorem c10331 (_x40 : ¬ p true 4 5) (_x2 : ¬ p false 0 2) (_x9 : ¬ p false 1 4) (_x21 : p false 5 6) (_x39 : ¬ p true 3 6) (_x7 : ¬ p false 1 2) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c10327 h t _x9 _x21 _x39 _x7 _x12 _x14 _x13 _x27 _x29)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c7932 h h2 _x29 _x9 t)
  have h4 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h5 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h6 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h7 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h9 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h10 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h9)
  have h11 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h12 : ¬ p false 3 4 := fun t => c10328 h t h11 _x2 h1 h3 _x9 _x21 h5 _x12 _x14 _x13 h8 h10
  have h13 : p true 3 4 := Classical.byContradiction (fun t => c16 h h12 t)
  have h14 : ¬ p true 0 3 := fun t => c10329 h t h13 _x40 h0 h1 h3 h4 _x39 h2 h6 h7 _x13 _x27 _x29
  have h15 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h14)
  have h16 : ¬ p false 2 6 := fun t => c698 h h10 h15 h5 t _x13 h11
  have h17 : p true 2 6 := Classical.byContradiction (fun t => c15 h h16 t)
  have h18 : p false 4 6 := Classical.byContradiction (fun t => c10330 h t h17 h14 h12 _x40 _x2 h1 _x9 h5 _x7 _x12 _x14 _x27 _x29)
  have h19 : ¬ p false 1 5 := fun t => c532 h h15 h1 t h11 h18 h5
  have h20 : ¬ p false 1 6 := fun t => c544 h h15 h1 t h18 h11 h3
  have h21 : ¬ p false 1 3 := fun t => c510 h h10 h1 t h5 h18 h11
  exact c1164 h h21 _x9 h19 h20 _x2 _x12 _x14 h16
theorem c10332 (_x10 : p false 1 5) (_x38 : ¬ p true 3 5) (_x16 : p false 3 4) (_x2 : ¬ p false 0 2) (_x1 : p false 0 1) (_x17 : p false 3 5) (_x9 : ¬ p false 1 4) (_x18 : p false 3 6) (_x7 : ¬ p false 1 2) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h2 : ¬ p false 4 6 := fun t => c526 h h1 _x1 _x10 _x17 _x16 t
  exact c7039 h _x9 _x2 _x18 _x14 _x7 h0 _x12 _x10 _x16 h2 _x1 _x38 _x27
theorem c10333 (_x16 : p false 3 4) (_x2 : ¬ p false 0 2) (_x9 : ¬ p false 1 4) (_x21 : p false 5 6) (_x39 : ¬ p true 3 6) (_x7 : ¬ p false 1 2) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c10331 h t _x2 _x9 _x21 _x39 _x7 _x12 _x14 _x13 _x27 _x29)
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c10327 h t _x9 _x21 _x39 _x7 _x12 _x14 _x13 _x27 _x29)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c7932 h h3 _x29 _x9 t)
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h6 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h7 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h9 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h10 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h9)
  have h11 : ¬ p false 2 6 := fun t => c736 h h8 h10 h4 _x16 _x13 t
  have h12 : p true 2 6 := Classical.byContradiction (fun t => c15 h h11 t)
  have h13 : ¬ p true 5 6 := fun t => c801 h h5 _x29 h7 h12 t h0
  have h14 : ¬ p true 3 5 := fun t => c7826 h h0 h12 h7 h1 h9 h13 _x39 h3 _x29 h5 t
  have h15 : ¬ p false 1 5 := fun t => c10332 h t h14 _x16 _x2 h2 h4 _x9 h6 _x7 _x12 _x14 _x27
  have h16 : p true 1 5 := Classical.byContradiction (fun t => c10 h h15 t)
  have h17 : ¬ p true 4 6 := fun t => c799 h h16 _x29 h7 h12 t h0
  have h18 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h17)
  have h19 : ¬ p false 1 3 := fun t => c504 h h10 h2 t _x16 h18 _x21
  have h20 : ¬ p false 1 6 := fun t => c542 h h10 h2 t h18 _x16 h4
  exact c1164 h h19 _x9 h15 h20 _x2 _x12 _x14 h11
theorem c10334 (_x15 : p false 2 6) (_x16 : ¬ p false 3 4) (_x3 : p false 0 3) (_x2 : ¬ p false 0 2) (_x17 : p false 3 5) (_x9 : ¬ p false 1 4) (_x18 : p false 3 6) (_x7 : ¬ p false 1 2) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x13 : p false 2 4) (_x6 : p false 0 6) (_x5 : p false 0 5) : False := by
  have h0 : ¬ p false 4 5 := fun t => c694 h _x6 _x3 _x17 t _x13 _x15
  have h1 : ¬ p false 0 4 := fun t => c712 h _x5 t _x13 _x15 _x18 _x17
  exact c1486 h _x2 _x7 _x12 _x14 h1 _x9 _x16 h0
theorem c10335 (_x19 : p false 4 5) (_x11 : p false 1 6) (_x16 : ¬ p false 3 4) (_x3 : p false 0 3) (_x2 : ¬ p false 0 2) (_x1 : p false 0 1) (_x17 : p false 3 5) (_x9 : ¬ p false 1 4) (_x18 : p false 3 6) (_x7 : ¬ p false 1 2) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) : False := by
  have h0 : ¬ p false 4 6 := fun t => c544 h _x3 _x1 _x11 t _x19 _x17
  have h1 : ¬ p false 0 4 := fun t => c540 h t _x1 _x11 _x18 _x17 _x19
  exact c1485 h _x2 _x7 _x12 _x14 h1 _x9 _x16 h0
theorem c10336 (_x2 : ¬ p false 0 2) (_x9 : ¬ p false 1 4) (_x21 : p false 5 6) (_x39 : ¬ p true 3 6) (_x7 : ¬ p false 1 2) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c10327 h t _x9 _x21 _x39 _x7 _x12 _x14 _x13 _x27 _x29)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c7932 h h1 _x29 _x9 t)
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h4 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h5 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h6 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h8 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h8)
  have h10 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h11 : p true 4 5 := Classical.byContradiction (fun t => c10331 h t _x2 _x9 _x21 _x39 _x7 _x12 _x14 _x13 _x27 _x29)
  have h12 : ¬ p true 0 3 := fun t => c105 h t h10 h6 h11 h3 _x29
  have h13 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h12)
  have h14 : ¬ p false 3 4 := fun t => c10333 h t _x2 _x9 _x21 _x39 _x7 _x12 _x14 _x13 _x27 _x29
  have h15 : p true 3 4 := Classical.byContradiction (fun t => c16 h h14 t)
  have h16 : ¬ p true 0 1 := fun t => c41 h h10 t _x29 h15 h11 h6
  have h17 : ¬ p false 2 6 := fun t => c10334 h t h14 h13 _x2 h2 _x9 h4 _x7 _x12 _x14 _x13 h7 h9
  have h18 : p true 2 6 := Classical.byContradiction (fun t => c15 h h17 t)
  have h19 : ¬ p true 5 6 := fun t => c801 h h3 _x29 h5 h18 t h11
  have h20 : ¬ p true 1 6 := fun t => c807 h t _x29 h15 h11 h6 h18
  have h21 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h20)
  have h22 : ¬ p false 4 5 := fun t => c10335 h t h21 h14 h13 _x2 h0 h2 _x9 h4 _x7 _x12 _x14
  have h23 : p false 4 6 := Classical.byContradiction (fun t => c1482 h _x2 _x7 _x12 _x14 _x9 h14 h22 t)
  have h24 : p false 0 4 := Classical.byContradiction (fun t => c1486 h _x2 _x7 _x12 _x14 t _x9 h14 h22)
  have h25 : ¬ p false 1 5 := fun t => c528 h h24 h0 t h2 h4 h23
  have h26 : p true 1 5 := Classical.byContradiction (fun t => c10 h h25 t)
  have h27 : ¬ p true 4 6 := fun t => c799 h h26 _x29 h5 h18 t h11
  exact c3472 h h16 h15 h1 h26 h5 _x39 h27 h3 h11 h20 _x29 h19 h6
theorem c10337 (_x21 : p false 5 6) (_x39 : ¬ p true 3 6) (_x7 : ¬ p false 1 2) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h6 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h6)
  have h8 : ¬ p false 1 4 := fun t => c10312 h t _x21 _x39 _x7 _x12 _x14 _x34 _x27 _x29
  have h9 : p true 1 4 := Classical.byContradiction (fun t => c9 h h8 t)
  have h10 : p false 3 5 := Classical.byContradiction (fun t => c7932 h h1 _x29 h8 t)
  have h11 : p false 0 1 := Classical.byContradiction (fun t => c10327 h t h8 _x21 _x39 _x7 _x12 _x14 h4 _x27 _x29)
  have h12 : p false 0 2 := Classical.byContradiction (fun t => c10336 h t h8 _x21 _x39 _x7 _x12 _x14 h4 _x27 _x29)
  have h13 : ¬ p false 3 4 := fun t => c636 h h7 h12 h4 t h0 _x21
  have h14 : ¬ p false 4 5 := fun t => c638 h h5 h12 h4 t h10 h0
  have h15 : ¬ p false 4 6 := fun t => c642 h h7 h12 h4 t h0 h10
  have h16 : p true 4 5 := Classical.byContradiction (fun t => c19 h h14 t)
  have h17 : p true 4 6 := Classical.byContradiction (fun t => c20 h h15 t)
  have h18 : p false 2 6 := Classical.byContradiction (fun t => c1462 h _x7 _x12 _x14 t h8 h13 h14 h15)
  have h19 : ¬ p true 5 6 := fun t => c797 h h9 _x29 h2 h3 t h17
  have h20 : ¬ p true 1 6 := fun t => c795 h t _x29 h2 h3 h16 h17
  have h21 : ¬ p false 0 4 := fun t => c712 h h7 t h4 h18 h0 h10
  have h22 : ¬ p false 1 5 := fun t => c292 h h12 h11 t h10 h0 h18
  have h23 : p true 0 4 := Classical.byContradiction (fun t => c4 h h21 t)
  have h24 : p true 1 5 := Classical.byContradiction (fun t => c10 h h22 t)
  have h25 : ¬ p true 0 3 := fun t => c109 h h23 t _x29 h1 h3 h16
  have h26 : ¬ p true 0 1 := fun t => c37 h h23 t _x29 h2 h3 h16
  have h27 : ¬ p true 2 6 := fun t => c799 h h24 _x29 h2 t h17 h16
  have h28 : ¬ p true 0 2 := fun t => c85 h h23 t h2 _x29 h24 h16
  exact c1155 h h26 h28 h25 h6 h20 h27 _x39 h19
theorem c10338 (_x19 : p false 4 5) (_x3 : p false 0 3) (_x1 : ¬ p false 0 1) (_x2 : ¬ p false 0 2) (_x9 : p false 1 4) (_x18 : p false 3 6) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x13 : p false 2 4) (_x6 : p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : ¬ p false 1 3 := fun t => c618 h _x6 h3 _x19 _x9 t _x18
  have h5 : p false 1 5 := Classical.byContradiction (fun t => c10292 h _x19 t h4 _x3 _x2 _x1 _x9 _x18 _x12 _x14 _x13 h3)
  have h6 : ¬ p false 2 6 := fun t => c698 h h3 _x3 _x18 t _x13 _x19
  have h7 : ¬ p false 4 6 := fun t => c582 h h3 _x3 _x18 t _x9 h5
  have h8 : ¬ p false 3 4 := fun t => c612 h _x6 h3 h5 _x9 t _x18
  have h9 : p true 2 6 := Classical.byContradiction (fun t => c15 h h6 t)
  have h10 : p true 4 6 := Classical.byContradiction (fun t => c20 h h7 t)
  have h11 : p true 3 4 := Classical.byContradiction (fun t => c16 h h8 t)
  exact c161 h h1 h0 _x29 h11 h10 h9
theorem c10339 (_x38 : p true 3 5) (_x25 : ¬ p true 0 4) (_x37 : ¬ p true 3 4) (_x40 : p true 4 5) (_x22 : p true 0 1) (_x23 : p true 0 2) (_x42 : p true 5 6) (_x39 : ¬ p true 3 6) (_x33 : p true 2 3) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 1 4 := fun t => c57 h _x23 _x22 t _x40 _x38 _x33
  have h1 : ¬ p true 2 6 := fun t => c281 h _x23 _x22 _x29 _x38 _x42 t
  have h2 : ¬ p true 1 6 := fun t => c309 h _x23 _x22 t _x42 _x38 _x33
  exact c1861 h _x25 h0 _x34 _x37 _x27 h2 h1 _x39
end A5.SevenCert
