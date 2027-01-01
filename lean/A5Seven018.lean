import A5Seven017
namespace A5.SevenCert
variable {p : Coloring} (h : Bad p)
include h
theorem c4129 (_x37 : p true 3 4) (_x40 : p true 4 5) (_x28 : p true 1 2) (_x41 : p true 4 6) (_x35 : p true 2 5) (_x38 : p true 3 5) (_x42 : p true 5 6) (_x27 : p true 0 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) : False := by
  have h0 : ¬ p true 0 2 := fun t => c647 h _x27 t _x35 _x38 _x37 _x41
  have h1 : ¬ p true 3 6 := fun t => c2332 h _x37 _x38 _x42 _x41 _x40 t
  have h2 : ¬ p true 1 3 := fun t => c777 h t _x28 _x35 _x42 _x41 _x37
  have h3 : ¬ p true 1 6 := fun t => c767 h t _x28 _x35 _x38 _x37 _x41
  have h4 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h1)
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h2)
  have h6 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h3)
  have h7 : ¬ p false 2 6 := fun t => c3688 h h6 h5 _x41 _x42 t _x28 _x5 _x4 _x3 _x2
  have h8 : p true 2 6 := Classical.byContradiction (fun t => c15 h h7 t)
  have h9 : ¬ p true 0 4 := fun t => c719 h _x27 t _x37 _x38 _x35 h8
  have h10 : ¬ p true 0 3 := fun t => c687 h _x27 t _x37 _x40 _x35 h8
  have h11 : ¬ p true 1 5 := fun t => c783 h t _x28 h8 _x41 _x37 _x38
  have h12 : ¬ p true 1 4 := fun t => c787 h t _x28 h8 _x42 _x38 _x37
  have h13 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h11)
  have h14 : ¬ p true 2 3 := fun t => c1988 h h2 h0 h12 h11 h9 h10 t h3 _x35 _x37 _x41
  have h15 : ¬ p false 2 3 := fun t => c328 h _x5 _x2 t h4 h6 h13
  exact c12 h h15 h14
theorem c4130 (_x33 : p true 2 3) (_x13 : ¬ p false 2 4) (_x19 : ¬ p false 4 5) (_x11 : p false 1 6) (_x24 : ¬ p true 0 3) (_x34 : p true 2 4) (_x29 : ¬ p true 1 3) (_x16 : p false 3 4) (_x40 : p true 4 5) (_x7 : ¬ p false 1 2) (_x21 : ¬ p false 5 6) (_x41 : p true 4 6) (_x35 : p true 2 5) (_x38 : p true 3 5) (_x42 : p true 5 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x2 : p false 0 2) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : ¬ p false 2 6 := fun t => c218 h _x4 _x2 t _x11 h0 _x16
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : ¬ p true 3 6 := fun t => c3025 h _x29 _x24 _x4 _x38 _x42 _x34 t _x41 _x40 _x16 _x35 _x33
  have h4 : ¬ p true 1 4 := fun t => c749 h t h2 _x33 _x38 _x42 _x41
  have h5 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h3)
  have h6 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h4)
  have h7 : ¬ p false 1 5 := fun t => c600 h _x5 _x4 _x16 h5 _x11 t
  have h8 : ¬ p false 3 5 := fun t => c592 h _x5 _x4 h6 _x11 h5 t
  have h9 : ¬ p false 2 3 := fun t => c208 h _x4 _x2 t h5 _x11 h6
  exact c1512 h _x7 h9 _x13 h1 h7 h8 _x19 _x21
theorem c4131 (_x33 : ¬ p true 2 3) (_x11 : p false 1 6) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x37 : ¬ p true 3 4) (_x22 : ¬ p true 0 1) (_x40 : p true 4 5) (_x28 : p true 1 2) (_x41 : p true 4 6) (_x35 : p true 2 5) (_x38 : p true 3 5) (_x42 : p true 5 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x2 : p false 0 2) : False := by
  have h0 : ¬ p true 1 3 := fun t => c785 h t _x28 _x36 _x41 _x40 _x38
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h2 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h3 : ¬ p true 3 6 := fun t => c4092 h t _x28 _x40 h2 _x36 _x34 _x41 _x38 _x42 _x5 _x2
  have h4 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h3)
  have h5 : ¬ p false 1 5 := fun t => c600 h _x5 _x4 h1 h4 _x11 t
  have h6 : ¬ p false 1 4 := fun t => c208 h _x4 _x2 h2 h4 _x11 t
  have h7 : p true 1 5 := Classical.byContradiction (fun t => c10 h h5 t)
  have h8 : p true 1 4 := Classical.byContradiction (fun t => c9 h h6 t)
  exact c3300 h _x22 _x33 _x41 h7 h3 h8 _x42 _x37 h0 _x34 _x36 _x35 _x28
theorem c4132 (_x11 : p false 1 6) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x40 : p true 4 5) (_x7 : ¬ p false 1 2) (_x21 : ¬ p false 5 6) (_x41 : p true 4 6) (_x35 : p true 2 5) (_x38 : p true 3 5) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 0 6 := fun t => c3956 h t _x5 _x1 _x2 _x4 _x3
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c6 h h0 t)
  have h2 : ¬ p true 0 3 := fun t => c691 h h1 t _x38 _x35 _x34 _x41
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : ¬ p true 1 3 := fun t => c785 h t h3 _x36 _x41 _x40 _x38
  have h5 : p true 5 6 := Classical.byContradiction (fun t => c4079 h t _x5 _x4 _x3 _x2 _x1)
  have h6 : ¬ p true 3 4 := fun t => c4129 h t _x40 h3 _x41 _x35 _x38 h5 h1 _x5 _x4 _x3 _x2
  have h7 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h6)
  have h8 : ¬ p true 0 1 := fun t => c387 h h1 t h3 _x35 _x40 _x41
  have h9 : p true 2 3 := Classical.byContradiction (fun t => c4131 h t _x11 _x34 _x36 h6 h8 _x40 h3 _x41 _x35 _x38 h5 _x5 _x4 _x2)
  have h10 : ¬ p true 3 6 := fun t => c3025 h h4 h2 _x4 _x38 h5 _x34 t _x41 _x40 h7 _x35 h9
  have h11 : ¬ p true 1 4 := fun t => c749 h t h3 h9 _x38 h5 _x41
  have h12 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h10)
  have h13 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h11)
  have h14 : ¬ p false 2 4 := fun t => c212 h _x3 _x2 t h13 _x11 h12
  have h15 : ¬ p false 4 5 := fun t => c538 h _x5 _x1 _x11 h12 h7 t
  exact c4130 h h9 h14 h15 _x11 h2 _x34 h4 h7 _x40 _x7 _x21 _x41 _x35 _x38 h5 _x5 _x4 _x2
theorem c4133 (_x34 : p true 2 4) (_x36 : p true 2 6) (_x40 : p true 4 5) (_x7 : ¬ p false 1 2) (_x21 : ¬ p false 5 6) (_x41 : p true 4 6) (_x35 : p true 2 5) (_x38 : p true 3 5) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : ¬ p true 1 3 := fun t => c785 h t h0 _x36 _x41 _x40 _x38
  have h2 : ¬ p false 0 6 := fun t => c3956 h t _x5 _x1 _x2 _x4 _x3
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c6 h h2 t)
  have h4 : p true 5 6 := Classical.byContradiction (fun t => c4079 h t _x5 _x4 _x3 _x2 _x1)
  have h5 : ¬ p true 3 4 := fun t => c4129 h t _x40 h0 _x41 _x35 _x38 h4 h3 _x5 _x4 _x3 _x2
  have h6 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h5)
  have h7 : ¬ p true 0 1 := fun t => c387 h h3 t h0 _x35 _x40 _x41
  have h8 : ¬ p false 1 6 := fun t => c4132 h t _x34 _x36 _x40 _x7 _x21 _x41 _x35 _x38 _x5 _x4 _x3 _x2 _x1
  have h9 : p true 1 6 := Classical.byContradiction (fun t => c11 h h8 t)
  have h10 : ¬ p true 2 3 := fun t => c747 h h9 h0 t _x38 _x40 _x41
  have h11 : ¬ p true 3 6 := fun t => c759 h h9 h0 _x34 _x40 _x38 t
  have h12 : ¬ p true 1 4 := fun t => c3393 h t _x40 h0 _x41 h1 _x38 h4 h9 _x34 _x36 _x35
  have h13 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h10)
  have h14 : ¬ p true 1 5 := fun t => c3396 h h7 t h10 h11 _x40 _x41 h1 h5 h9 _x34 _x36 _x35 h0
  have h15 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h12)
  have h16 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h14)
  exact c86 h _x5 _x2 h13 h6 h15 h16
theorem c4134 (_x11 : p false 1 6) (_x36 : p true 2 6) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x14 : ¬ p false 2 5) (_x38 : p true 3 5) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 1 2 := fun t => c4128 h t _x41 _x14 _x38 _x5 _x4 _x3 _x2 _x1
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h h0 t)
  have h2 : ¬ p true 1 3 := fun t => c785 h t h1 _x36 _x41 _x40 _x38
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h2)
  have h4 : ¬ p false 0 6 := fun t => c3956 h t _x5 _x1 _x2 _x4 _x3
  have h5 : p true 0 6 := Classical.byContradiction (fun t => c6 h h4 t)
  have h6 : p true 5 6 := Classical.byContradiction (fun t => c4079 h t _x5 _x4 _x3 _x2 _x1)
  have h7 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h8 : ¬ p true 3 4 := fun t => c4129 h t _x40 h1 _x41 h7 _x38 h6 h5 _x5 _x4 _x3 _x2
  have h9 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h8)
  have h10 : ¬ p false 5 6 := fun t => c4089 h t _x41 _x14 _x38 _x5 _x4 _x3 _x2 _x1
  have h11 : ¬ p true 2 4 := fun t => c4133 h t _x36 _x40 h0 h10 _x41 h7 _x38 _x5 _x4 _x3 _x2 _x1
  have h12 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h11)
  have h13 : ¬ p false 1 5 := fun t => c94 h _x5 _x2 h12 h9 h3 t
  have h14 : ¬ p false 2 6 := fun t => c218 h _x4 _x2 t _x11 h3 h9
  have h15 : ¬ p false 4 6 := fun t => c216 h _x3 _x2 h12 t _x11 h3
  have h16 : ¬ p false 3 6 := fun t => c184 h _x2 _x1 _x11 t h9 h12
  have h17 : p true 3 6 := Classical.byContradiction (fun t => c18 h h16 t)
  have h18 : ¬ p true 1 4 := fun t => c2371 h t h5 _x38 h17 _x40 _x41 h6
  have h19 : ¬ p true 2 3 := fun t => c2393 h t h7 _x4 h18 h5 h9 _x38 h17 _x40 _x41
  have h20 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h18)
  have h21 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h19)
  have h22 : ¬ p false 4 5 := fun t => c82 h _x5 _x2 h21 h3 h20 t
  have h23 : ¬ p false 3 5 := fun t => c90 h _x5 _x2 h12 h20 h3 t
  exact c1863 h h13 _x14 h23 h22 h4 h14 h16 h15
theorem c4135 (_x18 : ¬ p false 3 6) (_x17 : ¬ p false 3 5) (_x19 : ¬ p false 4 5) (_x11 : ¬ p false 1 6) (_x10 : ¬ p false 1 5) (_x8 : p false 1 3) (_x16 : p false 3 4) (_x14 : ¬ p false 2 5) (_x6 : ¬ p false 0 6) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 4 6 := Classical.byContradiction (fun t => c1864 h _x10 _x14 _x17 _x19 _x6 _x11 _x18 t)
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c1866 h _x10 _x14 _x17 _x19 _x6 _x11 t _x18)
  exact c160 h _x2 _x1 _x8 _x16 h0 h1
theorem c4136 (_x9 : p false 1 4) (_x19 : ¬ p false 4 5) (_x11 : ¬ p false 1 6) (_x13 : p false 2 4) (_x8 : p false 1 3) (_x16 : p false 3 4) (_x14 : ¬ p false 2 5) (_x6 : ¬ p false 0 6) (_x5 : p false 0 5) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 1 5 := fun t => c94 h _x5 _x2 _x13 _x16 _x8 t
  have h1 : ¬ p false 3 5 := fun t => c90 h _x5 _x2 _x13 _x9 _x8 t
  have h2 : p false 3 6 := Classical.byContradiction (fun t => c4135 h t h1 _x19 _x11 h0 _x8 _x16 _x14 _x6 _x2 _x1)
  have h3 : ¬ p false 2 6 := fun t => c172 h _x2 _x1 _x9 _x16 h2 t
  have h4 : ¬ p false 4 6 := fun t => c164 h _x2 _x1 _x8 h2 t _x13
  exact c1865 h h0 _x14 h1 _x19 _x6 _x11 h3 h4
theorem c4137 (_x36 : p true 2 6) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x14 : ¬ p false 2 5) (_x38 : p true 3 5) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 0 6 := fun t => c3956 h t _x5 _x1 _x2 _x4 _x3
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c6 h h0 t)
  have h2 : p true 5 6 := Classical.byContradiction (fun t => c4079 h t _x5 _x4 _x3 _x2 _x1)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h4 : ¬ p false 1 2 := fun t => c4128 h t _x41 _x14 _x38 _x5 _x4 _x3 _x2 _x1
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h h4 t)
  have h6 : ¬ p true 3 4 := fun t => c4129 h t _x40 h5 _x41 h3 _x38 h2 h1 _x5 _x4 _x3 _x2
  have h7 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h6)
  have h8 : ¬ p true 0 1 := fun t => c387 h h1 t h5 h3 _x40 _x41
  have h9 : ¬ p false 5 6 := fun t => c4089 h t _x41 _x14 _x38 _x5 _x4 _x3 _x2 _x1
  have h10 : ¬ p true 1 3 := fun t => c785 h t h5 _x36 _x41 _x40 _x38
  have h11 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h10)
  have h12 : ¬ p true 2 4 := fun t => c4133 h t _x36 _x40 h4 h9 _x41 h3 _x38 _x5 _x4 _x3 _x2 _x1
  have h13 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h12)
  have h14 : ¬ p false 1 5 := fun t => c94 h _x5 _x2 h13 h7 h11 t
  have h15 : p true 1 5 := Classical.byContradiction (fun t => c10 h h14 t)
  have h16 : ¬ p true 0 2 := fun t => c435 h h1 t h5 h15 _x40 _x41
  have h17 : ¬ p false 1 6 := fun t => c4134 h t _x36 _x40 _x41 _x14 _x38 _x5 _x4 _x3 _x2 _x1
  have h18 : p true 1 6 := Classical.byContradiction (fun t => c11 h h17 t)
  have h19 : ¬ p true 2 3 := fun t => c747 h h18 h5 t _x38 _x40 _x41
  have h20 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h19)
  have h21 : ¬ p false 4 5 := fun t => c34 h _x5 _x1 h11 h20 h13 t
  have h22 : ¬ p false 1 4 := fun t => c4136 h t h21 h17 h13 h11 h7 _x14 h0 _x5 _x2 _x1
  have h23 : p true 1 4 := Classical.byContradiction (fun t => c9 h h22 t)
  have h24 : ¬ p true 3 6 := fun t => c2371 h h23 h1 _x38 t _x40 _x41 h2
  have h25 : ¬ p true 0 5 := fun t => c495 h h1 t h3 h5 h23 _x41
  exact c3513 h h25 h16 h8 h24 h23 h19 h15 h6 h10 _x36 h3
theorem c4138 (_x11 : p false 1 6) (_x15 : p false 2 6) (_x16 : p false 3 4) (_x41 : p true 4 6) (_x35 : p true 2 5) (_x42 : p true 5 6) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 1 3 := fun t => c218 h _x4 _x2 _x15 _x11 t _x16
  have h1 : ¬ p true 1 3 := fun t => c3713 h _x11 _x16 t _x41 _x42 _x15 _x35 _x4 _x3 _x2 _x1
  exact c8 h h0 h1
theorem c4139 (_x34 : p true 2 4) (_x29 : ¬ p true 1 3) (_x33 : ¬ p true 2 3) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x37 : ¬ p true 3 4) (_x22 : ¬ p true 0 1) (_x40 : p true 4 5) (_x28 : p true 1 2) (_x35 : p true 2 5) (_x38 : p true 3 5) (_x27 : p true 0 6) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p true 0 4 := fun t => c485 h _x27 t _x40 _x35 _x28 _x32
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h2 : ¬ p true 3 6 := fun t => c759 h _x32 _x28 _x34 _x40 _x38 t
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h2)
  have h4 : p true 0 2 := Classical.byContradiction (fun t => c3394 h h0 t _x22 _x33 h2 _x40 _x29 _x37 _x32 _x34 _x28)
  have h5 : ¬ p false 1 4 := fun t => c172 h _x2 _x1 t h1 h3 _x15
  have h6 : ¬ p true 1 4 := fun t => c455 h _x27 h4 _x35 _x40 t _x32
  exact c9 h h5 h6
theorem c4140 (_x29 : ¬ p true 1 3) (_x11 : ¬ p false 1 6) (_x15 : p false 2 6) (_x37 : ¬ p true 3 4) (_x40 : p true 4 5) (_x28 : p true 1 2) (_x41 : p true 4 6) (_x14 : ¬ p false 2 5) (_x38 : p true 3 5) (_x42 : p true 5 6) (_x6 : ¬ p false 0 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h1 : ¬ p true 2 3 := fun t => c747 h h0 _x28 t _x38 _x40 _x41
  have h2 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h1)
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h5 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h6 : ¬ p true 0 1 := fun t => c387 h h5 t _x28 h4 _x40 _x41
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h8 : ¬ p true 2 4 := fun t => c4139 h t _x29 h1 h0 _x15 _x37 h6 _x40 _x28 h4 _x38 h5 _x2 _x1
  have h9 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h8)
  have h10 : ¬ p false 3 6 := fun t => c162 h _x4 _x1 h7 t _x15 h9
  have h11 : ¬ p false 4 5 := fun t => c34 h _x5 _x1 h7 h2 h9 t
  have h12 : p true 3 6 := Classical.byContradiction (fun t => c18 h h10 t)
  have h13 : ¬ p false 1 4 := fun t => c4136 h t h11 _x11 h9 h7 h3 _x14 _x6 _x5 _x2 _x1
  have h14 : ¬ p true 1 4 := fun t => c2371 h t h5 _x38 h12 _x40 _x41 _x42
  exact c9 h h13 h14
theorem c4141 (_x40 : p true 4 5) (_x41 : p true 4 6) (_x14 : ¬ p false 2 5) (_x38 : p true 3 5) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 1 2 := fun t => c4128 h t _x41 _x14 _x38 _x5 _x4 _x3 _x2 _x1
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h h0 t)
  have h2 : ¬ p false 5 6 := fun t => c4089 h t _x41 _x14 _x38 _x5 _x4 _x3 _x2 _x1
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h4 : p true 5 6 := Classical.byContradiction (fun t => c4079 h t _x5 _x4 _x3 _x2 _x1)
  have h5 : ¬ p false 0 6 := fun t => c3956 h t _x5 _x1 _x2 _x4 _x3
  have h6 : p true 0 6 := Classical.byContradiction (fun t => c6 h h5 t)
  have h7 : ¬ p true 3 4 := fun t => c4129 h t _x40 h1 _x41 h3 _x38 h4 h6 _x5 _x4 _x3 _x2
  have h8 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h7)
  have h9 : ¬ p true 2 6 := fun t => c4137 h t _x40 _x41 _x14 _x38 _x5 _x4 _x3 _x2 _x1
  have h10 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h9)
  have h11 : ¬ p false 1 6 := fun t => c4138 h t h10 h8 _x41 h3 h4 _x4 _x3 _x2 _x1
  have h12 : p true 1 3 := Classical.byContradiction (fun t => c4140 h t h11 h10 h7 _x40 h1 _x41 _x14 _x38 h4 h5 _x5 _x4 _x2 _x1)
  have h13 : ¬ p true 2 4 := fun t => c765 h h12 h1 t _x41 h4 _x38
  have h14 : ¬ p true 3 6 := fun t => c773 h h12 h1 h3 _x40 _x41 t
  have h15 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h13)
  have h16 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h14)
  have h17 : ¬ p false 1 4 := fun t => c172 h _x2 _x1 t h8 h16 h10
  have h18 : ¬ p false 4 5 := fun t => c658 h _x5 _x2 h10 h16 h8 t
  have h19 : ¬ p false 1 3 := fun t => c162 h _x4 _x1 t h16 h10 h15
  have h20 : ¬ p false 3 5 := fun t => c712 h _x5 _x4 h15 h10 h16 t
  exact c1312 h h0 h19 h17 h11 _x14 h20 h18 h2
theorem c4142 (_x37 : p true 3 4) (_x19 : p false 4 5) (_x7 : ¬ p false 1 2) (_x21 : ¬ p false 5 6) (_x41 : p true 4 6) (_x14 : ¬ p false 2 5) (_x38 : p true 3 5) (_x42 : p true 5 6) (_x6 : ¬ p false 0 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : ¬ p true 1 3 := fun t => c777 h t h0 h1 _x42 _x41 _x37
  have h3 : ¬ p true 1 6 := fun t => c767 h t h0 h1 _x38 _x37 _x41
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h2)
  have h5 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h3)
  have h6 : ¬ p false 2 6 := fun t => c3688 h h5 h4 _x41 _x42 t h0 _x5 _x4 _x3 _x2
  have h7 : ¬ p false 4 6 := fun t => c558 h _x5 _x3 h4 h5 t _x19
  have h8 : p true 2 6 := Classical.byContradiction (fun t => c15 h h6 t)
  have h9 : ¬ p true 1 5 := fun t => c783 h t h0 h8 _x41 _x37 _x38
  have h10 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h9)
  have h11 : ¬ p false 3 6 := fun t => c580 h _x4 _x3 t h5 h10 _x19
  have h12 : ¬ p false 2 3 := fun t => c84 h _x4 _x2 t h4 h10 _x19
  have h13 : ¬ p false 2 4 := fun t => c96 h _x3 _x2 t _x19 h10 h4
  exact c1563 h _x7 h12 h13 _x14 _x6 h11 h7 _x21
theorem c4143 (_x8 : p false 1 3) (_x18 : ¬ p false 3 6) (_x11 : p false 1 6) (_x36 : p true 2 6) (_x37 : ¬ p true 3 4) (_x40 : ¬ p true 4 5) (_x7 : ¬ p false 1 2) (_x21 : ¬ p false 5 6) (_x41 : p true 4 6) (_x14 : ¬ p false 2 5) (_x38 : p true 3 5) (_x6 : ¬ p false 0 6) (_x5 : p false 0 5) (_x3 : p false 0 3) (_x2 : p false 0 2) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h3 : ¬ p true 1 4 := fun t => c769 h t h0 h1 _x38 h2 _x41
  have h4 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h3)
  have h5 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h6 : ¬ p true 0 1 := fun t => c267 h h5 t h0 h1 _x38 h2
  have h7 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h8 : ¬ p false 4 6 := fun t => c558 h _x5 _x3 _x8 _x11 t h7
  have h9 : ¬ p false 2 3 := fun t => c82 h _x5 _x2 t _x8 h4 h7
  have h10 : p true 2 3 := Classical.byContradiction (fun t => c12 h h9 t)
  have h11 : p false 2 4 := Classical.byContradiction (fun t => c1563 h _x7 h9 t _x14 _x6 _x18 h8 _x21)
  have h12 : ¬ p false 1 5 := fun t => c96 h _x3 _x2 h11 h7 t _x8
  have h13 : p true 1 5 := Classical.byContradiction (fun t => c10 h h12 t)
  have h14 : ¬ p true 2 4 := fun t => c763 h h13 h0 t _x41 h2 _x38
  have h15 : ¬ p true 0 3 := fun t => c363 h h5 t _x38 h13 h0 _x36
  have h16 : ¬ p true 0 2 := fun t => c315 h h5 t h0 h13 _x38 h2
  have h17 : ¬ p true 0 5 := fun t => c371 h h5 t h13 h0 h10 h2
  exact c1061 h h6 h16 h15 h17 h3 h14 _x37 _x40
theorem c4144 (_x11 : p false 1 6) (_x36 : p true 2 6) (_x37 : ¬ p true 3 4) (_x40 : ¬ p true 4 5) (_x7 : ¬ p false 1 2) (_x21 : ¬ p false 5 6) (_x41 : p true 4 6) (_x14 : ¬ p false 2 5) (_x38 : p true 3 5) (_x42 : p true 5 6) (_x6 : ¬ p false 0 6) (_x5 : p false 0 5) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h5 : ¬ p false 3 6 := fun t => c538 h _x5 _x1 _x11 t h0 h1
  have h6 : p true 3 6 := Classical.byContradiction (fun t => c18 h h5 t)
  have h7 : ¬ p true 0 1 := fun t => c267 h h4 t h2 h3 _x38 h6
  have h8 : ¬ p true 1 4 := fun t => c769 h t h2 h3 _x38 h6 _x41
  have h9 : ¬ p false 1 3 := fun t => c4143 h t h5 _x11 _x36 _x37 _x40 _x7 _x21 _x41 _x14 _x38 _x6 _x5 _x3 _x2
  have h10 : p true 1 3 := Classical.byContradiction (fun t => c8 h h9 t)
  have h11 : ¬ p true 2 4 := fun t => c765 h h10 h2 t _x41 _x42 _x38
  have h12 : ¬ p true 0 5 := fun t => c379 h h4 t _x38 h10 h2 _x36
  have h13 : ¬ p true 0 3 := fun t => c347 h h4 t h10 h2 h3 _x42
  have h14 : ¬ p true 0 2 := fun t => c311 h h4 t h2 h10 _x38 _x42
  exact c1061 h h7 h14 h13 h12 h8 h11 _x37 _x40
theorem c4145 (_x12 : ¬ p false 2 3) (_x13 : ¬ p false 2 4) (_x8 : p false 1 3) (_x11 : ¬ p false 1 6) (_x19 : p false 4 5) (_x7 : ¬ p false 1 2) (_x21 : ¬ p false 5 6) (_x14 : ¬ p false 2 5) (_x6 : ¬ p false 0 6) (_x5 : p false 0 5) (_x1 : p false 0 1) : False := by
  have h0 : p false 4 6 := Classical.byContradiction (fun t => c1564 h _x7 _x12 _x13 _x14 _x6 _x11 t _x21)
  have h1 : p false 3 6 := Classical.byContradiction (fun t => c1565 h _x7 _x12 _x13 _x14 _x6 _x11 t _x21)
  exact c510 h _x5 _x1 _x8 h1 h0 _x19
theorem c4146 (_x12 : p false 2 3) (_x34 : p true 2 4) (_x29 : ¬ p true 1 3) (_x32 : p true 1 6) (_x36 : p true 2 6) (_x37 : ¬ p true 3 4) (_x19 : p false 4 5) (_x28 : p true 1 2) (_x41 : p true 4 6) (_x35 : p true 2 5) (_x38 : p true 3 5) (_x27 : p true 0 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x2 : p false 0 2) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : ¬ p false 1 5 := fun t => c84 h _x4 _x2 _x12 h0 t _x19
  have h2 : ¬ p false 1 4 := fun t => c82 h _x5 _x2 _x12 h0 t _x19
  have h3 : p true 1 5 := Classical.byContradiction (fun t => c10 h h1 t)
  have h4 : p true 1 4 := Classical.byContradiction (fun t => c9 h h2 t)
  have h5 : ¬ p true 0 1 := fun t => c407 h _x27 t h3 _x35 _x34 _x41
  have h6 : ¬ p true 3 6 := fun t => c763 h h3 _x28 _x34 _x41 t _x38
  have h7 : ¬ p true 2 3 := fun t => c855 h _x32 h3 _x38 t _x34 _x41
  exact c3355 h h5 h4 h7 h6 h3 _x37 _x41 _x29 _x32 _x34 _x36 _x35
theorem c4147 (_x34 : p true 2 4) (_x29 : ¬ p true 1 3) (_x36 : p true 2 6) (_x41 : p true 4 6) (_x14 : ¬ p false 2 5) (_x38 : p true 3 5) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : ¬ p false 0 6 := fun t => c3956 h t _x5 _x1 _x2 _x4 _x3
  have h2 : p true 5 6 := Classical.byContradiction (fun t => c4079 h t _x5 _x4 _x3 _x2 _x1)
  have h3 : ¬ p false 5 6 := fun t => c4089 h t _x41 _x14 _x38 _x5 _x4 _x3 _x2 _x1
  have h4 : ¬ p false 1 2 := fun t => c4128 h t _x41 _x14 _x38 _x5 _x4 _x3 _x2 _x1
  have h5 : ¬ p true 4 5 := fun t => c4141 h t _x41 _x14 _x38 _x5 _x4 _x3 _x2 _x1
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h5)
  have h7 : ¬ p true 3 4 := fun t => c4142 h t h6 h4 h3 _x41 _x14 _x38 h2 h1 _x5 _x4 _x3 _x2
  have h8 : ¬ p false 1 6 := fun t => c4144 h t _x36 h7 h5 h4 h3 _x41 _x14 _x38 h2 h1 _x5 _x3 _x2 _x1
  have h9 : p true 1 6 := Classical.byContradiction (fun t => c11 h h8 t)
  have h10 : p true 1 2 := Classical.byContradiction (fun t => c7 h h4 t)
  have h11 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h12 : p true 0 6 := Classical.byContradiction (fun t => c6 h h1 t)
  have h13 : ¬ p false 2 3 := fun t => c4146 h t _x34 _x29 h9 _x36 h7 h6 h10 _x41 h11 _x38 h12 _x5 _x4 _x2
  have h14 : p true 2 3 := Classical.byContradiction (fun t => c12 h h13 t)
  have h15 : p false 2 4 := Classical.byContradiction (fun t => c4145 h h13 t h0 h8 h6 h4 h3 _x14 h1 _x5 _x1)
  have h16 : ¬ p true 1 5 := fun t => c855 h h9 t _x38 h14 _x34 _x41
  have h17 : ¬ p false 1 5 := fun t => c96 h _x3 _x2 h15 h6 t h0
  exact c10 h h17 h16
theorem c4148 (_x29 : ¬ p true 1 3) (_x36 : p true 2 6) (_x41 : p true 4 6) (_x14 : ¬ p false 2 5) (_x38 : p true 3 5) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 0 6 := fun t => c3956 h t _x5 _x1 _x2 _x4 _x3
  have h1 : p true 5 6 := Classical.byContradiction (fun t => c4079 h t _x5 _x4 _x3 _x2 _x1)
  have h2 : ¬ p false 5 6 := fun t => c4089 h t _x41 _x14 _x38 _x5 _x4 _x3 _x2 _x1
  have h3 : ¬ p false 1 2 := fun t => c4128 h t _x41 _x14 _x38 _x5 _x4 _x3 _x2 _x1
  have h4 : ¬ p true 4 5 := fun t => c4141 h t _x41 _x14 _x38 _x5 _x4 _x3 _x2 _x1
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h4)
  have h6 : ¬ p true 3 4 := fun t => c4142 h t h5 h3 h2 _x41 _x14 _x38 h1 h0 _x5 _x4 _x3 _x2
  have h7 : ¬ p false 1 6 := fun t => c4144 h t _x36 h6 h4 h3 h2 _x41 _x14 _x38 h1 h0 _x5 _x3 _x2 _x1
  have h8 : p true 1 6 := Classical.byContradiction (fun t => c11 h h7 t)
  have h9 : p true 1 2 := Classical.byContradiction (fun t => c7 h h3 t)
  have h10 : p true 0 6 := Classical.byContradiction (fun t => c6 h h0 t)
  have h11 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h12 : ¬ p true 2 4 := fun t => c4147 h t _x29 _x36 _x41 _x14 _x38 _x5 _x4 _x3 _x2 _x1
  have h13 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h12)
  have h14 : ¬ p false 2 3 := fun t => c34 h _x5 _x1 h11 t h13 h5
  have h15 : ¬ p false 1 5 := fun t => c96 h _x3 _x2 h13 h5 t h11
  have h16 : p true 2 3 := Classical.byContradiction (fun t => c12 h h14 t)
  have h17 : p true 1 5 := Classical.byContradiction (fun t => c10 h h15 t)
  have h18 : ¬ p true 0 1 := fun t => c263 h h10 t h9 h16 _x38 h1
  have h19 : ¬ p true 1 4 := fun t => c749 h t h9 h16 _x38 h1 _x41
  have h20 : ¬ p true 0 5 := fun t => c381 h h10 t _x38 h16 h9 h8
  have h21 : p true 0 2 := Classical.byContradiction (fun t => c3528 h h20 t h18 h4 h19 h17 h6 _x38 h12 _x36 h9)
  exact c327 h h10 h21 h16 _x38 h17 h8
theorem c4149 (_x36 : p true 2 6) (_x41 : p true 4 6) (_x14 : ¬ p false 2 5) (_x38 : p true 3 5) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 0 6 := fun t => c3956 h t _x5 _x1 _x2 _x4 _x3
  have h1 : p true 5 6 := Classical.byContradiction (fun t => c4079 h t _x5 _x4 _x3 _x2 _x1)
  have h2 : ¬ p false 5 6 := fun t => c4089 h t _x41 _x14 _x38 _x5 _x4 _x3 _x2 _x1
  have h3 : ¬ p false 1 2 := fun t => c4128 h t _x41 _x14 _x38 _x5 _x4 _x3 _x2 _x1
  have h4 : ¬ p true 4 5 := fun t => c4141 h t _x41 _x14 _x38 _x5 _x4 _x3 _x2 _x1
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h4)
  have h6 : ¬ p true 3 4 := fun t => c4142 h t h5 h3 h2 _x41 _x14 _x38 h1 h0 _x5 _x4 _x3 _x2
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c7 h h3 t)
  have h8 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h9 : p true 0 6 := Classical.byContradiction (fun t => c6 h h0 t)
  have h10 : ¬ p false 1 6 := fun t => c4144 h t _x36 h6 h4 h3 h2 _x41 _x14 _x38 h1 h0 _x5 _x3 _x2 _x1
  have h11 : p true 1 6 := Classical.byContradiction (fun t => c11 h h10 t)
  have h12 : p true 1 3 := Classical.byContradiction (fun t => c4148 h t _x36 _x41 _x14 _x38 _x5 _x4 _x3 _x2 _x1)
  have h13 : ¬ p true 2 4 := fun t => c765 h h12 h7 t _x41 h1 _x38
  have h14 : ¬ p true 0 5 := fun t => c379 h h9 t _x38 h12 h7 _x36
  have h15 : ¬ p true 0 2 := fun t => c311 h h9 t h7 h12 _x38 h1
  have h16 : ¬ p true 1 4 := fun t => c813 h t h12 _x38 h8 _x36 _x41
  have h17 : ¬ p true 0 1 := fun t => c279 h h9 t h12 _x38 h8 _x36
  exact c3542 h h14 h15 h17 h4 h16 h6 h11 _x38 h13 h8 h7
theorem c4150 (_x8 : p false 1 3) (_x11 : ¬ p false 1 6) (_x15 : p false 2 6) (_x37 : ¬ p true 3 4) (_x40 : ¬ p true 4 5) (_x7 : ¬ p false 1 2) (_x21 : ¬ p false 5 6) (_x41 : p true 4 6) (_x14 : ¬ p false 2 5) (_x38 : p true 3 5) (_x42 : p true 5 6) (_x6 : ¬ p false 0 6) (_x5 : p false 0 5) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h4 : ¬ p false 3 6 := fun t => c658 h _x5 _x2 _x15 t h3 h2
  have h5 : p true 3 6 := Classical.byContradiction (fun t => c18 h h4 t)
  have h6 : ¬ p true 1 4 := fun t => c769 h t h0 h1 _x38 h5 _x41
  have h7 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h6)
  have h8 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h9 : ¬ p true 0 1 := fun t => c267 h h8 t h0 h1 _x38 h5
  have h10 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h11 : ¬ p false 4 6 := fun t => c160 h _x2 _x1 _x8 h3 t _x15
  have h12 : ¬ p false 2 3 := fun t => c82 h _x5 _x2 t _x8 h7 h2
  have h13 : p false 2 4 := Classical.byContradiction (fun t => c1564 h _x7 h12 t _x14 _x6 _x11 h11 _x21)
  have h14 : p true 2 3 := Classical.byContradiction (fun t => c12 h h12 t)
  have h15 : ¬ p false 1 5 := fun t => c96 h _x3 _x2 h13 h2 t _x8
  have h16 : p true 1 5 := Classical.byContradiction (fun t => c10 h h15 t)
  have h17 : ¬ p true 2 4 := fun t => c763 h h16 h0 t _x41 h5 _x38
  have h18 : p true 0 2 := Classical.byContradiction (fun t => c3504 h t h9 h6 _x40 h14 h16 _x37 h10 _x42 _x38 h17 h1 h0)
  exact c327 h h8 h18 h14 _x38 h16 h10
theorem c4151 (_x41 : p true 4 6) (_x14 : ¬ p false 2 5) (_x38 : p true 3 5) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : p true 5 6 := Classical.byContradiction (fun t => c4079 h t _x5 _x4 _x3 _x2 _x1)
  have h2 : ¬ p false 0 6 := fun t => c3956 h t _x5 _x1 _x2 _x4 _x3
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c6 h h2 t)
  have h4 : ¬ p false 5 6 := fun t => c4089 h t _x41 _x14 _x38 _x5 _x4 _x3 _x2 _x1
  have h5 : ¬ p false 1 2 := fun t => c4128 h t _x41 _x14 _x38 _x5 _x4 _x3 _x2 _x1
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h h5 t)
  have h7 : ¬ p true 4 5 := fun t => c4141 h t _x41 _x14 _x38 _x5 _x4 _x3 _x2 _x1
  have h8 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h7)
  have h9 : ¬ p true 3 4 := fun t => c4142 h t h8 h5 h4 _x41 _x14 _x38 h1 h2 _x5 _x4 _x3 _x2
  have h10 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h9)
  have h11 : ¬ p true 2 6 := fun t => c4149 h t _x41 _x14 _x38 _x5 _x4 _x3 _x2 _x1
  have h12 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h11)
  have h13 : ¬ p false 1 6 := fun t => c4138 h t h12 h10 _x41 h0 h1 _x4 _x3 _x2 _x1
  have h14 : ¬ p false 3 6 := fun t => c658 h _x5 _x2 h12 t h10 h8
  have h15 : p true 1 6 := Classical.byContradiction (fun t => c11 h h13 t)
  have h16 : p true 3 6 := Classical.byContradiction (fun t => c18 h h14 t)
  have h17 : ¬ p true 0 3 := fun t => c365 h h3 t _x38 h0 h6 h15
  have h18 : ¬ p true 0 1 := fun t => c267 h h3 t h6 h0 _x38 h16
  have h19 : ¬ p true 1 4 := fun t => c769 h t h6 h0 _x38 h16 _x41
  have h20 : ¬ p false 1 3 := fun t => c4150 h t h13 h12 h9 h7 h5 h4 _x41 _x14 _x38 h1 h2 _x5 _x3 _x2 _x1
  have h21 : p true 1 3 := Classical.byContradiction (fun t => c8 h h20 t)
  have h22 : ¬ p true 2 4 := fun t => c765 h h21 h6 t _x41 h1 _x38
  have h23 : ¬ p true 0 2 := fun t => c311 h h3 t h6 h21 _x38 h1
  have h24 : ¬ p true 0 5 := fun t => c375 h h3 t h0 h6 h21 h16
  exact c1061 h h18 h23 h17 h24 h19 h22 h9 h7
theorem c4152 (_x11 : p false 1 6) (_x37 : p true 3 4) (_x8 : p false 1 3) (_x40 : p true 4 5) (_x36 : p true 2 6) (_x20 : p false 4 6) (_x35 : p true 2 5) (_x38 : p true 3 5) (_x42 : p true 5 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) : False := by
  have h0 : ¬ p false 4 5 := fun t => c558 h _x5 _x3 _x8 _x11 _x20 t
  have h1 : ¬ p false 3 5 := fun t => c606 h _x5 _x4 _x20 _x11 _x8 t
  have h2 : ¬ p false 2 4 := fun t => c216 h _x3 _x2 t _x20 _x11 _x8
  have h3 : ¬ p false 2 3 := fun t => c204 h _x4 _x2 t _x8 _x11 _x20
  have h4 : p true 2 4 := Classical.byContradiction (fun t => c13 h h2 t)
  have h5 : p true 2 3 := Classical.byContradiction (fun t => c12 h h3 t)
  have h6 : ¬ p true 3 6 := fun t => c2973 h h4 _x42 h5 _x35 _x36 _x40 t _x38 _x37
  have h7 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h6)
  have h8 : ¬ p false 1 2 := fun t => c192 h _x4 _x2 t _x8 h7 _x20
  have h9 : ¬ p false 1 5 := fun t => c608 h _x5 _x4 _x20 h7 _x8 t
  have h10 : p true 1 2 := Classical.byContradiction (fun t => c7 h h8 t)
  have h11 : ¬ p true 1 4 := fun t => c787 h t h10 _x36 _x42 _x38 _x37
  have h12 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h11)
  have h13 : ¬ p false 5 6 := fun t => c588 h _x5 _x4 h12 _x8 h7 t
  have h14 : ¬ p false 2 6 := fun t => c224 h _x3 _x2 t _x20 h12 _x8
  exact c1512 h h8 h3 h2 h14 h9 h1 h0 h13
theorem c4153 (_x7 : p false 1 2) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x40 : p true 4 5) (_x36 : p true 2 6) (_x14 : ¬ p false 2 5) (_x38 : p true 3 5) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : p true 5 6 := Classical.byContradiction (fun t => c4079 h t _x5 _x4 _x3 _x2 _x1)
  have h2 : ¬ p true 4 6 := fun t => c4151 h t _x14 _x38 _x5 _x4 _x3 _x2 _x1
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h2)
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h5 : ¬ p false 1 6 := fun t => c4152 h t _x37 h4 _x40 _x36 h3 h0 _x38 h1 _x5 _x4 _x3 _x2
  have h6 : p true 1 6 := Classical.byContradiction (fun t => c11 h h5 t)
  have h7 : ¬ p true 1 4 := fun t => c839 h h6 t _x37 _x38 h0 _x36
  have h8 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h7)
  have h9 : ¬ p false 0 6 := fun t => c3956 h t _x5 _x1 _x2 _x4 _x3
  have h10 : p true 0 6 := Classical.byContradiction (fun t => c6 h h9 t)
  have h11 : ¬ p true 0 3 := fun t => c687 h h10 t _x37 _x40 h0 _x36
  have h12 : ¬ p true 0 4 := fun t => c719 h h10 t _x37 _x38 h0 _x36
  have h13 : ¬ p false 3 6 := fun t => c196 h _x3 _x2 _x7 h8 h3 t
  have h14 : p true 3 6 := Classical.byContradiction (fun t => c18 h h13 t)
  have h15 : ¬ p true 1 2 := fun t => c771 h h6 t h0 _x40 _x37 h14
  have h16 : ¬ p true 0 2 := fun t => c651 h h10 t h0 _x40 _x37 h14
  have h17 : ¬ p true 2 4 := fun t => c4100 h _x37 h15 _x36 _x29 h6 h11 t h0 _x38 h1 h10
  have h18 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h17)
  have h19 : ¬ p false 2 3 := fun t => c1972 h _x1 h9 h18 _x4 _x3 t h8 h4 _x7
  have h20 : p true 2 3 := Classical.byContradiction (fun t => c12 h h19 t)
  have h21 : ¬ p true 0 5 := fun t => c741 h h10 t _x40 _x37 h20 _x36
  have h22 : ¬ p true 1 5 := fun t => c861 h h6 t _x40 _x37 h20 _x36
  exact c911 h h16 h11 h12 h21 h15 _x29 h7 h22
theorem c4154 (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x40 : p true 4 5) (_x36 : p true 2 6) (_x14 : ¬ p false 2 5) (_x38 : p true 3 5) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : ¬ p true 4 6 := fun t => c4151 h t _x14 _x38 _x5 _x4 _x3 _x2 _x1
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h1)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h4 : p true 5 6 := Classical.byContradiction (fun t => c4079 h t _x5 _x4 _x3 _x2 _x1)
  have h5 : ¬ p false 0 6 := fun t => c3956 h t _x5 _x1 _x2 _x4 _x3
  have h6 : p true 0 6 := Classical.byContradiction (fun t => c6 h h5 t)
  have h7 : ¬ p true 0 4 := fun t => c719 h h6 t _x37 _x38 h3 _x36
  have h8 : ¬ p true 0 3 := fun t => c687 h h6 t _x37 _x40 h3 _x36
  have h9 : ¬ p false 1 6 := fun t => c4152 h t _x37 h0 _x40 _x36 h2 h3 _x38 h4 _x5 _x4 _x3 _x2
  have h10 : p true 1 6 := Classical.byContradiction (fun t => c11 h h9 t)
  have h11 : ¬ p true 1 4 := fun t => c839 h h10 t _x37 _x38 h3 _x36
  have h12 : ¬ p false 1 2 := fun t => c4153 h t _x37 _x29 _x40 _x36 _x14 _x38 _x5 _x4 _x3 _x2 _x1
  have h13 : p true 1 2 := Classical.byContradiction (fun t => c7 h h12 t)
  have h14 : ¬ p true 2 4 := fun t => c755 h h10 h13 t _x37 _x38 h4
  have h15 : ¬ p true 2 3 := fun t => c743 h h10 h13 t _x37 _x40 h4
  have h16 : ¬ p true 3 6 := fun t => c771 h h10 h13 h3 _x40 _x37 t
  exact c1655 h h8 _x29 h15 h16 h7 h11 h14 h1
theorem c4155 (_x7 : p false 1 2) (_x29 : ¬ p true 1 3) (_x40 : p true 4 5) (_x36 : p true 2 6) (_x14 : ¬ p false 2 5) (_x38 : p true 3 5) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p true 3 4 := fun t => c4154 h t _x29 _x40 _x36 _x14 _x38 _x5 _x4 _x3 _x2 _x1
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h0)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : ¬ p true 4 6 := fun t => c4151 h t _x14 _x38 _x5 _x4 _x3 _x2 _x1
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h3)
  have h5 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h6 : ¬ p false 0 6 := fun t => c3956 h t _x5 _x1 _x2 _x4 _x3
  have h7 : p true 0 6 := Classical.byContradiction (fun t => c6 h h6 t)
  have h8 : ¬ p false 3 6 := fun t => c192 h _x4 _x2 _x7 h2 t h4
  have h9 : ¬ p false 1 6 := fun t => c200 h _x3 _x2 _x7 t h4 h1
  have h10 : ¬ p false 4 5 := fun t => c70 h _x5 _x2 _x7 h2 h1 t
  have h11 : ¬ p false 2 4 := fun t => c4115 h h1 h9 h2 t _x7 _x14 h6 _x5 _x4 _x3 _x1
  have h12 : p true 3 6 := Classical.byContradiction (fun t => c18 h h8 t)
  have h13 : p true 1 6 := Classical.byContradiction (fun t => c11 h h9 t)
  have h14 : p true 2 4 := Classical.byContradiction (fun t => c13 h h11 t)
  have h15 : ¬ p true 1 4 := fun t => c831 h h13 t h14 h5 _x38 h12
  have h16 : ¬ p true 0 3 := fun t => c695 h h7 t _x38 _x40 h14 _x36
  have h17 : ¬ p true 0 4 := fun t => c711 h h7 t h14 h5 _x38 h12
  have h18 : ¬ p true 0 2 := fun t => c639 h h7 t h14 _x40 _x38 h12
  have h19 : ¬ p true 1 2 := fun t => c759 h h13 t h14 _x40 _x38 h12
  have h20 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h15)
  have h21 : ¬ p false 3 5 := fun t => c74 h _x5 _x2 _x7 h20 h1 t
  have h22 : p false 1 5 := Classical.byContradiction (fun t => c4135 h h8 h21 h10 h9 t h2 h1 _x14 h6 _x2 _x1)
  have h23 : ¬ p false 2 3 := fun t => c86 h _x5 _x2 t h1 h20 h22
  have h24 : p true 2 3 := Classical.byContradiction (fun t => c12 h h23 t)
  have h25 : ¬ p true 0 5 := fun t => c739 h h7 t _x40 h14 h24 h12
  have h26 : ¬ p true 1 5 := fun t => c859 h h13 t _x40 h14 h24 h12
  exact c911 h h18 h16 h17 h25 h19 _x29 h15 h26
theorem c4156 (_x11 : p false 1 6) (_x7 : ¬ p false 1 2) (_x15 : ¬ p false 2 6) (_x21 : ¬ p false 5 6) (_x16 : p false 3 4) (_x8 : p false 1 3) (_x20 : p false 4 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) : False := by
  have h0 : ¬ p false 4 5 := fun t => c558 h _x5 _x3 _x8 _x11 _x20 t
  have h1 : ¬ p false 2 4 := fun t => c216 h _x3 _x2 t _x20 _x11 _x8
  have h2 : ¬ p false 1 5 := fun t => c568 h _x5 _x3 _x16 _x20 _x11 t
  exact c3296 h _x20 h2 h1 _x15 h0 _x21 _x8 _x11 _x7 _x5 _x4 _x2
theorem c4157 (_x34 : p true 2 4) (_x32 : p true 1 6) (_x7 : ¬ p false 1 2) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x40 : p true 4 5) (_x36 : p true 2 6) (_x20 : p false 4 6) (_x38 : p true 3 5) (_x42 : p true 5 6) (_x27 : p true 0 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h3 : ¬ p false 2 6 := fun t => c160 h _x2 _x1 h1 h2 _x20 t
  have h4 : ¬ p false 5 6 := fun t => c504 h _x5 _x1 h1 h2 _x20 t
  have h5 : ¬ p true 3 6 := fun t => c759 h _x32 h0 _x34 _x40 _x38 t
  have h6 : ¬ p true 0 1 := fun t => c383 h _x27 t h0 _x34 _x40 _x42
  have h7 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h5)
  have h8 : ¬ p false 4 5 := fun t => c510 h _x5 _x1 h1 h7 _x20 t
  have h9 : ¬ p false 2 4 := fun t => c164 h _x2 _x1 h1 h7 _x20 t
  have h10 : ¬ p false 1 5 := fun t => c608 h _x5 _x4 _x20 h7 h1 t
  have h11 : p true 1 5 := Classical.byContradiction (fun t => c10 h h10 t)
  have h12 : ¬ p true 0 2 := fun t => c447 h _x27 t _x34 _x40 h11 _x32
  have h13 : p true 2 3 := Classical.byContradiction (fun t => c3885 h h12 h6 _x36 _x37 _x29 _x34 h11 _x40 h5 t _x32 _x42 h0)
  have h14 : ¬ p true 1 4 := fun t => c827 h _x32 t _x34 h13 _x38 _x42
  have h15 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h14)
  have h16 : ¬ p false 2 3 := fun t => c176 h _x2 _x1 h15 _x20 h7 t
  have h17 : ¬ p false 3 5 := fun t => c522 h _x5 _x1 h15 _x20 h7 t
  exact c1512 h _x7 h16 h9 h3 h10 h17 h8 h4
theorem c4158 (_x29 : ¬ p true 1 3) (_x40 : p true 4 5) (_x36 : p true 2 6) (_x14 : ¬ p false 2 5) (_x38 : p true 3 5) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p true 4 6 := fun t => c4151 h t _x14 _x38 _x5 _x4 _x3 _x2 _x1
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h0)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : p true 5 6 := Classical.byContradiction (fun t => c4079 h t _x5 _x4 _x3 _x2 _x1)
  have h4 : ¬ p false 0 6 := fun t => c3956 h t _x5 _x1 _x2 _x4 _x3
  have h5 : p true 0 6 := Classical.byContradiction (fun t => c6 h h4 t)
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h7 : ¬ p true 3 4 := fun t => c4154 h t _x29 _x40 _x36 _x14 _x38 _x5 _x4 _x3 _x2 _x1
  have h8 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h7)
  have h9 : ¬ p false 5 6 := fun t => c504 h _x5 _x1 h6 h8 h1 t
  have h10 : ¬ p false 2 6 := fun t => c160 h _x2 _x1 h6 h8 h1 t
  have h11 : ¬ p false 1 2 := fun t => c4155 h t _x29 _x40 _x36 _x14 _x38 _x5 _x4 _x3 _x2 _x1
  have h12 : p true 1 2 := Classical.byContradiction (fun t => c7 h h11 t)
  have h13 : ¬ p false 1 6 := fun t => c4156 h t h11 h10 h9 h8 h6 h1 _x5 _x4 _x3 _x2
  have h14 : p true 1 6 := Classical.byContradiction (fun t => c11 h h13 t)
  have h15 : ¬ p true 2 4 := fun t => c4157 h t h14 h11 h7 _x29 _x40 _x36 h1 _x38 h3 h5 _x5 _x4 _x2 _x1
  have h16 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h15)
  have h17 : ¬ p false 1 5 := fun t => c94 h _x5 _x2 h16 h8 h6 t
  have h18 : ¬ p false 2 3 := fun t => c2437 h _x2 _x1 h1 h6 h16 t _x14 h10
  have h19 : p true 1 5 := Classical.byContradiction (fun t => c10 h h17 t)
  have h20 : p true 2 3 := Classical.byContradiction (fun t => c12 h h18 t)
  exact c3503 h _x40 h20 h19 h7 h14 h6 h3 _x38 h15 _x36 h2 h12 _x2 _x1
theorem c4159 (_x37 : p true 3 4) (_x7 : p false 1 2) (_x29 : p true 1 3) (_x40 : p true 4 5) (_x36 : p true 2 6) (_x20 : p false 4 6) (_x14 : ¬ p false 2 5) (_x38 : p true 3 5) (_x42 : p true 5 6) (_x27 : p true 0 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : ¬ p true 1 2 := fun t => c789 h _x29 t _x36 _x42 _x40 _x37
  have h2 : ¬ p true 0 4 := fun t => c719 h _x27 t _x37 _x38 h0 _x36
  have h3 : ¬ p true 1 6 := fun t => c807 h t _x29 _x37 _x40 h0 _x36
  have h4 : ¬ p true 0 3 := fun t => c687 h _x27 t _x37 _x40 h0 _x36
  have h5 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h3)
  have h6 : ¬ p false 1 3 := fun t => c4152 h h5 _x37 t _x40 _x36 _x20 h0 _x38 _x42 _x5 _x4 _x3 _x2
  have h7 : ¬ p false 3 4 := fun t => c200 h _x3 _x2 _x7 h5 _x20 t
  have h8 : ¬ p false 4 5 := fun t => c438 h _x5 _x2 _x7 h5 _x20 t
  have h9 : ¬ p false 2 3 := fun t => c236 h _x4 _x3 t _x7 h5 _x20
  have h10 : p true 2 3 := Classical.byContradiction (fun t => c12 h h9 t)
  have h11 : ¬ p true 1 4 := fun t => c801 h t _x29 h10 _x36 _x42 _x40
  have h12 : ¬ p true 0 5 := fun t => c741 h _x27 t _x40 _x37 h10 _x36
  have h13 : ¬ p true 0 2 := fun t => c623 h _x27 t h10 _x37 _x40 _x42
  have h14 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h11)
  have h15 : p true 1 5 := Classical.byContradiction (fun t => c908 h h13 h4 h2 h12 h1 h11 t h3)
  have h16 : ¬ p false 3 6 := fun t => c196 h _x3 _x2 _x7 h14 _x20 t
  have h17 : ¬ p false 5 6 := fun t => c432 h _x5 _x2 _x7 h14 _x20 t
  have h18 : ¬ p true 2 4 := fun t => c805 h h15 _x29 _x37 t _x36 _x42
  have h19 : p false 1 5 := Classical.byContradiction (fun t => c1662 h h6 h9 h7 h16 t _x14 h8 h17)
  have h20 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h18)
  exact c448 h _x5 _x2 h20 _x20 h5 h19
theorem c4160 (_x7 : p false 1 2) (_x40 : p true 4 5) (_x36 : p true 2 6) (_x14 : ¬ p false 2 5) (_x38 : p true 3 5) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c4158 h t _x40 _x36 _x14 _x38 _x5 _x4 _x3 _x2 _x1)
  have h1 : ¬ p true 4 6 := fun t => c4151 h t _x14 _x38 _x5 _x4 _x3 _x2 _x1
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h1)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h4 : p true 5 6 := Classical.byContradiction (fun t => c4079 h t _x5 _x4 _x3 _x2 _x1)
  have h5 : ¬ p false 0 6 := fun t => c3956 h t _x5 _x1 _x2 _x4 _x3
  have h6 : p true 0 6 := Classical.byContradiction (fun t => c6 h h5 t)
  have h7 : ¬ p true 3 4 := fun t => c4159 h t _x7 h0 _x40 _x36 h2 _x14 _x38 h4 h6 _x5 _x4 _x3 _x2
  have h8 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h7)
  have h9 : ¬ p false 2 6 := fun t => c152 h _x3 _x1 _x7 t h2 h8
  have h10 : ¬ p false 1 6 := fun t => c200 h _x3 _x2 _x7 t h2 h8
  have h11 : p true 1 6 := Classical.byContradiction (fun t => c11 h h10 t)
  have h12 : ¬ p true 2 4 := fun t => c815 h h11 h0 _x38 _x40 t _x36
  have h13 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h12)
  have h14 : ¬ p false 3 5 := fun t => c26 h _x5 _x1 _x7 h13 h8 t
  have h15 : ¬ p false 3 6 := fun t => c148 h _x3 _x1 _x7 h13 h2 t
  have h16 : ¬ p false 1 5 := fun t => c124 h _x5 _x3 h8 h13 _x7 t
  have h17 : p true 3 6 := Classical.byContradiction (fun t => c18 h h15 t)
  have h18 : p true 1 5 := Classical.byContradiction (fun t => c10 h h16 t)
  have h19 : p false 4 5 := Classical.byContradiction (fun t => c1866 h h16 _x14 h14 t h5 h10 h9 h15)
  have h20 : ¬ p true 1 4 := fun t => c821 h t h0 h17 _x36 h3 _x40
  have h21 : ¬ p true 2 3 := fun t => c3482 h h18 h20 h3 h1 t h17 h7 h11 h0 _x38 h12 _x36
  have h22 : ¬ p false 2 3 := fun t => c22 h _x5 _x1 _x7 t h8 h19
  exact c12 h h22 h21
theorem c4161 (_x11 : p false 1 6) (_x23 : ¬ p true 0 2) (_x26 : ¬ p true 0 5) (_x7 : ¬ p false 1 2) (_x22 : ¬ p true 0 1) (_x29 : p true 1 3) (_x40 : p true 4 5) (_x36 : p true 2 6) (_x41 : ¬ p true 4 6) (_x38 : p true 3 5) (_x42 : p true 5 6) (_x5 : p false 0 5) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : ¬ p true 3 4 := fun t => c789 h _x29 h0 _x36 _x42 _x40 t
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h1)
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h4 : ¬ p false 2 3 := fun t => c188 h _x2 _x1 _x11 h3 h2 t
  have h5 : ¬ p false 1 5 := fun t => c568 h _x5 _x3 h2 h3 _x11 t
  have h6 : ¬ p false 3 5 := fun t => c542 h _x5 _x1 _x11 h3 h2 t
  have h7 : p true 2 3 := Classical.byContradiction (fun t => c12 h h4 t)
  have h8 : p true 1 5 := Classical.byContradiction (fun t => c10 h h5 t)
  have h9 : ¬ p true 1 4 := fun t => c801 h t _x29 h7 _x36 _x42 _x40
  have h10 : p true 2 4 := Classical.byContradiction (fun t => c3524 h _x26 _x23 _x22 _x41 h9 h8 h1 _x38 t _x36 h0)
  have h11 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h9)
  have h12 : ¬ p true 3 6 := fun t => c761 h _x29 h0 h10 _x40 _x42 t
  have h13 : ¬ p false 5 6 := fun t => c564 h _x5 _x3 h2 h11 _x11 t
  have h14 : ¬ p false 2 6 := fun t => c220 h _x3 _x2 t _x11 h11 h2
  have h15 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h12)
  have h16 : ¬ p false 4 5 := fun t => c538 h _x5 _x1 _x11 h15 h2 t
  have h17 : ¬ p false 2 4 := fun t => c184 h _x2 _x1 _x11 h15 h2 t
  exact c1512 h _x7 h4 h17 h14 h5 h6 h16 h13
theorem c4162 (_x40 : p true 4 5) (_x36 : p true 2 6) (_x14 : ¬ p false 2 5) (_x38 : p true 3 5) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p true 4 6 := fun t => c4151 h t _x14 _x38 _x5 _x4 _x3 _x2 _x1
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h0)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : p true 5 6 := Classical.byContradiction (fun t => c4079 h t _x5 _x4 _x3 _x2 _x1)
  have h4 : ¬ p false 0 6 := fun t => c3956 h t _x5 _x1 _x2 _x4 _x3
  have h5 : p true 0 6 := Classical.byContradiction (fun t => c6 h h4 t)
  have h6 : p true 1 3 := Classical.byContradiction (fun t => c4158 h t _x40 _x36 _x14 _x38 _x5 _x4 _x3 _x2 _x1)
  have h7 : ¬ p true 0 1 := fun t => c279 h h5 t h6 _x38 h2 _x36
  have h8 : ¬ p false 1 2 := fun t => c4160 h t _x40 _x36 _x14 _x38 _x5 _x4 _x3 _x2 _x1
  have h9 : p true 1 2 := Classical.byContradiction (fun t => c7 h h8 t)
  have h10 : ¬ p true 3 4 := fun t => c789 h h6 h9 _x36 h3 _x40 t
  have h11 : ¬ p true 0 5 := fun t => c379 h h5 t _x38 h6 h9 _x36
  have h12 : ¬ p true 0 2 := fun t => c311 h h5 t h9 h6 _x38 h3
  have h13 : ¬ p false 1 6 := fun t => c4161 h t h12 h11 h8 h7 h6 _x40 _x36 h0 _x38 h3 _x5 _x3 _x2 _x1
  have h14 : p true 1 6 := Classical.byContradiction (fun t => c11 h h13 t)
  have h15 : ¬ p true 2 4 := fun t => c815 h h14 h6 _x38 _x40 t _x36
  have h16 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h15)
  have h17 : p true 1 4 := Classical.byContradiction (fun t => c3546 h h11 h12 h7 h0 t h10 h14 _x38 h15 h2 h9)
  have h18 : ¬ p true 2 3 := fun t => c845 h h14 h17 _x40 _x38 t _x36
  have h19 : ¬ p true 3 6 := fun t => c781 h h17 h9 _x36 t _x38 _x40
  have h20 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h18)
  have h21 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h19)
  have h22 : ¬ p false 5 6 := fun t => c672 h _x5 _x3 h20 h16 h1 t
  have h23 : ¬ p false 1 4 := fun t => c176 h _x2 _x1 t h1 h21 h20
  have h24 : ¬ p false 4 5 := fun t => c630 h _x5 _x2 h20 h21 h1 t
  have h25 : ¬ p false 1 3 := fun t => c164 h _x2 _x1 t h21 h1 h16
  have h26 : ¬ p false 3 5 := fun t => c642 h _x5 _x2 h16 h1 h21 t
  exact c1312 h h8 h25 h23 h13 _x14 h26 h24 h22
theorem c4163 (_x7 : p false 1 2) (_x32 : p true 1 6) (_x29 : ¬ p true 1 3) (_x19 : p false 4 5) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x38 : p true 3 5) (_x42 : p true 5 6) (_x27 : p true 0 6) (_x5 : p false 0 5) (_x3 : p false 0 3) (_x2 : p false 0 2) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : ¬ p false 3 4 := fun t => c70 h _x5 _x2 _x7 h0 t _x19
  have h2 : ¬ p false 2 4 := fun t => c106 h _x5 _x3 h0 _x7 t _x19
  have h3 : p true 3 4 := Classical.byContradiction (fun t => c16 h h1 t)
  have h4 : p true 2 4 := Classical.byContradiction (fun t => c13 h h2 t)
  have h5 : ¬ p true 0 3 := fun t => c683 h _x27 t h3 h4 _x35 _x42
  have h6 : ¬ p true 1 2 := fun t => c755 h _x32 t h4 h3 _x38 _x42
  exact c4100 h h3 h6 _x36 _x29 _x32 h5 h4 _x35 _x38 _x42 _x27
theorem c4164 (_x37 : p true 3 4) (_x28 : p true 1 2) (_x39 : p true 3 6) (_x8 : p false 1 3) (_x40 : ¬ p true 4 5) (_x36 : p true 2 6) (_x41 : ¬ p true 4 6) (_x35 : p true 2 5) (_x38 : p true 3 5) (_x42 : p true 5 6) (_x5 : p false 0 5) (_x3 : p false 0 3) (_x2 : p false 0 2) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h2 : ¬ p false 1 6 := fun t => c558 h _x5 _x3 _x8 t h1 h0
  have h3 : p true 1 6 := Classical.byContradiction (fun t => c11 h h2 t)
  have h4 : ¬ p true 1 4 := fun t => c839 h h3 t _x37 _x38 _x35 _x36
  have h5 : ¬ p true 2 4 := fun t => c755 h h3 _x28 t _x37 _x38 _x42
  have h6 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h4)
  have h7 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h5)
  have h8 : ¬ p false 2 3 := fun t => c82 h _x5 _x2 t _x8 h6 h0
  have h9 : ¬ p false 1 5 := fun t => c96 h _x3 _x2 h7 h0 t _x8
  have h10 : p true 2 3 := Classical.byContradiction (fun t => c12 h h8 t)
  have h11 : p true 1 5 := Classical.byContradiction (fun t => c10 h h9 t)
  exact c3498 h h11 _x40 _x28 _x39 h10 _x41 h4 h3 _x42 _x38 h5 _x36 _x35
theorem c4165 (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) (_x40 : ¬ p true 4 5) (_x36 : p true 2 6) (_x41 : ¬ p true 4 6) (_x14 : ¬ p false 2 5) (_x38 : p true 3 5) (_x42 : p true 5 6) (_x6 : ¬ p false 0 6) (_x5 : p false 0 5) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h4 : ¬ p false 3 6 := fun t => c510 h _x5 _x1 h0 t h1 h3
  have h5 : p true 3 6 := Classical.byContradiction (fun t => c18 h h4 t)
  have h6 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h7 : ¬ p false 1 6 := fun t => c558 h _x5 _x3 h0 t h1 h3
  have h8 : p true 1 6 := Classical.byContradiction (fun t => c11 h h7 t)
  have h9 : ¬ p false 1 2 := fun t => c4163 h t h8 _x29 h3 _x36 h2 _x38 _x42 h6 _x5 _x3 _x2
  have h10 : p true 1 2 := Classical.byContradiction (fun t => c7 h h9 t)
  have h11 : ¬ p true 3 4 := fun t => c4164 h t h10 h5 h0 _x40 _x36 _x41 h2 _x38 _x42 _x5 _x3 _x2
  have h12 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h11)
  have h13 : ¬ p false 5 6 := fun t => c504 h _x5 _x1 h0 h12 h1 t
  have h14 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h15 : ¬ p false 2 3 := fun t => c82 h _x5 _x2 t h0 h14 h3
  have h16 : p true 2 3 := Classical.byContradiction (fun t => c12 h h15 t)
  have h17 : p false 2 4 := Classical.byContradiction (fun t => c4145 h h15 t h0 h7 h3 h9 h13 _x14 _x6 _x5 _x1)
  have h18 : ¬ p true 1 5 := fun t => c3407 h h16 _x30 h10 h5 _x40 t _x41 h11 _x38 _x42 h8 _x36 h2
  have h19 : ¬ p false 1 5 := fun t => c96 h _x3 _x2 h17 h3 t h0
  exact c10 h h19 h18
theorem c4166 (_x29 : ¬ p true 1 3) (_x40 : ¬ p true 4 5) (_x36 : p true 2 6) (_x41 : ¬ p true 4 6) (_x14 : ¬ p false 2 5) (_x38 : p true 3 5) (_x42 : p true 5 6) (_x6 : ¬ p false 0 6) (_x5 : p false 0 5) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h5 : ¬ p false 1 6 := fun t => c558 h _x5 _x3 h4 t h1 h0
  have h6 : ¬ p false 3 6 := fun t => c510 h _x5 _x1 h4 t h1 h0
  have h7 : p true 1 6 := Classical.byContradiction (fun t => c11 h h5 t)
  have h8 : p true 3 6 := Classical.byContradiction (fun t => c18 h h6 t)
  have h9 : ¬ p false 1 2 := fun t => c4163 h t h7 _x29 h0 _x36 h2 _x38 _x42 h3 _x5 _x3 _x2
  have h10 : p true 1 2 := Classical.byContradiction (fun t => c7 h h9 t)
  have h11 : ¬ p true 3 4 := fun t => c4164 h t h10 h8 h4 _x40 _x36 _x41 h2 _x38 _x42 _x5 _x3 _x2
  have h12 : p true 1 4 := Classical.byContradiction (fun t => c4165 h t _x29 _x40 _x36 _x41 _x14 _x38 _x42 _x6 _x5 _x3 _x2 _x1)
  have h13 : ¬ p true 2 4 := fun t => c831 h h7 h12 t h2 _x38 h8
  have h14 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h13)
  have h15 : ¬ p false 1 5 := fun t => c96 h _x3 _x2 h14 h0 t h4
  have h16 : ¬ p false 2 3 := fun t => c34 h _x5 _x1 h4 t h14 h0
  have h17 : p true 1 5 := Classical.byContradiction (fun t => c10 h h15 t)
  have h18 : p true 2 3 := Classical.byContradiction (fun t => c12 h h16 t)
  exact c3510 h h8 _x41 h10 _x40 h18 h17 h11 h7 _x42 _x38 h13 _x36 h2
theorem c4167 (_x37 : p true 3 4) (_x7 : p false 1 2) (_x29 : p true 1 3) (_x40 : ¬ p true 4 5) (_x36 : p true 2 6) (_x41 : ¬ p true 4 6) (_x35 : p true 2 5) (_x38 : p true 3 5) (_x42 : p true 5 6) (_x6 : ¬ p false 0 6) (_x5 : p false 0 5) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h2 : ¬ p false 1 6 := fun t => c438 h _x5 _x2 _x7 t h1 h0
  have h3 : p true 1 6 := Classical.byContradiction (fun t => c11 h h2 t)
  have h4 : ¬ p false 2 6 := fun t => c390 h _x5 _x1 _x7 t h1 h0
  have h5 : ¬ p true 2 4 := fun t => c803 h h3 _x29 _x37 t _x35 _x42
  have h6 : ¬ p true 1 4 := fun t => c839 h h3 t _x37 _x38 _x35 _x36
  have h7 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h5)
  have h8 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h6)
  have h9 : ¬ p false 5 6 := fun t => c384 h _x5 _x1 _x7 h7 h1 t
  have h10 : ¬ p false 3 5 := fun t => c28 h _x3 _x1 _x7 h7 h0 t
  have h11 : ¬ p false 3 6 := fun t => c148 h _x3 _x1 _x7 h7 h1 t
  have h12 : ¬ p false 1 3 := fun t => c106 h _x5 _x3 t _x7 h7 h0
  have h13 : ¬ p false 2 3 := fun t => c114 h _x5 _x3 t _x7 h8 h0
  have h14 : p true 3 6 := Classical.byContradiction (fun t => c18 h h11 t)
  have h15 : p true 2 3 := Classical.byContradiction (fun t => c12 h h13 t)
  have h16 : p false 3 4 := Classical.byContradiction (fun t => c1715 h h12 h13 t h10 _x6 h2 h4 h9)
  have h17 : ¬ p true 1 5 := fun t => c3146 h h15 _x38 h3 _x40 _x42 t h14 _x36 _x41 _x35 _x29
  have h18 : ¬ p false 1 5 := fun t => c80 h _x3 _x2 _x7 t h0 h16
  exact c10 h h18 h17
theorem c4168 (_x7 : p false 1 2) (_x29 : p true 1 3) (_x40 : ¬ p true 4 5) (_x36 : p true 2 6) (_x41 : ¬ p true 4 6) (_x35 : p true 2 5) (_x38 : p true 3 5) (_x42 : p true 5 6) (_x6 : ¬ p false 0 6) (_x5 : p false 0 5) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h1 : ¬ p true 0 1 := fun t => c279 h h0 t _x29 _x38 _x35 _x36
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h4 : ¬ p false 1 6 := fun t => c438 h _x5 _x2 _x7 t h3 h2
  have h5 : p true 1 6 := Classical.byContradiction (fun t => c11 h h4 t)
  have h6 : ¬ p true 3 4 := fun t => c4167 h t _x7 _x29 _x40 _x36 _x41 _x35 _x38 _x42 _x6 _x5 _x3 _x2 _x1
  have h7 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h6)
  have h8 : ¬ p false 2 3 := fun t => c22 h _x5 _x1 _x7 t h7 h2
  have h9 : ¬ p false 1 5 := fun t => c80 h _x3 _x2 _x7 t h2 h7
  have h10 : p true 2 3 := Classical.byContradiction (fun t => c12 h h8 t)
  have h11 : p true 1 5 := Classical.byContradiction (fun t => c10 h h9 t)
  have h12 : p true 1 4 := Classical.byContradiction (fun t => c3131 h h1 t _x29 _x42 h10 h6 h5 h11 _x40 _x36 _x41 _x35)
  have h13 : p true 2 4 := Classical.byContradiction (fun t => c3145 h h1 h6 _x29 t h10 h5 _x40 _x42 h11 _x36 _x41 _x35)
  exact c817 h h12 _x29 _x38 _x42 _x36 h13
theorem c4169 (_x37 : p true 3 4) (_x36 : p true 2 6) (_x14 : ¬ p false 2 5) (_x38 : p true 3 5) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 5 6 := Classical.byContradiction (fun t => c4079 h t _x5 _x4 _x3 _x2 _x1)
  have h1 : ¬ p false 0 6 := fun t => c3956 h t _x5 _x1 _x2 _x4 _x3
  have h2 : ¬ p true 4 6 := fun t => c4151 h t _x14 _x38 _x5 _x4 _x3 _x2 _x1
  have h3 : ¬ p true 4 5 := fun t => c4162 h t _x36 _x14 _x38 _x5 _x4 _x3 _x2 _x1
  have h4 : p true 1 3 := Classical.byContradiction (fun t => c4166 h t h3 _x36 h2 _x14 _x38 h0 h1 _x5 _x3 _x2 _x1)
  have h5 : p true 0 6 := Classical.byContradiction (fun t => c6 h h1 t)
  have h6 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h7 : ¬ p false 1 2 := fun t => c4168 h t h4 h3 _x36 h2 h6 _x38 h0 h1 _x5 _x3 _x2 _x1
  have h8 : p true 1 2 := Classical.byContradiction (fun t => c7 h h7 t)
  have h9 : ¬ p true 0 2 := fun t => c311 h h5 t h8 h4 _x38 h0
  have h10 : ¬ p true 0 5 := fun t => c379 h h5 t _x38 h4 h8 _x36
  have h11 : ¬ p true 0 1 := fun t => c279 h h5 t h4 _x38 h6 _x36
  have h12 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h3)
  have h13 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h2)
  have h14 : ¬ p true 1 4 := fun t => c787 h t h8 _x36 h0 _x38 _x37
  have h15 : p true 2 4 := Classical.byContradiction (fun t => c3538 h h10 h9 h11 h2 h3 h14 h4 h0 t h6 h8)
  have h16 : ¬ p true 1 5 := fun t => c805 h t h4 _x37 h15 _x36 h0
  have h17 : ¬ p true 1 6 := fun t => c803 h t h4 _x37 h15 h6 h0
  have h18 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h16)
  have h19 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h17)
  have h20 : p false 3 5 := Classical.byContradiction (fun t => c3336 h h18 t h12 h13 h19 h7 _x5 _x3 _x2 _x1)
  exact c572 h _x4 _x3 h20 h18 h19 h13
theorem c4170 (_x36 : p true 2 6) (_x14 : ¬ p false 2 5) (_x38 : p true 3 5) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p true 4 6 := fun t => c4151 h t _x14 _x38 _x5 _x4 _x3 _x2 _x1
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : p true 5 6 := Classical.byContradiction (fun t => c4079 h t _x5 _x4 _x3 _x2 _x1)
  have h3 : ¬ p false 0 6 := fun t => c3956 h t _x5 _x1 _x2 _x4 _x3
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c6 h h3 t)
  have h5 : ¬ p true 4 5 := fun t => c4162 h t _x36 _x14 _x38 _x5 _x4 _x3 _x2 _x1
  have h6 : p true 1 3 := Classical.byContradiction (fun t => c4166 h t h5 _x36 h0 _x14 _x38 h2 h3 _x5 _x3 _x2 _x1)
  have h7 : ¬ p true 0 1 := fun t => c279 h h4 t h6 _x38 h1 _x36
  have h8 : ¬ p false 1 2 := fun t => c4168 h t h6 h5 _x36 h0 h1 _x38 h2 h3 _x5 _x3 _x2 _x1
  have h9 : p true 1 2 := Classical.byContradiction (fun t => c7 h h8 t)
  have h10 : ¬ p true 0 5 := fun t => c379 h h4 t _x38 h6 h9 _x36
  have h11 : ¬ p true 0 3 := fun t => c347 h h4 t h6 h9 h1 h2
  have h12 : ¬ p true 0 2 := fun t => c311 h h4 t h9 h6 _x38 h2
  have h13 : ¬ p true 3 4 := fun t => c4169 h t _x36 _x14 _x38 _x5 _x4 _x3 _x2 _x1
  have h14 : p true 2 4 := Classical.byContradiction (fun t => c1057 h h7 h12 h11 h10 t h13 h5 h0)
  have h15 : p true 1 4 := Classical.byContradiction (fun t => c1058 h h7 h12 h11 h10 t h13 h5 h0)
  exact c817 h h15 h6 _x38 h2 _x36 h14
theorem c4171 (_x8 : p false 1 3) (_x36 : ¬ p true 2 6) (_x41 : ¬ p true 4 6) (_x35 : p true 2 5) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h2 : p true 5 6 := Classical.byContradiction (fun t => c4079 h t _x5 _x4 _x3 _x2 _x1)
  have h3 : ¬ p true 1 2 := fun t => c3721 h _x8 _x41 h2 _x36 _x35 t _x5 _x4 _x3 _x2 _x1
  have h4 : ¬ p false 1 2 := fun t => c228 h _x4 _x3 _x8 t h0 h1
  exact c7 h h4 h3
theorem c4172 (_x34 : p true 2 4) (_x22 : ¬ p true 0 1) (_x7 : p false 1 2) (_x14 : ¬ p false 2 5) (_x38 : p true 3 5) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : ¬ p true 4 6 := fun t => c4151 h t _x14 _x38 _x5 _x4 _x3 _x2 _x1
  have h2 : ¬ p true 2 6 := fun t => c4170 h t _x14 _x38 _x5 _x4 _x3 _x2 _x1
  have h3 : ¬ p false 1 3 := fun t => c4171 h t h2 h1 h0 _x5 _x4 _x3 _x2 _x1
  have h4 : p true 1 3 := Classical.byContradiction (fun t => c8 h h3 t)
  have h5 : p true 5 6 := Classical.byContradiction (fun t => c4079 h t _x5 _x4 _x3 _x2 _x1)
  have h6 : ¬ p false 0 6 := fun t => c3956 h t _x5 _x1 _x2 _x4 _x3
  have h7 : p true 0 6 := Classical.byContradiction (fun t => c6 h h6 t)
  have h8 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h1)
  have h9 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h2)
  have h10 : ¬ p false 3 4 := fun t => c152 h _x3 _x1 _x7 h9 h8 t
  have h11 : p true 3 4 := Classical.byContradiction (fun t => c16 h h10 t)
  have h12 : ¬ p false 1 5 := fun t => c488 h _x5 _x4 h8 h9 _x7 t
  have h13 : p true 1 5 := Classical.byContradiction (fun t => c10 h h12 t)
  have h14 : ¬ p true 0 4 := fun t => c595 h h7 t h11 h4 h13 h5
  have h15 : ¬ p true 0 3 := fun t => c683 h h7 t h11 _x34 h0 h5
  have h16 : ¬ p true 0 2 := fun t => c635 h h7 t _x34 h11 _x38 h5
  have h17 : ¬ p true 1 6 := fun t => c803 h t h4 h11 _x34 h0 h5
  have h18 : p false 3 6 := Classical.byContradiction (fun t => c3158 h _x34 t h2 h1 h0 h3 _x7 _x5 _x4 _x3 _x2 _x1)
  have h19 : p true 3 6 := Classical.byContradiction (fun t => c1161 h _x22 h16 h15 h14 h17 h2 t h1)
  have h20 : ¬ p false 1 4 := fun t => c196 h _x3 _x2 _x7 t h8 h18
  have h21 : ¬ p true 1 4 := fun t => c825 h t h4 h19 h5 h0 _x34
  exact c9 h h20 h21
theorem c4173 (_x7 : p false 1 2) (_x40 : p true 4 5) (_x14 : ¬ p false 2 5) (_x38 : p true 3 5) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : ¬ p true 4 6 := fun t => c4151 h t _x14 _x38 _x5 _x4 _x3 _x2 _x1
  have h2 : ¬ p true 2 6 := fun t => c4170 h t _x14 _x38 _x5 _x4 _x3 _x2 _x1
  have h3 : ¬ p false 1 3 := fun t => c4171 h t h2 h1 h0 _x5 _x4 _x3 _x2 _x1
  have h4 : p true 1 3 := Classical.byContradiction (fun t => c8 h h3 t)
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h2)
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h1)
  have h7 : p true 5 6 := Classical.byContradiction (fun t => c4079 h t _x5 _x4 _x3 _x2 _x1)
  have h8 : ¬ p false 0 6 := fun t => c3956 h t _x5 _x1 _x2 _x4 _x3
  have h9 : p true 0 6 := Classical.byContradiction (fun t => c6 h h8 t)
  have h10 : ¬ p false 4 5 := fun t => c390 h _x5 _x1 _x7 h5 h6 t
  have h11 : ¬ p false 3 4 := fun t => c152 h _x3 _x1 _x7 h5 h6 t
  have h12 : ¬ p false 1 5 := fun t => c488 h _x5 _x4 h6 h5 _x7 t
  have h13 : p true 3 4 := Classical.byContradiction (fun t => c16 h h11 t)
  have h14 : p true 1 5 := Classical.byContradiction (fun t => c10 h h12 t)
  have h15 : ¬ p true 0 1 := fun t => c503 h h9 t h4 h13 _x40 h7
  have h16 : ¬ p true 2 4 := fun t => c4172 h t h15 _x7 _x14 _x38 _x5 _x4 _x3 _x2 _x1
  have h17 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h16)
  have h18 : ¬ p false 5 6 := fun t => c384 h _x5 _x1 _x7 h17 h6 t
  have h19 : ¬ p false 3 6 := fun t => c148 h _x3 _x1 _x7 h17 h6 t
  have h20 : p true 3 6 := Classical.byContradiction (fun t => c18 h h19 t)
  have h21 : p false 2 3 := Classical.byContradiction (fun t => c1662 h h3 t h11 h19 h12 _x14 h10 h18)
  have h22 : ¬ p false 1 6 := fun t => c236 h _x4 _x3 h21 _x7 t h6
  have h23 : ¬ p false 1 4 := fun t => c174 h _x3 _x1 t h6 h5 h21
  have h24 : p true 1 6 := Classical.byContradiction (fun t => c11 h h22 t)
  have h25 : p true 1 4 := Classical.byContradiction (fun t => c9 h h23 t)
  have h26 : ¬ p true 0 3 := fun t => c567 h h9 t h13 _x40 h14 h24
  have h27 : ¬ p true 1 2 := fun t => c771 h h24 t h0 _x40 h13 h20
  have h28 : ¬ p true 2 3 := fun t => c843 h h24 h25 _x40 h0 t h20
  exact c3163 h h15 h26 h28 h24 h27 h25 h16 h20 h13 h14 _x40 h2 h4
theorem c4174 (_x37 : p true 3 4) (_x18 : p false 3 6) (_x32 : p true 1 6) (_x7 : ¬ p false 1 2) (_x40 : p true 4 5) (_x8 : ¬ p false 1 3) (_x15 : p false 2 6) (_x20 : p false 4 6) (_x14 : ¬ p false 2 5) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c8 h _x8 t)
  have h1 : p true 5 6 := Classical.byContradiction (fun t => c4079 h t _x5 _x4 _x3 _x2 _x1)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : ¬ p false 1 4 := fun t => c3752 h t _x18 _x32 h0 h1 _x15 h2 _x3 _x2 _x1
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : ¬ p true 2 3 := fun t => c743 h _x32 h4 t _x37 _x40 h1
  have h6 : ¬ p true 2 4 := fun t => c803 h _x32 h0 _x37 t h2 h1
  have h7 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h5)
  have h8 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h6)
  have h9 : ¬ p false 5 6 := fun t => c672 h _x5 _x3 h7 h8 _x20 t
  have h10 : ¬ p false 1 6 := fun t => c186 h _x3 _x1 t _x20 h8 h7
  have h11 : ¬ p false 4 5 := fun t => c630 h _x5 _x2 h7 _x18 _x20 t
  have h12 : ¬ p false 3 5 := fun t => c726 h _x5 _x4 _x20 _x15 h7 t
  exact c1312 h _x7 _x8 h3 h10 _x14 h12 h11 h9
theorem c4175 (_x40 : p true 4 5) (_x14 : ¬ p false 2 5) (_x38 : p true 3 5) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : ¬ p true 4 6 := fun t => c4151 h t _x14 _x38 _x5 _x4 _x3 _x2 _x1
  have h2 : ¬ p true 2 6 := fun t => c4170 h t _x14 _x38 _x5 _x4 _x3 _x2 _x1
  have h3 : ¬ p false 1 3 := fun t => c4171 h t h2 h1 h0 _x5 _x4 _x3 _x2 _x1
  have h4 : p true 1 3 := Classical.byContradiction (fun t => c8 h h3 t)
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h2)
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h1)
  have h7 : p true 5 6 := Classical.byContradiction (fun t => c4079 h t _x5 _x4 _x3 _x2 _x1)
  have h8 : ¬ p false 1 2 := fun t => c4173 h t _x40 _x14 _x38 _x5 _x4 _x3 _x2 _x1
  have h9 : p true 1 2 := Classical.byContradiction (fun t => c7 h h8 t)
  have h10 : p true 1 6 := Classical.byContradiction (fun t => c3742 h t h1 h7 h2 h0 h9 _x5 _x4 _x3 _x2 _x1)
  have h11 : ¬ p true 3 6 := fun t => c3751 h t h10 h3 h1 h7 h5 h0 h8 _x5 _x3 _x2 _x1
  have h12 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h11)
  have h13 : ¬ p false 1 4 := fun t => c3752 h t h12 h10 h4 h7 h5 h0 _x3 _x2 _x1
  have h14 : ¬ p true 3 4 := fun t => c4174 h t h12 h10 h8 _x40 h3 h5 h6 _x14 _x5 _x4 _x3 _x2 _x1
  have h15 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h14)
  have h16 : ¬ p false 3 5 := fun t => c662 h _x5 _x2 h5 h6 h15 t
  have h17 : ¬ p false 4 5 := fun t => c658 h _x5 _x2 h5 h12 h15 t
  have h18 : ¬ p false 2 3 := fun t => c3754 h t h17 _x14 h15 h13 h3 h6 h5 h8 _x5 _x4 _x2 _x1
  have h19 : p true 2 3 := Classical.byContradiction (fun t => c12 h h18 t)
  have h20 : ¬ p true 2 4 := fun t => c791 h h10 h4 h19 t _x40 h7
  have h21 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h20)
  have h22 : ¬ p false 1 6 := fun t => c180 h _x3 _x1 t h5 h21 h15
  have h23 : ¬ p false 5 6 := fun t => c636 h _x5 _x2 h21 h15 h12 t
  exact c1312 h h8 h3 h13 h22 _x14 h16 h17 h23
theorem c4176 (_x14 : ¬ p false 2 5) (_x38 : p true 3 5) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 5 6 := Classical.byContradiction (fun t => c4079 h t _x5 _x4 _x3 _x2 _x1)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : ¬ p true 4 6 := fun t => c4151 h t _x14 _x38 _x5 _x4 _x3 _x2 _x1
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h2)
  have h4 : ¬ p true 2 6 := fun t => c4170 h t _x14 _x38 _x5 _x4 _x3 _x2 _x1
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h4)
  have h6 : ¬ p false 1 3 := fun t => c4171 h t h4 h2 h1 _x5 _x4 _x3 _x2 _x1
  have h7 : p true 1 3 := Classical.byContradiction (fun t => c8 h h6 t)
  have h8 : ¬ p true 4 5 := fun t => c4175 h t _x14 _x38 _x5 _x4 _x3 _x2 _x1
  have h9 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h8)
  have h10 : ¬ p false 1 2 := fun t => c390 h _x5 _x1 t h5 h3 h9
  have h11 : ¬ p false 2 3 := fun t => c678 h _x5 _x3 t h5 h3 h9
  have h12 : p true 1 2 := Classical.byContradiction (fun t => c7 h h10 t)
  have h13 : p true 2 3 := Classical.byContradiction (fun t => c12 h h11 t)
  have h14 : p true 1 6 := Classical.byContradiction (fun t => c3742 h t h2 h0 h4 h1 h12 _x5 _x4 _x3 _x2 _x1)
  have h15 : ¬ p true 3 6 := fun t => c3751 h t h14 h6 h2 h0 h5 h1 h10 _x5 _x3 _x2 _x1
  have h16 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h15)
  have h17 : ¬ p false 1 4 := fun t => c3752 h t h16 h14 h7 h0 h5 h1 _x3 _x2 _x1
  have h18 : ¬ p false 3 4 := fun t => c658 h _x5 _x2 h5 h16 t h9
  have h19 : p true 1 4 := Classical.byContradiction (fun t => c9 h h17 t)
  have h20 : p true 3 4 := Classical.byContradiction (fun t => c16 h h18 t)
  exact c835 h h14 h19 h20 h13 h1 h0
theorem c4177 (_x41 : p true 4 6) (_x35 : p true 2 5) (_x7 : p false 1 2) (_x29 : ¬ p true 1 3) (_x36 : p true 2 6) (_x38 : p true 3 5) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 0 6 := fun t => c3956 h t _x5 _x1 _x2 _x4 _x3
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c6 h h0 t)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c4176 h t _x38 _x5 _x4 _x3 _x2 _x1)
  have h4 : ¬ p false 3 4 := fun t => c138 h _x5 _x4 t h2 _x7 h3
  have h5 : p true 3 4 := Classical.byContradiction (fun t => c16 h h4 t)
  have h6 : ¬ p false 4 5 := fun t => c108 h _x4 _x3 h2 _x7 h3 t
  have h7 : p true 4 5 := Classical.byContradiction (fun t => c19 h h6 t)
  have h8 : ¬ p true 0 3 := fun t => c687 h h1 t h5 h7 _x35 _x36
  have h9 : p true 5 6 := Classical.byContradiction (fun t => c4079 h t _x5 _x4 _x3 _x2 _x1)
  have h10 : ¬ p true 3 6 := fun t => c2332 h h5 _x38 h9 _x41 h7 t
  have h11 : ¬ p true 1 2 := fun t => c4129 h h5 h7 t _x41 _x35 _x38 h9 h1 _x5 _x4 _x3 _x2
  have h12 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h10)
  have h13 : ¬ p false 1 6 := fun t => c366 h _x5 _x3 h12 t _x7 h3
  have h14 : p true 1 6 := Classical.byContradiction (fun t => c11 h h13 t)
  have h15 : ¬ p false 2 4 := fun t => c4114 h h5 _x29 h14 _x36 h7 h2 t _x7 _x41 _x35 _x38 h0 _x4 _x3 _x1
  have h16 : ¬ p true 2 4 := fun t => c4100 h h5 h11 _x36 _x29 h14 h8 t _x35 _x38 h9 h1
  exact c13 h h15 h16
theorem c4178 (_x35 : p true 2 5) (_x7 : p false 1 2) (_x29 : ¬ p true 1 3) (_x36 : p true 2 6) (_x38 : p true 3 5) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c4176 h t _x38 _x5 _x4 _x3 _x2 _x1)
  have h2 : ¬ p false 3 4 := fun t => c138 h _x5 _x4 t h0 _x7 h1
  have h3 : p true 3 4 := Classical.byContradiction (fun t => c16 h h2 t)
  have h4 : ¬ p false 4 5 := fun t => c108 h _x4 _x3 h0 _x7 h1 t
  have h5 : p true 4 5 := Classical.byContradiction (fun t => c19 h h4 t)
  have h6 : p true 5 6 := Classical.byContradiction (fun t => c4079 h t _x5 _x4 _x3 _x2 _x1)
  have h7 : ¬ p false 0 6 := fun t => c3956 h t _x5 _x1 _x2 _x4 _x3
  have h8 : p true 0 6 := Classical.byContradiction (fun t => c6 h h7 t)
  have h9 : ¬ p true 0 3 := fun t => c687 h h8 t h3 h5 _x35 _x36
  have h10 : ¬ p true 4 6 := fun t => c4177 h t _x35 _x7 _x29 _x36 _x38 _x5 _x4 _x3 _x2 _x1
  have h11 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h10)
  have h12 : ¬ p false 3 6 := fun t => c192 h _x4 _x2 _x7 h0 t h11
  have h13 : ¬ p false 1 6 := fun t => c486 h _x5 _x4 h11 t _x7 h1
  have h14 : p true 3 6 := Classical.byContradiction (fun t => c18 h h12 t)
  have h15 : p true 1 6 := Classical.byContradiction (fun t => c11 h h13 t)
  have h16 : ¬ p true 1 4 := fun t => c839 h h15 t h3 _x38 _x35 _x36
  have h17 : ¬ p true 1 2 := fun t => c771 h h15 t _x35 h5 h3 h14
  have h18 : ¬ p true 2 4 := fun t => c4100 h h3 h17 _x36 _x29 h15 h9 t _x35 _x38 h6 h8
  have h19 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h16)
  have h20 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h18)
  exact c110 h _x5 _x3 h0 h19 h20 h1
theorem c4179 (_x34 : p true 2 4) (_x41 : p true 4 6) (_x37 : p true 3 4) (_x40 : p true 4 5) (_x7 : p false 1 2) (_x29 : ¬ p true 1 3) (_x36 : p true 2 6) (_x14 : p false 2 5) (_x38 : p true 3 5) (_x42 : p true 5 6) (_x27 : p true 0 6) (_x5 : p false 0 5) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p true 3 6 := fun t => c2332 h _x37 _x38 _x42 _x41 _x40 t
  have h1 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h0)
  have h2 : ¬ p false 1 6 := fun t => c366 h _x5 _x3 h1 t _x7 _x14
  have h3 : p true 1 6 := Classical.byContradiction (fun t => c11 h h2 t)
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h5 : ¬ p true 0 3 := fun t => c695 h _x27 t _x38 _x40 _x34 _x36
  have h6 : ¬ p true 1 5 := fun t => c857 h h3 t _x38 _x37 _x34 _x36
  have h7 : ¬ p true 2 3 := fun t => c4098 h t _x40 _x29 h3 h5 _x34 _x41 _x38 _x42 _x27
  have h8 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h6)
  have h9 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h7)
  exact c2023 h h4 _x1 _x14 _x3 _x5 h9 _x7 h8 _x2
theorem c4180 (_x41 : p true 4 6) (_x7 : p false 1 2) (_x29 : ¬ p true 1 3) (_x36 : p true 2 6) (_x38 : p true 3 5) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p true 2 5 := fun t => c4178 h t _x7 _x29 _x36 _x38 _x5 _x4 _x3 _x2 _x1
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c4176 h t _x38 _x5 _x4 _x3 _x2 _x1)
  have h3 : ¬ p false 3 4 := fun t => c138 h _x5 _x4 t h1 _x7 h2
  have h4 : p true 3 4 := Classical.byContradiction (fun t => c16 h h3 t)
  have h5 : ¬ p false 4 5 := fun t => c108 h _x4 _x3 h1 _x7 h2 t
  have h6 : p true 4 5 := Classical.byContradiction (fun t => c19 h h5 t)
  have h7 : p true 5 6 := Classical.byContradiction (fun t => c4079 h t _x5 _x4 _x3 _x2 _x1)
  have h8 : ¬ p false 0 6 := fun t => c3956 h t _x5 _x1 _x2 _x4 _x3
  have h9 : p true 0 6 := Classical.byContradiction (fun t => c6 h h8 t)
  have h10 : ¬ p true 3 6 := fun t => c2332 h h4 _x38 h7 _x41 h6 t
  have h11 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h10)
  have h12 : ¬ p false 1 6 := fun t => c366 h _x5 _x3 h11 t _x7 h2
  have h13 : p true 1 6 := Classical.byContradiction (fun t => c11 h h12 t)
  have h14 : ¬ p true 2 4 := fun t => c4179 h t _x41 h4 h6 _x7 _x29 _x36 h2 _x38 h7 h9 _x5 _x3 _x2 _x1
  have h15 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h14)
  have h16 : ¬ p false 1 4 := fun t => c110 h _x5 _x3 h1 t h15 h2
  have h17 : ¬ p false 1 5 := fun t => c112 h _x4 _x3 h1 t h2 h15
  have h18 : p true 1 4 := Classical.byContradiction (fun t => c9 h h16 t)
  have h19 : p true 1 5 := Classical.byContradiction (fun t => c10 h h17 t)
  have h20 : ¬ p true 0 3 := fun t => c571 h h9 t _x38 h19 h18 _x41
  have h21 : ¬ p true 1 2 := fun t => c787 h h18 t _x36 h7 _x38 h4
  have h22 : ¬ p true 2 3 := fun t => c845 h h13 h18 h6 _x38 t _x36
  have h23 : ¬ p true 0 1 := fun t => c515 h h9 t h18 h4 _x38 h7
  have h24 : ¬ p true 0 5 := fun t => c617 h h9 t _x38 h4 h18 h13
  have h25 : ¬ p true 0 4 := fun t => c599 h h9 t h4 _x38 h19 h13
  exact c961 h h23 h20 h25 h24 h21 h22 h14 h0
theorem c4181 (_x34 : p true 2 4) (_x32 : p true 1 6) (_x37 : p true 3 4) (_x40 : p true 4 5) (_x7 : p false 1 2) (_x29 : ¬ p true 1 3) (_x36 : p true 2 6) (_x14 : p false 2 5) (_x38 : p true 3 5) (_x42 : p true 5 6) (_x27 : p true 0 6) (_x5 : p false 0 5) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : ¬ p true 0 2 := fun t => c635 h _x27 t _x34 _x37 _x38 _x42
  have h2 : ¬ p true 0 5 := fun t => c737 h _x27 t _x38 _x37 _x34 _x36
  have h3 : ¬ p true 0 3 := fun t => c695 h _x27 t _x38 _x40 _x34 _x36
  have h4 : ¬ p true 1 2 := fun t => c755 h _x32 t _x34 _x37 _x38 _x42
  have h5 : ¬ p true 1 5 := fun t => c857 h _x32 t _x38 _x37 _x34 _x36
  have h6 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h5)
  have h7 : ¬ p false 2 3 := fun t => c2023 h h0 _x1 _x14 _x3 _x5 t _x7 h6 _x2
  have h8 : p true 2 3 := Classical.byContradiction (fun t => c12 h h7 t)
  have h9 : ¬ p true 0 4 := fun t => c725 h _x27 t _x40 _x38 h8 _x36
  have h10 : ¬ p true 1 4 := fun t => c845 h _x32 t _x40 _x38 h8 _x36
  exact c911 h h1 h3 h9 h2 h4 _x29 h10 h5
theorem c4182 (_x7 : p false 1 2) (_x29 : ¬ p true 1 3) (_x36 : p true 2 6) (_x38 : p true 3 5) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c4176 h t _x38 _x5 _x4 _x3 _x2 _x1)
  have h2 : p true 5 6 := Classical.byContradiction (fun t => c4079 h t _x5 _x4 _x3 _x2 _x1)
  have h3 : ¬ p false 0 6 := fun t => c3956 h t _x5 _x1 _x2 _x4 _x3
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c6 h h3 t)
  have h5 : ¬ p false 4 5 := fun t => c108 h _x4 _x3 h0 _x7 h1 t
  have h6 : ¬ p false 3 4 := fun t => c138 h _x5 _x4 t h0 _x7 h1
  have h7 : p true 4 5 := Classical.byContradiction (fun t => c19 h h5 t)
  have h8 : p true 3 4 := Classical.byContradiction (fun t => c16 h h6 t)
  have h9 : ¬ p true 2 5 := fun t => c4178 h t _x7 _x29 _x36 _x38 _x5 _x4 _x3 _x2 _x1
  have h10 : ¬ p true 4 6 := fun t => c4180 h t _x7 _x29 _x36 _x38 _x5 _x4 _x3 _x2 _x1
  have h11 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h10)
  have h12 : ¬ p false 3 6 := fun t => c192 h _x4 _x2 _x7 h0 t h11
  have h13 : ¬ p false 1 6 := fun t => c486 h _x5 _x4 h11 t _x7 h1
  have h14 : p true 3 6 := Classical.byContradiction (fun t => c18 h h12 t)
  have h15 : p true 1 6 := Classical.byContradiction (fun t => c11 h h13 t)
  have h16 : ¬ p true 2 4 := fun t => c4181 h t h15 h8 h7 _x7 _x29 _x36 h1 _x38 h2 h4 _x5 _x3 _x2 _x1
  have h17 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h16)
  have h18 : ¬ p false 1 4 := fun t => c110 h _x5 _x3 h0 t h17 h1
  have h19 : ¬ p false 1 5 := fun t => c112 h _x4 _x3 h0 t h1 h17
  have h20 : p true 1 4 := Classical.byContradiction (fun t => c9 h h18 t)
  have h21 : p true 1 5 := Classical.byContradiction (fun t => c10 h h19 t)
  have h22 : ¬ p true 1 2 := fun t => c787 h h20 t _x36 h2 _x38 h8
  have h23 : ¬ p true 2 3 := fun t => c845 h h15 h20 h7 _x38 t _x36
  have h24 : ¬ p true 0 1 := fun t => c519 h h4 t h20 h7 _x38 h14
  have h25 : ¬ p true 0 3 := fun t => c575 h h4 t _x38 h7 h20 h15
  have h26 : ¬ p true 0 4 := fun t => c591 h h4 t h20 h21 _x38 h14
  have h27 : ¬ p true 0 5 := fun t => c617 h h4 t _x38 h8 h20 h15
  exact c961 h h24 h25 h26 h27 h22 h23 h16 h9
theorem c4183 (_x37 : p true 3 4) (_x40 : p true 4 5) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x36 : p true 2 6) (_x14 : p false 2 5) (_x38 : p true 3 5) (_x42 : p true 5 6) (_x27 : p true 0 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : ¬ p true 1 4 := fun t => c787 h t h0 _x36 _x42 _x38 _x37
  have h3 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h2)
  have h4 : ¬ p false 2 4 := fun t => c110 h _x5 _x3 h1 h3 t _x14
  have h5 : ¬ p false 3 5 := fun t => c102 h _x4 _x2 _x14 t h1 h3
  have h6 : ¬ p false 2 3 := fun t => c132 h _x5 _x4 h3 h1 t _x14
  have h7 : ¬ p false 4 5 := fun t => c104 h _x3 _x2 _x14 t h3 h1
  have h8 : p true 2 4 := Classical.byContradiction (fun t => c13 h h4 t)
  have h9 : p true 2 3 := Classical.byContradiction (fun t => c12 h h6 t)
  have h10 : ¬ p true 0 2 := fun t => c635 h _x27 t h8 _x37 _x38 _x42
  have h11 : ¬ p true 0 5 := fun t => c737 h _x27 t _x38 _x37 h8 _x36
  have h12 : ¬ p true 0 3 := fun t => c695 h _x27 t _x38 _x40 h8 _x36
  have h13 : ¬ p true 1 6 := fun t => c755 h t h0 h8 _x37 _x38 _x42
  have h14 : ¬ p true 0 4 := fun t => c725 h _x27 t _x40 _x38 h9 _x36
  have h15 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h13)
  have h16 : p true 1 5 := Classical.byContradiction (fun t => c907 h h10 h12 h14 h11 _x29 h2 t h13)
  have h17 : ¬ p false 5 6 := fun t => c456 h _x4 _x2 _x14 t h15 h3
  have h18 : ¬ p false 2 6 := fun t => c352 h _x5 _x3 h1 h15 t _x14
  have h19 : ¬ p true 3 6 := fun t => c779 h h16 h0 _x36 t _x37 _x40
  have h20 : p false 1 5 := Classical.byContradiction (fun t => c1512 h _x7 h6 h4 h18 t h5 h7 h17)
  have h21 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h19)
  exact c332 h _x3 _x2 _x14 h20 h15 h21
theorem c4184 (_x11 : p false 1 6) (_x16 : p false 3 4) (_x7 : ¬ p false 1 2) (_x8 : p false 1 3) (_x38 : p true 3 5) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 2 5 := Classical.byContradiction (fun t => c4176 h t _x38 _x5 _x4 _x3 _x2 _x1)
  have h1 : ¬ p false 1 5 := fun t => c98 h _x4 _x2 h0 t _x8 _x16
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c10 h h1 t)
  have h3 : ¬ p false 2 4 := fun t => c38 h _x5 _x1 _x8 _x16 t h0
  have h4 : p true 2 4 := Classical.byContradiction (fun t => c13 h h3 t)
  have h5 : ¬ p false 4 5 := fun t => c40 h _x2 _x1 _x8 _x16 t h0
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h7 : ¬ p false 5 6 := fun t => c336 h _x3 _x2 h0 t _x11 _x8
  have h8 : ¬ p false 2 6 := fun t => c352 h _x5 _x3 _x8 _x11 t h0
  have h9 : ¬ p false 4 6 := fun t => c3951 h _x8 _x11 h1 h3 h5 t h0 _x7 _x5 _x4 _x3 _x2
  have h10 : p true 4 6 := Classical.byContradiction (fun t => c20 h h9 t)
  have h11 : ¬ p true 3 6 := fun t => c763 h h2 h6 h4 h10 t _x38
  have h12 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h11)
  have h13 : ¬ p false 3 5 := fun t => c304 h _x2 _x1 _x11 h12 t h0
  have h14 : ¬ p false 2 3 := fun t => c302 h _x5 _x1 _x11 h12 t h0
  exact c1512 h _x7 h14 h3 h8 h1 h13 h5 h7
theorem c4185 (_x40 : p true 4 5) (_x29 : ¬ p true 1 3) (_x36 : p true 2 6) (_x38 : p true 3 5) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 1 2 := fun t => c4182 h t _x29 _x36 _x38 _x5 _x4 _x3 _x2 _x1
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h h0 t)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c4176 h t _x38 _x5 _x4 _x3 _x2 _x1)
  have h4 : p true 5 6 := Classical.byContradiction (fun t => c4079 h t _x5 _x4 _x3 _x2 _x1)
  have h5 : ¬ p false 0 6 := fun t => c3956 h t _x5 _x1 _x2 _x4 _x3
  have h6 : p true 0 6 := Classical.byContradiction (fun t => c6 h h5 t)
  have h7 : ¬ p true 3 4 := fun t => c4183 h t _x40 h0 _x29 _x36 h3 _x38 h4 h6 _x5 _x4 _x3 _x2
  have h8 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h7)
  have h9 : ¬ p false 2 4 := fun t => c38 h _x5 _x1 h2 h8 t h3
  have h10 : ¬ p false 1 5 := fun t => c98 h _x4 _x2 h3 t h2 h8
  have h11 : p true 2 4 := Classical.byContradiction (fun t => c13 h h9 t)
  have h12 : p true 1 5 := Classical.byContradiction (fun t => c10 h h10 t)
  have h13 : ¬ p true 0 1 := fun t => c383 h h6 t h1 h11 _x40 h4
  have h14 : ¬ p false 1 6 := fun t => c4184 h t h8 h0 h2 _x38 _x5 _x4 _x3 _x2 _x1
  have h15 : p true 1 6 := Classical.byContradiction (fun t => c11 h h14 t)
  have h16 : ¬ p false 4 6 := fun t => c4157 h h11 h15 h0 h7 _x29 _x40 _x36 t _x38 h4 h6 _x5 _x4 _x2 _x1
  have h17 : ¬ p true 3 6 := fun t => c759 h h15 h1 h11 _x40 _x38 t
  have h18 : ¬ p true 0 2 := fun t => c447 h h6 t h11 _x40 h12 h15
  have h19 : p true 4 6 := Classical.byContradiction (fun t => c20 h h16 t)
  have h20 : p true 2 3 := Classical.byContradiction (fun t => c3885 h h18 h13 _x36 h7 _x29 h11 h12 _x40 h17 t h15 h4 h1)
  exact c747 h h15 h1 h20 _x38 _x40 h19
theorem c4186 (_x29 : ¬ p true 1 3) (_x36 : p true 2 6) (_x38 : p true 3 5) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 2 5 := Classical.byContradiction (fun t => c4176 h t _x38 _x5 _x4 _x3 _x2 _x1)
  have h1 : p true 5 6 := Classical.byContradiction (fun t => c4079 h t _x5 _x4 _x3 _x2 _x1)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : ¬ p false 1 2 := fun t => c4182 h t _x29 _x36 _x38 _x5 _x4 _x3 _x2 _x1
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h h3 t)
  have h5 : ¬ p true 4 5 := fun t => c4185 h t _x29 _x36 _x38 _x5 _x4 _x3 _x2 _x1
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h5)
  have h7 : ¬ p false 1 4 := fun t => c104 h _x3 _x2 h0 h6 t h2
  have h8 : ¬ p false 3 4 := fun t => c40 h _x2 _x1 h2 t h6 h0
  have h9 : p true 1 4 := Classical.byContradiction (fun t => c9 h h7 t)
  have h10 : p true 3 4 := Classical.byContradiction (fun t => c16 h h8 t)
  exact c787 h h9 h4 _x36 h1 _x38 h10
theorem c4188 (_x11 : p false 1 6) (_x30 : p true 1 4) (_x40 : p true 4 5) (_x7 : p false 1 2) (_x14 : p false 2 5) (_x38 : p true 3 5) (_x42 : p true 5 6) (_x27 : p true 0 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) : False := by
  have h0 : ¬ p false 3 6 := fun t => c366 h _x5 _x3 t _x11 _x7 _x14
  have h1 : ¬ p false 4 6 := fun t => c486 h _x5 _x4 t _x11 _x7 _x14
  have h2 : p true 3 6 := Classical.byContradiction (fun t => c18 h h0 t)
  have h3 : p true 4 6 := Classical.byContradiction (fun t => c20 h h1 t)
  exact c2371 h _x30 _x27 _x38 h2 _x40 h3 _x42
theorem c4190 (_x11 : p false 1 6) (_x37 : p true 3 4) (_x40 : p true 4 5) (_x7 : p false 1 2) (_x36 : p true 2 6) (_x14 : p false 2 5) (_x38 : p true 3 5) (_x42 : p true 5 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) : False := by
  have h0 : ¬ p false 3 6 := fun t => c366 h _x5 _x3 t _x11 _x7 _x14
  have h1 : ¬ p false 4 6 := fun t => c486 h _x5 _x4 t _x11 _x7 _x14
  have h2 : p true 3 6 := Classical.byContradiction (fun t => c18 h h0 t)
  have h3 : p true 4 6 := Classical.byContradiction (fun t => c20 h h1 t)
  exact c3184 h _x38 _x42 h3 h2 _x36 _x40 _x37
theorem c4191 (_x41 : p true 4 6) (_x25 : ¬ p true 0 4) (_x34 : ¬ p true 2 4) (_x32 : p true 1 6) (_x37 : p true 3 4) (_x40 : p true 4 5) (_x7 : p false 1 2) (_x29 : p true 1 3) (_x36 : p true 2 6) (_x14 : p false 2 5) (_x42 : p true 5 6) (_x27 : p true 0 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : ¬ p true 2 5 := fun t => c807 h _x32 _x29 _x37 _x40 t _x36
  have h2 : ¬ p true 0 1 := fun t => c503 h _x27 t _x29 _x37 _x40 _x42
  have h3 : ¬ p true 1 2 := fun t => c789 h _x29 t _x36 _x42 _x40 _x37
  have h4 : ¬ p true 1 5 := fun t => c2054 h t h2 _x27 _x34 _x32 h3 _x29 _x25 h1 _x36 _x37 _x40 _x41
  have h5 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h4)
  have h6 : ¬ p false 1 4 := fun t => c2068 h h5 _x1 _x40 _x37 _x5 _x2 h0 _x32 t _x7 _x4 _x14 _x36
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c9 h h6 t)
  have h8 : ¬ p true 0 3 := fun t => c551 h _x27 t _x29 h7 _x40 _x42
  have h9 : ¬ p true 2 3 := fun t => c801 h h7 _x29 t _x36 _x42 _x40
  exact c3197 h _x25 h8 h9 h3 _x37 _x42 _x32 _x34 _x40 _x41 h1 _x29
theorem c4192 (_x31 : p true 1 5) (_x25 : ¬ p true 0 4) (_x34 : ¬ p true 2 4) (_x32 : p true 1 6) (_x37 : p true 3 4) (_x40 : p true 4 5) (_x29 : p true 1 3) (_x36 : p true 2 6) (_x42 : p true 5 6) (_x27 : p true 0 6) : False := by
  have h0 : ¬ p true 0 5 := fun t => c621 h _x27 t _x40 _x37 _x29 _x32
  have h1 : ¬ p true 2 5 := fun t => c807 h _x32 _x29 _x37 _x40 t _x36
  have h2 : ¬ p true 1 2 := fun t => c789 h _x29 t _x36 _x42 _x40 _x37
  have h3 : ¬ p true 0 3 := fun t => c567 h _x27 t _x37 _x40 _x31 _x32
  have h4 : ¬ p true 2 3 := fun t => c861 h _x32 _x31 _x40 _x37 t _x36
  exact c2071 h h0 h3 h4 _x34 h2 _x29 _x25 h1 _x37 _x40 _x42
theorem c4193 (_x37 : p true 3 4) (_x40 : p true 4 5) (_x7 : p false 1 2) (_x36 : p true 2 6) (_x38 : p true 3 5) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c4186 h t _x36 _x38 _x5 _x4 _x3 _x2 _x1)
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c4176 h t _x38 _x5 _x4 _x3 _x2 _x1)
  have h2 : p true 5 6 := Classical.byContradiction (fun t => c4079 h t _x5 _x4 _x3 _x2 _x1)
  have h3 : ¬ p false 0 6 := fun t => c3956 h t _x5 _x1 _x2 _x4 _x3
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c6 h h3 t)
  have h5 : ¬ p true 1 2 := fun t => c789 h h0 t _x36 h2 _x40 _x37
  have h6 : ¬ p false 1 6 := fun t => c4190 h t _x37 _x40 _x7 _x36 h1 _x38 h2 _x5 _x4 _x3
  have h7 : p true 1 6 := Classical.byContradiction (fun t => c11 h h6 t)
  have h8 : ¬ p true 2 5 := fun t => c807 h h7 h0 _x37 _x40 t _x36
  have h9 : ¬ p true 2 4 := fun t => c815 h h7 h0 _x38 _x40 t _x36
  have h10 : ¬ p true 0 4 := fun t => c605 h h4 t _x40 _x38 h0 h7
  have h11 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h9)
  have h12 : ¬ p true 4 6 := fun t => c4191 h t h10 h9 h7 _x37 _x40 _x7 h0 _x36 h1 h2 h4 _x5 _x4 _x2 _x1
  have h13 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h12)
  have h14 : ¬ p false 3 6 := fun t => c702 h _x5 _x3 t h13 h11 h1
  have h15 : p true 3 6 := Classical.byContradiction (fun t => c18 h h14 t)
  have h16 : ¬ p true 1 5 := fun t => c4192 h t h10 h9 h7 _x37 _x40 h0 _x36 h2 h4
  have h17 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h16)
  have h18 : ¬ p false 1 4 := fun t => c2068 h h17 _x1 _x40 _x37 _x5 _x2 h11 h7 t _x7 _x4 h1 _x36
  have h19 : p true 1 4 := Classical.byContradiction (fun t => c9 h h18 t)
  have h20 : ¬ p true 0 3 := fun t => c551 h h4 t h0 h19 _x40 h2
  have h21 : ¬ p true 2 3 := fun t => c801 h h19 h0 t _x36 h2 _x40
  exact c3193 h h10 h20 h2 h5 h21 _x37 h19 h15 h9 _x40 h8 h0
theorem c4194 (_x28 : p true 1 2) (_x13 : p false 2 4) (_x30 : p true 1 4) (_x40 : p true 4 5) (_x29 : p true 1 3) (_x36 : p true 2 6) (_x14 : p false 2 5) (_x38 : p true 3 5) (_x5 : p false 0 5) (_x3 : p false 0 3) : False := by
  have h0 : ¬ p true 4 6 := fun t => c785 h _x29 _x28 _x36 t _x40 _x38
  have h1 : ¬ p true 3 6 := fun t => c781 h _x30 _x28 _x36 t _x38 _x40
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h0)
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h1)
  exact c702 h _x5 _x3 h3 h2 _x13 _x14
theorem c4195 (_x41 : p true 4 6) (_x28 : ¬ p true 1 2) (_x33 : ¬ p true 2 3) (_x25 : ¬ p true 0 4) (_x24 : ¬ p true 0 3) (_x34 : ¬ p true 2 4) (_x30 : p true 1 4) (_x40 : p true 4 5) (_x29 : p true 1 3) (_x36 : p true 2 6) (_x38 : p true 3 5) (_x27 : p true 0 6) : False := by
  have h0 : ¬ p true 0 1 := fun t => c507 h _x27 t _x29 _x38 _x40 _x41
  have h1 : ¬ p true 2 5 := fun t => c813 h _x30 _x29 _x38 t _x36 _x41
  have h2 : ¬ p true 0 5 := fun t => c615 h _x27 t _x38 _x29 _x30 _x41
  exact c961 h h0 _x24 _x25 h2 _x28 _x33 _x34 h1
theorem c4196 (_x40 : p true 4 5) (_x7 : p false 1 2) (_x36 : p true 2 6) (_x38 : p true 3 5) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c4186 h t _x36 _x38 _x5 _x4 _x3 _x2 _x1)
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c4176 h t _x38 _x5 _x4 _x3 _x2 _x1)
  have h2 : p true 5 6 := Classical.byContradiction (fun t => c4079 h t _x5 _x4 _x3 _x2 _x1)
  have h3 : ¬ p false 0 6 := fun t => c3956 h t _x5 _x1 _x2 _x4 _x3
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c6 h h3 t)
  have h5 : ¬ p true 3 4 := fun t => c4193 h t _x40 _x7 _x36 _x38 _x5 _x4 _x3 _x2 _x1
  have h6 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h5)
  have h7 : ¬ p false 1 4 := fun t => c122 h _x5 _x3 h6 t _x7 h1
  have h8 : p true 1 4 := Classical.byContradiction (fun t => c9 h h7 t)
  have h9 : ¬ p true 2 4 := fun t => c817 h h8 h0 _x38 h2 _x36 t
  have h10 : ¬ p true 0 3 := fun t => c551 h h4 t h0 h8 _x40 h2
  have h11 : ¬ p true 0 4 := fun t => c587 h h4 t h8 h0 _x38 h2
  have h12 : ¬ p true 2 3 := fun t => c801 h h8 h0 t _x36 h2 _x40
  have h13 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h9)
  have h14 : ¬ p true 1 2 := fun t => c4194 h t h13 h8 _x40 h0 _x36 h1 _x38 _x5 _x3
  have h15 : ¬ p true 4 6 := fun t => c4195 h t h14 h12 h11 h10 h9 h8 _x40 h0 _x36 _x38 h4
  have h16 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h15)
  have h17 : ¬ p false 3 6 := fun t => c702 h _x5 _x3 t h16 h13 h1
  have h18 : p true 3 6 := Classical.byContradiction (fun t => c18 h h17 t)
  have h19 : ¬ p true 2 5 := fun t => c821 h h8 h0 h18 _x36 t _x40
  have h20 : ¬ p true 0 5 := fun t => c619 h h4 t _x40 h8 h0 h18
  have h21 : ¬ p true 0 1 := fun t => c519 h h4 t h8 _x40 _x38 h18
  exact c961 h h21 h10 h11 h20 h14 h12 h9 h19
theorem c4198 (_x11 : p false 1 6) (_x17 : ¬ p false 3 5) (_x12 : ¬ p false 2 3) (_x19 : p false 4 5) (_x7 : p false 1 2) (_x14 : p false 2 5) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 3 4 := fun t => c32 h _x3 _x1 _x7 _x14 _x19 t
  have h1 : ¬ p false 1 3 := fun t => c108 h _x4 _x3 t _x7 _x14 _x19
  have h2 : ¬ p false 0 6 := fun t => c3956 h t _x5 _x1 _x2 _x4 _x3
  have h3 : ¬ p false 4 6 := fun t => c486 h _x5 _x4 t _x11 _x7 _x14
  have h4 : ¬ p false 5 6 := fun t => c3960 h _x11 _x14 _x7 t _x4 _x3 _x2 _x1
  have h5 : ¬ p false 2 6 := fun t => c420 h _x4 _x1 _x11 t _x14 _x19
  exact c1713 h h1 _x12 h0 _x17 h2 h5 h3 h4
theorem c4199 (_x20 : ¬ p false 4 6) (_x11 : ¬ p false 1 6) (_x17 : ¬ p false 3 5) (_x12 : ¬ p false 2 3) (_x9 : p false 1 4) (_x16 : ¬ p false 3 4) (_x8 : ¬ p false 1 3) (_x7 : p false 1 2) (_x6 : ¬ p false 0 6) (_x5 : p false 0 5) (_x4 : p false 0 4) : False := by
  have h0 : p false 2 6 := Classical.byContradiction (fun t => c1716 h _x8 _x12 _x16 _x17 _x6 _x11 t _x20)
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c1714 h _x8 _x12 _x16 _x17 _x6 _x11 _x20 t)
  exact c468 h _x5 _x4 _x9 _x7 h0 h1
theorem c4200 (_x34 : p true 2 4) (_x7 : p false 1 2) (_x36 : p true 2 6) (_x38 : p true 3 5) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 2 5 := Classical.byContradiction (fun t => c4176 h t _x38 _x5 _x4 _x3 _x2 _x1)
  have h1 : ¬ p true 4 5 := fun t => c4196 h t _x7 _x36 _x38 _x5 _x4 _x3 _x2 _x1
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h1)
  have h3 : ¬ p false 3 4 := fun t => c32 h _x3 _x1 _x7 h0 h2 t
  have h4 : p true 3 4 := Classical.byContradiction (fun t => c16 h h3 t)
  have h5 : ¬ p false 1 3 := fun t => c108 h _x4 _x3 t _x7 h0 h2
  have h6 : p true 1 3 := Classical.byContradiction (fun t => c4186 h t _x36 _x38 _x5 _x4 _x3 _x2 _x1)
  have h7 : p true 5 6 := Classical.byContradiction (fun t => c4079 h t _x5 _x4 _x3 _x2 _x1)
  have h8 : ¬ p false 0 6 := fun t => c3956 h t _x5 _x1 _x2 _x4 _x3
  have h9 : ¬ p true 1 5 := fun t => c805 h t h6 h4 _x34 _x36 h7
  have h10 : ¬ p true 1 4 := fun t => c817 h t h6 _x38 h7 _x36 _x34
  have h11 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h9)
  have h12 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h10)
  have h13 : ¬ p false 2 3 := fun t => c120 h _x4 _x3 t h0 h11 h12
  have h14 : ¬ p false 3 5 := fun t => c128 h _x4 _x3 t h0 _x7 h12
  have h15 : ¬ p false 1 6 := fun t => c4198 h t h14 h13 h2 _x7 h0 _x5 _x4 _x3 _x2 _x1
  have h16 : p false 4 6 := Classical.byContradiction (fun t => c4199 h t h15 h14 h13 h12 h3 h5 _x7 h8 _x5 _x4)
  have h17 : ¬ p false 5 6 := fun t => c388 h _x4 _x1 _x7 h0 t h16
  have h18 : ¬ p false 2 6 := fun t => c390 h _x5 _x1 _x7 t h16 h2
  exact c1715 h h5 h13 h3 h14 h8 h15 h18 h17
theorem c4201 (_x11 : p false 1 6) (_x7 : p false 1 2) (_x36 : p true 2 6) (_x38 : p true 3 5) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p true 4 5 := fun t => c4196 h t _x7 _x36 _x38 _x5 _x4 _x3 _x2 _x1
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h0)
  have h2 : ¬ p true 2 4 := fun t => c4200 h t _x7 _x36 _x38 _x5 _x4 _x3 _x2 _x1
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h2)
  have h4 : ¬ p false 3 5 := fun t => c28 h _x3 _x1 _x7 h3 h1 t
  have h5 : p false 2 5 := Classical.byContradiction (fun t => c4176 h t _x38 _x5 _x4 _x3 _x2 _x1)
  have h6 : ¬ p false 3 4 := fun t => c32 h _x3 _x1 _x7 h5 h1 t
  have h7 : p true 3 4 := Classical.byContradiction (fun t => c16 h h6 t)
  have h8 : ¬ p false 1 3 := fun t => c108 h _x4 _x3 t _x7 h5 h1
  have h9 : p true 1 3 := Classical.byContradiction (fun t => c4186 h t _x36 _x38 _x5 _x4 _x3 _x2 _x1)
  have h10 : p true 5 6 := Classical.byContradiction (fun t => c4079 h t _x5 _x4 _x3 _x2 _x1)
  have h11 : ¬ p false 0 6 := fun t => c3956 h t _x5 _x1 _x2 _x4 _x3
  have h12 : p true 0 6 := Classical.byContradiction (fun t => c6 h h11 t)
  have h13 : ¬ p false 3 6 := fun t => c366 h _x5 _x3 t _x11 _x7 h5
  have h14 : ¬ p false 4 6 := fun t => c486 h _x5 _x4 t _x11 _x7 h5
  have h15 : ¬ p false 5 6 := fun t => c3960 h _x11 h5 _x7 t _x4 _x3 _x2 _x1
  have h16 : p false 2 3 := Classical.byContradiction (fun t => c4198 h _x11 h4 t h1 _x7 h5 _x5 _x4 _x3 _x2 _x1)
  have h17 : p true 3 6 := Classical.byContradiction (fun t => c18 h h13 t)
  have h18 : p true 4 6 := Classical.byContradiction (fun t => c20 h h14 t)
  have h19 : ¬ p false 1 4 := fun t => c54 h _x3 _x1 t h1 h5 h16
  have h20 : ¬ p false 1 5 := fun t => c116 h _x4 _x3 h16 _x7 t h1
  have h21 : ¬ p true 2 5 := fun t => c4126 h _x36 h0 h8 h2 _x7 h15 h18 t _x38 _x5 _x4 _x3 _x2 _x1
  have h22 : p true 1 4 := Classical.byContradiction (fun t => c9 h h19 t)
  have h23 : p true 1 5 := Classical.byContradiction (fun t => c10 h h20 t)
  have h24 : ¬ p true 1 2 := fun t => c787 h h22 t _x36 h10 _x38 h7
  have h25 : ¬ p true 0 4 := fun t => c587 h h12 t h22 h9 _x38 h10
  have h26 : ¬ p true 0 3 := fun t => c563 h h12 t h7 h22 h23 h10
  have h27 : ¬ p true 0 1 := fun t => c515 h h12 t h22 h7 _x38 h10
  have h28 : ¬ p true 2 3 := fun t => c837 h h23 h22 h7 t _x36 h10
  have h29 : ¬ p true 0 5 := fun t => c613 h h12 t h23 h22 h7 h17
  exact c961 h h27 h26 h25 h29 h24 h28 h2 h21
theorem c4202 (_x9 : p false 1 4) (_x12 : ¬ p false 2 3) (_x13 : p false 2 4) (_x7 : p false 1 2) (_x1 : p false 0 1) (_x14 : p false 2 5) (_x2 : p false 0 2) (_x11 : ¬ p false 1 6) (_x6 : ¬ p false 0 6) (_x5 : p false 0 5) (_x4 : p false 0 4) : False := by
  have h0 : ¬ p false 5 6 := fun t => c2060 h t _x12 _x6 _x11 _x1 _x5 _x2 _x13 _x9 _x7 _x4 _x14
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c2063 h t _x12 _x6 _x11 _x1 _x5 _x2 _x13 _x9 _x7 _x4 _x14)
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c2066 h t h0 _x14 _x4 _x12 _x6 _x11 _x5 _x2 _x13 _x9 _x7)
  exact c402 h _x5 _x1 _x9 h2 h1 _x14
theorem c4203 (_x9 : p false 1 4) (_x11 : ¬ p false 1 6) (_x13 : p false 2 4) (_x19 : p false 4 5) (_x7 : p false 1 2) (_x14 : p false 2 5) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 0 6 := fun t => c3956 h t _x5 _x1 _x2 _x4 _x3
  have h1 : ¬ p false 2 3 := fun t => c54 h _x3 _x1 _x9 _x19 _x14 t
  exact c4202 h _x9 h1 _x13 _x7 _x1 _x14 _x2 _x11 h0 _x5 _x4
theorem c4204 (_x10 : p false 1 5) (_x20 : ¬ p false 4 6) (_x11 : ¬ p false 1 6) (_x13 : p false 2 4) (_x16 : ¬ p false 3 4) (_x8 : ¬ p false 1 3) (_x19 : p false 4 5) (_x7 : p false 1 2) (_x6 : ¬ p false 0 6) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 3 5 := fun t => c28 h _x3 _x1 _x7 _x13 _x19 t
  have h1 : ¬ p false 2 3 := fun t => c116 h _x4 _x3 t _x7 _x10 _x19
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c1716 h _x8 h1 _x16 h0 _x6 _x11 t _x20)
  have h3 : p false 5 6 := Classical.byContradiction (fun t => c1714 h _x8 h1 _x16 h0 _x6 _x11 _x20 t)
  exact c414 h _x4 _x1 _x10 h3 h2 _x13
theorem c4205 (_x31 : p true 1 5) (_x26 : ¬ p true 0 5) (_x35 : ¬ p true 2 5) (_x22 : ¬ p true 0 1) (_x25 : ¬ p true 0 4) (_x28 : ¬ p true 1 2) (_x30 : p true 1 4) (_x34 : ¬ p true 2 4) (_x37 : p true 3 4) (_x36 : p true 2 6) (_x42 : p true 5 6) (_x27 : p true 0 6) : False := by
  have h0 : ¬ p true 0 3 := fun t => c563 h _x27 t _x37 _x30 _x31 _x42
  have h1 : ¬ p true 2 3 := fun t => c837 h _x31 _x30 _x37 t _x36 _x42
  exact c961 h _x22 h0 _x25 _x26 _x28 h1 _x34 _x35
theorem c4206 (_x7 : p false 1 2) (_x36 : p true 2 6) (_x38 : p true 3 5) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c4186 h t _x36 _x38 _x5 _x4 _x3 _x2 _x1)
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c4176 h t _x38 _x5 _x4 _x3 _x2 _x1)
  have h2 : p true 5 6 := Classical.byContradiction (fun t => c4079 h t _x5 _x4 _x3 _x2 _x1)
  have h3 : ¬ p false 0 6 := fun t => c3956 h t _x5 _x1 _x2 _x4 _x3
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c6 h h3 t)
  have h5 : ¬ p true 4 5 := fun t => c4196 h t _x7 _x36 _x38 _x5 _x4 _x3 _x2 _x1
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h5)
  have h7 : ¬ p false 1 3 := fun t => c108 h _x4 _x3 t _x7 h1 h6
  have h8 : ¬ p false 3 4 := fun t => c32 h _x3 _x1 _x7 h1 h6 t
  have h9 : p true 3 4 := Classical.byContradiction (fun t => c16 h h8 t)
  have h10 : ¬ p true 2 4 := fun t => c4200 h t _x7 _x36 _x38 _x5 _x4 _x3 _x2 _x1
  have h11 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h10)
  have h12 : ¬ p false 3 5 := fun t => c28 h _x3 _x1 _x7 h11 h6 t
  have h13 : ¬ p false 1 6 := fun t => c4201 h t _x7 _x36 _x38 _x5 _x4 _x3 _x2 _x1
  have h14 : p true 1 6 := Classical.byContradiction (fun t => c11 h h13 t)
  have h15 : ¬ p false 1 4 := fun t => c4203 h t h13 h11 h6 _x7 h1 _x5 _x4 _x3 _x2 _x1
  have h16 : p true 1 4 := Classical.byContradiction (fun t => c9 h h15 t)
  have h17 : ¬ p true 1 2 := fun t => c787 h h16 t _x36 h2 _x38 h9
  have h18 : ¬ p true 0 4 := fun t => c587 h h4 t h16 h0 _x38 h2
  have h19 : ¬ p true 0 1 := fun t => c515 h h4 t h16 h9 _x38 h2
  have h20 : ¬ p true 2 5 := fun t => c839 h h14 h16 h9 _x38 t _x36
  have h21 : ¬ p true 0 5 := fun t => c617 h h4 t _x38 h9 h16 h14
  have h22 : ¬ p true 1 5 := fun t => c4205 h t h21 h20 h19 h18 h17 h16 h10 h9 _x36 h2 h4
  have h23 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h22)
  have h24 : ¬ p false 2 3 := fun t => c116 h _x4 _x3 t _x7 h23 h6
  have h25 : p false 4 6 := Classical.byContradiction (fun t => c4204 h h23 t h13 h11 h8 h7 h6 _x7 h3 _x4 _x3 _x1)
  have h26 : ¬ p false 5 6 := fun t => c388 h _x4 _x1 _x7 h1 t h25
  have h27 : ¬ p false 2 6 := fun t => c390 h _x5 _x1 _x7 t h25 h6
  exact c1715 h h7 h24 h8 h12 h3 h13 h27 h26
theorem c4207 (_x40 : p true 4 5) (_x34 : p true 2 4) (_x7 : ¬ p false 1 2) (_x29 : p true 1 3) (_x36 : p true 2 6) (_x38 : p true 3 5) (_x42 : p true 5 6) (_x27 : p true 0 6) (_x5 : p false 0 5) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : ¬ p true 4 6 := fun t => c765 h _x29 h0 _x34 t _x42 _x38
  have h2 : ¬ p true 0 2 := fun t => c311 h _x27 t h0 _x29 _x38 _x42
  have h3 : ¬ p true 0 5 := fun t => c379 h _x27 t _x38 _x29 h0 _x36
  have h4 : ¬ p true 1 6 := fun t => c815 h t _x29 _x38 _x40 _x34 _x36
  have h5 : ¬ p true 0 1 := fun t => c383 h _x27 t h0 _x34 _x40 _x42
  have h6 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h4)
  exact c4161 h h6 h2 h3 _x7 h5 _x29 _x40 _x36 h1 _x38 _x42 _x5 _x3 _x2 _x1
theorem c4208 (_x34 : p true 2 4) (_x7 : ¬ p false 1 2) (_x29 : p true 1 3) (_x36 : p true 2 6) (_x14 : p false 2 5) (_x38 : p true 3 5) (_x42 : p true 5 6) (_x27 : p true 0 6) (_x5 : p false 0 5) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : ¬ p true 1 4 := fun t => c817 h t _x29 _x38 _x42 _x36 _x34
  have h2 : ¬ p true 4 6 := fun t => c765 h _x29 h0 _x34 t _x42 _x38
  have h3 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h1)
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h2)
  have h5 : ¬ p true 4 5 := fun t => c4207 h t _x34 _x7 _x29 _x36 _x38 _x42 _x27 _x5 _x3 _x2 _x1
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h5)
  have h7 : ¬ p false 2 3 := fun t => c54 h _x3 _x1 h3 h6 _x14 t
  have h8 : ¬ p false 1 6 := fun t => c424 h _x2 _x1 t h4 h6 _x14
  have h9 : p true 2 3 := Classical.byContradiction (fun t => c12 h h7 t)
  have h10 : p true 1 6 := Classical.byContradiction (fun t => c11 h h8 t)
  have h11 : ¬ p true 3 4 := fun t => c755 h h10 h0 _x34 t _x38 _x42
  have h12 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h11)
  have h13 : ¬ p true 1 5 := fun t => c3936 h _x36 t h0 _x42 _x29 h1 h11 h9 h10 h5 _x38 h2
  have h14 : ¬ p false 1 5 := fun t => c100 h _x3 _x2 _x14 t h3 h12
  exact c10 h h14 h13
theorem c4209 (_x40 : p true 4 5) (_x34 : ¬ p true 2 4) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x36 : p true 2 6) (_x14 : p false 2 5) (_x38 : p true 3 5) (_x42 : p true 5 6) (_x5 : p false 0 5) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : ¬ p true 3 4 := fun t => c789 h _x29 _x28 _x36 _x42 _x40 t
  have h2 : ¬ p true 4 6 := fun t => c785 h _x29 _x28 _x36 t _x40 _x38
  have h3 : ¬ p true 1 4 := fun t => c4194 h _x28 h0 t _x40 _x29 _x36 _x14 _x38 _x5 _x3
  have h4 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h1)
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h2)
  have h6 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h3)
  have h7 : ¬ p false 1 5 := fun t => c100 h _x3 _x2 _x14 t h6 h4
  have h8 : ¬ p false 3 6 := fun t => c702 h _x5 _x3 t h5 h0 _x14
  have h9 : p true 1 5 := Classical.byContradiction (fun t => c10 h h7 t)
  have h10 : p true 3 6 := Classical.byContradiction (fun t => c18 h h8 t)
  exact c3939 h h3 _x40 h9 _x34 h10 _x38 h2 _x42 _x14 _x28 _x5 _x3 _x1
theorem c4210 (_x9 : p false 1 4) (_x21 : ¬ p false 5 6) (_x15 : ¬ p false 2 6) (_x20 : ¬ p false 4 6) (_x40 : ¬ p true 4 5) (_x34 : ¬ p true 2 4) (_x23 : ¬ p true 0 2) (_x26 : ¬ p true 0 5) (_x28 : p true 1 2) (_x36 : p true 2 6) (_x14 : p false 2 5) (_x38 : p true 3 5) (_x42 : p true 5 6) (_x6 : ¬ p false 0 6) (_x5 : p false 0 5) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h4 : ¬ p false 1 3 := fun t => c110 h _x5 _x3 t _x9 h2 _x14
  have h5 : ¬ p false 3 5 := fun t => c48 h _x3 _x1 _x9 h2 _x14 t
  have h6 : ¬ p false 2 3 := fun t => c54 h _x3 _x1 _x9 h1 _x14 t
  have h7 : p false 3 4 := Classical.byContradiction (fun t => c1713 h h4 h6 t h5 _x6 _x15 _x20 _x21)
  have h8 : p true 2 3 := Classical.byContradiction (fun t => c12 h h6 t)
  have h9 : ¬ p false 1 5 := fun t => c100 h _x3 _x2 _x14 t _x9 h7
  have h10 : ¬ p true 0 1 := fun t => c263 h h3 t _x28 h8 _x38 _x42
  have h11 : ¬ p true 1 4 := fun t => c749 h t _x28 h8 _x38 _x42 h0
  have h12 : p true 1 5 := Classical.byContradiction (fun t => c10 h h9 t)
  have h13 : ¬ p true 3 4 := fun t => c745 h h12 _x28 h8 t h0 _x42
  exact c3528 h _x26 _x23 h10 _x40 h11 h12 h13 _x38 _x34 _x36 _x28
theorem c4211 (_x11 : p false 1 6) (_x36 : p true 2 6) (_x38 : p true 3 5) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 5 6 := Classical.byContradiction (fun t => c4079 h t _x5 _x4 _x3 _x2 _x1)
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c4176 h t _x38 _x5 _x4 _x3 _x2 _x1)
  have h2 : p true 1 3 := Classical.byContradiction (fun t => c4186 h t _x36 _x38 _x5 _x4 _x3 _x2 _x1)
  have h3 : ¬ p false 1 2 := fun t => c4206 h t _x36 _x38 _x5 _x4 _x3 _x2 _x1
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h h3 t)
  have h5 : ¬ p false 0 6 := fun t => c3956 h t _x5 _x1 _x2 _x4 _x3
  have h6 : p true 0 6 := Classical.byContradiction (fun t => c6 h h5 t)
  have h7 : ¬ p true 2 4 := fun t => c4208 h t h3 h2 _x36 h1 _x38 h0 h6 _x5 _x3 _x2 _x1
  have h8 : ¬ p true 4 5 := fun t => c4209 h t h7 h4 h2 _x36 h1 _x38 h0 _x5 _x3 _x2 _x1
  have h9 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h8)
  have h10 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h7)
  have h11 : ¬ p true 0 2 := fun t => c311 h h6 t h4 h2 _x38 h0
  have h12 : ¬ p true 0 5 := fun t => c379 h h6 t _x38 h2 h4 _x36
  have h13 : ¬ p false 4 6 := fun t => c424 h _x2 _x1 _x11 t h9 h1
  have h14 : ¬ p false 2 6 := fun t => c420 h _x4 _x1 _x11 t h1 h9
  have h15 : ¬ p false 5 6 := fun t => c426 h _x4 _x1 _x11 t h1 h10
  have h16 : ¬ p false 1 4 := fun t => c4210 h t h15 h14 h13 h8 h7 h11 h12 h4 _x36 h1 _x38 h0 h5 _x5 _x3 _x2 _x1
  have h17 : p true 1 4 := Classical.byContradiction (fun t => c9 h h16 t)
  have h18 : ¬ p true 3 4 := fun t => c787 h h17 h4 _x36 h0 _x38 t
  have h19 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h18)
  have h20 : ¬ p false 1 3 := fun t => c38 h _x5 _x1 t h19 h10 h1
  have h21 : ¬ p false 1 5 := fun t => c60 h _x3 _x1 t h1 h10 h19
  exact c1364 h h3 h20 h16 h21 h5 h14 h13 h15
theorem c4212 (_x20 : ¬ p false 4 6) (_x30 : ¬ p true 1 4) (_x9 : p false 1 4) (_x11 : ¬ p false 1 6) (_x40 : ¬ p true 4 5) (_x34 : ¬ p true 2 4) (_x23 : ¬ p true 0 2) (_x26 : ¬ p true 0 5) (_x28 : p true 1 2) (_x36 : p true 2 6) (_x14 : p false 2 5) (_x38 : p true 3 5) (_x42 : p true 5 6) (_x6 : ¬ p false 0 6) (_x5 : p false 0 5) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h2 : ¬ p false 2 3 := fun t => c54 h _x3 _x1 _x9 h1 _x14 t
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c12 h h2 t)
  have h4 : ¬ p true 0 1 := fun t => c263 h h0 t _x28 h3 _x38 _x42
  have h5 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h6 : ¬ p false 3 5 := fun t => c48 h _x3 _x1 _x9 h5 _x14 t
  have h7 : ¬ p false 1 3 := fun t => c110 h _x5 _x3 t _x9 h5 _x14
  have h8 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h9 : ¬ p false 5 6 := fun t => c4031 h _x9 h3 h7 _x40 _x38 _x11 _x14 _x28 _x34 h8 t _x6 _x5 _x3 _x2 _x1
  have h10 : p false 3 4 := Classical.byContradiction (fun t => c1714 h h7 h2 t h6 _x6 _x11 _x20 h9)
  have h11 : ¬ p false 1 5 := fun t => c100 h _x3 _x2 _x14 t _x9 h10
  have h12 : p true 1 5 := Classical.byContradiction (fun t => c10 h h11 t)
  have h13 : ¬ p true 3 4 := fun t => c745 h h12 _x28 h3 t h8 _x42
  exact c3528 h _x26 _x23 h4 _x40 _x30 h12 h13 _x38 _x34 _x36 _x28
theorem c4213 (_x30 : ¬ p true 1 4) (_x9 : p false 1 4) (_x11 : ¬ p false 1 6) (_x40 : ¬ p true 4 5) (_x34 : ¬ p true 2 4) (_x23 : ¬ p true 0 2) (_x26 : ¬ p true 0 5) (_x28 : p true 1 2) (_x36 : p true 2 6) (_x14 : p false 2 5) (_x38 : p true 3 5) (_x42 : p true 5 6) (_x6 : ¬ p false 0 6) (_x5 : p false 0 5) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h2 : ¬ p false 2 3 := fun t => c54 h _x3 _x1 _x9 h1 _x14 t
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c12 h h2 t)
  have h4 : ¬ p true 0 1 := fun t => c263 h h0 t _x28 h3 _x38 _x42
  have h5 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h6 : ¬ p false 3 5 := fun t => c48 h _x3 _x1 _x9 h5 _x14 t
  have h7 : ¬ p false 1 3 := fun t => c110 h _x5 _x3 t _x9 h5 _x14
  have h8 : p false 4 6 := Classical.byContradiction (fun t => c4212 h t _x30 _x9 _x11 _x40 _x34 _x23 _x26 _x28 _x36 _x14 _x38 _x42 _x6 _x5 _x3 _x2 _x1)
  have h9 : ¬ p false 5 6 := fun t => c404 h _x2 _x1 _x9 h8 t _x14
  have h10 : ¬ p false 2 6 := fun t => c402 h _x5 _x1 _x9 h8 t _x14
  have h11 : p false 3 4 := Classical.byContradiction (fun t => c1715 h h7 h2 t h6 _x6 _x11 h10 h9)
  have h12 : ¬ p false 1 5 := fun t => c100 h _x3 _x2 _x14 t _x9 h11
  have h13 : p true 1 5 := Classical.byContradiction (fun t => c10 h h12 t)
  have h14 : p true 4 6 := Classical.byContradiction (fun t => c3945 h _x30 h3 _x40 h13 _x34 _x38 t _x42 _x14 _x28 _x5 _x3 _x1)
  have h15 : ¬ p true 3 4 := fun t => c745 h h13 _x28 h3 t h14 _x42
  exact c3528 h _x26 _x23 h4 _x40 _x30 h13 h15 _x38 _x34 _x36 _x28
theorem c4214 (_x9 : p false 1 4) (_x11 : ¬ p false 1 6) (_x40 : ¬ p true 4 5) (_x34 : ¬ p true 2 4) (_x23 : ¬ p true 0 2) (_x26 : ¬ p true 0 5) (_x28 : p true 1 2) (_x36 : p true 2 6) (_x14 : p false 2 5) (_x38 : p true 3 5) (_x42 : p true 5 6) (_x6 : ¬ p false 0 6) (_x5 : p false 0 5) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h2 : ¬ p false 2 3 := fun t => c54 h _x3 _x1 _x9 h0 _x14 t
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c12 h h2 t)
  have h4 : ¬ p true 0 1 := fun t => c263 h h1 t _x28 h3 _x38 _x42
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c4213 h t _x9 _x11 _x40 _x34 _x23 _x26 _x28 _x36 _x14 _x38 _x42 _x6 _x5 _x3 _x2 _x1)
  have h6 : ¬ p true 3 4 := fun t => c787 h h5 _x28 _x36 _x42 _x38 t
  have h7 : ¬ p true 4 6 := fun t => c749 h h5 _x28 h3 _x38 _x42 t
  have h8 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h6)
  have h9 : ¬ p true 1 5 := fun t => c3532 h _x26 _x23 h4 _x40 h7 t h6 _x38 _x34 _x36 _x28
  have h10 : ¬ p false 1 5 := fun t => c100 h _x3 _x2 _x14 t _x9 h8
  exact c10 h h10 h9
theorem c4215 (_x21 : p false 5 6) (_x12 : p false 2 3) (_x20 : ¬ p false 4 6) (_x10 : ¬ p false 1 5) (_x8 : ¬ p false 1 3) (_x16 : p false 3 4) (_x9 : ¬ p false 1 4) (_x13 : p false 2 4) (_x7 : ¬ p false 1 2) (_x6 : ¬ p false 0 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x2 : p false 0 2) : False := by
  have h0 : ¬ p false 3 6 := fun t => c636 h _x5 _x2 _x13 _x16 t _x21
  have h1 : ¬ p false 2 6 := fun t => c716 h _x5 _x4 _x16 _x12 t _x21
  exact c1366 h _x7 _x8 _x9 _x10 _x6 h1 h0 _x20
theorem c4216 (_x20 : ¬ p false 4 6) (_x10 : ¬ p false 1 5) (_x8 : ¬ p false 1 3) (_x16 : p false 3 4) (_x9 : ¬ p false 1 4) (_x19 : p false 4 5) (_x13 : p false 2 4) (_x7 : ¬ p false 1 2) (_x14 : p false 2 5) (_x38 : p true 3 5) (_x42 : p true 5 6) (_x6 : ¬ p false 0 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h3 : ¬ p true 2 3 := fun t => c749 h h0 h1 t _x38 _x42 h2
  have h4 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h3)
  have h5 : ¬ p false 5 6 := fun t => c4215 h t h4 _x20 _x10 _x8 _x16 _x9 _x13 _x7 _x6 _x5 _x4 _x2
  have h6 : p false 2 6 := Classical.byContradiction (fun t => c1364 h _x7 _x8 _x9 _x10 _x6 t _x20 h5)
  have h7 : p false 3 6 := Classical.byContradiction (fun t => c1363 h _x7 _x8 _x9 _x10 _x6 t _x20 h5)
  exact c700 h _x4 _x3 h7 h6 _x14 _x19
theorem c4217 (_x10 : ¬ p false 1 5) (_x8 : ¬ p false 1 3) (_x2 : p false 0 2) (_x16 : p false 3 4) (_x9 : ¬ p false 1 4) (_x19 : p false 4 5) (_x13 : p false 2 4) (_x7 : ¬ p false 1 2) (_x14 : p false 2 5) (_x38 : p true 3 5) (_x42 : p true 5 6) (_x6 : ¬ p false 0 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) : False := by
  have h0 : p false 4 6 := Classical.byContradiction (fun t => c4216 h t _x10 _x8 _x16 _x9 _x19 _x13 _x7 _x14 _x38 _x42 _x6 _x5 _x4 _x3 _x2)
  have h1 : ¬ p false 5 6 := fun t => c656 h _x3 _x2 _x14 t h0 _x16
  have h2 : ¬ p false 3 6 := fun t => c702 h _x5 _x3 t h0 _x13 _x14
  have h3 : ¬ p false 2 6 := fun t => c688 h _x5 _x3 _x16 h0 t _x14
  exact c1365 h _x7 _x8 _x9 _x10 _x6 h3 h2 h1
theorem c4218 (_x36 : p true 2 6) (_x38 : p true 3 5) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 2 5 := Classical.byContradiction (fun t => c4176 h t _x38 _x5 _x4 _x3 _x2 _x1)
  have h1 : p true 5 6 := Classical.byContradiction (fun t => c4079 h t _x5 _x4 _x3 _x2 _x1)
  have h2 : ¬ p false 0 6 := fun t => c3956 h t _x5 _x1 _x2 _x4 _x3
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c6 h h2 t)
  have h4 : p true 1 3 := Classical.byContradiction (fun t => c4186 h t _x36 _x38 _x5 _x4 _x3 _x2 _x1)
  have h5 : ¬ p false 1 2 := fun t => c4206 h t _x36 _x38 _x5 _x4 _x3 _x2 _x1
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h h5 t)
  have h7 : ¬ p true 0 5 := fun t => c379 h h3 t _x38 h4 h6 _x36
  have h8 : ¬ p true 0 2 := fun t => c311 h h3 t h6 h4 _x38 h1
  have h9 : ¬ p true 2 4 := fun t => c4208 h t h5 h4 _x36 h0 _x38 h1 h3 _x5 _x3 _x2 _x1
  have h10 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h9)
  have h11 : ¬ p true 4 5 := fun t => c4209 h t h9 h6 h4 _x36 h0 _x38 h1 _x5 _x3 _x2 _x1
  have h12 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h11)
  have h13 : ¬ p false 1 6 := fun t => c4211 h t _x36 _x38 _x5 _x4 _x3 _x2 _x1
  have h14 : ¬ p false 1 4 := fun t => c4214 h t h13 h11 h9 h8 h7 h6 _x36 h0 _x38 h1 h2 _x5 _x3 _x2 _x1
  have h15 : p true 1 4 := Classical.byContradiction (fun t => c9 h h14 t)
  have h16 : ¬ p true 3 4 := fun t => c787 h h15 h6 _x36 h1 _x38 t
  have h17 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h16)
  have h18 : ¬ p false 1 3 := fun t => c38 h _x5 _x1 t h17 h10 h0
  have h19 : ¬ p false 1 5 := fun t => c60 h _x3 _x1 t h0 h10 h17
  exact c4217 h h19 h18 _x2 h17 h14 h12 h10 h5 h0 _x38 h1 h2 _x5 _x4 _x3
theorem c4219 (_x9 : p false 1 4) (_x40 : p true 4 5) (_x7 : p false 1 2) (_x15 : p false 2 6) (_x14 : p false 2 5) (_x38 : p true 3 5) (_x42 : p true 5 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 3 4 := fun t => c122 h _x5 _x3 t _x9 _x7 _x14
  have h1 : ¬ p false 4 6 := fun t => c402 h _x5 _x1 _x9 t _x15 _x14
  have h2 : ¬ p false 3 6 := fun t => c248 h _x4 _x3 t _x15 _x7 _x9
  have h3 : p true 3 4 := Classical.byContradiction (fun t => c16 h h0 t)
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c20 h h1 t)
  have h5 : p true 3 6 := Classical.byContradiction (fun t => c18 h h2 t)
  exact c2332 h h3 _x38 _x42 h4 _x40 h5
theorem c4220 (_x8 : p false 1 3) (_x37 : p true 3 4) (_x40 : p true 4 5) (_x7 : p false 1 2) (_x15 : p false 2 6) (_x14 : p false 2 5) (_x38 : p true 3 5) (_x42 : p true 5 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 4 6 := fun t => c228 h _x4 _x3 _x8 _x7 _x15 t
  have h1 : ¬ p false 3 6 := fun t => c282 h _x5 _x1 _x8 t _x15 _x14
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c20 h h0 t)
  have h3 : p true 3 6 := Classical.byContradiction (fun t => c18 h h1 t)
  exact c2332 h _x37 _x38 _x42 h2 _x40 h3
theorem c4221 (_x37 : p true 3 4) (_x40 : p true 4 5) (_x34 : p true 2 4) (_x7 : p false 1 2) (_x36 : ¬ p true 2 6) (_x14 : p false 2 5) (_x38 : p true 3 5) (_x42 : p true 5 6) (_x27 : p true 0 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x1 : p false 0 1) : False := by
  have h0 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h1 : ¬ p false 1 4 := fun t => c4219 h t _x40 _x7 h0 _x14 _x38 _x42 _x5 _x4 _x3 _x1
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c9 h h1 t)
  have h3 : ¬ p false 1 6 := fun t => c4188 h t h2 _x40 _x7 _x14 _x38 _x42 _x27 _x5 _x4 _x3
  have h4 : p true 1 6 := Classical.byContradiction (fun t => c11 h h3 t)
  have h5 : ¬ p true 0 3 := fun t => c575 h _x27 t _x38 _x40 h2 h4
  have h6 : ¬ p true 2 3 := fun t => c827 h h4 h2 _x34 t _x38 _x42
  have h7 : ¬ p true 0 1 := fun t => c515 h _x27 t h2 _x37 _x38 _x42
  have h8 : ¬ p true 1 2 := fun t => c755 h h4 t _x34 _x37 _x38 _x42
  have h9 : ¬ p true 0 5 := fun t => c617 h _x27 t _x38 _x37 h2 h4
  have h10 : ¬ p false 1 3 := fun t => c4220 h t _x37 _x40 _x7 h0 _x14 _x38 _x42 _x5 _x4 _x3 _x1
  have h11 : p true 1 3 := Classical.byContradiction (fun t => c8 h h10 t)
  have h12 : ¬ p true 2 5 := fun t => c803 h h4 h11 _x37 _x34 t _x42
  have h13 : ¬ p true 0 4 := fun t => c605 h _x27 t _x40 _x38 h11 h4
  exact c959 h h7 h5 h13 h9 h8 h6 h12 _x36
theorem c4222 (_x40 : p true 4 5) (_x34 : p true 2 4) (_x7 : p false 1 2) (_x36 : ¬ p true 2 6) (_x14 : p false 2 5) (_x38 : p true 3 5) (_x42 : p true 5 6) (_x27 : p true 0 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x1 : p false 0 1) : False := by
  have h0 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h1 : ¬ p false 1 4 := fun t => c4219 h t _x40 _x7 h0 _x14 _x38 _x42 _x5 _x4 _x3 _x1
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c9 h h1 t)
  have h3 : ¬ p true 3 4 := fun t => c4221 h t _x40 _x34 _x7 _x36 _x14 _x38 _x42 _x27 _x5 _x4 _x3 _x1
  have h4 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h3)
  have h5 : ¬ p false 4 6 := fun t => c152 h _x3 _x1 _x7 h0 t h4
  have h6 : ¬ p false 3 6 := fun t => c720 h _x5 _x4 h4 t h0 _x14
  have h7 : p true 4 6 := Classical.byContradiction (fun t => c20 h h5 t)
  have h8 : p true 3 6 := Classical.byContradiction (fun t => c18 h h6 t)
  exact c2371 h h2 _x27 _x38 h8 _x40 h7 _x42
theorem c4223 (_x9 : p false 1 4) (_x20 : ¬ p false 4 6) (_x11 : ¬ p false 1 6) (_x19 : p false 4 5) (_x7 : p false 1 2) (_x14 : p false 2 5) (_x6 : ¬ p false 0 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 3 4 := fun t => c32 h _x3 _x1 _x7 _x14 _x19 t
  have h1 : ¬ p false 1 3 := fun t => c108 h _x4 _x3 t _x7 _x14 _x19
  have h2 : ¬ p false 3 5 := fun t => c128 h _x4 _x3 t _x14 _x7 _x9
  have h3 : ¬ p false 2 3 := fun t => c54 h _x3 _x1 _x9 _x19 _x14 t
  exact c4199 h _x20 _x11 h2 h3 _x9 h0 h1 _x7 _x6 _x5 _x4
theorem c4224 (_x34 : p true 2 4) (_x7 : p false 1 2) (_x36 : ¬ p true 2 6) (_x14 : p false 2 5) (_x38 : p true 3 5) (_x42 : p true 5 6) (_x6 : ¬ p false 0 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x1 : p false 0 1) : False := by
  have h0 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h2 : ¬ p true 4 5 := fun t => c4222 h t _x34 _x7 _x36 _x14 _x38 _x42 h1 _x5 _x4 _x3 _x1
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h2)
  have h4 : ¬ p false 1 3 := fun t => c108 h _x4 _x3 t _x7 _x14 h3
  have h5 : ¬ p false 3 4 := fun t => c32 h _x3 _x1 _x7 _x14 h3 t
  have h6 : ¬ p false 1 6 := fun t => c420 h _x4 _x1 t h0 _x14 h3
  have h7 : ¬ p false 4 6 := fun t => c390 h _x5 _x1 _x7 h0 t h3
  have h8 : p true 1 3 := Classical.byContradiction (fun t => c8 h h4 t)
  have h9 : p true 3 4 := Classical.byContradiction (fun t => c16 h h5 t)
  have h10 : p true 1 6 := Classical.byContradiction (fun t => c11 h h6 t)
  have h11 : p true 4 6 := Classical.byContradiction (fun t => c20 h h7 t)
  have h12 : ¬ p true 2 5 := fun t => c803 h h10 h8 h9 _x34 t _x42
  have h13 : ¬ p false 1 4 := fun t => c4223 h t h7 h6 h3 _x7 _x14 _x6 _x5 _x4 _x3 _x1
  have h14 : p true 1 4 := Classical.byContradiction (fun t => c9 h h13 t)
  have h15 : ¬ p true 0 4 := fun t => c587 h h1 t h14 h8 _x38 _x42
  have h16 : ¬ p true 0 1 := fun t => c515 h h1 t h14 h9 _x38 _x42
  have h17 : ¬ p true 0 5 := fun t => c617 h h1 t _x38 h9 h14 h10
  have h18 : ¬ p true 2 3 := fun t => c827 h h10 h14 _x34 t _x38 _x42
  have h19 : p true 0 3 := Classical.byContradiction (fun t => c2344 h _x34 h17 t h15 h8 h12 h18 h16 h14 _x38 h11 _x42)
  have h20 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h18)
  have h21 : ¬ p true 1 5 := fun t => c571 h h1 h19 _x38 t h14 h11
  have h22 : ¬ p false 1 5 := fun t => c116 h _x4 _x3 h20 _x7 t h3
  exact c10 h h22 h21
theorem c4225 (_x41 : p true 4 6) (_x29 : p true 1 3) (_x37 : p true 3 4) (_x32 : p true 1 6) (_x30 : p true 1 4) (_x40 : p true 4 5) (_x34 : ¬ p true 2 4) (_x7 : p false 1 2) (_x36 : ¬ p true 2 6) (_x38 : p true 3 5) (_x42 : p true 5 6) (_x27 : p true 0 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) : False := by
  have h0 : ¬ p true 0 5 := fun t => c617 h _x27 t _x38 _x37 _x30 _x32
  have h1 : ¬ p true 0 1 := fun t => c515 h _x27 t _x30 _x37 _x38 _x42
  have h2 : ¬ p true 2 5 := fun t => c4122 h _x37 _x36 _x40 _x29 _x34 _x7 _x41 t _x38 _x42 _x27 _x5 _x4 _x3
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c2330 h _x29 h2 t _x34 h0 h1 _x27 _x30 _x36 _x38 _x40 _x42)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c2323 h _x29 h2 t _x34 h0 h1 _x27 _x30 _x36 _x38 _x40 _x42)
  exact c747 h _x32 h4 h3 _x38 _x40 _x41
theorem c4226 (_x37 : p true 3 4) (_x40 : p true 4 5) (_x34 : ¬ p true 2 4) (_x7 : p false 1 2) (_x36 : ¬ p true 2 6) (_x14 : p false 2 5) (_x38 : p true 3 5) (_x42 : p true 5 6) (_x27 : p true 0 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x1 : p false 0 1) : False := by
  have h0 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h1 : ¬ p false 1 4 := fun t => c4219 h t _x40 _x7 h0 _x14 _x38 _x42 _x5 _x4 _x3 _x1
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c9 h h1 t)
  have h3 : ¬ p false 1 6 := fun t => c4188 h t h2 _x40 _x7 _x14 _x38 _x42 _x27 _x5 _x4 _x3
  have h4 : p true 1 6 := Classical.byContradiction (fun t => c11 h h3 t)
  have h5 : ¬ p true 0 3 := fun t => c575 h _x27 t _x38 _x40 h2 h4
  have h6 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h7 : ¬ p false 1 3 := fun t => c4220 h t _x37 _x40 _x7 h0 _x14 _x38 _x42 _x5 _x4 _x3 _x1
  have h8 : ¬ p true 0 1 := fun t => c515 h _x27 t h2 _x37 _x38 _x42
  have h9 : p true 1 3 := Classical.byContradiction (fun t => c8 h h7 t)
  have h10 : ¬ p true 4 6 := fun t => c4225 h t h9 _x37 h4 h2 _x40 _x34 _x7 _x36 _x38 _x42 _x27 _x5 _x4 _x3
  have h11 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h10)
  have h12 : ¬ p false 3 6 := fun t => c702 h _x5 _x3 t h11 h6 _x14
  have h13 : ¬ p false 1 5 := fun t => c408 h _x4 _x1 t _x14 h0 h11
  have h14 : p true 3 6 := Classical.byContradiction (fun t => c18 h h12 t)
  have h15 : p true 1 5 := Classical.byContradiction (fun t => c10 h h13 t)
  have h16 : p true 2 5 := Classical.byContradiction (fun t => c3284 h h14 h9 _x34 h15 _x38 _x37 _x36 h4 _x42 _x40 h2 t)
  have h17 : ¬ p true 1 2 := fun t => c771 h h4 t h16 _x40 _x37 h14
  have h18 : ¬ p true 2 3 := fun t => c835 h h4 h2 _x37 t h16 _x42
  exact c3163 h h8 h5 h18 h4 h17 h2 _x34 h14 _x37 h15 _x40 _x36 h9
theorem c4227 (_x40 : p true 4 5) (_x34 : ¬ p true 2 4) (_x7 : p false 1 2) (_x36 : ¬ p true 2 6) (_x14 : p false 2 5) (_x38 : p true 3 5) (_x42 : p true 5 6) (_x27 : p true 0 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x1 : p false 0 1) : False := by
  have h0 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h1 : ¬ p false 1 4 := fun t => c4219 h t _x40 _x7 h0 _x14 _x38 _x42 _x5 _x4 _x3 _x1
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c9 h h1 t)
  have h3 : ¬ p true 3 4 := fun t => c4226 h t _x40 _x34 _x7 _x36 _x14 _x38 _x42 _x27 _x5 _x4 _x3 _x1
  have h4 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h3)
  have h5 : ¬ p false 4 6 := fun t => c152 h _x3 _x1 _x7 h0 t h4
  have h6 : ¬ p false 3 6 := fun t => c720 h _x5 _x4 h4 t h0 _x14
  have h7 : p true 4 6 := Classical.byContradiction (fun t => c20 h h5 t)
  have h8 : p true 3 6 := Classical.byContradiction (fun t => c18 h h6 t)
  exact c2371 h h2 _x27 _x38 h8 _x40 h7 _x42
theorem c4228 (_x7 : p false 1 2) (_x38 : p true 3 5) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p true 2 6 := fun t => c4218 h t _x38 _x5 _x4 _x3 _x2 _x1
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h0)
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c4176 h t _x38 _x5 _x4 _x3 _x2 _x1)
  have h3 : p true 5 6 := Classical.byContradiction (fun t => c4079 h t _x5 _x4 _x3 _x2 _x1)
  have h4 : ¬ p false 0 6 := fun t => c3956 h t _x5 _x1 _x2 _x4 _x3
  have h5 : p true 0 6 := Classical.byContradiction (fun t => c6 h h4 t)
  have h6 : ¬ p true 2 4 := fun t => c4224 h t _x7 h0 h2 _x38 h3 h4 _x5 _x4 _x3 _x1
  have h7 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h6)
  have h8 : ¬ p true 4 5 := fun t => c4227 h t h6 _x7 h0 h2 _x38 h3 h5 _x5 _x4 _x3 _x1
  have h9 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h8)
  have h10 : ¬ p false 1 3 := fun t => c108 h _x4 _x3 t _x7 h2 h9
  have h11 : ¬ p false 3 4 := fun t => c32 h _x3 _x1 _x7 h2 h9 t
  have h12 : ¬ p false 3 6 := fun t => c700 h _x4 _x3 t h1 h2 h9
  have h13 : ¬ p false 1 6 := fun t => c420 h _x4 _x1 t h1 h2 h9
  have h14 : ¬ p false 5 6 := fun t => c392 h _x4 _x1 _x7 h1 t h9
  have h15 : ¬ p false 4 6 := fun t => c390 h _x5 _x1 _x7 h1 t h9
  have h16 : ¬ p false 1 4 := fun t => c4203 h t h13 h7 h9 _x7 h2 _x5 _x4 _x3 _x2 _x1
  have h17 : ¬ p false 3 5 := fun t => c28 h _x3 _x1 _x7 h7 h9 t
  have h18 : p true 1 3 := Classical.byContradiction (fun t => c8 h h10 t)
  have h19 : p true 3 4 := Classical.byContradiction (fun t => c16 h h11 t)
  have h20 : ¬ p false 1 5 := fun t => c4204 h t h15 h13 h7 h11 h10 h9 _x7 h4 _x4 _x3 _x1
  have h21 : p true 3 6 := Classical.byContradiction (fun t => c18 h h12 t)
  have h22 : p true 1 6 := Classical.byContradiction (fun t => c11 h h13 t)
  have h23 : p true 4 6 := Classical.byContradiction (fun t => c20 h h15 t)
  have h24 : p true 1 4 := Classical.byContradiction (fun t => c9 h h16 t)
  have h25 : p true 1 5 := Classical.byContradiction (fun t => c10 h h20 t)
  have h26 : p true 2 5 := Classical.byContradiction (fun t => c3268 h _x38 h6 h18 t h25 h24 h3 h21 h19 h22 h0 h23)
  exact c4127 h h11 h13 h15 h0 h17 h9 h10 h6 _x7 h14 h23 h26 _x38 h3 h4 _x5 _x4 _x3
theorem c4229 (_x37 : p true 3 4) (_x34 : p true 2 4) (_x40 : p true 4 5) (_x28 : p true 1 2) (_x36 : ¬ p true 2 6) (_x14 : p false 2 5) (_x38 : p true 3 5) (_x42 : p true 5 6) (_x27 : p true 0 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) : False := by
  have h0 : ¬ p true 0 1 := fun t => c383 h _x27 t _x28 _x34 _x40 _x42
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h2 : ¬ p true 0 2 := fun t => c635 h _x27 t _x34 _x37 _x38 _x42
  have h3 : ¬ p true 1 6 := fun t => c755 h t _x28 _x34 _x37 _x38 _x42
  have h4 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h3)
  have h5 : ¬ p false 1 4 := fun t => c472 h _x5 _x4 t h4 h1 _x14
  have h6 : ¬ p false 1 3 := fun t => c352 h _x5 _x3 t h4 h1 _x14
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c9 h h5 t)
  have h8 : p true 1 3 := Classical.byContradiction (fun t => c8 h h6 t)
  have h9 : ¬ p true 0 3 := fun t => c551 h _x27 t h8 h7 _x40 _x42
  have h10 : ¬ p true 0 4 := fun t => c587 h _x27 t h7 h8 _x38 _x42
  have h11 : ¬ p true 4 6 := fun t => c765 h h8 _x28 _x34 t _x42 _x38
  have h12 : ¬ p true 3 6 := fun t => c761 h h8 _x28 _x34 _x40 _x42 t
  exact c1161 h h0 h2 h9 h10 h3 _x36 h12 h11
theorem c4230 (_x34 : p true 2 4) (_x40 : p true 4 5) (_x38 : p true 3 5) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 1 2 := fun t => c4228 h t _x38 _x5 _x4 _x3 _x2 _x1
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h h0 t)
  have h2 : ¬ p true 2 6 := fun t => c4218 h t _x38 _x5 _x4 _x3 _x2 _x1
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h2)
  have h4 : p false 2 5 := Classical.byContradiction (fun t => c4176 h t _x38 _x5 _x4 _x3 _x2 _x1)
  have h5 : p true 5 6 := Classical.byContradiction (fun t => c4079 h t _x5 _x4 _x3 _x2 _x1)
  have h6 : ¬ p false 0 6 := fun t => c3956 h t _x5 _x1 _x2 _x4 _x3
  have h7 : p true 0 6 := Classical.byContradiction (fun t => c6 h h6 t)
  have h8 : ¬ p true 3 4 := fun t => c4229 h t _x34 _x40 h1 h2 h4 _x38 h5 h7 _x5 _x4 _x3
  have h9 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h8)
  have h10 : ¬ p false 4 6 := fun t => c688 h _x5 _x3 h9 t h3 h4
  have h11 : ¬ p false 3 6 := fun t => c720 h _x5 _x4 h9 t h3 h4
  have h12 : p true 4 6 := Classical.byContradiction (fun t => c20 h h10 t)
  have h13 : p true 3 6 := Classical.byContradiction (fun t => c18 h h11 t)
  have h14 : ¬ p false 1 4 := fun t => c3804 h h9 h13 _x34 t h12 h4 h1 _x3 _x2 _x1
  have h15 : ¬ p true 1 4 := fun t => c2371 h t h7 _x38 h13 _x40 h12 h5
  exact c9 h h14 h15
theorem c4231 (_x9 : p false 1 4) (_x37 : p true 3 4) (_x13 : p false 2 4) (_x40 : p true 4 5) (_x15 : p false 2 6) (_x14 : p false 2 5) (_x38 : p true 3 5) (_x42 : p true 5 6) (_x5 : p false 0 5) (_x3 : p false 0 3) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 4 6 := fun t => c402 h _x5 _x1 _x9 t _x15 _x14
  have h1 : ¬ p false 3 6 := fun t => c168 h _x3 _x1 _x9 _x13 _x15 t
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c20 h h0 t)
  have h3 : p true 3 6 := Classical.byContradiction (fun t => c18 h h1 t)
  exact c2332 h _x37 _x38 _x42 h2 _x40 h3
theorem c4232 (_x41 : p true 4 6) (_x37 : p true 3 4) (_x40 : p true 4 5) (_x38 : p true 3 5) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 5 6 := Classical.byContradiction (fun t => c4079 h t _x5 _x4 _x3 _x2 _x1)
  have h1 : ¬ p false 0 6 := fun t => c3956 h t _x5 _x1 _x2 _x4 _x3
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c6 h h1 t)
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c4176 h t _x38 _x5 _x4 _x3 _x2 _x1)
  have h4 : ¬ p true 2 6 := fun t => c4218 h t _x38 _x5 _x4 _x3 _x2 _x1
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h4)
  have h6 : ¬ p true 2 4 := fun t => c4230 h t _x40 _x38 _x5 _x4 _x3 _x2 _x1
  have h7 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h6)
  have h8 : ¬ p false 1 4 := fun t => c4231 h t _x37 h7 _x40 h5 h3 _x38 h0 _x5 _x3 _x1
  have h9 : p true 1 4 := Classical.byContradiction (fun t => c9 h h8 t)
  have h10 : ¬ p true 0 1 := fun t => c515 h h2 t h9 _x37 _x38 h0
  have h11 : ¬ p false 1 2 := fun t => c4228 h t _x38 _x5 _x4 _x3 _x2 _x1
  have h12 : p true 1 2 := Classical.byContradiction (fun t => c7 h h11 t)
  have h13 : ¬ p true 3 6 := fun t => c2332 h _x37 _x38 h0 _x41 _x40 t
  have h14 : ¬ p true 2 5 := fun t => c4129 h _x37 _x40 h12 _x41 t _x38 h0 h2 _x5 _x4 _x3 _x2
  have h15 : ¬ p true 2 3 := fun t => c749 h h9 h12 t _x38 h0 _x41
  have h16 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h13)
  have h17 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h15)
  have h18 : ¬ p false 1 3 := fun t => c282 h _x5 _x1 t h16 h5 h3
  have h19 : ¬ p false 1 6 := fun t => c182 h _x4 _x1 t h16 h17 h7
  have h20 : p true 1 3 := Classical.byContradiction (fun t => c8 h h18 t)
  have h21 : p true 1 6 := Classical.byContradiction (fun t => c11 h h19 t)
  have h22 : ¬ p true 0 5 := fun t => c621 h h2 t _x40 _x37 h20 h21
  exact c2330 h h20 h14 h15 h6 h22 h10 h2 h9 h4 _x38 _x40 h0
theorem c4233 (_x37 : p true 3 4) (_x40 : p true 4 5) (_x38 : p true 3 5) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p true 2 4 := fun t => c4230 h t _x40 _x38 _x5 _x4 _x3 _x2 _x1
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h0)
  have h2 : ¬ p false 1 2 := fun t => c4228 h t _x38 _x5 _x4 _x3 _x2 _x1
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h h2 t)
  have h4 : ¬ p true 2 6 := fun t => c4218 h t _x38 _x5 _x4 _x3 _x2 _x1
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h4)
  have h6 : p false 2 5 := Classical.byContradiction (fun t => c4176 h t _x38 _x5 _x4 _x3 _x2 _x1)
  have h7 : p true 5 6 := Classical.byContradiction (fun t => c4079 h t _x5 _x4 _x3 _x2 _x1)
  have h8 : ¬ p false 0 6 := fun t => c3956 h t _x5 _x1 _x2 _x4 _x3
  have h9 : p true 0 6 := Classical.byContradiction (fun t => c6 h h8 t)
  have h10 : ¬ p false 1 4 := fun t => c4231 h t _x37 h1 _x40 h5 h6 _x38 h7 _x5 _x3 _x1
  have h11 : p true 1 4 := Classical.byContradiction (fun t => c9 h h10 t)
  have h12 : ¬ p true 0 1 := fun t => c515 h h9 t h11 _x37 _x38 h7
  have h13 : ¬ p true 4 6 := fun t => c4232 h t _x37 _x40 _x38 _x5 _x4 _x3 _x2 _x1
  have h14 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h13)
  have h15 : ¬ p false 1 6 := fun t => c422 h _x5 _x1 t h14 h1 h6
  have h16 : ¬ p false 3 6 := fun t => c702 h _x5 _x3 t h14 h1 h6
  have h17 : ¬ p false 1 5 := fun t => c408 h _x4 _x1 t h6 h5 h14
  have h18 : p true 1 6 := Classical.byContradiction (fun t => c11 h h15 t)
  have h19 : p true 3 6 := Classical.byContradiction (fun t => c18 h h16 t)
  have h20 : p true 1 5 := Classical.byContradiction (fun t => c10 h h17 t)
  have h21 : ¬ p true 2 3 := fun t => c743 h h18 h3 t _x37 _x40 h7
  have h22 : ¬ p true 0 5 := fun t => c617 h h9 t _x38 _x37 h11 h18
  have h23 : ¬ p true 0 3 := fun t => c575 h h9 t _x38 _x40 h11 h18
  have h24 : ¬ p true 2 5 := fun t => c775 h h11 h3 t h7 h19 _x37
  have h25 : ¬ p true 0 4 := fun t => c591 h h9 t h11 h20 _x38 h19
  exact c957 h h12 h23 h25 h22 h21 h0 h24 h4
theorem c4234 (_x40 : p true 4 5) (_x38 : p true 3 5) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 1 2 := fun t => c4228 h t _x38 _x5 _x4 _x3 _x2 _x1
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h h0 t)
  have h2 : ¬ p true 2 6 := fun t => c4218 h t _x38 _x5 _x4 _x3 _x2 _x1
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h2)
  have h4 : p false 2 5 := Classical.byContradiction (fun t => c4176 h t _x38 _x5 _x4 _x3 _x2 _x1)
  have h5 : ¬ p false 0 6 := fun t => c3956 h t _x5 _x1 _x2 _x4 _x3
  have h6 : ¬ p true 2 4 := fun t => c4230 h t _x40 _x38 _x5 _x4 _x3 _x2 _x1
  have h7 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h6)
  have h8 : ¬ p true 3 4 := fun t => c4233 h t _x40 _x38 _x5 _x4 _x3 _x2 _x1
  have h9 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h8)
  have h10 : ¬ p false 4 6 := fun t => c688 h _x5 _x3 h9 t h3 h4
  have h11 : ¬ p false 3 6 := fun t => c720 h _x5 _x4 h9 t h3 h4
  have h12 : ¬ p false 1 6 := fun t => c180 h _x3 _x1 t h3 h7 h9
  have h13 : ¬ p false 1 3 := fun t => c38 h _x5 _x1 t h9 h7 h4
  have h14 : ¬ p false 5 6 := fun t => c684 h _x5 _x3 h9 h7 h3 t
  have h15 : ¬ p false 1 5 := fun t => c60 h _x3 _x1 t h4 h7 h9
  have h16 : p true 4 6 := Classical.byContradiction (fun t => c20 h h10 t)
  have h17 : p true 1 6 := Classical.byContradiction (fun t => c11 h h12 t)
  have h18 : p false 1 4 := Classical.byContradiction (fun t => c1363 h h0 h13 t h15 h5 h11 h10 h14)
  have h19 : ¬ p true 2 3 := fun t => c747 h h17 h1 t _x38 _x40 h16
  have h20 : ¬ p false 2 3 := fun t => c50 h _x5 _x1 h18 h9 t h4
  exact c12 h h20 h19
theorem c4235 (_x34 : p true 2 4) (_x32 : p true 1 6) (_x19 : p false 4 5) (_x28 : p true 1 2) (_x15 : p false 2 6) (_x14 : p false 2 5) (_x38 : p true 3 5) (_x42 : p true 5 6) (_x5 : p false 0 5) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p true 3 4 := fun t => c755 h _x32 _x28 _x34 t _x38 _x42
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h0)
  have h2 : ¬ p false 4 6 := fun t => c688 h _x5 _x3 h1 t _x15 _x14
  have h3 : ¬ p false 1 3 := fun t => c40 h _x2 _x1 t h1 _x19 _x14
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c20 h h2 t)
  have h5 : p true 1 3 := Classical.byContradiction (fun t => c8 h h3 t)
  exact c765 h h5 _x28 _x34 h4 _x42 _x38
theorem c4236 (_x9 : p false 1 4) (_x20 : ¬ p false 4 6) (_x37 : p true 3 4) (_x8 : ¬ p false 1 3) (_x13 : p false 2 4) (_x11 : ¬ p false 1 6) (_x19 : p false 4 5) (_x28 : p true 1 2) (_x15 : p false 2 6) (_x14 : p false 2 5) (_x42 : p true 5 6) (_x6 : ¬ p false 0 6) (_x5 : p false 0 5) (_x3 : p false 0 3) (_x1 : p false 0 1) : False := by
  have h0 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h1 : ¬ p false 3 5 := fun t => c48 h _x3 _x1 _x9 _x13 _x14 t
  have h2 : ¬ p false 5 6 := fun t => c396 h _x5 _x1 _x9 _x13 _x15 t
  have h3 : ¬ p false 2 3 := fun t => c54 h _x3 _x1 _x9 _x19 _x14 t
  have h4 : p true 2 3 := Classical.byContradiction (fun t => c12 h h3 t)
  have h5 : p false 3 4 := Classical.byContradiction (fun t => c1714 h _x8 h3 t h1 _x6 _x11 _x20 h2)
  have h6 : ¬ p true 1 5 := fun t => c745 h t _x28 h4 _x37 h0 _x42
  have h7 : ¬ p false 1 5 := fun t => c60 h _x3 _x1 t _x14 _x13 h5
  exact c10 h h7 h6
theorem c4237 (_x20 : ¬ p false 4 6) (_x37 : p true 3 4) (_x8 : ¬ p false 1 3) (_x34 : ¬ p true 2 4) (_x39 : p true 3 6) (_x11 : ¬ p false 1 6) (_x19 : p false 4 5) (_x28 : p true 1 2) (_x36 : ¬ p true 2 6) (_x14 : p false 2 5) (_x38 : p true 3 5) (_x42 : p true 5 6) (_x6 : ¬ p false 0 6) (_x5 : p false 0 5) (_x3 : p false 0 3) (_x1 : p false 0 1) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c8 h _x8 t)
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h2 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h5 : ¬ p true 2 5 := fun t => c767 h h2 _x28 t _x38 _x37 h4
  have h6 : ¬ p false 1 4 := fun t => c4236 h t _x20 _x37 _x8 h1 _x11 _x19 _x28 h3 _x14 _x42 _x6 _x5 _x3 _x1
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c9 h h6 t)
  have h8 : ¬ p true 2 3 := fun t => c749 h h7 _x28 t _x38 _x42 h4
  have h9 : ¬ p true 1 5 := fun t => c3268 h _x38 _x34 h0 h5 t h7 _x42 _x39 _x37 h2 _x36 h4
  have h10 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h8)
  have h11 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h9)
  exact c66 h _x3 _x1 h11 _x19 h1 h10
theorem c4238 (_x20 : p false 4 6) (_x38 : p true 3 5) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p true 4 5 := fun t => c4234 h t _x38 _x5 _x4 _x3 _x2 _x1
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h0)
  have h2 : ¬ p false 1 2 := fun t => c4228 h t _x38 _x5 _x4 _x3 _x2 _x1
  have h3 : ¬ p true 2 6 := fun t => c4218 h t _x38 _x5 _x4 _x3 _x2 _x1
  have h4 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h3)
  have h5 : p false 2 5 := Classical.byContradiction (fun t => c4176 h t _x38 _x5 _x4 _x3 _x2 _x1)
  have h6 : ¬ p false 1 4 := fun t => c402 h _x5 _x1 t _x20 h4 h5
  have h7 : ¬ p false 3 4 := fun t => c688 h _x5 _x3 t _x20 h4 h5
  have h8 : ¬ p false 3 5 := fun t => c692 h _x4 _x3 t h5 h4 _x20
  have h9 : ¬ p false 1 5 := fun t => c408 h _x4 _x1 t h5 h4 _x20
  have h10 : ¬ p false 2 3 := fun t => c678 h _x5 _x3 t h4 _x20 h1
  exact c3856 h h1 h8 h9 h7 h10 h6 _x20 h5 h2 _x3 _x2 _x1
theorem c4239 (_x38 : p true 3 5) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 5 6 := Classical.byContradiction (fun t => c4079 h t _x5 _x4 _x3 _x2 _x1)
  have h1 : ¬ p false 0 6 := fun t => c3956 h t _x5 _x1 _x2 _x4 _x3
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c6 h h1 t)
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c4176 h t _x38 _x5 _x4 _x3 _x2 _x1)
  have h4 : ¬ p true 2 6 := fun t => c4218 h t _x38 _x5 _x4 _x3 _x2 _x1
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h4)
  have h6 : ¬ p false 1 2 := fun t => c4228 h t _x38 _x5 _x4 _x3 _x2 _x1
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c7 h h6 t)
  have h8 : ¬ p true 4 5 := fun t => c4234 h t _x38 _x5 _x4 _x3 _x2 _x1
  have h9 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h8)
  have h10 : ¬ p false 3 6 := fun t => c700 h _x4 _x3 t h5 h3 h9
  have h11 : ¬ p false 1 6 := fun t => c420 h _x4 _x1 t h5 h3 h9
  have h12 : p true 3 6 := Classical.byContradiction (fun t => c18 h h10 t)
  have h13 : p true 1 6 := Classical.byContradiction (fun t => c11 h h11 t)
  have h14 : ¬ p true 2 4 := fun t => c4235 h t h13 h9 h7 h5 h3 _x38 h0 _x5 _x3 _x2 _x1
  have h15 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h14)
  have h16 : ¬ p false 1 3 := fun t => c4030 h t h9 h11 h10 h3 h6 h15 _x4 _x3 _x2 _x1
  have h17 : p true 1 3 := Classical.byContradiction (fun t => c8 h h16 t)
  have h18 : ¬ p true 0 2 := fun t => c311 h h2 t h7 h17 _x38 h0
  have h19 : ¬ p false 4 6 := fun t => c4238 h t _x38 _x5 _x4 _x3 _x2 _x1
  have h20 : p true 4 6 := Classical.byContradiction (fun t => c20 h h19 t)
  have h21 : ¬ p true 3 4 := fun t => c4237 h h19 t h16 h14 h12 h11 h9 h7 h4 h3 _x38 h0 h1 _x5 _x3 _x1
  have h22 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h21)
  have h23 : ¬ p false 1 5 := fun t => c60 h _x3 _x1 t h3 h15 h22
  have h24 : p true 1 5 := Classical.byContradiction (fun t => c10 h h23 t)
  have h25 : p false 1 4 := Classical.byContradiction (fun t => c4217 h h23 h16 _x2 h22 t h9 h15 h6 h3 _x38 h0 h1 _x5 _x4 _x3)
  have h26 : ¬ p false 2 3 := fun t => c54 h _x3 _x1 h25 h9 h3 t
  have h27 : p true 2 3 := Classical.byContradiction (fun t => c12 h h26 t)
  have h28 : ¬ p true 0 5 := fun t => c381 h h2 t _x38 h27 h7 h13
  have h29 : ¬ p true 0 1 := fun t => c263 h h2 t h7 h27 _x38 h0
  have h30 : ¬ p true 1 4 := fun t => c749 h t h7 h27 _x38 h0 h20
  have h31 : ¬ p true 0 3 := fun t => c355 h h2 t h27 h7 h24 h0
  exact c1061 h h29 h18 h31 h28 h30 h14 h21 h8
theorem c4240 (_x9 : p false 1 4) (_x41 : p true 4 6) (_x7 : p false 1 2) (_x37 : p true 3 4) (_x40 : p true 4 5) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x17 : p false 3 5) (_x42 : p true 5 6) (_x27 : p true 0 6) (_x5 : p false 0 5) (_x4 : p false 0 4) : False := by
  have h0 : ¬ p true 0 3 := fun t => c683 h _x27 t _x37 _x34 _x35 _x42
  have h1 : ¬ p false 2 3 := fun t => c130 h _x5 _x4 _x9 _x7 t _x17
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c12 h h1 t)
  have h3 : ¬ p true 0 5 := fun t => c741 h _x27 t _x40 _x37 h2 _x36
  have h4 : ¬ p true 0 2 := fun t => c623 h _x27 t h2 _x37 _x40 _x42
  have h5 : ¬ p true 3 6 := fun t => c3012 h t _x37 h2 _x35 _x42 _x34 _x36 _x41 _x40
  have h6 : ¬ p true 0 4 := fun t => c715 h _x27 t _x37 h2 _x35 _x42
  have h7 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h5)
  have h8 : ¬ p false 1 6 := fun t => c592 h _x5 _x4 _x9 t h7 _x17
  have h9 : p true 1 6 := Classical.byContradiction (fun t => c11 h h8 t)
  have h10 : ¬ p true 1 3 := fun t => c807 h h9 t _x37 _x40 _x35 _x36
  have h11 : ¬ p true 1 4 := fun t => c835 h h9 t _x37 h2 _x35 _x42
  have h12 : ¬ p true 1 5 := fun t => c861 h h9 t _x40 _x37 h2 _x36
  have h13 : ¬ p true 1 2 := fun t => c743 h h9 t h2 _x37 _x40 _x42
  exact c911 h h4 h0 h6 h3 h13 h10 h11 h12
theorem c4241 (_x11 : p false 1 6) (_x15 : ¬ p false 2 6) (_x9 : ¬ p false 1 4) (_x7 : p false 1 2) (_x37 : p true 3 4) (_x40 : p true 4 5) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x17 : p false 3 5) (_x6 : ¬ p false 0 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h1 : ¬ p false 3 6 := fun t => c318 h _x5 _x2 _x7 _x11 t _x17
  have h2 : ¬ p false 5 6 := fun t => c320 h _x3 _x2 _x7 _x11 t _x17
  have h3 : p true 3 6 := Classical.byContradiction (fun t => c18 h h1 t)
  have h4 : ¬ p true 1 3 := fun t => c821 h h0 t h3 _x36 _x35 _x40
  have h5 : ¬ p true 1 5 := fun t => c841 h t h0 _x37 h3 _x36 _x35
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h4)
  have h7 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h5)
  have h8 : ¬ p false 4 5 := fun t => c72 h _x4 _x2 _x7 h6 _x17 t
  have h9 : ¬ p false 2 4 := fun t => c134 h _x5 _x4 t _x7 h6 _x17
  have h10 : ¬ p false 3 4 := fun t => c78 h _x4 _x2 _x7 h7 _x17 t
  exact c1813 h _x9 h9 h10 h8 _x6 _x15 h1 h2
theorem c4242 (_x15 : ¬ p false 2 6) (_x41 : p true 4 6) (_x7 : p false 1 2) (_x37 : p true 3 4) (_x40 : p true 4 5) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 0 6 := fun t => c3956 h t _x5 _x1 _x2 _x4 _x3
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c6 h h0 t)
  have h2 : p true 5 6 := Classical.byContradiction (fun t => c4079 h t _x5 _x4 _x3 _x2 _x1)
  have h3 : ¬ p true 3 5 := fun t => c4239 h t _x5 _x4 _x3 _x2 _x1
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h3)
  have h5 : ¬ p false 1 4 := fun t => c4240 h t _x41 _x7 _x37 _x40 _x34 _x36 _x35 h4 h2 h1 _x5 _x4
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c9 h h5 t)
  have h7 : ¬ p false 1 6 := fun t => c4241 h t _x15 h5 _x7 _x37 _x40 _x36 _x35 h4 h0 _x5 _x4 _x3 _x2
  have h8 : p true 1 6 := Classical.byContradiction (fun t => c11 h h7 t)
  have h9 : ¬ p true 1 3 := fun t => c807 h h8 t _x37 _x40 _x35 _x36
  have h10 : ¬ p true 2 3 := fun t => c835 h h8 h6 _x37 t _x35 h2
  have h11 : ¬ p true 1 5 := fun t => c3076 h t h3 h6 h8 _x36 _x40 h2 _x34 _x41 _x35
  have h12 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h9)
  have h13 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h10)
  have h14 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h11)
  have h15 : ¬ p false 4 5 := fun t => c72 h _x4 _x2 _x7 h12 h4 t
  have h16 : ¬ p false 2 4 := fun t => c134 h _x5 _x4 t _x7 h12 h4
  have h17 : ¬ p false 3 4 := fun t => c140 h _x5 _x4 t h13 _x7 h14
  have h18 : p false 3 6 := Classical.byContradiction (fun t => c1816 h h5 h16 h17 h15 h0 h7 _x15 t)
  have h19 : p false 5 6 := Classical.byContradiction (fun t => c1815 h h5 h16 h17 h15 h0 h7 _x15 t)
  exact c264 h _x5 _x1 _x7 h13 h18 h19
theorem c4243 (_x20 : ¬ p false 4 6) (_x7 : p false 1 2) (_x37 : p true 3 4) (_x40 : p true 4 5) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x14 : ¬ p false 2 5) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : ¬ p true 3 5 := fun t => c4239 h t _x5 _x4 _x3 _x2 _x1
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h1)
  have h3 : p true 5 6 := Classical.byContradiction (fun t => c4079 h t _x5 _x4 _x3 _x2 _x1)
  have h4 : ¬ p false 0 6 := fun t => c3956 h t _x5 _x1 _x2 _x4 _x3
  have h5 : p true 0 6 := Classical.byContradiction (fun t => c6 h h4 t)
  have h6 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h7 : ¬ p false 1 4 := fun t => c4240 h t h6 _x7 _x37 _x40 _x34 _x36 h0 h2 h3 h5 _x5 _x4
  have h8 : p true 1 4 := Classical.byContradiction (fun t => c9 h h7 t)
  have h9 : p false 2 6 := Classical.byContradiction (fun t => c4242 h t h6 _x7 _x37 _x40 _x34 _x36 h0 _x5 _x4 _x3 _x2 _x1)
  have h10 : ¬ p false 3 6 := fun t => c270 h _x5 _x1 _x7 h9 t h2
  have h11 : p true 3 6 := Classical.byContradiction (fun t => c18 h h10 t)
  have h12 : ¬ p true 1 3 := fun t => c821 h h8 t h11 _x36 h0 _x40
  have h13 : ¬ p true 2 3 := fun t => c3012 h h11 _x37 t h0 h3 _x34 _x36 h6 _x40
  have h14 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h12)
  have h15 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h13)
  have h16 : ¬ p false 1 6 := fun t => c338 h _x5 _x2 h9 t h14 h2
  exact c3969 h _x14 _x20 h10 h15 _x36 h16 h2 _x40 _x7 _x34 h11 h6 _x5 _x4 _x3 _x2 _x1
theorem c4244 (_x11 : p false 1 6) (_x12 : ¬ p false 2 3) (_x18 : ¬ p false 3 6) (_x19 : ¬ p false 4 5) (_x16 : ¬ p false 3 4) (_x21 : ¬ p false 5 6) (_x20 : p false 4 6) (_x14 : ¬ p false 2 5) (_x17 : p false 3 5) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) : False := by
  have h0 : ¬ p false 1 3 := fun t => c606 h _x5 _x4 _x20 _x11 t _x17
  have h1 : ¬ p false 1 5 := fun t => c572 h _x4 _x3 _x17 t _x11 _x20
  exact c1662 h h0 _x12 _x16 _x18 h1 _x14 _x19 _x21
theorem c4245 (_x9 : p false 1 4) (_x7 : p false 1 2) (_x37 : p true 3 4) (_x40 : p true 4 5) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x14 : ¬ p false 2 5) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p true 3 5 := fun t => c4239 h t _x5 _x4 _x3 _x2 _x1
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h0)
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c4243 h t _x7 _x37 _x40 _x34 _x36 _x14 _x5 _x4 _x3 _x2 _x1)
  have h3 : ¬ p false 5 6 := fun t => c4070 h _x7 h1 _x14 h2 t _x4 _x3 _x2 _x1
  have h4 : ¬ p false 0 6 := fun t => c3956 h t _x5 _x1 _x2 _x4 _x3
  have h5 : p true 0 6 := Classical.byContradiction (fun t => c6 h h4 t)
  have h6 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h7 : p true 5 6 := Classical.byContradiction (fun t => c4079 h t _x5 _x4 _x3 _x2 _x1)
  have h8 : ¬ p true 0 3 := fun t => c683 h h5 t _x37 _x34 h6 h7
  have h9 : ¬ p false 3 4 := fun t => c74 h _x5 _x2 _x7 _x9 t h1
  have h10 : ¬ p false 4 5 := fun t => c76 h _x3 _x2 _x7 _x9 t h1
  have h11 : ¬ p false 3 6 := fun t => c522 h _x5 _x1 _x9 h2 t h1
  have h12 : ¬ p false 2 3 := fun t => c130 h _x5 _x4 _x9 _x7 t h1
  have h13 : p true 3 6 := Classical.byContradiction (fun t => c18 h h11 t)
  have h14 : p true 2 3 := Classical.byContradiction (fun t => c12 h h12 t)
  have h15 : ¬ p true 0 2 := fun t => c651 h h5 t h6 _x40 _x37 h13
  have h16 : ¬ p true 0 5 := fun t => c733 h h5 t h6 _x34 _x37 h13
  have h17 : ¬ p true 0 4 := fun t => c723 h h5 t _x40 h6 h14 h13
  have h18 : ¬ p false 1 6 := fun t => c4244 h t h12 h11 h10 h9 h3 h2 _x14 h1 _x5 _x4 _x3
  have h19 : p true 1 6 := Classical.byContradiction (fun t => c11 h h18 t)
  have h20 : ¬ p true 1 3 := fun t => c807 h h19 t _x37 _x40 h6 _x36
  have h21 : ¬ p true 1 4 := fun t => c835 h h19 t _x37 h14 h6 h7
  exact c2961 h h21 h17 h20 h16 h8 h15 _x34 h7 _x36 _x40 h13 _x37 h6 h14
theorem c4246 (_x11 : p false 1 6) (_x20 : p false 4 6) (_x7 : p false 1 2) (_x14 : ¬ p false 2 5) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p true 3 5 := fun t => c4239 h t _x5 _x4 _x3 _x2 _x1
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h0)
  have h2 : ¬ p false 5 6 := fun t => c4070 h _x7 h1 _x14 _x20 t _x4 _x3 _x2 _x1
  have h3 : ¬ p false 3 4 := fun t => c200 h _x3 _x2 _x7 _x11 _x20 t
  have h4 : ¬ p false 3 6 := fun t => c318 h _x5 _x2 _x7 _x11 t h1
  have h5 : ¬ p false 4 5 := fun t => c544 h _x3 _x1 _x11 _x20 t h1
  have h6 : ¬ p false 2 3 := fun t => c236 h _x4 _x3 t _x7 _x11 _x20
  exact c4244 h _x11 h6 h4 h5 h3 h2 _x20 _x14 h1 _x5 _x4 _x3
theorem c4247 (_x7 : p false 1 2) (_x37 : p true 3 4) (_x40 : p true 4 5) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x14 : ¬ p false 2 5) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : ¬ p true 3 5 := fun t => c4239 h t _x5 _x4 _x3 _x2 _x1
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h1)
  have h3 : ¬ p false 0 6 := fun t => c3956 h t _x5 _x1 _x2 _x4 _x3
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c4243 h t _x7 _x37 _x40 _x34 _x36 _x14 _x5 _x4 _x3 _x2 _x1)
  have h5 : ¬ p false 1 4 := fun t => c4245 h t _x7 _x37 _x40 _x34 _x36 _x14 _x5 _x4 _x3 _x2 _x1
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c9 h h5 t)
  have h7 : ¬ p false 1 6 := fun t => c4246 h t h4 _x7 _x14 _x5 _x4 _x3 _x2 _x1
  have h8 : p true 1 6 := Classical.byContradiction (fun t => c11 h h7 t)
  have h9 : ¬ p true 1 3 := fun t => c807 h h8 t _x37 _x40 h0 _x36
  have h10 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h9)
  have h11 : ¬ p false 2 6 := fun t => c228 h _x4 _x3 h10 _x7 t h4
  have h12 : ¬ p false 3 6 := fun t => c192 h _x4 _x2 _x7 h10 t h4
  have h13 : ¬ p false 4 5 := fun t => c72 h _x4 _x2 _x7 h10 h2 t
  have h14 : ¬ p false 2 4 := fun t => c134 h _x5 _x4 t _x7 h10 h2
  have h15 : p true 3 6 := Classical.byContradiction (fun t => c18 h h12 t)
  have h16 : p false 3 4 := Classical.byContradiction (fun t => c1816 h h5 h14 t h13 h3 h7 h11 h12)
  have h17 : ¬ p true 1 5 := fun t => c841 h t h6 _x37 h15 _x36 h0
  have h18 : ¬ p false 1 5 := fun t => c78 h _x4 _x2 _x7 t h2 h16
  exact c10 h h18 h17
theorem c4248 (_x9 : p false 1 4) (_x11 : p false 1 6) (_x20 : ¬ p false 4 6) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) (_x37 : p true 3 4) (_x40 : p true 4 5) (_x36 : p true 2 6) (_x14 : ¬ p false 2 5) (_x17 : p false 3 5) (_x6 : ¬ p false 0 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : ¬ p false 2 4 := fun t => c90 h _x5 _x2 t _x9 _x8 _x17
  have h2 : ¬ p false 5 6 := fun t => c576 h _x4 _x3 _x17 t _x11 _x9
  have h3 : ¬ p false 3 6 := fun t => c592 h _x5 _x4 _x9 _x11 t _x17
  have h4 : p false 2 3 := Classical.byContradiction (fun t => c1563 h _x7 t h1 _x14 _x6 h3 _x20 h2)
  have h5 : p true 3 6 := Classical.byContradiction (fun t => c18 h h3 t)
  have h6 : ¬ p false 1 5 := fun t => c88 h _x4 _x2 h4 _x17 t _x9
  have h7 : ¬ p true 1 5 := fun t => c779 h t h0 _x36 h5 _x37 _x40
  exact c10 h h6 h7
theorem c4249 (_x11 : p false 1 6) (_x20 : ¬ p false 4 6) (_x22 : ¬ p true 0 1) (_x7 : ¬ p false 1 2) (_x37 : p true 3 4) (_x40 : p true 4 5) (_x36 : p true 2 6) (_x14 : ¬ p false 2 5) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h1 : p true 5 6 := Classical.byContradiction (fun t => c4079 h t _x5 _x4 _x3 _x2 _x1)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : ¬ p true 1 3 := fun t => c789 h t h2 _x36 h1 _x40 _x37
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h3)
  have h5 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h6 : ¬ p true 3 5 := fun t => c4239 h t _x5 _x4 _x3 _x2 _x1
  have h7 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h6)
  have h8 : ¬ p false 0 6 := fun t => c3956 h t _x5 _x1 _x2 _x4 _x3
  have h9 : p true 0 6 := Classical.byContradiction (fun t => c6 h h8 t)
  have h10 : ¬ p false 2 6 := fun t => c3688 h _x11 h4 h0 h1 t h2 _x5 _x4 _x3 _x2
  have h11 : ¬ p false 1 4 := fun t => c4248 h t _x11 _x20 h4 _x7 _x37 _x40 _x36 _x14 h7 h8 _x5 _x4 _x3 _x2
  have h12 : p true 1 4 := Classical.byContradiction (fun t => c9 h h11 t)
  have h13 : ¬ p true 0 2 := fun t => c431 h h9 t h2 h12 _x40 h1
  have h14 : ¬ p true 3 6 := fun t => c775 h h12 h2 h5 h1 t _x37
  have h15 : ¬ p true 0 4 := fun t => c467 h h9 t h12 h2 h5 h1
  have h16 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h14)
  have h17 : p true 2 3 := Classical.byContradiction (fun t => c3695 h h15 h13 _x22 h12 h14 t h6 h3 h0 h5 h2)
  have h18 : ¬ p false 4 5 := fun t => c540 h _x4 _x1 _x11 h16 h7 t
  have h19 : ¬ p true 1 5 := fun t => c837 h t h12 _x37 h17 _x36 h1
  have h20 : ¬ p false 1 5 := fun t => c3304 h t h16 h11 _x14 _x20 h18 h10 _x11 _x7 _x5 _x4 _x2
  exact c10 h h20 h19
theorem c4250 (_x20 : ¬ p false 4 6) (_x37 : p true 3 4) (_x40 : p true 4 5) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x14 : ¬ p false 2 5) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 5 6 := Classical.byContradiction (fun t => c4079 h t _x5 _x4 _x3 _x2 _x1)
  have h1 : ¬ p false 0 6 := fun t => c3956 h t _x5 _x1 _x2 _x4 _x3
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c6 h h1 t)
  have h3 : ¬ p false 1 2 := fun t => c4247 h t _x37 _x40 _x34 _x36 _x14 _x5 _x4 _x3 _x2 _x1
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h h3 t)
  have h5 : ¬ p true 0 1 := fun t => c383 h h2 t h4 _x34 _x40 h0
  have h6 : ¬ p true 1 3 := fun t => c789 h t h4 _x36 h0 _x40 _x37
  have h7 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h8 : ¬ p true 3 5 := fun t => c4239 h t _x5 _x4 _x3 _x2 _x1
  have h9 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h8)
  have h10 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h11 : ¬ p false 1 6 := fun t => c4249 h t _x20 h5 h3 _x37 _x40 _x36 _x14 _x5 _x4 _x3 _x2 _x1
  have h12 : p true 1 6 := Classical.byContradiction (fun t => c11 h h11 t)
  have h13 : ¬ p true 2 3 := fun t => c743 h h12 h4 t _x37 _x40 h0
  have h14 : ¬ p true 3 6 := fun t => c771 h h12 h4 h7 _x40 _x37 t
  have h15 : ¬ p true 1 5 := fun t => c3420 h t h10 h14 h13 _x40 h6 h8 h0 h12 _x34 _x36 h7 h4
  have h16 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h13)
  have h17 : ¬ p true 1 4 := fun t => c3423 h t h10 h4 h7 h14 h13 _x40 h6 h8 h0 h12 _x34 _x36
  have h18 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h15)
  have h19 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h17)
  exact c88 h _x4 _x2 h16 h9 h18 h19
theorem c4251 (_x37 : p true 3 4) (_x40 : p true 4 5) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x14 : ¬ p false 2 5) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : ¬ p true 3 5 := fun t => c4239 h t _x5 _x4 _x3 _x2 _x1
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h1)
  have h3 : p true 5 6 := Classical.byContradiction (fun t => c4079 h t _x5 _x4 _x3 _x2 _x1)
  have h4 : ¬ p false 0 6 := fun t => c3956 h t _x5 _x1 _x2 _x4 _x3
  have h5 : p true 0 6 := Classical.byContradiction (fun t => c6 h h4 t)
  have h6 : ¬ p false 1 2 := fun t => c4247 h t _x37 _x40 _x34 _x36 _x14 _x5 _x4 _x3 _x2 _x1
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c7 h h6 t)
  have h8 : ¬ p true 1 3 := fun t => c789 h t h7 _x36 h3 _x40 _x37
  have h9 : ¬ p true 0 1 := fun t => c383 h h5 t h7 _x34 _x40 h3
  have h10 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h8)
  have h11 : p false 4 6 := Classical.byContradiction (fun t => c4250 h t _x37 _x40 _x34 _x36 _x14 _x5 _x4 _x3 _x2 _x1)
  have h12 : ¬ p false 1 6 := fun t => c606 h _x5 _x4 h11 t h10 h2
  have h13 : p true 1 6 := Classical.byContradiction (fun t => c11 h h12 t)
  have h14 : ¬ p true 0 5 := fun t => c501 h h5 t _x40 _x34 h7 h13
  have h15 : ¬ p true 2 3 := fun t => c743 h h13 h7 t _x37 _x40 h3
  have h16 : ¬ p true 3 6 := fun t => c771 h h13 h7 h0 _x40 _x37 t
  have h17 : ¬ p true 0 4 := fun t => c485 h h5 t _x40 h0 h7 h13
  have h18 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h16)
  have h19 : p true 0 2 := Classical.byContradiction (fun t => c1009 h h9 t h17 h14 h8 h15 h1 h16)
  have h20 : ¬ p false 1 5 := fun t => c608 h _x5 _x4 h11 h18 h10 t
  have h21 : ¬ p true 1 5 := fun t => c447 h h5 h19 _x34 _x40 t h13
  exact c10 h h20 h21
theorem c4252 (_x41 : p true 4 6) (_x25 : ¬ p true 0 4) (_x26 : ¬ p true 0 5) (_x23 : ¬ p true 0 2) (_x22 : ¬ p true 0 1) (_x30 : p true 1 4) (_x31 : p true 1 5) (_x7 : p false 1 2) (_x40 : p true 4 5) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x38 : ¬ p true 3 5) (_x42 : p true 5 6) (_x5 : p false 0 5) (_x2 : p false 0 2) : False := by
  have h0 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h1 : ¬ p true 1 6 := fun t => c3076 h _x31 _x38 _x30 t _x36 _x40 _x42 _x34 _x41 _x35
  have h2 : ¬ p true 3 6 := fun t => c2529 h _x30 _x22 _x31 _x25 _x36 _x23 _x26 _x34 _x41 t _x35
  have h3 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h1)
  have h4 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h2)
  exact c318 h _x5 _x2 _x7 h3 h4 h0
theorem c4253 (_x39 : p true 3 6) (_x25 : ¬ p true 0 4) (_x26 : ¬ p true 0 5) (_x23 : ¬ p true 0 2) (_x30 : p true 1 4) (_x31 : p true 1 5) (_x37 : ¬ p true 3 4) (_x40 : p true 4 5) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x38 : ¬ p true 3 5) (_x42 : p true 5 6) : False := by
  have h0 : ¬ p true 1 3 := fun t => c821 h _x30 t _x39 _x36 _x35 _x40
  have h1 : ¬ p true 2 3 := fun t => c829 h _x31 _x30 _x34 t _x39 _x42
  exact c3051 h _x26 _x25 _x23 _x37 h1 _x31 _x38 _x34 h0 _x36 _x40
theorem c4254 (_x7 : p false 1 2) (_x37 : ¬ p true 3 4) (_x40 : p true 4 5) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h1 : ¬ p true 3 5 := fun t => c4239 h t _x5 _x4 _x3 _x2 _x1
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h1)
  have h3 : p true 5 6 := Classical.byContradiction (fun t => c4079 h t _x5 _x4 _x3 _x2 _x1)
  have h4 : ¬ p false 0 6 := fun t => c3956 h t _x5 _x1 _x2 _x4 _x3
  have h5 : p true 0 6 := Classical.byContradiction (fun t => c6 h h4 t)
  have h6 : ¬ p false 1 5 := fun t => c78 h _x4 _x2 _x7 t h2 h0
  have h7 : ¬ p false 1 4 := fun t => c74 h _x5 _x2 _x7 t h0 h2
  have h8 : p true 1 5 := Classical.byContradiction (fun t => c10 h h6 t)
  have h9 : p true 1 4 := Classical.byContradiction (fun t => c9 h h7 t)
  have h10 : ¬ p true 0 1 := fun t => c411 h h5 t h8 _x40 _x34 _x36
  have h11 : ¬ p true 0 2 := fun t => c443 h h5 t _x34 h9 h8 h3
  have h12 : ¬ p true 0 5 := fun t => c493 h h5 t h8 h9 _x34 _x36
  have h13 : ¬ p true 0 4 := fun t => c471 h h5 t h9 h8 _x35 _x36
  have h14 : ¬ p true 4 6 := fun t => c4252 h t h13 h12 h11 h10 h9 h8 _x7 _x40 _x34 _x36 _x35 h1 h3 _x5 _x2
  have h15 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h14)
  have h16 : ¬ p true 3 6 := fun t => c4253 h t h13 h12 h11 h9 h8 _x37 _x40 _x34 _x36 _x35 h1 h3
  have h17 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h16)
  have h18 : ¬ p false 1 3 := fun t => c192 h _x4 _x2 _x7 t h17 h15
  exact c3153 h _x40 h16 h17 _x36 h14 _x35 h18 _x7 _x5 _x4 _x3 _x2 _x1
theorem c4255 (_x31 : p true 1 5) (_x29 : ¬ p true 1 3) (_x39 : p true 3 6) (_x41 : p true 4 6) (_x28 : p true 1 2) (_x37 : ¬ p true 3 4) (_x40 : p true 4 5) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x38 : ¬ p true 3 5) (_x27 : p true 0 6) : False := by
  have h0 : ¬ p true 0 2 := fun t => c435 h _x27 t _x28 _x31 _x40 _x41
  have h1 : ¬ p true 0 4 := fun t => c483 h _x27 t _x40 _x31 _x28 _x36
  have h2 : ¬ p true 0 5 := fun t => c491 h _x27 t _x31 _x28 _x34 _x41
  have h3 : ¬ p true 2 3 := fun t => c751 h _x31 _x28 t _x39 _x41 _x40
  exact c3051 h h2 h1 h0 _x37 h3 _x31 _x38 _x34 _x29 _x36 _x40
theorem c4256 (_x18 : ¬ p false 3 6) (_x9 : p false 1 4) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x37 : ¬ p true 3 4) (_x40 : p true 4 5) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x14 : ¬ p false 2 5) (_x38 : ¬ p true 3 5) (_x6 : ¬ p false 0 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) : False := by
  have h0 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h5 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h6 : ¬ p true 1 3 := fun t => c773 h t h1 h2 _x40 h0 h5
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h6)
  have h8 : ¬ p false 2 4 := fun t => c90 h _x5 _x2 t _x9 h7 h3
  have h9 : ¬ p true 1 5 := fun t => c4255 h t h6 h5 h0 h1 _x37 _x40 _x34 _x36 _x38 h4
  have h10 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h9)
  have h11 : ¬ p false 2 3 := fun t => c88 h _x4 _x2 t h3 h10 _x9
  have h12 : ¬ p false 5 6 := fun t => c3976 h _x9 h3 _x20 _x14 h10 _x7 t _x6 _x4 _x3 _x2
  exact c1563 h _x7 h11 h8 _x14 _x6 _x18 _x20 h12
theorem c4257 (_x10 : p false 1 5) (_x21 : ¬ p false 5 6) (_x11 : ¬ p false 1 6) (_x9 : p false 1 4) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x16 : p false 3 4) (_x14 : ¬ p false 2 5) (_x17 : p false 3 5) (_x6 : ¬ p false 0 6) (_x4 : p false 0 4) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 2 3 := fun t => c88 h _x4 _x2 t _x17 _x10 _x9
  have h1 : ¬ p false 2 4 := fun t => c64 h _x2 _x1 _x10 _x17 _x16 t
  exact c1564 h _x7 h0 h1 _x14 _x6 _x11 _x20 _x21
theorem c4258 (_x39 : p true 3 6) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x28 : p true 1 2) (_x37 : ¬ p true 3 4) (_x40 : p true 4 5) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x38 : ¬ p true 3 5) (_x27 : p true 0 6) : False := by
  have h0 : ¬ p true 1 3 := fun t => c773 h t _x28 _x35 _x40 _x41 _x39
  exact c4255 h _x31 h0 _x39 _x41 _x28 _x37 _x40 _x34 _x36 _x38 _x27
theorem c4259 (_x9 : p false 1 4) (_x20 : ¬ p false 4 6) (_x40 : p true 4 5) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x14 : ¬ p false 2 5) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h1 : p true 5 6 := Classical.byContradiction (fun t => c4079 h t _x5 _x4 _x3 _x2 _x1)
  have h2 : ¬ p false 0 6 := fun t => c3956 h t _x5 _x1 _x2 _x4 _x3
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c6 h h2 t)
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h5 : ¬ p true 3 4 := fun t => c4251 h t _x40 _x34 _x36 _x14 _x5 _x4 _x3 _x2 _x1
  have h6 : ¬ p false 1 2 := fun t => c4254 h t h5 _x40 _x34 _x36 h4 _x5 _x4 _x3 _x2 _x1
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c7 h h6 t)
  have h8 : ¬ p true 0 1 := fun t => c383 h h3 t h7 _x34 _x40 h1
  have h9 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h5)
  have h10 : ¬ p true 3 5 := fun t => c4239 h t _x5 _x4 _x3 _x2 _x1
  have h11 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h10)
  have h12 : p false 3 6 := Classical.byContradiction (fun t => c4256 h t _x9 _x20 h6 h5 _x40 _x34 _x36 _x14 h10 h2 _x5 _x4 _x3 _x2)
  have h13 : ¬ p false 1 6 := fun t => c592 h _x5 _x4 _x9 t h12 h11
  have h14 : ¬ p false 5 6 := fun t => c516 h _x5 _x1 _x9 h9 h12 t
  have h15 : p true 1 6 := Classical.byContradiction (fun t => c11 h h13 t)
  have h16 : ¬ p true 0 5 := fun t => c501 h h3 t _x40 _x34 h7 h15
  have h17 : ¬ p true 0 4 := fun t => c485 h h3 t _x40 h4 h7 h15
  have h18 : ¬ p false 1 5 := fun t => c4257 h t h14 h13 _x9 _x20 h6 h9 _x14 h11 h2 _x4 _x2 _x1
  have h19 : p true 1 5 := Classical.byContradiction (fun t => c10 h h18 t)
  have h20 : ¬ p true 0 2 := fun t => c435 h h3 t h7 h19 _x40 h0
  have h21 : ¬ p true 3 6 := fun t => c4258 h t h19 h0 h7 h5 _x40 _x34 _x36 h4 h10 h3
  have h22 : p true 1 3 := Classical.byContradiction (fun t => c1008 h h8 h20 h17 h16 t h5 h10 h21)
  have h23 : p true 2 3 := Classical.byContradiction (fun t => c3072 h h16 h17 h20 h5 t h21 h19 h10 _x36 _x40 _x34)
  exact c791 h h15 h22 h23 _x34 _x40 h1
theorem c4260 (_x39 : p true 3 6) (_x26 : ¬ p true 0 5) (_x23 : ¬ p true 0 2) (_x30 : p true 1 4) (_x41 : p true 4 6) (_x22 : ¬ p true 0 1) (_x28 : p true 1 2) (_x37 : ¬ p true 3 4) (_x40 : p true 4 5) (_x35 : p true 2 5) (_x38 : ¬ p true 3 5) (_x42 : p true 5 6) : False := by
  have h0 : ¬ p true 1 3 := fun t => c773 h t _x28 _x35 _x40 _x41 _x39
  have h1 : ¬ p true 2 3 := fun t => c753 h _x30 _x28 t _x39 _x42 _x40
  exact c3439 h _x26 _x23 _x22 _x30 h1 h0 _x37 _x38 _x42 _x35 _x28
theorem c4261 (_x20 : ¬ p false 4 6) (_x40 : p true 4 5) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x14 : ¬ p false 2 5) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 5 6 := Classical.byContradiction (fun t => c4079 h t _x5 _x4 _x3 _x2 _x1)
  have h1 : ¬ p false 0 6 := fun t => c3956 h t _x5 _x1 _x2 _x4 _x3
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c6 h h1 t)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h4 : ¬ p true 3 4 := fun t => c4251 h t _x40 _x34 _x36 _x14 _x5 _x4 _x3 _x2 _x1
  have h5 : ¬ p false 1 2 := fun t => c4254 h t h4 _x40 _x34 _x36 h3 _x5 _x4 _x3 _x2 _x1
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h h5 t)
  have h7 : ¬ p true 0 1 := fun t => c383 h h2 t h6 _x34 _x40 h0
  have h8 : ¬ p true 3 5 := fun t => c4239 h t _x5 _x4 _x3 _x2 _x1
  have h9 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h10 : ¬ p false 1 4 := fun t => c4259 h t _x20 _x40 _x34 _x36 _x14 _x5 _x4 _x3 _x2 _x1
  have h11 : p true 1 4 := Classical.byContradiction (fun t => c9 h h10 t)
  have h12 : ¬ p true 0 2 := fun t => c431 h h2 t h6 h11 _x40 h0
  have h13 : ¬ p true 0 5 := fun t => c499 h h2 t _x40 h11 h6 _x36
  have h14 : ¬ p true 0 4 := fun t => c467 h h2 t h11 h6 h3 h0
  have h15 : ¬ p true 3 6 := fun t => c4260 h t h13 h12 h11 h9 h7 h6 h4 _x40 h3 h8 h0
  have h16 : p true 1 3 := Classical.byContradiction (fun t => c1008 h h7 h12 h14 h13 t h4 h8 h15)
  have h17 : p true 2 3 := Classical.byContradiction (fun t => c1007 h h7 h12 h14 h13 t h4 h8 h15)
  exact c801 h h11 h16 h17 _x36 h0 _x40
theorem c4262 (_x9 : p false 1 4) (_x20 : p false 4 6) (_x7 : ¬ p false 1 2) (_x37 : ¬ p true 3 4) (_x40 : p true 4 5) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x14 : ¬ p false 2 5) (_x38 : ¬ p true 3 5) (_x42 : p true 5 6) (_x6 : ¬ p false 0 6) (_x5 : p false 0 5) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h2 : ¬ p false 1 6 := fun t => c542 h _x5 _x1 t _x20 h0 h1
  have h3 : p true 1 6 := Classical.byContradiction (fun t => c11 h h2 t)
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h6 : ¬ p true 0 1 := fun t => c383 h h4 t h5 _x34 _x40 _x42
  have h7 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h8 : ¬ p false 5 6 := fun t => c524 h _x3 _x1 _x9 _x20 t h1
  have h9 : ¬ p false 3 6 := fun t => c522 h _x5 _x1 _x9 _x20 t h1
  have h10 : p true 3 6 := Classical.byContradiction (fun t => c18 h h9 t)
  have h11 : ¬ p true 1 3 := fun t => c761 h t h5 _x34 _x40 _x42 h10
  have h12 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h11)
  have h13 : ¬ p false 2 4 := fun t => c90 h _x5 _x2 t _x9 h12 h1
  have h14 : p false 2 3 := Classical.byContradiction (fun t => c1565 h _x7 t h13 _x14 _x6 h2 h9 h8)
  have h15 : ¬ p false 1 5 := fun t => c86 h _x5 _x2 h14 h0 _x9 t
  have h16 : p true 1 5 := Classical.byContradiction (fun t => c10 h h15 t)
  have h17 : ¬ p true 0 2 := fun t => c447 h h4 t _x34 _x40 h16 h3
  have h18 : ¬ p true 2 3 := fun t => c859 h h3 h16 _x40 _x34 t h10
  exact c3436 h h17 h6 h16 _x40 h18 h11 _x37 _x38 h3 _x34 _x36 h7 h5
theorem c4263 (_x39 : p true 3 6) (_x23 : ¬ p true 0 2) (_x30 : p true 1 4) (_x26 : ¬ p true 0 5) (_x22 : ¬ p true 0 1) (_x28 : p true 1 2) (_x37 : ¬ p true 3 4) (_x40 : p true 4 5) (_x34 : p true 2 4) (_x35 : p true 2 5) (_x38 : ¬ p true 3 5) (_x42 : p true 5 6) : False := by
  have h0 : ¬ p true 1 3 := fun t => c761 h t _x28 _x34 _x40 _x42 _x39
  have h1 : ¬ p true 2 3 := fun t => c753 h _x30 _x28 t _x39 _x42 _x40
  exact c3439 h _x26 _x23 _x22 _x30 h1 h0 _x37 _x38 _x42 _x35 _x28
theorem c4264 (_x40 : p true 4 5) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x14 : ¬ p false 2 5) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : ¬ p true 3 5 := fun t => c4239 h t _x5 _x4 _x3 _x2 _x1
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h1)
  have h3 : p true 5 6 := Classical.byContradiction (fun t => c4079 h t _x5 _x4 _x3 _x2 _x1)
  have h4 : ¬ p false 0 6 := fun t => c3956 h t _x5 _x1 _x2 _x4 _x3
  have h5 : p true 0 6 := Classical.byContradiction (fun t => c6 h h4 t)
  have h6 : ¬ p true 3 4 := fun t => c4251 h t _x40 _x34 _x36 _x14 _x5 _x4 _x3 _x2 _x1
  have h7 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h6)
  have h8 : ¬ p false 1 2 := fun t => c4254 h t h6 _x40 _x34 _x36 h0 _x5 _x4 _x3 _x2 _x1
  have h9 : p true 1 2 := Classical.byContradiction (fun t => c7 h h8 t)
  have h10 : ¬ p true 0 1 := fun t => c383 h h5 t h9 _x34 _x40 h3
  have h11 : p false 4 6 := Classical.byContradiction (fun t => c4261 h t _x40 _x34 _x36 _x14 _x5 _x4 _x3 _x2 _x1)
  have h12 : ¬ p false 1 6 := fun t => c542 h _x5 _x1 t h11 h7 h2
  have h13 : p true 1 6 := Classical.byContradiction (fun t => c11 h h12 t)
  have h14 : ¬ p true 0 5 := fun t => c501 h h5 t _x40 _x34 h9 h13
  have h15 : ¬ p true 0 4 := fun t => c485 h h5 t _x40 h0 h9 h13
  have h16 : ¬ p false 1 4 := fun t => c4262 h t h11 h8 h6 _x40 _x34 _x36 _x14 h1 h3 h4 _x5 _x3 _x2 _x1
  have h17 : p true 1 4 := Classical.byContradiction (fun t => c9 h h16 t)
  have h18 : ¬ p true 0 2 := fun t => c431 h h5 t h9 h17 _x40 h3
  have h19 : ¬ p true 3 6 := fun t => c4263 h t h18 h17 h14 h10 h9 h6 _x40 _x34 h0 h1 h3
  have h20 : p true 1 3 := Classical.byContradiction (fun t => c1008 h h10 h18 h15 h14 t h6 h1 h19)
  have h21 : p true 2 3 := Classical.byContradiction (fun t => c1007 h h10 h18 h15 h14 t h6 h1 h19)
  exact c791 h h13 h20 h21 _x34 _x40 h3
theorem c4265 (_x7 : p false 1 2) (_x41 : p true 4 6) (_x19 : p false 4 5) (_x35 : p true 2 5) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p true 3 5 := fun t => c4239 h t _x5 _x4 _x3 _x2 _x1
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h0)
  have h2 : p true 5 6 := Classical.byContradiction (fun t => c4079 h t _x5 _x4 _x3 _x2 _x1)
  have h3 : ¬ p false 1 3 := fun t => c72 h _x4 _x2 _x7 t h1 _x19
  have h4 : ¬ p false 2 3 := fun t => c24 h _x4 _x1 _x7 t h1 _x19
  have h5 : ¬ p false 1 4 := fun t => c76 h _x3 _x2 _x7 t _x19 h1
  have h6 : p true 1 3 := Classical.byContradiction (fun t => c8 h h3 t)
  have h7 : p true 2 3 := Classical.byContradiction (fun t => c12 h h4 t)
  have h8 : p true 1 4 := Classical.byContradiction (fun t => c9 h h5 t)
  exact c797 h h8 h6 h7 _x35 h2 _x41
theorem c4266 (_x9 : p false 1 4) (_x20 : ¬ p false 4 6) (_x37 : p true 3 4) (_x19 : p false 4 5) (_x14 : ¬ p false 2 5) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p true 3 5 := fun t => c4239 h t _x5 _x4 _x3 _x2 _x1
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h0)
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h4 : p true 5 6 := Classical.byContradiction (fun t => c4079 h t _x5 _x4 _x3 _x2 _x1)
  have h5 : ¬ p false 1 2 := fun t => c4265 h t h2 _x19 h3 _x5 _x4 _x3 _x2 _x1
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h h5 t)
  have h7 : ¬ p true 1 3 := fun t => c777 h t h6 h3 h4 h2 _x37
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h7)
  have h9 : ¬ p false 2 4 := fun t => c44 h _x2 _x1 h8 h1 _x19 t
  have h10 : ¬ p false 0 6 := fun t => c3956 h t _x5 _x1 _x2 _x4 _x3
  have h11 : ¬ p false 2 3 := fun t => c56 h _x2 _x1 _x9 _x19 h1 t
  have h12 : p true 2 3 := Classical.byContradiction (fun t => c12 h h11 t)
  have h13 : ¬ p true 1 5 := fun t => c745 h t h6 h12 _x37 h2 h4
  have h14 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h13)
  have h15 : ¬ p false 5 6 := fun t => c3976 h _x9 h1 _x20 _x14 h14 h5 t h10 _x4 _x3 _x2
  have h16 : p false 3 6 := Classical.byContradiction (fun t => c1563 h h5 h11 h9 _x14 h10 t _x20 h15)
  have h17 : p false 1 6 := Classical.byContradiction (fun t => c1564 h h5 h11 h9 _x14 h10 t _x20 h15)
  exact c592 h _x5 _x4 _x9 h17 h16 h1
theorem c4267 (_x20 : ¬ p false 4 6) (_x37 : p true 3 4) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x14 : ¬ p false 2 5) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p true 4 5 := fun t => c4264 h t _x34 _x36 _x14 _x5 _x4 _x3 _x2 _x1
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h0)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : ¬ p true 3 5 := fun t => c4239 h t _x5 _x4 _x3 _x2 _x1
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h3)
  have h5 : p true 5 6 := Classical.byContradiction (fun t => c4079 h t _x5 _x4 _x3 _x2 _x1)
  have h6 : ¬ p false 0 6 := fun t => c3956 h t _x5 _x1 _x2 _x4 _x3
  have h7 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h8 : ¬ p false 1 2 := fun t => c4265 h t h7 h1 h2 _x5 _x4 _x3 _x2 _x1
  have h9 : p true 1 2 := Classical.byContradiction (fun t => c7 h h8 t)
  have h10 : ¬ p true 1 3 := fun t => c777 h t h9 h2 h5 h7 _x37
  have h11 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h10)
  have h12 : ¬ p false 2 4 := fun t => c44 h _x2 _x1 h11 h4 h1 t
  have h13 : ¬ p false 1 4 := fun t => c4266 h t _x20 _x37 h1 _x14 _x5 _x4 _x3 _x2 _x1
  have h14 : p true 1 4 := Classical.byContradiction (fun t => c9 h h13 t)
  have h15 : ¬ p true 3 6 := fun t => c775 h h14 h9 h2 h5 t _x37
  have h16 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h15)
  have h17 : ¬ p false 1 6 := fun t => c540 h _x4 _x1 t h16 h4 h1
  have h18 : ¬ p false 5 6 := fun t => c512 h _x4 _x1 h11 h16 t h1
  have h19 : p true 1 6 := Classical.byContradiction (fun t => c11 h h17 t)
  have h20 : p false 2 3 := Classical.byContradiction (fun t => c1564 h h8 t h12 _x14 h6 h17 _x20 h18)
  have h21 : ¬ p true 2 3 := fun t => c835 h h19 h14 _x37 t h2 h5
  have h22 : ¬ p false 1 5 := fun t => c84 h _x4 _x2 h20 h11 t h1
  have h23 : ¬ p true 1 5 := fun t => c3431 h t h15 h9 h21 h14 h7 h10 h3 h5 h19 _x34 _x36 h2
  exact c10 h h22 h23
theorem c4268 (_x37 : p true 3 4) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x14 : ¬ p false 2 5) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p true 4 5 := fun t => c4264 h t _x34 _x36 _x14 _x5 _x4 _x3 _x2 _x1
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h0)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : ¬ p true 3 5 := fun t => c4239 h t _x5 _x4 _x3 _x2 _x1
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h3)
  have h5 : p true 5 6 := Classical.byContradiction (fun t => c4079 h t _x5 _x4 _x3 _x2 _x1)
  have h6 : ¬ p false 0 6 := fun t => c3956 h t _x5 _x1 _x2 _x4 _x3
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c4267 h t _x37 _x34 _x36 _x14 _x5 _x4 _x3 _x2 _x1)
  have h8 : ¬ p false 1 6 := fun t => c544 h _x3 _x1 t h7 h1 h4
  have h9 : p true 1 6 := Classical.byContradiction (fun t => c11 h h8 t)
  have h10 : ¬ p true 1 3 := fun t => c803 h h9 t _x37 _x34 h2 h5
  have h11 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h10)
  have h12 : ¬ p false 1 2 := fun t => c72 h _x4 _x2 t h11 h4 h1
  have h13 : ¬ p false 3 6 := fun t => c510 h _x5 _x1 h11 t h7 h1
  have h14 : ¬ p false 5 6 := fun t => c508 h _x4 _x1 h11 h4 t h7
  have h15 : ¬ p false 2 4 := fun t => c44 h _x2 _x1 h11 h4 h1 t
  have h16 : p true 1 2 := Classical.byContradiction (fun t => c7 h h12 t)
  have h17 : p true 3 6 := Classical.byContradiction (fun t => c18 h h13 t)
  have h18 : p false 2 3 := Classical.byContradiction (fun t => c1565 h h12 t h15 _x14 h6 h8 h13 h14)
  have h19 : ¬ p true 1 4 := fun t => c775 h t h16 h2 h5 h17 _x37
  have h20 : ¬ p false 1 4 := fun t => c82 h _x5 _x2 h18 h11 t h1
  exact c9 h h20 h19
theorem c4269 (_x18 : ¬ p false 3 6) (_x13 : ¬ p false 2 4) (_x8 : p false 1 3) (_x12 : ¬ p false 2 3) (_x7 : ¬ p false 1 2) (_x20 : ¬ p false 4 6) (_x19 : p false 4 5) (_x14 : ¬ p false 2 5) (_x6 : ¬ p false 0 6) (_x4 : p false 0 4) (_x3 : p false 0 3) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c1563 h _x7 _x12 _x13 _x14 _x6 _x18 _x20 t)
  have h1 : p false 1 6 := Classical.byContradiction (fun t => c1566 h _x7 _x12 _x13 _x14 _x6 t _x18 _x20)
  exact c560 h _x4 _x3 _x8 h1 h0 _x19
theorem c4270 (_x8 : p false 1 3) (_x9 : p false 1 4) (_x20 : ¬ p false 4 6) (_x16 : p false 3 4) (_x19 : p false 4 5) (_x14 : ¬ p false 2 5) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p true 3 5 := fun t => c4239 h t _x5 _x4 _x3 _x2 _x1
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h0)
  have h2 : ¬ p false 2 3 := fun t => c56 h _x2 _x1 _x9 _x19 h1 t
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h5 : ¬ p false 1 2 := fun t => c4265 h t h4 _x19 h3 _x5 _x4 _x3 _x2 _x1
  have h6 : ¬ p false 0 6 := fun t => c3956 h t _x5 _x1 _x2 _x4 _x3
  have h7 : ¬ p false 2 4 := fun t => c44 h _x2 _x1 _x8 h1 _x19 t
  have h8 : p false 3 6 := Classical.byContradiction (fun t => c4269 h t h7 _x8 h2 h5 _x20 _x19 _x14 h6 _x4 _x3)
  have h9 : ¬ p false 1 6 := fun t => c592 h _x5 _x4 _x9 t h8 h1
  have h10 : ¬ p false 5 6 := fun t => c516 h _x5 _x1 _x9 _x16 h8 t
  exact c1564 h h5 h2 h7 _x14 h6 h9 _x20 h10
theorem c4271 (_x9 : p false 1 4) (_x20 : ¬ p false 4 6) (_x16 : p false 3 4) (_x19 : p false 4 5) (_x34 : p true 2 4) (_x14 : ¬ p false 2 5) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h2 : ¬ p false 1 2 := fun t => c4265 h t h1 _x19 h0 _x5 _x4 _x3 _x2 _x1
  have h3 : ¬ p true 3 5 := fun t => c4239 h t _x5 _x4 _x3 _x2 _x1
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h3)
  have h5 : p true 5 6 := Classical.byContradiction (fun t => c4079 h t _x5 _x4 _x3 _x2 _x1)
  have h6 : ¬ p false 0 6 := fun t => c3956 h t _x5 _x1 _x2 _x4 _x3
  have h7 : ¬ p false 2 3 := fun t => c56 h _x2 _x1 _x9 _x19 h4 t
  have h8 : p true 2 3 := Classical.byContradiction (fun t => c12 h h7 t)
  have h9 : ¬ p false 1 3 := fun t => c4270 h t _x9 _x20 _x16 _x19 _x14 _x5 _x4 _x3 _x2 _x1
  have h10 : p true 1 3 := Classical.byContradiction (fun t => c8 h h9 t)
  have h11 : ¬ p true 1 5 := fun t => c793 h t h10 h8 _x34 h1 h5
  have h12 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h11)
  have h13 : ¬ p false 2 4 := fun t => c64 h _x2 _x1 h12 h4 _x16 t
  have h14 : ¬ p false 5 6 := fun t => c3976 h _x9 h4 _x20 _x14 h12 h2 t h6 _x4 _x3 _x2
  have h15 : p false 1 6 := Classical.byContradiction (fun t => c4257 h h12 h14 t _x9 _x20 h2 _x16 _x14 h4 h6 _x4 _x2 _x1)
  have h16 : p false 3 6 := Classical.byContradiction (fun t => c1563 h h2 h7 h13 _x14 h6 t _x20 h14)
  exact c592 h _x5 _x4 _x9 h15 h16 h4
theorem c4272 (_x18 : ¬ p false 3 6) (_x13 : ¬ p false 2 4) (_x29 : ¬ p true 1 3) (_x30 : p true 1 4) (_x7 : ¬ p false 1 2) (_x20 : ¬ p false 4 6) (_x37 : ¬ p true 3 4) (_x19 : p false 4 5) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x14 : ¬ p false 2 5) (_x38 : ¬ p true 3 5) (_x42 : p true 5 6) (_x6 : ¬ p false 0 6) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h4 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h5 : p false 2 3 := Classical.byContradiction (fun t => c4269 h _x18 _x13 h0 t _x7 _x20 _x19 _x14 _x6 _x4 _x3)
  have h6 : ¬ p false 1 5 := fun t => c84 h _x4 _x2 h5 h0 t _x19
  have h7 : p true 1 5 := Classical.byContradiction (fun t => c10 h h6 t)
  have h8 : ¬ p true 2 3 := fun t => c829 h h7 _x30 _x34 t h4 _x42
  exact c3444 h h7 _x30 h1 h8 _x42 _x37 h2 _x38 _x29 _x34 _x36 h3
theorem c4273 (_x29 : ¬ p true 1 3) (_x20 : ¬ p false 4 6) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x14 : ¬ p false 2 5) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : p true 5 6 := Classical.byContradiction (fun t => c4079 h t _x5 _x4 _x3 _x2 _x1)
  have h2 : ¬ p false 0 6 := fun t => c3956 h t _x5 _x1 _x2 _x4 _x3
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c6 h h2 t)
  have h4 : ¬ p true 4 5 := fun t => c4264 h t _x34 _x36 _x14 _x5 _x4 _x3 _x2 _x1
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h4)
  have h6 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h7 : ¬ p false 1 2 := fun t => c4265 h t h6 h5 h0 _x5 _x4 _x3 _x2 _x1
  have h8 : p true 1 2 := Classical.byContradiction (fun t => c7 h h7 t)
  have h9 : ¬ p true 3 4 := fun t => c4268 h t _x34 _x36 _x14 _x5 _x4 _x3 _x2 _x1
  have h10 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h9)
  have h11 : ¬ p false 1 4 := fun t => c4271 h t _x20 h10 h5 _x34 _x14 _x5 _x4 _x3 _x2 _x1
  have h12 : p true 1 4 := Classical.byContradiction (fun t => c9 h h11 t)
  have h13 : ¬ p true 0 4 := fun t => c467 h h3 t h12 h8 h0 h1
  have h14 : ¬ p true 0 5 := fun t => c495 h h3 t h0 h8 h12 h6
  have h15 : ¬ p true 0 1 := fun t => c395 h h3 t h12 _x34 h0 h1
  have h16 : ¬ p true 3 5 := fun t => c4239 h t _x5 _x4 _x3 _x2 _x1
  have h17 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h16)
  have h18 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h19 : ¬ p false 2 4 := fun t => c44 h _x2 _x1 h18 h17 h5 t
  have h20 : p false 3 6 := Classical.byContradiction (fun t => c4272 h t h19 _x29 h12 h7 _x20 h9 h5 _x34 _x36 _x14 h16 h1 h2 _x4 _x3 _x2)
  have h21 : ¬ p false 1 6 := fun t => c540 h _x4 _x1 t h20 h17 h5
  have h22 : ¬ p false 5 6 := fun t => c512 h _x4 _x1 h18 h20 t h5
  have h23 : p false 2 3 := Classical.byContradiction (fun t => c1564 h h7 t h19 _x14 h2 h21 _x20 h22)
  have h24 : ¬ p false 1 5 := fun t => c84 h _x4 _x2 h23 h18 t h5
  have h25 : p true 1 5 := Classical.byContradiction (fun t => c10 h h24 t)
  have h26 : p true 2 3 := Classical.byContradiction (fun t => c3444 h h25 h12 h8 t h1 h9 h6 h16 _x29 _x34 _x36 h0)
  have h27 : p true 3 6 := Classical.byContradiction (fun t => c3314 h h14 h13 h15 t h12 h25 h9 h6 h16 _x29 h0)
  exact c829 h h25 h12 _x34 h26 h27 h1
theorem c4274 (_x20 : ¬ p false 4 6) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x14 : ¬ p false 2 5) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p true 3 4 := fun t => c4268 h t _x34 _x36 _x14 _x5 _x4 _x3 _x2 _x1
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h0)
  have h2 : ¬ p true 4 5 := fun t => c4264 h t _x34 _x36 _x14 _x5 _x4 _x3 _x2 _x1
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h2)
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h5 : ¬ p true 3 5 := fun t => c4239 h t _x5 _x4 _x3 _x2 _x1
  have h6 : p true 5 6 := Classical.byContradiction (fun t => c4079 h t _x5 _x4 _x3 _x2 _x1)
  have h7 : ¬ p false 0 6 := fun t => c3956 h t _x5 _x1 _x2 _x4 _x3
  have h8 : p true 0 6 := Classical.byContradiction (fun t => c6 h h7 t)
  have h9 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h10 : ¬ p false 1 2 := fun t => c4265 h t h9 h3 h4 _x5 _x4 _x3 _x2 _x1
  have h11 : p true 1 2 := Classical.byContradiction (fun t => c7 h h10 t)
  have h12 : ¬ p false 1 4 := fun t => c4271 h t _x20 h1 h3 _x34 _x14 _x5 _x4 _x3 _x2 _x1
  have h13 : p true 1 4 := Classical.byContradiction (fun t => c9 h h12 t)
  have h14 : ¬ p true 0 1 := fun t => c395 h h8 t h13 _x34 h4 h6
  have h15 : p true 1 3 := Classical.byContradiction (fun t => c4273 h t _x20 _x34 _x36 _x14 _x5 _x4 _x3 _x2 _x1)
  have h16 : ¬ p true 2 3 := fun t => c797 h h13 h15 t h4 h6 h9
  have h17 : ¬ p true 3 6 := fun t => c825 h h13 h15 t h6 h4 _x34
  have h18 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h16)
  have h19 : ¬ p true 1 5 := fun t => c3352 h h14 h16 h17 t h13 h0 h9 h6 h5 _x36 h4 h11
  have h20 : ¬ p false 1 5 := fun t => c68 h _x2 _x1 t h3 h1 h18
  exact c10 h h20 h19
theorem c4275 (_x7 : p false 1 2) (_x11 : ¬ p false 1 6) (_x15 : ¬ p false 2 6) (_x16 : p false 3 4) (_x19 : p false 4 5) (_x14 : ¬ p false 2 5) (_x17 : p false 3 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 1 3 := fun t => c72 h _x4 _x2 _x7 t _x17 _x19
  have h1 : ¬ p false 2 3 := fun t => c24 h _x4 _x1 _x7 t _x17 _x19
  have h2 : ¬ p false 2 4 := fun t => c28 h _x3 _x1 _x7 t _x19 _x17
  have h3 : ¬ p false 1 4 := fun t => c76 h _x3 _x2 _x7 t _x19 _x17
  have h4 : ¬ p false 1 5 := fun t => c78 h _x4 _x2 _x7 t _x17 _x16
  exact c1162 h h0 h3 h4 _x11 h1 h2 _x14 _x15
theorem c4276 (_x29 : p true 1 3) (_x39 : p true 3 6) (_x42 : p true 5 6) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x33 : p true 2 3) (_x34 : p true 2 4) (_x32 : p true 1 6) (_x31 : p true 1 5) (_x40 : ¬ p true 4 5) : False := by
  have h0 : p true 4 6 := Classical.byContradiction (fun t => c3138 h _x34 _x33 _x32 _x40 _x42 _x31 _x39 _x36 t _x35 _x29)
  exact c823 h _x31 _x29 _x39 h0 _x34 _x35
theorem c4277 (_x9 : p false 1 4) (_x7 : ¬ p false 1 2) (_x20 : p false 4 6) (_x40 : ¬ p true 4 5) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x14 : ¬ p false 2 5) (_x17 : p false 3 5) (_x42 : p true 5 6) (_x6 : ¬ p false 0 6) (_x5 : p false 0 5) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h1 : ¬ p false 1 6 := fun t => c544 h _x3 _x1 t _x20 h0 _x17
  have h2 : p true 1 6 := Classical.byContradiction (fun t => c11 h h1 t)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h4 : ¬ p false 5 6 := fun t => c524 h _x3 _x1 _x9 _x20 t _x17
  have h5 : ¬ p false 3 6 := fun t => c522 h _x5 _x1 _x9 _x20 t _x17
  have h6 : ¬ p false 2 3 := fun t => c56 h _x2 _x1 _x9 h0 _x17 t
  have h7 : p true 3 6 := Classical.byContradiction (fun t => c18 h h5 t)
  have h8 : p true 2 3 := Classical.byContradiction (fun t => c12 h h6 t)
  have h9 : p false 2 4 := Classical.byContradiction (fun t => c1565 h _x7 h6 t _x14 _x6 h1 h5 h4)
  have h10 : ¬ p false 1 5 := fun t => c92 h _x3 _x2 h9 _x9 t _x17
  have h11 : ¬ p false 1 3 := fun t => c90 h _x5 _x2 h9 _x9 t _x17
  have h12 : p true 1 5 := Classical.byContradiction (fun t => c10 h h10 t)
  have h13 : p true 1 3 := Classical.byContradiction (fun t => c8 h h11 t)
  exact c4276 h h13 h7 _x42 _x36 h3 h8 _x34 h2 h12 _x40
theorem c4278 (_x29 : ¬ p true 1 3) (_x30 : p true 1 4) (_x7 : ¬ p false 1 2) (_x11 : ¬ p false 1 6) (_x20 : p false 4 6) (_x37 : ¬ p true 3 4) (_x19 : p false 4 5) (_x34 : p true 2 4) (_x14 : ¬ p false 2 5) (_x38 : ¬ p true 3 5) (_x42 : p true 5 6) (_x6 : ¬ p false 0 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h2 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h3 : ¬ p true 0 5 := fun t => c497 h h1 t h0 _x34 _x30 h2
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : ¬ p true 0 4 := fun t => c467 h h1 t _x30 h4 h0 _x42
  have h6 : ¬ p true 0 1 := fun t => c395 h h1 t _x30 _x34 h0 _x42
  have h7 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h8 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h9 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h10 : ¬ p false 3 6 := fun t => c510 h _x5 _x1 h9 t _x20 _x19
  have h11 : ¬ p false 5 6 := fun t => c508 h _x4 _x1 h9 h8 t _x20
  have h12 : ¬ p false 2 4 := fun t => c44 h _x2 _x1 h9 h8 _x19 t
  have h13 : p true 3 6 := Classical.byContradiction (fun t => c18 h h10 t)
  have h14 : p false 2 3 := Classical.byContradiction (fun t => c1565 h _x7 t h12 _x14 _x6 _x11 h10 h11)
  have h15 : ¬ p false 1 5 := fun t => c68 h _x2 _x1 t _x19 h7 h14
  have h16 : p true 1 5 := Classical.byContradiction (fun t => c10 h h15 t)
  have h17 : ¬ p true 0 2 := fun t => c443 h h1 t _x34 _x30 h16 _x42
  have h18 : ¬ p true 2 3 := fun t => c829 h h16 _x30 _x34 t h13 _x42
  exact c1011 h h6 h17 h5 h3 _x29 h18 _x37 _x38
theorem c4279 (_x34 : p true 2 4) (_x36 : p true 2 6) (_x14 : ¬ p false 2 5) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : ¬ p true 3 5 := fun t => c4239 h t _x5 _x4 _x3 _x2 _x1
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h1)
  have h3 : p true 5 6 := Classical.byContradiction (fun t => c4079 h t _x5 _x4 _x3 _x2 _x1)
  have h4 : ¬ p false 0 6 := fun t => c3956 h t _x5 _x1 _x2 _x4 _x3
  have h5 : ¬ p true 4 5 := fun t => c4264 h t _x34 _x36 _x14 _x5 _x4 _x3 _x2 _x1
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h5)
  have h7 : ¬ p true 3 4 := fun t => c4268 h t _x34 _x36 _x14 _x5 _x4 _x3 _x2 _x1
  have h8 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h7)
  have h9 : p false 4 6 := Classical.byContradiction (fun t => c4274 h t _x34 _x36 _x14 _x5 _x4 _x3 _x2 _x1)
  have h10 : ¬ p false 2 6 := fun t => c664 h _x3 _x2 t h9 h6 h2
  have h11 : ¬ p false 1 6 := fun t => c544 h _x3 _x1 t h9 h6 h2
  have h12 : ¬ p false 1 2 := fun t => c4275 h t h11 h10 h8 h6 _x14 h2 _x4 _x3 _x2 _x1
  have h13 : ¬ p false 1 4 := fun t => c4277 h t h12 h9 h5 _x34 _x36 _x14 h2 h3 h4 _x5 _x3 _x2 _x1
  have h14 : p true 1 4 := Classical.byContradiction (fun t => c9 h h13 t)
  have h15 : p true 1 3 := Classical.byContradiction (fun t => c4278 h t h14 h12 h11 h9 h7 h6 _x34 _x14 h1 h3 h4 _x5 _x4 _x2 _x1)
  have h16 : ¬ p true 3 6 := fun t => c825 h h14 h15 t h3 h0 _x34
  have h17 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h16)
  have h18 : ¬ p false 2 4 := fun t => c642 h _x5 _x2 t h9 h17 h2
  have h19 : ¬ p false 1 5 := fun t => c528 h _x4 _x1 t h2 h17 h9
  have h20 : ¬ p false 1 3 := fun t => c510 h _x5 _x1 t h17 h9 h6
  have h21 : ¬ p false 2 3 := fun t => c630 h _x5 _x2 t h17 h9 h6
  exact c1162 h h20 h13 h19 h11 h21 h18 _x14 h10
theorem c4280 (_x7 : p false 1 2) (_x41 : p true 4 6) (_x13 : p false 2 4) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x17 : p false 3 5) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 3 4 := fun t => c26 h _x5 _x1 _x7 _x13 t _x17
  have h1 : ¬ p false 1 3 := fun t => c134 h _x5 _x4 _x13 _x7 t _x17
  have h2 : ¬ p false 1 5 := fun t => c126 h _x4 _x3 _x17 t _x7 _x13
  have h3 : p true 3 4 := Classical.byContradiction (fun t => c16 h h0 t)
  have h4 : p true 1 3 := Classical.byContradiction (fun t => c8 h h1 t)
  have h5 : p true 1 5 := Classical.byContradiction (fun t => c10 h h2 t)
  exact c809 h h5 h4 h3 _x41 _x36 _x35
theorem c4281 (_x37 : p true 3 4) (_x20 : ¬ p false 4 6) (_x36 : p true 2 6) (_x14 : ¬ p false 2 5) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p true 3 5 := fun t => c4239 h t _x5 _x4 _x3 _x2 _x1
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h0)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : ¬ p true 2 4 := fun t => c4279 h t _x36 _x14 _x5 _x4 _x3 _x2 _x1
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h3)
  have h5 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h6 : ¬ p false 1 2 := fun t => c4280 h t h5 h4 _x36 h2 h1 _x5 _x4 _x3 _x1
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c7 h h6 t)
  have h8 : p true 5 6 := Classical.byContradiction (fun t => c4079 h t _x5 _x4 _x3 _x2 _x1)
  have h9 : ¬ p false 0 6 := fun t => c3956 h t _x5 _x1 _x2 _x4 _x3
  have h10 : p true 0 6 := Classical.byContradiction (fun t => c6 h h9 t)
  have h11 : ¬ p true 1 3 := fun t => c777 h t h7 h2 h8 h5 _x37
  have h12 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h11)
  have h13 : ¬ p false 4 5 := fun t => c44 h _x2 _x1 h12 h1 t h4
  have h14 : ¬ p false 1 4 := fun t => c90 h _x5 _x2 h4 t h12 h1
  have h15 : p true 4 5 := Classical.byContradiction (fun t => c19 h h13 t)
  have h16 : p true 1 4 := Classical.byContradiction (fun t => c9 h h14 t)
  have h17 : ¬ p true 0 1 := fun t => c387 h h10 t h7 h2 h15 h5
  have h18 : ¬ p true 0 2 := fun t => c431 h h10 t h7 h16 h15 h8
  have h19 : ¬ p true 0 4 := fun t => c467 h h10 t h16 h7 h2 h8
  have h20 : ¬ p true 3 6 := fun t => c775 h h16 h7 h2 h8 t _x37
  have h21 : ¬ p false 1 6 := fun t => c4249 h t _x20 h17 h6 _x37 h15 _x36 _x14 _x5 _x4 _x3 _x2 _x1
  have h22 : p true 2 3 := Classical.byContradiction (fun t => c3695 h h19 h18 h17 h16 h20 t h0 h11 h5 h2 h7)
  have h23 : p true 1 6 := Classical.byContradiction (fun t => c11 h h21 t)
  exact c743 h h23 h7 h22 _x37 h15 h8
theorem c4282 (_x29 : ¬ p true 1 3) (_x37 : ¬ p true 3 4) (_x28 : p true 1 2) (_x41 : p true 4 6) (_x13 : p false 2 4) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x38 : ¬ p true 3 5) (_x42 : p true 5 6) (_x27 : p true 0 6) (_x5 : p false 0 5) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h2 : ¬ p false 1 5 := fun t => c64 h _x2 _x1 t h0 h1 _x13
  have h3 : p true 1 5 := Classical.byContradiction (fun t => c10 h h2 t)
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h5 : ¬ p false 4 5 := fun t => c44 h _x2 _x1 h4 h0 t _x13
  have h6 : ¬ p false 1 4 := fun t => c90 h _x5 _x2 _x13 t h4 h0
  have h7 : p true 4 5 := Classical.byContradiction (fun t => c19 h h5 t)
  have h8 : p true 1 4 := Classical.byContradiction (fun t => c9 h h6 t)
  have h9 : ¬ p true 0 1 := fun t => c387 h _x27 t _x28 _x35 h7 _x41
  have h10 : ¬ p true 0 4 := fun t => c483 h _x27 t h7 h3 _x28 _x36
  have h11 : ¬ p true 0 2 := fun t => c435 h _x27 t _x28 h3 h7 _x41
  have h12 : ¬ p true 0 5 := fun t => c499 h _x27 t h7 h8 _x28 _x36
  have h13 : ¬ p true 3 6 := fun t => c4260 h t h12 h11 h8 _x41 h9 _x28 _x37 h7 _x35 _x38 _x42
  exact c3068 h h12 h10 h11 _x29 _x37 h13 _x38 _x36 h7 _x35 h8
theorem c4283 (_x33 : p true 2 3) (_x24 : ¬ p true 0 3) (_x29 : p true 1 3) (_x31 : p true 1 5) (_x37 : ¬ p true 3 4) (_x41 : p true 4 6) (_x34 : ¬ p true 2 4) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x42 : p true 5 6) (_x27 : p true 0 6) : False := by
  have h0 : ¬ p true 1 4 := fun t => c797 h t _x29 _x33 _x35 _x42 _x41
  have h1 : ¬ p true 0 5 := fun t => c373 h _x27 t _x31 _x29 _x33 _x36
  have h2 : ¬ p true 0 1 := fun t => c275 h _x27 t _x29 _x33 _x35 _x42
  have h3 : ¬ p true 4 5 := fun t => c799 h _x31 _x29 _x33 _x36 _x41 t
  have h4 : ¬ p true 0 2 := fun t => c323 h _x27 t _x33 _x29 _x31 _x42
  exact c1061 h h2 h4 _x24 h1 h0 _x34 _x37 h3
theorem c4284 (_x40 : p true 4 5) (_x23 : ¬ p true 0 2) (_x26 : ¬ p true 0 5) (_x25 : ¬ p true 0 4) (_x33 : ¬ p true 2 3) (_x29 : p true 1 3) (_x37 : ¬ p true 3 4) (_x28 : p true 1 2) (_x41 : p true 4 6) (_x35 : p true 2 5) (_x38 : ¬ p true 3 5) (_x27 : p true 0 6) : False := by
  have h0 : ¬ p true 0 1 := fun t => c387 h _x27 t _x28 _x35 _x40 _x41
  have h1 : ¬ p true 3 6 := fun t => c773 h _x29 _x28 _x35 _x40 _x41 t
  exact c1007 h h0 _x23 _x25 _x26 _x33 _x37 _x38 h1
theorem c4285 (_x20 : ¬ p false 4 6) (_x36 : p true 2 6) (_x14 : ¬ p false 2 5) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p true 2 4 := fun t => c4279 h t _x36 _x14 _x5 _x4 _x3 _x2 _x1
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h0)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : ¬ p true 3 5 := fun t => c4239 h t _x5 _x4 _x3 _x2 _x1
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h3)
  have h5 : p true 5 6 := Classical.byContradiction (fun t => c4079 h t _x5 _x4 _x3 _x2 _x1)
  have h6 : ¬ p false 0 6 := fun t => c3956 h t _x5 _x1 _x2 _x4 _x3
  have h7 : p true 0 6 := Classical.byContradiction (fun t => c6 h h6 t)
  have h8 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h9 : ¬ p false 1 2 := fun t => c4280 h t h8 h1 _x36 h2 h4 _x5 _x4 _x3 _x1
  have h10 : p true 1 2 := Classical.byContradiction (fun t => c7 h h9 t)
  have h11 : ¬ p true 3 4 := fun t => c4281 h t _x20 _x36 _x14 _x5 _x4 _x3 _x2 _x1
  have h12 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h11)
  have h13 : ¬ p false 1 5 := fun t => c64 h _x2 _x1 t h4 h12 h1
  have h14 : p true 1 5 := Classical.byContradiction (fun t => c10 h h13 t)
  have h15 : p true 1 3 := Classical.byContradiction (fun t => c4282 h t h11 h10 h8 h1 _x36 h2 h3 h5 h7 _x5 _x2 _x1)
  have h16 : ¬ p true 0 3 := fun t => c347 h h7 t h15 h10 h2 h5
  have h17 : ¬ p true 2 3 := fun t => c4283 h t h16 h15 h14 h11 h8 h0 _x36 h2 h5 h7
  have h18 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h17)
  have h19 : ¬ p false 1 4 := fun t => c46 h _x5 _x1 t h1 h18 h4
  have h20 : p true 1 4 := Classical.byContradiction (fun t => c9 h h19 t)
  have h21 : ¬ p true 0 4 := fun t => c467 h h7 t h20 h10 h2 h5
  have h22 : ¬ p true 0 5 := fun t => c495 h h7 t h2 h10 h20 h8
  have h23 : ¬ p true 0 2 := fun t => c451 h h7 t h2 h14 h20 h8
  have h24 : ¬ p true 4 5 := fun t => c4284 h t h23 h22 h21 h17 h15 h11 h10 h8 h2 h3 h7
  have h25 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h24)
  have h26 : ¬ p false 1 3 := fun t => c44 h _x2 _x1 t h4 h25 h1
  have h27 : ¬ p false 5 6 := fun t => c4215 h t h18 _x20 h13 h26 h12 h19 h1 h9 h6 _x5 _x4 _x2
  have h28 : p false 3 6 := Classical.byContradiction (fun t => c1363 h h9 h26 h19 h13 h6 t _x20 h27)
  have h29 : p false 2 6 := Classical.byContradiction (fun t => c1364 h h9 h26 h19 h13 h6 t _x20 h27)
  exact c660 h _x4 _x2 h29 h28 h4 h25
theorem c4286 (_x7 : p false 1 2) (_x36 : p true 2 6) (_x14 : ¬ p false 2 5) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 4 6 := Classical.byContradiction (fun t => c4285 h t _x36 _x14 _x5 _x4 _x3 _x2 _x1)
  have h1 : ¬ p true 2 4 := fun t => c4279 h t _x36 _x14 _x5 _x4 _x3 _x2 _x1
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h1)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h4 : ¬ p true 3 5 := fun t => c4239 h t _x5 _x4 _x3 _x2 _x1
  have h5 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h4)
  have h6 : ¬ p false 4 5 := fun t => c28 h _x3 _x1 _x7 h2 t h5
  have h7 : ¬ p false 1 6 := fun t => c4246 h t h0 _x7 _x14 _x5 _x4 _x3 _x2 _x1
  have h8 : ¬ p false 3 4 := fun t => c26 h _x5 _x1 _x7 h2 t h5
  have h9 : ¬ p false 1 3 := fun t => c134 h _x5 _x4 h2 _x7 t h5
  have h10 : p true 4 5 := Classical.byContradiction (fun t => c19 h h6 t)
  have h11 : p true 1 6 := Classical.byContradiction (fun t => c11 h h7 t)
  have h12 : p true 3 4 := Classical.byContradiction (fun t => c16 h h8 t)
  have h13 : p true 1 3 := Classical.byContradiction (fun t => c8 h h9 t)
  exact c807 h h11 h13 h12 h10 h3 _x36
theorem c4287 (_x37 : p true 3 4) (_x28 : p true 1 2) (_x39 : p true 3 6) (_x34 : ¬ p true 2 4) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x17 : p false 3 5) (_x42 : p true 5 6) (_x5 : p false 0 5) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : ¬ p true 1 4 := fun t => c775 h t _x28 _x35 _x42 _x39 _x37
  have h2 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h1)
  have h3 : ¬ p false 1 5 := fun t => c92 h _x3 _x2 h0 h2 t _x17
  have h4 : ¬ p false 1 3 := fun t => c90 h _x5 _x2 h0 h2 t _x17
  have h5 : ¬ p false 2 3 := fun t => c46 h _x5 _x1 h2 h0 t _x17
  have h6 : p true 1 5 := Classical.byContradiction (fun t => c10 h h3 t)
  have h7 : p true 1 3 := Classical.byContradiction (fun t => c8 h h4 t)
  have h8 : p true 2 3 := Classical.byContradiction (fun t => c12 h h5 t)
  have h9 : ¬ p true 4 5 := fun t => c779 h h6 _x28 _x36 _x39 _x37 t
  have h10 : ¬ p true 4 6 := fun t => c809 h h6 h7 _x37 t _x36 _x35
  exact c3521 h h6 _x39 _x28 h9 h10 h1 h8 h7 _x42 _x34 _x36 _x35
theorem c4288 (_x8 : p false 1 3) (_x15 : ¬ p false 2 6) (_x28 : p true 1 2) (_x20 : p false 4 6) (_x13 : p false 2 4) (_x14 : ¬ p false 2 5) (_x17 : p false 3 5) (_x42 : p true 5 6) (_x5 : p false 0 5) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 3 6 := fun t => c642 h _x5 _x2 _x13 _x20 t _x17
  have h1 : p true 3 6 := Classical.byContradiction (fun t => c18 h h0 t)
  have h2 : ¬ p false 4 5 := fun t => c44 h _x2 _x1 _x8 _x17 t _x13
  have h3 : ¬ p false 1 4 := fun t => c90 h _x5 _x2 _x13 t _x8 _x17
  have h4 : ¬ p false 2 3 := fun t => c2437 h _x2 _x1 _x20 _x8 _x13 t _x14 _x15
  have h5 : p true 4 5 := Classical.byContradiction (fun t => c19 h h2 t)
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c9 h h3 t)
  have h7 : p true 2 3 := Classical.byContradiction (fun t => c12 h h4 t)
  exact c753 h h6 _x28 h7 h1 _x42 h5
theorem c4289 (_x36 : p true 2 6) (_x14 : ¬ p false 2 5) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : ¬ p true 3 5 := fun t => c4239 h t _x5 _x4 _x3 _x2 _x1
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h1)
  have h3 : p true 5 6 := Classical.byContradiction (fun t => c4079 h t _x5 _x4 _x3 _x2 _x1)
  have h4 : ¬ p false 0 6 := fun t => c3956 h t _x5 _x1 _x2 _x4 _x3
  have h5 : p true 0 6 := Classical.byContradiction (fun t => c6 h h4 t)
  have h6 : ¬ p true 2 4 := fun t => c4279 h t _x36 _x14 _x5 _x4 _x3 _x2 _x1
  have h7 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h6)
  have h8 : p false 4 6 := Classical.byContradiction (fun t => c4285 h t _x36 _x14 _x5 _x4 _x3 _x2 _x1)
  have h9 : ¬ p false 5 6 := fun t => c644 h _x3 _x2 h7 h8 t h2
  have h10 : ¬ p false 3 6 := fun t => c642 h _x5 _x2 h7 h8 t h2
  have h11 : p true 3 6 := Classical.byContradiction (fun t => c18 h h10 t)
  have h12 : ¬ p false 1 2 := fun t => c4286 h t _x36 _x14 _x5 _x4 _x3 _x2 _x1
  have h13 : p true 1 2 := Classical.byContradiction (fun t => c7 h h12 t)
  have h14 : ¬ p true 3 4 := fun t => c4287 h t h13 h11 h6 _x36 h0 h2 h3 _x5 _x3 _x2 _x1
  have h15 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h14)
  have h16 : ¬ p false 1 5 := fun t => c64 h _x2 _x1 t h2 h15 h7
  have h17 : ¬ p false 2 6 := fun t => c662 h _x5 _x2 t h8 h15 h2
  have h18 : ¬ p false 1 6 := fun t => c542 h _x5 _x1 t h8 h15 h2
  have h19 : p true 1 5 := Classical.byContradiction (fun t => c10 h h16 t)
  have h20 : p true 1 6 := Classical.byContradiction (fun t => c11 h h18 t)
  have h21 : ¬ p false 1 3 := fun t => c4288 h t h17 h13 h8 h7 _x14 h2 h3 _x5 _x2 _x1
  have h22 : p true 1 3 := Classical.byContradiction (fun t => c8 h h21 t)
  have h23 : p false 1 4 := Classical.byContradiction (fun t => c1365 h h12 h21 t h16 h4 h17 h10 h9)
  have h24 : ¬ p true 0 3 := fun t => c347 h h5 t h22 h13 h0 h3
  have h25 : ¬ p false 2 3 := fun t => c46 h _x5 _x1 h23 h7 t h2
  have h26 : p true 2 3 := Classical.byContradiction (fun t => c12 h h25 t)
  have h27 : ¬ p true 4 6 := fun t => c4283 h h26 h24 h22 h19 h14 t h6 _x36 h0 h3 h5
  exact c3608 h h11 h26 h0 h27 h19 h14 h20 h22 h3 h6 _x36
theorem c4290 (_x8 : p false 1 3) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x18 : ¬ p false 3 6) (_x19 : ¬ p false 4 5) (_x7 : p false 1 2) (_x41 : p true 4 6) (_x15 : p false 2 6) (_x35 : p true 2 5) (_x17 : p false 3 5) (_x6 : ¬ p false 0 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) : False := by
  have h0 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h2 : ¬ p true 0 5 := fun t => c733 h h1 t _x35 _x34 _x37 h0
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h4 : ¬ p false 2 4 := fun t => c134 h _x5 _x4 t _x7 _x8 _x17
  have h5 : ¬ p false 1 6 := fun t => c338 h _x5 _x2 _x15 t _x8 _x17
  have h6 : p true 1 6 := Classical.byContradiction (fun t => c11 h h5 t)
  have h7 : ¬ p true 1 5 := fun t => c853 h h6 t _x35 _x34 _x37 h0
  have h8 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h7)
  have h9 : ¬ p true 2 3 := fun t => c3967 h _x35 _x37 h7 h2 t h6 h3 h0 _x41 h1
  have h10 : ¬ p false 3 4 := fun t => c78 h _x4 _x2 _x7 h8 _x17 t
  have h11 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h9)
  have h12 : p false 1 4 := Classical.byContradiction (fun t => c2022 h _x18 h10 _x19 t h5 h4 _x6 _x8 _x3 _x5 _x7)
  exact c130 h _x5 _x4 h12 _x7 h11 _x17
theorem c4291 (_x34 : p true 2 4) (_x37 : p true 3 4) (_x18 : ¬ p false 3 6) (_x19 : ¬ p false 4 5) (_x7 : p false 1 2) (_x41 : p true 4 6) (_x15 : p false 2 6) (_x35 : p true 2 5) (_x17 : p false 3 5) (_x42 : p true 5 6) (_x6 : ¬ p false 0 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) : False := by
  have h0 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h1 : ¬ p false 1 3 := fun t => c4290 h t _x34 _x37 _x18 _x19 _x7 _x41 _x15 _x35 _x17 _x6 _x5 _x4 _x3 _x2
  have h2 : p true 1 3 := Classical.byContradiction (fun t => c8 h h1 t)
  have h3 : ¬ p true 1 6 := fun t => c803 h t h2 _x37 _x34 _x35 _x42
  have h4 : ¬ p true 1 5 := fun t => c823 h t h2 h0 _x41 _x34 _x35
  have h5 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h3)
  have h6 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h4)
  exact c340 h _x3 _x2 _x15 h5 h6 _x17
theorem c4292 (_x37 : p true 3 4) (_x7 : p false 1 2) (_x41 : p true 4 6) (_x14 : ¬ p false 2 5) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p true 2 6 := fun t => c4289 h t _x14 _x5 _x4 _x3 _x2 _x1
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h0)
  have h2 : ¬ p true 3 5 := fun t => c4239 h t _x5 _x4 _x3 _x2 _x1
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h2)
  have h4 : ¬ p false 3 6 := fun t => c270 h _x5 _x1 _x7 h1 t h3
  have h5 : p true 3 6 := Classical.byContradiction (fun t => c18 h h4 t)
  have h6 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h7 : ¬ p false 4 5 := fun t => c4265 h _x7 _x41 t h6 _x5 _x4 _x3 _x2 _x1
  have h8 : p true 4 5 := Classical.byContradiction (fun t => c19 h h7 t)
  have h9 : ¬ p false 5 6 := fun t => c272 h _x3 _x1 _x7 h1 t h3
  have h10 : p true 5 6 := Classical.byContradiction (fun t => c4079 h t _x5 _x4 _x3 _x2 _x1)
  have h11 : ¬ p false 0 6 := fun t => c3956 h t _x5 _x1 _x2 _x4 _x3
  have h12 : p true 0 6 := Classical.byContradiction (fun t => c6 h h11 t)
  have h13 : ¬ p true 2 4 := fun t => c4291 h t _x37 h4 h7 _x7 _x41 h1 h6 h3 h10 h11 _x5 _x4 _x3 _x2
  have h14 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h13)
  have h15 : ¬ p false 3 4 := fun t => c26 h _x5 _x1 _x7 h14 t h3
  have h16 : ¬ p false 1 3 := fun t => c134 h _x5 _x4 h14 _x7 t h3
  have h17 : ¬ p false 1 5 := fun t => c126 h _x4 _x3 h3 t _x7 h14
  have h18 : p false 2 3 := Classical.byContradiction (fun t => c1662 h h16 t h15 h4 h17 _x14 h7 h9)
  have h19 : p true 1 3 := Classical.byContradiction (fun t => c8 h h16 t)
  have h20 : p true 1 5 := Classical.byContradiction (fun t => c10 h h17 t)
  have h21 : ¬ p false 1 4 := fun t => c130 h _x5 _x4 t _x7 h18 h3
  have h22 : ¬ p false 1 6 := fun t => c298 h _x5 _x1 t h1 h18 h3
  have h23 : ¬ p true 1 2 := fun t => c777 h h19 t h6 h10 _x41 _x37
  have h24 : ¬ p true 0 3 := fun t => c555 h h12 t h19 h20 h8 _x41
  have h25 : ¬ p true 0 1 := fun t => c503 h h12 t h19 _x37 h8 h10
  have h26 : ¬ p true 0 4 := fun t => c603 h h12 t h8 h20 h19 h5
  have h27 : ¬ p true 0 5 := fun t => c611 h h12 t h20 h19 _x37 _x41
  have h28 : p true 1 4 := Classical.byContradiction (fun t => c9 h h21 t)
  have h29 : p true 1 6 := Classical.byContradiction (fun t => c11 h h22 t)
  have h30 : p true 2 3 := Classical.byContradiction (fun t => c3163 h h25 h24 t h29 h23 h28 h13 h5 _x37 h20 h8 h0 h19)
  exact c2119 h h29 h26 h13 h25 h12 h27 h23 h20 h30 h0 _x37 h8 _x41
theorem c4293 (_x7 : p false 1 2) (_x41 : p true 4 6) (_x14 : ¬ p false 2 5) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p true 2 6 := fun t => c4289 h t _x14 _x5 _x4 _x3 _x2 _x1
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h0)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : ¬ p true 3 5 := fun t => c4239 h t _x5 _x4 _x3 _x2 _x1
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h3)
  have h5 : p true 5 6 := Classical.byContradiction (fun t => c4079 h t _x5 _x4 _x3 _x2 _x1)
  have h6 : ¬ p false 0 6 := fun t => c3956 h t _x5 _x1 _x2 _x4 _x3
  have h7 : p true 0 6 := Classical.byContradiction (fun t => c6 h h6 t)
  have h8 : ¬ p false 4 5 := fun t => c4265 h _x7 _x41 t h2 _x5 _x4 _x3 _x2 _x1
  have h9 : ¬ p false 3 6 := fun t => c270 h _x5 _x1 _x7 h1 t h4
  have h10 : p true 4 5 := Classical.byContradiction (fun t => c19 h h8 t)
  have h11 : p true 3 6 := Classical.byContradiction (fun t => c18 h h9 t)
  have h12 : ¬ p true 3 4 := fun t => c4292 h t _x7 _x41 _x14 _x5 _x4 _x3 _x2 _x1
  have h13 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h12)
  have h14 : ¬ p false 2 4 := fun t => c26 h _x5 _x1 _x7 t h13 h4
  have h15 : ¬ p false 1 6 := fun t => c4138 h t h1 h13 _x41 h2 h5 _x4 _x3 _x2 _x1
  have h16 : ¬ p false 1 5 := fun t => c78 h _x4 _x2 _x7 t h4 h13
  have h17 : ¬ p false 1 4 := fun t => c74 h _x5 _x2 _x7 t h13 h4
  have h18 : p true 2 4 := Classical.byContradiction (fun t => c13 h h14 t)
  have h19 : p true 1 6 := Classical.byContradiction (fun t => c11 h h15 t)
  have h20 : p true 1 5 := Classical.byContradiction (fun t => c10 h h16 t)
  have h21 : p true 1 4 := Classical.byContradiction (fun t => c9 h h17 t)
  have h22 : ¬ p true 0 2 := fun t => c447 h h7 t h18 h10 h20 h19
  have h23 : ¬ p true 0 1 := fun t => c407 h h7 t h20 h2 h18 _x41
  have h24 : ¬ p true 2 3 := fun t => c859 h h19 h20 h10 h18 t h11
  have h25 : ¬ p true 1 3 := fun t => c823 h h20 t h11 _x41 h18 h2
  have h26 : ¬ p true 0 4 := fun t => c479 h h7 t h18 h2 h20 h19
  have h27 : ¬ p true 0 5 := fun t => c497 h h7 t h2 h18 h21 h19
  exact c1011 h h23 h22 h26 h27 h25 h24 h12 h3
theorem c4294 (_x9 : p false 1 4) (_x37 : p true 3 4) (_x20 : ¬ p false 4 6) (_x14 : ¬ p false 2 5) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p true 2 6 := fun t => c4289 h t _x14 _x5 _x4 _x3 _x2 _x1
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h0)
  have h2 : ¬ p true 3 5 := fun t => c4239 h t _x5 _x4 _x3 _x2 _x1
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h2)
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h5 : ¬ p false 1 2 := fun t => c4293 h t h4 _x14 _x5 _x4 _x3 _x2 _x1
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h h5 t)
  have h7 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h8 : p true 5 6 := Classical.byContradiction (fun t => c4079 h t _x5 _x4 _x3 _x2 _x1)
  have h9 : ¬ p true 1 3 := fun t => c777 h t h6 h7 h8 h4 _x37
  have h10 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h9)
  have h11 : ¬ p false 1 6 := fun t => c338 h _x5 _x2 h1 t h10 h3
  have h12 : p true 1 6 := Classical.byContradiction (fun t => c11 h h11 t)
  have h13 : ¬ p false 4 5 := fun t => c4266 h _x9 _x20 _x37 t _x14 _x5 _x4 _x3 _x2 _x1
  have h14 : ¬ p false 3 6 := fun t => c222 h _x4 _x2 h1 t h10 _x9
  have h15 : p true 4 5 := Classical.byContradiction (fun t => c19 h h13 t)
  have h16 : p true 3 6 := Classical.byContradiction (fun t => c18 h h14 t)
  exact c771 h h12 h6 h7 h15 _x37 h16
theorem c4295 (_x37 : p true 3 4) (_x20 : ¬ p false 4 6) (_x14 : ¬ p false 2 5) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h1 : ¬ p false 1 2 := fun t => c4293 h t h0 _x14 _x5 _x4 _x3 _x2 _x1
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h h1 t)
  have h3 : ¬ p true 2 6 := fun t => c4289 h t _x14 _x5 _x4 _x3 _x2 _x1
  have h4 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h3)
  have h5 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h6 : ¬ p true 3 5 := fun t => c4239 h t _x5 _x4 _x3 _x2 _x1
  have h7 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h6)
  have h8 : p true 5 6 := Classical.byContradiction (fun t => c4079 h t _x5 _x4 _x3 _x2 _x1)
  have h9 : ¬ p true 1 3 := fun t => c777 h t h2 h5 h8 h0 _x37
  have h10 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h9)
  have h11 : ¬ p false 1 6 := fun t => c338 h _x5 _x2 h4 t h10 h7
  have h12 : p true 1 6 := Classical.byContradiction (fun t => c11 h h11 t)
  have h13 : ¬ p false 1 4 := fun t => c4294 h t _x37 _x20 _x14 _x5 _x4 _x3 _x2 _x1
  have h14 : p true 1 4 := Classical.byContradiction (fun t => c9 h h13 t)
  have h15 : ¬ p true 3 6 := fun t => c775 h h14 h2 h5 h8 t _x37
  have h16 : ¬ p true 2 3 := fun t => c835 h h12 h14 _x37 t h5 h8
  have h17 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h15)
  have h18 : ¬ p false 4 5 := fun t => c660 h _x4 _x2 h4 h17 h7 t
  have h19 : ¬ p false 1 5 := fun t => c342 h _x5 _x2 h4 h17 h10 t
  have h20 : ¬ p false 2 4 := fun t => c712 h _x5 _x4 t h4 h17 h7
  have h21 : p true 4 5 := Classical.byContradiction (fun t => c19 h h18 t)
  have h22 : p true 1 5 := Classical.byContradiction (fun t => c10 h h19 t)
  have h23 : p true 2 4 := Classical.byContradiction (fun t => c13 h h20 t)
  exact c3698 h h14 h21 h2 h15 h16 h22 h6 h23 h12 h9 h0 h8 h5
theorem c4296 (_x9 : p false 1 4) (_x29 : ¬ p true 1 3) (_x34 : p true 2 4) (_x20 : ¬ p false 4 6) (_x14 : ¬ p false 2 5) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : p true 5 6 := Classical.byContradiction (fun t => c4079 h t _x5 _x4 _x3 _x2 _x1)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : ¬ p true 2 6 := fun t => c4289 h t _x14 _x5 _x4 _x3 _x2 _x1
  have h4 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h3)
  have h5 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h6 : ¬ p true 3 4 := fun t => c4295 h t _x20 _x14 _x5 _x4 _x3 _x2 _x1
  have h7 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h6)
  have h8 : ¬ p false 1 6 := fun t => c4138 h t h4 h7 h5 h2 h1 _x4 _x3 _x2 _x1
  have h9 : p true 1 6 := Classical.byContradiction (fun t => c11 h h8 t)
  have h10 : ¬ p true 3 5 := fun t => c4239 h t _x5 _x4 _x3 _x2 _x1
  have h11 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h10)
  have h12 : ¬ p false 5 6 := fun t => c666 h _x4 _x2 h4 t h11 h7
  have h13 : ¬ p false 1 2 := fun t => c4293 h t h5 _x14 _x5 _x4 _x3 _x2 _x1
  have h14 : p true 1 2 := Classical.byContradiction (fun t => c7 h h13 t)
  have h15 : ¬ p false 0 6 := fun t => c3956 h t _x5 _x1 _x2 _x4 _x3
  have h16 : p true 0 6 := Classical.byContradiction (fun t => c6 h h15 t)
  have h17 : ¬ p false 4 5 := fun t => c4271 h _x9 _x20 h7 t _x34 _x14 _x5 _x4 _x3 _x2 _x1
  have h18 : ¬ p false 3 6 := fun t => c222 h _x4 _x2 h4 t h0 _x9
  have h19 : ¬ p false 1 5 := fun t => c4257 h t h12 h8 _x9 _x20 h13 h7 _x14 h11 h15 _x4 _x2 _x1
  have h20 : p true 4 5 := Classical.byContradiction (fun t => c19 h h17 t)
  have h21 : p true 3 6 := Classical.byContradiction (fun t => c18 h h18 t)
  have h22 : p true 1 5 := Classical.byContradiction (fun t => c10 h h19 t)
  have h23 : ¬ p true 0 1 := fun t => c387 h h16 t h14 h2 h20 h5
  have h24 : ¬ p true 0 4 := fun t => c485 h h16 t h20 h2 h14 h9
  have h25 : ¬ p true 0 2 := fun t => c447 h h16 t _x34 h20 h22 h9
  have h26 : ¬ p true 0 5 := fun t => c501 h h16 t h20 _x34 h14 h9
  have h27 : ¬ p true 2 3 := fun t => c859 h h9 h22 h20 _x34 t h21
  exact c1011 h h23 h25 h24 h26 _x29 h27 h6 h10
theorem c4297 (_x40 : p true 4 5) (_x26 : ¬ p true 0 5) (_x30 : p true 1 4) (_x29 : ¬ p true 1 3) (_x34 : p true 2 4) (_x37 : ¬ p true 3 4) (_x28 : p true 1 2) (_x35 : p true 2 5) (_x38 : ¬ p true 3 5) (_x42 : p true 5 6) (_x27 : p true 0 6) : False := by
  have h0 : ¬ p true 0 1 := fun t => c395 h _x27 t _x30 _x34 _x35 _x42
  have h1 : ¬ p true 0 4 := fun t => c467 h _x27 t _x30 _x28 _x35 _x42
  have h2 : ¬ p true 0 2 := fun t => c431 h _x27 t _x28 _x30 _x40 _x42
  have h3 : ¬ p true 3 6 := fun t => c4263 h t h2 _x30 _x26 h0 _x28 _x37 _x40 _x34 _x35 _x38 _x42
  exact c1008 h h0 h2 h1 _x26 _x29 _x37 _x38 h3
theorem c4298 (_x29 : ¬ p true 1 3) (_x34 : p true 2 4) (_x20 : ¬ p false 4 6) (_x14 : ¬ p false 2 5) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p true 2 6 := fun t => c4289 h t _x14 _x5 _x4 _x3 _x2 _x1
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h0)
  have h2 : ¬ p true 3 5 := fun t => c4239 h t _x5 _x4 _x3 _x2 _x1
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h2)
  have h4 : ¬ p true 3 4 := fun t => c4295 h t _x20 _x14 _x5 _x4 _x3 _x2 _x1
  have h5 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h4)
  have h6 : ¬ p false 5 6 := fun t => c666 h _x4 _x2 h1 t h3 h5
  have h7 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h8 : ¬ p false 1 2 := fun t => c4293 h t h7 _x14 _x5 _x4 _x3 _x2 _x1
  have h9 : p true 1 2 := Classical.byContradiction (fun t => c7 h h8 t)
  have h10 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h11 : p true 5 6 := Classical.byContradiction (fun t => c4079 h t _x5 _x4 _x3 _x2 _x1)
  have h12 : ¬ p false 0 6 := fun t => c3956 h t _x5 _x1 _x2 _x4 _x3
  have h13 : p true 0 6 := Classical.byContradiction (fun t => c6 h h12 t)
  have h14 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h15 : ¬ p false 1 4 := fun t => c4296 h t _x29 _x34 _x20 _x14 _x5 _x4 _x3 _x2 _x1
  have h16 : p true 1 4 := Classical.byContradiction (fun t => c9 h h15 t)
  have h17 : ¬ p true 0 4 := fun t => c467 h h13 t h16 h9 h10 h11
  have h18 : ¬ p true 0 5 := fun t => c495 h h13 t h10 h9 h16 h7
  have h19 : ¬ p true 0 1 := fun t => c395 h h13 t h16 _x34 h10 h11
  have h20 : ¬ p true 4 5 := fun t => c4297 h t h18 h16 _x29 _x34 h4 h9 h10 h2 h11 h13
  have h21 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h20)
  have h22 : ¬ p false 2 4 := fun t => c44 h _x2 _x1 h14 h3 h21 t
  have h23 : ¬ p false 3 6 := fun t => c660 h _x4 _x2 h1 t h3 h21
  have h24 : p false 2 3 := Classical.byContradiction (fun t => c1563 h h8 t h22 _x14 h12 h23 _x20 h6)
  have h25 : p true 3 6 := Classical.byContradiction (fun t => c18 h h23 t)
  have h26 : ¬ p false 1 5 := fun t => c68 h _x2 _x1 t h21 h5 h24
  have h27 : p true 1 5 := Classical.byContradiction (fun t => c10 h h26 t)
  have h28 : p true 2 3 := Classical.byContradiction (fun t => c3310 h h18 h17 h19 t h16 h27 h4 h7 h2 _x29 h10)
  exact c829 h h27 h16 _x34 h28 h25 h11
theorem c4299 (_x9 : p false 1 4) (_x34 : p true 2 4) (_x20 : ¬ p false 4 6) (_x14 : ¬ p false 2 5) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c4298 h t _x34 _x20 _x14 _x5 _x4 _x3 _x2 _x1)
  have h1 : ¬ p true 3 4 := fun t => c4295 h t _x20 _x14 _x5 _x4 _x3 _x2 _x1
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h1)
  have h3 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h4 : ¬ p false 1 2 := fun t => c4293 h t h3 _x14 _x5 _x4 _x3 _x2 _x1
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h h4 t)
  have h6 : ¬ p true 2 6 := fun t => c4289 h t _x14 _x5 _x4 _x3 _x2 _x1
  have h7 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h6)
  have h8 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h9 : ¬ p false 4 5 := fun t => c4271 h _x9 _x20 h2 t _x34 _x14 _x5 _x4 _x3 _x2 _x1
  have h10 : ¬ p false 3 6 := fun t => c172 h _x2 _x1 _x9 h2 t h7
  have h11 : p true 4 5 := Classical.byContradiction (fun t => c19 h h9 t)
  have h12 : p true 3 6 := Classical.byContradiction (fun t => c18 h h10 t)
  exact c773 h h0 h5 h8 h11 h3 h12
theorem c4300 (_x34 : p true 2 4) (_x20 : ¬ p false 4 6) (_x14 : ¬ p false 2 5) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 5 6 := Classical.byContradiction (fun t => c4079 h t _x5 _x4 _x3 _x2 _x1)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : ¬ p true 2 6 := fun t => c4289 h t _x14 _x5 _x4 _x3 _x2 _x1
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h2)
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h5 : ¬ p true 3 4 := fun t => c4295 h t _x20 _x14 _x5 _x4 _x3 _x2 _x1
  have h6 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h5)
  have h7 : ¬ p false 1 6 := fun t => c4138 h t h3 h6 h4 h1 h0 _x4 _x3 _x2 _x1
  have h8 : p true 1 6 := Classical.byContradiction (fun t => c11 h h7 t)
  have h9 : ¬ p false 1 2 := fun t => c4293 h t h4 _x14 _x5 _x4 _x3 _x2 _x1
  have h10 : p true 1 2 := Classical.byContradiction (fun t => c7 h h9 t)
  have h11 : ¬ p true 3 5 := fun t => c4239 h t _x5 _x4 _x3 _x2 _x1
  have h12 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h11)
  have h13 : ¬ p false 0 6 := fun t => c3956 h t _x5 _x1 _x2 _x4 _x3
  have h14 : p true 0 6 := Classical.byContradiction (fun t => c6 h h13 t)
  have h15 : p true 1 3 := Classical.byContradiction (fun t => c4298 h t _x34 _x20 _x14 _x5 _x4 _x3 _x2 _x1)
  have h16 : ¬ p false 1 4 := fun t => c4299 h t _x34 _x20 _x14 _x5 _x4 _x3 _x2 _x1
  have h17 : p true 1 4 := Classical.byContradiction (fun t => c9 h h16 t)
  have h18 : ¬ p true 0 4 := fun t => c467 h h14 t h17 h10 h1 h0
  have h19 : ¬ p true 3 6 := fun t => c825 h h17 h15 t h0 h1 _x34
  have h20 : ¬ p true 2 3 := fun t => c797 h h17 h15 t h1 h0 h4
  have h21 : ¬ p true 0 1 := fun t => c395 h h14 t h17 _x34 h1 h0
  have h22 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h19)
  have h23 : p true 0 2 := Classical.byContradiction (fun t => c3350 h h18 t h21 h20 h19 h17 h5 h4 h11 h1 h10)
  have h24 : ¬ p false 4 5 := fun t => c660 h _x4 _x2 h3 h22 h12 t
  have h25 : ¬ p true 4 5 := fun t => c455 h h14 h23 h1 t h17 h8
  exact c19 h h24 h25
theorem c4301 (_x8 : p false 1 3) (_x39 : p true 3 6) (_x13 : p false 2 4) (_x37 : ¬ p true 3 4) (_x28 : p true 1 2) (_x41 : p true 4 6) (_x35 : p true 2 5) (_x38 : ¬ p true 3 5) (_x42 : p true 5 6) (_x27 : p true 0 6) (_x5 : p false 0 5) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h2 : ¬ p false 1 5 := fun t => c64 h _x2 _x1 t h0 h1 _x13
  have h3 : p true 1 5 := Classical.byContradiction (fun t => c10 h h2 t)
  have h4 : ¬ p false 1 4 := fun t => c90 h _x5 _x2 _x13 t _x8 h0
  have h5 : ¬ p false 4 5 := fun t => c44 h _x2 _x1 _x8 h0 t _x13
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c9 h h4 t)
  have h7 : p true 4 5 := Classical.byContradiction (fun t => c19 h h5 t)
  have h8 : ¬ p true 0 5 := fun t => c495 h _x27 t _x35 _x28 h6 _x41
  have h9 : ¬ p true 0 2 := fun t => c451 h _x27 t _x35 h3 h6 _x41
  have h10 : ¬ p true 0 1 := fun t => c387 h _x27 t _x28 _x35 h7 _x41
  exact c4260 h _x39 h8 h9 h6 _x41 h10 _x28 _x37 h7 _x35 _x38 _x42
theorem c4302 (_x20 : ¬ p false 4 6) (_x14 : ¬ p false 2 5) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p true 2 6 := fun t => c4289 h t _x14 _x5 _x4 _x3 _x2 _x1
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h0)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : ¬ p true 3 5 := fun t => c4239 h t _x5 _x4 _x3 _x2 _x1
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h3)
  have h5 : p true 5 6 := Classical.byContradiction (fun t => c4079 h t _x5 _x4 _x3 _x2 _x1)
  have h6 : ¬ p false 0 6 := fun t => c3956 h t _x5 _x1 _x2 _x4 _x3
  have h7 : p true 0 6 := Classical.byContradiction (fun t => c6 h h6 t)
  have h8 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h9 : ¬ p false 1 2 := fun t => c4293 h t h8 _x14 _x5 _x4 _x3 _x2 _x1
  have h10 : p true 1 2 := Classical.byContradiction (fun t => c7 h h9 t)
  have h11 : ¬ p true 3 4 := fun t => c4295 h t _x20 _x14 _x5 _x4 _x3 _x2 _x1
  have h12 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h11)
  have h13 : ¬ p false 5 6 := fun t => c666 h _x4 _x2 h1 t h4 h12
  have h14 : ¬ p false 1 6 := fun t => c4138 h t h1 h12 h8 h2 h5 _x4 _x3 _x2 _x1
  have h15 : p true 1 6 := Classical.byContradiction (fun t => c11 h h14 t)
  have h16 : ¬ p true 2 4 := fun t => c4300 h t _x20 _x14 _x5 _x4 _x3 _x2 _x1
  have h17 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h16)
  have h18 : ¬ p false 3 6 := fun t => c712 h _x5 _x4 h17 h1 t h4
  have h19 : ¬ p false 1 5 := fun t => c64 h _x2 _x1 t h4 h12 h17
  have h20 : p true 3 6 := Classical.byContradiction (fun t => c18 h h18 t)
  have h21 : p true 1 5 := Classical.byContradiction (fun t => c10 h h19 t)
  have h22 : ¬ p false 1 3 := fun t => c4301 h t h20 h17 h11 h10 h8 h2 h3 h5 h7 _x5 _x2 _x1
  have h23 : p true 1 3 := Classical.byContradiction (fun t => c8 h h22 t)
  have h24 : p false 1 4 := Classical.byContradiction (fun t => c1363 h h9 h22 t h19 h6 h18 _x20 h13)
  have h25 : ¬ p true 0 5 := fun t => c375 h h7 t h2 h10 h23 h20
  have h26 : ¬ p true 0 2 := fun t => c331 h h7 t h2 h21 h23 h20
  have h27 : ¬ p true 4 5 := fun t => c773 h h23 h10 h2 t h8 h20
  have h28 : ¬ p false 2 3 := fun t => c46 h _x5 _x1 h24 h17 t h4
  have h29 : p true 2 3 := Classical.byContradiction (fun t => c12 h h28 t)
  have h30 : ¬ p true 0 1 := fun t => c275 h h7 t h23 h29 h2 h5
  have h31 : ¬ p true 1 4 := fun t => c797 h t h23 h29 h2 h5 h8
  exact c3484 h h25 h26 h30 h21 h31 h27 h29 h11 h15 h16 h2
theorem c4303 (_x8 : p false 1 3) (_x37 : p true 3 4) (_x40 : p true 4 5) (_x20 : p false 4 6) (_x15 : p false 2 6) (_x17 : p false 3 5) (_x42 : p true 5 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) : False := by
  have h0 : ¬ p false 2 3 := fun t => c726 h _x5 _x4 _x20 _x15 t _x17
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c12 h h0 t)
  have h2 : ¬ p false 1 2 := fun t => c228 h _x4 _x3 _x8 t _x15 _x20
  have h3 : ¬ p false 1 6 := fun t => c606 h _x5 _x4 _x20 t _x8 _x17
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h h2 t)
  have h5 : p true 1 6 := Classical.byContradiction (fun t => c11 h h3 t)
  exact c743 h h5 h4 h1 _x37 _x40 _x42
theorem c4304 (_x34 : p true 2 4) (_x14 : ¬ p false 2 5) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 5 6 := Classical.byContradiction (fun t => c4079 h t _x5 _x4 _x3 _x2 _x1)
  have h1 : ¬ p true 3 5 := fun t => c4239 h t _x5 _x4 _x3 _x2 _x1
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h1)
  have h3 : ¬ p true 2 6 := fun t => c4289 h t _x14 _x5 _x4 _x3 _x2 _x1
  have h4 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h3)
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c4302 h t _x14 _x5 _x4 _x3 _x2 _x1)
  have h6 : ¬ p false 4 5 := fun t => c664 h _x3 _x2 h4 h5 t h2
  have h7 : p true 4 5 := Classical.byContradiction (fun t => c19 h h6 t)
  have h8 : ¬ p false 3 4 := fun t => c662 h _x5 _x2 h4 h5 t h2
  have h9 : p true 3 4 := Classical.byContradiction (fun t => c16 h h8 t)
  have h10 : ¬ p false 1 3 := fun t => c4303 h t h9 h7 h5 h4 h2 h0 _x5 _x4 _x3
  have h11 : p true 1 3 := Classical.byContradiction (fun t => c8 h h10 t)
  have h12 : ¬ p false 2 3 := fun t => c726 h _x5 _x4 h5 h4 t h2
  have h13 : p true 2 3 := Classical.byContradiction (fun t => c12 h h12 t)
  have h14 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h15 : ¬ p true 1 6 := fun t => c803 h t h11 h9 _x34 h14 h0
  have h16 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h15)
  have h17 : ¬ p false 1 5 := fun t => c572 h _x4 _x3 h2 t h16 h5
  have h18 : ¬ p false 1 2 := fun t => c4246 h h16 h5 t _x14 _x5 _x4 _x3 _x2 _x1
  have h19 : p true 1 5 := Classical.byContradiction (fun t => c10 h h17 t)
  have h20 : p true 1 2 := Classical.byContradiction (fun t => c7 h h18 t)
  have h21 : ¬ p true 4 6 := fun t => c793 h h19 h11 h13 _x34 t h0
  exact c3742 h h15 h21 h0 h3 h14 h20 _x5 _x4 _x3 _x2 _x1
theorem c4305 (_x14 : ¬ p false 2 5) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p true 3 5 := fun t => c4239 h t _x5 _x4 _x3 _x2 _x1
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h0)
  have h2 : p true 5 6 := Classical.byContradiction (fun t => c4079 h t _x5 _x4 _x3 _x2 _x1)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h4 : ¬ p true 2 6 := fun t => c4289 h t _x14 _x5 _x4 _x3 _x2 _x1
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h4)
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c4302 h t _x14 _x5 _x4 _x3 _x2 _x1)
  have h7 : ¬ p false 2 3 := fun t => c726 h _x5 _x4 h6 h5 t h1
  have h8 : ¬ p false 4 5 := fun t => c664 h _x3 _x2 h5 h6 t h1
  have h9 : ¬ p false 3 4 := fun t => c662 h _x5 _x2 h5 h6 t h1
  have h10 : p true 2 3 := Classical.byContradiction (fun t => c12 h h7 t)
  have h11 : p true 4 5 := Classical.byContradiction (fun t => c19 h h8 t)
  have h12 : p true 3 4 := Classical.byContradiction (fun t => c16 h h9 t)
  have h13 : ¬ p false 1 3 := fun t => c4303 h t h12 h11 h6 h5 h1 h2 _x5 _x4 _x3
  have h14 : ¬ p true 2 4 := fun t => c4304 h t _x14 _x5 _x4 _x3 _x2 _x1
  have h15 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h14)
  have h16 : ¬ p false 5 6 := fun t => c696 h _x4 _x3 h1 t h5 h15
  have h17 : ¬ p false 3 6 := fun t => c712 h _x5 _x4 h15 h5 t h1
  have h18 : p false 1 5 := Classical.byContradiction (fun t => c1662 h h13 h7 h9 h17 t _x14 h8 h16)
  have h19 : ¬ p false 1 6 := fun t => c4244 h t h7 h17 h8 h9 h16 h6 _x14 h1 _x5 _x4 _x3
  have h20 : ¬ p false 1 4 := fun t => c462 h _x5 _x2 h5 h6 t h18
  have h21 : p true 1 6 := Classical.byContradiction (fun t => c11 h h19 t)
  have h22 : p true 1 4 := Classical.byContradiction (fun t => c9 h h20 t)
  exact c835 h h21 h22 h12 h10 h3 h2
theorem c4306 (_x33 : p true 2 3) (_x23 : ¬ p true 0 2) (_x39 : p true 3 6) (_x24 : ¬ p true 0 3) (_x35 : p true 2 5) (_x30 : p true 1 4) (_x29 : ¬ p true 1 3) (_x37 : p true 3 4) (_x41 : p true 4 6) (_x42 : p true 5 6) (_x27 : p true 0 6) : False := by
  have h0 : ¬ p true 1 2 := fun t => c775 h _x30 t _x35 _x42 _x39 _x37
  have h1 : ¬ p true 0 4 := fun t => c715 h _x27 t _x37 _x33 _x35 _x42
  have h2 : ¬ p true 1 6 := fun t => c835 h t _x30 _x37 _x33 _x35 _x42
  have h3 : ¬ p true 1 5 := fun t => c849 h t _x30 _x41 _x39 _x33 _x35
  exact c1990 h _x23 _x29 h0 h3 h1 _x24 _x33 h2 _x35 _x37 _x41
theorem c4307 (_x39 : p true 3 6) (_x7 : p false 1 2) (_x40 : p true 4 5) (_x35 : p true 2 5) (_x30 : p true 1 4) (_x29 : ¬ p true 1 3) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x41 : p true 4 6) (_x14 : p false 2 5) (_x17 : p false 3 5) (_x42 : p true 5 6) (_x27 : p true 0 6) (_x5 : p false 0 5) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p true 0 3 := fun t => c683 h _x27 t _x37 _x34 _x35 _x42
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : ¬ p true 0 2 := fun t => c651 h _x27 t _x35 _x40 _x37 _x39
  have h3 : ¬ p true 2 3 := fun t => c4306 h t h2 _x39 h0 _x35 _x30 _x29 _x37 _x41 _x42 _x27
  have h4 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h3)
  have h5 : ¬ p false 1 5 := fun t => c2023 h h1 _x1 _x14 _x3 _x5 h4 _x7 t _x2
  have h6 : p true 1 5 := Classical.byContradiction (fun t => c10 h h5 t)
  have h7 : ¬ p true 2 6 := fun t => c841 h h6 _x30 _x37 _x39 t _x35
  have h8 : ¬ p true 1 6 := fun t => c853 h t h6 _x35 _x34 _x37 _x39
  have h9 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h7)
  have h10 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h8)
  exact c300 h _x3 _x1 h10 h9 _x14 _x17
theorem c4308 (_x7 : p false 1 2) (_x40 : p true 4 5) (_x35 : p true 2 5) (_x29 : ¬ p true 1 3) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x41 : p true 4 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 2 5 := Classical.byContradiction (fun t => c4305 h t _x5 _x4 _x3 _x2 _x1)
  have h1 : ¬ p true 3 5 := fun t => c4239 h t _x5 _x4 _x3 _x2 _x1
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h1)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : ¬ p false 1 4 := fun t => c102 h _x4 _x2 h0 h2 h3 t
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c9 h h4 t)
  have h6 : p true 5 6 := Classical.byContradiction (fun t => c4079 h t _x5 _x4 _x3 _x2 _x1)
  have h7 : ¬ p false 0 6 := fun t => c3956 h t _x5 _x1 _x2 _x4 _x3
  have h8 : p true 0 6 := Classical.byContradiction (fun t => c6 h h7 t)
  have h9 : ¬ p true 3 6 := fun t => c4307 h t _x7 _x40 _x35 h5 _x29 _x34 _x37 _x41 h0 h2 h6 h8 _x5 _x3 _x2 _x1
  have h10 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h9)
  have h11 : ¬ p false 2 6 := fun t => c282 h _x5 _x1 h3 h10 t h0
  have h12 : p true 2 6 := Classical.byContradiction (fun t => c15 h h11 t)
  exact c4242 h h11 _x41 _x7 _x37 _x40 _x34 h12 _x35 _x5 _x4 _x3 _x2 _x1
theorem c4309 (_x40 : p true 4 5) (_x35 : p true 2 5) (_x29 : ¬ p true 1 3) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x41 : p true 4 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 2 5 := Classical.byContradiction (fun t => c4305 h t _x5 _x4 _x3 _x2 _x1)
  have h1 : ¬ p true 3 5 := fun t => c4239 h t _x5 _x4 _x3 _x2 _x1
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h1)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : ¬ p false 1 4 := fun t => c102 h _x4 _x2 h0 h2 h3 t
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c9 h h4 t)
  have h6 : ¬ p false 0 6 := fun t => c3956 h t _x5 _x1 _x2 _x4 _x3
  have h7 : p true 0 6 := Classical.byContradiction (fun t => c6 h h6 t)
  have h8 : p true 5 6 := Classical.byContradiction (fun t => c4079 h t _x5 _x4 _x3 _x2 _x1)
  have h9 : ¬ p true 0 1 := fun t => c395 h h7 t h5 _x34 _x35 h8
  have h10 : ¬ p false 1 2 := fun t => c4308 h t _x40 _x35 _x29 _x34 _x37 _x41 _x5 _x4 _x3 _x2 _x1
  have h11 : p true 1 2 := Classical.byContradiction (fun t => c7 h h10 t)
  have h12 : ¬ p true 3 6 := fun t => c775 h h5 h11 _x35 h8 t _x37
  have h13 : ¬ p true 0 4 := fun t => c467 h h7 t h5 h11 _x35 h8
  have h14 : ¬ p true 0 2 := fun t => c431 h h7 t h11 h5 _x40 h8
  have h15 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h12)
  have h16 : p true 2 3 := Classical.byContradiction (fun t => c3695 h h13 h14 h9 h5 h12 t h1 _x29 _x41 _x35 h11)
  have h17 : ¬ p false 1 6 := fun t => c304 h _x2 _x1 t h15 h2 h0
  have h18 : ¬ p true 1 6 := fun t => c835 h t h5 _x37 h16 _x35 h8
  exact c11 h h17 h18
theorem c4310 (_x35 : p true 2 5) (_x29 : ¬ p true 1 3) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x41 : p true 4 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 2 5 := Classical.byContradiction (fun t => c4305 h t _x5 _x4 _x3 _x2 _x1)
  have h1 : ¬ p true 3 5 := fun t => c4239 h t _x5 _x4 _x3 _x2 _x1
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h1)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : ¬ p false 1 4 := fun t => c102 h _x4 _x2 h0 h2 h3 t
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c9 h h4 t)
  have h6 : p true 5 6 := Classical.byContradiction (fun t => c4079 h t _x5 _x4 _x3 _x2 _x1)
  have h7 : ¬ p true 4 5 := fun t => c4309 h t _x35 _x29 _x34 _x37 _x41 _x5 _x4 _x3 _x2 _x1
  have h8 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h7)
  have h9 : ¬ p false 1 2 := fun t => c108 h _x4 _x3 h3 t h0 h8
  have h10 : ¬ p false 2 3 := fun t => c36 h _x4 _x1 h3 t h0 h8
  have h11 : p true 1 2 := Classical.byContradiction (fun t => c7 h h9 t)
  have h12 : p true 2 3 := Classical.byContradiction (fun t => c12 h h10 t)
  have h13 : ¬ p true 3 6 := fun t => c775 h h5 h11 _x35 h6 t _x37
  have h14 : ¬ p true 1 6 := fun t => c835 h t h5 _x37 h12 _x35 h6
  have h15 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h13)
  have h16 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h14)
  exact c304 h _x2 _x1 h16 h15 h2 h0
theorem c4311 (_x18 : ¬ p false 3 6) (_x7 : p false 1 2) (_x8 : p false 1 3) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 2 5 := Classical.byContradiction (fun t => c4305 h t _x5 _x4 _x3 _x2 _x1)
  have h1 : ¬ p false 4 5 := fun t => c108 h _x4 _x3 _x8 _x7 h0 t
  have h2 : ¬ p true 3 5 := fun t => c4239 h t _x5 _x4 _x3 _x2 _x1
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h2)
  have h4 : ¬ p false 3 4 := fun t => c30 h _x4 _x1 _x7 h0 h3 t
  have h5 : ¬ p false 2 4 := fun t => c42 h _x4 _x1 _x8 h3 h0 t
  have h6 : ¬ p false 1 4 := fun t => c102 h _x4 _x2 h0 h3 _x8 t
  have h7 : ¬ p false 0 6 := fun t => c3956 h t _x5 _x1 _x2 _x4 _x3
  have h8 : p false 1 6 := Classical.byContradiction (fun t => c2022 h _x18 h4 h1 h6 t h5 h7 _x8 _x3 _x5 _x7)
  have h9 : ¬ p false 5 6 := fun t => c3960 h h8 h0 _x7 t _x4 _x3 _x2 _x1
  have h10 : ¬ p false 2 6 := fun t => c352 h _x5 _x3 _x8 h8 t h0
  exact c1813 h h6 h5 h4 h1 h7 h10 _x18 h9
theorem c4312 (_x7 : p false 1 2) (_x8 : p false 1 3) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 2 5 := Classical.byContradiction (fun t => c4305 h t _x5 _x4 _x3 _x2 _x1)
  have h1 : ¬ p true 3 5 := fun t => c4239 h t _x5 _x4 _x3 _x2 _x1
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h1)
  have h3 : ¬ p false 2 4 := fun t => c42 h _x4 _x1 _x8 h2 h0 t
  have h4 : ¬ p false 1 4 := fun t => c102 h _x4 _x2 h0 h2 _x8 t
  have h5 : ¬ p false 0 6 := fun t => c3956 h t _x5 _x1 _x2 _x4 _x3
  have h6 : ¬ p false 3 4 := fun t => c30 h _x4 _x1 _x7 h0 h2 t
  have h7 : ¬ p false 4 5 := fun t => c108 h _x4 _x3 _x8 _x7 h0 t
  have h8 : p false 3 6 := Classical.byContradiction (fun t => c4311 h t _x7 _x8 _x5 _x4 _x3 _x2 _x1)
  have h9 : ¬ p false 5 6 := fun t => c268 h _x3 _x1 _x7 h0 t h8
  have h10 : ¬ p false 2 6 := fun t => c282 h _x5 _x1 _x8 h8 t h0
  have h11 : ¬ p false 1 6 := fun t => c366 h _x5 _x3 h8 t _x7 h0
  exact c1815 h h4 h3 h6 h7 h5 h11 h10 h9
theorem c4313 (_x11 : p false 1 6) (_x19 : ¬ p false 4 5) (_x16 : ¬ p false 3 4) (_x18 : ¬ p false 3 6) (_x13 : ¬ p false 2 4) (_x9 : ¬ p false 1 4) (_x8 : p false 1 3) (_x14 : p false 2 5) (_x6 : ¬ p false 0 6) (_x5 : p false 0 5) (_x3 : p false 0 3) (_x2 : p false 0 2) : False := by
  have h0 : ¬ p false 2 6 := fun t => c352 h _x5 _x3 _x8 _x11 t _x14
  have h1 : ¬ p false 5 6 := fun t => c336 h _x3 _x2 _x14 t _x11 _x8
  exact c1813 h _x9 _x13 _x16 _x19 _x6 h0 _x18 h1
theorem c4314 (_x18 : ¬ p false 3 6) (_x40 : p true 4 5) (_x29 : ¬ p true 1 3) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : ¬ p false 1 2 := fun t => c4312 h t h0 _x5 _x4 _x3 _x2 _x1
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h h1 t)
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c4305 h t _x5 _x4 _x3 _x2 _x1)
  have h4 : ¬ p true 3 5 := fun t => c4239 h t _x5 _x4 _x3 _x2 _x1
  have h5 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h4)
  have h6 : ¬ p false 1 4 := fun t => c102 h _x4 _x2 h3 h5 h0 t
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c9 h h6 t)
  have h8 : ¬ p false 2 4 := fun t => c42 h _x4 _x1 h0 h5 h3 t
  have h9 : p true 5 6 := Classical.byContradiction (fun t => c4079 h t _x5 _x4 _x3 _x2 _x1)
  have h10 : ¬ p false 0 6 := fun t => c3956 h t _x5 _x1 _x2 _x4 _x3
  have h11 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h12 : ¬ p true 2 3 := fun t => c753 h h7 h2 t h11 h9 _x40
  have h13 : ¬ p true 1 5 := fun t => c757 h t h2 _x34 _x37 h11 h9
  have h14 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h12)
  have h15 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h13)
  have h16 : ¬ p false 3 4 := fun t => c58 h _x4 _x1 h15 h3 h14 t
  have h17 : ¬ p false 4 5 := fun t => c36 h _x4 _x1 h0 h14 h3 t
  have h18 : ¬ p false 1 6 := fun t => c4313 h t h17 h16 _x18 h8 h6 h0 h3 h10 _x5 _x3 _x2
  have h19 : ¬ p false 5 6 := fun t => c3984 h _x29 h18 h3 h12 _x40 h2 _x34 h11 t h10 _x5 _x4 _x2 _x1
  exact c1814 h h6 h8 h16 h17 h10 h18 _x18 h19
theorem c4315 (_x40 : p true 4 5) (_x29 : ¬ p true 1 3) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x41 : p true 4 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : ¬ p false 1 2 := fun t => c4312 h t h0 _x5 _x4 _x3 _x2 _x1
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h h1 t)
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c4305 h t _x5 _x4 _x3 _x2 _x1)
  have h4 : ¬ p true 3 5 := fun t => c4239 h t _x5 _x4 _x3 _x2 _x1
  have h5 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h4)
  have h6 : ¬ p false 1 4 := fun t => c102 h _x4 _x2 h3 h5 h0 t
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c9 h h6 t)
  have h8 : ¬ p false 2 4 := fun t => c42 h _x4 _x1 h0 h5 h3 t
  have h9 : p true 5 6 := Classical.byContradiction (fun t => c4079 h t _x5 _x4 _x3 _x2 _x1)
  have h10 : ¬ p false 0 6 := fun t => c3956 h t _x5 _x1 _x2 _x4 _x3
  have h11 : p true 0 6 := Classical.byContradiction (fun t => c6 h h10 t)
  have h12 : ¬ p true 0 1 := fun t => c383 h h11 t h2 _x34 _x40 h9
  have h13 : p false 3 6 := Classical.byContradiction (fun t => c4314 h t _x40 _x29 _x34 _x37 _x5 _x4 _x3 _x2 _x1)
  have h14 : ¬ p false 2 6 := fun t => c282 h _x5 _x1 h0 h13 t h3
  have h15 : ¬ p false 1 6 := fun t => c304 h _x2 _x1 t h13 h5 h3
  have h16 : ¬ p false 5 6 := fun t => c284 h _x2 _x1 h0 h13 t h3
  have h17 : p true 2 6 := Classical.byContradiction (fun t => c15 h h14 t)
  have h18 : p true 1 6 := Classical.byContradiction (fun t => c11 h h15 t)
  have h19 : ¬ p true 2 3 := fun t => c743 h h18 h2 t _x37 _x40 h9
  have h20 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h19)
  have h21 : ¬ p false 4 5 := fun t => c36 h _x4 _x1 h0 h20 h3 t
  have h22 : p false 3 4 := Classical.byContradiction (fun t => c1815 h h6 h8 t h21 h10 h15 h14 h16)
  have h23 : ¬ p false 1 5 := fun t => c98 h _x4 _x2 h3 t h0 h22
  have h24 : p true 1 5 := Classical.byContradiction (fun t => c10 h h23 t)
  have h25 : ¬ p true 3 6 := fun t => c757 h h24 h2 _x34 _x37 t h9
  exact c3928 h h12 h24 h17 _x40 _x34 h25 h7 h4 h18 _x41 h9 h2
theorem c4316 (_x39 : p true 3 6) (_x22 : ¬ p true 0 1) (_x31 : ¬ p true 1 5) (_x24 : ¬ p true 0 3) (_x33 : p true 2 3) (_x40 : ¬ p true 4 5) (_x28 : p true 1 2) (_x35 : ¬ p true 2 5) (_x30 : p true 1 4) (_x37 : p true 3 4) (_x38 : ¬ p true 3 5) (_x27 : p true 0 6) : False := by
  have h0 : ¬ p true 0 2 := fun t => c195 h _x27 t _x28 _x30 _x37 _x39
  have h1 : ¬ p true 0 4 := fun t => c251 h _x27 t _x30 _x28 _x33 _x39
  exact c1111 h _x22 h0 _x24 h1 _x31 _x35 _x38 _x40
theorem c4317 (_x29 : ¬ p true 1 3) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x41 : p true 4 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 2 5 := Classical.byContradiction (fun t => c4305 h t _x5 _x4 _x3 _x2 _x1)
  have h1 : ¬ p true 3 5 := fun t => c4239 h t _x5 _x4 _x3 _x2 _x1
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h1)
  have h3 : p true 5 6 := Classical.byContradiction (fun t => c4079 h t _x5 _x4 _x3 _x2 _x1)
  have h4 : ¬ p false 0 6 := fun t => c3956 h t _x5 _x1 _x2 _x4 _x3
  have h5 : p true 0 6 := Classical.byContradiction (fun t => c6 h h4 t)
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h7 : ¬ p false 1 4 := fun t => c102 h _x4 _x2 h0 h2 h6 t
  have h8 : p true 1 4 := Classical.byContradiction (fun t => c9 h h7 t)
  have h9 : ¬ p true 2 5 := fun t => c4310 h t _x29 _x34 _x37 _x41 _x5 _x4 _x3 _x2 _x1
  have h10 : ¬ p false 1 2 := fun t => c4312 h t h6 _x5 _x4 _x3 _x2 _x1
  have h11 : p true 1 2 := Classical.byContradiction (fun t => c7 h h10 t)
  have h12 : ¬ p true 4 5 := fun t => c4315 h t _x29 _x34 _x37 _x41 _x5 _x4 _x3 _x2 _x1
  have h13 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h12)
  have h14 : ¬ p false 2 3 := fun t => c36 h _x4 _x1 h6 t h0 h13
  have h15 : p true 2 3 := Classical.byContradiction (fun t => c12 h h14 t)
  have h16 : ¬ p true 0 3 := fun t => c235 h h5 t h15 h11 h8 _x41
  have h17 : ¬ p true 1 5 := fun t => c745 h t h11 h15 _x37 _x41 h3
  have h18 : ¬ p true 0 1 := fun t => c143 h h5 t h11 h15 _x37 _x41
  have h19 : ¬ p true 3 6 := fun t => c4316 h t h18 h17 h16 h15 h12 h11 h9 h8 _x37 h1 h5
  have h20 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h19)
  have h21 : ¬ p false 1 6 := fun t => c304 h _x2 _x1 t h20 h2 h0
  have h22 : p true 1 6 := Classical.byContradiction (fun t => c11 h h21 t)
  have h23 : ¬ p true 0 4 := fun t => c261 h h5 t _x37 h15 h11 h22
  have h24 : ¬ p true 0 2 := fun t => c207 h h5 t h15 _x37 h8 h22
  exact c1111 h h18 h24 h16 h23 h17 h9 h1 h12
theorem c4318 (_x9 : p false 1 4) (_x40 : p true 4 5) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x20 : ¬ p false 4 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h1 : p true 1 3 := Classical.byContradiction (fun t => c4317 h t _x34 _x37 h0 _x5 _x4 _x3 _x2 _x1)
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c4305 h t _x5 _x4 _x3 _x2 _x1)
  have h3 : ¬ p true 3 5 := fun t => c4239 h t _x5 _x4 _x3 _x2 _x1
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h3)
  have h5 : p true 5 6 := Classical.byContradiction (fun t => c4079 h t _x5 _x4 _x3 _x2 _x1)
  have h6 : ¬ p false 1 2 := fun t => c128 h _x4 _x3 h4 h2 t _x9
  have h7 : ¬ p false 2 4 := fun t => c48 h _x3 _x1 _x9 t h2 h4
  have h8 : ¬ p false 3 4 := fun t => c52 h _x2 _x1 _x9 t h4 h2
  have h9 : ¬ p false 1 3 := fun t => c102 h _x4 _x2 h2 h4 t _x9
  have h10 : p true 1 2 := Classical.byContradiction (fun t => c7 h h6 t)
  have h11 : ¬ p true 2 6 := fun t => c789 h h1 h10 t h5 _x40 _x37
  have h12 : ¬ p true 3 6 := fun t => c761 h h1 h10 _x34 _x40 h5 t
  have h13 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h11)
  have h14 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h12)
  have h15 : ¬ p false 1 6 := fun t => c300 h _x3 _x1 t h13 h2 h4
  exact c4052 h h13 h15 _x20 h8 h9 h7 h6 h2 h14 _x4 _x3 _x1
theorem c4319 (_x8 : p false 1 3) (_x40 : p true 4 5) (_x29 : p true 1 3) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 2 5 := Classical.byContradiction (fun t => c4305 h t _x5 _x4 _x3 _x2 _x1)
  have h1 : p true 5 6 := Classical.byContradiction (fun t => c4079 h t _x5 _x4 _x3 _x2 _x1)
  have h2 : ¬ p false 1 2 := fun t => c4312 h t _x8 _x5 _x4 _x3 _x2 _x1
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h h2 t)
  have h4 : ¬ p true 2 6 := fun t => c789 h _x29 h3 t h1 _x40 _x37
  have h5 : ¬ p true 3 6 := fun t => c761 h _x29 h3 _x34 _x40 h1 t
  have h6 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h4)
  have h7 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h5)
  exact c282 h _x5 _x1 _x8 h7 h6 h0
theorem c4320 (_x11 : p false 1 6) (_x18 : ¬ p false 3 6) (_x9 : ¬ p false 1 4) (_x40 : p true 4 5) (_x29 : p true 1 3) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p true 3 5 := fun t => c4239 h t _x5 _x4 _x3 _x2 _x1
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h0)
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c4305 h t _x5 _x4 _x3 _x2 _x1)
  have h3 : p true 5 6 := Classical.byContradiction (fun t => c4079 h t _x5 _x4 _x3 _x2 _x1)
  have h4 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h5 : ¬ p true 1 2 := fun t => c761 h _x29 t _x34 _x40 h3 h4
  have h6 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h5)
  have h7 : ¬ p false 3 4 := fun t => c30 h _x4 _x1 h6 h2 h1 t
  have h8 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h9 : ¬ p false 0 6 := fun t => c3956 h t _x5 _x1 _x2 _x4 _x3
  have h10 : ¬ p false 5 6 := fun t => c3960 h _x11 h2 h6 t _x4 _x3 _x2 _x1
  have h11 : ¬ p false 2 6 := fun t => c300 h _x3 _x1 _x11 t h2 h1
  have h12 : p true 2 6 := Classical.byContradiction (fun t => c15 h h11 t)
  have h13 : ¬ p true 1 5 := fun t => c805 h t _x29 _x37 _x34 h12 h3
  have h14 : ¬ p true 2 3 := fun t => c801 h h8 _x29 t h12 h3 _x40
  have h15 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h13)
  have h16 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h14)
  have h17 : ¬ p false 2 4 := fun t => c126 h _x4 _x3 h1 h15 h6 t
  have h18 : ¬ p false 4 5 := fun t => c24 h _x4 _x1 h6 h16 h1 t
  exact c1813 h _x9 h17 h7 h18 h9 h11 _x18 h10
theorem c4321 (_x15 : ¬ p false 2 6) (_x19 : ¬ p false 4 5) (_x11 : ¬ p false 1 6) (_x16 : ¬ p false 3 4) (_x7 : p false 1 2) (_x18 : ¬ p false 3 6) (_x9 : ¬ p false 1 4) (_x29 : p true 1 3) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x17 : p false 3 5) (_x42 : p true 5 6) (_x6 : ¬ p false 0 6) (_x4 : p false 0 4) (_x3 : p false 0 3) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c1816 h _x9 t _x16 _x19 _x6 _x11 _x15 _x18)
  have h2 : ¬ p true 1 5 := fun t => c805 h t _x29 _x37 _x34 h0 _x42
  have h3 : ¬ p false 1 5 := fun t => c126 h _x4 _x3 _x17 t _x7 h1
  exact c10 h h3 h2
theorem c4322 (_x18 : ¬ p false 3 6) (_x9 : ¬ p false 1 4) (_x40 : p true 4 5) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x41 : p true 4 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 0 6 := fun t => c3956 h t _x5 _x1 _x2 _x4 _x3
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c6 h h0 t)
  have h2 : p true 1 3 := Classical.byContradiction (fun t => c4317 h t _x34 _x37 _x41 _x5 _x4 _x3 _x2 _x1)
  have h3 : p true 5 6 := Classical.byContradiction (fun t => c4079 h t _x5 _x4 _x3 _x2 _x1)
  have h4 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h5 : ¬ p true 0 3 := fun t => c551 h h1 t h2 h4 _x40 h3
  have h6 : ¬ p true 0 1 := fun t => c503 h h1 t h2 _x37 _x40 h3
  have h7 : p false 2 5 := Classical.byContradiction (fun t => c4305 h t _x5 _x4 _x3 _x2 _x1)
  have h8 : ¬ p true 3 5 := fun t => c4239 h t _x5 _x4 _x3 _x2 _x1
  have h9 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h8)
  have h10 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h11 : ¬ p true 1 2 := fun t => c761 h h2 t _x34 _x40 h3 h10
  have h12 : ¬ p true 2 5 := fun t => c825 h h4 h2 h10 h3 t _x34
  have h13 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h11)
  have h14 : ¬ p false 3 4 := fun t => c30 h _x4 _x1 h13 h7 h9 t
  have h15 : ¬ p false 1 6 := fun t => c4320 h t _x18 _x9 _x40 h2 _x34 _x37 _x5 _x4 _x3 _x2 _x1
  have h16 : p true 1 6 := Classical.byContradiction (fun t => c11 h h15 t)
  have h17 : ¬ p true 2 3 := fun t => c791 h h16 h2 t _x34 _x40 h3
  have h18 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h17)
  have h19 : ¬ p false 4 5 := fun t => c24 h _x4 _x1 h13 h18 h9 t
  have h20 : p false 2 6 := Classical.byContradiction (fun t => c4321 h t h19 h15 h14 h13 _x18 _x9 h2 _x34 _x37 h9 h3 h0 _x4 _x3)
  have h21 : ¬ p false 5 6 := fun t => c272 h _x3 _x1 h13 h20 t h9
  have h22 : p false 2 4 := Classical.byContradiction (fun t => c1814 h _x9 t h14 h19 h0 h15 _x18 h21)
  have h23 : ¬ p false 1 5 := fun t => c126 h _x4 _x3 h9 t h13 h22
  have h24 : p true 1 5 := Classical.byContradiction (fun t => c10 h h23 t)
  have h25 : ¬ p true 2 6 := fun t => c805 h h24 h2 _x37 _x34 t h3
  have h26 : ¬ p true 0 4 := fun t => c595 h h1 t _x37 h2 h24 h3
  exact c3226 h h6 h26 h5 h17 h11 h24 _x37 h25 _x41 h12 h2
theorem c4323 (_x7 : p false 1 2) (_x12 : p false 2 3) (_x11 : ¬ p false 1 6) (_x18 : p false 3 6) (_x9 : ¬ p false 1 4) (_x29 : p true 1 3) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x14 : p false 2 5) (_x17 : p false 3 5) (_x42 : p true 5 6) (_x6 : ¬ p false 0 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 3 4 := fun t => c30 h _x4 _x1 _x7 _x14 _x17 t
  have h1 : ¬ p false 5 6 := fun t => c268 h _x3 _x1 _x7 _x14 t _x18
  have h2 : ¬ p false 2 6 := fun t => c270 h _x5 _x1 _x7 t _x18 _x17
  have h3 : ¬ p false 4 5 := fun t => c24 h _x4 _x1 _x7 _x12 _x17 t
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c1815 h _x9 t h0 h3 _x6 _x11 h2 h1)
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c15 h h2 t)
  have h6 : ¬ p false 1 5 := fun t => c126 h _x4 _x3 _x17 t _x7 h4
  have h7 : ¬ p true 1 5 := fun t => c805 h t _x29 _x37 _x34 h5 _x42
  exact c10 h h6 h7
theorem c4324 (_x40 : p true 4 5) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x20 : ¬ p false 4 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h1 : p true 1 3 := Classical.byContradiction (fun t => c4317 h t _x34 _x37 h0 _x5 _x4 _x3 _x2 _x1)
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c4305 h t _x5 _x4 _x3 _x2 _x1)
  have h3 : ¬ p true 3 5 := fun t => c4239 h t _x5 _x4 _x3 _x2 _x1
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h3)
  have h5 : p true 5 6 := Classical.byContradiction (fun t => c4079 h t _x5 _x4 _x3 _x2 _x1)
  have h6 : ¬ p false 0 6 := fun t => c3956 h t _x5 _x1 _x2 _x4 _x3
  have h7 : ¬ p false 1 4 := fun t => c4318 h t _x40 _x34 _x37 _x20 _x5 _x4 _x3 _x2 _x1
  have h8 : ¬ p false 1 3 := fun t => c4319 h t _x40 h1 _x34 _x37 _x5 _x4 _x3 _x2 _x1
  have h9 : p false 3 6 := Classical.byContradiction (fun t => c4322 h t h7 _x40 _x34 _x37 h0 _x5 _x4 _x3 _x2 _x1)
  have h10 : ¬ p false 1 6 := fun t => c304 h _x2 _x1 t h9 h4 h2
  have h11 : p true 1 6 := Classical.byContradiction (fun t => c11 h h10 t)
  have h12 : ¬ p true 2 3 := fun t => c791 h h11 h1 t _x34 _x40 h5
  have h13 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h12)
  have h14 : ¬ p false 1 2 := fun t => c4323 h t h13 h10 h9 h7 h1 _x34 _x37 h2 h4 h5 h6 _x5 _x4 _x3 _x1
  have h15 : p true 1 2 := Classical.byContradiction (fun t => c7 h h14 t)
  have h16 : ¬ p true 2 6 := fun t => c789 h h1 h15 t h5 _x40 _x37
  have h17 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h16)
  have h18 : ¬ p false 3 4 := fun t => c720 h _x5 _x4 t h9 h17 h2
  have h19 : p false 2 4 := Classical.byContradiction (fun t => c4052 h h17 h10 _x20 h18 h8 t h14 h2 h9 _x4 _x3 _x1)
  exact c712 h _x5 _x4 h19 h17 h9 h4
theorem c4325 (_x28 : p true 1 2) (_x39 : p true 3 6) (_x40 : ¬ p true 4 5) (_x29 : p true 1 3) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x41 : p true 4 6) (_x38 : ¬ p true 3 5) (_x42 : p true 5 6) (_x27 : p true 0 6) : False := by
  have h0 : ¬ p true 2 5 := fun t => c777 h _x29 _x28 t _x42 _x41 _x37
  have h1 : ¬ p true 0 3 := fun t => c227 h _x27 t _x29 _x28 _x34 _x41
  have h2 : ¬ p true 0 2 := fun t => c191 h _x27 t _x28 _x29 _x37 _x41
  have h3 : ¬ p true 1 5 := fun t => c757 h t _x28 _x34 _x37 _x39 _x42
  have h4 : ¬ p true 0 1 := fun t => c147 h _x27 t _x28 _x34 _x37 _x39
  have h5 : ¬ p true 0 4 := fun t => c255 h _x27 t _x34 _x28 _x29 _x39
  exact c1111 h h4 h2 h1 h5 h3 h0 _x38 _x40
theorem c4326 (_x36 : p true 2 6) (_x31 : ¬ p true 1 5) (_x33 : p true 2 3) (_x30 : p true 1 4) (_x35 : ¬ p true 2 5) (_x40 : ¬ p true 4 5) (_x29 : p true 1 3) (_x34 : p true 2 4) (_x41 : p true 4 6) (_x38 : ¬ p true 3 5) (_x27 : p true 0 6) : False := by
  have h0 : ¬ p true 0 1 := fun t => c155 h _x27 t _x29 _x33 _x34 _x41
  have h1 : ¬ p true 0 3 := fun t => c231 h _x27 t _x29 _x30 _x34 _x36
  have h2 : ¬ p true 0 4 := fun t => c253 h _x27 t _x30 _x29 _x33 _x36
  exact c3206 h h0 h2 h1 _x38 _x31 _x30 _x33 _x40 _x41 _x35 _x29
theorem c4327 (_x7 : p false 1 2) (_x40 : ¬ p true 4 5) (_x29 : p true 1 3) (_x34 : p true 2 4) (_x41 : p true 4 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c4305 h t _x5 _x4 _x3 _x2 _x1)
  have h2 : ¬ p true 3 5 := fun t => c4239 h t _x5 _x4 _x3 _x2 _x1
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h2)
  have h4 : p true 5 6 := Classical.byContradiction (fun t => c4079 h t _x5 _x4 _x3 _x2 _x1)
  have h5 : ¬ p false 0 6 := fun t => c3956 h t _x5 _x1 _x2 _x4 _x3
  have h6 : p true 0 6 := Classical.byContradiction (fun t => c6 h h5 t)
  have h7 : ¬ p false 1 4 := fun t => c128 h _x4 _x3 h3 h1 _x7 t
  have h8 : ¬ p true 2 5 := fun t => c4265 h _x7 _x41 h0 t _x5 _x4 _x3 _x2 _x1
  have h9 : ¬ p false 2 3 := fun t => c24 h _x4 _x1 _x7 t h3 h0
  have h10 : p true 1 4 := Classical.byContradiction (fun t => c9 h h7 t)
  have h11 : p true 2 3 := Classical.byContradiction (fun t => c12 h h9 t)
  have h12 : ¬ p true 0 1 := fun t => c155 h h6 t _x29 h11 _x34 _x41
  have h13 : ¬ p true 1 5 := fun t => c793 h t _x29 h11 _x34 _x41 h4
  have h14 : ¬ p true 2 6 := fun t => c4326 h t h13 h11 h10 h8 _x40 _x29 _x34 _x41 h2 h6
  have h15 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h14)
  have h16 : ¬ p false 1 6 := fun t => c300 h _x3 _x1 t h15 h1 h3
  have h17 : p true 1 6 := Classical.byContradiction (fun t => c11 h h16 t)
  have h18 : ¬ p true 0 3 := fun t => c239 h h6 t h11 _x34 h10 h17
  have h19 : ¬ p true 0 4 := fun t => c257 h h6 t _x34 h11 _x29 h17
  exact c3206 h h12 h19 h18 h2 h13 h10 h11 _x40 _x41 h8 _x29
theorem c4328 (_x34 : p true 2 4) (_x37 : p true 3 4) (_x20 : ¬ p false 4 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c4305 h t _x5 _x4 _x3 _x2 _x1)
  have h2 : ¬ p true 3 5 := fun t => c4239 h t _x5 _x4 _x3 _x2 _x1
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h2)
  have h4 : p true 5 6 := Classical.byContradiction (fun t => c4079 h t _x5 _x4 _x3 _x2 _x1)
  have h5 : ¬ p false 0 6 := fun t => c3956 h t _x5 _x1 _x2 _x4 _x3
  have h6 : p true 0 6 := Classical.byContradiction (fun t => c6 h h5 t)
  have h7 : p true 1 3 := Classical.byContradiction (fun t => c4317 h t _x34 _x37 h0 _x5 _x4 _x3 _x2 _x1)
  have h8 : ¬ p true 4 5 := fun t => c4324 h t _x34 _x37 _x20 _x5 _x4 _x3 _x2 _x1
  have h9 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h8)
  have h10 : ¬ p false 1 2 := fun t => c4327 h t h8 h7 _x34 h0 _x5 _x4 _x3 _x2 _x1
  have h11 : p true 1 2 := Classical.byContradiction (fun t => c7 h h10 t)
  have h12 : ¬ p true 2 5 := fun t => c777 h h7 h11 t h4 h0 _x37
  have h13 : ¬ p true 3 6 := fun t => c4325 h h11 t h8 h7 _x34 _x37 h0 h2 h4 h6
  have h14 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h13)
  have h15 : ¬ p false 1 6 := fun t => c304 h _x2 _x1 t h14 h3 h1
  have h16 : ¬ p false 2 6 := fun t => c700 h _x4 _x3 h14 t h1 h9
  have h17 : p true 1 6 := Classical.byContradiction (fun t => c11 h h15 t)
  have h18 : p true 2 6 := Classical.byContradiction (fun t => c15 h h16 t)
  have h19 : ¬ p true 1 5 := fun t => c805 h t h7 _x37 _x34 h18 h4
  have h20 : ¬ p true 0 1 := fun t => c159 h h6 t h7 _x37 _x34 h18
  exact c3892 h h20 h18 h19 h8 _x37 h7 _x34 h2 h17 h0 h12 h11
theorem c4329 (_x11 : p false 1 6) (_x26 : ¬ p true 0 5) (_x7 : p false 1 2) (_x40 : p true 4 5) (_x34 : ¬ p true 2 4) (_x37 : p true 3 4) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 2 5 := Classical.byContradiction (fun t => c4305 h t _x5 _x4 _x3 _x2 _x1)
  have h1 : ¬ p true 3 5 := fun t => c4239 h t _x5 _x4 _x3 _x2 _x1
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h1)
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h4 : ¬ p false 1 3 := fun t => c42 h _x4 _x1 t h2 h0 h3
  have h5 : p true 1 3 := Classical.byContradiction (fun t => c8 h h4 t)
  have h6 : p true 5 6 := Classical.byContradiction (fun t => c4079 h t _x5 _x4 _x3 _x2 _x1)
  have h7 : ¬ p false 0 6 := fun t => c3956 h t _x5 _x1 _x2 _x4 _x3
  have h8 : p true 0 6 := Classical.byContradiction (fun t => c6 h h7 t)
  have h9 : ¬ p false 1 5 := fun t => c126 h _x4 _x3 h2 t _x7 h3
  have h10 : p true 1 5 := Classical.byContradiction (fun t => c10 h h9 t)
  have h11 : ¬ p true 0 4 := fun t => c595 h h8 t _x37 h5 h10 h6
  have h12 : ¬ p true 0 1 := fun t => c503 h h8 t h5 _x37 _x40 h6
  have h13 : ¬ p false 1 4 := fun t => c48 h _x3 _x1 t h3 h0 h2
  have h14 : p true 1 4 := Classical.byContradiction (fun t => c9 h h13 t)
  have h15 : ¬ p false 2 6 := fun t => c300 h _x3 _x1 _x11 t h0 h2
  have h16 : p true 2 6 := Classical.byContradiction (fun t => c15 h h15 t)
  have h17 : ¬ p true 2 5 := fun t => c4241 h _x11 h15 h13 _x7 _x37 _x40 h16 t h2 h7 _x5 _x4 _x3 _x2
  have h18 : ¬ p true 1 2 := fun t => c789 h h5 t h16 h6 _x40 _x37
  exact c4205 h h10 _x26 h17 h12 h11 h18 h14 _x34 _x37 h16 h6 h8
theorem c4330 (_x39 : p true 3 6) (_x36 : ¬ p true 2 6) (_x32 : p true 1 6) (_x26 : ¬ p true 0 5) (_x31 : p true 1 5) (_x24 : ¬ p true 0 3) (_x22 : ¬ p true 0 1) (_x40 : p true 4 5) (_x30 : p true 1 4) (_x29 : p true 1 3) (_x34 : ¬ p true 2 4) (_x37 : p true 3 4) (_x41 : p true 4 6) (_x42 : p true 5 6) : False := by
  have h0 : ¬ p true 2 3 := fun t => c3248 h t _x42 _x32 _x39 _x37 _x31 _x34 _x30 _x40 _x36 _x41 _x29
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c3251 h h0 _x42 _x29 _x32 _x39 _x37 _x31 _x34 _x40 _x36 _x41 t)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c3162 h _x26 _x22 _x24 h0 t _x34 _x39 _x31 _x40 _x36 _x29)
  exact c777 h _x29 h2 h1 _x42 _x41 _x37
theorem c4331 (_x7 : p false 1 2) (_x40 : p true 4 5) (_x34 : ¬ p true 2 4) (_x37 : p true 3 4) (_x41 : p true 4 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p true 3 5 := fun t => c4239 h t _x5 _x4 _x3 _x2 _x1
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h0)
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c4305 h t _x5 _x4 _x3 _x2 _x1)
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h4 : ¬ p false 1 4 := fun t => c48 h _x3 _x1 t h3 h2 h1
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c9 h h4 t)
  have h6 : ¬ p false 0 6 := fun t => c3956 h t _x5 _x1 _x2 _x4 _x3
  have h7 : p true 0 6 := Classical.byContradiction (fun t => c6 h h6 t)
  have h8 : ¬ p false 1 3 := fun t => c42 h _x4 _x1 t h1 h2 h3
  have h9 : p true 1 3 := Classical.byContradiction (fun t => c8 h h8 t)
  have h10 : p true 5 6 := Classical.byContradiction (fun t => c4079 h t _x5 _x4 _x3 _x2 _x1)
  have h11 : ¬ p true 0 3 := fun t => c551 h h7 t h9 h5 _x40 h10
  have h12 : ¬ p true 0 1 := fun t => c503 h h7 t h9 _x37 _x40 h10
  have h13 : ¬ p false 1 5 := fun t => c126 h _x4 _x3 h1 t _x7 h3
  have h14 : p true 1 5 := Classical.byContradiction (fun t => c10 h h13 t)
  have h15 : ¬ p true 0 4 := fun t => c595 h h7 t _x37 h9 h14 h10
  have h16 : ¬ p true 0 5 := fun t => c611 h h7 t h14 h9 _x37 _x41
  have h17 : ¬ p false 1 6 := fun t => c4329 h t h16 _x7 _x40 _x34 _x37 _x5 _x4 _x3 _x2 _x1
  have h18 : p true 1 6 := Classical.byContradiction (fun t => c11 h h17 t)
  have h19 : ¬ p true 2 6 := fun t => c4192 h h14 h15 _x34 h18 _x37 _x40 h9 t h10 h7
  have h20 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h19)
  have h21 : ¬ p true 3 6 := fun t => c4330 h t h19 h18 h16 h14 h11 h12 _x40 h5 h9 _x34 _x37 _x41 h10
  have h22 : ¬ p false 3 6 := fun t => c270 h _x5 _x1 _x7 h20 t h1
  exact c18 h h22 h21
end A5.SevenCert
