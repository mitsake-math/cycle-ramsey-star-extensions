import A5Seven061
namespace A5.SevenCert
variable {p : Coloring} (h : Bad p)
include h
theorem c13609 (_x2 : p false 0 2) (_x4 : p false 0 4) (_x19 : ¬ p false 4 5) (_x12 : p false 2 3) (_x5 : ¬ p false 0 5) (_x24 : p true 0 3) (_x10 : p false 1 5) (_x1 : ¬ p false 0 1) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x27 : p true 0 6) (_x16 : p false 3 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h3 : ¬ p true 2 4 := fun t => c501 h _x27 h1 h2 t h0 _x32
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h3)
  have h5 : ¬ p false 5 6 := fun t => c804 h _x10 _x8 _x16 h4 _x15 t
  have h6 : ¬ p false 1 6 := fun t => c218 h _x4 _x2 _x15 t _x8 _x16
  have h7 : ¬ p false 2 5 := fun t => c98 h _x4 _x2 t _x10 _x8 _x16
  have h8 : p true 2 5 := Classical.byContradiction (fun t => c14 h h7 t)
  have h9 : p false 1 4 := Classical.byContradiction (fun t => c1324 h _x1 _x7 t h6 _x5 h7 _x19 h5)
  have h10 : ¬ p true 3 5 := fun t => c365 h _x27 _x24 t h8 h0 _x32
  have h11 : ¬ p false 3 5 := fun t => c88 h _x4 _x2 _x12 t _x10 h9
  exact c17 h h11 h10
theorem c13610 (_x19 : ¬ p false 4 5) (_x42 : p true 5 6) (_x5 : ¬ p false 0 5) (_x1 : ¬ p false 0 1) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 0 3 := fun t => c13607 h t _x1 _x32 _x15 _x37 _x29 _x7
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c3 h h0 t)
  have h2 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : ¬ p true 2 3 := fun t => c357 h h2 h1 t h3 _x32 _x42
  have h5 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h4)
  have h6 : p false 1 5 := Classical.byContradiction (fun t => c13573 h t _x1 _x32 _x15 _x37 _x29 _x7)
  have h7 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h8 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h9 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h10 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h11 : ¬ p true 2 4 := fun t => c501 h h7 h2 h10 t h3 _x32
  have h12 : ¬ p true 0 4 := fun t => c13608 h t h10 _x42 _x5 h0 h6 _x1 _x32 _x15 h7 _x37 _x29 h3
  have h13 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h12)
  have h14 : ¬ p false 0 2 := fun t => c13609 h t h13 _x19 h5 _x5 h1 h6 _x1 _x32 _x15 h7 h8 h9 _x7
  have h15 : p true 0 2 := Classical.byContradiction (fun t => c2 h h14 t)
  have h16 : ¬ p true 1 4 := fun t => c431 h h7 h15 h3 t h10 _x42
  have h17 : ¬ p true 4 6 := fun t => c439 h h2 h15 h3 _x32 t h10
  exact c13576 h h4 h16 h12 h17 h15 _x42 h11 h2 h6 _x32 _x15 _x29 h3
theorem c13611 (_x42 : p true 5 6) (_x5 : ¬ p false 0 5) (_x1 : ¬ p false 0 1) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h1 : ¬ p false 0 3 := fun t => c13607 h t _x1 _x32 _x15 _x37 _x29 _x7
  have h2 : p true 0 3 := Classical.byContradiction (fun t => c3 h h1 t)
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c13573 h t _x1 _x32 _x15 _x37 _x29 _x7)
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h5 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h8 : ¬ p true 2 3 := fun t => c357 h h0 h2 t h7 _x32 _x42
  have h9 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h8)
  have h10 : p false 4 5 := Classical.byContradiction (fun t => c13610 h t _x42 _x5 _x1 _x32 _x15 _x37 _x29 _x7)
  have h11 : ¬ p false 4 6 := fun t => c798 h h3 h6 h9 _x15 t h10
  have h12 : ¬ p false 1 6 := fun t => c860 h t h3 h10 h5 h9 _x15
  have h13 : p true 4 6 := Classical.byContradiction (fun t => c20 h h11 t)
  have h14 : ¬ p true 2 4 := fun t => c385 h h0 h4 h7 t h13 _x42
  have h15 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h14)
  have h16 : ¬ p false 5 6 := fun t => c804 h h3 h6 h5 h15 _x15 t
  have h17 : ¬ p false 3 6 := fun t => c818 h h3 h6 t _x15 h15 h10
  have h18 : p false 0 4 := Classical.byContradiction (fun t => c12252 h h15 h12 h10 t h5 _x5 h1 _x15 h3 _x1 h11 h6)
  have h19 : p false 0 2 := Classical.byContradiction (fun t => c1128 h _x1 t h1 _x5 h12 h17 h11 h16)
  exact c84 h h18 h19 h9 h6 h3 h10
theorem c13614 (_x25 : p true 0 4) (_x5 : ¬ p false 0 5) (_x1 : ¬ p false 0 1) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c13573 h t _x1 _x32 _x15 _x37 _x29 _x7)
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h5 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h6 : ¬ p true 5 6 := fun t => c13611 h t _x5 _x1 _x32 _x15 _x37 _x29 _x7
  have h7 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h6)
  have h8 : ¬ p false 2 4 := fun t => c804 h h3 h4 h5 t _x15 h7
  have h9 : p true 2 4 := Classical.byContradiction (fun t => c13 h h8 t)
  have h10 : ¬ p true 4 5 := fun t => c501 h h2 h1 t h9 h0 _x32
  have h11 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h10)
  have h12 : ¬ p false 0 3 := fun t => c13607 h t _x1 _x32 _x15 _x37 _x29 _x7
  have h13 : p true 0 3 := Classical.byContradiction (fun t => c3 h h12 t)
  have h14 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h15 : ¬ p true 3 6 := fun t => c247 h _x25 h13 t _x32 h0 h9
  have h16 : ¬ p true 4 6 := fun t => c13585 h _x25 t h6 h11 h1 h3 h14 _x32 _x15 h2 _x37 _x29 h0
  have h17 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h15)
  have h18 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h16)
  have h19 : ¬ p false 2 5 := fun t => c808 h h3 h4 h5 h18 _x15 t
  have h20 : ¬ p false 2 3 := fun t => c798 h h3 h4 t _x15 h18 h11
  have h21 : p false 0 6 := Classical.byContradiction (fun t => c926 h _x1 h12 _x5 t _x7 h20 h8 h19)
  exact c12992 h h17 h20 h12 h3 h19 _x5 _x15 _x1 h11 _x7 h4 h21
theorem c13615 (_x41 : p true 4 6) (_x34 : p true 2 4) (_x42 : ¬ p true 5 6) (_x26 : p true 0 5) (_x24 : p true 0 3) (_x22 : p true 0 1) (_x32 : p true 1 6) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 4 5 := fun t => c501 h _x27 _x26 t _x34 _x28 _x32
  have h1 : ¬ p true 3 6 := fun t => c149 h _x24 _x22 _x28 _x34 _x41 t
  have h2 : ¬ p true 2 3 := fun t => c187 h _x24 _x22 _x32 _x41 _x34 t
  have h3 : ¬ p true 1 5 := fun t => c491 h _x27 _x26 t _x28 _x34 _x41
  have h4 : ¬ p true 2 5 := fun t => c423 h _x26 _x22 _x32 _x41 _x34 t
  exact c1687 h _x29 h2 _x37 h1 h3 h4 h0 _x42
theorem c13616 (_x5 : ¬ p false 0 5) (_x1 : ¬ p false 0 1) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 0 3 := fun t => c13607 h t _x1 _x32 _x15 _x37 _x29 _x7
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c3 h h0 t)
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c13573 h t _x1 _x32 _x15 _x37 _x29 _x7)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h5 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h8 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h9 : ¬ p true 5 6 := fun t => c13611 h t _x5 _x1 _x32 _x15 _x37 _x29 _x7
  have h10 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h9)
  have h11 : ¬ p false 2 4 := fun t => c804 h h2 h6 h5 t _x15 h10
  have h12 : p true 2 4 := Classical.byContradiction (fun t => c13 h h11 t)
  have h13 : ¬ p true 4 5 := fun t => c501 h h4 h8 t h12 h7 _x32
  have h14 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h13)
  have h15 : ¬ p true 0 4 := fun t => c13614 h t _x5 _x1 _x32 _x15 _x37 _x29 _x7
  have h16 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h15)
  have h17 : ¬ p false 0 6 := fun t => c594 h t h16 h5 h6 h2 h10
  have h18 : ¬ p true 4 6 := fun t => c13615 h t h12 h9 h8 h1 h3 _x32 h4 _x37 _x29 h7
  have h19 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h18)
  have h20 : ¬ p false 2 5 := fun t => c808 h h2 h6 h5 h19 _x15 t
  have h21 : ¬ p false 2 3 := fun t => c798 h h2 h6 t _x15 h19 h14
  exact c926 h _x1 h0 _x5 h17 _x7 h21 h11 h20
theorem c13617 (_x40 : p true 4 5) (_x42 : p true 5 6) (_x5 : p false 0 5) (_x24 : p true 0 3) (_x10 : p false 1 5) (_x22 : p true 0 1) (_x32 : p true 1 6) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : ¬ p true 2 4 := fun t => c383 h _x27 _x22 _x28 t _x40 _x42
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h2)
  have h4 : ¬ p false 0 2 := fun t => c94 h _x5 t h3 h0 h1 _x10
  have h5 : p true 0 2 := Classical.byContradiction (fun t => c2 h h4 t)
  have h6 : ¬ p true 1 5 := fun t => c13523 h _x42 _x40 h5 t _x22 _x32 _x27 _x29 _x28
  have h7 : ¬ p true 0 4 := fun t => c441 h t h5 _x28 _x32 _x42 _x40
  have h8 : ¬ p true 1 4 := fun t => c431 h _x27 h5 _x28 t _x40 _x42
  have h9 : ¬ p true 3 5 := fun t => c321 h _x24 h5 _x28 _x32 _x42 t
  have h10 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h7)
  have h11 : ¬ p false 2 3 := fun t => c136 h _x5 h10 h3 t h1 _x10
  have h12 : p true 2 3 := Classical.byContradiction (fun t => c12 h h11 t)
  have h13 : ¬ p true 0 5 := fun t => c357 h t _x24 h12 _x28 _x32 _x42
  have h14 : ¬ p true 2 5 := fun t => c307 h _x24 _x22 _x32 _x42 t h12
  exact c1811 h h7 h8 h2 _x37 h13 h6 h14 h9
theorem c13618 (_x34 : ¬ p true 2 4) (_x19 : p false 4 5) (_x42 : p true 5 6) (_x5 : p false 0 5) (_x3 : ¬ p false 0 3) (_x10 : p false 1 5) (_x1 : ¬ p false 0 1) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x37 : ¬ p true 3 4) (_x8 : p false 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h4 : ¬ p false 0 2 := fun t => c94 h _x5 t h3 h2 _x8 _x10
  have h5 : ¬ p false 5 6 := fun t => c804 h _x10 _x8 h2 h3 _x15 t
  have h6 : ¬ p false 3 6 := fun t => c818 h _x10 _x8 t _x15 h3 _x19
  have h7 : p true 0 2 := Classical.byContradiction (fun t => c2 h h4 t)
  have h8 : p true 3 6 := Classical.byContradiction (fun t => c18 h h6 t)
  have h9 : ¬ p true 3 5 := fun t => c321 h h0 h7 _x28 _x32 _x42 t
  have h10 : ¬ p true 2 5 := fun t => c269 h h0 h1 _x28 t _x42 h8
  have h11 : ¬ p true 1 5 := fun t => c317 h h0 h7 _x28 t _x42 h8
  have h12 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h9)
  have h13 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h10)
  have h14 : ¬ p false 1 6 := fun t => c856 h t _x10 h12 h2 h3 _x15
  have h15 : ¬ p false 4 6 := fun t => c808 h _x10 _x8 h2 t _x15 h13
  have h16 : p true 4 6 := Classical.byContradiction (fun t => c20 h h15 t)
  have h17 : p false 0 4 := Classical.byContradiction (fun t => c1133 h _x1 h4 _x3 t h14 h6 h15 h5)
  have h18 : ¬ p true 1 4 := fun t => c197 h h0 h7 _x28 t h16 h8
  have h19 : ¬ p false 2 3 := fun t => c136 h _x5 h17 h3 t _x8 _x10
  have h20 : p true 2 3 := Classical.byContradiction (fun t => c12 h h19 t)
  have h21 : ¬ p true 0 4 := fun t => c145 h t h1 _x28 h20 h8 h16
  have h22 : ¬ p true 0 5 := fun t => c357 h t h0 h20 _x28 _x32 _x42
  exact c1811 h h21 h18 _x34 _x37 h22 h11 h10 h9
theorem c13619 (_x25 : p true 0 4) (_x34 : p true 2 4) (_x40 : ¬ p true 4 5) (_x42 : p true 5 6) (_x24 : p true 0 3) (_x10 : p false 1 5) (_x22 : p true 0 1) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : ¬ p true 0 5 := fun t => c477 h t _x25 _x34 _x28 _x32 _x42
  have h3 : ¬ p true 2 5 := fun t => c427 h _x25 _x22 _x32 _x42 t _x34
  have h4 : ¬ p true 1 5 := fun t => c475 h _x27 _x25 _x34 _x28 t _x42
  have h5 : ¬ p true 3 6 := fun t => c13591 h _x25 t _x34 _x42 _x40 _x22 _x32 _x27 _x37 _x29 _x28
  have h6 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h3)
  have h7 : p true 2 3 := Classical.byContradiction (fun t => c1691 h _x29 t _x37 h5 h2 h4 h3 _x40)
  have h8 : ¬ p false 4 6 := fun t => c808 h _x10 h1 h0 t _x15 h6
  have h9 : ¬ p true 4 6 := fun t => c187 h _x24 _x22 _x32 t _x34 h7
  exact c20 h h8 h9
theorem c13621 (_x20 : ¬ p false 4 6) (_x4 : p false 0 4) (_x34 : p true 2 4) (_x19 : p false 4 5) (_x5 : p false 0 5) (_x24 : p true 0 3) (_x10 : p false 1 5) (_x22 : p true 0 1) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x16 : p false 3 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h2 : ¬ p true 3 6 := fun t => c149 h _x24 _x22 h0 _x34 h1 t
  have h3 : ¬ p true 2 3 := fun t => c187 h _x24 _x22 _x32 h1 _x34 t
  have h4 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h2)
  have h5 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h3)
  have h6 : ¬ p false 0 2 := fun t => c658 h _x5 t _x15 h4 _x16 _x19
  have h7 : ¬ p false 2 4 := fun t => c818 h _x10 _x8 h4 _x15 t _x19
  have h8 : ¬ p false 1 6 := fun t => c600 h _x5 _x4 _x16 h4 t _x10
  have h9 : ¬ p false 2 5 := fun t => c720 h _x5 _x4 _x16 h4 _x15 t
  have h10 : ¬ p false 0 6 := fun t => c602 h t _x4 _x19 _x10 _x8 h4
  have h11 : ¬ p false 5 6 := fun t => c716 h _x5 _x4 _x16 h5 _x15 t
  exact c1574 h h6 _x7 h7 h9 h10 h8 _x20 h11
theorem c13622 (_x42 : p true 5 6) (_x1 : ¬ p false 0 1) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 0 5 := Classical.byContradiction (fun t => c13616 h t _x1 _x32 _x15 _x37 _x29 _x7)
  have h1 : ¬ p false 0 3 := fun t => c13607 h t _x1 _x32 _x15 _x37 _x29 _x7
  have h2 : p true 0 3 := Classical.byContradiction (fun t => c3 h h1 t)
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c13573 h t _x1 _x32 _x15 _x37 _x29 _x7)
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h5 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h6 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h8 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h9 : ¬ p true 4 5 := fun t => c13617 h t _x42 h0 h2 h3 h4 _x32 h5 _x37 _x29 h8
  have h10 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h9)
  have h11 : p true 2 4 := Classical.byContradiction (fun t => c13618 h t h10 _x42 h0 h1 h3 _x1 _x32 _x15 _x37 h7 h8)
  have h12 : ¬ p true 0 4 := fun t => c13619 h t h11 h9 _x42 h2 h3 h4 _x32 _x15 h5 _x37 _x29 h8
  have h13 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h12)
  have h14 : p false 4 6 := Classical.byContradiction (fun t => c13621 h t h13 h11 h10 h0 h2 h3 h4 _x32 _x15 h6 h7 _x7)
  have h15 : ¬ p false 2 5 := fun t => c808 h h3 h7 h6 h14 _x15 t
  have h16 : ¬ p false 2 3 := fun t => c798 h h3 h7 t _x15 h14 h10
  have h17 : p true 2 5 := Classical.byContradiction (fun t => c14 h h15 t)
  have h18 : p true 2 3 := Classical.byContradiction (fun t => c12 h h16 t)
  exact c307 h h2 h4 _x32 _x42 h17 h18
theorem c13623 (_x25 : p true 0 4) (_x40 : p true 4 5) (_x42 : ¬ p true 5 6) (_x5 : p false 0 5) (_x24 : p true 0 3) (_x10 : p false 1 5) (_x22 : p true 0 1) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h2 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h3 : ¬ p false 2 4 := fun t => c804 h _x10 h0 h1 t _x15 h2
  have h4 : p true 2 4 := Classical.byContradiction (fun t => c13 h h3 t)
  have h5 : p true 1 5 := Classical.byContradiction (fun t => c13589 h _x25 t _x42 _x40 _x10 _x22 _x32 _x15 _x27 _x37 _x29 _x28)
  have h6 : ¬ p true 3 6 := fun t => c247 h _x25 _x24 t _x32 _x28 h4
  have h7 : ¬ p true 0 2 := fun t => c447 h _x27 t h4 _x40 h5 _x32
  have h8 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h6)
  have h9 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h7)
  exact c342 h _x5 h9 _x15 h8 h0 _x10
theorem c13624 (_x40 : p true 4 5) (_x42 : ¬ p true 5 6) (_x5 : p false 0 5) (_x24 : p true 0 3) (_x10 : p false 1 5) (_x22 : p true 0 1) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h2 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h3 : ¬ p false 2 4 := fun t => c804 h _x10 h0 h1 t _x15 h2
  have h4 : p true 2 4 := Classical.byContradiction (fun t => c13 h h3 t)
  have h5 : ¬ p true 0 5 := fun t => c501 h _x27 t _x40 h4 _x28 _x32
  have h6 : ¬ p true 3 5 := fun t => c29 h _x24 _x22 _x28 h4 _x40 t
  have h7 : ¬ p true 0 4 := fun t => c13623 h t _x40 _x42 _x5 _x24 _x10 _x22 _x32 _x15 _x27 _x37 _x29 _x28
  have h8 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h7)
  have h9 : ¬ p false 2 3 := fun t => c716 h _x5 h8 h1 t _x15 h2
  have h10 : p true 2 3 := Classical.byContradiction (fun t => c12 h h9 t)
  have h11 : ¬ p true 4 6 := fun t => c187 h _x24 _x22 _x32 t h4 h10
  have h12 : ¬ p true 1 4 := fun t => c239 h _x27 _x24 h10 h4 t _x32
  have h13 : ¬ p true 1 5 := fun t => c67 h _x24 _x22 t _x40 h4 h10
  exact c1799 h h7 h12 _x37 h11 h5 h13 h6 _x42
theorem c13625 (_x33 : ¬ p true 2 3) (_x39 : ¬ p true 3 6) (_x25 : p true 0 4) (_x40 : ¬ p true 4 5) (_x42 : ¬ p true 5 6) (_x10 : p false 1 5) (_x22 : p true 0 1) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h3 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h4 : ¬ p false 2 4 := fun t => c804 h _x10 h1 h2 t _x15 h3
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c13 h h4 t)
  have h6 : ¬ p true 0 5 := fun t => c13582 h _x33 _x25 _x42 h0 t _x10 _x22 _x32 _x15 _x27 _x37 _x29 _x28
  have h7 : p true 2 5 := Classical.byContradiction (fun t => c1688 h _x29 _x33 _x37 _x39 h6 t _x40 _x42)
  have h8 : p true 1 5 := Classical.byContradiction (fun t => c1689 h _x29 _x33 _x37 _x39 h6 t _x40 _x42)
  exact c479 h _x27 _x25 h5 h7 h8 _x32
theorem c13626 (_x25 : p true 0 4) (_x1 : ¬ p false 0 1) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c13573 h t _x1 _x32 _x15 _x37 _x29 _x7)
  have h4 : ¬ p false 0 3 := fun t => c13607 h t _x1 _x32 _x15 _x37 _x29 _x7
  have h5 : p true 0 3 := Classical.byContradiction (fun t => c3 h h4 t)
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c13616 h t _x1 _x32 _x15 _x37 _x29 _x7)
  have h7 : ¬ p true 5 6 := fun t => c13622 h t _x1 _x32 _x15 _x37 _x29 _x7
  have h8 : ¬ p true 4 5 := fun t => c13624 h t h7 h6 h5 h3 h2 _x32 _x15 h1 _x37 _x29 h0
  have h9 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h8)
  have h10 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h11 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h12 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h7)
  have h13 : ¬ p false 2 4 := fun t => c804 h h3 h10 h11 t _x15 h12
  have h14 : p true 2 4 := Classical.byContradiction (fun t => c13 h h13 t)
  have h15 : ¬ p true 3 6 := fun t => c247 h _x25 h5 t _x32 h0 h14
  have h16 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h15)
  have h17 : p true 2 3 := Classical.byContradiction (fun t => c13625 h t h15 _x25 h8 h7 h3 h2 _x32 _x15 h1 _x37 _x29 h0)
  have h18 : ¬ p true 4 6 := fun t => c187 h h5 h2 _x32 t h14 h17
  have h19 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h18)
  have h20 : ¬ p false 2 5 := fun t => c808 h h3 h10 h11 h19 _x15 t
  have h21 : ¬ p false 2 3 := fun t => c798 h h3 h10 t _x15 h19 h9
  have h22 : ¬ p false 0 6 := fun t => c610 h t h6 h3 h10 h11 h19
  have h23 : ¬ p false 0 4 := fun t => c608 h h6 t h19 h16 h10 h3
  exact c931 h _x1 h4 h23 h22 _x7 h21 h13 h20
theorem c13627 (_x1 : ¬ p false 0 1) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h5 : p false 1 5 := Classical.byContradiction (fun t => c13573 h t _x1 _x32 _x15 _x37 _x29 _x7)
  have h6 : ¬ p false 0 3 := fun t => c13607 h t _x1 _x32 _x15 _x37 _x29 _x7
  have h7 : p true 0 3 := Classical.byContradiction (fun t => c3 h h6 t)
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c13616 h t _x1 _x32 _x15 _x37 _x29 _x7)
  have h9 : ¬ p true 5 6 := fun t => c13622 h t _x1 _x32 _x15 _x37 _x29 _x7
  have h10 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h9)
  have h11 : ¬ p false 2 4 := fun t => c804 h h5 h2 h1 t _x15 h10
  have h12 : p true 2 4 := Classical.byContradiction (fun t => c13 h h11 t)
  have h13 : ¬ p true 4 5 := fun t => c13624 h t h9 h8 h7 h5 h4 _x32 _x15 h0 _x37 _x29 h3
  have h14 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h13)
  have h15 : ¬ p true 0 4 := fun t => c13626 h t _x1 _x32 _x15 _x37 _x29 _x7
  have h16 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h15)
  have h17 : p false 4 6 := Classical.byContradiction (fun t => c13621 h t h16 h12 h14 h8 h7 h5 h4 _x32 _x15 h1 h2 _x7)
  have h18 : ¬ p false 2 3 := fun t => c716 h h8 h16 h1 t _x15 h10
  have h19 : ¬ p false 2 5 := fun t => c808 h h5 h2 h1 h17 _x15 t
  have h20 : ¬ p false 3 6 := fun t => c608 h h8 h16 h17 t h2 h5
  have h21 : p true 2 3 := Classical.byContradiction (fun t => c12 h h18 t)
  have h22 : p true 2 5 := Classical.byContradiction (fun t => c14 h h19 t)
  have h23 : p true 3 6 := Classical.byContradiction (fun t => c18 h h20 t)
  have h24 : ¬ p true 4 6 := fun t => c187 h h7 h4 _x32 t h12 h21
  have h25 : ¬ p true 1 4 := fun t => c239 h h0 h7 h21 h12 t _x32
  have h26 : ¬ p true 1 5 := fun t => c359 h h0 h7 h21 h22 t _x32
  have h27 : ¬ p true 3 5 := fun t => c365 h h0 h7 t h22 h3 _x32
  have h28 : ¬ p true 0 5 := fun t => c303 h t h4 _x32 h23 h21 h22
  exact c1799 h h15 h25 _x37 h24 h28 h26 h27 h9
theorem c13629 (_x9 : p false 1 4) (_x14 : p false 2 5) (_x20 : ¬ p false 4 6) (_x2 : p false 0 2) (_x6 : ¬ p false 0 6) (_x13 : p false 2 4) (_x19 : ¬ p false 4 5) (_x10 : ¬ p false 1 5) (_x5 : ¬ p false 0 5) (_x3 : p false 0 3) (_x1 : p false 0 1) (_x15 : p false 2 6) (_x16 : p false 3 4) : False := by
  have h0 : ¬ p false 1 6 := fun t => c180 h _x3 _x1 t _x15 _x13 _x16
  have h1 : ¬ p false 3 5 := fun t => c52 h _x2 _x1 _x9 _x16 t _x14
  have h2 : ¬ p false 3 6 := fun t => c168 h _x3 _x1 _x9 _x13 _x15 t
  exact c1874 h _x5 _x10 h1 _x19 _x6 h0 h2 _x20
theorem c13630 (_x25 : p true 0 4) (_x19 : ¬ p false 4 5) (_x42 : p true 5 6) (_x10 : ¬ p false 1 5) (_x5 : ¬ p false 0 5) (_x3 : p false 0 3) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c13627 h t _x32 _x15 _x37 _x29 _x7)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h5 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h6 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h7 : ¬ p true 2 4 := fun t => c501 h h5 h4 h6 t h3 _x32
  have h8 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h7)
  have h9 : ¬ p false 0 6 := fun t => c158 h t h2 h1 h0 h8 _x15
  have h10 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h11 : ¬ p true 0 2 := fun t => c441 h _x25 t h3 _x32 _x42 h6
  have h12 : p false 0 2 := Classical.byContradiction (fun t => c13517 h _x25 _x5 _x3 h6 t _x10 _x32 _x15 h5 h0 h1 _x7)
  have h13 : ¬ p true 2 5 := fun t => c485 h h5 _x25 h6 t h3 _x32
  have h14 : ¬ p true 2 6 := fun t => c483 h h5 _x25 h6 h10 h3 t
  have h15 : ¬ p false 4 6 := fun t => c160 h h12 h2 h1 h0 t _x15
  have h16 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h13)
  have h17 : p true 4 6 := Classical.byContradiction (fun t => c20 h h15 t)
  have h18 : ¬ p false 1 4 := fun t => c13629 h t h16 h15 h12 h9 h8 _x19 _x10 _x5 _x3 h2 _x15 h0
  have h19 : p true 1 4 := Classical.byContradiction (fun t => c9 h h18 t)
  have h20 : p true 0 3 := Classical.byContradiction (fun t => c13491 h h11 h14 h13 h19 t h7 _x25 h4 _x32 _x37 _x29)
  have h21 : ¬ p true 3 6 := fun t => c581 h _x25 h20 t _x32 h10 h6
  have h22 : ¬ p true 3 5 := fun t => c573 h _x25 h20 t h10 _x32 h17
  exact c1442 h h11 h7 h13 h14 _x29 _x37 h22 h21
theorem c13631 (_x19 : ¬ p false 4 5) (_x42 : p true 5 6) (_x10 : ¬ p false 1 5) (_x5 : ¬ p false 0 5) (_x3 : p false 0 3) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c13627 h t _x32 _x15 _x37 _x29 _x7)
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h6 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h7 : ¬ p true 2 4 := fun t => c501 h h3 h1 h6 t h5 _x32
  have h8 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h7)
  have h9 : ¬ p true 0 4 := fun t => c13630 h t _x19 _x42 _x10 _x5 _x3 _x32 _x15 _x37 _x29 _x7
  have h10 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h9)
  have h11 : ¬ p false 3 6 := fun t => c162 h h10 h2 h4 t _x15 h8
  have h12 : ¬ p false 0 2 := fun t => c4881 h h10 _x3 h2 t
  have h13 : p true 3 6 := Classical.byContradiction (fun t => c18 h h11 t)
  have h14 : p true 0 2 := Classical.byContradiction (fun t => c2 h h12 t)
  have h15 : ¬ p true 0 3 := fun t => c317 h t h14 h5 h0 _x42 h13
  have h16 : ¬ p true 3 5 := fun t => c319 h h1 h14 h5 _x32 h13 t
  have h17 : ¬ p true 2 3 := fun t => c371 h h3 h1 h0 h5 t h13
  have h18 : ¬ p true 1 4 := fun t => c431 h h3 h14 h5 t h6 _x42
  have h19 : ¬ p true 4 6 := fun t => c439 h h1 h14 h5 _x32 t h6
  exact c1660 h h15 _x29 h17 h16 h9 h18 h7 h19
theorem c13632 (_x33 : ¬ p true 2 3) (_x24 : ¬ p true 0 3) (_x25 : p true 0 4) (_x42 : p true 5 6) (_x10 : ¬ p false 1 5) (_x5 : ¬ p false 0 5) (_x3 : p false 0 3) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c13631 h t _x42 _x10 _x5 _x3 _x32 _x15 _x37 _x29 _x7)
  have h6 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h7 : ¬ p false 0 2 := fun t => c13494 h _x25 h4 _x3 h5 t h6 _x32 _x15 h2 _x37 _x29 h3
  have h8 : ¬ p true 4 5 := fun t => c13517 h _x25 _x5 _x3 t h7 _x10 _x32 _x15 h2 h1 h0 _x7
  have h9 : p true 0 2 := Classical.byContradiction (fun t => c2 h h7 t)
  have h10 : p true 3 6 := Classical.byContradiction (fun t => c13533 h _x33 _x25 _x24 t _x42 _x5 h8 _x3 h5 h7 _x10 _x32 _x15 _x37 _x29 _x7)
  have h11 : p true 3 5 := Classical.byContradiction (fun t => c13541 h _x25 t _x33 _x24 _x42 _x5 h8 _x3 h5 h7 _x10 _x15 h2 _x29 _x7)
  exact c319 h h4 h9 h3 _x32 h10 h11
theorem c13633 (_x18 : p false 3 6) (_x6 : ¬ p false 0 6) (_x11 : ¬ p false 1 6) (_x13 : p false 2 4) (_x2 : ¬ p false 0 2) (_x10 : ¬ p false 1 5) (_x5 : ¬ p false 0 5) (_x3 : p false 0 3) (_x1 : p false 0 1) (_x15 : p false 2 6) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 0 4 := fun t => c162 h t _x1 _x8 _x18 _x15 _x13
  have h1 : ¬ p false 1 4 := fun t => c168 h _x3 _x1 t _x13 _x15 _x18
  exact c868 h _x2 h0 _x5 _x6 _x7 h1 _x10 _x11
theorem c13634 (_x25 : p true 0 4) (_x42 : p true 5 6) (_x10 : ¬ p false 1 5) (_x5 : ¬ p false 0 5) (_x3 : p false 0 3) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c13631 h t _x42 _x10 _x5 _x3 _x32 _x15 _x37 _x29 _x7)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h2 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c13627 h t _x32 _x15 _x37 _x29 _x7)
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h5 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h8 : ¬ p true 2 4 := fun t => c477 h h2 _x25 t h7 _x32 _x42
  have h9 : ¬ p false 0 2 := fun t => c13494 h _x25 h2 _x3 h0 t h1 _x32 _x15 h4 _x37 _x29 h7
  have h10 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h8)
  have h11 : p true 0 2 := Classical.byContradiction (fun t => c2 h h9 t)
  have h12 : ¬ p false 1 6 := fun t => c180 h _x3 h3 t _x15 h10 h5
  have h13 : ¬ p false 0 6 := fun t => c158 h t h3 h6 h5 h10 _x15
  have h14 : ¬ p false 3 6 := fun t => c13633 h t h13 h12 h10 h9 _x10 _x5 _x3 h3 _x15 h6 _x7
  have h15 : p true 3 6 := Classical.byContradiction (fun t => c18 h h14 t)
  have h16 : ¬ p true 0 3 := fun t => c317 h t h11 h7 h1 _x42 h15
  have h17 : ¬ p true 2 3 := fun t => c371 h h4 h2 h1 h7 t h15
  exact c13632 h h17 h16 _x25 _x42 _x10 _x5 _x3 _x32 _x15 _x37 _x29 _x7
theorem c13635 (_x13 : p false 2 4) (_x23 : p true 0 2) (_x25 : ¬ p true 0 4) (_x42 : p true 5 6) (_x31 : p true 1 5) (_x26 : p true 0 5) (_x1 : p false 0 1) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : ¬ p false 3 6 := fun t => c162 h h0 _x1 h1 t _x15 _x13
  have h3 : p true 3 6 := Classical.byContradiction (fun t => c18 h h2 t)
  have h4 : ¬ p true 0 3 := fun t => c317 h t _x23 _x28 _x31 _x42 h3
  have h5 : ¬ p true 3 5 := fun t => c319 h _x26 _x23 _x28 _x32 h3 t
  have h6 : ¬ p true 2 3 := fun t => c371 h _x27 _x26 _x31 _x28 t h3
  have h7 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h5)
  have h8 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h6)
  have h9 : ¬ p false 2 5 := fun t => c42 h h0 _x1 h1 h7 t _x13
  have h10 : ¬ p false 4 6 := fun t => c156 h h0 _x1 h1 h8 _x15 t
  have h11 : p true 2 5 := Classical.byContradiction (fun t => c14 h h9 t)
  have h12 : p true 4 6 := Classical.byContradiction (fun t => c20 h h10 t)
  have h13 : ¬ p true 1 4 := fun t => c495 h _x27 _x26 h11 _x28 t h12
  exact c12455 h _x32 h13 h4 _x26 h3 _x25 _x23 _x31 h12 _x28 _x29
theorem c13636 (_x42 : p true 5 6) (_x10 : ¬ p false 1 5) (_x5 : ¬ p false 0 5) (_x3 : p false 0 3) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c13627 h t _x32 _x15 _x37 _x29 _x7)
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h6 : ¬ p true 0 4 := fun t => c13634 h t _x42 _x10 _x5 _x3 _x32 _x15 _x37 _x29 _x7
  have h7 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h6)
  have h8 : ¬ p false 0 2 := fun t => c4881 h h7 _x3 h2 t
  have h9 : p true 0 2 := Classical.byContradiction (fun t => c2 h h8 t)
  have h10 : ¬ p false 2 4 := fun t => c13635 h t h9 h6 _x42 h0 h1 h2 _x32 _x15 h3 _x29 h5
  have h11 : p true 2 4 := Classical.byContradiction (fun t => c13 h h10 t)
  have h12 : ¬ p true 4 5 := fun t => c501 h h3 h1 t h11 h5 _x32
  have h13 : ¬ p true 4 6 := fun t => c13338 h t h5 h0 h11 h1 _x32 _x42 _x37
  have h14 : ¬ p true 1 4 := fun t => c445 h h1 h9 h11 t _x32 _x42
  have h15 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h13)
  have h16 : ¬ p false 2 3 := fun t => c156 h h7 h2 h4 t _x15 h15
  have h17 : p true 2 3 := Classical.byContradiction (fun t => c12 h h16 t)
  have h18 : ¬ p true 0 3 := fun t => c355 h h3 t h17 h5 h0 _x42
  have h19 : ¬ p true 3 5 := fun t => c381 h h3 h1 t h17 h5 _x32
  have h20 : ¬ p true 3 6 := fun t => c371 h h3 h1 h0 h5 h17 t
  exact c1649 h h18 _x29 h19 h20 h6 h14 h12 h13
theorem c13637 (_x19 : ¬ p false 4 5) (_x25 : p true 0 4) (_x21 : p false 5 6) (_x10 : ¬ p false 1 5) (_x5 : ¬ p false 0 5) (_x3 : p false 0 3) (_x1 : p false 0 1) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x27 : p true 0 6) (_x16 : p false 3 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h3 : ¬ p true 2 4 := fun t => c501 h _x27 h0 h2 t h1 _x32
  have h4 : p false 0 2 := Classical.byContradiction (fun t => c13517 h _x25 _x5 _x3 h2 t _x10 _x32 _x15 _x27 _x16 _x8 _x7)
  have h5 : ¬ p true 2 5 := fun t => c485 h _x27 _x25 h2 t h1 _x32
  have h6 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h3)
  have h7 : ¬ p false 4 6 := fun t => c160 h h4 _x1 _x8 _x16 t _x15
  have h8 : ¬ p false 3 5 := fun t => c280 h h4 _x1 _x8 t _x21 _x15
  have h9 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h5)
  have h10 : ¬ p false 1 6 := fun t => c180 h _x3 _x1 t _x15 h6 _x16
  have h11 : ¬ p false 0 6 := fun t => c158 h t _x1 _x8 _x16 h6 _x15
  have h12 : p false 3 6 := Classical.byContradiction (fun t => c1874 h _x5 _x10 h8 _x19 h11 h10 t h7)
  exact c284 h h4 _x1 _x8 h12 _x21 h9
theorem c13638 (_x25 : p true 0 4) (_x21 : p false 5 6) (_x10 : ¬ p false 1 5) (_x5 : ¬ p false 0 5) (_x3 : p false 0 3) (_x1 : p false 0 1) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x27 : p true 0 6) (_x16 : p false 3 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c13637 h t _x25 _x21 _x10 _x5 _x3 _x1 _x32 _x15 _x27 _x16 _x8 _x7)
  have h4 : ¬ p false 0 6 := fun t => c502 h t _x1 _x8 _x16 h3 _x21
  have h5 : ¬ p false 1 6 := fun t => c548 h _x3 _x1 t _x21 h3 _x16
  have h6 : ¬ p false 0 2 := fun t => c668 h _x3 t _x15 _x21 h3 _x16
  have h7 : ¬ p false 3 6 := fun t => c13548 h _x25 t _x21 _x5 _x3 h3 h6 _x10 _x32 _x15 _x27 _x16 _x8 _x7
  have h8 : p true 3 6 := Classical.byContradiction (fun t => c18 h h7 t)
  have h9 : ¬ p true 2 3 := fun t => c371 h _x27 h1 h0 h2 t h8
  have h10 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h9)
  have h11 : ¬ p false 0 4 := fun t => c680 h t _x3 h10 _x15 _x21 h3
  have h12 : ¬ p false 1 4 := fun t => c800 h t _x8 h10 _x15 _x21 h3
  exact c868 h h6 h11 _x5 h4 _x7 h12 _x10 h5
theorem c13639 (_x13 : p false 2 4) (_x4 : p false 0 4) (_x21 : p false 5 6) (_x26 : p true 0 5) (_x3 : p false 0 3) (_x1 : p false 0 1) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x8 : p false 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p false 0 2 := fun t => c4881 h _x4 _x3 _x1 t
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c2 h h0 t)
  have h2 : ¬ p false 3 6 := fun t => c162 h _x4 _x1 _x8 t _x15 _x13
  have h3 : ¬ p false 3 5 := fun t => c696 h _x4 _x3 t _x21 _x15 _x13
  have h4 : p true 3 6 := Classical.byContradiction (fun t => c18 h h2 t)
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17 h h3 t)
  exact c319 h _x26 h1 _x28 _x32 h4 h5
theorem c13640 (_x10 : ¬ p false 1 5) (_x5 : ¬ p false 0 5) (_x3 : p false 0 3) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c13627 h t _x32 _x15 _x37 _x29 _x7)
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h6 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h7 : ¬ p true 5 6 := fun t => c13636 h t _x10 _x5 _x3 _x32 _x15 _x37 _x29 _x7
  have h8 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h7)
  have h9 : ¬ p true 0 4 := fun t => c13638 h t h8 _x10 _x5 _x3 h1 _x32 _x15 h2 h3 h4 _x7
  have h10 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h9)
  have h11 : ¬ p false 0 2 := fun t => c4881 h h10 _x3 h1 t
  have h12 : ¬ p false 2 4 := fun t => c13639 h t h10 h8 h0 _x3 h1 _x32 _x15 h4 h5
  have h13 : p true 2 4 := Classical.byContradiction (fun t => c13 h h12 t)
  have h14 : ¬ p true 4 5 := fun t => c501 h h2 h0 t h13 h5 _x32
  have h15 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h14)
  have h16 : p true 3 6 := Classical.byContradiction (fun t => c13549 h t h8 _x5 h14 _x3 h15 h11 _x10 _x32 _x15 _x37 _x29 _x7)
  have h17 : ¬ p false 2 3 := fun t => c680 h h10 _x3 t _x15 h8 h15
  have h18 : ¬ p true 2 3 := fun t => c371 h h2 h0 h6 h5 t h16
  exact c12 h h17 h18
theorem c13641 (_x25 : p true 0 4) (_x42 : p true 5 6) (_x10 : p false 1 5) (_x26 : p true 0 5) (_x3 : p false 0 3) (_x1 : p false 0 1) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x27 : p true 0 6) (_x16 : p false 3 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : ¬ p true 2 4 := fun t => c477 h _x26 _x25 t h0 _x32 _x42
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h1)
  have h3 : ¬ p false 1 6 := fun t => c180 h _x3 _x1 t _x15 h2 _x16
  have h4 : ¬ p false 0 6 := fun t => c158 h t _x1 _x8 _x16 h2 _x15
  have h5 : ¬ p false 5 6 := fun t => c804 h _x10 _x8 _x16 h2 _x15 t
  have h6 : ¬ p false 2 5 := fun t => c60 h _x3 _x1 _x10 t h2 _x16
  have h7 : p true 2 5 := Classical.byContradiction (fun t => c14 h h6 t)
  have h8 : ¬ p true 4 5 := fun t => c485 h _x27 _x25 t h7 h0 _x32
  have h9 : ¬ p false 0 2 := fun t => c13493 h h7 _x25 _x26 _x42 _x3 t _x32 _x15 _x27 _x8 h0
  have h10 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h8)
  have h11 : ¬ p false 3 6 := fun t => c818 h _x10 _x8 t _x15 h2 h10
  have h12 : ¬ p false 2 3 := fun t => c66 h _x3 _x1 _x10 h10 h2 t
  exact c1580 h h9 _x7 h12 h6 h4 h3 h11 h5
theorem c13642 (_x40 : p true 4 5) (_x4 : p false 0 4) (_x10 : p false 1 5) (_x26 : p true 0 5) (_x3 : p false 0 3) (_x1 : p false 0 1) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x27 : p true 0 6) (_x16 : p false 3 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 0 2 := fun t => c4881 h _x4 _x3 _x1 t
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c2 h h0 t)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : ¬ p true 2 4 := fun t => c501 h _x27 _x26 _x40 t h2 _x32
  have h4 : ¬ p true 4 6 := fun t => c439 h _x26 h1 h2 _x32 t _x40
  have h5 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h3)
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h4)
  have h7 : ¬ p false 1 6 := fun t => c180 h _x3 _x1 t _x15 h5 _x16
  have h8 : ¬ p false 0 6 := fun t => c158 h t _x1 _x8 _x16 h5 _x15
  have h9 : ¬ p false 5 6 := fun t => c804 h _x10 _x8 _x16 h5 _x15 t
  have h10 : ¬ p false 2 5 := fun t => c60 h _x3 _x1 _x10 t h5 _x16
  have h11 : ¬ p false 3 6 := fun t => c162 h _x4 _x1 _x8 t _x15 h5
  have h12 : ¬ p false 2 3 := fun t => c156 h _x4 _x1 _x8 t _x15 h6
  exact c1580 h h0 _x7 h12 h10 h8 h7 h11 h9
theorem c13643 (_x13 : p false 2 4) (_x19 : p false 4 5) (_x4 : p false 0 4) (_x10 : p false 1 5) (_x3 : p false 0 3) (_x1 : p false 0 1) (_x15 : p false 2 6) (_x16 : p false 3 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 0 2 := fun t => c4881 h _x4 _x3 _x1 t
  have h1 : ¬ p false 1 6 := fun t => c180 h _x3 _x1 t _x15 _x13 _x16
  have h2 : ¬ p false 0 6 := fun t => c158 h t _x1 _x8 _x16 _x13 _x15
  have h3 : ¬ p false 5 6 := fun t => c804 h _x10 _x8 _x16 _x13 _x15 t
  have h4 : ¬ p false 2 5 := fun t => c60 h _x3 _x1 _x10 t _x13 _x16
  have h5 : ¬ p false 3 6 := fun t => c162 h _x4 _x1 _x8 t _x15 _x13
  have h6 : ¬ p false 2 3 := fun t => c66 h _x3 _x1 _x10 _x19 _x13 t
  exact c1580 h h0 _x7 h6 h4 h2 h1 h5 h3
theorem c13644 (_x18 : p false 3 6) (_x19 : p false 4 5) (_x4 : p false 0 4) (_x10 : p false 1 5) (_x3 : p false 0 3) (_x1 : p false 0 1) (_x15 : p false 2 6) (_x16 : p false 3 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 2 4 := fun t => c13643 h t _x19 _x4 _x10 _x3 _x1 _x15 _x16 _x8 _x7
  have h1 : ¬ p false 0 2 := fun t => c4881 h _x4 _x3 _x1 t
  have h2 : ¬ p false 0 6 := fun t => c530 h t _x1 _x10 _x19 _x16 _x18
  have h3 : ¬ p false 5 6 := fun t => c512 h _x4 _x1 _x8 _x18 t _x19
  have h4 : ¬ p false 4 6 := fun t => c532 h _x3 _x1 _x10 _x19 t _x18
  have h5 : ¬ p false 2 5 := fun t => c288 h _x3 _x1 _x10 t _x15 _x18
  have h6 : ¬ p false 1 6 := fun t => c580 h _x4 _x3 _x18 t _x10 _x19
  exact c1574 h h1 _x7 h0 h5 h2 h6 h4 h3
theorem c13645 (_x12 : p false 2 3) (_x21 : ¬ p false 5 6) (_x18 : ¬ p false 3 6) (_x9 : p false 1 4) (_x13 : ¬ p false 2 4) (_x19 : p false 4 5) (_x2 : ¬ p false 0 2) (_x4 : p false 0 4) (_x1 : p false 0 1) (_x15 : p false 2 6) (_x16 : p false 3 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 0 6 := fun t => c170 h t _x1 _x9 _x16 _x12 _x15
  have h1 : ¬ p false 1 6 := fun t => c178 h _x4 _x1 t _x15 _x12 _x16
  have h2 : ¬ p false 2 5 := fun t => c36 h _x4 _x1 _x8 _x12 t _x19
  exact c1575 h _x2 _x7 _x13 h2 h0 h1 _x18 _x21
theorem c13646 (_x14 : p false 2 5) (_x12 : ¬ p false 2 3) (_x21 : ¬ p false 5 6) (_x18 : ¬ p false 3 6) (_x13 : ¬ p false 2 4) (_x19 : p false 4 5) (_x2 : ¬ p false 0 2) (_x10 : p false 1 5) (_x3 : p false 0 3) (_x15 : p false 2 6) (_x16 : p false 3 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 1 6 := fun t => c806 h t _x8 _x16 _x19 _x14 _x15
  have h1 : ¬ p false 0 6 := fun t => c350 h t _x3 _x8 _x10 _x14 _x15
  exact c1585 h _x2 _x7 _x12 _x13 h1 h0 _x18 _x21
theorem c13647 (_x6 : p false 0 6) (_x14 : ¬ p false 2 5) (_x12 : ¬ p false 2 3) (_x17 : p false 3 5) (_x13 : ¬ p false 2 4) (_x19 : p false 4 5) (_x4 : p false 0 4) (_x10 : p false 1 5) (_x3 : p false 0 3) (_x16 : p false 3 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 1 6 := fun t => c604 h _x6 _x4 _x19 _x17 _x8 t
  have h1 : ¬ p false 4 6 := fun t => c554 h _x6 _x3 _x8 _x10 _x19 t
  exact c4720 h _x6 h0 _x12 _x13 _x10 _x7 h1 _x14 _x19 _x8 _x16 _x4
theorem c13648 (_x21 : ¬ p false 5 6) (_x17 : p false 3 5) (_x9 : p false 1 4) (_x19 : p false 4 5) (_x4 : p false 0 4) (_x10 : p false 1 5) (_x3 : p false 0 3) (_x1 : p false 0 1) (_x15 : p false 2 6) (_x16 : p false 3 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 3 6 := fun t => c13644 h t _x19 _x4 _x10 _x3 _x1 _x15 _x16 _x8 _x7
  have h1 : ¬ p false 2 4 := fun t => c13643 h t _x19 _x4 _x10 _x3 _x1 _x15 _x16 _x8 _x7
  have h2 : ¬ p false 0 2 := fun t => c4881 h _x4 _x3 _x1 t
  have h3 : ¬ p false 2 3 := fun t => c13645 h t _x21 h0 _x9 h1 _x19 h2 _x4 _x1 _x15 _x16 _x8 _x7
  have h4 : ¬ p false 2 5 := fun t => c13646 h t h3 _x21 h0 h1 _x19 h2 _x10 _x3 _x15 _x16 _x8 _x7
  have h5 : ¬ p false 0 6 := fun t => c13647 h t h4 h3 _x17 h1 _x19 _x4 _x10 _x3 _x16 _x8 _x7
  have h6 : p false 1 6 := Classical.byContradiction (fun t => c1575 h h2 _x7 h1 h4 h5 t h0 _x21)
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c1583 h h2 _x7 h3 h1 h5 h0 t _x21)
  exact c572 h _x4 _x3 _x17 _x10 h6 h7
theorem c13649 (_x42 : p true 5 6) (_x10 : p false 1 5) (_x26 : p true 0 5) (_x3 : p false 0 3) (_x1 : p false 0 1) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x27 : p true 0 6) (_x16 : p false 3 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : ¬ p true 0 4 := fun t => c13641 h t _x42 _x10 _x26 _x3 _x1 _x32 _x15 _x27 _x16 _x8 _x7
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h1)
  have h3 : ¬ p false 0 2 := fun t => c4881 h h2 _x3 _x1 t
  have h4 : p true 0 2 := Classical.byContradiction (fun t => c2 h h3 t)
  have h5 : ¬ p true 4 5 := fun t => c13642 h t h2 _x10 _x26 _x3 _x1 _x32 _x15 _x27 _x16 _x8 _x7
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h5)
  have h7 : ¬ p false 2 4 := fun t => c13643 h t h6 h2 _x10 _x3 _x1 _x15 _x16 _x8 _x7
  have h8 : p true 2 4 := Classical.byContradiction (fun t => c13 h h7 t)
  have h9 : ¬ p true 1 4 := fun t => c445 h _x26 h4 h8 t _x32 _x42
  have h10 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h9)
  have h11 : ¬ p false 3 6 := fun t => c13644 h t h6 h2 _x10 _x3 _x1 _x15 _x16 _x8 _x7
  have h12 : p true 3 6 := Classical.byContradiction (fun t => c18 h h11 t)
  have h13 : ¬ p true 3 5 := fun t => c319 h _x26 h4 h0 _x32 h12 t
  have h14 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h13)
  have h15 : p false 5 6 := Classical.byContradiction (fun t => c13648 h t h14 h10 h6 h2 _x10 _x3 _x1 _x15 _x16 _x8 _x7)
  have h16 : ¬ p false 2 3 := fun t => c294 h _x3 _x1 _x10 h15 _x15 t
  have h17 : ¬ p false 4 6 := fun t => c536 h _x3 _x1 _x10 h15 t _x16
  have h18 : ¬ p false 0 6 := fun t => c594 h t h2 _x16 _x8 _x10 h15
  have h19 : ¬ p false 1 6 := fun t => c548 h _x3 _x1 t h15 h6 _x16
  exact c1586 h h3 _x7 h16 h7 h18 h19 h11 h17
theorem c13650 (_x5 : ¬ p false 0 5) (_x3 : p false 0 3) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c13627 h t _x32 _x15 _x37 _x29 _x7)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h6 : p false 1 5 := Classical.byContradiction (fun t => c13640 h t _x5 _x3 _x32 _x15 _x37 _x29 _x7)
  have h7 : ¬ p true 5 6 := fun t => c13649 h t h6 h5 _x3 h0 _x32 _x15 h1 h2 h3 _x7
  have h8 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h7)
  have h9 : ¬ p false 2 3 := fun t => c294 h _x3 h0 h6 h8 _x15 t
  have h10 : ¬ p false 2 4 := fun t => c804 h h6 h3 h2 t _x15 h8
  have h11 : ¬ p false 4 6 := fun t => c536 h _x3 h0 h6 h8 t h2
  have h12 : ¬ p false 0 2 := fun t => c344 h _x3 t _x15 h8 h6 h3
  have h13 : p true 2 4 := Classical.byContradiction (fun t => c13 h h10 t)
  have h14 : p true 4 6 := Classical.byContradiction (fun t => c20 h h11 t)
  have h15 : ¬ p true 4 5 := fun t => c501 h h1 h5 t h13 h4 _x32
  have h16 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h15)
  have h17 : ¬ p false 0 6 := fun t => c502 h t h0 h3 h2 h16 h8
  have h18 : ¬ p false 1 6 := fun t => c548 h _x3 h0 t h8 h16 h2
  have h19 : p false 3 6 := Classical.byContradiction (fun t => c1586 h h12 _x7 h9 h10 h17 h18 t h11)
  have h20 : ¬ p false 0 4 := fun t => c512 h t h0 h3 h19 h8 h16
  have h21 : ¬ p false 2 5 := fun t => c288 h _x3 h0 h6 t _x15 h19
  have h22 : p true 0 4 := Classical.byContradiction (fun t => c4 h h20 t)
  have h23 : p true 2 5 := Classical.byContradiction (fun t => c14 h h21 t)
  exact c487 h h5 h22 h14 _x32 h4 h23
theorem c13651 (_x42 : p true 5 6) (_x25 : p true 0 4) (_x31 : p true 1 5) (_x5 : p false 0 5) (_x3 : p false 0 3) (_x1 : p false 0 1) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : ¬ p true 2 4 := fun t => c475 h _x27 _x25 t h1 _x31 _x42
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h2)
  have h4 : ¬ p false 1 6 := fun t => c180 h _x3 _x1 t _x15 h3 h0
  have h5 : ¬ p false 0 6 := fun t => c158 h t _x1 _x8 h0 h3 _x15
  have h6 : ¬ p false 2 5 := fun t => c38 h _x5 _x1 _x8 h0 h3 t
  have h7 : ¬ p false 5 6 := fun t => c684 h _x5 _x3 h0 h3 _x15 t
  have h8 : p true 2 5 := Classical.byContradiction (fun t => c14 h h6 t)
  have h9 : ¬ p true 4 5 := fun t => c485 h _x27 _x25 t h8 h1 _x32
  have h10 : ¬ p true 1 4 := fun t => c467 h _x27 _x25 t h1 h8 _x42
  have h11 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h9)
  have h12 : ¬ p false 2 3 := fun t => c34 h _x5 _x1 _x8 t h3 h11
  have h13 : ¬ p false 3 6 := fun t => c698 h _x5 _x3 t _x15 h3 h11
  have h14 : p true 2 3 := Classical.byContradiction (fun t => c12 h h12 t)
  have h15 : p true 3 6 := Classical.byContradiction (fun t => c18 h h13 t)
  have h16 : p false 0 2 := Classical.byContradiction (fun t => c1580 h t _x7 h12 h6 h5 h4 h13 h7)
  have h17 : ¬ p true 0 3 := fun t => c355 h _x27 t h14 h1 _x31 _x42
  have h18 : ¬ p true 0 1 := fun t => c287 h _x27 t _x31 h8 h14 h15
  have h19 : ¬ p true 0 5 := fun t => c371 h _x27 t _x31 h1 h14 h15
  have h20 : ¬ p false 4 6 := fun t => c160 h h16 _x1 _x8 h0 t _x15
  have h21 : p true 0 2 := Classical.byContradiction (fun t => c1061 h h18 t h17 h19 h10 h2 _x37 h9)
  have h22 : p true 4 6 := Classical.byContradiction (fun t => c20 h h20 t)
  exact c437 h _x25 h21 h1 _x31 _x42 h22
theorem c13652 (_x25 : p true 0 4) (_x31 : p true 1 5) (_x5 : p false 0 5) (_x3 : p false 0 3) (_x1 : p false 0 1) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h1 : ¬ p true 5 6 := fun t => c13651 h t _x25 _x31 _x5 _x3 _x1 _x32 _x15 _x27 _x37 _x8 _x7
  have h2 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h1)
  have h3 : ¬ p false 4 6 := fun t => c504 h _x5 _x1 _x8 h0 t h2
  have h4 : ¬ p false 2 3 := fun t => c276 h _x5 _x1 _x8 t _x15 h2
  have h5 : ¬ p false 2 4 := fun t => c684 h _x5 _x3 h0 t _x15 h2
  have h6 : p true 4 6 := Classical.byContradiction (fun t => c20 h h3 t)
  have h7 : p true 2 3 := Classical.byContradiction (fun t => c12 h h4 t)
  have h8 : p true 2 4 := Classical.byContradiction (fun t => c13 h h5 t)
  have h9 : ¬ p true 3 5 := fun t => c855 h _x32 _x31 t h7 h8 h6
  have h10 : ¬ p true 2 5 := fun t => c479 h _x27 _x25 h8 t _x31 _x32
  have h11 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h9)
  have h12 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h10)
  have h13 : ¬ p false 0 2 := fun t => c280 h t _x1 _x8 h11 h2 _x15
  have h14 : ¬ p false 0 6 := fun t => c278 h t _x1 _x8 h11 h12 _x15
  have h15 : ¬ p false 3 6 := fun t => c282 h _x5 _x1 _x8 t _x15 h12
  have h16 : ¬ p false 1 6 := fun t => c352 h _x5 _x3 _x8 t _x15 h12
  exact c1586 h h13 _x7 h4 h5 h14 h16 h15 h3
theorem c13653 (_x40 : p true 4 5) (_x4 : p false 0 4) (_x31 : p true 1 5) (_x5 : p false 0 5) (_x3 : p false 0 3) (_x1 : p false 0 1) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x27 : p true 0 6) (_x16 : p false 3 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 0 2 := fun t => c4881 h _x4 _x3 _x1 t
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c2 h h0 t)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : ¬ p true 2 4 := fun t => c447 h _x27 h1 t _x40 _x31 _x32
  have h4 : ¬ p true 4 6 := fun t => c435 h _x27 h1 h2 _x31 _x40 t
  have h5 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h3)
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h4)
  have h7 : ¬ p false 1 6 := fun t => c180 h _x3 _x1 t _x15 h5 _x16
  have h8 : ¬ p false 0 6 := fun t => c158 h t _x1 _x8 _x16 h5 _x15
  have h9 : ¬ p false 2 5 := fun t => c38 h _x5 _x1 _x8 _x16 h5 t
  have h10 : ¬ p false 5 6 := fun t => c684 h _x5 _x3 _x16 h5 _x15 t
  have h11 : ¬ p false 3 6 := fun t => c162 h _x4 _x1 _x8 t _x15 h5
  have h12 : ¬ p false 2 3 := fun t => c156 h _x4 _x1 _x8 t _x15 h6
  exact c1580 h h0 _x7 h12 h9 h8 h7 h11 h10
theorem c13654 (_x13 : p false 2 4) (_x19 : p false 4 5) (_x4 : p false 0 4) (_x5 : p false 0 5) (_x3 : p false 0 3) (_x1 : p false 0 1) (_x15 : p false 2 6) (_x16 : p false 3 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 0 2 := fun t => c4881 h _x4 _x3 _x1 t
  have h1 : ¬ p false 1 6 := fun t => c180 h _x3 _x1 t _x15 _x13 _x16
  have h2 : ¬ p false 0 6 := fun t => c158 h t _x1 _x8 _x16 _x13 _x15
  have h3 : ¬ p false 2 5 := fun t => c38 h _x5 _x1 _x8 _x16 _x13 t
  have h4 : ¬ p false 5 6 := fun t => c684 h _x5 _x3 _x16 _x13 _x15 t
  have h5 : ¬ p false 3 6 := fun t => c162 h _x4 _x1 _x8 t _x15 _x13
  have h6 : ¬ p false 2 3 := fun t => c34 h _x5 _x1 _x8 t _x13 _x19
  exact c1580 h h0 _x7 h6 h3 h2 h1 h5 h4
theorem c13655 (_x18 : p false 3 6) (_x9 : p false 1 4) (_x13 : ¬ p false 2 4) (_x19 : p false 4 5) (_x2 : ¬ p false 0 2) (_x4 : p false 0 4) (_x5 : p false 0 5) (_x1 : p false 0 1) (_x15 : p false 2 6) (_x16 : p false 3 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 5 6 := fun t => c512 h _x4 _x1 _x8 _x18 t _x19
  have h1 : ¬ p false 1 6 := fun t => c538 h _x5 _x1 t _x18 _x16 _x19
  have h2 : ¬ p false 4 6 := fun t => c510 h _x5 _x1 _x8 _x18 t _x19
  have h3 : ¬ p false 2 5 := fun t => c282 h _x5 _x1 _x8 _x18 _x15 t
  have h4 : ¬ p false 0 6 := fun t => c618 h t _x5 _x19 _x9 _x8 _x18
  exact c1574 h _x2 _x7 _x13 h3 h4 h1 h2 h0
theorem c13656 (_x6 : p false 0 6) (_x12 : ¬ p false 2 3) (_x21 : ¬ p false 5 6) (_x17 : p false 3 5) (_x18 : ¬ p false 3 6) (_x9 : p false 1 4) (_x13 : ¬ p false 2 4) (_x19 : p false 4 5) (_x5 : p false 0 5) (_x3 : p false 0 3) (_x15 : p false 2 6) (_x16 : p false 3 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 4 6 := fun t => c614 h _x6 _x5 _x17 _x8 _x9 t
  have h1 : ¬ p false 2 5 := fun t => c686 h _x6 _x3 _x16 _x19 t _x15
  have h2 : ¬ p false 1 6 := fun t => c620 h _x6 _x5 _x19 _x16 _x8 t
  exact c1562 h _x7 _x12 _x13 h1 h2 _x18 h0 _x21
theorem c13657 (_x21 : ¬ p false 5 6) (_x17 : p false 3 5) (_x9 : p false 1 4) (_x19 : p false 4 5) (_x4 : p false 0 4) (_x5 : p false 0 5) (_x3 : p false 0 3) (_x1 : p false 0 1) (_x15 : p false 2 6) (_x16 : p false 3 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 0 2 := fun t => c4881 h _x4 _x3 _x1 t
  have h1 : ¬ p false 2 4 := fun t => c13654 h t _x19 _x4 _x5 _x3 _x1 _x15 _x16 _x8 _x7
  have h2 : ¬ p false 3 6 := fun t => c13655 h t _x9 h1 _x19 h0 _x4 _x5 _x1 _x15 _x16 _x8 _x7
  have h3 : ¬ p false 2 3 := fun t => c13645 h t _x21 h2 _x9 h1 _x19 h0 _x4 _x1 _x15 _x16 _x8 _x7
  have h4 : ¬ p false 0 6 := fun t => c13656 h t h3 _x21 _x17 h2 _x9 h1 _x19 _x5 _x3 _x15 _x16 _x8 _x7
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c1583 h h0 _x7 h3 h1 h4 h2 t _x21)
  have h6 : p false 1 6 := Classical.byContradiction (fun t => c1585 h h0 _x7 h3 h1 h4 t h2 _x21)
  exact c558 h _x5 _x3 _x8 h6 h5 _x19
theorem c13658 (_x9 : p false 1 4) (_x19 : p false 4 5) (_x4 : p false 0 4) (_x31 : p true 1 5) (_x5 : p false 0 5) (_x3 : p false 0 3) (_x1 : p false 0 1) (_x15 : p false 2 6) (_x27 : p true 0 6) (_x16 : p false 3 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 2 4 := fun t => c13654 h t _x19 _x4 _x5 _x3 _x1 _x15 _x16 _x8 _x7
  have h1 : ¬ p false 0 2 := fun t => c4881 h _x4 _x3 _x1 t
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h h1 t)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : ¬ p false 3 6 := fun t => c13655 h t _x9 h0 _x19 h1 _x4 _x5 _x1 _x15 _x16 _x8 _x7
  have h5 : p true 3 6 := Classical.byContradiction (fun t => c18 h h4 t)
  have h6 : ¬ p true 3 5 := fun t => c315 h _x27 h2 h3 _x31 t h5
  have h7 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h6)
  have h8 : p false 5 6 := Classical.byContradiction (fun t => c13657 h t h7 _x9 _x19 _x4 _x5 _x3 _x1 _x15 _x16 _x8 _x7)
  have h9 : ¬ p false 4 6 := fun t => c504 h _x5 _x1 _x8 _x16 t h8
  have h10 : ¬ p false 2 3 := fun t => c276 h _x5 _x1 _x8 t _x15 h8
  have h11 : ¬ p false 1 6 := fun t => c596 h _x5 _x4 _x16 _x8 t h8
  have h12 : ¬ p false 0 6 := fun t => c502 h t _x1 _x8 _x16 _x19 h8
  exact c1586 h h1 _x7 h10 h0 h12 h11 h4 h9
theorem c13659 (_x31 : p true 1 5) (_x5 : p false 0 5) (_x3 : p false 0 3) (_x1 : p false 0 1) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h1 : ¬ p true 0 4 := fun t => c13652 h t _x31 _x5 _x3 _x1 _x32 _x15 _x27 _x37 _x8 _x7
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h1)
  have h3 : ¬ p false 0 2 := fun t => c4881 h h2 _x3 _x1 t
  have h4 : p true 0 2 := Classical.byContradiction (fun t => c2 h h3 t)
  have h5 : ¬ p true 4 5 := fun t => c13653 h t h2 _x31 _x5 _x3 _x1 _x32 _x15 _x27 h0 _x8 _x7
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h5)
  have h7 : ¬ p false 2 4 := fun t => c13654 h t h6 h2 _x5 _x3 _x1 _x15 h0 _x8 _x7
  have h8 : p true 2 4 := Classical.byContradiction (fun t => c13 h h7 t)
  have h9 : ¬ p false 1 4 := fun t => c13658 h t h6 h2 _x31 _x5 _x3 _x1 _x15 _x27 h0 _x8 _x7
  have h10 : p true 1 4 := Classical.byContradiction (fun t => c9 h h9 t)
  have h11 : ¬ p true 5 6 := fun t => c443 h _x27 h4 h8 h10 _x31 t
  have h12 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h11)
  have h13 : ¬ p false 4 6 := fun t => c504 h _x5 _x1 _x8 h0 t h12
  have h14 : ¬ p false 2 3 := fun t => c276 h _x5 _x1 _x8 t _x15 h12
  have h15 : ¬ p false 1 6 := fun t => c596 h _x5 h2 h0 _x8 t h12
  have h16 : ¬ p false 0 6 := fun t => c502 h t _x1 _x8 h0 h6 h12
  have h17 : ¬ p false 3 6 := fun t => c512 h h2 _x1 _x8 t h12 h6
  exact c1586 h h3 _x7 h14 h7 h16 h15 h17 h13
theorem c13660 (_x2 : p false 0 2) (_x11 : ¬ p false 1 6) (_x18 : ¬ p false 3 6) (_x14 : p false 2 5) (_x19 : ¬ p false 4 5) (_x10 : p false 1 5) (_x3 : p false 0 3) (_x1 : p false 0 1) (_x15 : p false 2 6) (_x16 : p false 3 4) (_x8 : p false 1 3) : False := by
  have h0 : ¬ p false 2 4 := fun t => c60 h _x3 _x1 _x10 _x14 t _x16
  have h1 : ¬ p false 0 6 := fun t => c350 h t _x3 _x8 _x10 _x14 _x15
  have h2 : ¬ p false 5 6 := fun t => c344 h _x3 _x2 _x15 t _x10 _x8
  have h3 : ¬ p false 0 4 := fun t => c4881 h t _x3 _x1 _x2
  have h4 : ¬ p false 1 4 := fun t => c100 h _x3 _x2 _x14 _x10 t _x16
  exact c1829 h h3 h4 h0 _x19 h1 _x11 _x18 h2
theorem c13661 (_x19 : ¬ p false 4 5) (_x25 : p true 0 4) (_x10 : p false 1 5) (_x5 : p false 0 5) (_x3 : p false 0 3) (_x1 : p false 0 1) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x27 : p true 0 6) (_x16 : p false 3 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h2 : ¬ p true 2 5 := fun t => c485 h _x27 _x25 h1 t h0 _x32
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h2)
  have h4 : ¬ p false 0 6 := fun t => c350 h t _x3 _x8 _x10 h3 _x15
  have h5 : ¬ p false 4 6 := fun t => c808 h _x10 _x8 _x16 t _x15 h3
  have h6 : ¬ p false 2 4 := fun t => c60 h _x3 _x1 _x10 h3 t _x16
  have h7 : ¬ p false 3 6 := fun t => c282 h _x5 _x1 _x8 t _x15 h3
  have h8 : ¬ p false 1 6 := fun t => c352 h _x5 _x3 _x8 t _x15 h3
  have h9 : ¬ p false 0 2 := fun t => c13660 h t h8 h7 h3 _x19 _x10 _x3 _x1 _x15 _x16 _x8
  have h10 : p true 0 2 := Classical.byContradiction (fun t => c2 h h9 t)
  have h11 : p false 2 3 := Classical.byContradiction (fun t => c1586 h h9 _x7 t h6 h4 h8 h7 h5)
  have h12 : ¬ p true 5 6 := fun t => c441 h _x25 h10 h0 _x32 t h1
  have h13 : ¬ p false 5 6 := fun t => c276 h _x5 _x1 _x8 h11 _x15 t
  exact c21 h h13 h12
theorem c13662 (_x2 : p false 0 2) (_x19 : p false 4 5) (_x10 : p false 1 5) (_x5 : p false 0 5) (_x3 : p false 0 3) (_x1 : p false 0 1) (_x15 : p false 2 6) (_x16 : p false 3 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 2 5 := fun t => c40 h _x2 _x1 _x8 _x16 _x19 t
  have h1 : ¬ p false 4 6 := fun t => c160 h _x2 _x1 _x8 _x16 t _x15
  have h2 : ¬ p false 2 4 := fun t => c96 h _x3 _x2 t _x19 _x10 _x8
  have h3 : ¬ p false 5 6 := fun t => c344 h _x3 _x2 _x15 t _x10 _x8
  have h4 : ¬ p false 3 6 := fun t => c342 h _x5 _x2 _x15 t _x8 _x10
  have h5 : ¬ p false 0 4 := fun t => c4881 h t _x3 _x1 _x2
  have h6 : ¬ p false 2 3 := fun t => c68 h _x2 _x1 _x10 _x19 _x16 t
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c1563 h _x7 h6 h2 h0 t h4 h1 h3)
  exact c12554 h _x15 _x16 h6 h5 _x2 _x10 _x1 h1 _x7 _x8 h7
theorem c13663 (_x13 : p false 2 4) (_x19 : p false 4 5) (_x10 : p false 1 5) (_x5 : p false 0 5) (_x3 : p false 0 3) (_x1 : p false 0 1) (_x15 : p false 2 6) (_x16 : p false 3 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 0 2 := fun t => c13662 h t _x19 _x10 _x5 _x3 _x1 _x15 _x16 _x8 _x7
  have h1 : ¬ p false 1 6 := fun t => c180 h _x3 _x1 t _x15 _x13 _x16
  have h2 : ¬ p false 0 6 := fun t => c158 h t _x1 _x8 _x16 _x13 _x15
  have h3 : ¬ p false 5 6 := fun t => c804 h _x10 _x8 _x16 _x13 _x15 t
  have h4 : ¬ p false 2 5 := fun t => c38 h _x5 _x1 _x8 _x16 _x13 t
  have h5 : ¬ p false 2 3 := fun t => c34 h _x5 _x1 _x8 t _x13 _x19
  have h6 : ¬ p false 3 6 := fun t => c698 h _x5 _x3 t _x15 _x13 _x19
  exact c1580 h h0 _x7 h5 h4 h2 h1 h6 h3
theorem c13664 (_x18 : p false 3 6) (_x25 : p true 0 4) (_x3 : p false 0 3) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c13627 h t _x32 _x15 _x37 _x29 _x7)
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c13650 h t _x3 _x32 _x15 _x37 _x29 _x7)
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h5 : ¬ p true 1 5 := fun t => c13659 h t h3 _x3 h2 _x32 _x15 h4 _x37 h0 _x7
  have h6 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h5)
  have h7 : p false 4 5 := Classical.byContradiction (fun t => c13661 h t _x25 h6 h3 _x3 h2 _x32 _x15 h4 h1 h0 _x7)
  have h8 : ¬ p false 2 4 := fun t => c13663 h t h7 h6 h3 _x3 h2 _x15 h1 h0 _x7
  have h9 : p true 2 4 := Classical.byContradiction (fun t => c13 h h8 t)
  have h10 : ¬ p false 0 2 := fun t => c13662 h t h7 h6 h3 _x3 h2 _x15 h1 h0 _x7
  have h11 : p true 0 2 := Classical.byContradiction (fun t => c2 h h10 t)
  have h12 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h13 : ¬ p false 0 6 := fun t => c530 h t h2 h6 h7 h1 _x18
  have h14 : ¬ p false 1 6 := fun t => c538 h h3 h2 t _x18 h1 h7
  have h15 : ¬ p false 4 6 := fun t => c510 h h3 h2 h0 _x18 t h7
  have h16 : ¬ p false 2 5 := fun t => c282 h h3 h2 h0 _x18 _x15 t
  have h17 : p true 4 6 := Classical.byContradiction (fun t => c20 h h15 t)
  have h18 : p false 5 6 := Classical.byContradiction (fun t => c1574 h h10 _x7 h8 h16 h13 h14 h15 t)
  have h19 : p true 2 5 := Classical.byContradiction (fun t => c14 h h16 t)
  have h20 : ¬ p false 2 3 := fun t => c294 h _x3 h2 h6 h18 _x15 t
  have h21 : ¬ p false 1 4 := fun t => c520 h _x3 h2 t h7 h18 _x18
  have h22 : ¬ p true 4 5 := fun t => c485 h h4 _x25 t h19 h12 _x32
  have h23 : ¬ p true 0 5 := fun t => c487 h t _x25 h17 _x32 h12 h19
  have h24 : p true 2 3 := Classical.byContradiction (fun t => c12 h h20 t)
  have h25 : p true 1 4 := Classical.byContradiction (fun t => c9 h h21 t)
  have h26 : ¬ p true 0 3 := fun t => c239 h h4 t h24 h9 h25 _x32
  have h27 : ¬ p true 5 6 := fun t => c467 h h4 _x25 h25 h12 h19 t
  have h28 : ¬ p true 3 6 := fun t => c209 h _x25 h11 h24 t _x32 h25
  exact c1699 h h26 _x29 _x37 h28 h23 h5 h22 h27
theorem c13665 (_x6 : p false 0 6) (_x18 : ¬ p false 3 6) (_x19 : p false 4 5) (_x25 : p true 0 4) (_x10 : p false 1 5) (_x5 : p false 0 5) (_x3 : p false 0 3) (_x1 : p false 0 1) (_x15 : p false 2 6) (_x16 : p false 3 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 0 2 := fun t => c13662 h t _x19 _x10 _x5 _x3 _x1 _x15 _x16 _x8 _x7
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c2 h h0 t)
  have h2 : ¬ p false 2 5 := fun t => c686 h _x6 _x3 _x16 _x19 t _x15
  have h3 : ¬ p false 2 3 := fun t => c740 h _x6 _x5 _x19 _x16 t _x15
  have h4 : ¬ p false 4 6 := fun t => c610 h _x6 _x5 _x10 _x8 _x16 t
  have h5 : p false 1 4 := Classical.byContradiction (fun t => c12669 h t _x18 _x16 h3 h1 _x10 _x1 h4 _x7 _x6)
  exact c12639 h _x18 h2 _x16 h5 h3 _x25 h0 _x1 h4 _x7 _x6
theorem c13666 (_x30 : p true 1 4) (_x26 : ¬ p true 0 5) (_x42 : p true 5 6) (_x24 : ¬ p true 0 3) (_x39 : p true 3 6) (_x23 : p true 0 2) (_x25 : p true 0 4) (_x31 : ¬ p true 1 5) (_x32 : p true 1 6) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 4 5 := fun t => c441 h _x25 _x23 _x28 _x32 _x42 t
  have h1 : ¬ p true 2 5 := fun t => c467 h _x27 _x25 _x30 _x28 t _x42
  have h2 : ¬ p true 2 3 := fun t => c209 h _x25 _x23 t _x39 _x32 _x30
  exact c1711 h _x24 _x29 h2 _x37 _x26 _x31 h1 h0
theorem c13667 (_x12 : p false 2 3) (_x9 : p false 1 4) (_x21 : ¬ p false 5 6) (_x6 : ¬ p false 0 6) (_x18 : ¬ p false 3 6) (_x13 : ¬ p false 2 4) (_x2 : ¬ p false 0 2) (_x19 : p false 4 5) (_x5 : p false 0 5) (_x3 : p false 0 3) (_x1 : p false 0 1) (_x15 : p false 2 6) (_x16 : p false 3 4) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 4 6 := fun t => c678 h _x5 _x3 _x12 _x15 t _x19
  have h1 : ¬ p false 2 5 := fun t => c50 h _x5 _x1 _x9 _x16 _x12 t
  exact c1573 h _x2 _x7 _x13 h1 _x6 _x18 h0 _x21
theorem c13668 (_x21 : ¬ p false 5 6) (_x25 : p true 0 4) (_x3 : p false 0 3) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c13627 h t _x32 _x15 _x37 _x29 _x7)
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c13650 h t _x3 _x32 _x15 _x37 _x29 _x7)
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h5 : ¬ p true 1 5 := fun t => c13659 h t h3 _x3 h2 _x32 _x15 h4 _x37 h0 _x7
  have h6 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h5)
  have h7 : p false 4 5 := Classical.byContradiction (fun t => c13661 h t _x25 h6 h3 _x3 h2 _x32 _x15 h4 h1 h0 _x7)
  have h8 : ¬ p false 3 6 := fun t => c13664 h t _x25 _x3 _x32 _x15 _x37 _x29 _x7
  have h9 : ¬ p false 0 6 := fun t => c13665 h t h8 h7 _x25 h6 h3 _x3 h2 _x15 h1 h0 _x7
  have h10 : ¬ p false 2 4 := fun t => c13663 h t h7 h6 h3 _x3 h2 _x15 h1 h0 _x7
  have h11 : p true 2 4 := Classical.byContradiction (fun t => c13 h h10 t)
  have h12 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h13 : p true 3 6 := Classical.byContradiction (fun t => c18 h h8 t)
  have h14 : ¬ p true 0 3 := fun t => c247 h _x25 t h13 _x32 h12 h11
  have h15 : ¬ p false 0 2 := fun t => c13662 h t h7 h6 h3 _x3 h2 _x15 h1 h0 _x7
  have h16 : p true 0 2 := Classical.byContradiction (fun t => c2 h h15 t)
  have h17 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h18 : ¬ p true 0 5 := fun t => c13649 h h17 h6 t _x3 h2 _x32 _x15 h4 h1 h0 _x7
  have h19 : ¬ p true 1 4 := fun t => c13666 h t h18 h17 h14 h13 h16 _x25 h5 _x32 h4 _x37 _x29 h12
  have h20 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h19)
  have h21 : ¬ p false 2 3 := fun t => c13667 h t h20 _x21 h9 h8 h10 h15 h7 h3 _x3 h2 _x15 h1 _x7
  have h22 : p false 4 6 := Classical.byContradiction (fun t => c1583 h h15 _x7 h21 h10 h9 h8 t _x21)
  have h23 : p false 1 6 := Classical.byContradiction (fun t => c1585 h h15 _x7 h21 h10 h9 t h8 _x21)
  exact c558 h h3 _x3 h0 h23 h22 h7
theorem c13669 (_x25 : p true 0 4) (_x3 : p false 0 3) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c13627 h t _x32 _x15 _x37 _x29 _x7)
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c13650 h t _x3 _x32 _x15 _x37 _x29 _x7)
  have h4 : ¬ p true 1 5 := fun t => c13659 h t h3 _x3 h2 _x32 _x15 h1 _x37 h0 _x7
  have h5 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h4)
  have h6 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h7 : p false 4 5 := Classical.byContradiction (fun t => c13661 h t _x25 h5 h3 _x3 h2 _x32 _x15 h1 h6 h0 _x7)
  have h8 : ¬ p false 0 2 := fun t => c13662 h t h7 h5 h3 _x3 h2 _x15 h6 h0 _x7
  have h9 : ¬ p false 2 4 := fun t => c13663 h t h7 h5 h3 _x3 h2 _x15 h6 h0 _x7
  have h10 : ¬ p false 3 6 := fun t => c13664 h t _x25 _x3 _x32 _x15 _x37 _x29 _x7
  have h11 : ¬ p false 0 6 := fun t => c13665 h t h10 h7 _x25 h5 h3 _x3 h2 _x15 h6 h0 _x7
  have h12 : p false 5 6 := Classical.byContradiction (fun t => c13668 h t _x25 _x3 _x32 _x15 _x37 _x29 _x7)
  have h13 : ¬ p false 2 3 := fun t => c294 h _x3 h2 h5 h12 _x15 t
  have h14 : ¬ p false 4 6 := fun t => c504 h h3 h2 h0 h6 t h12
  have h15 : ¬ p false 1 6 := fun t => c548 h _x3 h2 t h12 h7 h6
  exact c1586 h h8 _x7 h13 h9 h11 h15 h10 h14
theorem c13670 (_x18 : p false 3 6) (_x40 : p true 4 5) (_x2 : ¬ p false 0 2) (_x4 : p false 0 4) (_x10 : p false 1 5) (_x5 : p false 0 5) (_x1 : p false 0 1) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x27 : p true 0 6) (_x16 : p false 3 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h1 : ¬ p false 2 5 := fun t => c282 h _x5 _x1 _x8 _x18 _x15 t
  have h2 : ¬ p false 2 4 := fun t => c162 h _x4 _x1 _x8 _x18 _x15 t
  have h3 : ¬ p false 4 6 := fun t => c608 h _x5 _x4 t _x18 _x8 _x10
  have h4 : ¬ p false 1 6 := fun t => c600 h _x5 _x4 _x16 _x18 t _x10
  have h5 : ¬ p false 5 6 := fun t => c534 h _x4 _x1 _x10 t _x18 _x16
  have h6 : p true 2 5 := Classical.byContradiction (fun t => c14 h h1 t)
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c1574 h _x2 _x7 h2 h1 t h4 h3 h5)
  have h8 : ¬ p true 1 4 := fun t => c455 h _x27 h0 h6 _x40 t _x32
  have h9 : ¬ p false 1 4 := fun t => c612 h h7 _x5 _x10 t _x16 _x18
  exact c9 h h9 h8
theorem c13671 (_x13 : p false 2 4) (_x18 : ¬ p false 3 6) (_x4 : p false 0 4) (_x10 : p false 1 5) (_x5 : p false 0 5) (_x3 : p false 0 3) (_x1 : p false 0 1) (_x15 : p false 2 6) (_x16 : p false 3 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 0 2 := fun t => c4881 h _x4 _x3 _x1 t
  have h1 : ¬ p false 1 6 := fun t => c180 h _x3 _x1 t _x15 _x13 _x16
  have h2 : ¬ p false 0 6 := fun t => c158 h t _x1 _x8 _x16 _x13 _x15
  have h3 : ¬ p false 5 6 := fun t => c804 h _x10 _x8 _x16 _x13 _x15 t
  have h4 : ¬ p false 2 5 := fun t => c38 h _x5 _x1 _x8 _x16 _x13 t
  have h5 : ¬ p false 2 3 := fun t => c136 h _x5 _x4 _x13 t _x8 _x10
  exact c1580 h h0 _x7 h5 h4 h2 h1 _x18 h3
theorem c13672 (_x6 : p false 0 6) (_x21 : ¬ p false 5 6) (_x17 : p false 3 5) (_x13 : ¬ p false 2 4) (_x18 : ¬ p false 3 6) (_x2 : ¬ p false 0 2) (_x4 : p false 0 4) (_x10 : p false 1 5) (_x5 : p false 0 5) (_x15 : p false 2 6) (_x16 : p false 3 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 2 5 := fun t => c718 h _x6 _x4 _x16 _x17 t _x15
  have h1 : ¬ p false 4 6 := fun t => c610 h _x6 _x5 _x10 _x8 _x16 t
  have h2 : ¬ p false 1 6 := fun t => c598 h _x6 _x4 _x16 _x17 _x10 t
  exact c1572 h _x2 _x7 _x13 h0 h2 _x18 h1 _x21
theorem c13673 (_x12 : p false 2 3) (_x6 : ¬ p false 0 6) (_x9 : p false 1 4) (_x21 : ¬ p false 5 6) (_x13 : ¬ p false 2 4) (_x18 : ¬ p false 3 6) (_x2 : ¬ p false 0 2) (_x10 : p false 1 5) (_x5 : p false 0 5) (_x3 : p false 0 3) (_x1 : p false 0 1) (_x15 : p false 2 6) (_x16 : p false 3 4) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 1 6 := fun t => c360 h _x5 _x3 _x12 _x15 t _x10
  have h1 : ¬ p false 2 5 := fun t => c50 h _x5 _x1 _x9 _x16 _x12 t
  exact c1575 h _x2 _x7 _x13 h1 _x6 h0 _x18 _x21
theorem c13674 (_x6 : ¬ p false 0 6) (_x9 : p false 1 4) (_x7 : ¬ p false 1 2) (_x21 : ¬ p false 5 6) (_x13 : ¬ p false 2 4) (_x18 : ¬ p false 3 6) (_x2 : ¬ p false 0 2) (_x10 : p false 1 5) (_x5 : p false 0 5) (_x3 : p false 0 3) (_x1 : p false 0 1) (_x15 : p false 2 6) (_x16 : p false 3 4) : False := by
  have h0 : ¬ p false 2 3 := fun t => c13673 h t _x6 _x9 _x21 _x13 _x18 _x2 _x10 _x5 _x3 _x1 _x15 _x16 _x7
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c1583 h _x2 _x7 h0 _x13 _x6 _x18 t _x21)
  have h2 : p false 1 6 := Classical.byContradiction (fun t => c1585 h _x2 _x7 h0 _x13 _x6 t _x18 _x21)
  exact c568 h _x5 _x3 _x16 h1 h2 _x10
theorem c13675 (_x21 : ¬ p false 5 6) (_x17 : p false 3 5) (_x18 : ¬ p false 3 6) (_x40 : p true 4 5) (_x4 : p false 0 4) (_x10 : p false 1 5) (_x5 : p false 0 5) (_x3 : p false 0 3) (_x1 : p false 0 1) (_x15 : p false 2 6) (_x27 : p true 0 6) (_x16 : p false 3 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 2 4 := fun t => c13671 h t _x18 _x4 _x10 _x5 _x3 _x1 _x15 _x16 _x8 _x7
  have h1 : ¬ p false 0 2 := fun t => c4881 h _x4 _x3 _x1 t
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h h1 t)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h5 : ¬ p true 1 4 := fun t => c431 h _x27 h2 h3 t _x40 h4
  have h6 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h5)
  have h7 : ¬ p false 0 6 := fun t => c13672 h t _x21 _x17 h0 _x18 h1 _x4 _x10 _x5 _x15 _x16 _x8 _x7
  exact c13674 h h7 h6 _x7 _x21 h0 _x18 h1 _x10 _x5 _x3 _x1 _x15 _x16
theorem c13676 (_x40 : p true 4 5) (_x4 : p false 0 4) (_x10 : p false 1 5) (_x5 : p false 0 5) (_x3 : p false 0 3) (_x1 : p false 0 1) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x27 : p true 0 6) (_x16 : p false 3 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 0 2 := fun t => c4881 h _x4 _x3 _x1 t
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : ¬ p false 3 6 := fun t => c13670 h t _x40 h0 _x4 _x10 _x5 _x1 _x32 _x15 _x27 _x16 _x8 _x7
  have h3 : p true 3 6 := Classical.byContradiction (fun t => c18 h h2 t)
  have h4 : ¬ p false 2 4 := fun t => c13671 h t h2 _x4 _x10 _x5 _x3 _x1 _x15 _x16 _x8 _x7
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c13 h h4 t)
  have h6 : ¬ p true 3 5 := fun t => c759 h _x32 h1 h5 _x40 t h3
  have h7 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h6)
  have h8 : p false 5 6 := Classical.byContradiction (fun t => c13675 h t h7 h2 _x40 _x4 _x10 _x5 _x3 _x1 _x15 _x27 _x16 _x8 _x7)
  have h9 : ¬ p false 2 3 := fun t => c294 h _x3 _x1 _x10 h8 _x15 t
  have h10 : ¬ p false 4 6 := fun t => c504 h _x5 _x1 _x8 _x16 t h8
  have h11 : ¬ p false 0 6 := fun t => c594 h t _x4 _x16 _x8 _x10 h8
  have h12 : ¬ p false 1 6 := fun t => c546 h _x4 _x1 t h8 h7 _x16
  exact c1586 h h0 _x7 h9 h4 h11 h12 h2 h10
theorem c13677 (_x6 : p false 0 6) (_x13 : ¬ p false 2 4) (_x19 : p false 4 5) (_x4 : p false 0 4) (_x10 : p false 1 5) (_x5 : p false 0 5) (_x3 : p false 0 3) (_x15 : p false 2 6) (_x16 : p false 3 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 2 5 := fun t => c686 h _x6 _x3 _x16 _x19 t _x15
  have h1 : ¬ p false 1 6 := fun t => c620 h _x6 _x5 _x19 _x16 _x8 t
  have h2 : ¬ p false 2 3 := fun t => c740 h _x6 _x5 _x19 _x16 t _x15
  have h3 : ¬ p false 4 6 := fun t => c610 h _x6 _x5 _x10 _x8 _x16 t
  exact c4720 h _x6 h1 h2 _x13 _x10 _x7 h3 h0 _x19 _x8 _x16 _x4
theorem c13678 (_x12 : p false 2 3) (_x21 : ¬ p false 5 6) (_x18 : ¬ p false 3 6) (_x19 : p false 4 5) (_x4 : p false 0 4) (_x10 : p false 1 5) (_x5 : p false 0 5) (_x3 : p false 0 3) (_x1 : p false 0 1) (_x15 : p false 2 6) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 4 6 := fun t => c678 h _x5 _x3 _x12 _x15 t _x19
  have h1 : ¬ p false 1 6 := fun t => c360 h _x5 _x3 _x12 _x15 t _x10
  have h2 : ¬ p false 2 5 := fun t => c36 h _x4 _x1 _x8 _x12 t _x19
  exact c12333 h _x12 h2 _x18 h1 _x19 _x21 _x4 _x5 _x10 h0 _x7 _x8
theorem c13679 (_x21 : ¬ p false 5 6) (_x6 : ¬ p false 0 6) (_x18 : ¬ p false 3 6) (_x13 : ¬ p false 2 4) (_x19 : p false 4 5) (_x4 : p false 0 4) (_x10 : p false 1 5) (_x5 : p false 0 5) (_x3 : p false 0 3) (_x1 : p false 0 1) (_x15 : p false 2 6) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 0 2 := fun t => c4881 h _x4 _x3 _x1 t
  have h1 : ¬ p false 2 3 := fun t => c13678 h t _x21 _x18 _x19 _x4 _x10 _x5 _x3 _x1 _x15 _x8 _x7
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c1583 h h0 _x7 h1 _x13 _x6 _x18 t _x21)
  have h3 : p false 1 6 := Classical.byContradiction (fun t => c1585 h h0 _x7 h1 _x13 _x6 t _x18 _x21)
  exact c558 h _x5 _x3 _x8 h3 h2 _x19
theorem c13680 (_x3 : p false 0 3) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c13627 h t _x32 _x15 _x37 _x29 _x7)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c13650 h t _x3 _x32 _x15 _x37 _x29 _x7)
  have h5 : ¬ p true 1 5 := fun t => c13659 h t h4 _x3 h0 _x32 _x15 h1 _x37 h3 _x7
  have h6 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h5)
  have h7 : ¬ p true 0 4 := fun t => c13669 h t _x3 _x32 _x15 _x37 _x29 _x7
  have h8 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h7)
  have h9 : ¬ p false 0 2 := fun t => c4881 h h8 _x3 h0 t
  have h10 : ¬ p true 4 5 := fun t => c13676 h t h8 h6 h4 _x3 h0 _x32 _x15 h1 h2 h3 _x7
  have h11 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h10)
  have h12 : ¬ p false 2 4 := fun t => c13663 h t h11 h6 h4 _x3 h0 _x15 h2 h3 _x7
  have h13 : ¬ p false 3 6 := fun t => c13644 h t h11 h8 h6 _x3 h0 _x15 h2 h3 _x7
  have h14 : ¬ p false 0 6 := fun t => c13677 h t h12 h11 h8 h6 h4 _x3 _x15 h2 h3 _x7
  have h15 : p false 5 6 := Classical.byContradiction (fun t => c13679 h t h14 h13 h12 h11 h8 h6 h4 _x3 h0 _x15 h3 _x7)
  have h16 : ¬ p false 2 3 := fun t => c294 h _x3 h0 h6 h15 _x15 t
  have h17 : ¬ p false 4 6 := fun t => c504 h h4 h0 h3 h2 t h15
  have h18 : ¬ p false 1 6 := fun t => c548 h _x3 h0 t h15 h11 h2
  exact c1586 h h9 _x7 h16 h12 h14 h18 h13 h17
theorem c13681 (_x2 : p false 0 2) (_x4 : ¬ p false 0 4) (_x6 : ¬ p false 0 6) (_x13 : p false 2 4) (_x18 : p false 3 6) (_x10 : ¬ p false 1 5) (_x5 : ¬ p false 0 5) (_x3 : ¬ p false 0 3) (_x1 : p false 0 1) (_x15 : p false 2 6) (_x16 : p false 3 4) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 1 6 := fun t => c184 h _x2 _x1 t _x18 _x16 _x13
  have h1 : ¬ p false 1 4 := fun t => c172 h _x2 _x1 t _x16 _x18 _x15
  exact c863 h _x3 _x4 _x5 _x6 _x7 h1 _x10 h0
theorem c13682 (_x40 : p true 4 5) (_x18 : p false 3 6) (_x10 : ¬ p false 1 5) (_x25 : p true 0 4) (_x5 : ¬ p false 0 5) (_x3 : ¬ p false 0 3) (_x1 : p false 0 1) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x27 : p true 0 6) (_x16 : p false 3 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h2 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : ¬ p true 2 5 := fun t => c485 h _x27 _x25 _x40 t h3 _x32
  have h5 : ¬ p true 2 3 := fun t => c117 h _x25 h2 t h3 h0 _x40
  have h6 : ¬ p true 2 4 := fun t => c501 h _x27 h1 _x40 t h3 _x32
  have h7 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h4)
  have h8 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h5)
  have h9 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h6)
  have h10 : ¬ p false 0 6 := fun t => c158 h t _x1 _x8 _x16 h9 _x15
  have h11 : ¬ p false 0 4 := fun t => c162 h t _x1 _x8 _x18 _x15 h9
  have h12 : ¬ p false 0 2 := fun t => c13681 h t h11 h10 h9 _x18 _x10 _x5 _x3 _x1 _x15 _x16 _x7
  have h13 : p true 0 2 := Classical.byContradiction (fun t => c2 h h12 t)
  have h14 : ¬ p true 4 6 := fun t => c435 h _x27 h13 h3 h0 _x40 t
  have h15 : ¬ p true 5 6 := fun t => c441 h _x25 h13 h3 _x32 t _x40
  have h16 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h14)
  have h17 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h15)
  have h18 : ¬ p false 1 6 := fun t => c802 h t _x8 _x16 h9 h7 h17
  exact c9488 h _x3 _x10 _x16 h18 h9 h10 h8 h11 h17 _x15 _x7 h12 h7 h16
theorem c13683 (_x13 : p false 2 4) (_x18 : p false 3 6) (_x10 : ¬ p false 1 5) (_x25 : p true 0 4) (_x5 : ¬ p false 0 5) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c13627 h t _x32 _x15 _x37 _x29 _x7)
  have h4 : ¬ p false 0 3 := fun t => c13680 h t _x32 _x15 _x37 _x29 _x7
  have h5 : ¬ p true 4 5 := fun t => c13682 h t _x18 _x10 _x25 _x5 h4 h3 _x32 _x15 h2 h1 h0 _x7
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h5)
  have h7 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h8 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h9 : p true 0 3 := Classical.byContradiction (fun t => c3 h h4 t)
  have h10 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h11 : ¬ p false 0 6 := fun t => c158 h t h3 h0 h1 _x13 _x15
  have h12 : ¬ p false 0 4 := fun t => c162 h t h3 h0 _x18 _x15 _x13
  have h13 : ¬ p false 0 2 := fun t => c13681 h t h12 h11 _x13 _x18 _x10 _x5 h4 h3 _x15 h1 _x7
  have h14 : p true 0 2 := Classical.byContradiction (fun t => c2 h h13 t)
  have h15 : ¬ p true 5 6 := fun t => c13557 h _x25 h5 t _x5 h4 h6 h13 _x10 _x32 _x15 _x37 _x29 _x7
  have h16 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h15)
  have h17 : ¬ p false 2 3 := fun t => c13566 h t h16 _x5 h4 h6 h13 _x10 _x32 _x15 h2 h1 h0 _x7
  have h18 : p true 2 3 := Classical.byContradiction (fun t => c12 h h17 t)
  have h19 : ¬ p true 2 5 := fun t => c359 h h2 h9 h18 t h7 _x32
  have h20 : ¬ p true 3 5 := fun t => c327 h h2 h14 h18 t h7 _x32
  have h21 : ¬ p true 4 6 := fun t => c237 h _x25 h9 h18 h10 _x32 t
  have h22 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h19)
  have h23 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h20)
  have h24 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h21)
  have h25 : ¬ p false 1 6 := fun t => c13393 h h23 h3 h8 h22 t _x18 h7 h18 _x13 h6 h24
  exact c9406 h h25 _x5 _x10 h11 h4 _x15 _x7 h23 h13 h22 h24
theorem c13684 (_x18 : p false 3 6) (_x10 : ¬ p false 1 5) (_x25 : p true 0 4) (_x5 : ¬ p false 0 5) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h2 : ¬ p false 0 3 := fun t => c13680 h t _x32 _x15 _x37 _x29 _x7
  have h3 : p true 0 3 := Classical.byContradiction (fun t => c3 h h2 t)
  have h4 : p false 0 1 := Classical.byContradiction (fun t => c13627 h t _x32 _x15 _x37 _x29 _x7)
  have h5 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h6 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h8 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h9 : ¬ p true 4 5 := fun t => c13682 h t _x18 _x10 _x25 _x5 h2 h4 _x32 _x15 h5 h6 h7 _x7
  have h10 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h9)
  have h11 : ¬ p false 2 4 := fun t => c13683 h t _x18 _x10 _x25 _x5 _x32 _x15 _x37 _x29 _x7
  have h12 : p true 2 4 := Classical.byContradiction (fun t => c13 h h11 t)
  have h13 : ¬ p true 5 6 := fun t => c475 h h5 _x25 h12 h8 h0 t
  have h14 : ¬ p true 2 5 := fun t => c479 h h5 _x25 h12 t h0 _x32
  have h15 : ¬ p true 3 5 := fun t => c127 h _x25 h3 t h0 h8 h12
  have h16 : ¬ p true 4 6 := fun t => c491 h h5 h1 h0 h8 h12 t
  have h17 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h13)
  have h18 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h14)
  have h19 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h15)
  have h20 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h16)
  have h21 : ¬ p false 0 6 := fun t => c502 h t h4 h7 h6 h10 h17
  have h22 : ¬ p false 0 2 := fun t => c280 h t h4 h7 h19 h17 _x15
  have h23 : ¬ p false 1 6 := fun t => c806 h t h7 h6 h10 h18 _x15
  exact c9406 h h23 _x5 _x10 h21 h2 _x15 _x7 h19 h22 h18 h20
theorem c13685 (_x10 : ¬ p false 1 5) (_x25 : p true 0 4) (_x5 : ¬ p false 0 5) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h1 : ¬ p false 0 3 := fun t => c13680 h t _x32 _x15 _x37 _x29 _x7
  have h2 : p true 0 3 := Classical.byContradiction (fun t => c3 h h1 t)
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c13627 h t _x32 _x15 _x37 _x29 _x7)
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h5 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h8 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h9 : ¬ p false 3 6 := fun t => c13684 h t _x10 _x25 _x5 _x32 _x15 _x37 _x29 _x7
  have h10 : p true 3 6 := Classical.byContradiction (fun t => c18 h h9 t)
  have h11 : ¬ p true 4 5 := fun t => c581 h _x25 h2 h10 _x32 h8 t
  have h12 : ¬ p true 2 5 := fun t => c367 h h0 h2 h10 _x32 h7 t
  have h13 : ¬ p true 2 3 := fun t => c371 h h4 h0 h8 h7 t h10
  have h14 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h11)
  have h15 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h12)
  have h16 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h13)
  have h17 : ¬ p false 0 2 := fun t => c40 h t h3 h6 h5 h14 h15
  have h18 : ¬ p false 5 6 := fun t => c13566 h h16 t _x5 h1 h14 h17 _x10 _x32 _x15 h4 h5 h6 _x7
  have h19 : ¬ p true 5 6 := fun t => c13557 h _x25 h11 t _x5 h1 h14 h17 _x10 _x32 _x15 _x37 _x29 _x7
  exact c21 h h18 h19
theorem c13686 (_x2 : p false 0 2) (_x18 : p false 3 6) (_x10 : p false 1 5) (_x25 : p true 0 4) (_x26 : p true 0 5) (_x24 : p true 0 3) (_x1 : p false 0 1) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : ¬ p false 4 6 := fun t => c160 h _x2 _x1 h1 h0 t _x15
  have h3 : ¬ p false 1 4 := fun t => c172 h _x2 _x1 t h0 _x18 _x15
  have h4 : ¬ p false 3 5 := fun t => c292 h _x2 _x1 _x10 t _x18 _x15
  have h5 : p true 4 6 := Classical.byContradiction (fun t => c20 h h2 t)
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c9 h h3 t)
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c17 h h4 t)
  have h8 : ¬ p true 2 3 := fun t => c237 h _x25 _x24 t _x28 _x32 h5
  have h9 : ¬ p true 2 5 := fun t => c487 h _x26 _x25 h5 _x32 _x28 t
  have h10 : ¬ p true 5 6 := fun t => c577 h _x25 _x24 h7 t _x32 h6
  have h11 : ¬ p true 1 5 := fun t => c573 h _x25 _x24 h7 t _x32 h5
  have h12 : ¬ p true 3 6 := fun t => c593 h _x26 _x25 h6 _x32 t h7
  have h13 : ¬ p true 4 5 := fun t => c575 h _x27 _x24 h7 t h6 _x32
  exact c1687 h _x29 h8 _x37 h12 h11 h9 h13 h10
theorem c13687 (_x40 : p true 4 5) (_x23 : p true 0 2) (_x10 : p false 1 5) (_x25 : p true 0 4) (_x26 : p true 0 5) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x27 : p true 0 6) (_x16 : p false 3 4) (_x8 : p false 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 2 5 := fun t => c485 h _x27 _x25 _x40 t _x28 _x32
  have h1 : ¬ p true 4 6 := fun t => c439 h _x26 _x23 _x28 _x32 t _x40
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h0)
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h1)
  exact c808 h _x10 _x8 _x16 h3 _x15 h2
theorem c13688 (_x31 : p true 1 5) (_x34 : p true 2 4) (_x10 : p false 1 5) (_x25 : p true 0 4) (_x26 : p true 0 5) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x27 : p true 0 6) (_x16 : p false 3 4) (_x8 : p false 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 4 6 := fun t => c491 h _x27 _x26 _x31 _x28 _x34 t
  have h1 : ¬ p true 2 5 := fun t => c479 h _x27 _x25 _x34 t _x31 _x32
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h0)
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h1)
  exact c808 h _x10 _x8 _x16 h2 _x15 h3
theorem c13689 (_x41 : p true 4 6) (_x31 : ¬ p true 1 5) (_x39 : ¬ p true 3 6) (_x42 : ¬ p true 5 6) (_x40 : ¬ p true 4 5) (_x25 : p true 0 4) (_x26 : p true 0 5) (_x24 : p true 0 3) (_x32 : p true 1 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 2 3 := fun t => c237 h _x25 _x24 t _x28 _x32 _x41
  have h1 : ¬ p true 2 5 := fun t => c487 h _x26 _x25 _x41 _x32 _x28 t
  exact c1687 h _x29 h0 _x37 _x39 _x31 h1 _x40 _x42
theorem c13690 (_x18 : p false 3 6) (_x25 : p true 0 4) (_x5 : ¬ p false 0 5) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c13685 h t _x25 _x5 _x32 _x15 _x37 _x29 _x7)
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h2 : ¬ p false 0 3 := fun t => c13680 h t _x32 _x15 _x37 _x29 _x7
  have h3 : p true 0 3 := Classical.byContradiction (fun t => c3 h h2 t)
  have h4 : p false 0 1 := Classical.byContradiction (fun t => c13627 h t _x32 _x15 _x37 _x29 _x7)
  have h5 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h6 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h8 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h9 : ¬ p false 0 2 := fun t => c13686 h t _x18 h0 _x25 h1 h3 h4 _x32 _x15 h5 _x37 _x29 h8
  have h10 : p true 0 2 := Classical.byContradiction (fun t => c2 h h9 t)
  have h11 : ¬ p true 4 5 := fun t => c13687 h t h10 h0 _x25 h1 _x32 _x15 h5 h6 h7 h8
  have h12 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h11)
  have h13 : ¬ p false 0 6 := fun t => c530 h t h4 h0 h12 h6 _x18
  have h14 : ¬ p false 2 4 := fun t => c818 h h0 h7 _x18 _x15 t h12
  have h15 : p true 2 4 := Classical.byContradiction (fun t => c13 h h14 t)
  have h16 : ¬ p true 5 6 := fun t => c477 h h1 _x25 h15 h8 _x32 t
  have h17 : ¬ p true 3 6 := fun t => c247 h _x25 h3 t _x32 h8 h15
  have h18 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h16)
  have h19 : ¬ p false 0 4 := fun t => c534 h t h4 h0 h18 _x18 h6
  have h20 : ¬ p true 1 5 := fun t => c13688 h t h15 h0 _x25 h1 _x32 _x15 h5 h6 h7 h8
  have h21 : ¬ p true 4 6 := fun t => c13689 h t h20 h17 h16 h11 _x25 h1 h3 _x32 _x37 _x29 h8
  have h22 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h21)
  have h23 : ¬ p false 2 5 := fun t => c808 h h0 h7 h6 h22 _x15 t
  have h24 : ¬ p false 2 3 := fun t => c798 h h0 h7 t _x15 h22 h12
  exact c916 h h2 h19 _x5 h13 _x7 h24 h14 h23
theorem c13691 (_x2 : p false 0 2) (_x33 : ¬ p true 2 3) (_x41 : p true 4 6) (_x42 : p true 5 6) (_x35 : ¬ p true 2 5) (_x34 : ¬ p true 2 4) (_x10 : p false 1 5) (_x25 : p true 0 4) (_x24 : p true 0 3) (_x1 : p false 0 1) (_x32 : p true 1 6) (_x16 : p false 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : ¬ p false 3 5 := fun t => c64 h _x2 _x1 _x10 t _x16 h1
  have h4 : ¬ p false 4 5 := fun t => c40 h _x2 _x1 h2 _x16 t h0
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17 h h3 t)
  have h6 : p true 4 5 := Classical.byContradiction (fun t => c19 h h4 t)
  have h7 : ¬ p true 1 4 := fun t => c577 h _x25 _x24 h5 _x42 _x32 t
  have h8 : ¬ p true 1 5 := fun t => c573 h _x25 _x24 h5 t _x32 _x41
  have h9 : ¬ p true 0 2 := fun t => c321 h _x24 t _x28 _x32 _x42 h5
  have h10 : ¬ p true 0 1 := fun t => c545 h _x24 t _x32 _x41 h6 h5
  exact c1211 h h10 _x29 h7 h8 h9 _x33 _x34 _x35
theorem c13692 (_x25 : p true 0 4) (_x5 : ¬ p false 0 5) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h1 : ¬ p false 0 3 := fun t => c13680 h t _x32 _x15 _x37 _x29 _x7
  have h2 : p true 0 3 := Classical.byContradiction (fun t => c3 h h1 t)
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c13627 h t _x32 _x15 _x37 _x29 _x7)
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h5 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h8 : p false 1 5 := Classical.byContradiction (fun t => c13685 h t _x25 _x5 _x32 _x15 _x37 _x29 _x7)
  have h9 : ¬ p false 3 6 := fun t => c13690 h t _x25 _x5 _x32 _x15 _x37 _x29 _x7
  have h10 : p true 3 6 := Classical.byContradiction (fun t => c18 h h9 t)
  have h11 : ¬ p true 2 4 := fun t => c247 h _x25 h2 h10 _x32 h7 t
  have h12 : ¬ p true 2 5 := fun t => c367 h h0 h2 h10 _x32 h7 t
  have h13 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h11)
  have h14 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h12)
  have h15 : ¬ p false 5 6 := fun t => c804 h h8 h6 h5 h13 _x15 t
  have h16 : ¬ p false 4 6 := fun t => c808 h h8 h6 h5 t _x15 h14
  have h17 : p true 5 6 := Classical.byContradiction (fun t => c21 h h15 t)
  have h18 : p true 4 6 := Classical.byContradiction (fun t => c20 h h16 t)
  have h19 : ¬ p true 2 3 := fun t => c357 h h0 h2 t h7 _x32 h17
  have h20 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h19)
  have h21 : ¬ p false 0 4 := fun t => c58 h t h3 h8 h14 h20 h5
  have h22 : ¬ p false 0 2 := fun t => c13691 h t h19 h18 h17 h12 h11 h8 _x25 h2 h3 _x32 h5 _x29 h7
  have h23 : p true 0 2 := Classical.byContradiction (fun t => c2 h h22 t)
  have h24 : p false 1 6 := Classical.byContradiction (fun t => c1113 h h22 h1 h21 _x5 t h9 h16 h15)
  have h25 : ¬ p true 4 5 := fun t => c13687 h t h23 h8 _x25 h0 _x32 _x15 h4 h5 h6 h7
  have h26 : ¬ p false 4 5 := fun t => c806 h h24 h6 h5 t h14 _x15
  exact c19 h h26 h25
theorem c13693 (_x18 : p false 3 6) (_x31 : p true 1 5) (_x4 : p false 0 4) (_x26 : p true 0 5) (_x24 : p true 0 3) (_x1 : p false 0 1) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x27 : p true 0 6) (_x8 : p false 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p false 2 4 := fun t => c162 h _x4 _x1 _x8 _x18 _x15 t
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c13 h h0 t)
  have h2 : ¬ p true 4 5 := fun t => c501 h _x27 _x26 t h1 _x28 _x32
  have h3 : ¬ p true 4 6 := fun t => c491 h _x27 _x26 _x31 _x28 h1 t
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h2)
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h3)
  have h6 : ¬ p false 5 6 := fun t => c512 h _x4 _x1 _x8 _x18 t h4
  have h7 : ¬ p false 2 3 := fun t => c156 h _x4 _x1 _x8 t _x15 h5
  have h8 : p true 5 6 := Classical.byContradiction (fun t => c21 h h6 t)
  have h9 : p true 2 3 := Classical.byContradiction (fun t => c12 h h7 t)
  exact c357 h _x26 _x24 h9 _x28 _x32 h8
theorem c13694 (_x10 : ¬ p false 1 5) (_x5 : ¬ p false 0 5) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p true 0 4 := fun t => c13692 h t _x5 _x32 _x15 _x37 _x29 _x7
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h0)
  have h2 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h3 : ¬ p false 0 3 := fun t => c13680 h t _x32 _x15 _x37 _x29 _x7
  have h4 : p true 0 3 := Classical.byContradiction (fun t => c3 h h3 t)
  have h5 : p false 0 1 := Classical.byContradiction (fun t => c13627 h t _x32 _x15 _x37 _x29 _x7)
  have h6 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h7 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h9 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h10 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h11 : ¬ p false 3 6 := fun t => c13693 h t h10 h1 h2 h4 h5 _x32 _x15 h6 h8 h9
  have h12 : p true 3 6 := Classical.byContradiction (fun t => c18 h h11 t)
  have h13 : ¬ p true 2 5 := fun t => c367 h h2 h4 h12 _x32 h9 t
  have h14 : ¬ p true 2 3 := fun t => c371 h h6 h2 h10 h9 t h12
  have h15 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h13)
  have h16 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h14)
  have h17 : ¬ p false 4 5 := fun t => c36 h h1 h5 h8 h16 h15 t
  have h18 : ¬ p false 4 6 := fun t => c156 h h1 h5 h8 h16 _x15 t
  have h19 : ¬ p false 1 6 := fun t => c178 h h1 h5 t _x15 h16 h7
  have h20 : p true 4 5 := Classical.byContradiction (fun t => c19 h h17 t)
  have h21 : p true 4 6 := Classical.byContradiction (fun t => c20 h h18 t)
  have h22 : ¬ p true 2 4 := fun t => c501 h h6 h2 h20 t h9 _x32
  have h23 : ¬ p false 0 6 := fun t => c12390 h h15 h1 _x15 _x37 _x10 h5 h21 _x7 _x29 t
  have h24 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h22)
  have h25 : p false 3 5 := Classical.byContradiction (fun t => c1874 h _x5 _x10 t h17 h23 h19 h11 h18)
  exact c42 h h1 h5 h8 h25 h15 h24
theorem c13695 (_x18 : p false 3 6) (_x10 : p false 1 5) (_x4 : p false 0 4) (_x26 : p true 0 5) (_x24 : p true 0 3) (_x1 : p false 0 1) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x27 : p true 0 6) (_x16 : p false 3 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : ¬ p false 2 4 := fun t => c162 h _x4 _x1 _x8 _x18 _x15 t
  have h2 : ¬ p false 5 6 := fun t => c534 h _x4 _x1 _x10 t _x18 _x16
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c13 h h1 t)
  have h4 : p true 5 6 := Classical.byContradiction (fun t => c21 h h2 t)
  have h5 : ¬ p true 4 5 := fun t => c501 h _x27 _x26 t h3 h0 _x32
  have h6 : ¬ p true 2 3 := fun t => c357 h _x26 _x24 t h0 _x32 h4
  have h7 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h5)
  have h8 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h6)
  have h9 : ¬ p false 0 6 := fun t => c530 h t _x1 _x10 h7 _x16 _x18
  have h10 : ¬ p false 0 2 := fun t => c84 h _x4 t h8 _x8 _x10 h7
  have h11 : ¬ p false 4 6 := fun t => c798 h _x10 _x8 h8 _x15 t h7
  have h12 : ¬ p false 2 5 := fun t => c58 h _x4 _x1 _x10 t h8 _x16
  have h13 : ¬ p false 1 6 := fun t => c178 h _x4 _x1 t _x15 h8 _x16
  exact c1574 h h10 _x7 h1 h12 h9 h13 h11 h2
theorem c13696 (_x5 : ¬ p false 0 5) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 0 3 := fun t => c13680 h t _x32 _x15 _x37 _x29 _x7
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c3 h h0 t)
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c13627 h t _x32 _x15 _x37 _x29 _x7)
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h4 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h7 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h8 : ¬ p true 0 4 := fun t => c13692 h t _x5 _x32 _x15 _x37 _x29 _x7
  have h9 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h8)
  have h10 : p false 1 5 := Classical.byContradiction (fun t => c13694 h t _x5 _x32 _x15 _x37 _x29 _x7)
  have h11 : ¬ p false 3 6 := fun t => c13695 h t h10 h9 h7 h1 h2 _x32 _x15 h3 h4 h5 _x7
  have h12 : p true 3 6 := Classical.byContradiction (fun t => c18 h h11 t)
  have h13 : ¬ p true 2 5 := fun t => c367 h h7 h1 h12 _x32 h6 t
  have h14 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h13)
  have h15 : ¬ p false 4 6 := fun t => c808 h h10 h5 h4 t _x15 h14
  have h16 : ¬ p false 0 2 := fun t => c98 h h9 t h14 h10 h5 h4
  have h17 : ¬ p false 2 3 := fun t => c58 h h9 h2 h10 h14 t h4
  have h18 : p true 4 6 := Classical.byContradiction (fun t => c20 h h15 t)
  have h19 : p true 0 2 := Classical.byContradiction (fun t => c2 h h16 t)
  have h20 : p true 2 3 := Classical.byContradiction (fun t => c12 h h17 t)
  have h21 : ¬ p true 1 4 := fun t => c235 h h3 h1 h20 h6 t h18
  have h22 : ¬ p true 3 5 := fun t => c319 h h7 h19 h6 _x32 h12 t
  have h23 : ¬ p true 5 6 := fun t => c357 h h7 h1 h20 h6 _x32 t
  have h24 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h21)
  have h25 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h22)
  have h26 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h23)
  have h27 : ¬ p false 0 6 := fun t => c470 h t h9 h24 h10 h14 _x15
  have h28 : ¬ p false 2 4 := fun t => c816 h h24 h5 h25 h26 _x15 t
  have h29 : ¬ p false 1 6 := fun t => c546 h h9 h2 t h26 h25 h4
  exact c1586 h h16 _x7 h17 h28 h27 h29 h11 h15
theorem c13697 (_x25 : p true 0 4) (_x18 : p false 3 6) (_x10 : ¬ p false 1 5) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c13627 h t _x32 _x15 _x37 _x29 _x7)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c13696 h t _x32 _x15 _x37 _x29 _x7)
  have h3 : ¬ p false 0 3 := fun t => c13680 h t _x32 _x15 _x37 _x29 _x7
  have h4 : p true 0 3 := Classical.byContradiction (fun t => c3 h h3 t)
  have h5 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h6 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h7 : ¬ p false 2 5 := fun t => c282 h h2 h0 h1 _x18 _x15 t
  have h8 : p true 2 5 := Classical.byContradiction (fun t => c14 h h7 t)
  have h9 : ¬ p true 2 3 := fun t => c359 h h6 h4 t h8 h5 _x32
  have h10 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h9)
  have h11 : ¬ p false 5 6 := fun t => c276 h h2 h0 h1 h10 _x15 t
  have h12 : p true 5 6 := Classical.byContradiction (fun t => c21 h h11 t)
  have h13 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h14 : ¬ p true 3 5 := fun t => c365 h h6 h4 t h8 h13 _x32
  have h15 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h16 : ¬ p true 4 5 := fun t => c485 h h6 _x25 t h8 h13 _x32
  have h17 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h16)
  have h18 : ¬ p false 0 2 := fun t => c658 h h2 t _x15 _x18 h15 h17
  have h19 : ¬ p false 0 6 := fun t => c740 h t h2 h17 h15 h10 _x15
  exact c13568 h _x25 h14 h16 h12 h19 h9 h2 h3 h17 h18 _x10 _x15 h6 _x29 _x7
theorem c13698 (_x18 : p false 3 6) (_x10 : ¬ p false 1 5) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c13696 h t _x32 _x15 _x37 _x29 _x7)
  have h2 : ¬ p false 0 3 := fun t => c13680 h t _x32 _x15 _x37 _x29 _x7
  have h3 : p true 0 3 := Classical.byContradiction (fun t => c3 h h2 t)
  have h4 : p false 0 1 := Classical.byContradiction (fun t => c13627 h t _x32 _x15 _x37 _x29 _x7)
  have h5 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h6 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h8 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h9 : ¬ p false 2 5 := fun t => c282 h h1 h4 h7 _x18 _x15 t
  have h10 : p true 2 5 := Classical.byContradiction (fun t => c14 h h9 t)
  have h11 : ¬ p true 3 5 := fun t => c365 h h5 h3 t h10 h8 _x32
  have h12 : ¬ p true 2 3 := fun t => c359 h h5 h3 t h10 h0 _x32
  have h13 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h11)
  have h14 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h12)
  have h15 : ¬ p false 1 6 := fun t => c298 h h1 h4 t _x15 h14 h13
  have h16 : ¬ p false 5 6 := fun t => c276 h h1 h4 h7 h14 _x15 t
  have h17 : ¬ p true 0 4 := fun t => c13697 h t _x18 _x10 _x32 _x15 _x37 _x29 _x7
  have h18 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h17)
  have h19 : ¬ p true 0 5 := fun t => c13693 h _x18 h0 h18 t h3 h4 _x32 _x15 h5 h7 h8
  have h20 : ¬ p false 2 4 := fun t => c162 h h18 h4 h7 _x18 _x15 t
  have h21 : ¬ p false 4 6 := fun t => c726 h h1 h18 t _x15 h14 h13
  have h22 : p true 2 4 := Classical.byContradiction (fun t => c13 h h20 t)
  have h23 : p true 4 6 := Classical.byContradiction (fun t => c20 h h21 t)
  have h24 : ¬ p true 0 1 := fun t => c407 h h5 t h0 h10 h22 h23
  have h25 : p true 0 2 := Classical.byContradiction (fun t => c1011 h h24 t h17 h19 _x29 h12 _x37 h11)
  have h26 : ¬ p true 1 4 := fun t => c3310 h h19 h17 h24 h12 t h0 _x37 h23 h11 _x29 h10
  have h27 : ¬ p false 0 6 := fun t => c12447 h _x15 h14 h1 h25 h18 _x37 _x10 h4 h23 _x7 _x29 t
  have h28 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h26)
  have h29 : p false 0 2 := Classical.byContradiction (fun t => c1574 h t _x7 h20 h9 h27 h15 h21 h16)
  exact c172 h h29 h4 h28 h6 _x18 _x15
theorem c13699 (_x25 : p true 0 4) (_x39 : p true 3 6) (_x31 : p true 1 5) (_x5 : p false 0 5) (_x24 : p true 0 3) (_x1 : p false 0 1) (_x32 : p true 1 6) (_x27 : p true 0 6) (_x16 : p false 3 4) (_x8 : p false 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 2 4 := fun t => c247 h _x25 _x24 _x39 _x32 _x28 t
  have h1 : ¬ p true 4 5 := fun t => c581 h _x25 _x24 _x39 _x32 _x31 t
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h0)
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h1)
  have h4 : ¬ p false 2 5 := fun t => c38 h _x5 _x1 _x8 _x16 h2 t
  have h5 : ¬ p false 2 3 := fun t => c34 h _x5 _x1 _x8 t h2 h3
  have h6 : p true 2 5 := Classical.byContradiction (fun t => c14 h h4 t)
  have h7 : p true 2 3 := Classical.byContradiction (fun t => c12 h h5 t)
  exact c359 h _x27 _x24 h7 h6 _x31 _x32
theorem c13700 (_x35 : p true 2 5) (_x39 : p true 3 6) (_x31 : p true 1 5) (_x5 : p false 0 5) (_x24 : p true 0 3) (_x1 : p false 0 1) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h2 : ¬ p true 0 4 := fun t => c13699 h t _x39 _x31 _x5 _x24 _x1 _x32 _x27 h1 h0 _x28
  have h3 : ¬ p true 3 5 := fun t => c365 h _x27 _x24 t _x35 _x28 _x32
  have h4 : ¬ p true 2 3 := fun t => c359 h _x27 _x24 t _x35 _x31 _x32
  have h5 : ¬ p true 0 5 := fun t => c367 h t _x24 _x39 _x32 _x28 _x35
  have h6 : ¬ p true 0 2 := fun t => c333 h _x24 t _x35 _x31 _x32 _x39
  have h7 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h4)
  have h8 : p true 0 1 := Classical.byContradiction (fun t => c1011 h t h6 h2 h5 _x29 h4 _x37 h3)
  have h9 : ¬ p false 5 6 := fun t => c276 h _x5 _x1 h0 h7 _x15 t
  have h10 : ¬ p true 5 6 := fun t => c269 h _x24 h8 _x28 _x35 t _x39
  exact c21 h h9 h10
theorem c13701 (_x40 : p true 4 5) (_x34 : p true 2 4) (_x25 : ¬ p true 0 4) (_x39 : p true 3 6) (_x31 : p true 1 5) (_x5 : p false 0 5) (_x24 : p true 0 3) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h1 : ¬ p true 0 5 := fun t => c501 h _x27 t _x40 _x34 _x28 _x32
  have h2 : ¬ p true 3 5 := fun t => c759 h _x32 _x28 _x34 _x40 t _x39
  have h3 : ¬ p true 0 2 := fun t => c447 h _x27 t _x34 _x40 _x31 _x32
  have h4 : ¬ p true 2 3 := fun t => c859 h _x32 _x31 _x40 _x34 t _x39
  have h5 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h2)
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1011 h t h3 _x25 h1 _x29 h4 _x37 h2)
  have h7 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h4)
  have h8 : ¬ p false 4 6 := fun t => c726 h _x5 h0 t _x15 h7 h5
  have h9 : ¬ p true 4 6 := fun t => c149 h _x24 h6 _x28 _x34 t _x39
  exact c20 h h8 h9
theorem c13702 (_x10 : ¬ p false 1 5) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 0 5 := Classical.byContradiction (fun t => c13696 h t _x32 _x15 _x37 _x29 _x7)
  have h1 : ¬ p false 0 3 := fun t => c13680 h t _x32 _x15 _x37 _x29 _x7
  have h2 : p true 0 3 := Classical.byContradiction (fun t => c3 h h1 t)
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c13627 h t _x32 _x15 _x37 _x29 _x7)
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h5 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h8 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h9 : ¬ p false 3 6 := fun t => c13698 h t _x10 _x32 _x15 _x37 _x29 _x7
  have h10 : p true 3 6 := Classical.byContradiction (fun t => c18 h h9 t)
  have h11 : ¬ p true 0 4 := fun t => c13699 h t h10 h8 h0 h2 h3 _x32 h4 h5 h6 h7
  have h12 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h11)
  have h13 : ¬ p true 2 5 := fun t => c13700 h t h10 h8 h0 h2 h3 _x32 _x15 h4 _x37 _x29 h7
  have h14 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h13)
  have h15 : ¬ p false 2 4 := fun t => c38 h h0 h3 h6 h5 t h14
  have h16 : p true 2 4 := Classical.byContradiction (fun t => c13 h h15 t)
  have h17 : ¬ p true 4 5 := fun t => c13701 h t h16 h11 h10 h8 h0 h2 _x32 _x15 h4 _x37 _x29 h7
  have h18 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h17)
  have h19 : ¬ p false 1 6 := fun t => c420 h h12 h3 t _x15 h14 h18
  have h20 : ¬ p false 0 2 := fun t => c40 h t h3 h6 h5 h18 h14
  have h21 : ¬ p false 2 3 := fun t => c36 h h12 h3 h6 t h14 h18
  have h22 : p true 0 2 := Classical.byContradiction (fun t => c2 h h20 t)
  have h23 : ¬ p true 5 6 := fun t => c317 h h2 h22 h7 h8 t h10
  have h24 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h23)
  have h25 : ¬ p false 4 6 := fun t => c504 h h0 h3 h6 h5 t h24
  have h26 : ¬ p false 0 6 := fun t => c502 h t h3 h6 h5 h18 h24
  exact c1586 h h20 _x7 h21 h15 h26 h19 h9 h25
theorem c13703 (_x25 : p true 0 4) (_x18 : p false 3 6) (_x10 : p false 1 5) (_x5 : p false 0 5) (_x24 : p true 0 3) (_x1 : p false 0 1) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x27 : p true 0 6) (_x16 : p false 3 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 2 5 := fun t => c282 h _x5 _x1 _x8 _x18 _x15 t
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h h0 t)
  have h2 : ¬ p false 0 2 := fun t => c342 h _x5 t _x15 _x18 _x8 _x10
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : ¬ p true 4 5 := fun t => c485 h _x27 _x25 t h1 h3 _x32
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h4)
  have h6 : ¬ p false 0 6 := fun t => c530 h t _x1 _x10 h5 _x16 _x18
  have h7 : ¬ p false 1 6 := fun t => c538 h _x5 _x1 t _x18 _x16 h5
  have h8 : ¬ p false 4 6 := fun t => c510 h _x5 _x1 _x8 _x18 t h5
  have h9 : ¬ p false 2 4 := fun t => c818 h _x10 _x8 _x18 _x15 t h5
  have h10 : p true 4 6 := Classical.byContradiction (fun t => c20 h h8 t)
  have h11 : p false 5 6 := Classical.byContradiction (fun t => c1574 h h2 _x7 h9 h0 h6 h7 h8 t)
  have h12 : ¬ p true 2 3 := fun t => c237 h _x25 _x24 t h3 _x32 h10
  have h13 : ¬ p false 2 3 := fun t => c276 h _x5 _x1 _x8 t _x15 h11
  exact c12 h h13 h12
theorem c13704 (_x18 : p false 3 6) (_x10 : p false 1 5) (_x5 : p false 0 5) (_x24 : p true 0 3) (_x1 : p false 0 1) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x27 : p true 0 6) (_x16 : p false 3 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 2 5 := fun t => c282 h _x5 _x1 _x8 _x18 _x15 t
  have h1 : ¬ p false 0 2 := fun t => c342 h _x5 t _x15 _x18 _x8 _x10
  have h2 : ¬ p true 0 4 := fun t => c13703 h t _x18 _x10 _x5 _x24 _x1 _x32 _x15 _x27 _x16 _x8 _x7
  have h3 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h2)
  have h4 : ¬ p false 2 4 := fun t => c162 h h3 _x1 _x8 _x18 _x15 t
  have h5 : ¬ p false 4 6 := fun t => c608 h _x5 h3 t _x18 _x8 _x10
  have h6 : ¬ p false 1 6 := fun t => c600 h _x5 h3 _x16 _x18 t _x10
  have h7 : ¬ p false 5 6 := fun t => c534 h h3 _x1 _x10 t _x18 _x16
  have h8 : ¬ p true 4 5 := fun t => c13670 h _x18 t h1 h3 _x10 _x5 _x1 _x32 _x15 _x27 _x16 _x8 _x7
  have h9 : p false 0 6 := Classical.byContradiction (fun t => c1574 h h1 _x7 h4 h0 t h6 h5 h7)
  have h10 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h8)
  exact c602 h h9 h3 h10 _x10 _x8 _x18
theorem c13705 (_x25 : p true 0 4) (_x10 : p false 1 5) (_x5 : p false 0 5) (_x24 : p true 0 3) (_x1 : p false 0 1) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x27 : p true 0 6) (_x16 : p false 3 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 3 6 := fun t => c13704 h t _x10 _x5 _x24 _x1 _x32 _x15 _x27 _x16 _x8 _x7
  have h1 : p true 3 6 := Classical.byContradiction (fun t => c18 h h0 t)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : ¬ p true 2 4 := fun t => c247 h _x25 _x24 h1 _x32 h2 t
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h3)
  have h5 : ¬ p false 0 6 := fun t => c158 h t _x1 _x8 _x16 h4 _x15
  have h6 : ¬ p false 0 2 := fun t => c94 h _x5 t h4 _x16 _x8 _x10
  have h7 : ¬ p false 5 6 := fun t => c804 h _x10 _x8 _x16 h4 _x15 t
  have h8 : ¬ p false 2 5 := fun t => c38 h _x5 _x1 _x8 _x16 h4 t
  have h9 : p true 0 2 := Classical.byContradiction (fun t => c2 h h6 t)
  have h10 : p true 5 6 := Classical.byContradiction (fun t => c21 h h7 t)
  have h11 : p true 2 5 := Classical.byContradiction (fun t => c14 h h8 t)
  have h12 : ¬ p true 1 4 := fun t => c467 h _x27 _x25 t h2 h11 h10
  have h13 : ¬ p true 3 5 := fun t => c321 h _x24 h9 h2 _x32 h10 t
  have h14 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h12)
  have h15 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h13)
  have h16 : ¬ p false 2 3 := fun t => c46 h _x5 _x1 h14 h4 t h15
  have h17 : ¬ p false 1 6 := fun t => c856 h t _x10 h15 _x16 h4 _x15
  exact c1580 h h6 _x7 h16 h8 h5 h17 h0 h7
theorem c13706 (_x13 : p false 2 4) (_x4 : p false 0 4) (_x18 : ¬ p false 3 6) (_x10 : p false 1 5) (_x5 : p false 0 5) (_x1 : p false 0 1) (_x15 : p false 2 6) (_x16 : p false 3 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 0 6 := fun t => c158 h t _x1 _x8 _x16 _x13 _x15
  have h1 : ¬ p false 0 2 := fun t => c94 h _x5 t _x13 _x16 _x8 _x10
  have h2 : ¬ p false 5 6 := fun t => c804 h _x10 _x8 _x16 _x13 _x15 t
  have h3 : ¬ p false 2 5 := fun t => c38 h _x5 _x1 _x8 _x16 _x13 t
  have h4 : ¬ p false 2 3 := fun t => c136 h _x5 _x4 _x13 t _x8 _x10
  have h5 : ¬ p false 1 6 := fun t => c480 h _x5 _x4 _x13 _x15 t _x10
  exact c1580 h h1 _x7 h4 h3 h0 h5 _x18 h2
theorem c13707 (_x14 : p false 2 5) (_x4 : p false 0 4) (_x18 : ¬ p false 3 6) (_x10 : p false 1 5) (_x5 : p false 0 5) (_x24 : p true 0 3) (_x1 : p false 0 1) (_x15 : p false 2 6) (_x16 : p false 3 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 2 4 := fun t => c13706 h t _x4 _x18 _x10 _x5 _x1 _x15 _x16 _x8 _x7
  have h1 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : ¬ p false 4 6 := fun t => c808 h _x10 _x8 _x16 t _x15 _x14
  have h4 : ¬ p false 0 2 := fun t => c98 h _x4 t _x14 _x10 _x8 _x16
  have h5 : ¬ p false 2 3 := fun t => c58 h _x4 _x1 _x10 _x14 t _x16
  have h6 : p true 4 6 := Classical.byContradiction (fun t => c20 h h3 t)
  have h7 : p true 0 2 := Classical.byContradiction (fun t => c2 h h4 t)
  have h8 : ¬ p true 1 4 := fun t => c197 h _x24 h7 h2 t h6 h1
  have h9 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h8)
  have h10 : ¬ p false 0 6 := fun t => c470 h t _x4 h9 _x10 _x14 _x15
  have h11 : ¬ p false 1 6 := fun t => c472 h _x5 _x4 h9 t _x15 _x14
  exact c1586 h h4 _x7 h5 h0 h10 h11 _x18 h3
theorem c13708 (_x2 : p false 0 2) (_x26 : ¬ p true 0 5) (_x38 : ¬ p true 3 5) (_x4 : p false 0 4) (_x18 : ¬ p false 3 6) (_x10 : p false 1 5) (_x5 : p false 0 5) (_x24 : p true 0 3) (_x1 : p false 0 1) (_x15 : p false 2 6) (_x16 : p false 3 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h1 : ¬ p false 2 5 := fun t => c13707 h t _x4 _x18 _x10 _x5 _x24 _x1 _x15 _x16 _x8 _x7
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h h1 t)
  have h3 : ¬ p false 2 4 := fun t => c13706 h t _x4 _x18 _x10 _x5 _x1 _x15 _x16 _x8 _x7
  have h4 : p true 2 4 := Classical.byContradiction (fun t => c13 h h3 t)
  have h5 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h7 : ¬ p false 4 6 := fun t => c160 h _x2 _x1 _x8 _x16 t _x15
  have h8 : ¬ p false 5 6 := fun t => c666 h _x4 _x2 _x15 t h0 _x16
  have h9 : ¬ p false 1 6 := fun t => c218 h _x4 _x2 _x15 t _x8 _x16
  have h10 : p true 4 6 := Classical.byContradiction (fun t => c20 h h7 t)
  have h11 : p true 5 6 := Classical.byContradiction (fun t => c21 h h8 t)
  have h12 : p false 2 3 := Classical.byContradiction (fun t => c12598 h h9 _x18 h8 h1 _x16 t _x24 _x2 _x10 h7 _x7 _x8)
  have h13 : ¬ p true 0 1 := fun t => c149 h _x24 t h6 h4 h10 h5
  have h14 : ¬ p false 4 5 := fun t => c84 h _x4 _x2 h12 _x8 _x10 t
  have h15 : ¬ p false 1 4 := fun t => c86 h _x5 _x2 h12 _x16 t _x10
  have h16 : p true 4 5 := Classical.byContradiction (fun t => c19 h h14 t)
  have h17 : p true 1 4 := Classical.byContradiction (fun t => c9 h h15 t)
  have h18 : ¬ p true 0 2 := fun t => c653 h _x24 t h2 h16 h10 h5
  exact c13175 h _x38 h18 h6 h16 h5 _x26 h13 h11 h2 h17 h4
theorem c13709 (_x12 : p false 2 3) (_x2 : ¬ p false 0 2) (_x14 : ¬ p false 2 5) (_x4 : p false 0 4) (_x18 : ¬ p false 3 6) (_x10 : p false 1 5) (_x5 : p false 0 5) (_x1 : p false 0 1) (_x15 : p false 2 6) (_x16 : p false 3 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 2 4 := fun t => c13706 h t _x4 _x18 _x10 _x5 _x1 _x15 _x16 _x8 _x7
  have h1 : ¬ p false 0 6 := fun t => c372 h t _x5 _x10 _x8 _x12 _x15
  have h2 : ¬ p false 1 6 := fun t => c178 h _x4 _x1 t _x15 _x12 _x16
  have h3 : ¬ p false 4 6 := fun t => c156 h _x4 _x1 _x8 _x12 _x15 t
  exact c1576 h _x2 _x7 h0 _x14 h1 h2 _x18 h3
theorem c13710 (_x11 : ¬ p false 1 6) (_x19 : p false 4 5) (_x20 : ¬ p false 4 6) (_x12 : ¬ p false 2 3) (_x2 : ¬ p false 0 2) (_x14 : ¬ p false 2 5) (_x13 : ¬ p false 2 4) (_x4 : p false 0 4) (_x18 : ¬ p false 3 6) (_x10 : p false 1 5) (_x16 : p false 3 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c1576 h _x2 _x7 _x13 _x14 t _x11 _x18 _x20)
  exact c4720 h h0 _x11 _x12 _x13 _x10 _x7 _x20 _x14 _x19 _x8 _x16 _x4
theorem c13711 (_x20 : ¬ p false 4 6) (_x12 : ¬ p false 2 3) (_x2 : ¬ p false 0 2) (_x14 : ¬ p false 2 5) (_x13 : ¬ p false 2 4) (_x4 : p false 0 4) (_x18 : ¬ p false 3 6) (_x10 : p false 1 5) (_x5 : p false 0 5) (_x24 : p true 0 3) (_x16 : p false 3 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h3 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h4 : ¬ p true 4 5 := fun t => c653 h _x24 h0 h1 t h3 h2
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h4)
  have h6 : p false 1 6 := Classical.byContradiction (fun t => c13710 h t h5 _x20 _x12 _x2 _x14 _x13 _x4 _x18 _x10 _x16 _x8 _x7)
  have h7 : ¬ p false 0 6 := fun t => c620 h t _x5 h5 _x16 _x8 h6
  have h8 : ¬ p false 5 6 := fun t => c596 h _x5 _x4 _x16 _x8 h6 t
  exact c1583 h _x2 _x7 _x12 _x13 h7 _x18 _x20 h8
theorem c13712 (_x32 : p true 1 6) (_x15 : p false 2 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : p false 0 1 := Classical.byContradiction (fun t => c13627 h t _x32 _x15 _x37 _x29 _x7)
  have h5 : ¬ p false 0 3 := fun t => c13680 h t _x32 _x15 _x37 _x29 _x7
  have h6 : p true 0 3 := Classical.byContradiction (fun t => c3 h h5 t)
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c13696 h t _x32 _x15 _x37 _x29 _x7)
  have h8 : p false 1 5 := Classical.byContradiction (fun t => c13702 h t _x32 _x15 _x37 _x29 _x7)
  have h9 : ¬ p false 3 6 := fun t => c13704 h t h8 h7 h6 h4 _x32 _x15 h0 h1 h2 _x7
  have h10 : p true 3 6 := Classical.byContradiction (fun t => c18 h h9 t)
  have h11 : ¬ p true 0 4 := fun t => c13705 h t h8 h7 h6 h4 _x32 _x15 h0 h1 h2 _x7
  have h12 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h11)
  have h13 : ¬ p false 2 4 := fun t => c13706 h t h12 h9 h8 h7 h4 _x15 h1 h2 _x7
  have h14 : ¬ p false 2 5 := fun t => c13707 h t h12 h9 h8 h7 h6 h4 _x15 h1 h2 _x7
  have h15 : p true 2 5 := Classical.byContradiction (fun t => c14 h h14 t)
  have h16 : ¬ p true 3 5 := fun t => c365 h h0 h6 t h15 h3 _x32
  have h17 : ¬ p true 0 5 := fun t => c367 h t h6 h10 _x32 h3 h15
  have h18 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h16)
  have h19 : ¬ p false 0 2 := fun t => c13708 h t h17 h16 h12 h9 h8 h7 h6 h4 _x15 h1 h2 _x7
  have h20 : ¬ p false 2 3 := fun t => c13709 h t h19 h14 h12 h9 h8 h7 h4 _x15 h1 h2 _x7
  have h21 : p false 4 6 := Classical.byContradiction (fun t => c13711 h t h20 h19 h14 h13 h12 h9 h8 h7 h6 h1 h2 _x7)
  have h22 : ¬ p false 0 6 := fun t => c610 h t h7 h8 h2 h1 h21
  have h23 : ¬ p false 1 6 := fun t => c606 h h7 h12 h21 t h2 h18
  have h24 : ¬ p false 5 6 := fun t => c504 h h7 h4 h2 h1 h21 t
  exact c1565 h _x7 h20 h13 h14 h22 h23 h9 h24
theorem c13713 (_x24 : ¬ p true 0 3) (_x2 : p false 0 2) (_x14 : p false 2 5) (_x13 : p false 2 4) (_x22 : p true 0 1) (_x25 : p true 0 4) (_x31 : p true 1 5) (_x11 : p false 1 6) (_x15 : p false 2 6) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : ¬ p false 5 6 := fun t => c802 h _x11 h1 h0 _x13 _x14 t
  have h3 : p true 5 6 := Classical.byContradiction (fun t => c21 h h2 t)
  have h4 : ¬ p true 2 4 := fun t => c475 h _x27 _x25 t _x28 _x31 h3
  have h5 : ¬ p false 4 5 := fun t => c806 h _x11 h1 h0 t _x14 _x15
  have h6 : p true 4 5 := Classical.byContradiction (fun t => c19 h h5 t)
  have h7 : ¬ p true 2 6 := fun t => c483 h _x27 _x25 h6 _x31 _x28 t
  have h8 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h9 : ¬ p false 4 6 := fun t => c216 h h8 _x2 _x13 t _x11 h1
  have h10 : ¬ p false 1 4 := fun t => c220 h h8 _x2 _x15 _x11 t h0
  have h11 : p true 4 6 := Classical.byContradiction (fun t => c20 h h9 t)
  have h12 : p true 1 4 := Classical.byContradiction (fun t => c9 h h10 t)
  have h13 : ¬ p true 0 2 := fun t => c437 h _x25 t _x28 _x31 h3 h11
  have h14 : ¬ p true 2 5 := fun t => c389 h _x25 _x22 _x28 t h3 h11
  exact c13465 h _x24 h12 h13 h7 h14 h4 h6 _x22 _x27 _x37 _x29
theorem c13714 (_x9 : p false 1 4) (_x6 : ¬ p false 0 6) (_x4 : ¬ p false 0 4) (_x2 : p false 0 2) (_x21 : ¬ p false 5 6) (_x19 : ¬ p false 4 5) (_x14 : p false 2 5) (_x13 : p false 2 4) (_x1 : ¬ p false 0 1) (_x18 : p false 3 6) (_x10 : ¬ p false 1 5) (_x11 : p false 1 6) : False := by
  have h0 : ¬ p false 0 3 := fun t => c212 h t _x2 _x13 _x9 _x11 _x18
  have h1 : ¬ p false 3 5 := fun t => c830 h _x11 _x9 _x13 _x14 t _x18
  exact c1068 h _x1 h0 _x4 _x6 _x10 h1 _x19 _x21
theorem c13715 (_x2 : p false 0 2) (_x14 : p false 2 5) (_x13 : p false 2 4) (_x1 : ¬ p false 0 1) (_x25 : p true 0 4) (_x18 : p false 3 6) (_x10 : ¬ p false 1 5) (_x11 : p false 1 6) (_x15 : p false 2 6) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : ¬ p false 5 6 := fun t => c802 h _x11 h2 h1 _x13 _x14 t
  have h4 : p true 5 6 := Classical.byContradiction (fun t => c21 h h3 t)
  have h5 : ¬ p true 2 4 := fun t => c475 h _x27 _x25 t _x28 h0 h4
  have h6 : ¬ p false 4 5 := fun t => c806 h _x11 h2 h1 t _x14 _x15
  have h7 : p true 4 5 := Classical.byContradiction (fun t => c19 h h6 t)
  have h8 : ¬ p true 2 6 := fun t => c483 h _x27 _x25 h7 h0 _x28 t
  have h9 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h10 : ¬ p false 0 4 := fun t => c218 h t _x2 _x15 _x11 h2 h1
  have h11 : ¬ p false 0 6 := fun t => c214 h t _x2 _x13 h1 h2 _x11
  have h12 : p true 0 3 := Classical.byContradiction (fun t => c13713 h t _x2 _x14 _x13 h9 _x25 h0 _x11 _x15 _x27 _x37 _x29 _x28)
  have h13 : ¬ p false 1 4 := fun t => c13714 h t h11 h10 _x2 h3 h6 _x14 _x13 _x1 _x18 _x10 _x11
  have h14 : p true 1 4 := Classical.byContradiction (fun t => c9 h h13 t)
  have h15 : ¬ p true 2 5 := fun t => c467 h _x27 _x25 h14 _x28 t h4
  have h16 : ¬ p true 0 2 := fun t => c431 h _x27 t _x28 h14 h7 h4
  have h17 : ¬ p true 3 6 := fun t => c521 h h12 h9 h14 h7 h4 t
  have h18 : p true 3 5 := Classical.byContradiction (fun t => c1442 h h16 h5 h15 h8 _x29 _x37 t h17)
  have h19 : ¬ p true 4 6 := fun t => c525 h h12 h9 h14 t h4 h18
  have h20 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h19)
  have h21 : ¬ p false 0 3 := fun t => c216 h t _x2 _x13 h20 _x11 h2
  have h22 : ¬ p false 3 5 := fun t => c810 h _x11 h2 t _x14 _x13 h20
  exact c1068 h _x1 h21 h10 h11 _x10 h22 h6 h3
theorem c13716 (_x3 : p false 0 3) (_x12 : p false 2 3) (_x17 : ¬ p false 3 5) (_x9 : p false 1 4) (_x2 : ¬ p false 0 2) (_x21 : ¬ p false 5 6) (_x19 : ¬ p false 4 5) (_x13 : p false 2 4) (_x1 : ¬ p false 0 1) (_x10 : ¬ p false 1 5) (_x11 : p false 1 6) (_x15 : p false 2 6) : False := by
  have h0 : ¬ p false 0 4 := fun t => c240 h t _x3 _x12 _x15 _x11 _x9
  have h1 : ¬ p false 0 6 := fun t => c238 h t _x3 _x12 _x13 _x9 _x11
  exact c1073 h _x1 _x2 h0 h1 _x10 _x17 _x19 _x21
theorem c13717 (_x14 : p false 2 5) (_x13 : p false 2 4) (_x1 : ¬ p false 0 1) (_x25 : p true 0 4) (_x18 : p false 3 6) (_x10 : ¬ p false 1 5) (_x11 : p false 1 6) (_x15 : p false 2 6) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : ¬ p false 4 5 := fun t => c806 h _x11 h3 h2 t _x14 _x15
  have h5 : ¬ p false 5 6 := fun t => c802 h _x11 h3 h2 _x13 _x14 t
  have h6 : p true 4 5 := Classical.byContradiction (fun t => c19 h h4 t)
  have h7 : p true 5 6 := Classical.byContradiction (fun t => c21 h h5 t)
  have h8 : ¬ p false 0 2 := fun t => c13715 h t _x14 _x13 _x1 _x25 _x18 _x10 _x11 _x15 _x27 _x37 _x29 _x28
  have h9 : p true 0 2 := Classical.byContradiction (fun t => c2 h h8 t)
  have h10 : ¬ p true 4 6 := fun t => c435 h _x27 h9 _x28 h1 h6 t
  have h11 : ¬ p true 1 4 := fun t => c431 h _x27 h9 _x28 t h6 h7
  have h12 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h10)
  have h13 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h11)
  have h14 : ¬ p false 3 5 := fun t => c810 h _x11 h3 t _x14 _x13 h12
  have h15 : p true 3 5 := Classical.byContradiction (fun t => c17 h h14 t)
  have h16 : ¬ p true 2 3 := fun t => c263 h _x27 h0 _x28 t h15 h7
  have h17 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h16)
  have h18 : ¬ p false 0 3 := fun t => c13716 h t h17 h14 h13 h8 h5 h4 _x13 _x1 _x10 _x11 _x15
  have h19 : p false 0 6 := Classical.byContradiction (fun t => c1078 h _x1 h8 h18 t _x10 h14 h4 h5)
  have h20 : p false 0 4 := Classical.byContradiction (fun t => c1083 h _x1 h8 h18 t _x10 h14 h4 h5)
  exact c256 h h19 h20 _x13 h17 h3 _x11
theorem c13718 (_x3 : p false 0 3) (_x2 : p false 0 2) (_x35 : p true 2 5) (_x13 : p false 2 4) (_x26 : p true 0 5) (_x11 : p false 1 6) (_x15 : p false 2 6) (_x27 : p true 0 6) (_x16 : p false 3 4) (_x8 : p false 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p false 4 6 := fun t => c216 h _x3 _x2 _x13 t _x11 _x8
  have h1 : ¬ p false 1 4 := fun t => c220 h _x3 _x2 _x15 _x11 t _x16
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c20 h h0 t)
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c9 h h1 t)
  exact c495 h _x27 _x26 _x35 _x28 h3 h2
theorem c13719 (_x41 : p true 4 6) (_x24 : p true 0 3) (_x35 : p true 2 5) (_x13 : p false 2 4) (_x22 : p true 0 1) (_x25 : p true 0 4) (_x31 : p true 1 5) (_x26 : p true 0 5) (_x11 : p false 1 6) (_x15 : p false 2 6) (_x27 : p true 0 6) (_x8 : p false 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 2 4 := fun t => c491 h _x27 _x26 _x31 _x28 t _x41
  have h1 : ¬ p true 2 6 := fun t => c489 h _x26 _x25 _x41 t _x28 _x31
  have h2 : ¬ p true 5 6 := fun t => c389 h _x25 _x22 _x28 _x35 t _x41
  have h3 : ¬ p true 4 5 := fun t => c387 h _x27 _x22 _x28 _x35 t _x41
  have h4 : ¬ p true 3 5 := fun t => c13185 h _x25 t h2 _x41 h1 _x27 h0 _x24 h3 _x22 _x31
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h3)
  have h6 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h4)
  exact c814 h _x11 _x8 h6 h5 _x13 _x15
theorem c13720 (_x30 : p true 1 4) (_x33 : ¬ p true 2 3) (_x36 : ¬ p true 2 6) (_x41 : ¬ p true 4 6) (_x24 : p true 0 3) (_x35 : p true 2 5) (_x25 : p true 0 4) (_x32 : ¬ p true 1 6) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 5 6 := fun t => c467 h _x27 _x25 _x30 _x28 _x35 t
  have h1 : ¬ p true 3 5 := fun t => c129 h _x25 _x24 t _x35 _x28 _x30
  exact c1737 h _x29 _x33 _x37 h1 _x32 _x36 _x41 h0
theorem c13721 (_x21 : ¬ p false 5 6) (_x3 : ¬ p false 0 3) (_x6 : ¬ p false 0 6) (_x4 : ¬ p false 0 4) (_x14 : ¬ p false 2 5) (_x13 : p false 2 4) (_x1 : ¬ p false 0 1) (_x10 : ¬ p false 1 5) (_x11 : p false 1 6) (_x15 : p false 2 6) (_x8 : p false 1 3) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c1069 h _x1 _x3 _x4 _x6 _x10 _x14 t _x21)
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c1070 h _x1 _x3 _x4 _x6 _x10 _x14 t _x21)
  exact c814 h _x11 _x8 h1 h0 _x13 _x15
theorem c13722 (_x40 : p true 4 5) (_x41 : ¬ p true 4 6) (_x3 : ¬ p false 0 3) (_x6 : ¬ p false 0 6) (_x4 : ¬ p false 0 4) (_x14 : ¬ p false 2 5) (_x13 : p false 2 4) (_x1 : ¬ p false 0 1) (_x25 : p true 0 4) (_x10 : ¬ p false 1 5) (_x32 : ¬ p true 1 6) (_x15 : p false 2 6) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h2 : p false 5 6 := Classical.byContradiction (fun t => c13721 h t _x3 _x6 _x4 _x14 _x13 _x1 _x10 h1 _x15 h0)
  have h3 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h5 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h6 : ¬ p true 2 6 := fun t => c483 h _x27 _x25 _x40 h5 _x28 t
  have h7 : ¬ p true 2 3 := fun t => c117 h _x25 h3 t _x28 h5 _x40
  have h8 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h7)
  have h9 : ¬ p true 1 4 := fun t => c13720 h t h7 h6 _x41 h3 h4 _x25 _x32 _x27 _x37 _x29 _x28
  have h10 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h9)
  have h11 : ¬ p false 4 5 := fun t => c800 h h10 h0 h8 _x15 h2 t
  have h12 : ¬ p false 3 5 := fun t => c816 h h10 h0 t h2 _x15 _x13
  exact c1071 h _x1 _x3 _x4 _x6 _x10 _x14 h12 h11
theorem c13723 (_x2 : p false 0 2) (_x14 : ¬ p false 2 5) (_x13 : p false 2 4) (_x1 : ¬ p false 0 1) (_x25 : p true 0 4) (_x10 : ¬ p false 1 5) (_x26 : p true 0 5) (_x32 : ¬ p true 1 6) (_x15 : p false 2 6) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h3 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h4 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h6 : ¬ p false 0 4 := fun t => c218 h t _x2 _x15 h3 h5 h4
  have h7 : ¬ p false 0 6 := fun t => c214 h t _x2 _x13 h4 h5 h3
  have h8 : ¬ p false 0 3 := fun t => c13718 h t _x2 h0 _x13 _x26 h3 _x15 _x27 h4 h5 _x28
  have h9 : p true 0 3 := Classical.byContradiction (fun t => c3 h h8 t)
  have h10 : ¬ p true 4 6 := fun t => c13719 h t h9 h0 _x13 h1 _x25 h2 _x26 h3 _x15 _x27 h5 _x28
  have h11 : p false 5 6 := Classical.byContradiction (fun t => c13721 h t h8 h7 h6 _x14 _x13 _x1 _x10 h3 _x15 h5)
  have h12 : ¬ p true 4 5 := fun t => c13722 h t h10 h8 h7 h6 _x14 _x13 _x1 _x25 _x10 _x32 _x15 _x27 _x37 _x29 _x28
  have h13 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h12)
  have h14 : ¬ p false 3 5 := fun t => c814 h h3 h5 t h13 _x13 _x15
  have h15 : ¬ p false 2 3 := fun t => c790 h h3 h5 t _x13 h13 h11
  have h16 : p true 3 5 := Classical.byContradiction (fun t => c17 h h14 t)
  have h17 : p true 2 3 := Classical.byContradiction (fun t => c12 h h15 t)
  have h18 : ¬ p true 2 6 := fun t => c291 h _x27 h1 h2 h16 h17 t
  have h19 : ¬ p true 3 6 := fun t => c267 h _x27 h1 _x28 h0 h16 t
  have h20 : ¬ p true 2 4 := fun t => c127 h _x25 h9 h16 h2 _x28 t
  have h21 : ¬ p true 1 4 := fun t => c129 h _x25 h9 h16 h0 _x28 t
  exact c9031 h h18 h20 h21 _x37 h19 h17 h16 h1 _x28 _x32 h12
theorem c13724 (_x21 : ¬ p false 5 6) (_x3 : p false 0 3) (_x2 : ¬ p false 0 2) (_x14 : ¬ p false 2 5) (_x13 : p false 2 4) (_x1 : ¬ p false 0 1) (_x25 : p true 0 4) (_x10 : ¬ p false 1 5) (_x11 : p false 1 6) (_x15 : p false 2 6) (_x27 : p true 0 6) (_x8 : p false 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p false 0 4 := fun t => c232 h t _x3 _x8 _x11 _x15 _x13
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h3 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h4 : ¬ p false 0 6 := fun t => c13457 h _x25 h1 h3 _x3 t h2 _x15 _x27 _x8 _x28
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c1074 h _x1 _x2 h0 h4 _x10 _x14 t _x21)
  have h6 : p false 3 5 := Classical.byContradiction (fun t => c1075 h _x1 _x2 h0 h4 _x10 _x14 t _x21)
  exact c814 h _x11 _x8 h6 h5 _x13 _x15
theorem c13725 (_x6 : p false 0 6) (_x24 : ¬ p true 0 3) (_x3 : p false 0 3) (_x23 : p true 0 2) (_x35 : p true 2 5) (_x13 : p false 2 4) (_x25 : p true 0 4) (_x31 : p true 1 5) (_x32 : ¬ p true 1 6) (_x15 : p false 2 6) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : ¬ p false 1 4 := fun t => c230 h _x6 _x3 h0 t _x13 _x15
  have h2 : ¬ p true 5 6 := fun t => c13457 h _x25 _x35 t _x3 _x6 _x31 _x15 _x27 h0 _x28
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c9 h h1 t)
  have h4 : ¬ p true 4 6 := fun t => c451 h _x27 _x23 _x35 _x31 h3 t
  have h5 : ¬ p true 2 6 := fun t => c471 h _x27 _x25 h3 _x31 _x35 t
  have h6 : p true 2 3 := Classical.byContradiction (fun t => c1757 h _x24 _x29 t _x37 _x32 h5 h4 h2)
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c1747 h _x24 _x29 _x37 t _x32 h5 h4 h2)
  exact c89 h _x25 _x23 h6 h7 _x31 h3
theorem c13726 (_x19 : ¬ p false 4 5) (_x24 : ¬ p true 0 3) (_x3 : p false 0 3) (_x2 : ¬ p false 0 2) (_x14 : ¬ p false 2 5) (_x13 : p false 2 4) (_x1 : ¬ p false 0 1) (_x25 : p true 0 4) (_x10 : ¬ p false 1 5) (_x32 : ¬ p true 1 6) (_x15 : p false 2 6) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h3 : ¬ p false 0 6 := fun t => c13725 h t _x24 _x3 h2 h1 _x13 _x25 h0 _x32 _x15 _x27 _x37 _x29 _x28
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h5 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h6 : p false 5 6 := Classical.byContradiction (fun t => c13724 h t _x3 _x2 _x14 _x13 _x1 _x25 _x10 h5 _x15 _x27 h4 _x28)
  have h7 : ¬ p false 0 4 := fun t => c232 h t _x3 h4 h5 _x15 _x13
  have h8 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h9 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h10 : p false 3 5 := Classical.byContradiction (fun t => c1076 h _x1 _x2 h7 h3 _x10 _x14 t _x19)
  have h11 : ¬ p true 2 6 := fun t => c483 h _x27 _x25 h9 h0 _x28 t
  have h12 : ¬ p true 4 6 := fun t => c387 h _x27 h8 _x28 h1 h9 t
  have h13 : ¬ p false 1 4 := fun t => c816 h t h4 h10 h6 _x15 _x13
  have h14 : p true 1 4 := Classical.byContradiction (fun t => c9 h h13 t)
  have h15 : ¬ p true 5 6 := fun t => c467 h _x27 _x25 h14 _x28 h1 t
  have h16 : p true 2 3 := Classical.byContradiction (fun t => c1757 h _x24 _x29 t _x37 _x32 h11 h12 h15)
  have h17 : p true 3 5 := Classical.byContradiction (fun t => c1747 h _x24 _x29 _x37 t _x32 h11 h12 h15)
  exact c89 h _x25 h2 h16 h17 h0 h14
theorem c13727 (_x19 : p false 4 5) (_x21 : p false 5 6) (_x3 : p false 0 3) (_x2 : ¬ p false 0 2) (_x35 : p true 2 5) (_x13 : p false 2 4) (_x22 : p true 0 1) (_x25 : p true 0 4) (_x10 : ¬ p false 1 5) (_x5 : ¬ p false 0 5) (_x32 : ¬ p true 1 6) (_x15 : p false 2 6) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h2 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : ¬ p false 3 5 := fun t => c13547 h _x13 t _x21 _x5 _x3 _x19 _x2 _x10 _x15 _x8 _x7
  have h5 : ¬ p false 2 3 := fun t => c790 h h2 _x8 t _x13 _x19 _x21
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h h4 t)
  have h7 : p true 2 3 := Classical.byContradiction (fun t => c12 h h5 t)
  have h8 : ¬ p true 2 6 := fun t => c291 h _x27 _x22 h1 h6 h7 t
  have h9 : ¬ p true 3 6 := fun t => c267 h _x27 _x22 h3 _x35 h6 t
  have h10 : ¬ p true 1 4 := fun t => c89 h _x25 h0 h7 h6 h1 t
  have h11 : ¬ p true 2 4 := fun t => c63 h _x25 _x22 h1 h6 h7 t
  have h12 : ¬ p true 4 5 := fun t => c25 h _x25 _x22 h3 h7 h6 t
  exact c9031 h h8 h11 h10 _x37 h9 h7 h6 _x22 h3 _x32 h12
theorem c13728 (_x3 : p false 0 3) (_x14 : ¬ p false 2 5) (_x13 : p false 2 4) (_x1 : ¬ p false 0 1) (_x25 : p true 0 4) (_x10 : ¬ p false 1 5) (_x5 : ¬ p false 0 5) (_x15 : p false 2 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h2 : ¬ p true 1 6 := fun t => c13712 h t _x15 _x37 _x29 _x7
  have h3 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h4 : ¬ p false 0 2 := fun t => c13723 h t _x14 _x13 _x1 _x25 _x10 h3 h2 _x15 h1 _x37 _x29 h0
  have h5 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h7 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h8 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h2)
  have h9 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h10 : ¬ p false 0 4 := fun t => c232 h t _x3 h9 h8 _x15 _x13
  have h11 : p false 5 6 := Classical.byContradiction (fun t => c13724 h t _x3 h4 _x14 _x13 _x1 _x25 _x10 h8 _x15 h1 h9 h0)
  have h12 : ¬ p false 4 5 := fun t => c13727 h t h11 _x3 h4 h5 _x13 h6 _x25 _x10 _x5 h2 _x15 h1 _x37 h9 _x7
  have h13 : p true 4 5 := Classical.byContradiction (fun t => c19 h h12 t)
  have h14 : p true 0 3 := Classical.byContradiction (fun t => c13726 h h12 t _x3 h4 _x14 _x13 _x1 _x25 _x10 h2 _x15 h1 _x37 _x29 h0)
  have h15 : ¬ p true 2 6 := fun t => c483 h h1 _x25 h13 h7 h0 t
  have h16 : ¬ p true 4 6 := fun t => c387 h h1 h6 h0 h5 h13 t
  have h17 : ¬ p true 2 3 := fun t => c117 h _x25 h14 t h0 h7 h13
  have h18 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h17)
  have h19 : ¬ p true 1 4 := fun t => c13720 h t h17 h15 h16 h14 h5 _x25 h2 h1 _x37 _x29 h0
  have h20 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h19)
  have h21 : ¬ p false 3 5 := fun t => c816 h h20 h9 t h11 _x15 _x13
  have h22 : ¬ p false 0 6 := fun t => c238 h t _x3 h18 _x13 h20 h8
  exact c1076 h _x1 h4 h10 h22 _x10 _x14 h21 h12
theorem c13729 (_x4 : ¬ p false 0 4) (_x21 : ¬ p false 5 6) (_x3 : ¬ p false 0 3) (_x2 : ¬ p false 0 2) (_x14 : ¬ p false 2 5) (_x13 : p false 2 4) (_x1 : ¬ p false 0 1) (_x10 : ¬ p false 1 5) (_x11 : p false 1 6) (_x15 : p false 2 6) (_x8 : p false 1 3) : False := by
  have h0 : p false 3 5 := Classical.byContradiction (fun t => c1085 h _x1 _x2 _x3 _x4 _x10 _x14 t _x21)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c1084 h _x1 _x2 _x3 _x4 _x10 _x14 t _x21)
  exact c814 h _x11 _x8 h0 h1 _x13 _x15
theorem c13730 (_x21 : ¬ p false 5 6) (_x3 : ¬ p false 0 3) (_x2 : ¬ p false 0 2) (_x14 : ¬ p false 2 5) (_x13 : p false 2 4) (_x1 : ¬ p false 0 1) (_x25 : p true 0 4) (_x10 : ¬ p false 1 5) (_x11 : p false 1 6) (_x15 : p false 2 6) (_x27 : p true 0 6) (_x8 : p false 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h3 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h4 : ¬ p true 1 4 := fun t => c467 h _x27 _x25 t _x28 h1 h3
  have h5 : ¬ p true 2 3 := fun t => c355 h _x27 h0 t _x28 h2 h3
  have h6 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h4)
  have h7 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h5)
  have h8 : p false 0 4 := Classical.byContradiction (fun t => c13729 h t _x21 _x3 _x2 _x14 _x13 _x1 _x10 _x11 _x15 _x8)
  have h9 : ¬ p false 0 6 := fun t => c252 h t h8 h6 _x8 h7 _x15
  have h10 : p false 4 5 := Classical.byContradiction (fun t => c1079 h _x1 _x2 _x3 h9 _x10 _x14 t _x21)
  have h11 : p false 3 5 := Classical.byContradiction (fun t => c1080 h _x1 _x2 _x3 h9 _x10 _x14 t _x21)
  exact c814 h _x11 _x8 h11 h10 _x13 _x15
theorem c13731 (_x40 : p true 4 5) (_x6 : p false 0 6) (_x21 : p false 5 6) (_x41 : ¬ p true 4 6) (_x3 : ¬ p false 0 3) (_x14 : ¬ p false 2 5) (_x13 : p false 2 4) (_x1 : ¬ p false 0 1) (_x25 : p true 0 4) (_x10 : ¬ p false 1 5) (_x32 : ¬ p true 1 6) (_x15 : p false 2 6) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h3 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h5 : ¬ p true 2 6 := fun t => c483 h _x27 _x25 _x40 h2 _x28 t
  have h6 : ¬ p true 2 3 := fun t => c117 h _x25 h0 t _x28 h2 _x40
  have h7 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h6)
  have h8 : ¬ p true 1 4 := fun t => c13720 h t h6 h5 _x41 h0 h1 _x25 _x32 _x27 _x37 _x29 _x28
  have h9 : ¬ p false 0 4 := fun t => c256 h _x6 t _x13 h7 h4 h3
  have h10 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h8)
  have h11 : p false 3 5 := Classical.byContradiction (fun t => c12042 h _x3 h3 h7 _x21 _x14 h9 t _x10 _x1 _x28 h4 _x6)
  exact c816 h h10 h4 h11 _x21 _x15 _x13
theorem c13732 (_x40 : ¬ p true 4 5) (_x21 : p false 5 6) (_x24 : p true 0 3) (_x35 : p true 2 5) (_x13 : p false 2 4) (_x22 : p true 0 1) (_x25 : p true 0 4) (_x31 : p true 1 5) (_x32 : ¬ p true 1 6) (_x15 : p false 2 6) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x8 : p false 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h2 : ¬ p false 3 5 := fun t => c814 h h0 _x8 t h1 _x13 _x15
  have h3 : ¬ p false 2 3 := fun t => c790 h h0 _x8 t _x13 h1 _x21
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h h2 t)
  have h5 : p true 2 3 := Classical.byContradiction (fun t => c12 h h3 t)
  have h6 : ¬ p true 2 6 := fun t => c291 h _x27 _x22 _x31 h4 h5 t
  have h7 : ¬ p true 3 6 := fun t => c267 h _x27 _x22 _x28 _x35 h4 t
  have h8 : ¬ p true 2 4 := fun t => c127 h _x25 _x24 h4 _x31 _x28 t
  have h9 : ¬ p true 1 4 := fun t => c129 h _x25 _x24 h4 _x35 _x28 t
  exact c9031 h h6 h8 h9 _x37 h7 h5 h4 _x22 _x28 _x32 _x40
theorem c13733 (_x13 : p false 2 4) (_x1 : ¬ p false 0 1) (_x25 : p true 0 4) (_x18 : p false 3 6) (_x10 : ¬ p false 1 5) (_x5 : ¬ p false 0 5) (_x15 : p false 2 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h2 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h3 : ¬ p true 1 6 := fun t => c13712 h t _x15 _x37 _x29 _x7
  have h4 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h3)
  have h5 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h8 : ¬ p false 2 5 := fun t => c13717 h t _x13 _x1 _x25 _x18 _x10 h4 _x15 h5 _x37 _x29 h7
  have h9 : p true 2 5 := Classical.byContradiction (fun t => c14 h h8 t)
  have h10 : ¬ p false 0 2 := fun t => c13723 h t h8 _x13 _x1 _x25 _x10 h2 h3 _x15 h5 _x37 _x29 h7
  have h11 : ¬ p false 0 3 := fun t => c13728 h t h8 _x13 _x1 _x25 _x10 _x5 _x15 _x37 _x29 _x7
  have h12 : p true 0 3 := Classical.byContradiction (fun t => c3 h h11 t)
  have h13 : ¬ p true 4 6 := fun t => c13719 h t h12 h9 _x13 h0 _x25 h1 h2 h4 _x15 h5 h6 h7
  have h14 : p false 5 6 := Classical.byContradiction (fun t => c13730 h t h11 h10 h8 _x13 _x1 _x25 _x10 h4 _x15 h5 h6 h7)
  have h15 : p true 4 5 := Classical.byContradiction (fun t => c13732 h t h14 h12 h9 _x13 h0 _x25 h1 h3 _x15 h5 _x37 h6 h7)
  have h16 : ¬ p true 2 6 := fun t => c483 h h5 _x25 h15 h1 h7 t
  have h17 : ¬ p true 2 3 := fun t => c117 h _x25 h12 t h7 h1 h15
  have h18 : ¬ p false 0 6 := fun t => c13731 h h15 t h14 h13 h11 h8 _x13 _x1 _x25 _x10 h3 _x15 h5 _x37 _x29 h7
  have h19 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h17)
  have h20 : ¬ p true 1 4 := fun t => c13720 h t h17 h16 h13 h12 h9 _x25 h3 h5 _x37 _x29 h7
  have h21 : ¬ p false 4 5 := fun t => c790 h h4 h6 h19 _x13 t h14
  have h22 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h20)
  have h23 : p false 3 5 := Classical.byContradiction (fun t => c1081 h _x1 h10 h11 h18 _x10 h8 t h21)
  exact c816 h h22 h6 h23 h14 _x15 _x13
theorem c13734 (_x24 : p true 0 3) (_x36 : ¬ p true 2 6) (_x40 : p true 4 5) (_x41 : ¬ p true 4 6) (_x42 : ¬ p true 5 6) (_x34 : p true 2 4) (_x25 : p true 0 4) (_x31 : p true 1 5) (_x32 : ¬ p true 1 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 3 5 := fun t => c127 h _x25 _x24 t _x31 _x28 _x34
  have h1 : ¬ p true 2 3 := fun t => c117 h _x25 _x24 t _x28 _x31 _x40
  exact c1737 h _x29 h1 _x37 h0 _x32 _x36 _x41 _x42
theorem c13735 (_x40 : p true 4 5) (_x41 : ¬ p true 4 6) (_x34 : p true 2 4) (_x22 : p true 0 1) (_x25 : p true 0 4) (_x31 : p true 1 5) (_x32 : ¬ p true 1 6) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 5 6 := fun t => c475 h _x27 _x25 _x34 _x28 _x31 t
  have h1 : ¬ p true 2 6 := fun t => c483 h _x27 _x25 _x40 _x31 _x28 t
  have h2 : ¬ p true 0 3 := fun t => c13734 h t h1 _x40 _x41 h0 _x34 _x25 _x31 _x32 _x37 _x29 _x28
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c1757 h h2 _x29 t _x37 _x32 h1 _x41 h0)
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c1747 h h2 _x29 _x37 t _x32 h1 _x41 h0)
  exact c63 h _x25 _x22 _x31 h4 h3 _x34
theorem c13736 (_x2 : p false 0 2) (_x13 : ¬ p false 2 4) (_x1 : ¬ p false 0 1) (_x25 : p true 0 4) (_x31 : p true 1 5) (_x5 : ¬ p false 0 5) (_x15 : p false 2 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p true 1 6 := fun t => c13712 h t _x15 _x37 _x29 _x7
  have h1 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h0)
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h7 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h8 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h9 : ¬ p true 4 6 := fun t => c491 h h5 h8 _x31 h4 h7 t
  have h10 : ¬ p true 4 5 := fun t => c13735 h t h9 h7 h6 _x25 _x31 h0 h5 _x37 _x29 h4
  have h11 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h10)
  have h12 : ¬ p false 2 5 := fun t => c806 h h1 h3 h2 h11 t _x15
  have h13 : p true 2 5 := Classical.byContradiction (fun t => c14 h h12 t)
  have h14 : ¬ p true 5 6 := fun t => c475 h h5 _x25 h7 h4 _x31 t
  have h15 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h14)
  have h16 : ¬ p false 0 4 := fun t => c218 h t _x2 _x15 h1 h3 h2
  have h17 : ¬ p false 0 3 := fun t => c668 h t _x2 _x15 h15 h11 h2
  have h18 : p true 0 3 := Classical.byContradiction (fun t => c3 h h17 t)
  have h19 : p false 2 3 := Classical.byContradiction (fun t => c936 h _x1 h17 h16 _x5 _x7 t _x13 h12)
  have h20 : ¬ p false 1 4 := fun t => c800 h t h3 h19 _x15 h15 h11
  have h21 : p true 1 4 := Classical.byContradiction (fun t => c9 h h20 t)
  have h22 : ¬ p true 2 6 := fun t => c471 h h5 _x25 h21 _x31 h13 t
  have h23 : ¬ p true 2 3 := fun t => c121 h _x25 h18 t h13 _x31 h21
  exact c13720 h h21 h23 h22 h9 h18 h13 _x25 h0 h5 _x37 _x29 h4
theorem c13737 (_x33 : ¬ p true 2 3) (_x24 : ¬ p true 0 3) (_x19 : p false 4 5) (_x41 : ¬ p true 4 6) (_x42 : ¬ p true 5 6) (_x25 : p true 0 4) (_x31 : p true 1 5) (_x32 : ¬ p true 1 6) (_x15 : p false 2 6) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) : False := by
  have h0 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : ¬ p false 2 5 := fun t => c806 h h0 h2 h1 _x19 t _x15
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c14 h h3 t)
  have h5 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h6 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h7 : p true 2 6 := Classical.byContradiction (fun t => c1757 h _x24 _x29 _x33 _x37 _x32 t _x41 _x42)
  have h8 : ¬ p false 1 4 := fun t => c800 h t h2 h6 _x15 h5 _x19
  have h9 : ¬ p true 1 4 := fun t => c471 h _x27 _x25 t _x31 h4 h7
  exact c9 h h8 h9
theorem c13738 (_x24 : ¬ p true 0 3) (_x3 : p false 0 3) (_x13 : ¬ p false 2 4) (_x1 : ¬ p false 0 1) (_x25 : p true 0 4) (_x31 : p true 1 5) (_x5 : ¬ p false 0 5) (_x15 : p false 2 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : ¬ p true 1 6 := fun t => c13712 h t _x15 _x37 _x29 _x7
  have h2 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h1)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h7 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h8 : ¬ p true 4 6 := fun t => c491 h h4 h7 _x31 h3 h6 t
  have h9 : ¬ p true 4 5 := fun t => c13735 h t h8 h6 h5 _x25 _x31 h1 h4 _x37 _x29 h3
  have h10 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h9)
  have h11 : ¬ p true 5 6 := fun t => c475 h h4 _x25 h6 h3 _x31 t
  have h12 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h11)
  have h13 : ¬ p false 0 4 := fun t => c560 h t _x3 h0 h2 h12 h10
  have h14 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h15 : ¬ p false 2 5 := fun t => c806 h h2 h0 h14 h10 t _x15
  have h16 : p true 2 5 := Classical.byContradiction (fun t => c14 h h15 t)
  have h17 : p true 2 3 := Classical.byContradiction (fun t => c13737 h t _x24 h10 h8 h11 _x25 _x31 h1 _x15 h4 _x37 _x29)
  have h18 : ¬ p true 3 5 := fun t => c63 h _x25 h5 _x31 t h17 h6
  have h19 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h18)
  have h20 : p true 2 6 := Classical.byContradiction (fun t => c1747 h _x24 _x29 _x37 h18 h1 t h8 h11)
  have h21 : ¬ p true 1 4 := fun t => c471 h h4 _x25 t _x31 h16 h20
  have h22 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h21)
  have h23 : ¬ p false 2 3 := fun t => c800 h h22 h0 t _x15 h12 h10
  have h24 : ¬ p false 0 6 := fun t => c574 h t _x3 h19 h10 h22 h2
  exact c921 h _x1 h13 _x5 h24 _x7 h23 _x13 h15
theorem c13739 (_x33 : ¬ p true 2 3) (_x38 : ¬ p true 3 5) (_x19 : p false 4 5) (_x41 : ¬ p true 4 6) (_x42 : ¬ p true 5 6) (_x25 : p true 0 4) (_x31 : p true 1 5) (_x32 : ¬ p true 1 6) (_x15 : p false 2 6) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) : False := by
  have h0 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : ¬ p false 2 5 := fun t => c806 h h0 h2 h1 _x19 t _x15
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c14 h h3 t)
  have h5 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h6 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h7 : p true 2 6 := Classical.byContradiction (fun t => c1737 h _x29 _x33 _x37 _x38 _x32 t _x41 _x42)
  have h8 : ¬ p false 1 4 := fun t => c800 h t h2 h6 _x15 h5 _x19
  have h9 : ¬ p true 1 4 := fun t => c471 h _x27 _x25 t _x31 h4 h7
  exact c9 h h8 h9
theorem c13740 (_x3 : p false 0 3) (_x13 : ¬ p false 2 4) (_x1 : ¬ p false 0 1) (_x25 : p true 0 4) (_x31 : p true 1 5) (_x5 : ¬ p false 0 5) (_x15 : p false 2 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p true 1 6 := fun t => c13712 h t _x15 _x37 _x29 _x7
  have h1 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h0)
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h7 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h8 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h9 : ¬ p true 4 6 := fun t => c491 h h5 h8 _x31 h4 h7 t
  have h10 : ¬ p true 4 5 := fun t => c13735 h t h9 h7 h6 _x25 _x31 h0 h5 _x37 _x29 h4
  have h11 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h10)
  have h12 : ¬ p false 2 5 := fun t => c806 h h1 h3 h2 h11 t _x15
  have h13 : p true 2 5 := Classical.byContradiction (fun t => c14 h h12 t)
  have h14 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h9)
  have h15 : ¬ p true 5 6 := fun t => c475 h h5 _x25 h7 h4 _x31 t
  have h16 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h15)
  have h17 : ¬ p false 0 4 := fun t => c560 h t _x3 h3 h1 h16 h11
  have h18 : p true 0 3 := Classical.byContradiction (fun t => c13738 h t _x3 _x13 _x1 _x25 _x31 _x5 _x15 _x37 _x29 _x7)
  have h19 : ¬ p true 3 5 := fun t => c127 h _x25 h18 t _x31 h4 h7
  have h20 : p true 2 3 := Classical.byContradiction (fun t => c13739 h t h19 h11 h9 h15 _x25 _x31 h0 _x15 h5 _x37 _x29)
  have h21 : ¬ p true 1 4 := fun t => c121 h _x25 h18 h20 h13 _x31 t
  have h22 : ¬ p false 0 6 := fun t => c12821 h _x3 h18 _x25 h16 h11 h20 h13 h14 h3 t
  have h23 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h21)
  have h24 : p false 2 3 := Classical.byContradiction (fun t => c921 h _x1 h17 _x5 h22 _x7 t _x13 h12)
  exact c800 h h23 h3 h24 _x15 h16 h11
theorem c13741 (_x1 : ¬ p false 0 1) (_x25 : p true 0 4) (_x18 : p false 3 6) (_x10 : ¬ p false 1 5) (_x5 : ¬ p false 0 5) (_x15 : p false 2 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h2 : ¬ p true 1 6 := fun t => c13712 h t _x15 _x37 _x29 _x7
  have h3 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h2)
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h5 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h8 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h9 : ¬ p false 2 4 := fun t => c13733 h t _x1 _x25 _x18 _x10 _x5 _x15 _x37 _x29 _x7
  have h10 : p true 2 4 := Classical.byContradiction (fun t => c13 h h9 t)
  have h11 : ¬ p true 5 6 := fun t => c475 h h4 _x25 h10 h7 h0 t
  have h12 : ¬ p true 4 6 := fun t => c491 h h4 h1 h0 h7 h10 t
  have h13 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h11)
  have h14 : ¬ p true 4 5 := fun t => c13735 h t h12 h10 h8 _x25 h0 h2 h4 _x37 _x29 h7
  have h15 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h14)
  have h16 : ¬ p false 2 5 := fun t => c806 h h3 h6 h5 h15 t _x15
  have h17 : p true 2 5 := Classical.byContradiction (fun t => c14 h h16 t)
  have h18 : ¬ p false 0 3 := fun t => c13740 h t h9 _x1 _x25 h0 _x5 _x15 _x37 _x29 _x7
  have h19 : p true 0 3 := Classical.byContradiction (fun t => c3 h h18 t)
  have h20 : ¬ p true 3 5 := fun t => c127 h _x25 h19 t h0 h7 h10
  have h21 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h20)
  have h22 : p true 2 3 := Classical.byContradiction (fun t => c13739 h t h20 h15 h12 h11 _x25 h0 h2 _x15 h4 _x37 _x29)
  have h23 : ¬ p true 1 4 := fun t => c121 h _x25 h19 h22 h17 h0 t
  have h24 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h23)
  have h25 : ¬ p false 2 3 := fun t => c800 h h24 h6 t _x15 h13 h15
  have h26 : ¬ p false 0 6 := fun t => c12988 h h21 h24 h16 _x5 h3 _x15 _x1 h15 _x7 h6 t
  exact c926 h _x1 h18 _x5 h26 _x7 h25 h9 h16
theorem c13742 (_x14 : p false 2 5) (_x2 : ¬ p false 0 2) (_x4 : ¬ p false 0 4) (_x6 : ¬ p false 0 6) (_x3 : ¬ p false 0 3) (_x13 : p false 2 4) (_x10 : ¬ p false 1 5) (_x11 : p false 1 6) (_x15 : p false 2 6) (_x27 : p true 0 6) (_x16 : p false 3 4) (_x8 : p false 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h2 : ¬ p false 4 5 := fun t => c806 h _x11 _x8 _x16 t _x14 _x15
  have h3 : ¬ p false 5 6 := fun t => c802 h _x11 _x8 _x16 _x13 _x14 t
  have h4 : p true 4 5 := Classical.byContradiction (fun t => c19 h h2 t)
  have h5 : p false 3 5 := Classical.byContradiction (fun t => c1063 h _x2 _x3 _x4 _x6 _x10 t h2 h3)
  have h6 : ¬ p true 4 6 := fun t => c435 h _x27 h0 _x28 h1 h4 t
  have h7 : ¬ p false 4 6 := fun t => c810 h _x11 _x8 h5 _x14 _x13 t
  exact c20 h h7 h6
theorem c13743 (_x19 : ¬ p false 4 5) (_x2 : ¬ p false 0 2) (_x4 : ¬ p false 0 4) (_x6 : ¬ p false 0 6) (_x3 : ¬ p false 0 3) (_x13 : p false 2 4) (_x25 : p true 0 4) (_x10 : ¬ p false 1 5) (_x32 : ¬ p true 1 6) (_x15 : p false 2 6) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h2 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h3 : ¬ p false 2 5 := fun t => c13742 h t _x2 _x4 _x6 _x3 _x13 _x10 h2 _x15 _x27 h1 h0 _x28
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c14 h h3 t)
  have h5 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h6 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h7 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h8 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h9 : p false 5 6 := Classical.byContradiction (fun t => c1064 h _x2 _x3 _x4 _x6 _x10 h3 _x19 t)
  have h10 : p false 3 5 := Classical.byContradiction (fun t => c1066 h _x2 _x3 _x4 _x6 _x10 h3 t _x19)
  have h11 : ¬ p true 2 6 := fun t => c483 h _x27 _x25 h8 h7 _x28 t
  have h12 : ¬ p true 4 6 := fun t => c435 h _x27 h5 _x28 h7 h8 t
  have h13 : ¬ p true 2 3 := fun t => c117 h _x25 h6 t _x28 h7 h8
  have h14 : ¬ p false 1 4 := fun t => c816 h t h0 h10 h9 _x15 _x13
  have h15 : ¬ p true 1 4 := fun t => c13720 h t h13 h11 h12 h6 h4 _x25 _x32 _x27 _x37 _x29 _x28
  exact c9 h h14 h15
theorem c13744 (_x13 : p false 2 4) (_x1 : p false 0 1) (_x25 : p true 0 4) (_x18 : p false 3 6) (_x10 : ¬ p false 1 5) (_x32 : ¬ p true 1 6) (_x15 : p false 2 6) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h1 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : ¬ p false 0 3 := fun t => c180 h t _x1 h1 _x15 _x13 h2
  have h5 : ¬ p false 0 6 := fun t => c158 h t _x1 h3 h2 _x13 _x15
  have h6 : ¬ p false 0 4 := fun t => c162 h t _x1 h3 _x18 _x15 _x13
  have h7 : ¬ p false 0 2 := fun t => c184 h t _x1 h1 _x18 h2 _x13
  have h8 : p true 0 3 := Classical.byContradiction (fun t => c3 h h4 t)
  have h9 : p true 0 2 := Classical.byContradiction (fun t => c2 h h7 t)
  have h10 : ¬ p false 2 5 := fun t => c13742 h t h7 h6 h5 h4 _x13 _x10 h1 _x15 _x27 h2 h3 _x28
  have h11 : p true 2 5 := Classical.byContradiction (fun t => c14 h h10 t)
  have h12 : p false 4 5 := Classical.byContradiction (fun t => c13743 h t h7 h6 h5 h4 _x13 _x25 _x10 _x32 _x15 _x27 _x37 _x29 _x28)
  have h13 : ¬ p false 3 5 := fun t => c814 h h1 h3 t h12 _x13 _x15
  have h14 : p true 3 5 := Classical.byContradiction (fun t => c17 h h13 t)
  have h15 : p false 5 6 := Classical.byContradiction (fun t => c1065 h h7 h4 h6 h5 _x10 h10 h13 t)
  have h16 : ¬ p true 2 6 := fun t => c363 h _x27 h8 h14 h0 _x28 t
  have h17 : ¬ p true 2 4 := fun t => c127 h _x25 h8 h14 h0 _x28 t
  have h18 : ¬ p true 1 4 := fun t => c129 h _x25 h8 h14 h11 _x28 t
  have h19 : ¬ p true 3 6 := fun t => c315 h _x27 h9 _x28 h0 h14 t
  have h20 : ¬ p false 2 3 := fun t => c790 h h1 h3 t _x13 h12 h15
  have h21 : p true 2 3 := Classical.byContradiction (fun t => c12 h h20 t)
  have h22 : ¬ p true 4 5 := fun t => c117 h _x25 h8 h21 _x28 h0 t
  have h23 : ¬ p true 5 6 := fun t => c355 h _x27 h8 h21 _x28 h0 t
  exact c1837 h h18 h17 _x37 h22 _x32 h16 h19 h23
theorem c13745 (_x14 : p false 2 5) (_x13 : ¬ p false 2 4) (_x1 : p false 0 1) (_x25 : p true 0 4) (_x10 : ¬ p false 1 5) (_x5 : ¬ p false 0 5) (_x15 : p false 2 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h5 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h7 : ¬ p true 4 6 := fun t => c491 h h4 h5 h2 h3 h6 t
  have h8 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h7)
  have h9 : ¬ p false 0 2 := fun t => c160 h t _x1 h1 h0 h8 _x15
  have h10 : ¬ p true 5 6 := fun t => c475 h h4 _x25 h6 h3 h2 t
  have h11 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h10)
  have h12 : ¬ p true 1 6 := fun t => c13712 h t _x15 _x37 _x29 _x7
  have h13 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h12)
  have h14 : ¬ p false 4 5 := fun t => c806 h h13 h1 h0 t _x14 _x15
  have h15 : p true 4 5 := Classical.byContradiction (fun t => c19 h h14 t)
  have h16 : ¬ p true 2 6 := fun t => c483 h h4 _x25 h15 h2 h3 t
  have h17 : ¬ p true 0 3 := fun t => c13734 h t h16 h15 h7 h10 h6 _x25 h2 h12 _x37 _x29 h3
  have h18 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h17)
  have h19 : ¬ p false 3 5 := fun t => c300 h h18 _x1 h13 _x15 _x14 t
  have h20 : ¬ p false 2 3 := fun t => c306 h h18 _x1 h13 h11 _x14 t
  exact c1536 h h9 _x7 h20 _x13 _x5 _x10 h19 h14
theorem c13746 (_x3 : p false 0 3) (_x13 : ¬ p false 2 4) (_x1 : p false 0 1) (_x25 : p true 0 4) (_x10 : ¬ p false 1 5) (_x5 : ¬ p false 0 5) (_x15 : p false 2 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h5 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h7 : ¬ p true 4 6 := fun t => c491 h h4 h5 h2 h3 h6 t
  have h8 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h7)
  have h9 : ¬ p false 0 2 := fun t => c160 h t _x1 h1 h0 h8 _x15
  have h10 : ¬ p true 5 6 := fun t => c475 h h4 _x25 h6 h3 h2 t
  have h11 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h10)
  have h12 : ¬ p true 1 6 := fun t => c13712 h t _x15 _x37 _x29 _x7
  have h13 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h12)
  have h14 : ¬ p false 4 5 := fun t => c548 h _x3 _x1 h13 h11 t h0
  have h15 : p true 4 5 := Classical.byContradiction (fun t => c19 h h14 t)
  have h16 : ¬ p true 2 6 := fun t => c483 h h4 _x25 h15 h2 h3 t
  have h17 : ¬ p true 0 3 := fun t => c13734 h t h16 h15 h7 h10 h6 _x25 h2 h12 _x37 _x29 h3
  have h18 : p true 2 3 := Classical.byContradiction (fun t => c1757 h h17 _x29 t _x37 h12 h16 h7 h10)
  have h19 : p true 3 5 := Classical.byContradiction (fun t => c1747 h h17 _x29 _x37 t h12 h16 h7 h10)
  have h20 : ¬ p true 1 4 := fun t => c131 h h5 _x25 t h3 h18 h19
  have h21 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h20)
  have h22 : ¬ p false 3 5 := fun t => c524 h _x3 _x1 h21 h8 h11 t
  have h23 : ¬ p false 2 3 := fun t => c174 h _x3 _x1 h21 h8 _x15 t
  exact c1536 h h9 _x7 h23 _x13 _x5 _x10 h22 h14
theorem c13747 (_x40 : p true 4 5) (_x24 : p true 0 3) (_x41 : ¬ p true 4 6) (_x34 : p true 2 4) (_x25 : p true 0 4) (_x31 : p true 1 5) (_x32 : ¬ p true 1 6) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 5 6 := fun t => c475 h _x27 _x25 _x34 _x28 _x31 t
  have h1 : ¬ p true 2 6 := fun t => c483 h _x27 _x25 _x40 _x31 _x28 t
  exact c13734 h _x24 h1 _x40 _x41 h0 _x34 _x25 _x31 _x32 _x37 _x29 _x28
theorem c13748 (_x25 : p true 0 4) (_x18 : p false 3 6) (_x10 : ¬ p false 1 5) (_x5 : ¬ p false 0 5) (_x15 : p false 2 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h2 : ¬ p true 1 6 := fun t => c13712 h t _x15 _x37 _x29 _x7
  have h3 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h2)
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h5 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h8 : p false 0 1 := Classical.byContradiction (fun t => c13741 h t _x25 _x18 _x10 _x5 _x15 _x37 _x29 _x7)
  have h9 : ¬ p false 2 4 := fun t => c13744 h t h8 _x25 _x18 _x10 h2 _x15 h4 _x37 _x29 h7
  have h10 : p true 2 4 := Classical.byContradiction (fun t => c13 h h9 t)
  have h11 : ¬ p true 5 6 := fun t => c475 h h4 _x25 h10 h7 h0 t
  have h12 : ¬ p true 4 6 := fun t => c491 h h4 h1 h0 h7 h10 t
  have h13 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h11)
  have h14 : ¬ p false 2 5 := fun t => c13745 h t h9 h8 _x25 _x10 _x5 _x15 _x37 _x29 _x7
  have h15 : p true 2 5 := Classical.byContradiction (fun t => c14 h h14 t)
  have h16 : ¬ p false 0 3 := fun t => c13746 h t h9 h8 _x25 _x10 _x5 _x15 _x37 _x29 _x7
  have h17 : p true 0 3 := Classical.byContradiction (fun t => c3 h h16 t)
  have h18 : ¬ p true 3 5 := fun t => c127 h _x25 h17 t h0 h7 h10
  have h19 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h18)
  have h20 : ¬ p false 0 4 := fun t => c546 h t h8 h3 h13 h19 h5
  have h21 : ¬ p true 4 5 := fun t => c13747 h t h17 h12 h10 _x25 h0 h2 h4 _x37 _x29 h7
  have h22 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h21)
  have h23 : ¬ p false 0 6 := fun t => c502 h t h8 h6 h5 h22 h13
  have h24 : p true 2 3 := Classical.byContradiction (fun t => c13739 h t h18 h22 h12 h11 _x25 h0 h2 _x15 h4 _x37 _x29)
  have h25 : p false 2 3 := Classical.byContradiction (fun t => c916 h h16 h20 _x5 h23 _x7 t h9 h14)
  have h26 : ¬ p true 1 4 := fun t => c121 h _x25 h17 h24 h15 h0 t
  have h27 : ¬ p false 1 4 := fun t => c800 h t h6 h25 _x15 h13 h22
  exact c9 h h27 h26
theorem c13749 (_x21 : ¬ p false 5 6) (_x19 : ¬ p false 4 5) (_x3 : ¬ p false 0 3) (_x13 : p false 2 4) (_x1 : ¬ p false 0 1) (_x2 : ¬ p false 0 2) (_x4 : p false 0 4) (_x10 : ¬ p false 1 5) (_x11 : p false 1 6) (_x27 : p true 0 6) (_x8 : p false 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h3 : ¬ p true 4 6 := fun t => c435 h _x27 h1 _x28 h0 h2 t
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h3)
  have h5 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h6 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h7 : ¬ p true 2 3 := fun t => c355 h _x27 h5 t _x28 h0 h6
  have h8 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h7)
  have h9 : ¬ p false 0 6 := fun t => c256 h t _x4 _x13 h8 _x8 _x11
  have h10 : p false 2 5 := Classical.byContradiction (fun t => c1079 h _x1 _x2 _x3 h9 _x10 t _x19 _x21)
  have h11 : p false 3 5 := Classical.byContradiction (fun t => c1078 h _x1 _x2 _x3 h9 _x10 t _x19 _x21)
  exact c810 h _x11 _x8 h11 h10 _x13 h4
theorem c13750 (_x33 : ¬ p true 2 3) (_x19 : ¬ p false 4 5) (_x13 : p false 2 4) (_x1 : ¬ p false 0 1) (_x4 : p false 0 4) (_x10 : ¬ p false 1 5) (_x26 : p true 0 5) (_x32 : ¬ p true 1 6) (_x15 : p false 2 6) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h1 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : ¬ p false 0 2 := fun t => c218 h _x4 t _x15 h1 h2 h0
  have h4 : ¬ p false 0 3 := fun t => c232 h _x4 t h2 h1 _x15 _x13
  have h5 : p false 5 6 := Classical.byContradiction (fun t => c13749 h t _x19 h4 _x13 _x1 h3 _x4 _x10 h1 _x27 h2 _x28)
  have h6 : ¬ p false 2 5 := fun t => c802 h h1 h2 h0 _x13 t h5
  have h7 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h8 : p true 0 2 := Classical.byContradiction (fun t => c2 h h3 t)
  have h9 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h10 : ¬ p true 4 6 := fun t => c435 h _x27 h8 _x28 h7 h9 t
  have h11 : p true 0 3 := Classical.byContradiction (fun t => c3 h h4 t)
  have h12 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h13 : ¬ p false 0 6 := fun t => c256 h t _x4 _x13 h12 h2 h1
  have h14 : p false 3 5 := Classical.byContradiction (fun t => c1081 h _x1 h3 h4 h13 _x10 h6 t _x19)
  have h15 : ¬ p false 1 4 := fun t => c816 h t h2 h14 h5 _x15 _x13
  have h16 : p true 1 4 := Classical.byContradiction (fun t => c9 h h15 t)
  have h17 : ¬ p true 5 6 := fun t => c431 h _x27 h8 _x28 h16 h9 t
  have h18 : ¬ p true 3 5 := fun t => c77 h h11 h8 _x28 h16 h9 t
  have h19 : ¬ p true 2 6 := fun t => c499 h _x27 _x26 h9 h16 _x28 t
  exact c1737 h _x29 _x33 _x37 h18 _x32 h19 h10 h17
theorem c13751 (_x19 : ¬ p false 4 5) (_x13 : p false 2 4) (_x1 : ¬ p false 0 1) (_x25 : ¬ p true 0 4) (_x10 : ¬ p false 1 5) (_x26 : p true 0 5) (_x32 : ¬ p true 1 6) (_x15 : p false 2 6) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h2 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h3 : ¬ p false 0 3 := fun t => c232 h h1 t h0 h2 _x15 _x13
  have h4 : p true 0 3 := Classical.byContradiction (fun t => c3 h h3 t)
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h6 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h7 : ¬ p false 0 2 := fun t => c218 h h1 t _x15 h2 h0 h6
  have h8 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h9 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h10 : p false 5 6 := Classical.byContradiction (fun t => c13749 h t _x19 h3 _x13 _x1 h7 h1 _x10 h2 _x27 h0 _x28)
  have h11 : p true 2 3 := Classical.byContradiction (fun t => c13750 h t _x19 _x13 _x1 h1 _x10 _x26 _x32 _x15 _x27 _x37 _x29 _x28)
  have h12 : ¬ p true 1 4 := fun t => c115 h _x26 h4 h11 _x28 t h9
  have h13 : ¬ p true 3 6 := fun t => c371 h _x27 _x26 h8 _x28 h11 t
  have h14 : ¬ p true 5 6 := fun t => c355 h _x27 h4 h11 _x28 h8 t
  have h15 : ¬ p true 2 4 := fun t => c67 h h4 h5 h8 h9 t h11
  have h16 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h12)
  have h17 : p true 2 6 := Classical.byContradiction (fun t => c1857 h _x25 h12 h15 _x37 _x32 t h13 h14)
  have h18 : ¬ p false 3 5 := fun t => c816 h h16 h0 t h10 _x15 _x13
  have h19 : ¬ p true 3 5 := fun t => c363 h _x27 h4 t h8 _x28 h17
  exact c17 h h18 h19
theorem c13752 (_x21 : ¬ p false 5 6) (_x17 : ¬ p false 3 5) (_x14 : ¬ p false 2 5) (_x3 : ¬ p false 0 3) (_x13 : p false 2 4) (_x1 : ¬ p false 0 1) (_x2 : ¬ p false 0 2) (_x4 : p false 0 4) (_x10 : ¬ p false 1 5) (_x11 : p false 1 6) (_x27 : p true 0 6) (_x8 : p false 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h2 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c1080 h _x1 _x2 _x3 t _x10 _x14 _x17 _x21)
  have h4 : ¬ p true 2 3 := fun t => c355 h _x27 h0 t _x28 h1 h2
  have h5 : ¬ p false 2 3 := fun t => c256 h h3 _x4 _x13 t _x8 _x11
  exact c12 h h5 h4
theorem c13753 (_x13 : p false 2 4) (_x1 : ¬ p false 0 1) (_x25 : ¬ p true 0 4) (_x10 : ¬ p false 1 5) (_x26 : p true 0 5) (_x32 : ¬ p true 1 6) (_x15 : p false 2 6) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h3 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h4 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h5 : ¬ p false 0 2 := fun t => c218 h h4 t _x15 h3 h1 h2
  have h6 : p true 0 2 := Classical.byContradiction (fun t => c2 h h5 t)
  have h7 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h8 : ¬ p false 0 3 := fun t => c232 h h4 t h1 h3 _x15 _x13
  have h9 : p true 0 3 := Classical.byContradiction (fun t => c3 h h8 t)
  have h10 : p false 4 5 := Classical.byContradiction (fun t => c13751 h t _x13 _x1 _x25 _x10 _x26 _x32 _x15 _x27 _x37 _x29 _x28)
  have h11 : ¬ p false 2 5 := fun t => c806 h h3 h1 h2 h10 t _x15
  have h12 : ¬ p false 3 5 := fun t => c814 h h3 h1 t h10 _x13 _x15
  have h13 : p true 2 5 := Classical.byContradiction (fun t => c14 h h11 t)
  have h14 : p true 3 5 := Classical.byContradiction (fun t => c17 h h12 t)
  have h15 : ¬ p true 2 6 := fun t => c363 h _x27 h9 h14 h7 _x28 t
  have h16 : ¬ p true 3 6 := fun t => c315 h _x27 h6 _x28 h7 h14 t
  have h17 : p false 5 6 := Classical.byContradiction (fun t => c13752 h t h12 h11 h8 _x13 _x1 h5 h4 _x10 h3 _x27 h1 _x28)
  have h18 : ¬ p false 2 3 := fun t => c790 h h3 h1 t _x13 h10 h17
  have h19 : p true 2 3 := Classical.byContradiction (fun t => c12 h h18 t)
  have h20 : ¬ p true 5 6 := fun t => c355 h _x27 h9 h19 _x28 h7 t
  have h21 : ¬ p true 4 5 := fun t => c13346 h h0 t h14 _x28 h9 h13 h15 _x27 h19
  have h22 : p true 2 4 := Classical.byContradiction (fun t => c7692 h h20 _x37 h13 h19 h7 h0 _x32 h15 h21 _x25 t)
  have h23 : p true 1 4 := Classical.byContradiction (fun t => c1847 h _x25 t _x37 h21 _x32 h15 h16 h20)
  exact c49 h h9 h0 h23 h22 h13 h14
theorem c13754 (_x9 : p false 1 4) (_x21 : p false 5 6) (_x19 : ¬ p false 4 5) (_x3 : p false 0 3) (_x13 : ¬ p false 2 4) (_x2 : ¬ p false 0 2) (_x4 : p false 0 4) (_x10 : ¬ p false 1 5) (_x5 : ¬ p false 0 5) (_x11 : p false 1 6) (_x15 : p false 2 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 2 3 := fun t => c240 h _x4 _x3 t _x15 _x11 _x9
  have h1 : ¬ p false 3 5 := fun t => c576 h _x4 _x3 t _x21 _x11 _x9
  exact c1536 h _x2 _x7 h0 _x13 _x5 _x10 h1 _x19
theorem c13755 (_x24 : ¬ p true 0 3) (_x30 : p true 1 4) (_x36 : ¬ p true 2 6) (_x42 : ¬ p true 5 6) (_x41 : ¬ p true 4 6) (_x34 : p true 2 4) (_x22 : p true 0 1) (_x26 : p true 0 5) (_x32 : ¬ p true 1 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) : False := by
  have h0 : p true 2 3 := Classical.byContradiction (fun t => c1757 h _x24 _x29 t _x37 _x32 _x36 _x41 _x42)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c1747 h _x24 _x29 _x37 t _x32 _x36 _x41 _x42)
  exact c47 h _x26 _x22 _x30 _x34 h0 h1
theorem c13756 (_x19 : ¬ p false 4 5) (_x3 : p false 0 3) (_x13 : ¬ p false 2 4) (_x22 : p true 0 1) (_x4 : p false 0 4) (_x10 : ¬ p false 1 5) (_x5 : ¬ p false 0 5) (_x15 : p false 2 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h3 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h4 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h5 : ¬ p true 4 6 := fun t => c491 h h2 h3 h0 h1 h4 t
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h7 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h8 : ¬ p true 1 6 := fun t => c13712 h t _x15 _x37 _x29 _x7
  have h9 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h8)
  have h10 : ¬ p false 0 2 := fun t => c218 h _x4 t _x15 h9 h6 h7
  have h11 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h12 : ¬ p true 5 6 := fun t => c383 h h2 _x22 h1 h4 h11 t
  have h13 : ¬ p true 2 6 := fun t => c411 h h2 _x22 h0 h11 h4 t
  have h14 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h12)
  have h15 : ¬ p false 1 4 := fun t => c13754 h t h14 _x19 _x3 _x13 h10 _x4 _x10 _x5 h9 _x15 _x7
  have h16 : p true 1 4 := Classical.byContradiction (fun t => c9 h h15 t)
  have h17 : p true 0 3 := Classical.byContradiction (fun t => c13755 h t h16 h13 h12 h5 h4 _x22 h3 h8 _x37 _x29)
  have h18 : ¬ p true 3 5 := fun t => c29 h h17 _x22 h1 h4 h11 t
  have h19 : ¬ p true 2 3 := fun t => c67 h h17 _x22 h0 h11 h4 t
  exact c1737 h _x29 h19 _x37 h18 h8 h13 h5 h12
theorem c13757 (_x3 : p false 0 3) (_x1 : ¬ p false 0 1) (_x25 : ¬ p true 0 4) (_x10 : ¬ p false 1 5) (_x5 : ¬ p false 0 5) (_x15 : p false 2 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h3 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h4 : ¬ p true 1 6 := fun t => c13712 h t _x15 _x37 _x29 _x7
  have h5 : ¬ p false 2 4 := fun t => c13753 h t _x1 _x25 _x10 h3 h4 _x15 h2 _x37 _x29 h1
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c13 h h5 t)
  have h7 : ¬ p true 4 6 := fun t => c491 h h2 h3 h0 h1 h6 t
  have h8 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h9 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h10 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h11 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h4)
  have h12 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h13 : ¬ p false 0 2 := fun t => c218 h h12 t _x15 h11 h9 h10
  have h14 : p true 0 2 := Classical.byContradiction (fun t => c2 h h13 t)
  have h15 : p false 4 5 := Classical.byContradiction (fun t => c13756 h t _x3 h5 h8 h12 _x10 _x5 _x15 _x37 _x29 _x7)
  have h16 : ¬ p false 5 6 := fun t => c560 h h12 _x3 h9 h11 t h15
  have h17 : p true 5 6 := Classical.byContradiction (fun t => c21 h h16 t)
  have h18 : ¬ p true 4 5 := fun t => c383 h h2 h8 h1 h6 t h17
  have h19 : ¬ p true 1 4 := fun t => c443 h h2 h14 h6 t h0 h17
  have h20 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h19)
  have h21 : ¬ p false 2 3 := fun t => c240 h h12 _x3 t _x15 h11 h20
  have h22 : p true 2 3 := Classical.byContradiction (fun t => c12 h h21 t)
  have h23 : ¬ p true 3 6 := fun t => c371 h h2 h3 h0 h1 h22 t
  have h24 : ¬ p true 0 3 := fun t => c355 h h2 t h22 h1 h0 h17
  have h25 : ¬ p true 3 5 := fun t => c263 h h2 h8 h1 h22 t h17
  exact c1649 h h24 _x29 h25 h23 _x25 h19 h18 h7
theorem c13758 (_x40 : p true 4 5) (_x24 : p true 0 3) (_x41 : ¬ p true 4 6) (_x34 : p true 2 4) (_x22 : p true 0 1) (_x31 : p true 1 5) (_x32 : ¬ p true 1 6) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 5 6 := fun t => c383 h _x27 _x22 _x28 _x34 _x40 t
  have h1 : ¬ p true 2 6 := fun t => c411 h _x27 _x22 _x31 _x40 _x34 t
  have h2 : ¬ p true 3 5 := fun t => c29 h _x24 _x22 _x28 _x34 _x40 t
  have h3 : ¬ p true 2 3 := fun t => c67 h _x24 _x22 _x31 _x40 _x34 t
  exact c1737 h _x29 h3 _x37 h2 _x32 h1 _x41 h0
theorem c13759 (_x21 : ¬ p false 5 6) (_x14 : ¬ p false 2 5) (_x19 : p false 4 5) (_x3 : ¬ p false 0 3) (_x34 : p true 2 4) (_x1 : ¬ p false 0 1) (_x2 : ¬ p false 0 2) (_x4 : p false 0 4) (_x10 : ¬ p false 1 5) (_x11 : p false 1 6) (_x15 : p false 2 6) (_x27 : p true 0 6) (_x8 : p false 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h3 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h4 : ¬ p true 1 4 := fun t => c443 h _x27 h1 _x34 t h2 h3
  have h5 : ¬ p true 2 3 := fun t => c355 h _x27 h0 t _x28 h2 h3
  have h6 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h4)
  have h7 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h5)
  have h8 : ¬ p false 0 6 := fun t => c252 h t _x4 h6 _x8 h7 _x15
  have h9 : ¬ p false 3 5 := fun t => c844 h _x11 h6 _x19 t h7 _x15
  exact c1080 h _x1 _x2 _x3 h8 _x10 _x14 h9 _x21
theorem c13760 (_x33 : ¬ p true 2 3) (_x21 : p false 5 6) (_x19 : p false 4 5) (_x24 : p true 0 3) (_x41 : ¬ p true 4 6) (_x34 : p true 2 4) (_x22 : p true 0 1) (_x23 : p true 0 2) (_x31 : p true 1 5) (_x26 : p true 0 5) (_x32 : ¬ p true 1 6) (_x15 : p false 2 6) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) : False := by
  have h0 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : ¬ p false 2 5 := fun t => c806 h h0 h2 h1 _x19 t _x15
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c14 h h3 t)
  have h5 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h6 : ¬ p false 1 4 := fun t => c800 h t h2 h5 _x15 _x21 _x19
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c9 h h6 t)
  have h8 : ¬ p true 5 6 := fun t => c443 h _x27 _x23 _x34 h7 _x31 t
  have h9 : ¬ p true 2 6 := fun t => c493 h _x27 _x26 _x31 h7 _x34 t
  have h10 : ¬ p true 3 5 := fun t => c49 h _x24 _x22 h7 _x34 h4 t
  exact c1737 h _x29 _x33 _x37 h10 _x32 h9 _x41 h8
theorem c13761 (_x1 : ¬ p false 0 1) (_x25 : ¬ p true 0 4) (_x10 : ¬ p false 1 5) (_x5 : ¬ p false 0 5) (_x15 : p false 2 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h2 : ¬ p true 1 6 := fun t => c13712 h t _x15 _x37 _x29 _x7
  have h3 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h2)
  have h4 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h5 : ¬ p false 0 2 := fun t => c218 h h4 t _x15 h3 h0 h1
  have h6 : p true 0 2 := Classical.byContradiction (fun t => c2 h h5 t)
  have h7 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h8 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h9 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h10 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h11 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h12 : ¬ p false 2 4 := fun t => c13753 h t _x1 _x25 _x10 h8 h2 _x15 h9 _x37 _x29 h10
  have h13 : p true 2 4 := Classical.byContradiction (fun t => c13 h h12 t)
  have h14 : ¬ p true 4 6 := fun t => c491 h h9 h8 h7 h10 h13 t
  have h15 : ¬ p false 0 3 := fun t => c13757 h t _x1 _x25 _x10 _x5 _x15 _x37 _x29 _x7
  have h16 : p true 0 3 := Classical.byContradiction (fun t => c3 h h15 t)
  have h17 : ¬ p true 4 5 := fun t => c13758 h t h16 h14 h13 h11 h7 h2 h9 _x37 _x29 h10
  have h18 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h17)
  have h19 : ¬ p false 2 5 := fun t => c806 h h3 h0 h1 h18 t _x15
  have h20 : p false 5 6 := Classical.byContradiction (fun t => c13759 h t h19 h18 h15 h13 _x1 h5 h4 _x10 h3 _x15 h9 h0 h10)
  have h21 : p true 2 3 := Classical.byContradiction (fun t => c13760 h t h20 h18 h16 h14 h13 h11 h6 h7 h8 h2 _x15 h9 _x37 _x29)
  have h22 : ¬ p true 3 6 := fun t => c371 h h9 h8 h7 h10 h21 t
  have h23 : ¬ p true 5 6 := fun t => c355 h h9 h16 h21 h10 h7 t
  have h24 : ¬ p true 1 4 := fun t => c119 h h8 h16 h21 h13 t h7
  have h25 : p true 2 6 := Classical.byContradiction (fun t => c1847 h _x25 h24 _x37 h17 h2 t h22 h23)
  have h26 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h24)
  have h27 : ¬ p true 3 5 := fun t => c363 h h9 h16 t h7 h10 h25
  have h28 : ¬ p false 2 3 := fun t => c800 h h26 h0 t _x15 h20 h18
  have h29 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h27)
  have h30 : p false 0 6 := Classical.byContradiction (fun t => c926 h _x1 h15 _x5 t _x7 h28 h12 h19)
  exact c604 h h30 h4 h18 h29 h0 h3
theorem c13762 (_x19 : ¬ p false 4 5) (_x12 : ¬ p false 2 3) (_x13 : ¬ p false 2 4) (_x1 : p false 0 1) (_x2 : ¬ p false 0 2) (_x4 : p false 0 4) (_x10 : ¬ p false 1 5) (_x5 : ¬ p false 0 5) (_x11 : p false 1 6) (_x16 : p false 3 4) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 3 5 := Classical.byContradiction (fun t => c1536 h _x2 _x7 _x12 _x13 _x5 _x10 t _x19)
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c1534 h _x2 _x7 _x12 _x13 _x5 _x10 _x19 t)
  exact c546 h _x4 _x1 _x11 h1 h0 _x16
theorem c13763 (_x18 : p false 3 6) (_x10 : ¬ p false 1 5) (_x5 : ¬ p false 0 5) (_x15 : p false 2 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p true 1 6 := fun t => c13712 h t _x15 _x37 _x29 _x7
  have h1 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h0)
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : ¬ p true 0 4 := fun t => c13748 h t _x18 _x10 _x5 _x15 _x37 _x29 _x7
  have h5 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h4)
  have h6 : ¬ p false 0 2 := fun t => c218 h h5 t _x15 h1 h3 h2
  have h7 : p false 0 1 := Classical.byContradiction (fun t => c13761 h t h4 _x10 _x5 _x15 _x37 _x29 _x7)
  have h8 : ¬ p false 2 4 := fun t => c162 h h5 h7 h3 _x18 _x15 t
  have h9 : ¬ p false 2 3 := fun t => c178 h h5 h7 h1 _x15 t h2
  have h10 : p false 4 5 := Classical.byContradiction (fun t => c13762 h t h9 h8 h7 h6 h5 _x10 _x5 h1 h2 _x7)
  have h11 : ¬ p false 5 6 := fun t => c512 h h5 h7 h3 _x18 t h10
  have h12 : ¬ p false 3 5 := fun t => c540 h h5 h7 h1 _x18 t h10
  exact c1535 h h6 _x7 h9 h8 _x5 _x10 h12 h11
theorem c13764 (_x23 : p true 0 2) (_x14 : p false 2 5) (_x40 : p true 4 5) (_x13 : p false 2 4) (_x39 : p true 3 6) (_x31 : p true 1 5) (_x11 : p false 1 6) (_x27 : p true 0 6) (_x8 : p false 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 3 5 := fun t => c315 h _x27 _x23 _x28 _x31 t _x39
  have h1 : ¬ p true 4 6 := fun t => c435 h _x27 _x23 _x28 _x31 _x40 t
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h0)
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h1)
  exact c810 h _x11 _x8 h2 _x14 _x13 h3
theorem c13765 (_x3 : p false 0 3) (_x21 : ¬ p false 5 6) (_x40 : p true 4 5) (_x13 : p false 2 4) (_x1 : ¬ p false 0 1) (_x10 : ¬ p false 1 5) (_x5 : ¬ p false 0 5) (_x15 : p false 2 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c13761 h _x1 t _x10 _x5 _x15 _x37 _x29 _x7)
  have h1 : ¬ p false 3 6 := fun t => c13763 h t _x10 _x5 _x15 _x37 _x29 _x7
  have h2 : p true 3 6 := Classical.byContradiction (fun t => c18 h h1 t)
  have h3 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h4 : ¬ p true 1 6 := fun t => c13712 h t _x15 _x37 _x29 _x7
  have h5 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h4)
  have h6 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h7 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h9 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h10 : p false 2 5 := Classical.byContradiction (fun t => c13728 h _x3 t _x13 _x1 h0 _x10 _x5 _x15 _x37 _x29 _x7)
  have h11 : ¬ p true 0 2 := fun t => c13764 h t h10 _x40 _x13 h2 h3 h5 h6 h8 h9
  have h12 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h11)
  have h13 : ¬ p false 0 6 := fun t => c214 h t h12 _x13 h7 h8 h5
  have h14 : ¬ p false 4 6 := fun t => c216 h _x3 h12 _x13 t h5 h8
  have h15 : ¬ p false 1 4 := fun t => c220 h _x3 h12 _x15 h5 t h7
  exact c1373 h _x1 _x7 h15 _x10 h13 h1 h14 _x21
theorem c13766 (_x21 : ¬ p false 5 6) (_x40 : p true 4 5) (_x13 : p false 2 4) (_x1 : ¬ p false 0 1) (_x10 : ¬ p false 1 5) (_x5 : ¬ p false 0 5) (_x15 : p false 2 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : ¬ p false 3 6 := fun t => c13763 h t _x10 _x5 _x15 _x37 _x29 _x7
  have h6 : p true 3 6 := Classical.byContradiction (fun t => c18 h h5 t)
  have h7 : ¬ p true 2 3 := fun t => c371 h h3 h1 h2 h4 t h6
  have h8 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h7)
  have h9 : ¬ p true 1 6 := fun t => c13712 h t _x15 _x37 _x29 _x7
  have h10 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h9)
  have h11 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h12 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h13 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h14 : ¬ p false 0 3 := fun t => c13765 h t _x21 _x40 _x13 _x1 _x10 _x5 _x15 _x37 _x29 _x7
  have h15 : p true 0 3 := Classical.byContradiction (fun t => c3 h h14 t)
  have h16 : ¬ p true 0 2 := fun t => c317 h h15 t h4 h2 h13 h6
  have h17 : ¬ p true 2 5 := fun t => c269 h h15 h0 h4 t h13 h6
  have h18 : ¬ p true 4 6 := fun t => c533 h h15 h0 h2 _x40 t h6
  have h19 : ¬ p true 1 4 := fun t => c521 h h15 h0 t _x40 h13 h6
  have h20 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h16)
  have h21 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h17)
  have h22 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h18)
  have h23 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h19)
  have h24 : p false 3 5 := Classical.byContradiction (fun t => c13106 h h23 h8 h22 h12 t h11 _x15 h10 h20 _x21)
  exact c810 h h10 h12 h24 h21 _x13 h22
theorem c13767 (_x19 : ¬ p false 4 5) (_x13 : p false 2 4) (_x1 : ¬ p false 0 1) (_x10 : ¬ p false 1 5) (_x5 : ¬ p false 0 5) (_x15 : p false 2 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c13761 h _x1 t _x10 _x5 _x15 _x37 _x29 _x7)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h3 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h6 : ¬ p false 3 6 := fun t => c13763 h t _x10 _x5 _x15 _x37 _x29 _x7
  have h7 : p true 3 6 := Classical.byContradiction (fun t => c18 h h6 t)
  have h8 : ¬ p true 2 3 := fun t => c371 h h4 h2 h3 h5 t h7
  have h9 : ¬ p true 1 6 := fun t => c13712 h t _x15 _x37 _x29 _x7
  have h10 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h9)
  have h11 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h12 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h13 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h14 : ¬ p false 0 4 := fun t => c13750 h h8 _x19 _x13 _x1 t _x10 h2 h9 _x15 h4 _x37 _x29 h5
  have h15 : p false 5 6 := Classical.byContradiction (fun t => c13766 h t h13 _x13 _x1 _x10 _x5 _x15 _x37 _x29 _x7)
  have h16 : ¬ p false 2 5 := fun t => c802 h h10 h12 h11 _x13 t h15
  have h17 : p true 2 5 := Classical.byContradiction (fun t => c14 h h16 t)
  have h18 : ¬ p false 0 2 := fun t => c13723 h t h16 _x13 _x1 h0 _x10 h2 h9 _x15 h4 _x37 _x29 h5
  have h19 : ¬ p false 0 3 := fun t => c13728 h t h16 _x13 _x1 h0 _x10 _x5 _x15 _x37 _x29 _x7
  have h20 : ¬ p true 4 6 := fun t => c387 h h4 h1 h5 h17 h13 t
  have h21 : p false 0 6 := Classical.byContradiction (fun t => c13743 h _x19 h18 h14 t h19 _x13 h0 _x10 h9 _x15 h4 _x37 _x29 h5)
  exact c13731 h h13 h21 h15 h20 h19 h16 _x13 _x1 h0 _x10 h9 _x15 h4 _x37 _x29 h5
theorem c13768 (_x13 : p false 2 4) (_x1 : ¬ p false 0 1) (_x10 : ¬ p false 1 5) (_x5 : ¬ p false 0 5) (_x15 : p false 2 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c13761 h _x1 t _x10 _x5 _x15 _x37 _x29 _x7)
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : ¬ p false 3 6 := fun t => c13763 h t _x10 _x5 _x15 _x37 _x29 _x7
  have h6 : p true 3 6 := Classical.byContradiction (fun t => c18 h h5 t)
  have h7 : ¬ p true 2 3 := fun t => c371 h h3 h1 h2 h4 t h6
  have h8 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h7)
  have h9 : ¬ p true 1 6 := fun t => c13712 h t _x15 _x37 _x29 _x7
  have h10 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h9)
  have h11 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h12 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h13 : p false 4 5 := Classical.byContradiction (fun t => c13767 h t _x13 _x1 _x10 _x5 _x15 _x37 _x29 _x7)
  have h14 : ¬ p false 2 5 := fun t => c806 h h10 h12 h11 h13 t _x15
  have h15 : ¬ p false 5 6 := fun t => c790 h h10 h12 h8 _x13 h13 t
  have h16 : ¬ p false 0 2 := fun t => c13723 h t h14 _x13 _x1 h0 _x10 h1 h9 _x15 h3 _x37 _x29 h4
  have h17 : ¬ p false 0 3 := fun t => c13728 h t h14 _x13 _x1 h0 _x10 _x5 _x15 _x37 _x29 _x7
  exact c13730 h h15 h17 h16 h14 _x13 _x1 h0 _x10 h10 _x15 h3 h12 h4
theorem c13769 (_x1 : ¬ p false 0 1) (_x10 : ¬ p false 1 5) (_x5 : ¬ p false 0 5) (_x15 : p false 2 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : ¬ p false 3 6 := fun t => c13763 h t _x10 _x5 _x15 _x37 _x29 _x7
  have h5 : p true 3 6 := Classical.byContradiction (fun t => c18 h h4 t)
  have h6 : ¬ p true 2 3 := fun t => c371 h h2 h0 h1 h3 t h5
  have h7 : ¬ p true 1 6 := fun t => c13712 h t _x15 _x37 _x29 _x7
  have h8 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h9 : p true 0 4 := Classical.byContradiction (fun t => c13761 h _x1 t _x10 _x5 _x15 _x37 _x29 _x7)
  have h10 : ¬ p false 2 4 := fun t => c13768 h t _x1 _x10 _x5 _x15 _x37 _x29 _x7
  have h11 : p true 2 4 := Classical.byContradiction (fun t => c13 h h10 t)
  have h12 : ¬ p false 0 2 := fun t => c13736 h t h10 _x1 h9 h1 _x5 _x15 _x37 _x29 _x7
  have h13 : ¬ p false 0 3 := fun t => c13740 h t h10 _x1 h9 h1 _x5 _x15 _x37 _x29 _x7
  have h14 : ¬ p true 5 6 := fun t => c475 h h2 h9 h11 h3 h1 t
  have h15 : ¬ p true 4 6 := fun t => c491 h h2 h0 h1 h3 h11 t
  have h16 : p true 0 2 := Classical.byContradiction (fun t => c2 h h12 t)
  have h17 : p true 0 3 := Classical.byContradiction (fun t => c3 h h13 t)
  have h18 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h14)
  have h19 : ¬ p true 4 5 := fun t => c13735 h t h15 h11 h8 h9 h1 h7 h2 _x37 _x29 h3
  have h20 : ¬ p false 4 5 := fun t => c13760 h h6 h18 t h17 h15 h11 h8 h16 h1 h0 h7 _x15 h2 _x37 _x29
  exact c19 h h20 h19
theorem c13770 (_x19 : ¬ p false 4 5) (_x13 : p false 2 4) (_x1 : p false 0 1) (_x39 : p true 3 6) (_x10 : ¬ p false 1 5) (_x26 : p true 0 5) (_x32 : ¬ p true 1 6) (_x15 : p false 2 6) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h1 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h3 : ¬ p false 0 3 := fun t => c180 h t _x1 h1 _x15 _x13 h2
  have h4 : p true 0 3 := Classical.byContradiction (fun t => c3 h h3 t)
  have h5 : ¬ p true 2 6 := fun t => c369 h _x26 h4 _x39 t _x28 h0
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h7 : ¬ p false 0 6 := fun t => c158 h t _x1 h6 h2 _x13 _x15
  have h8 : ¬ p true 2 3 := fun t => c371 h _x27 _x26 h0 _x28 t _x39
  have h9 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h8)
  have h10 : ¬ p false 0 4 := fun t => c178 h t _x1 h1 _x15 h9 h2
  have h11 : p true 0 4 := Classical.byContradiction (fun t => c4 h h10 t)
  have h12 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h13 : p false 0 2 := Classical.byContradiction (fun t => c13743 h _x19 t h10 h7 h3 _x13 h11 _x10 _x32 _x15 _x27 _x37 _x29 _x28)
  have h14 : ¬ p false 4 6 := fun t => c160 h h13 _x1 h6 h2 t _x15
  have h15 : p true 4 6 := Classical.byContradiction (fun t => c20 h h14 t)
  have h16 : ¬ p true 2 4 := fun t => c491 h _x27 _x26 h0 _x28 t h15
  have h17 : ¬ p true 0 1 := fun t => c533 h h4 t h0 h12 h15 _x39
  have h18 : ¬ p true 1 4 := fun t => c583 h _x26 h4 _x39 h15 t h0
  have h19 : ¬ p true 0 2 := fun t => c435 h _x27 t _x28 h0 h12 h15
  exact c1205 h h17 _x29 h18 _x32 h19 h8 h16 h5
theorem c13771 (_x13 : p false 2 4) (_x1 : p false 0 1) (_x39 : p true 3 6) (_x10 : ¬ p false 1 5) (_x26 : p true 0 5) (_x32 : ¬ p true 1 6) (_x15 : p false 2 6) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h3 : ¬ p true 2 3 := fun t => c371 h _x27 _x26 h2 _x28 t _x39
  have h4 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h3)
  have h5 : ¬ p false 0 4 := fun t => c178 h t _x1 h0 _x15 h4 h1
  have h6 : p true 0 4 := Classical.byContradiction (fun t => c4 h h5 t)
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h8 : ¬ p false 0 3 := fun t => c180 h t _x1 h0 _x15 _x13 h1
  have h9 : p true 0 3 := Classical.byContradiction (fun t => c3 h h8 t)
  have h10 : ¬ p true 2 6 := fun t => c369 h _x26 h9 _x39 t _x28 h2
  have h11 : p false 4 5 := Classical.byContradiction (fun t => c13770 h t _x13 _x1 _x39 _x10 _x26 _x32 _x15 _x27 _x37 _x29 _x28)
  have h12 : ¬ p false 2 5 := fun t => c806 h h0 h7 h1 h11 t _x15
  have h13 : ¬ p false 3 5 := fun t => c814 h h0 h7 t h11 _x13 _x15
  have h14 : p true 2 5 := Classical.byContradiction (fun t => c14 h h12 t)
  have h15 : p true 3 5 := Classical.byContradiction (fun t => c17 h h13 t)
  have h16 : ¬ p true 2 4 := fun t => c127 h h6 h9 h15 h2 _x28 t
  have h17 : ¬ p true 1 4 := fun t => c129 h h6 h9 h15 h14 _x28 t
  have h18 : ¬ p true 0 2 := fun t => c315 h _x27 t _x28 h2 h15 _x39
  have h19 : ¬ p true 0 1 := fun t => c267 h _x27 t _x28 h14 h15 _x39
  exact c1205 h h19 _x29 h17 _x32 h18 h3 h16 h10
theorem c13772 (_x10 : ¬ p false 1 5) (_x5 : ¬ p false 0 5) (_x15 : p false 2 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h1 : ¬ p true 1 6 := fun t => c13712 h t _x15 _x37 _x29 _x7
  have h2 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h1)
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h4 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h6 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h7 : ¬ p false 3 6 := fun t => c13763 h t _x10 _x5 _x15 _x37 _x29 _x7
  have h8 : p true 3 6 := Classical.byContradiction (fun t => c18 h h7 t)
  have h9 : ¬ p true 2 3 := fun t => c371 h h3 h0 h6 h5 t h8
  have h10 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h9)
  have h11 : p false 0 1 := Classical.byContradiction (fun t => c13769 h t _x10 _x5 _x15 _x37 _x29 _x7)
  have h12 : ¬ p false 0 4 := fun t => c178 h t h11 h2 _x15 h10 h4
  have h13 : p true 0 4 := Classical.byContradiction (fun t => c4 h h12 t)
  have h14 : ¬ p false 2 4 := fun t => c13771 h t h11 h8 _x10 h0 h1 _x15 h3 _x37 _x29 h5
  have h15 : p true 2 4 := Classical.byContradiction (fun t => c13 h h14 t)
  have h16 : ¬ p false 2 5 := fun t => c13745 h t h14 h11 h13 _x10 _x5 _x15 _x37 _x29 _x7
  have h17 : ¬ p false 0 3 := fun t => c13746 h t h14 h11 h13 _x10 _x5 _x15 _x37 _x29 _x7
  have h18 : ¬ p true 5 6 := fun t => c475 h h3 h13 h15 h5 h6 t
  have h19 : ¬ p true 4 6 := fun t => c491 h h3 h0 h6 h5 h15 t
  have h20 : p true 2 5 := Classical.byContradiction (fun t => c14 h h16 t)
  have h21 : p true 0 3 := Classical.byContradiction (fun t => c3 h h17 t)
  have h22 : ¬ p true 3 5 := fun t => c711 h h3 h13 h15 h20 t h8
  have h23 : ¬ p true 2 6 := fun t => c369 h h0 h21 h8 t h5 h6
  exact c1737 h _x29 h9 _x37 h22 h1 h23 h19 h18
theorem c13773 (_x2 : p false 0 2) (_x31 : p true 1 5) (_x3 : p false 0 3) (_x36 : ¬ p true 2 6) (_x25 : p true 0 4) (_x38 : p true 3 5) (_x42 : p true 5 6) (_x13 : p false 2 4) (_x22 : p true 0 1) (_x26 : p true 0 5) (_x11 : p false 1 6) (_x15 : p false 2 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : ¬ p false 4 6 := fun t => c216 h _x3 _x2 _x13 t _x11 h1
  have h3 : ¬ p false 1 4 := fun t => c220 h _x3 _x2 _x15 _x11 t h0
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c20 h h2 t)
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c9 h h3 t)
  have h6 : p true 3 6 := Classical.byContradiction (fun t => c12693 h _x42 t _x22 _x36 h4 _x25 h5 _x26 _x38 _x37 _x28 _x29)
  exact c529 h _x25 _x22 _x31 _x38 h6 h4
theorem c13774 (_x31 : p true 1 5) (_x3 : p false 0 3) (_x25 : p true 0 4) (_x13 : p false 2 4) (_x1 : ¬ p false 0 1) (_x10 : p false 1 5) (_x26 : p true 0 5) (_x11 : p false 1 6) (_x15 : p false 2 6) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : ¬ p false 0 4 := fun t => c232 h t _x3 h0 _x11 _x15 _x13
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h3 : ¬ p false 5 6 := fun t => c804 h _x10 h0 h2 _x13 _x15 t
  have h4 : p true 5 6 := Classical.byContradiction (fun t => c21 h h3 t)
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h6 : ¬ p false 3 5 := fun t => c856 h _x11 _x10 t h2 _x13 _x15
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c17 h h6 t)
  have h8 : ¬ p true 2 3 := fun t => c263 h _x27 h5 _x28 t h7 h4
  have h9 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h8)
  have h10 : ¬ p false 4 5 := fun t => c860 h _x11 _x10 t h2 h9 _x15
  have h11 : p true 4 5 := Classical.byContradiction (fun t => c19 h h10 t)
  have h12 : ¬ p true 2 6 := fun t => c393 h _x25 h5 _x28 t h4 h11
  have h13 : ¬ p false 0 2 := fun t => c13773 h t _x31 _x3 h12 _x25 h7 h4 _x13 h5 _x26 _x11 _x15 _x37 _x29 _x28
  have h14 : p true 0 2 := Classical.byContradiction (fun t => c2 h h13 t)
  have h15 : ¬ p true 3 6 := fun t => c315 h _x27 h14 _x28 _x31 h7 t
  have h16 : ¬ p true 1 4 := fun t => c431 h _x27 h14 _x28 t h11 h4
  have h17 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h15)
  have h18 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h16)
  have h19 : ¬ p false 2 5 := fun t => c852 h _x11 _x10 t _x13 h2 h17
  have h20 : ¬ p false 0 6 := fun t => c230 h t _x3 h0 h18 _x13 _x15
  exact c1072 h _x1 h13 h1 h20 h19 h6 h10 h3
theorem c13775 (_x41 : p true 4 6) (_x30 : p true 1 4) (_x42 : p true 5 6) (_x26 : p true 0 5) (_x22 : p true 0 1) (_x29 : ¬ p true 1 3) (_x38 : p true 3 5) (_x36 : ¬ p true 2 6) (_x25 : p true 0 4) (_x37 : ¬ p true 3 4) (_x28 : p true 1 2) : False := by
  have h0 : p true 3 6 := Classical.byContradiction (fun t => c12693 h _x42 t _x22 _x36 _x41 _x25 _x30 _x26 _x38 _x37 _x28 _x29)
  exact c523 h _x26 _x22 _x30 _x41 h0 _x38
theorem c13776 (_x2 : p false 0 2) (_x31 : ¬ p true 1 5) (_x3 : p false 0 3) (_x36 : ¬ p true 2 6) (_x25 : p true 0 4) (_x34 : ¬ p true 2 4) (_x38 : p true 3 5) (_x42 : p true 5 6) (_x13 : p false 2 4) (_x22 : p true 0 1) (_x26 : p true 0 5) (_x32 : ¬ p true 1 6) (_x15 : p false 2 6) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 2 3 := fun t => c263 h _x27 _x22 _x28 t _x38 _x42
  have h1 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : ¬ p false 4 6 := fun t => c216 h _x3 _x2 _x13 t h1 h3
  have h5 : ¬ p true 2 5 := fun t => c13718 h _x3 _x2 t _x13 _x26 h1 _x15 _x27 h2 h3 _x28
  have h6 : p true 4 6 := Classical.byContradiction (fun t => c20 h h4 t)
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c1187 h _x29 t _x31 _x32 h0 _x34 h5 _x36)
  exact c13775 h h6 h7 _x42 _x26 _x22 _x29 _x38 _x36 _x25 _x37 _x28
theorem c13777 (_x3 : p false 0 3) (_x25 : p true 0 4) (_x13 : p false 2 4) (_x1 : ¬ p false 0 1) (_x10 : p false 1 5) (_x26 : p true 0 5) (_x32 : ¬ p true 1 6) (_x15 : p false 2 6) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : ¬ p false 5 6 := fun t => c804 h _x10 h2 h1 _x13 _x15 t
  have h4 : p true 5 6 := Classical.byContradiction (fun t => c21 h h3 t)
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h6 : ¬ p false 3 5 := fun t => c856 h h0 _x10 t h1 _x13 _x15
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c17 h h6 t)
  have h8 : ¬ p true 2 3 := fun t => c263 h _x27 h5 _x28 t h7 h4
  have h9 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h8)
  have h10 : ¬ p false 4 5 := fun t => c860 h h0 _x10 t h1 h9 _x15
  have h11 : p true 4 5 := Classical.byContradiction (fun t => c19 h h10 t)
  have h12 : ¬ p true 2 6 := fun t => c393 h _x25 h5 _x28 t h4 h11
  have h13 : ¬ p true 2 4 := fun t => c383 h _x27 h5 _x28 t h11 h4
  have h14 : ¬ p false 0 4 := fun t => c232 h t _x3 h2 h0 _x15 _x13
  have h15 : ¬ p true 1 5 := fun t => c13774 h t _x3 _x25 _x13 _x1 _x10 _x26 h0 _x15 _x27 _x37 _x29 _x28
  have h16 : ¬ p false 0 2 := fun t => c13776 h t h15 _x3 h12 _x25 h13 h7 h4 _x13 h5 _x26 _x32 _x15 _x27 _x37 _x29 _x28
  have h17 : p true 0 2 := Classical.byContradiction (fun t => c2 h h16 t)
  have h18 : ¬ p true 1 4 := fun t => c431 h _x27 h17 _x28 t h11 h4
  have h19 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h18)
  have h20 : p true 2 5 := Classical.byContradiction (fun t => c1187 h _x29 h18 h15 _x32 h8 h13 t h12)
  have h21 : ¬ p false 0 6 := fun t => c230 h t _x3 h2 h19 _x13 _x15
  have h22 : ¬ p true 4 6 := fun t => c387 h _x27 h5 _x28 h20 h11 t
  have h23 : p false 2 5 := Classical.byContradiction (fun t => c1072 h _x1 h16 h14 h21 t h6 h10 h3)
  have h24 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h22)
  exact c808 h _x10 h2 h1 h24 _x15 h23
theorem c13778 (_x14 : p false 2 5) (_x31 : p true 1 5) (_x25 : p true 0 4) (_x13 : p false 2 4) (_x22 : p true 0 1) (_x10 : p false 1 5) (_x11 : p false 1 6) (_x15 : p false 2 6) (_x16 : p false 3 4) (_x8 : p false 1 3) : False := by
  have h0 : ¬ p false 3 5 := fun t => c856 h _x11 _x10 t _x16 _x13 _x15
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h h0 t)
  have h2 : ¬ p false 4 6 := fun t => c808 h _x10 _x8 _x16 t _x15 _x14
  have h3 : ¬ p false 3 6 := fun t => c852 h _x11 _x10 _x14 _x13 _x16 t
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c20 h h2 t)
  have h5 : p true 3 6 := Classical.byContradiction (fun t => c18 h h3 t)
  exact c529 h _x25 _x22 _x31 h1 h5 h4
theorem c13779 (_x14 : ¬ p false 2 5) (_x3 : ¬ p false 0 3) (_x25 : p true 0 4) (_x19 : ¬ p false 4 5) (_x17 : ¬ p false 3 5) (_x21 : ¬ p false 5 6) (_x13 : p false 2 4) (_x1 : ¬ p false 0 1) (_x11 : p false 1 6) (_x15 : p false 2 6) (_x27 : p true 0 6) (_x16 : p false 3 4) (_x8 : p false 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h1 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h4 : ¬ p true 2 3 := fun t => c263 h _x27 h2 _x28 t h3 h1
  have h5 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h4)
  have h6 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h7 : ¬ p true 4 6 := fun t => c387 h _x27 h2 _x28 h6 h0 t
  have h8 : ¬ p true 1 4 := fun t => c467 h _x27 _x25 t _x28 h6 h1
  have h9 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h7)
  have h10 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h8)
  have h11 : ¬ p false 0 2 := fun t => c13106 h h10 h5 h9 _x8 _x17 _x16 _x15 _x11 t _x21
  have h12 : p false 0 4 := Classical.byContradiction (fun t => c1082 h _x1 h11 _x3 t _x14 _x17 _x19 _x21)
  have h13 : p false 0 6 := Classical.byContradiction (fun t => c1077 h _x1 h11 _x3 t _x14 _x17 _x19 _x21)
  exact c256 h h13 h12 _x13 h5 _x8 _x11
theorem c13780 (_x25 : p true 0 4) (_x13 : p false 2 4) (_x1 : ¬ p false 0 1) (_x10 : p false 1 5) (_x26 : p true 0 5) (_x32 : ¬ p true 1 6) (_x15 : p false 2 6) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : ¬ p false 5 6 := fun t => c804 h _x10 h2 h1 _x13 _x15 t
  have h4 : p true 5 6 := Classical.byContradiction (fun t => c21 h h3 t)
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h6 : ¬ p false 3 5 := fun t => c856 h h0 _x10 t h1 _x13 _x15
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c17 h h6 t)
  have h8 : ¬ p true 2 3 := fun t => c263 h _x27 h5 _x28 t h7 h4
  have h9 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h8)
  have h10 : ¬ p false 4 5 := fun t => c860 h h0 _x10 t h1 h9 _x15
  have h11 : p true 4 5 := Classical.byContradiction (fun t => c19 h h10 t)
  have h12 : ¬ p true 2 6 := fun t => c393 h _x25 h5 _x28 t h4 h11
  have h13 : ¬ p false 0 3 := fun t => c13777 h t _x25 _x13 _x1 _x10 _x26 _x32 _x15 _x27 _x37 _x29 _x28
  have h14 : p true 0 3 := Classical.byContradiction (fun t => c3 h h13 t)
  have h15 : p false 2 5 := Classical.byContradiction (fun t => c13779 h t h13 _x25 h10 h6 h3 _x13 _x1 h0 _x15 _x27 h1 h2 _x28)
  have h16 : ¬ p false 4 6 := fun t => c808 h _x10 h2 h1 t _x15 h15
  have h17 : ¬ p true 1 5 := fun t => c13778 h h15 t _x25 _x13 h5 _x10 h0 _x15 h1 h2
  have h18 : p true 4 6 := Classical.byContradiction (fun t => c20 h h16 t)
  exact c12254 h _x32 _x25 h1 h7 h14 h15 h17 h12 _x10 h5 h18 _x28 _x29
theorem c13781 (_x13 : p false 2 4) (_x1 : ¬ p false 0 1) (_x10 : p false 1 5) (_x26 : p true 0 5) (_x32 : ¬ p true 1 6) (_x15 : p false 2 6) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : ¬ p false 5 6 := fun t => c804 h _x10 h3 h2 _x13 _x15 t
  have h5 : ¬ p false 3 5 := fun t => c856 h h1 _x10 t h2 _x13 _x15
  have h6 : p true 5 6 := Classical.byContradiction (fun t => c21 h h4 t)
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c17 h h5 t)
  have h8 : ¬ p true 2 3 := fun t => c263 h _x27 h0 _x28 t h7 h6
  have h9 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h8)
  have h10 : ¬ p false 4 5 := fun t => c860 h h1 _x10 t h2 h9 _x15
  have h11 : p true 4 5 := Classical.byContradiction (fun t => c19 h h10 t)
  have h12 : ¬ p true 2 4 := fun t => c383 h _x27 h0 _x28 t h11 h6
  have h13 : ¬ p true 0 4 := fun t => c13780 h t _x13 _x1 _x10 _x26 _x32 _x15 _x27 _x37 _x29 _x28
  have h14 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h13)
  have h15 : ¬ p false 0 2 := fun t => c218 h h14 t _x15 h1 h3 h2
  have h16 : ¬ p false 0 3 := fun t => c232 h h14 t h3 h1 _x15 _x13
  have h17 : ¬ p false 0 6 := fun t => c256 h t h14 _x13 h9 h3 h1
  have h18 : p true 0 2 := Classical.byContradiction (fun t => c2 h h15 t)
  have h19 : p true 0 3 := Classical.byContradiction (fun t => c3 h h16 t)
  have h20 : p false 2 5 := Classical.byContradiction (fun t => c1077 h _x1 h15 h16 h17 t h5 h10 h4)
  have h21 : ¬ p true 1 4 := fun t => c431 h _x27 h18 _x28 t h11 h6
  have h22 : ¬ p true 2 6 := fun t => c273 h h19 h0 _x28 t h6 h7
  have h23 : ¬ p false 4 6 := fun t => c808 h _x10 h3 h2 t _x15 h20
  have h24 : ¬ p false 3 6 := fun t => c852 h h1 _x10 h20 _x13 h2 t
  have h25 : p true 4 6 := Classical.byContradiction (fun t => c20 h h23 t)
  have h26 : p true 3 6 := Classical.byContradiction (fun t => c18 h h24 t)
  have h27 : ¬ p true 1 5 := fun t => c435 h _x27 h18 _x28 t h11 h25
  have h28 : ¬ p true 2 5 := fun t => c653 h h19 h18 t h11 h25 h26
  exact c1187 h _x29 h21 h27 _x32 h8 h12 h28 h22
theorem c13782 (_x41 : p true 4 6) (_x3 : p false 0 3) (_x19 : ¬ p false 4 5) (_x25 : p true 0 4) (_x13 : ¬ p false 2 4) (_x1 : ¬ p false 0 1) (_x10 : p false 1 5) (_x5 : ¬ p false 0 5) (_x11 : p false 1 6) (_x15 : p false 2 6) (_x27 : p true 0 6) (_x16 : p false 3 4) (_x8 : p false 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h3 : ¬ p true 5 6 := fun t => c383 h _x27 h0 _x28 h1 h2 t
  have h4 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h3)
  have h5 : ¬ p false 0 2 := fun t => c344 h _x3 t _x15 h4 _x10 _x8
  have h6 : ¬ p true 2 5 := fun t => c387 h _x27 h0 _x28 t h2 _x41
  have h7 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h6)
  have h8 : ¬ p false 4 6 := fun t => c808 h _x10 _x8 _x16 t _x15 h7
  have h9 : ¬ p false 0 6 := fun t => c350 h t _x3 _x8 _x10 h7 _x15
  have h10 : p false 1 4 := Classical.byContradiction (fun t => c1024 h _x1 h5 _x5 h9 t _x13 _x19 h8)
  have h11 : ¬ p false 2 3 := fun t => c834 h _x11 h10 _x16 t h7 h4
  have h12 : ¬ p false 3 6 := fun t => c840 h _x10 h10 _x16 t _x15 h7
  have h13 : p true 2 3 := Classical.byContradiction (fun t => c12 h h11 t)
  have h14 : p true 3 6 := Classical.byContradiction (fun t => c18 h h12 t)
  exact c145 h _x25 h0 _x28 h13 h14 _x41
theorem c13783 (_x38 : p true 3 5) (_x41 : ¬ p true 4 6) (_x40 : p true 4 5) (_x25 : p true 0 4) (_x1 : ¬ p false 0 1) (_x10 : p false 1 5) (_x26 : p true 0 5) (_x32 : ¬ p true 1 6) (_x15 : p false 2 6) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : ¬ p false 2 4 := fun t => c13781 h t _x1 _x10 _x26 _x32 _x15 _x27 _x37 _x29 _x28
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c13 h h1 t)
  have h3 : ¬ p true 5 6 := fun t => c383 h _x27 h0 _x28 h2 _x40 t
  have h4 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h3)
  have h5 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h6 : ¬ p true 0 3 := fun t => c29 h t h0 _x28 h2 _x40 _x38
  have h7 : ¬ p true 2 3 := fun t => c25 h _x25 h0 _x28 t _x38 _x40
  have h8 : p true 2 6 := Classical.byContradiction (fun t => c1757 h h6 _x29 h7 _x37 _x32 t _x41 h3)
  have h9 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h7)
  have h10 : ¬ p true 1 4 := fun t => c499 h _x27 _x26 _x40 t _x28 h8
  have h11 : ¬ p false 1 4 := fun t => c836 h _x10 t h5 h9 _x15 h4
  exact c9 h h11 h10
theorem c13784 (_x33 : ¬ p true 2 3) (_x38 : ¬ p true 3 5) (_x41 : ¬ p true 4 6) (_x42 : ¬ p true 5 6) (_x40 : p true 4 5) (_x10 : p false 1 5) (_x26 : p true 0 5) (_x32 : ¬ p true 1 6) (_x15 : p false 2 6) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h2 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c1737 h _x29 _x33 _x37 _x38 _x32 t _x41 _x42)
  have h4 : ¬ p false 1 4 := fun t => c836 h _x10 t h1 h2 _x15 h0
  have h5 : ¬ p true 1 4 := fun t => c499 h _x27 _x26 _x40 t _x28 h3
  exact c9 h h4 h5
theorem c13785 (_x30 : p true 1 4) (_x33 : p true 2 3) (_x41 : ¬ p true 4 6) (_x40 : p true 4 5) (_x34 : p true 2 4) (_x22 : p true 0 1) (_x26 : p true 0 5) (_x32 : ¬ p true 1 6) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 5 6 := fun t => c383 h _x27 _x22 _x28 _x34 _x40 t
  have h1 : ¬ p true 2 6 := fun t => c499 h _x27 _x26 _x40 _x30 _x28 t
  have h2 : p true 0 3 := Classical.byContradiction (fun t => c13755 h t _x30 h1 h0 _x41 _x34 _x22 _x26 _x32 _x37 _x29)
  exact c115 h _x26 h2 _x33 _x28 _x30 _x40
theorem c13786 (_x3 : p false 0 3) (_x19 : ¬ p false 4 5) (_x25 : p true 0 4) (_x1 : ¬ p false 0 1) (_x5 : ¬ p false 0 5) (_x15 : p false 2 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h3 : ¬ p true 1 6 := fun t => c13712 h t _x15 _x37 _x29 _x7
  have h4 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h5 : p false 1 5 := Classical.byContradiction (fun t => c13772 h t _x5 _x15 _x37 _x29 _x7)
  have h6 : ¬ p false 2 4 := fun t => c13781 h t _x1 h5 h4 h3 _x15 h2 _x37 _x29 h1
  have h7 : p true 2 4 := Classical.byContradiction (fun t => c13 h h6 t)
  have h8 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h9 : ¬ p true 5 6 := fun t => c383 h h2 h0 h1 h7 h8 t
  have h10 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h9)
  have h11 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h3)
  have h12 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h13 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h14 : ¬ p true 4 6 := fun t => c13782 h t _x3 _x19 _x25 h6 _x1 h5 _x5 h11 _x15 h2 h12 h13 h1
  have h15 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h14)
  have h16 : ¬ p false 2 5 := fun t => c808 h h5 h13 h12 h15 _x15 t
  have h17 : ¬ p false 0 4 := fun t => c556 h t _x3 h13 h5 h10 h15
  have h18 : ¬ p true 3 5 := fun t => c13783 h t h14 h8 _x25 _x1 h5 h4 h3 _x15 h2 _x37 _x29 h1
  have h19 : p true 2 3 := Classical.byContradiction (fun t => c13784 h t h18 h14 h9 h8 h5 h4 h3 _x15 h2 _x37 _x29 h1)
  have h20 : ¬ p true 1 4 := fun t => c13785 h t h19 h14 h8 h7 h0 h4 h3 h2 _x37 _x29 h1
  have h21 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h20)
  have h22 : ¬ p false 0 6 := fun t => c562 h t _x3 h12 h21 h5 h10
  have h23 : ¬ p false 2 3 := fun t => c836 h h5 h21 h12 t _x15 h10
  exact c921 h _x1 h17 _x5 h22 _x7 h23 h6 h16
theorem c13787 (_x41 : p true 4 6) (_x3 : ¬ p false 0 3) (_x19 : ¬ p false 4 5) (_x13 : ¬ p false 2 4) (_x1 : ¬ p false 0 1) (_x10 : p false 1 5) (_x5 : ¬ p false 0 5) (_x11 : p false 1 6) (_x15 : p false 2 6) (_x27 : p true 0 6) (_x16 : p false 3 4) (_x8 : p false 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h3 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h4 : ¬ p true 3 5 := fun t => c29 h h3 h0 _x28 h1 h2 t
  have h5 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h4)
  have h6 : ¬ p true 2 5 := fun t => c387 h _x27 h0 _x28 t h2 _x41
  have h7 : ¬ p true 3 6 := fun t => c149 h h3 h0 _x28 h1 _x41 t
  have h8 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h6)
  have h9 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h7)
  have h10 : ¬ p false 4 6 := fun t => c808 h _x10 _x8 _x16 t _x15 h8
  have h11 : ¬ p false 1 4 := fun t => c838 h _x11 t _x16 h5 h8 _x15
  have h12 : p false 0 2 := Classical.byContradiction (fun t => c12241 h _x16 t _x11 h9 _x5 _x3 h8 _x15 _x10 _x1 h10 _x8)
  have h13 : p false 0 6 := Classical.byContradiction (fun t => c1019 h _x1 _x3 _x5 t h11 _x13 _x19 h10)
  exact c330 h h13 h12 h8 _x10 _x8 h9
theorem c13788 (_x19 : ¬ p false 4 5) (_x25 : p true 0 4) (_x1 : ¬ p false 0 1) (_x5 : ¬ p false 0 5) (_x15 : p false 2 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h2 : ¬ p true 1 6 := fun t => c13712 h t _x15 _x37 _x29 _x7
  have h3 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h4 : p false 1 5 := Classical.byContradiction (fun t => c13772 h t _x5 _x15 _x37 _x29 _x7)
  have h5 : ¬ p false 2 4 := fun t => c13781 h t _x1 h4 h3 h2 _x15 h1 _x37 _x29 h0
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c13 h h5 t)
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h8 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h2)
  have h9 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h10 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h11 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h12 : ¬ p true 5 6 := fun t => c383 h h1 h7 h0 h6 h11 t
  have h13 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h12)
  have h14 : ¬ p false 0 3 := fun t => c13786 h t _x19 _x25 _x1 _x5 _x15 _x37 _x29 _x7
  have h15 : p true 0 3 := Classical.byContradiction (fun t => c3 h h14 t)
  have h16 : ¬ p true 3 5 := fun t => c29 h h15 h7 h0 h6 h11 t
  have h17 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h16)
  have h18 : ¬ p true 4 6 := fun t => c13787 h t h14 _x19 h5 _x1 h4 _x5 h8 _x15 h1 h9 h10 h0
  have h19 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h18)
  have h20 : p true 2 3 := Classical.byContradiction (fun t => c13784 h t h16 h18 h12 h11 h4 h3 h2 _x15 h1 _x37 _x29 h0)
  have h21 : ¬ p false 2 5 := fun t => c808 h h4 h10 h9 h19 _x15 t
  have h22 : ¬ p true 3 6 := fun t => c739 h h1 h3 h11 h6 h20 t
  have h23 : ¬ p false 2 3 := fun t => c12265 h t h20 h15 h8 h13 h9 h3 _x15 h4 h0
  have h24 : p true 2 5 := Classical.byContradiction (fun t => c14 h h21 t)
  have h25 : p false 0 6 := Classical.byContradiction (fun t => c926 h _x1 h14 _x5 t _x7 h23 h5 h21)
  have h26 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h22)
  have h27 : p false 0 4 := Classical.byContradiction (fun t => c936 h _x1 h14 t _x5 _x7 h23 h5 h21)
  exact c9037 h h27 h26 h25 h17 h0 h15 h24 h8 h4 h3
theorem c13789 (_x3 : p false 0 3) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x19 : p false 4 5) (_x13 : ¬ p false 2 4) (_x1 : ¬ p false 0 1) (_x10 : p false 1 5) (_x5 : ¬ p false 0 5) (_x11 : p false 1 6) (_x16 : p false 3 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : ¬ p false 0 6 := fun t => c566 h t _x3 _x16 _x19 _x10 _x11
  have h5 : p false 0 4 := Classical.byContradiction (fun t => c921 h _x1 t _x5 h4 _x7 _x12 _x13 _x14)
  have h6 : ¬ p false 3 6 := fun t => c580 h h5 _x3 t _x11 _x10 _x19
  have h7 : ¬ p false 5 6 := fun t => c560 h h5 _x3 _x8 _x11 t _x19
  have h8 : p true 3 6 := Classical.byContradiction (fun t => c18 h h6 t)
  have h9 : p true 5 6 := Classical.byContradiction (fun t => c21 h h7 t)
  exact c265 h h2 h1 h3 h0 h8 h9
theorem c13790 (_x19 : p false 4 5) (_x13 : ¬ p false 2 4) (_x1 : ¬ p false 0 1) (_x10 : p false 1 5) (_x5 : ¬ p false 0 5) (_x11 : p false 1 6) (_x15 : p false 2 6) (_x16 : p false 3 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : ¬ p false 2 5 := fun t => c806 h _x11 _x8 _x16 _x19 t _x15
  have h4 : ¬ p false 2 3 := fun t => c860 h _x11 _x10 _x19 _x16 t _x15
  have h5 : p true 2 3 := Classical.byContradiction (fun t => c12 h h4 t)
  have h6 : ¬ p false 0 3 := fun t => c13789 h t h4 h3 _x19 _x13 _x1 _x10 _x5 _x11 _x16 _x8 _x7
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c926 h _x1 h6 _x5 t _x7 h4 _x13 h3)
  have h8 : p false 0 4 := Classical.byContradiction (fun t => c936 h _x1 h6 t _x5 _x7 h4 _x13 h3)
  have h9 : ¬ p false 3 6 := fun t => c12992 h t h4 h6 _x10 h3 _x5 _x15 _x1 _x19 _x7 _x8 h7
  have h10 : ¬ p false 5 6 := fun t => c594 h h7 h8 _x16 _x8 _x10 t
  have h11 : p true 3 6 := Classical.byContradiction (fun t => c18 h h9 t)
  have h12 : p true 5 6 := Classical.byContradiction (fun t => c21 h h10 t)
  exact c265 h h1 h0 h2 h5 h11 h12
theorem c13791 (_x3 : p false 0 3) (_x2 : ¬ p false 0 2) (_x21 : p false 5 6) (_x4 : p false 0 4) (_x19 : ¬ p false 4 5) (_x13 : ¬ p false 2 4) (_x1 : ¬ p false 0 1) (_x10 : p false 1 5) (_x5 : ¬ p false 0 5) (_x15 : p false 2 6) (_x27 : p true 0 6) (_x16 : p false 3 4) (_x8 : p false 1 3) : False := by
  have h0 : ¬ p false 0 6 := fun t => c594 h t _x4 _x16 _x8 _x10 _x21
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h3 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h4 : ¬ p false 4 6 := fun t => c556 h _x4 _x3 _x8 _x10 _x21 t
  have h5 : p false 1 4 := Classical.byContradiction (fun t => c1024 h _x1 _x2 _x5 h0 t _x13 _x19 h4)
  have h6 : ¬ p false 2 3 := fun t => c836 h _x10 h5 _x16 t _x15 _x21
  have h7 : ¬ p false 3 6 := fun t => c584 h _x4 _x3 t _x21 _x10 h5
  have h8 : p true 2 3 := Classical.byContradiction (fun t => c12 h h6 t)
  have h9 : p true 3 6 := Classical.byContradiction (fun t => c18 h h7 t)
  exact c739 h _x27 h3 h1 h2 h8 h9
theorem c13792 (_x1 : ¬ p false 0 1) (_x5 : ¬ p false 0 5) (_x15 : p false 2 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c13772 h t _x5 _x15 _x37 _x29 _x7)
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h2 : ¬ p true 1 6 := fun t => c13712 h t _x15 _x37 _x29 _x7
  have h3 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h2)
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h5 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h8 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h9 : ¬ p false 2 4 := fun t => c13781 h t _x1 h0 h1 h2 _x15 h4 _x37 _x29 h7
  have h10 : p true 2 4 := Classical.byContradiction (fun t => c13 h h9 t)
  have h11 : ¬ p false 4 5 := fun t => c13790 h t h9 _x1 h0 _x5 h3 _x15 h5 h6 _x7
  have h12 : p true 4 5 := Classical.byContradiction (fun t => c19 h h11 t)
  have h13 : ¬ p true 0 4 := fun t => c13788 h h11 t _x1 _x5 _x15 _x37 _x29 _x7
  have h14 : ¬ p true 5 6 := fun t => c383 h h4 h8 h7 h10 h12 t
  have h15 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h13)
  have h16 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h14)
  have h17 : ¬ p false 0 2 := fun t => c218 h h15 t _x15 h3 h6 h5
  have h18 : ¬ p false 0 6 := fun t => c594 h t h15 h5 h6 h0 h16
  have h19 : ¬ p false 0 3 := fun t => c13791 h t h17 h16 h15 h11 h9 _x1 h0 _x5 _x15 h4 h5 h6
  have h20 : p true 0 3 := Classical.byContradiction (fun t => c3 h h19 t)
  have h21 : ¬ p true 4 6 := fun t => c13787 h t h19 h11 h9 _x1 h0 _x5 h3 _x15 h4 h5 h6 h7
  have h22 : ¬ p true 3 5 := fun t => c29 h h20 h8 h7 h10 h12 t
  have h23 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h21)
  have h24 : p true 2 3 := Classical.byContradiction (fun t => c13784 h t h22 h21 h14 h12 h0 h1 h2 _x15 h4 _x37 _x29 h7)
  have h25 : ¬ p false 2 5 := fun t => c808 h h0 h6 h5 h23 _x15 t
  have h26 : ¬ p false 2 3 := fun t => c12265 h t h24 h20 h3 h16 h5 h1 _x15 h0 h7
  exact c926 h _x1 h19 _x5 h18 _x7 h26 h9 h25
theorem c13793 (_x41 : p true 4 6) (_x36 : ¬ p true 2 6) (_x22 : p true 0 1) (_x40 : p true 4 5) (_x25 : p true 0 4) (_x13 : p false 2 4) (_x10 : p false 1 5) (_x26 : p true 0 5) (_x32 : ¬ p true 1 6) (_x15 : p false 2 6) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h2 : ¬ p false 5 6 := fun t => c804 h _x10 h0 h1 _x13 _x15 t
  have h3 : p true 5 6 := Classical.byContradiction (fun t => c21 h h2 t)
  have h4 : ¬ p true 2 4 := fun t => c383 h _x27 _x22 _x28 t _x40 h3
  have h5 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h6 : ¬ p false 3 5 := fun t => c856 h h5 _x10 t h1 _x13 _x15
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c17 h h6 t)
  have h8 : ¬ p true 2 3 := fun t => c263 h _x27 _x22 _x28 t h7 h3
  have h9 : ¬ p true 1 4 := fun t => c13775 h _x41 t h3 _x26 _x22 _x29 h7 _x36 _x25 _x37 _x28
  have h10 : ¬ p true 2 5 := fun t => c387 h _x27 _x22 _x28 t _x40 _x41
  have h11 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h10)
  have h12 : p true 1 5 := Classical.byContradiction (fun t => c1187 h _x29 h9 t _x32 h8 h4 h10 _x36)
  exact c13778 h h11 h12 _x25 _x13 _x22 _x10 h5 _x15 h1 h0
theorem c13794 (_x22 : p true 0 1) (_x19 : ¬ p false 4 5) (_x25 : p true 0 4) (_x13 : p false 2 4) (_x1 : p false 0 1) (_x10 : p false 1 5) (_x26 : p true 0 5) (_x32 : ¬ p true 1 6) (_x15 : p false 2 6) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h1 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h3 : ¬ p false 3 5 := fun t => c856 h h1 _x10 t h2 _x13 _x15
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h h3 t)
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h6 : ¬ p false 5 6 := fun t => c804 h _x10 h5 h2 _x13 _x15 t
  have h7 : p true 5 6 := Classical.byContradiction (fun t => c21 h h6 t)
  have h8 : ¬ p false 0 3 := fun t => c180 h t _x1 h1 _x15 _x13 h2
  have h9 : p true 0 3 := Classical.byContradiction (fun t => c3 h h8 t)
  have h10 : ¬ p true 2 3 := fun t => c263 h _x27 _x22 _x28 t h4 h7
  have h11 : ¬ p true 2 6 := fun t => c273 h h9 _x22 _x28 t h7 h4
  have h12 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h10)
  have h13 : ¬ p false 0 4 := fun t => c178 h t _x1 h1 _x15 h12 h2
  have h14 : ¬ p true 4 6 := fun t => c13793 h t h11 _x22 h0 _x25 _x13 _x10 _x26 _x32 _x15 _x27 _x37 _x29 _x28
  have h15 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h14)
  have h16 : ¬ p false 2 5 := fun t => c808 h _x10 h5 h2 h15 _x15 t
  have h17 : ¬ p false 0 2 := fun t => c160 h t _x1 h5 h2 h15 _x15
  exact c2460 h h13 h8 h17 _x19 h3 h6 h16 _x15 h2 _x13 h5
theorem c13795 (_x36 : ¬ p true 2 6) (_x34 : ¬ p true 2 4) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x33 : ¬ p true 2 3) (_x41 : p true 4 6) (_x22 : ¬ p true 0 1) (_x25 : p true 0 4) (_x38 : p true 3 5) (_x32 : ¬ p true 1 6) (_x29 : ¬ p true 1 3) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c1202 h _x22 _x29 _x30 _x32 _x33 _x34 t _x36)
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c1205 h _x22 _x29 _x30 _x32 t _x33 _x34 _x36)
  exact c649 h _x25 h1 h0 _x38 _x39 _x41
theorem c13796 (_x34 : ¬ p true 2 4) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x33 : ¬ p true 2 3) (_x41 : p true 4 6) (_x22 : ¬ p true 0 1) (_x40 : p true 4 5) (_x25 : p true 0 4) (_x38 : p true 3 5) (_x24 : p true 0 3) (_x32 : ¬ p true 1 6) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c13795 h t _x34 _x30 _x39 _x33 _x41 _x22 _x25 _x38 _x32 _x29)
  have h1 : ¬ p true 1 5 := fun t => c483 h _x27 _x25 _x40 t _x28 h0
  have h2 : ¬ p true 0 2 := fun t => c665 h _x24 t h0 _x41 _x40 _x38
  have h3 : ¬ p true 2 5 := fun t => c693 h _x25 _x24 _x38 t h0 _x41
  exact c1196 h _x22 _x30 h1 _x32 h2 _x33 _x34 h3
theorem c13797 (_x39 : p true 3 6) (_x33 : ¬ p true 2 3) (_x41 : p true 4 6) (_x22 : ¬ p true 0 1) (_x40 : p true 4 5) (_x25 : p true 0 4) (_x38 : p true 3 5) (_x42 : p true 5 6) (_x24 : p true 0 3) (_x32 : ¬ p true 1 6) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 1 4 := fun t => c2371 h t _x27 _x38 _x39 _x40 _x41 _x42
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c13796 h t h0 _x39 _x33 _x41 _x22 _x40 _x25 _x38 _x24 _x32 _x27 _x29 _x28)
  have h2 : ¬ p true 0 2 := fun t => c641 h _x24 t h1 _x40 _x42 _x39
  have h3 : ¬ p true 1 5 := fun t => c475 h _x27 _x25 h1 _x28 t _x42
  have h4 : ¬ p true 2 6 := fun t => c697 h _x25 _x24 _x38 _x42 t h1
  exact c2156 h _x33 _x32 h3 _x24 _x22 _x25 h2 h0 h4 _x39 _x42
theorem c13798 (_x33 : ¬ p true 2 3) (_x41 : p true 4 6) (_x22 : ¬ p true 0 1) (_x19 : ¬ p false 4 5) (_x25 : p true 0 4) (_x13 : p false 2 4) (_x1 : p false 0 1) (_x10 : p false 1 5) (_x32 : ¬ p true 1 6) (_x15 : p false 2 6) (_x27 : p true 0 6) (_x16 : p false 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h1 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h2 : ¬ p false 3 5 := fun t => c856 h h1 _x10 t _x16 _x13 _x15
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h h2 t)
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h5 : ¬ p false 5 6 := fun t => c804 h _x10 h4 _x16 _x13 _x15 t
  have h6 : p true 5 6 := Classical.byContradiction (fun t => c21 h h5 t)
  have h7 : ¬ p false 0 3 := fun t => c180 h t _x1 h1 _x15 _x13 _x16
  have h8 : p true 0 3 := Classical.byContradiction (fun t => c3 h h7 t)
  have h9 : ¬ p false 0 6 := fun t => c158 h t _x1 h4 _x16 _x13 _x15
  have h10 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h11 : ¬ p false 0 4 := fun t => c178 h t _x1 h1 _x15 h10 _x16
  have h12 : ¬ p true 3 6 := fun t => c13797 h t _x33 _x41 _x22 h0 _x25 h3 h6 h8 _x32 _x27 _x29 _x28
  have h13 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h12)
  have h14 : ¬ p false 0 2 := fun t => c184 h t _x1 h1 h13 _x16 _x13
  have h15 : ¬ p false 2 5 := fun t => c852 h h1 _x10 t _x13 _x16 h13
  exact c1062 h h14 h7 h11 h9 h15 h2 _x19 h5
theorem c13799 (_x41 : p true 4 6) (_x22 : ¬ p true 0 1) (_x19 : ¬ p false 4 5) (_x25 : p true 0 4) (_x13 : p false 2 4) (_x1 : p false 0 1) (_x10 : p false 1 5) (_x32 : ¬ p true 1 6) (_x15 : p false 2 6) (_x27 : p true 0 6) (_x16 : p false 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h1 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h2 : ¬ p false 3 5 := fun t => c856 h h1 _x10 t _x16 _x13 _x15
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h h2 t)
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h5 : ¬ p false 5 6 := fun t => c804 h _x10 h4 _x16 _x13 _x15 t
  have h6 : p true 5 6 := Classical.byContradiction (fun t => c21 h h5 t)
  have h7 : ¬ p false 0 3 := fun t => c180 h t _x1 h1 _x15 _x13 _x16
  have h8 : p true 0 3 := Classical.byContradiction (fun t => c3 h h7 t)
  have h9 : p true 2 3 := Classical.byContradiction (fun t => c13798 h t _x41 _x22 _x19 _x25 _x13 _x1 _x10 _x32 _x15 _x27 _x16 _x29 _x28)
  have h10 : ¬ p true 0 2 := fun t => c627 h _x27 t h9 h3 h0 _x41
  have h11 : ¬ p true 1 4 := fun t => c235 h _x27 h8 h9 _x28 t _x41
  have h12 : ¬ p true 1 5 := fun t => c117 h _x25 h8 h9 _x28 t h0
  have h13 : ¬ p true 2 6 := fun t => c681 h _x25 h8 h9 t h6 h0
  exact c6696 h h13 h0 _x16 _x32 h12 h8 h11 _x25 h6 _x22 h10 _x27
theorem c13800 (_x19 : ¬ p false 4 5) (_x25 : p true 0 4) (_x13 : p false 2 4) (_x1 : p false 0 1) (_x10 : p false 1 5) (_x26 : p true 0 5) (_x32 : ¬ p true 1 6) (_x15 : p false 2 6) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h2 : ¬ p false 3 5 := fun t => c856 h h0 _x10 t h1 _x13 _x15
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : ¬ p false 5 6 := fun t => c804 h _x10 h3 h1 _x13 _x15 t
  have h5 : ¬ p false 0 6 := fun t => c158 h t _x1 h3 h1 _x13 _x15
  have h6 : ¬ p false 0 3 := fun t => c180 h t _x1 h0 _x15 _x13 h1
  have h7 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h8 : ¬ p true 0 1 := fun t => c13794 h t _x19 _x25 _x13 _x1 _x10 _x26 _x32 _x15 _x27 _x37 _x29 _x28
  have h9 : ¬ p true 4 6 := fun t => c13799 h t h8 _x19 _x25 _x13 _x1 _x10 _x32 _x15 _x27 h1 _x29 _x28
  have h10 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h9)
  have h11 : ¬ p false 2 5 := fun t => c808 h _x10 h3 h1 h10 _x15 t
  have h12 : ¬ p false 0 2 := fun t => c160 h t _x1 h3 h1 h10 _x15
  have h13 : p true 2 5 := Classical.byContradiction (fun t => c14 h h11 t)
  have h14 : p false 0 4 := Classical.byContradiction (fun t => c1062 h h12 h6 t h5 h11 h2 _x19 h4)
  have h15 : ¬ p false 2 3 := fun t => c178 h h14 _x1 h0 _x15 t h1
  have h16 : ¬ p false 3 6 := fun t => c162 h h14 _x1 h3 t _x15 _x13
  have h17 : p true 2 3 := Classical.byContradiction (fun t => c12 h h15 t)
  have h18 : p true 3 6 := Classical.byContradiction (fun t => c18 h h16 t)
  exact c723 h _x27 _x25 h7 h13 h17 h18
theorem c13801 (_x25 : p true 0 4) (_x13 : p false 2 4) (_x1 : p false 0 1) (_x10 : p false 1 5) (_x26 : p true 0 5) (_x32 : ¬ p true 1 6) (_x15 : p false 2 6) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h2 : ¬ p false 5 6 := fun t => c804 h _x10 h0 h1 _x13 _x15 t
  have h3 : p true 5 6 := Classical.byContradiction (fun t => c21 h h2 t)
  have h4 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h5 : ¬ p false 0 3 := fun t => c180 h t _x1 h4 _x15 _x13 h1
  have h6 : p true 0 3 := Classical.byContradiction (fun t => c3 h h5 t)
  have h7 : p false 4 5 := Classical.byContradiction (fun t => c13800 h t _x25 _x13 _x1 _x10 _x26 _x32 _x15 _x27 _x37 _x29 _x28)
  have h8 : ¬ p false 3 6 := fun t => c818 h _x10 h0 t _x15 _x13 h7
  have h9 : ¬ p false 2 5 := fun t => c806 h h4 h0 h1 h7 t _x15
  have h10 : ¬ p false 2 3 := fun t => c860 h h4 _x10 h7 h1 t _x15
  have h11 : p true 3 6 := Classical.byContradiction (fun t => c18 h h8 t)
  have h12 : p true 2 5 := Classical.byContradiction (fun t => c14 h h9 t)
  have h13 : p true 2 3 := Classical.byContradiction (fun t => c12 h h10 t)
  have h14 : ¬ p true 1 5 := fun t => c371 h _x27 _x26 t _x28 h13 h11
  have h15 : ¬ p true 2 4 := fun t => c709 h _x26 _x25 t h13 h11 h3
  have h16 : ¬ p true 0 1 := fun t => c269 h h6 t _x28 h12 h3 h11
  have h17 : ¬ p true 4 6 := fun t => c677 h _x25 h6 h13 h12 h3 t
  have h18 : ¬ p true 4 5 := fun t => c723 h _x27 _x25 t h12 h13 h11
  exact c1292 h h16 _x29 h14 _x32 h15 _x37 h18 h17
theorem c13802 (_x13 : p false 2 4) (_x1 : p false 0 1) (_x10 : p false 1 5) (_x26 : p true 0 5) (_x32 : ¬ p true 1 6) (_x15 : p false 2 6) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : ¬ p false 0 3 := fun t => c180 h t _x1 h0 _x15 _x13 h1
  have h4 : ¬ p false 5 6 := fun t => c804 h _x10 h2 h1 _x13 _x15 t
  have h5 : ¬ p false 3 5 := fun t => c856 h h0 _x10 t h1 _x13 _x15
  have h6 : p true 0 3 := Classical.byContradiction (fun t => c3 h h3 t)
  have h7 : p true 5 6 := Classical.byContradiction (fun t => c21 h h4 t)
  have h8 : p true 3 5 := Classical.byContradiction (fun t => c17 h h5 t)
  have h9 : ¬ p true 0 4 := fun t => c13801 h t _x13 _x1 _x10 _x26 _x32 _x15 _x27 _x37 _x29 _x28
  have h10 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h9)
  have h11 : ¬ p false 0 2 := fun t => c218 h h10 t _x15 h0 h2 h1
  have h12 : ¬ p false 2 3 := fun t => c178 h h10 _x1 h0 _x15 t h1
  have h13 : ¬ p false 3 6 := fun t => c162 h h10 _x1 h2 t _x15 _x13
  have h14 : p true 0 2 := Classical.byContradiction (fun t => c2 h h11 t)
  have h15 : p true 2 3 := Classical.byContradiction (fun t => c12 h h12 t)
  have h16 : p true 3 6 := Classical.byContradiction (fun t => c18 h h13 t)
  have h17 : ¬ p true 0 1 := fun t => c265 h _x26 t _x28 h15 h16 h7
  have h18 : ¬ p true 1 5 := fun t => c355 h _x27 h6 h15 _x28 t h7
  have h19 : p true 2 4 := Classical.byContradiction (fun t => c13442 h t h15 h9 h18 h17 h16 _x26 _x32 h14 _x37 _x29)
  have h20 : ¬ p true 4 5 := fun t => c641 h h6 h14 h19 t h7 h16
  have h21 : ¬ p true 4 6 := fun t => c645 h h6 h14 h19 t h7 h8
  exact c1293 h h17 _x29 h18 _x32 h9 _x37 h20 h21
theorem c13803 (_x3 : p false 0 3) (_x22 : p true 0 1) (_x40 : p true 4 5) (_x34 : p true 2 4) (_x1 : p false 0 1) (_x10 : p false 1 5) (_x26 : p true 0 5) (_x15 : p false 2 6) (_x27 : p true 0 6) (_x16 : p false 3 4) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 5 6 := fun t => c383 h _x27 _x22 _x28 _x34 _x40 t
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h0)
  have h2 : ¬ p false 2 3 := fun t => c294 h _x3 _x1 _x10 h1 _x15 t
  have h3 : ¬ p false 4 6 := fun t => c536 h _x3 _x1 _x10 h1 t _x16
  have h4 : p true 2 3 := Classical.byContradiction (fun t => c12 h h2 t)
  have h5 : p true 4 6 := Classical.byContradiction (fun t => c20 h h3 t)
  have h6 : ¬ p true 3 6 := fun t => c739 h _x27 _x26 _x40 _x34 h4 t
  have h7 : ¬ p true 2 5 := fun t => c387 h _x27 _x22 _x28 t _x40 h5
  have h8 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h6)
  have h9 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h7)
  exact c288 h _x3 _x1 _x10 h9 _x15 h8
theorem c13804 (_x14 : p false 2 5) (_x2 : ¬ p false 0 2) (_x17 : p false 3 5) (_x3 : ¬ p false 0 3) (_x19 : ¬ p false 4 5) (_x13 : ¬ p false 2 4) (_x1 : p false 0 1) (_x10 : p false 1 5) (_x5 : ¬ p false 0 5) (_x11 : p false 1 6) (_x15 : p false 2 6) (_x16 : p false 3 4) (_x8 : p false 1 3) : False := by
  have h0 : ¬ p false 4 6 := fun t => c808 h _x10 _x8 _x16 t _x15 _x14
  have h1 : ¬ p false 1 4 := fun t => c838 h _x11 t _x16 _x17 _x14 _x15
  have h2 : ¬ p false 0 6 := fun t => c278 h t _x1 _x8 _x17 _x14 _x15
  exact c1014 h _x2 _x3 _x5 h2 h1 _x13 _x19 h0
theorem c13805 (_x22 : p true 0 1) (_x19 : ¬ p false 4 5) (_x5 : ¬ p false 0 5) (_x15 : p false 2 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h3 : ¬ p true 1 6 := fun t => c13712 h t _x15 _x37 _x29 _x7
  have h4 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h5 : p false 1 5 := Classical.byContradiction (fun t => c13772 h t _x5 _x15 _x37 _x29 _x7)
  have h6 : p false 0 1 := Classical.byContradiction (fun t => c13792 h t _x5 _x15 _x37 _x29 _x7)
  have h7 : ¬ p false 2 4 := fun t => c13802 h t h6 h5 h4 h3 _x15 h2 _x37 _x29 h1
  have h8 : p true 2 4 := Classical.byContradiction (fun t => c13 h h7 t)
  have h9 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h3)
  have h10 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h11 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h12 : ¬ p true 5 6 := fun t => c383 h h2 _x22 h1 h8 h0 t
  have h13 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h12)
  have h14 : ¬ p false 0 3 := fun t => c13803 h t _x22 h0 h8 h6 h5 h4 _x15 h2 h10 h1
  have h15 : p true 0 3 := Classical.byContradiction (fun t => c3 h h14 t)
  have h16 : ¬ p true 3 5 := fun t => c29 h h15 _x22 h1 h8 h0 t
  have h17 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h16)
  have h18 : ¬ p false 0 4 := fun t => c546 h t h6 h9 h13 h17 h10
  have h19 : ¬ p false 0 2 := fun t => c280 h t h6 h11 h17 h13 _x15
  have h20 : ¬ p false 2 5 := fun t => c13804 h t h19 h17 h14 _x19 h7 h6 h5 _x5 h9 _x15 h10 h11
  have h21 : p true 2 5 := Classical.byContradiction (fun t => c14 h h20 t)
  have h22 : ¬ p true 4 6 := fun t => c387 h h2 _x22 h1 h21 h0 t
  have h23 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h22)
  have h24 : p true 2 3 := Classical.byContradiction (fun t => c13784 h t h16 h22 h12 h0 h5 h4 h3 _x15 h2 _x37 _x29 h1)
  have h25 : ¬ p false 0 6 := fun t => c526 h t h6 h5 h17 h10 h23
  have h26 : ¬ p false 2 3 := fun t => c12265 h t h24 h15 h9 h13 h10 h4 _x15 h5 h1
  exact c916 h h14 h18 _x5 h25 _x7 h26 h7 h20
theorem c13806 (_x14 : p false 2 5) (_x42 : p true 5 6) (_x31 : ¬ p true 1 5) (_x41 : p true 4 6) (_x3 : p false 0 3) (_x22 : ¬ p true 0 1) (_x40 : p true 4 5) (_x25 : p true 0 4) (_x34 : p true 2 4) (_x1 : p false 0 1) (_x10 : p false 1 5) (_x26 : p true 0 5) (_x32 : ¬ p true 1 6) (_x15 : p false 2 6) (_x27 : p true 0 6) : False := by
  have h0 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h1 : ¬ p false 3 6 := fun t => c288 h _x3 _x1 _x10 _x14 _x15 t
  have h2 : ¬ p false 3 5 := fun t => c300 h _x3 _x1 h0 _x15 _x14 t
  have h3 : p true 3 6 := Classical.byContradiction (fun t => c18 h h1 t)
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h h2 t)
  have h5 : ¬ p true 2 6 := fun t => c713 h _x26 _x25 _x34 t h3 h4
  have h6 : ¬ p true 2 5 := fun t => c711 h _x27 _x25 _x34 t h4 h3
  have h7 : ¬ p true 1 4 := fun t => c2371 h t _x27 h4 h3 _x40 _x41 _x42
  have h8 : ¬ p true 0 2 := fun t => c639 h _x27 t _x34 _x40 h4 h3
  exact c6694 h h6 h5 _x32 _x31 _x41 h7 _x26 _x22 h8 h4 _x27
theorem c13807 (_x38 : p true 3 5) (_x33 : ¬ p true 2 3) (_x23 : p true 0 2) (_x30 : ¬ p true 1 4) (_x35 : p true 2 5) (_x31 : ¬ p true 1 5) (_x41 : p true 4 6) (_x22 : ¬ p true 0 1) (_x40 : p true 4 5) (_x34 : p true 2 4) (_x32 : ¬ p true 1 6) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) : False := by
  have h0 : ¬ p true 3 6 := fun t => c639 h _x27 _x23 _x34 _x40 _x38 t
  have h1 : ¬ p true 0 3 := fun t => c691 h _x27 t _x38 _x35 _x34 _x41
  exact c1245 h _x22 _x30 _x31 _x32 h1 _x33 _x37 h0
theorem c13808 (_x33 : ¬ p true 2 3) (_x23 : p true 0 2) (_x30 : ¬ p true 1 4) (_x35 : p true 2 5) (_x42 : p true 5 6) (_x31 : ¬ p true 1 5) (_x41 : p true 4 6) (_x22 : ¬ p true 0 1) (_x40 : p true 4 5) (_x25 : p true 0 4) (_x34 : p true 2 4) (_x32 : ¬ p true 1 6) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) : False := by
  have h0 : ¬ p true 3 5 := fun t => c13807 h t _x33 _x23 _x30 _x35 _x31 _x41 _x22 _x40 _x34 _x32 _x27 _x37
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c1246 h _x22 _x30 _x31 _x32 t _x33 _x37 h0)
  have h2 : p true 3 6 := Classical.byContradiction (fun t => c12616 h t h0 _x30 _x32 _x22 _x31 _x42 _x35 _x37 _x25 _x41)
  exact c641 h h1 _x23 _x34 _x40 _x42 h2
theorem c13809 (_x42 : p true 5 6) (_x41 : p true 4 6) (_x3 : p false 0 3) (_x22 : ¬ p true 0 1) (_x40 : p true 4 5) (_x25 : p true 0 4) (_x34 : p true 2 4) (_x1 : p false 0 1) (_x10 : p false 1 5) (_x26 : p true 0 5) (_x32 : ¬ p true 1 6) (_x15 : p false 2 6) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 1 5 := fun t => c491 h _x27 _x26 t _x28 _x34 _x41
  have h1 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h3 : ¬ p false 2 5 := fun t => c13806 h t _x42 h0 _x41 _x3 _x22 _x40 _x25 _x34 _x1 _x10 _x26 _x32 _x15 _x27
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c14 h h3 t)
  have h5 : ¬ p true 1 4 := fun t => c467 h _x27 _x25 t _x28 h4 _x42
  have h6 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h5)
  have h7 : ¬ p false 0 2 := fun t => c220 h _x3 t _x15 h1 h6 h2
  have h8 : p true 0 2 := Classical.byContradiction (fun t => c2 h h7 t)
  have h9 : p true 2 3 := Classical.byContradiction (fun t => c13808 h t h8 h5 h4 _x42 h0 _x41 _x22 _x40 _x25 _x34 _x32 _x27 _x37)
  exact c12637 h _x42 _x32 _x26 _x34 h4 _x37 h9 _x25 h8 _x41 _x28
theorem c13810 (_x41 : p true 4 6) (_x3 : p false 0 3) (_x22 : ¬ p true 0 1) (_x40 : p true 4 5) (_x25 : p true 0 4) (_x34 : p true 2 4) (_x1 : p false 0 1) (_x10 : p false 1 5) (_x26 : p true 0 5) (_x32 : ¬ p true 1 6) (_x15 : p false 2 6) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 1 5 := fun t => c491 h _x27 _x26 t _x28 _x34 _x41
  have h1 : ¬ p true 5 6 := fun t => c13809 h t _x41 _x3 _x22 _x40 _x25 _x34 _x1 _x10 _x26 _x32 _x15 _x27 _x37 _x28
  have h2 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h1)
  have h3 : ¬ p false 2 3 := fun t => c294 h _x3 _x1 _x10 h2 _x15 t
  have h4 : p true 2 3 := Classical.byContradiction (fun t => c12 h h3 t)
  have h5 : ¬ p true 3 6 := fun t => c739 h _x27 _x26 _x40 _x34 h4 t
  have h6 : ¬ p true 3 5 := fun t => c735 h _x27 _x26 t h4 _x34 _x41
  have h7 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h5)
  have h8 : ¬ p false 2 5 := fun t => c288 h _x3 _x1 _x10 t _x15 h7
  have h9 : p true 2 5 := Classical.byContradiction (fun t => c14 h h8 t)
  have h10 : ¬ p true 0 3 := fun t => c675 h _x27 t h4 h9 _x40 _x41
  have h11 : ¬ p true 1 4 := fun t => c495 h _x27 _x26 h9 _x28 t _x41
  exact c1243 h _x22 h11 h0 _x32 h10 _x37 h6 h5
theorem c13811 (_x3 : p false 0 3) (_x22 : ¬ p true 0 1) (_x40 : p true 4 5) (_x25 : p true 0 4) (_x34 : p true 2 4) (_x1 : p false 0 1) (_x10 : p false 1 5) (_x26 : p true 0 5) (_x32 : ¬ p true 1 6) (_x15 : p false 2 6) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x8 : p false 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h1 : ¬ p true 4 6 := fun t => c13810 h t _x3 _x22 _x40 _x25 _x34 _x1 _x10 _x26 _x32 _x15 _x27 _x37 _x28
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h1)
  have h3 : ¬ p false 2 5 := fun t => c808 h _x10 _x8 h0 h2 _x15 t
  have h4 : ¬ p false 5 6 := fun t => c536 h _x3 _x1 _x10 t h2 h0
  have h5 : p true 2 5 := Classical.byContradiction (fun t => c14 h h3 t)
  have h6 : p true 5 6 := Classical.byContradiction (fun t => c21 h h4 t)
  have h7 : ¬ p true 1 4 := fun t => c467 h _x27 _x25 t _x28 h5 h6
  have h8 : ¬ p true 1 5 := fun t => c475 h _x27 _x25 _x34 _x28 t h6
  have h9 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h7)
  have h10 : ¬ p false 2 3 := fun t => c174 h _x3 _x1 h9 h2 _x15 t
  have h11 : p true 2 3 := Classical.byContradiction (fun t => c12 h h10 t)
  have h12 : ¬ p true 3 5 := fun t => c707 h _x27 _x25 _x34 h11 t h6
  have h13 : ¬ p true 0 3 := fun t => c671 h _x27 t h11 _x34 _x40 h6
  have h14 : ¬ p true 3 6 := fun t => c709 h _x26 _x25 _x34 h11 t h6
  exact c1243 h _x22 h7 h8 _x32 h13 _x37 h12 h14
theorem c13812 (_x38 : p true 3 5) (_x33 : ¬ p true 2 3) (_x42 : p true 5 6) (_x31 : ¬ p true 1 5) (_x41 : p true 4 6) (_x24 : p true 0 3) (_x22 : ¬ p true 0 1) (_x25 : p true 0 4) (_x34 : p true 2 4) (_x32 : ¬ p true 1 6) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) : False := by
  have h0 : ¬ p true 2 5 := fun t => c691 h _x27 _x24 _x38 t _x34 _x41
  have h1 : ¬ p true 0 2 := fun t => c645 h _x24 t _x34 _x41 _x42 _x38
  have h2 : ¬ p true 2 6 := fun t => c697 h _x25 _x24 _x38 _x42 t _x34
  exact c1199 h _x22 _x29 _x31 _x32 h1 _x33 h0 h2
end A5.SevenCert
