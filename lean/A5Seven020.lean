import A5Seven019
namespace A5.SevenCert
variable {p : Coloring} (h : Bad p)
include h
theorem c4534 (_x34 : p true 2 4) (_x37 : p true 3 4) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c5 h h0 t)
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c4458 h t _x34 _x37 _x4 _x3 _x2 _x1)
  have h3 : p true 5 6 := Classical.byContradiction (fun t => c4484 h t _x34 _x37 _x4 _x3 _x2 _x1)
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c4511 h t _x34 _x37 _x4 _x3 _x2 _x1)
  have h5 : ¬ p false 1 2 := fun t => c4525 h t _x34 _x37 _x4 _x3 _x2 _x1
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h h5 t)
  have h7 : ¬ p true 4 6 := fun t => c4532 h t _x34 _x37 _x4 _x3 _x2 _x1
  have h8 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h7)
  have h9 : ¬ p false 2 6 := fun t => c692 h _x4 _x3 h4 h2 t h8
  have h10 : ¬ p false 3 6 := fun t => c648 h _x4 _x2 h2 h4 t h8
  have h11 : p true 2 6 := Classical.byContradiction (fun t => c15 h h9 t)
  have h12 : p true 3 6 := Classical.byContradiction (fun t => c18 h h10 t)
  have h13 : ¬ p true 0 3 := fun t => c685 h h1 t _x37 _x34 h11 h3
  have h14 : ¬ p true 0 2 := fun t => c637 h h1 t _x34 _x37 h12 h3
  have h15 : ¬ p true 1 5 := fun t => c757 h t h6 _x34 _x37 h12 h3
  have h16 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h15)
  have h17 : ¬ p false 1 6 := fun t => c452 h _x4 _x2 h2 h16 t h8
  have h18 : p true 1 6 := Classical.byContradiction (fun t => c11 h h17 t)
  have h19 : ¬ p true 3 5 := fun t => c755 h h18 h6 _x34 _x37 t h3
  have h20 : ¬ p true 0 4 := fun t => c477 h h1 t _x34 h6 h18 h3
  have h21 : ¬ p false 1 3 := fun t => c4533 h t _x34 _x37 _x4 _x3 _x2 _x1
  have h22 : p true 1 3 := Classical.byContradiction (fun t => c8 h h21 t)
  have h23 : ¬ p true 2 5 := fun t => c803 h h18 h22 _x37 _x34 t h3
  have h24 : ¬ p true 4 5 := fun t => c789 h h22 h6 h11 h3 t _x37
  have h25 : p true 0 6 := Classical.byContradiction (fun t => c1091 h h14 h13 h20 t h15 h23 h19 h24)
  have h26 : p true 0 1 := Classical.byContradiction (fun t => c1111 h t h14 h13 h20 h15 h23 h19 h24)
  exact c147 h h25 h26 h6 _x34 _x37 h12
theorem c4535 (_x11 : p false 1 6) (_x7 : p false 1 2) (_x39 : p true 3 6) (_x14 : ¬ p false 2 5) (_x21 : p false 5 6) (_x17 : ¬ p false 3 5) (_x41 : p true 4 6) (_x8 : p false 1 3) (_x13 : p false 2 4) (_x37 : p true 3 4) (_x5 : ¬ p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h3 : ¬ p false 4 5 := fun t => c440 h _x4 _x2 _x7 _x11 _x21 t
  have h4 : ¬ p false 2 6 := fun t => c232 h _x4 _x3 _x8 _x11 t _x13
  have h5 : ¬ p false 3 6 := fun t => c246 h _x4 _x3 t _x11 _x7 _x13
  have h6 : ¬ p false 4 6 := fun t => c216 h _x3 _x2 _x13 t _x11 _x8
  have h7 : p true 4 5 := Classical.byContradiction (fun t => c19 h h3 t)
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c1868 h _x5 _x14 _x17 h3 t h4 h5 h6)
  have h9 : p true 2 6 := Classical.byContradiction (fun t => c15 h h4 t)
  have h10 : ¬ p true 0 2 := fun t => c659 h h2 t h9 _x39 _x37 h7
  have h11 : ¬ p false 2 3 := fun t => c256 h h8 _x4 _x13 t _x8 _x11
  have h12 : ¬ p false 1 5 := fun t => c474 h h8 _x4 _x13 _x7 t _x21
  have h13 : ¬ p true 0 3 := fun t => c689 h h2 t _x37 _x41 h9 h0
  have h14 : ¬ p true 0 4 := fun t => c721 h h2 t _x37 _x39 h9 h0
  have h15 : p true 2 3 := Classical.byContradiction (fun t => c12 h h11 t)
  have h16 : p true 1 5 := Classical.byContradiction (fun t => c10 h h12 t)
  have h17 : p true 1 3 := Classical.byContradiction (fun t => c2942 h t h2 h15 h14 h13 h10 h9 _x41 h7 _x39 h1 _x37 h0)
  exact c799 h h16 h17 h15 h9 _x41 h7
theorem c4536 (_x10 : p false 1 5) (_x11 : ¬ p false 1 6) (_x7 : p false 1 2) (_x21 : p false 5 6) (_x17 : ¬ p false 3 5) (_x8 : p false 1 3) (_x13 : p false 2 4) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h1 : ¬ p false 3 6 := fun t => c316 h _x3 _x2 _x7 _x10 _x21 t
  have h2 : ¬ p false 4 6 := fun t => c436 h _x4 _x2 _x7 _x10 _x21 t
  have h3 : ¬ p false 2 6 := fun t => c414 h _x4 _x1 _x10 _x21 t _x13
  have h4 : ¬ p false 4 5 := fun t => c96 h _x3 _x2 _x13 t _x10 _x8
  exact c1957 h _x17 h4 h0 h1 _x11 h3 h2 _x4 _x3 _x8 _x13
theorem c4537 (_x9 : p false 1 4) (_x12 : p false 2 3) (_x32 : p true 1 6) (_x7 : p false 1 2) (_x38 : p true 3 5) (_x41 : p true 4 6) (_x8 : p false 1 3) (_x13 : p false 2 4) (_x37 : p true 3 4) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x1 : p false 0 1) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c1972 h _x1 t _x13 _x4 _x3 _x12 _x9 _x8 _x7)
  exact c1959 h h0 _x4 _x3 _x12 _x9 _x8 _x7 _x32 _x13 _x37 _x38 _x41
theorem c4538 (_x7 : p false 1 2) (_x39 : p true 3 6) (_x14 : ¬ p false 2 5) (_x21 : p false 5 6) (_x17 : ¬ p false 3 5) (_x41 : p true 4 6) (_x8 : p false 1 3) (_x37 : p true 3 4) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : ¬ p true 2 4 := fun t => c4534 h t _x37 _x4 _x3 _x2 _x1
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h2)
  have h4 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h5 : p true 0 5 := Classical.byContradiction (fun t => c5 h h4 t)
  have h6 : ¬ p false 1 6 := fun t => c4535 h t _x7 _x39 _x14 _x21 _x17 _x41 _x8 h3 _x37 h4 _x4 _x3 _x2
  have h7 : p true 1 6 := Classical.byContradiction (fun t => c11 h h6 t)
  have h8 : ¬ p true 0 1 := fun t => c543 h h5 t h7 _x41 _x37 h1
  have h9 : ¬ p true 1 2 := fun t => c767 h h7 t h0 h1 _x37 _x41
  have h10 : ¬ p false 1 5 := fun t => c4536 h t h6 _x7 _x21 _x17 _x8 h3 _x4 _x3 _x2 _x1
  have h11 : p true 1 5 := Classical.byContradiction (fun t => c10 h h10 t)
  have h12 : ¬ p true 0 4 := fun t => c601 h h5 t _x37 _x39 h7 h11
  have h13 : ¬ p true 0 3 := fun t => c569 h h5 t _x37 _x41 h7 h11
  have h14 : ¬ p true 2 3 := fun t => c851 h h7 h11 h0 t _x37 _x41
  have h15 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h14)
  have h16 : ¬ p false 1 4 := fun t => c4537 h t h15 h7 _x7 h1 _x41 _x8 h3 _x37 _x4 _x3 _x1
  have h17 : p true 1 4 := Classical.byContradiction (fun t => c9 h h16 t)
  have h18 : ¬ p true 2 6 := fun t => c839 h h7 h17 _x37 h1 h0 t
  have h19 : ¬ p true 0 6 := fun t => c617 h t h5 h1 _x37 h17 h7
  exact c955 h h8 h13 h12 h19 h9 h14 h2 h18
theorem c4539 (_x39 : p true 3 6) (_x14 : ¬ p false 2 5) (_x21 : p false 5 6) (_x17 : ¬ p false 3 5) (_x41 : p true 4 6) (_x8 : p false 1 3) (_x37 : p true 3 4) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : ¬ p true 2 4 := fun t => c4534 h t _x37 _x4 _x3 _x2 _x1
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h2)
  have h4 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h5 : ¬ p false 1 2 := fun t => c4538 h t _x39 _x14 _x21 _x17 _x41 _x8 _x37 _x4 _x3 _x2 _x1
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h h5 t)
  have h7 : ¬ p true 1 6 := fun t => c767 h t h6 h0 h1 _x37 _x41
  have h8 : ¬ p true 1 4 := fun t => c769 h t h6 h0 h1 _x39 _x41
  have h9 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h7)
  have h10 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h8)
  have h11 : ¬ p false 4 5 := fun t => c428 h _x2 _x1 h9 _x21 t h3
  have h12 : ¬ p false 2 6 := fun t => c232 h _x4 _x3 _x8 h9 t h3
  have h13 : ¬ p false 4 6 := fun t => c216 h _x3 _x2 h3 t h9 _x8
  have h14 : ¬ p false 3 6 := fun t => c212 h _x3 _x2 h3 h10 h9 t
  have h15 : p true 4 5 := Classical.byContradiction (fun t => c19 h h11 t)
  have h16 : p false 0 6 := Classical.byContradiction (fun t => c1868 h h4 _x14 _x17 h11 t h12 h14 h13)
  have h17 : p true 2 6 := Classical.byContradiction (fun t => c15 h h12 t)
  have h18 : ¬ p true 1 5 := fun t => c779 h t h6 h17 _x39 _x37 h15
  have h19 : ¬ p false 1 5 := fun t => c442 h h16 _x2 h3 h10 t _x21
  exact c10 h h19 h18
theorem c4540 (_x7 : p false 1 2) (_x15 : ¬ p false 2 6) (_x19 : ¬ p false 4 5) (_x20 : ¬ p false 4 6) (_x18 : p false 3 6) (_x14 : ¬ p false 2 5) (_x17 : ¬ p false 3 5) (_x8 : p false 1 3) (_x13 : p false 2 4) (_x5 : ¬ p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) : False := by
  have h0 : ¬ p false 1 6 := fun t => c246 h _x4 _x3 _x18 t _x7 _x13
  have h1 : ¬ p false 0 6 := fun t => c254 h t _x4 _x13 _x7 _x8 _x18
  exact c1870 h _x5 _x14 _x17 _x19 h1 h0 _x15 _x20
theorem c4541 (_x14 : ¬ p false 2 5) (_x42 : ¬ p true 5 6) (_x17 : ¬ p false 3 5) (_x41 : p true 4 6) (_x8 : p false 1 3) (_x37 : p true 3 4) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : ¬ p true 2 4 := fun t => c4534 h t _x37 _x4 _x3 _x2 _x1
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h2)
  have h4 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h5 : p true 0 5 := Classical.byContradiction (fun t => c5 h h4 t)
  have h6 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h7 : ¬ p true 3 6 := fun t => c4539 h t _x14 h0 _x17 _x41 _x8 _x37 _x4 _x3 _x2 _x1
  have h8 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h7)
  have h9 : ¬ p false 4 6 := fun t => c164 h _x2 _x1 _x8 h8 t h3
  have h10 : ¬ p false 4 5 := fun t => c640 h _x3 _x2 h3 t h0 h8
  have h11 : ¬ p false 2 6 := fun t => c162 h _x4 _x1 _x8 h8 t h3
  have h12 : p true 4 5 := Classical.byContradiction (fun t => c19 h h10 t)
  have h13 : p true 2 6 := Classical.byContradiction (fun t => c15 h h11 t)
  have h14 : ¬ p true 0 3 := fun t => c689 h h5 t _x37 _x41 h13 h6
  have h15 : ¬ p true 0 2 := fun t => c663 h h5 t h13 _x41 _x37 h1
  have h16 : ¬ p false 1 2 := fun t => c4540 h t h11 h10 h9 h8 _x14 _x17 _x8 h3 h4 _x4 _x3
  have h17 : p true 1 2 := Classical.byContradiction (fun t => c7 h h16 t)
  have h18 : ¬ p true 1 6 := fun t => c767 h t h17 h6 h1 _x37 _x41
  have h19 : ¬ p true 0 1 := fun t => c391 h h5 t h17 h13 _x41 h12
  have h20 : ¬ p true 1 5 := fun t => c783 h t h17 h13 _x41 _x37 h1
  have h21 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h18)
  have h22 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h20)
  have h23 : ¬ p false 1 4 := fun t => c212 h _x3 _x2 h3 t h21 h8
  exact c4366 h h22 h15 h14 h23 h7 h19 h18 h16 _x42 h1 h9 _x14 _x4 _x3 _x2 _x1
theorem c4542 (_x7 : p false 1 2) (_x18 : ¬ p false 3 6) (_x14 : p false 2 5) (_x21 : p false 5 6) (_x17 : ¬ p false 3 5) (_x8 : p false 1 3) (_x13 : p false 2 4) (_x5 : ¬ p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 1 5 := fun t => c112 h _x4 _x3 _x8 t _x14 _x13
  have h1 : ¬ p false 4 5 := fun t => c108 h _x4 _x3 _x8 _x7 _x14 t
  have h2 : ¬ p false 4 6 := fun t => c388 h _x4 _x1 _x7 _x14 _x21 t
  have h3 : ¬ p false 0 6 := fun t => c346 h t _x3 _x8 _x7 _x14 _x21
  exact c1964 h _x18 h2 h0 _x17 h1 _x5 h3 _x4 _x3 _x8 _x13
theorem c4543 (_x42 : ¬ p true 5 6) (_x17 : ¬ p false 3 5) (_x41 : p true 4 6) (_x8 : p false 1 3) (_x37 : p true 3 4) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : ¬ p true 2 4 := fun t => c4534 h t _x37 _x4 _x3 _x2 _x1
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h1)
  have h3 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h4 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h5 : p false 2 5 := Classical.byContradiction (fun t => c4541 h t _x42 _x17 _x41 _x8 _x37 _x4 _x3 _x2 _x1)
  have h6 : ¬ p false 1 5 := fun t => c112 h _x4 _x3 _x8 t h5 h2
  have h7 : ¬ p false 3 6 := fun t => c284 h _x2 _x1 _x8 t h4 h5
  have h8 : ¬ p false 1 6 := fun t => c336 h _x3 _x2 h5 h4 t _x8
  have h9 : p true 1 6 := Classical.byContradiction (fun t => c11 h h8 t)
  have h10 : ¬ p false 1 2 := fun t => c4542 h t h7 h5 h4 _x17 _x8 h2 h3 _x4 _x3 _x1
  have h11 : p true 1 2 := Classical.byContradiction (fun t => c7 h h10 t)
  have h12 : ¬ p false 4 6 := fun t => c3853 h _x8 t h4 h5 h10 _x4 _x3 _x2 _x1
  have h13 : ¬ p false 4 5 := fun t => c4030 h _x8 t h8 h7 h5 h10 h2 _x4 _x3 _x2 _x1
  have h14 : ¬ p true 2 5 := fun t => c767 h h9 h11 t h0 _x37 _x41
  have h15 : p false 0 6 := Classical.byContradiction (fun t => c1964 h h7 h12 h6 _x17 h13 h3 t _x4 _x3 _x8 h2)
  exact c3860 h _x42 h14 h10 h15 _x4 _x3 _x2 _x1
theorem c4544 (_x11 : p false 1 6) (_x7 : p false 1 2) (_x14 : ¬ p false 2 5) (_x42 : p true 5 6) (_x17 : ¬ p false 3 5) (_x41 : p true 4 6) (_x8 : p false 1 3) (_x13 : p false 2 4) (_x37 : p true 3 4) (_x5 : ¬ p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h3 : ¬ p false 2 6 := fun t => c232 h _x4 _x3 _x8 _x11 t _x13
  have h4 : ¬ p false 3 6 := fun t => c246 h _x4 _x3 t _x11 _x7 _x13
  have h5 : ¬ p false 4 6 := fun t => c216 h _x3 _x2 _x13 t _x11 _x8
  have h6 : p true 2 6 := Classical.byContradiction (fun t => c15 h h3 t)
  have h7 : p true 3 6 := Classical.byContradiction (fun t => c18 h h4 t)
  have h8 : ¬ p true 0 3 := fun t => c689 h h2 t _x37 _x41 h6 h0
  have h9 : ¬ p true 0 2 := fun t => c663 h h2 t h6 _x41 _x37 h1
  have h10 : ¬ p true 4 5 := fun t => c3184 h h1 _x42 _x41 h7 h6 t _x37
  have h11 : ¬ p true 0 4 := fun t => c721 h h2 t _x37 h7 h6 h0
  have h12 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h10)
  have h13 : ¬ p false 1 5 := fun t => c96 h _x3 _x2 _x13 h12 t _x8
  have h14 : p true 1 5 := Classical.byContradiction (fun t => c10 h h13 t)
  have h15 : p false 0 6 := Classical.byContradiction (fun t => c1883 h _x5 h13 _x14 _x17 t h3 h4 h5)
  have h16 : ¬ p true 1 2 := fun t => c783 h h14 t h6 _x41 _x37 h1
  have h17 : ¬ p true 1 4 := fun t => c841 h h14 t _x37 h7 h6 h0
  have h18 : ¬ p true 1 3 := fun t => c809 h h14 t _x37 _x41 h6 h0
  have h19 : ¬ p false 2 3 := fun t => c256 h h15 _x4 _x13 t _x8 _x11
  have h20 : p true 2 3 := Classical.byContradiction (fun t => c12 h h19 t)
  have h21 : ¬ p true 1 6 := fun t => c851 h t h14 h0 h20 _x37 _x41
  exact c1985 h h9 h17 h18 h16 h11 h8 h20 h21 h0 _x37 _x41
theorem c4545 (_x39 : p true 3 6) (_x32 : p true 1 6) (_x7 : p false 1 2) (_x35 : p true 2 5) (_x17 : ¬ p false 3 5) (_x41 : p true 4 6) (_x8 : p false 1 3) (_x37 : p true 3 4) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : ¬ p true 1 2 := fun t => c767 h _x32 t _x35 h0 _x37 _x41
  have h2 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h3 : p true 0 5 := Classical.byContradiction (fun t => c5 h h2 t)
  have h4 : ¬ p true 0 1 := fun t => c543 h h3 t _x32 _x41 _x37 h0
  have h5 : p true 5 6 := Classical.byContradiction (fun t => c4543 h t _x17 _x41 _x8 _x37 _x4 _x3 _x2 _x1)
  have h6 : ¬ p true 2 4 := fun t => c4534 h t _x37 _x4 _x3 _x2 _x1
  have h7 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h6)
  have h8 : ¬ p true 4 5 := fun t => c2317 h h3 _x37 h0 _x39 t _x41 h5
  have h9 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h8)
  have h10 : ¬ p false 1 5 := fun t => c96 h _x3 _x2 h7 h9 t _x8
  have h11 : p true 1 5 := Classical.byContradiction (fun t => c10 h h10 t)
  have h12 : ¬ p true 0 4 := fun t => c601 h h3 t _x37 _x39 _x32 h11
  have h13 : ¬ p true 0 3 := fun t => c569 h h3 t _x37 _x41 _x32 h11
  have h14 : ¬ p true 2 3 := fun t => c851 h _x32 h11 _x35 t _x37 _x41
  have h15 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h14)
  have h16 : ¬ p false 1 4 := fun t => c4537 h t h15 _x32 _x7 h0 _x41 _x8 h7 _x37 _x4 _x3 _x1
  have h17 : p true 1 4 := Classical.byContradiction (fun t => c9 h h16 t)
  have h18 : ¬ p true 2 6 := fun t => c839 h _x32 h17 _x37 h0 _x35 t
  have h19 : ¬ p true 0 6 := fun t => c617 h t h3 h0 _x37 h17 _x32
  exact c955 h h4 h13 h12 h19 h1 h14 h6 h18
theorem c4546 (_x7 : p false 1 2) (_x14 : ¬ p false 2 5) (_x17 : ¬ p false 3 5) (_x41 : p true 4 6) (_x8 : p false 1 3) (_x37 : p true 3 4) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : p true 5 6 := Classical.byContradiction (fun t => c4543 h t _x17 _x41 _x8 _x37 _x4 _x3 _x2 _x1)
  have h2 : ¬ p true 2 4 := fun t => c4534 h t _x37 _x4 _x3 _x2 _x1
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h2)
  have h4 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h5 : ¬ p false 1 6 := fun t => c4544 h t _x7 _x14 h1 _x17 _x41 _x8 h3 _x37 h4 _x4 _x3 _x2
  have h6 : p true 1 6 := Classical.byContradiction (fun t => c11 h h5 t)
  have h7 : ¬ p true 3 6 := fun t => c4545 h t h6 _x7 h0 _x17 _x41 _x8 _x37 _x4 _x3 _x2 _x1
  have h8 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h7)
  have h9 : ¬ p false 4 6 := fun t => c164 h _x2 _x1 _x8 h8 t h3
  have h10 : ¬ p false 2 6 := fun t => c162 h _x4 _x1 _x8 h8 t h3
  have h11 : ¬ p false 0 6 := fun t => c254 h t _x4 h3 _x7 _x8 h8
  have h12 : p false 4 5 := Classical.byContradiction (fun t => c4540 h _x7 h10 t h9 h8 _x14 _x17 _x8 h3 h4 _x4 _x3)
  have h13 : p false 1 5 := Classical.byContradiction (fun t => c1885 h h4 t _x14 _x17 h11 h5 h10 h9)
  exact c96 h _x3 _x2 h3 h12 h13 _x8
theorem c4547 (_x14 : ¬ p false 2 5) (_x17 : ¬ p false 3 5) (_x41 : p true 4 6) (_x8 : p false 1 3) (_x37 : p true 3 4) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 5 6 := Classical.byContradiction (fun t => c4543 h t _x17 _x41 _x8 _x37 _x4 _x3 _x2 _x1)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : ¬ p true 2 4 := fun t => c4534 h t _x37 _x4 _x3 _x2 _x1
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h2)
  have h4 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h5 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h6 : ¬ p false 1 2 := fun t => c4546 h t _x14 _x17 _x41 _x8 _x37 _x4 _x3 _x2 _x1
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c7 h h6 t)
  have h8 : ¬ p true 1 6 := fun t => c767 h t h7 h5 h1 _x37 _x41
  have h9 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h8)
  have h10 : ¬ p false 2 6 := fun t => c232 h _x4 _x3 _x8 h9 t h3
  have h11 : ¬ p false 4 6 := fun t => c216 h _x3 _x2 h3 t h9 _x8
  have h12 : p true 2 6 := Classical.byContradiction (fun t => c15 h h10 t)
  have h13 : ¬ p true 1 5 := fun t => c783 h t h7 h12 _x41 _x37 h1
  have h14 : ¬ p false 0 6 := fun t => c3495 h h9 _x8 h0 h1 h3 h12 h7 t _x4 _x3 _x2
  have h15 : ¬ p true 1 4 := fun t => c787 h t h7 h12 h0 h1 _x37
  have h16 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h13)
  have h17 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h15)
  have h18 : ¬ p false 4 5 := fun t => c96 h _x3 _x2 h3 t h16 _x8
  have h19 : ¬ p false 3 6 := fun t => c212 h _x3 _x2 h3 h17 h9 t
  exact c1868 h h4 _x14 _x17 h18 h14 h10 h19 h11
theorem c4548 (_x7 : p false 1 2) (_x17 : ¬ p false 3 5) (_x41 : p true 4 6) (_x8 : p false 1 3) (_x37 : p true 3 4) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p true 2 4 := fun t => c4534 h t _x37 _x4 _x3 _x2 _x1
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h0)
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c4547 h t _x17 _x41 _x8 _x37 _x4 _x3 _x2 _x1)
  have h3 : ¬ p false 1 5 := fun t => c112 h _x4 _x3 _x8 t h2 h1
  have h4 : p true 5 6 := Classical.byContradiction (fun t => c4543 h t _x17 _x41 _x8 _x37 _x4 _x3 _x2 _x1)
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h6 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h7 : p true 0 5 := Classical.byContradiction (fun t => c5 h h6 t)
  have h8 : ¬ p false 4 5 := fun t => c108 h _x4 _x3 _x8 _x7 h2 t
  have h9 : p true 4 5 := Classical.byContradiction (fun t => c19 h h8 t)
  have h10 : ¬ p true 3 6 := fun t => c2317 h h7 _x37 h5 t h9 _x41 h4
  have h11 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h10)
  have h12 : ¬ p false 2 6 := fun t => c162 h _x4 _x1 _x8 h11 t h1
  have h13 : ¬ p false 1 6 := fun t => c246 h _x4 _x3 h11 t _x7 h1
  exact c2337 h h12 h13 _x2 _x7 h8 _x17 _x4 h3 h6 h1 _x3 _x8
theorem c4549 (_x17 : ¬ p false 3 5) (_x41 : p true 4 6) (_x8 : p false 1 3) (_x37 : p true 3 4) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p true 2 4 := fun t => c4534 h t _x37 _x4 _x3 _x2 _x1
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h0)
  have h2 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h3 : p true 0 5 := Classical.byContradiction (fun t => c5 h h2 t)
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h5 : p true 5 6 := Classical.byContradiction (fun t => c4543 h t _x17 _x41 _x8 _x37 _x4 _x3 _x2 _x1)
  have h6 : p false 2 5 := Classical.byContradiction (fun t => c4547 h t _x17 _x41 _x8 _x37 _x4 _x3 _x2 _x1)
  have h7 : ¬ p false 1 5 := fun t => c112 h _x4 _x3 _x8 t h6 h1
  have h8 : p true 1 5 := Classical.byContradiction (fun t => c10 h h7 t)
  have h9 : ¬ p false 1 2 := fun t => c4548 h t _x17 _x41 _x8 _x37 _x4 _x3 _x2 _x1
  have h10 : p true 1 2 := Classical.byContradiction (fun t => c7 h h9 t)
  have h11 : ¬ p true 2 6 := fun t => c783 h h8 h10 t _x41 _x37 h4
  have h12 : ¬ p true 2 3 := fun t => c745 h h8 h10 t _x37 _x41 h5
  have h13 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h11)
  have h14 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h12)
  have h15 : ¬ p false 3 6 := fun t => c162 h _x4 _x1 _x8 t h13 h1
  have h16 : ¬ p false 4 5 := fun t => c36 h _x4 _x1 _x8 h14 h6 t
  have h17 : p true 3 6 := Classical.byContradiction (fun t => c18 h h15 t)
  have h18 : p true 4 5 := Classical.byContradiction (fun t => c19 h h16 t)
  exact c2317 h h3 _x37 h4 h17 h18 _x41 h5
theorem c4550 (_x21 : p false 5 6) (_x10 : ¬ p false 1 5) (_x7 : p false 1 2) (_x19 : ¬ p false 4 5) (_x14 : ¬ p false 2 5) (_x17 : p false 3 5) (_x8 : p false 1 3) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h1 : ¬ p false 4 6 := fun t => c508 h _x4 _x1 _x8 _x17 _x21 t
  have h2 : ¬ p false 2 6 := fun t => c280 h _x2 _x1 _x8 _x17 _x21 t
  have h3 : ¬ p false 1 6 := fun t => c320 h _x3 _x2 _x7 t _x21 _x17
  have h4 : ¬ p false 0 6 := fun t => c310 h t _x2 _x7 _x8 _x17 _x21
  exact c1880 h h0 _x10 _x14 _x19 h4 h3 h2 h1
theorem c4551 (_x11 : p false 1 6) (_x10 : ¬ p false 1 5) (_x7 : p false 1 2) (_x19 : ¬ p false 4 5) (_x14 : ¬ p false 2 5) (_x41 : p true 4 6) (_x8 : p false 1 3) (_x13 : p false 2 4) (_x37 : p true 3 4) (_x5 : ¬ p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h4 : ¬ p false 2 6 := fun t => c232 h _x4 _x3 _x8 _x11 t _x13
  have h5 : ¬ p false 3 6 := fun t => c246 h _x4 _x3 t _x11 _x7 _x13
  have h6 : ¬ p false 4 6 := fun t => c216 h _x3 _x2 _x13 t _x11 _x8
  have h7 : p true 2 6 := Classical.byContradiction (fun t => c15 h h4 t)
  have h8 : p true 3 6 := Classical.byContradiction (fun t => c18 h h5 t)
  have h9 : p false 0 6 := Classical.byContradiction (fun t => c1878 h _x5 _x10 _x14 _x19 t h4 h5 h6)
  have h10 : ¬ p true 0 3 := fun t => c689 h h3 t _x37 _x41 h7 h2
  have h11 : ¬ p true 1 3 := fun t => c809 h h0 t _x37 _x41 h7 h2
  have h12 : ¬ p true 1 4 := fun t => c841 h h0 t _x37 h8 h7 h2
  have h13 : ¬ p true 0 4 := fun t => c721 h h3 t _x37 h8 h7 h2
  have h14 : ¬ p true 1 2 := fun t => c779 h h0 t h7 h8 _x37 h1
  have h15 : ¬ p true 0 2 := fun t => c659 h h3 t h7 h8 _x37 h1
  have h16 : ¬ p false 2 3 := fun t => c256 h h9 _x4 _x13 t _x8 _x11
  have h17 : p true 2 3 := Classical.byContradiction (fun t => c12 h h16 t)
  have h18 : ¬ p true 1 6 := fun t => c851 h t h0 h2 h17 _x37 _x41
  exact c1985 h h15 h12 h11 h14 h13 h10 h17 h18 h2 _x37 _x41
theorem c4553 (_x30 : p true 1 4) (_x28 : ¬ p true 1 2) (_x25 : ¬ p true 0 4) (_x22 : ¬ p true 0 1) (_x39 : p true 3 6) (_x33 : ¬ p true 2 3) (_x24 : ¬ p true 0 3) (_x31 : p true 1 5) (_x35 : p true 2 5) (_x34 : ¬ p true 2 4) (_x37 : p true 3 4) (_x26 : p true 0 5) : False := by
  have h0 : ¬ p true 2 6 := fun t => c841 h _x31 _x30 _x37 _x39 t _x35
  have h1 : ¬ p true 0 6 := fun t => c613 h t _x26 _x31 _x30 _x37 _x39
  exact c955 h _x22 _x24 _x25 h1 _x28 _x33 _x34 h0
theorem c4554 (_x9 : p false 1 4) (_x12 : p false 2 3) (_x11 : ¬ p false 1 6) (_x10 : ¬ p false 1 5) (_x7 : p false 1 2) (_x19 : ¬ p false 4 5) (_x14 : ¬ p false 2 5) (_x8 : p false 1 3) (_x13 : p false 2 4) (_x5 : ¬ p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x1 : p false 0 1) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c1972 h _x1 t _x13 _x4 _x3 _x12 _x9 _x8 _x7)
  have h1 : ¬ p false 4 6 := fun t => c226 h h0 _x3 _x8 _x7 _x13 t
  have h2 : ¬ p false 3 6 := fun t => c254 h h0 _x4 _x13 _x7 _x8 t
  have h3 : ¬ p false 2 6 := fun t => c252 h h0 _x4 _x9 _x8 _x12 t
  exact c1877 h _x5 _x10 _x14 _x19 _x11 h3 h2 h1
theorem c4555 (_x39 : p true 3 6) (_x30 : p true 1 4) (_x33 : ¬ p true 2 3) (_x24 : ¬ p true 0 3) (_x32 : p true 1 6) (_x31 : p true 1 5) (_x40 : p true 4 5) (_x35 : p true 2 5) (_x34 : ¬ p true 2 4) (_x37 : p true 3 4) (_x26 : p true 0 5) : False := by
  have h0 : ¬ p true 0 1 := fun t => c539 h _x26 t _x32 _x39 _x37 _x40
  have h1 : ¬ p true 0 4 := fun t => c601 h _x26 t _x37 _x39 _x32 _x31
  have h2 : ¬ p true 1 2 := fun t => c771 h _x32 t _x35 _x40 _x37 _x39
  exact c4553 h _x30 h2 h1 h0 _x39 _x33 _x24 _x31 _x35 _x34 _x37 _x26
theorem c4556 (_x7 : p false 1 2) (_x41 : p true 4 6) (_x8 : p false 1 3) (_x37 : p true 3 4) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p true 2 4 := fun t => c4534 h t _x37 _x4 _x3 _x2 _x1
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h0)
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c4549 h t _x41 _x8 _x37 _x4 _x3 _x2 _x1)
  have h3 : ¬ p false 4 5 := fun t => c44 h _x2 _x1 _x8 h2 t h1
  have h4 : p true 4 5 := Classical.byContradiction (fun t => c19 h h3 t)
  have h5 : ¬ p false 2 5 := fun t => c42 h _x4 _x1 _x8 h2 t h1
  have h6 : p true 2 5 := Classical.byContradiction (fun t => c14 h h5 t)
  have h7 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h8 : p true 0 5 := Classical.byContradiction (fun t => c5 h h7 t)
  have h9 : ¬ p false 1 5 := fun t => c126 h _x4 _x3 h2 t _x7 h1
  have h10 : p true 1 5 := Classical.byContradiction (fun t => c10 h h9 t)
  have h11 : ¬ p false 1 6 := fun t => c4551 h t h9 _x7 h3 h5 _x41 _x8 h1 _x37 h7 _x4 _x3 _x2
  have h12 : p true 1 6 := Classical.byContradiction (fun t => c11 h h11 t)
  have h13 : ¬ p true 0 3 := fun t => c569 h h8 t _x37 _x41 h12 h10
  have h14 : ¬ p true 2 3 := fun t => c851 h h12 h10 h6 t _x37 _x41
  have h15 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h14)
  have h16 : ¬ p false 1 4 := fun t => c4554 h t h15 h11 h9 _x7 h3 h5 _x8 h1 h7 _x4 _x3 _x1
  have h17 : p true 1 4 := Classical.byContradiction (fun t => c9 h h16 t)
  have h18 : ¬ p true 3 6 := fun t => c4555 h t h17 h14 h13 h12 h10 h4 h6 h0 _x37 h8
  have h19 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h18)
  have h20 : ¬ p false 4 6 := fun t => c164 h _x2 _x1 _x8 h19 t h1
  have h21 : ¬ p false 0 6 := fun t => c254 h t _x4 h1 _x7 _x8 h19
  exact c1966 h h19 h20 h9 h5 h3 h7 _x1 h21 _x4 h15 _x8 h1
theorem c4557 (_x10 : p false 1 5) (_x20 : ¬ p false 4 6) (_x15 : ¬ p false 2 6) (_x7 : ¬ p false 1 2) (_x19 : ¬ p false 4 5) (_x14 : ¬ p false 2 5) (_x17 : p false 3 5) (_x13 : p false 2 4) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 3 4 := fun t => c64 h _x2 _x1 _x10 _x17 t _x13
  have h1 : ¬ p false 2 3 := fun t => c62 h _x4 _x1 _x10 _x17 t _x13
  have h2 : ¬ p false 1 4 := fun t => c92 h _x3 _x2 _x13 t _x10 _x17
  exact c1462 h _x7 h1 _x14 _x15 h2 h0 _x19 _x20
theorem c4558 (_x11 : p false 1 6) (_x41 : p true 4 6) (_x8 : p false 1 3) (_x37 : p true 3 4) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 1 2 := fun t => c4556 h t _x41 _x8 _x37 _x4 _x3 _x2 _x1
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h h0 t)
  have h2 : ¬ p true 2 4 := fun t => c4534 h t _x37 _x4 _x3 _x2 _x1
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h2)
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c4549 h t _x41 _x8 _x37 _x4 _x3 _x2 _x1)
  have h5 : ¬ p false 4 5 := fun t => c44 h _x2 _x1 _x8 h4 t h3
  have h6 : p true 4 5 := Classical.byContradiction (fun t => c19 h h5 t)
  have h7 : ¬ p false 2 5 := fun t => c42 h _x4 _x1 _x8 h4 t h3
  have h8 : ¬ p false 2 6 := fun t => c232 h _x4 _x3 _x8 _x11 t h3
  have h9 : ¬ p false 4 6 := fun t => c216 h _x3 _x2 h3 t _x11 _x8
  have h10 : p true 2 6 := Classical.byContradiction (fun t => c15 h h8 t)
  have h11 : ¬ p false 1 5 := fun t => c4557 h t h9 h8 h0 h5 h7 h4 h3 _x4 _x3 _x2 _x1
  have h12 : p true 1 5 := Classical.byContradiction (fun t => c10 h h11 t)
  have h13 : ¬ p true 3 6 := fun t => c779 h h12 h1 h10 t _x37 h6
  have h14 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h13)
  have h15 : ¬ p false 3 4 := fun t => c184 h _x2 _x1 _x11 h14 t h3
  have h16 : ¬ p false 1 4 := fun t => c212 h _x3 _x2 h3 t _x11 h14
  have h17 : ¬ p false 2 3 := fun t => c182 h _x4 _x1 _x11 h14 t h3
  exact c1462 h h0 h17 h7 h8 h16 h15 h5 h9
theorem c4559 (_x41 : p true 4 6) (_x8 : p false 1 3) (_x37 : p true 3 4) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p true 2 4 := fun t => c4534 h t _x37 _x4 _x3 _x2 _x1
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h0)
  have h2 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h3 : p true 0 5 := Classical.byContradiction (fun t => c5 h h2 t)
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c4549 h t _x41 _x8 _x37 _x4 _x3 _x2 _x1)
  have h5 : ¬ p false 2 5 := fun t => c42 h _x4 _x1 _x8 h4 t h1
  have h6 : ¬ p false 4 5 := fun t => c44 h _x2 _x1 _x8 h4 t h1
  have h7 : p true 2 5 := Classical.byContradiction (fun t => c14 h h5 t)
  have h8 : p true 4 5 := Classical.byContradiction (fun t => c19 h h6 t)
  have h9 : ¬ p false 1 2 := fun t => c4556 h t _x41 _x8 _x37 _x4 _x3 _x2 _x1
  have h10 : p true 1 2 := Classical.byContradiction (fun t => c7 h h9 t)
  have h11 : ¬ p false 1 6 := fun t => c4558 h t _x41 _x8 _x37 _x4 _x3 _x2 _x1
  have h12 : p true 1 6 := Classical.byContradiction (fun t => c11 h h11 t)
  have h13 : ¬ p true 3 5 := fun t => c767 h h12 h10 h7 t _x37 _x41
  have h14 : ¬ p true 3 6 := fun t => c771 h h12 h10 h7 h8 _x37 t
  have h15 : ¬ p true 0 2 := fun t => c439 h h3 t h10 h12 _x41 h8
  have h16 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h14)
  have h17 : ¬ p false 4 6 := fun t => c164 h _x2 _x1 _x8 h16 t h1
  have h18 : ¬ p false 2 6 := fun t => c162 h _x4 _x1 _x8 h16 t h1
  have h19 : ¬ p false 1 5 := fun t => c4557 h t h17 h18 h9 h6 h5 h4 h1 _x4 _x3 _x2 _x1
  have h20 : p true 2 6 := Classical.byContradiction (fun t => c15 h h18 t)
  have h21 : p false 0 6 := Classical.byContradiction (fun t => c1880 h h2 h19 h5 h6 t h11 h18 h17)
  have h22 : p true 1 5 := Classical.byContradiction (fun t => c10 h h19 t)
  have h23 : ¬ p true 0 1 := fun t => c391 h h3 t h10 h20 _x41 h8
  have h24 : ¬ p true 1 3 := fun t => c807 h h12 t _x37 h8 h7 h20
  have h25 : ¬ p false 1 4 := fun t => c210 h h21 _x2 h1 t _x8 h16
  have h26 : ¬ p true 2 3 := fun t => c851 h h12 h22 h7 t _x37 _x41
  have h27 : p true 1 4 := Classical.byContradiction (fun t => c9 h h25 t)
  have h28 : p true 0 6 := Classical.byContradiction (fun t => c3587 h t h15 h23 h26 h12 h14 h27 h24 h13 h20 h7)
  exact c3588 h h28 h23 h22 h26 _x41 h14 h8 h27 h24 h13 h20 h7 h10
theorem c4560 (_x7 : p false 1 2) (_x14 : ¬ p false 2 5) (_x8 : p false 1 3) (_x37 : p true 3 4) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p true 2 4 := fun t => c4534 h t _x37 _x4 _x3 _x2 _x1
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h0)
  have h2 : ¬ p true 4 6 := fun t => c4559 h t _x8 _x37 _x4 _x3 _x2 _x1
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h2)
  have h4 : ¬ p false 1 6 := fun t => c216 h _x3 _x2 h1 h3 t _x8
  have h5 : ¬ p false 3 6 := fun t => c164 h _x2 _x1 _x8 t h3 h1
  have h6 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h7 : p true 0 5 := Classical.byContradiction (fun t => c5 h h6 t)
  have h8 : ¬ p false 2 6 := fun t => c228 h _x4 _x3 _x8 _x7 t h3
  have h9 : ¬ p false 0 6 := fun t => c226 h t _x3 _x8 _x7 h1 h3
  have h10 : p true 2 6 := Classical.byContradiction (fun t => c15 h h8 t)
  have h11 : ¬ p false 2 3 := fun t => c2437 h _x2 _x1 h3 _x8 h1 t _x14 h8
  have h12 : p true 0 6 := Classical.byContradiction (fun t => c6 h h9 t)
  have h13 : p true 2 3 := Classical.byContradiction (fun t => c12 h h11 t)
  have h14 : ¬ p true 4 5 := fun t => c741 h h12 h7 t _x37 h13 h10
  have h15 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h14)
  have h16 : ¬ p false 3 5 := fun t => c72 h _x4 _x2 _x7 _x8 t h15
  have h17 : ¬ p false 1 5 := fun t => c96 h _x3 _x2 h1 h15 t _x8
  exact c1886 h h6 h17 _x14 h16 h9 h4 h8 h5
theorem c4561 (_x15 : ¬ p false 2 6) (_x31 : p true 1 5) (_x28 : p true 1 2) (_x14 : ¬ p false 2 5) (_x32 : p true 1 6) (_x41 : ¬ p true 4 6) (_x8 : p false 1 3) (_x34 : ¬ p true 2 4) (_x37 : p true 3 4) (_x26 : p true 0 5) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h2 : ¬ p false 3 6 := fun t => c164 h _x2 _x1 _x8 t h1 h0
  have h3 : p true 3 6 := Classical.byContradiction (fun t => c18 h h2 t)
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h5 : ¬ p true 4 5 := fun t => c771 h _x32 _x28 h4 t _x37 h3
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h5)
  have h7 : ¬ p false 3 5 := fun t => c44 h _x2 _x1 _x8 t h6 h0
  have h8 : p true 3 5 := Classical.byContradiction (fun t => c17 h h7 t)
  have h9 : ¬ p true 0 2 := fun t => c319 h _x26 t _x28 _x32 h3 h8
  have h10 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h11 : ¬ p false 2 3 := fun t => c2437 h _x2 _x1 h1 _x8 h0 t _x14 _x15
  have h12 : ¬ p true 1 4 := fun t => c841 h _x31 t _x37 h3 h10 h4
  have h13 : ¬ p true 0 1 := fun t => c271 h _x26 t _x28 h10 h3 h8
  have h14 : p true 2 3 := Classical.byContradiction (fun t => c12 h h11 t)
  have h15 : p true 0 6 := Classical.byContradiction (fun t => c3941 h t h9 h13 h10 h12 h14 h5 _x31 _x32 _x34 _x41)
  exact c381 h h15 _x26 h8 h14 _x28 _x32
theorem c4562 (_x14 : ¬ p false 2 5) (_x8 : p false 1 3) (_x37 : p true 3 4) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p true 2 4 := fun t => c4534 h t _x37 _x4 _x3 _x2 _x1
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h0)
  have h2 : ¬ p true 4 6 := fun t => c4559 h t _x8 _x37 _x4 _x3 _x2 _x1
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h2)
  have h4 : ¬ p false 1 6 := fun t => c216 h _x3 _x2 h1 h3 t _x8
  have h5 : p true 1 6 := Classical.byContradiction (fun t => c11 h h4 t)
  have h6 : ¬ p false 3 6 := fun t => c164 h _x2 _x1 _x8 t h3 h1
  have h7 : p true 3 6 := Classical.byContradiction (fun t => c18 h h6 t)
  have h8 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h9 : p true 0 5 := Classical.byContradiction (fun t => c5 h h8 t)
  have h10 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h11 : ¬ p false 1 2 := fun t => c4560 h t _x14 _x8 _x37 _x4 _x3 _x2 _x1
  have h12 : p true 1 2 := Classical.byContradiction (fun t => c7 h h11 t)
  have h13 : ¬ p true 4 5 := fun t => c771 h h5 h12 h10 t _x37 h7
  have h14 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h13)
  have h15 : ¬ p false 1 5 := fun t => c96 h _x3 _x2 h1 h14 t _x8
  have h16 : ¬ p false 3 5 := fun t => c44 h _x2 _x1 _x8 t h14 h1
  have h17 : p true 1 5 := Classical.byContradiction (fun t => c10 h h15 t)
  have h18 : p false 2 6 := Classical.byContradiction (fun t => c4561 h t h17 h12 _x14 h5 h2 _x8 h0 _x37 h9 _x2 _x1)
  have h19 : ¬ p false 2 3 := fun t => c156 h _x4 _x1 _x8 t h18 h3
  have h20 : ¬ p false 1 4 := fun t => c224 h _x3 _x2 h18 h3 t _x8
  have h21 : ¬ p false 3 4 := fun t => c160 h _x2 _x1 _x8 t h3 h18
  exact c1212 h h11 h20 h15 h4 h19 h21 h16 h6
theorem c4563 (_x7 : p false 1 2) (_x17 : ¬ p false 3 5) (_x14 : p false 2 5) (_x11 : ¬ p false 1 6) (_x18 : ¬ p false 3 6) (_x20 : p false 4 6) (_x8 : p false 1 3) (_x13 : p false 2 4) (_x5 : ¬ p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) : False := by
  have h0 : ¬ p false 1 5 := fun t => c112 h _x4 _x3 _x8 t _x14 _x13
  have h1 : ¬ p false 4 5 := fun t => c108 h _x4 _x3 _x8 _x7 _x14 t
  have h2 : ¬ p false 2 6 := fun t => c228 h _x4 _x3 _x8 _x7 t _x20
  exact c2336 h _x18 h2 _x11 _x7 h1 _x17 _x4 h0 _x5 _x13 _x3 _x8
theorem c4564 (_x8 : p false 1 3) (_x37 : p true 3 4) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p true 2 4 := fun t => c4534 h t _x37 _x4 _x3 _x2 _x1
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h0)
  have h2 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h3 : ¬ p true 4 6 := fun t => c4559 h t _x8 _x37 _x4 _x3 _x2 _x1
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h3)
  have h5 : ¬ p false 3 6 := fun t => c164 h _x2 _x1 _x8 t h4 h1
  have h6 : ¬ p false 1 6 := fun t => c216 h _x3 _x2 h1 h4 t _x8
  have h7 : p true 3 6 := Classical.byContradiction (fun t => c18 h h5 t)
  have h8 : p true 1 6 := Classical.byContradiction (fun t => c11 h h6 t)
  have h9 : p false 2 5 := Classical.byContradiction (fun t => c4562 h t _x8 _x37 _x4 _x3 _x2 _x1)
  have h10 : ¬ p false 3 5 := fun t => c42 h _x4 _x1 _x8 t h9 h1
  have h11 : ¬ p false 1 5 := fun t => c112 h _x4 _x3 _x8 t h9 h1
  have h12 : p true 1 5 := Classical.byContradiction (fun t => c10 h h11 t)
  have h13 : ¬ p false 1 2 := fun t => c4563 h t h10 h9 h6 h5 h4 _x8 h1 h2 _x4 _x3
  have h14 : p true 1 2 := Classical.byContradiction (fun t => c7 h h13 t)
  have h15 : ¬ p false 5 6 := fun t => c3853 h _x8 h4 t h9 h13 _x4 _x3 _x2 _x1
  have h16 : ¬ p false 4 5 := fun t => c4030 h _x8 t h6 h5 h9 h13 h1 _x4 _x3 _x2 _x1
  have h17 : p true 5 6 := Classical.byContradiction (fun t => c21 h h15 t)
  have h18 : p true 4 5 := Classical.byContradiction (fun t => c19 h h16 t)
  have h19 : ¬ p true 2 3 := fun t => c743 h h8 h14 t _x37 h18 h17
  have h20 : ¬ p true 2 6 := fun t => c779 h h12 h14 t h7 _x37 h18
  have h21 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h19)
  have h22 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h20)
  exact c156 h _x4 _x1 _x8 h21 h22 h4
theorem c4565 (_x19 : ¬ p false 4 5) (_x10 : p false 1 5) (_x17 : ¬ p false 3 5) (_x18 : ¬ p false 3 6) (_x41 : p true 4 6) (_x7 : p false 1 2) (_x14 : ¬ p false 2 5) (_x13 : p false 2 4) (_x37 : p true 3 4) (_x5 : ¬ p false 0 5) (_x4 : p false 0 4) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h3 : ¬ p true 5 6 := fun t => c2332 h _x37 h0 t _x41 h2 h1
  have h4 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h3)
  have h5 : ¬ p false 4 6 := fun t => c416 h _x2 _x1 _x10 h4 t _x13
  have h6 : ¬ p false 2 6 := fun t => c414 h _x4 _x1 _x10 h4 t _x13
  have h7 : ¬ p false 0 6 := fun t => c474 h t _x4 _x13 _x7 _x10 h4
  exact c1868 h _x5 _x14 _x17 _x19 h7 h6 _x18 h5
theorem c4566 (_x10 : p false 1 5) (_x17 : ¬ p false 3 5) (_x11 : p false 1 6) (_x41 : p true 4 6) (_x7 : p false 1 2) (_x14 : ¬ p false 2 5) (_x37 : p true 3 4) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p true 2 4 := fun t => c4534 h t _x37 _x4 _x3 _x2 _x1
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h0)
  have h2 : ¬ p false 3 6 := fun t => c246 h _x4 _x3 t _x11 _x7 h1
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h4 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h5 : p true 0 5 := Classical.byContradiction (fun t => c5 h h4 t)
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c4565 h t _x10 _x17 h2 _x41 _x7 _x14 h1 _x37 h4 _x4 _x2 _x1)
  have h7 : ¬ p false 2 3 := fun t => c116 h _x4 _x3 t _x7 _x10 h6
  have h8 : ¬ p false 0 6 := fun t => c446 h t _x2 h1 h6 _x10 _x11
  have h9 : p true 2 3 := Classical.byContradiction (fun t => c12 h h7 t)
  have h10 : p true 0 6 := Classical.byContradiction (fun t => c6 h h8 t)
  exact c731 h h10 h5 h3 h9 _x37 _x41
theorem c4567 (_x17 : ¬ p false 3 5) (_x11 : p false 1 6) (_x41 : p true 4 6) (_x7 : p false 1 2) (_x14 : ¬ p false 2 5) (_x37 : p true 3 4) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p true 2 4 := fun t => c4534 h t _x37 _x4 _x3 _x2 _x1
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h0)
  have h2 : ¬ p false 3 6 := fun t => c246 h _x4 _x3 t _x11 _x7 h1
  have h3 : p true 3 6 := Classical.byContradiction (fun t => c18 h h2 t)
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h5 : ¬ p false 1 3 := fun t => c4564 h t _x37 _x4 _x3 _x2 _x1
  have h6 : p true 1 3 := Classical.byContradiction (fun t => c8 h h5 t)
  have h7 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h8 : p true 0 5 := Classical.byContradiction (fun t => c5 h h7 t)
  have h9 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h10 : ¬ p false 1 5 := fun t => c4566 h t _x17 _x11 _x41 _x7 _x14 _x37 _x4 _x3 _x2 _x1
  have h11 : p true 1 5 := Classical.byContradiction (fun t => c10 h h10 t)
  have h12 : ¬ p true 0 4 := fun t => c609 h h8 t _x41 h3 h6 h11
  have h13 : ¬ p true 0 6 := fun t => c611 h t h8 h11 h6 _x37 _x41
  have h14 : ¬ p true 2 6 := fun t => c809 h h11 h6 _x37 _x41 t h4
  have h15 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h13)
  have h16 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h14)
  have h17 : ¬ p false 1 4 := fun t => c2195 h _x1 _x11 h16 _x14 _x7 h10 h1 _x4 h15 _x2 t
  have h18 : p true 1 4 := Classical.byContradiction (fun t => c9 h h17 t)
  have h19 : ¬ p true 2 3 := fun t => c849 h h11 h18 _x41 h3 t h4
  have h20 : ¬ p true 0 3 := fun t => c583 h h8 t h3 _x41 h18 h11
  have h21 : ¬ p true 1 2 := fun t => c769 h h18 t h4 h9 h3 _x41
  have h22 : ¬ p true 0 1 := fun t => c523 h h8 t h18 _x41 h3 h9
  exact c4553 h h18 h21 h12 h22 h3 h19 h20 h11 h4 h0 _x37 h8
theorem c4568 (_x11 : p false 1 6) (_x41 : p true 4 6) (_x7 : p false 1 2) (_x14 : ¬ p false 2 5) (_x37 : p true 3 4) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : ¬ p false 1 3 := fun t => c4564 h t _x37 _x4 _x3 _x2 _x1
  have h2 : p true 1 3 := Classical.byContradiction (fun t => c8 h h1 t)
  have h3 : ¬ p true 2 4 := fun t => c4534 h t _x37 _x4 _x3 _x2 _x1
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h3)
  have h5 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h6 : p true 0 5 := Classical.byContradiction (fun t => c5 h h5 t)
  have h7 : ¬ p false 3 6 := fun t => c246 h _x4 _x3 t _x11 _x7 h4
  have h8 : p true 3 6 := Classical.byContradiction (fun t => c18 h h7 t)
  have h9 : p false 3 5 := Classical.byContradiction (fun t => c4567 h t _x11 _x41 _x7 _x14 _x37 _x4 _x3 _x2 _x1)
  have h10 : ¬ p false 4 5 := fun t => c28 h _x3 _x1 _x7 h4 t h9
  have h11 : ¬ p false 1 5 := fun t => c126 h _x4 _x3 h9 t _x7 h4
  have h12 : ¬ p false 5 6 := fun t => c320 h _x3 _x2 _x7 _x11 t h9
  have h13 : p true 4 5 := Classical.byContradiction (fun t => c19 h h10 t)
  have h14 : p true 1 5 := Classical.byContradiction (fun t => c10 h h11 t)
  have h15 : p true 5 6 := Classical.byContradiction (fun t => c21 h h12 t)
  have h16 : ¬ p true 1 2 := fun t => c773 h h2 t h0 h13 _x41 h8
  have h17 : ¬ p true 0 6 := fun t => c611 h t h6 h14 h2 _x37 _x41
  have h18 : ¬ p true 2 6 := fun t => c809 h h14 h2 _x37 _x41 t h0
  have h19 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h17)
  have h20 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h18)
  have h21 : ¬ p true 1 4 := fun t => c2290 h h2 h14 h16 h3 h17 t h18 h8 h13 _x41 h15
  have h22 : ¬ p false 1 4 := fun t => c2195 h _x1 _x11 h20 _x14 _x7 h11 h4 _x4 h19 _x2 t
  exact c9 h h22 h21
theorem c4569 (_x40 : p true 4 5) (_x38 : p true 3 5) (_x32 : p true 1 6) (_x41 : p true 4 6) (_x35 : p true 2 5) (_x29 : p true 1 3) (_x34 : ¬ p true 2 4) (_x37 : p true 3 4) (_x26 : p true 0 5) : False := by
  have h0 : ¬ p true 1 2 := fun t => c767 h _x32 t _x35 _x38 _x37 _x41
  have h1 : ¬ p true 0 1 := fun t => c543 h _x26 t _x32 _x41 _x37 _x38
  have h2 : ¬ p true 0 4 := fun t => c607 h _x26 t _x41 _x32 _x29 _x38
  have h3 : ¬ p true 0 3 := fun t => c559 h _x26 t _x29 _x32 _x41 _x40
  have h4 : ¬ p true 2 6 := fun t => c807 h _x32 _x29 _x37 _x40 _x35 t
  have h5 : ¬ p true 0 6 := fun t => c621 h t _x26 _x40 _x37 _x29 _x32
  have h6 : ¬ p true 2 3 := fun t => c795 h _x32 _x29 t _x35 _x40 _x41
  exact c955 h h1 h3 h2 h5 h0 h6 _x34 h4
theorem c4570 (_x10 : p false 1 5) (_x19 : p false 4 5) (_x17 : ¬ p false 3 5) (_x11 : ¬ p false 1 6) (_x41 : p true 4 6) (_x7 : p false 1 2) (_x35 : p true 2 5) (_x8 : ¬ p false 1 3) (_x13 : p false 2 4) (_x37 : p true 3 4) (_x26 : p true 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) : False := by
  have h0 : ¬ p false 2 3 := fun t => c116 h _x4 _x3 t _x7 _x10 _x19
  have h1 : ¬ p false 3 4 := fun t => c80 h _x3 _x2 _x7 _x10 _x19 t
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c12 h h0 t)
  have h3 : ¬ p true 0 6 := fun t => c731 h t _x26 _x35 h2 _x37 _x41
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h3)
  have h5 : ¬ p false 2 6 := fun t => c482 h h4 _x4 _x19 _x10 _x7 t
  have h6 : ¬ p false 5 6 := fun t => c474 h h4 _x4 _x13 _x7 _x10 t
  have h7 : ¬ p false 4 6 := fun t => c434 h h4 _x2 _x7 _x10 _x19 t
  exact c1712 h _x8 h0 h1 _x17 _x11 h5 h7 h6
theorem c4571 (_x17 : ¬ p false 3 5) (_x11 : ¬ p false 1 6) (_x41 : p true 4 6) (_x7 : p false 1 2) (_x35 : p true 2 5) (_x8 : ¬ p false 1 3) (_x34 : ¬ p true 2 4) (_x37 : p true 3 4) (_x26 : p true 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) : False := by
  have h0 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h1 : p true 1 3 := Classical.byContradiction (fun t => c8 h _x8 t)
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h4 : ¬ p true 0 4 := fun t => c607 h _x26 t _x41 h0 h1 h3
  have h5 : ¬ p true 0 1 := fun t => c543 h _x26 t h0 _x41 _x37 h3
  have h6 : ¬ p true 1 2 := fun t => c767 h h0 t _x35 h3 _x37 _x41
  have h7 : ¬ p true 4 5 := fun t => c4569 h t h3 h0 _x41 _x35 h1 _x34 _x37 _x26
  have h8 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h7)
  have h9 : ¬ p false 1 5 := fun t => c4570 h t h8 _x17 _x11 _x41 _x7 _x35 _x8 h2 _x37 _x26 _x4 _x3 _x2
  have h10 : p true 1 5 := Classical.byContradiction (fun t => c10 h h9 t)
  have h11 : ¬ p true 0 6 := fun t => c611 h t _x26 h10 h1 _x37 _x41
  have h12 : ¬ p true 2 6 := fun t => c809 h h10 h1 _x37 _x41 t _x35
  have h13 : ¬ p true 2 3 := fun t => c851 h h0 h10 _x35 t _x37 _x41
  have h14 : ¬ p true 0 3 := fun t => c569 h _x26 t _x37 _x41 h0 h10
  exact c955 h h5 h14 h4 h11 h6 h13 _x34 h12
theorem c4572 (_x41 : p true 4 6) (_x7 : p false 1 2) (_x14 : ¬ p false 2 5) (_x37 : p true 3 4) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : ¬ p false 1 3 := fun t => c4564 h t _x37 _x4 _x3 _x2 _x1
  have h2 : p true 1 3 := Classical.byContradiction (fun t => c8 h h1 t)
  have h3 : ¬ p true 2 4 := fun t => c4534 h t _x37 _x4 _x3 _x2 _x1
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h3)
  have h5 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h6 : p true 0 5 := Classical.byContradiction (fun t => c5 h h5 t)
  have h7 : ¬ p false 1 6 := fun t => c4568 h t _x41 _x7 _x14 _x37 _x4 _x3 _x2 _x1
  have h8 : p true 1 6 := Classical.byContradiction (fun t => c11 h h7 t)
  have h9 : p false 3 5 := Classical.byContradiction (fun t => c4571 h t h7 _x41 _x7 h0 h1 h3 _x37 h6 _x4 _x3 _x2)
  have h10 : ¬ p false 4 5 := fun t => c28 h _x3 _x1 _x7 h4 t h9
  have h11 : ¬ p false 1 5 := fun t => c126 h _x4 _x3 h9 t _x7 h4
  have h12 : p true 4 5 := Classical.byContradiction (fun t => c19 h h10 t)
  have h13 : p true 1 5 := Classical.byContradiction (fun t => c10 h h11 t)
  have h14 : ¬ p true 2 6 := fun t => c807 h h8 h2 _x37 h12 h0 t
  have h15 : ¬ p true 0 6 := fun t => c621 h t h6 h12 _x37 h2 h8
  have h16 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h14)
  have h17 : ¬ p false 5 6 := fun t => c272 h _x3 _x1 _x7 h16 t h9
  have h18 : p true 5 6 := Classical.byContradiction (fun t => c21 h h17 t)
  have h19 : ¬ p true 1 2 := fun t => c777 h h2 t h0 h18 _x41 _x37
  have h20 : ¬ p true 0 4 := fun t => c597 h h6 t _x37 h2 h8 h18
  exact c2203 h h8 h19 h18 h13 h3 h20 h15 h2 h14 _x37 h12 _x41
theorem c4573 (_x10 : p false 1 5) (_x12 : ¬ p false 2 3) (_x16 : ¬ p false 3 4) (_x11 : p false 1 6) (_x18 : ¬ p false 3 6) (_x41 : ¬ p true 4 6) (_x7 : p false 1 2) (_x14 : ¬ p false 2 5) (_x8 : ¬ p false 1 3) (_x34 : ¬ p true 2 4) (_x37 : p true 3 4) (_x5 : ¬ p false 0 5) (_x4 : p false 0 4) (_x2 : p false 0 2) : False := by
  have h0 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h1 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h4 : p true 1 3 := Classical.byContradiction (fun t => c8 h _x8 t)
  have h5 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h6 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h7 : ¬ p false 5 6 := fun t => c436 h _x4 _x2 _x7 _x10 t h2
  have h8 : p false 4 5 := Classical.byContradiction (fun t => c1663 h _x8 _x12 _x16 _x18 _x5 _x14 t h7)
  have h9 : ¬ p false 2 6 := fun t => c460 h _x4 _x2 t _x11 _x10 h8
  have h10 : ¬ p false 0 6 := fun t => c446 h t _x2 h5 h8 _x10 _x11
  have h11 : p true 2 6 := Classical.byContradiction (fun t => c15 h h9 t)
  have h12 : p true 0 6 := Classical.byContradiction (fun t => c6 h h10 t)
  have h13 : ¬ p true 0 4 := fun t => c721 h h6 t _x37 h1 h11 h3
  have h14 : ¬ p true 0 1 := fun t => c283 h h6 t h4 h1 h11 h3
  have h15 : ¬ p true 1 2 := fun t => c375 h h12 h6 h3 t h4 h1
  have h16 : ¬ p true 4 5 := fun t => c741 h h12 h6 t _x37 h0 h11
  have h17 : ¬ p true 1 6 := fun t => c377 h h12 h6 h3 h0 h4 t
  have h18 : ¬ p true 1 5 := fun t => c373 h h12 h6 t h4 h0 h11
  exact c1299 h h14 h15 h18 h17 h13 _x34 h16 _x41
theorem c4574 (_x12 : ¬ p false 2 3) (_x16 : ¬ p false 3 4) (_x2 : p false 0 2) (_x11 : p false 1 6) (_x18 : ¬ p false 3 6) (_x41 : ¬ p true 4 6) (_x7 : p false 1 2) (_x14 : ¬ p false 2 5) (_x8 : ¬ p false 1 3) (_x34 : ¬ p true 2 4) (_x37 : p true 3 4) (_x5 : ¬ p false 0 5) (_x4 : p false 0 4) : False := by
  have h0 : ¬ p false 1 5 := fun t => c4573 h t _x12 _x16 _x11 _x18 _x41 _x7 _x14 _x8 _x34 _x37 _x5 _x4 _x2
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c1665 h _x8 _x12 _x16 _x18 _x5 h0 _x14 t)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c1666 h _x8 _x12 _x16 _x18 _x5 h0 _x14 t)
  exact c440 h _x4 _x2 _x7 _x11 h1 h2
theorem c4575 (_x11 : p false 1 6) (_x18 : ¬ p false 3 6) (_x41 : ¬ p true 4 6) (_x7 : p false 1 2) (_x14 : ¬ p false 2 5) (_x8 : ¬ p false 1 3) (_x34 : ¬ p true 2 4) (_x37 : p true 3 4) (_x5 : ¬ p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) : False := by
  have h0 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h1 : ¬ p false 3 4 := fun t => c200 h _x3 _x2 _x7 _x11 h0 t
  have h2 : ¬ p false 2 3 := fun t => c236 h _x4 _x3 t _x7 _x11 h0
  exact c4574 h h2 h1 _x2 _x11 _x18 _x41 _x7 _x14 _x8 _x34 _x37 _x5 _x4
theorem c4576 (_x19 : ¬ p false 4 5) (_x21 : ¬ p false 5 6) (_x32 : p true 1 6) (_x20 : p false 4 6) (_x7 : p false 1 2) (_x14 : ¬ p false 2 5) (_x8 : ¬ p false 1 3) (_x34 : ¬ p true 2 4) (_x37 : p true 3 4) (_x5 : ¬ p false 0 5) (_x3 : p false 0 3) (_x1 : p false 0 1) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h1 : p true 1 3 := Classical.byContradiction (fun t => c8 h _x8 t)
  have h2 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h3 : ¬ p true 0 4 := fun t => c597 h h0 t _x37 h1 _x32 h2
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h5 : ¬ p false 3 6 := fun t => c148 h _x3 _x1 _x7 h4 _x20 t
  have h6 : p true 3 6 := Classical.byContradiction (fun t => c18 h h5 t)
  have h7 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h8 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h9 : ¬ p true 2 6 := fun t => c807 h _x32 h1 _x37 h8 h7 t
  have h10 : ¬ p true 0 6 := fun t => c621 h t h0 h8 _x37 h1 _x32
  have h11 : ¬ p true 0 1 := fun t => c539 h h0 t _x32 h6 _x37 h8
  have h12 : ¬ p true 1 2 := fun t => c771 h _x32 t h7 h8 _x37 h6
  have h13 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h9)
  have h14 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h10)
  have h15 : ¬ p false 3 4 := fun t => c152 h _x3 _x1 _x7 h13 _x20 t
  have h16 : p false 2 3 := Classical.byContradiction (fun t => c1663 h _x8 t h15 h5 _x5 _x14 _x19 _x21)
  have h17 : ¬ p false 1 4 := fun t => c234 h h14 _x3 h16 _x7 t _x20
  have h18 : p true 1 4 := Classical.byContradiction (fun t => c9 h h17 t)
  have h19 : ¬ p true 0 3 := fun t => c579 h h0 t h6 _x32 h18 h8
  have h20 : ¬ p true 2 3 := fun t => c843 h _x32 h18 h8 h7 t h6
  exact c955 h h11 h19 h3 h10 h12 h20 _x34 h9
theorem c4577 (_x10 : p false 1 5) (_x7 : p false 1 2) (_x14 : ¬ p false 2 5) (_x37 : p true 3 4) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h1 : ¬ p true 2 4 := fun t => c4534 h t _x37 _x4 _x3 _x2 _x1
  have h2 : ¬ p false 1 3 := fun t => c4564 h t _x37 _x4 _x3 _x2 _x1
  have h3 : ¬ p true 4 6 := fun t => c4572 h t _x7 _x14 _x37 _x4 _x3 _x2 _x1
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h1)
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h3)
  have h6 : ¬ p false 3 6 := fun t => c148 h _x3 _x1 _x7 h4 h5 t
  have h7 : ¬ p false 1 6 := fun t => c4575 h t h6 h3 _x7 _x14 h2 h1 _x37 h0 _x4 _x3 _x2
  have h8 : p true 1 6 := Classical.byContradiction (fun t => c11 h h7 t)
  have h9 : ¬ p false 3 5 := fun t => c126 h _x4 _x3 t _x10 _x7 h4
  have h10 : ¬ p false 5 6 := fun t => c436 h _x4 _x2 _x7 _x10 t h5
  have h11 : p false 4 5 := Classical.byContradiction (fun t => c4576 h t h10 h8 h5 _x7 _x14 h2 h1 _x37 h0 _x3 _x1)
  have h12 : ¬ p false 2 3 := fun t => c116 h _x4 _x3 t _x7 _x10 h11
  have h13 : ¬ p false 3 4 := fun t => c80 h _x3 _x2 _x7 _x10 h11 t
  have h14 : ¬ p false 0 6 := fun t => c434 h t _x2 _x7 _x10 h11 h5
  have h15 : ¬ p false 2 6 := fun t => c412 h _x2 _x1 _x10 h11 h5 t
  exact c1715 h h2 h12 h13 h9 h14 h7 h15 h10
theorem c4578 (_x19 : ¬ p false 4 5) (_x10 : ¬ p false 1 5) (_x32 : p true 1 6) (_x20 : p false 4 6) (_x7 : p false 1 2) (_x14 : ¬ p false 2 5) (_x8 : ¬ p false 1 3) (_x34 : ¬ p true 2 4) (_x37 : p true 3 4) (_x5 : ¬ p false 0 5) (_x3 : p false 0 3) (_x1 : p false 0 1) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h2 : ¬ p false 3 6 := fun t => c148 h _x3 _x1 _x7 h1 _x20 t
  have h3 : p true 3 6 := Classical.byContradiction (fun t => c18 h h2 t)
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h5 : p true 1 3 := Classical.byContradiction (fun t => c8 h _x8 t)
  have h6 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h7 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h8 : ¬ p true 2 6 := fun t => c807 h _x32 h5 _x37 h7 h4 t
  have h9 : ¬ p true 0 6 := fun t => c621 h t h6 h7 _x37 h5 _x32
  have h10 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h8)
  have h11 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h9)
  have h12 : ¬ p false 3 4 := fun t => c152 h _x3 _x1 _x7 h10 _x20 t
  have h13 : p false 2 3 := Classical.byContradiction (fun t => c1666 h _x8 t h12 h2 _x5 _x10 _x14 _x19)
  have h14 : ¬ p false 1 4 := fun t => c234 h h11 _x3 h13 _x7 t _x20
  have h15 : p true 1 4 := Classical.byContradiction (fun t => c9 h h14 t)
  have h16 : ¬ p true 0 3 := fun t => c579 h h6 t h3 _x32 h15 h7
  have h17 : ¬ p true 2 3 := fun t => c843 h _x32 h15 h7 h4 t h3
  exact c4555 h h3 h15 h17 h16 _x32 h0 h7 h4 _x34 _x37 h6
theorem c4579 (_x15 : ¬ p false 2 6) (_x17 : ¬ p false 3 5) (_x10 : ¬ p false 1 5) (_x11 : ¬ p false 1 6) (_x18 : ¬ p false 3 6) (_x41 : ¬ p true 4 6) (_x7 : p false 1 2) (_x14 : ¬ p false 2 5) (_x29 : p true 1 3) (_x34 : ¬ p true 2 4) (_x37 : p true 3 4) (_x5 : ¬ p false 0 5) (_x3 : p false 0 3) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h1 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h2 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h5 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h6 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c1886 h _x5 _x10 _x14 _x17 t _x11 _x15 _x18)
  have h8 : ¬ p true 0 1 := fun t => c283 h h5 t _x29 h2 h6 h4
  have h9 : ¬ p true 1 4 := fun t => c841 h h0 t _x37 h2 h6 h4
  have h10 : ¬ p true 0 2 := fun t => c343 h h5 t h6 h2 _x29 h0
  have h11 : ¬ p true 4 5 := fun t => c807 h h1 _x29 _x37 t h4 h6
  have h12 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h9)
  have h13 : ¬ p true 2 3 := fun t => c3475 h h10 h8 h0 t h9 _x41 h11 h1 _x29 _x34 h6 h4
  have h14 : ¬ p false 2 3 := fun t => c234 h h7 _x3 t _x7 h12 h3
  exact c12 h h14 h13
theorem c4580 (_x7 : p false 1 2) (_x14 : ¬ p false 2 5) (_x37 : p true 3 4) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : ¬ p false 1 3 := fun t => c4564 h t _x37 _x4 _x3 _x2 _x1
  have h2 : p true 1 3 := Classical.byContradiction (fun t => c8 h h1 t)
  have h3 : ¬ p true 2 4 := fun t => c4534 h t _x37 _x4 _x3 _x2 _x1
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h3)
  have h5 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h6 : p true 0 5 := Classical.byContradiction (fun t => c5 h h5 t)
  have h7 : ¬ p true 4 6 := fun t => c4572 h t _x7 _x14 _x37 _x4 _x3 _x2 _x1
  have h8 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h7)
  have h9 : ¬ p false 3 6 := fun t => c148 h _x3 _x1 _x7 h4 h8 t
  have h10 : p true 3 6 := Classical.byContradiction (fun t => c18 h h9 t)
  have h11 : ¬ p false 1 6 := fun t => c4575 h t h9 h7 _x7 _x14 h1 h3 _x37 h5 _x4 _x3 _x2
  have h12 : p true 1 6 := Classical.byContradiction (fun t => c11 h h11 t)
  have h13 : ¬ p false 1 5 := fun t => c4577 h t _x7 _x14 _x37 _x4 _x3 _x2 _x1
  have h14 : p true 1 5 := Classical.byContradiction (fun t => c10 h h13 t)
  have h15 : ¬ p true 0 4 := fun t => c601 h h6 t _x37 h10 h12 h14
  have h16 : p false 4 5 := Classical.byContradiction (fun t => c4578 h t h13 h12 h8 _x7 _x14 h1 h3 _x37 h5 _x3 _x1)
  have h17 : ¬ p false 3 5 := fun t => c28 h _x3 _x1 _x7 h4 h16 t
  have h18 : p false 2 6 := Classical.byContradiction (fun t => c4579 h t h17 h13 h11 h9 h7 _x7 _x14 h2 h3 _x37 h5 _x3)
  have h19 : ¬ p false 5 6 := fun t => c392 h _x4 _x1 _x7 h18 t h16
  have h20 : ¬ p false 3 4 := fun t => c152 h _x3 _x1 _x7 h18 h8 t
  have h21 : p true 5 6 := Classical.byContradiction (fun t => c21 h h19 t)
  have h22 : p false 2 3 := Classical.byContradiction (fun t => c1665 h h1 t h20 h9 h5 h13 _x14 h19)
  have h23 : ¬ p false 1 4 := fun t => c174 h _x3 _x1 t h8 h18 h22
  have h24 : p true 1 4 := Classical.byContradiction (fun t => c9 h h23 t)
  have h25 : ¬ p true 1 2 := fun t => c775 h h24 t h0 h21 h10 _x37
  have h26 : ¬ p true 2 3 := fun t => c835 h h12 h24 _x37 t h0 h21
  have h27 : ¬ p true 0 3 := fun t => c565 h h6 t _x37 h24 h12 h21
  have h28 : ¬ p true 0 1 := fun t => c517 h h6 t h24 _x37 h10 h21
  exact c4553 h h24 h25 h15 h28 h10 h26 h27 h14 h0 h3 _x37 h6
theorem c4581 (_x41 : p true 4 6) (_x11 : p false 1 6) (_x14 : ¬ p false 2 5) (_x37 : p true 3 4) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 1 3 := fun t => c4564 h t _x37 _x4 _x3 _x2 _x1
  have h1 : p true 1 3 := Classical.byContradiction (fun t => c8 h h0 t)
  have h2 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h3 : p true 0 5 := Classical.byContradiction (fun t => c5 h h2 t)
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h5 : ¬ p false 1 2 := fun t => c4580 h t _x14 _x37 _x4 _x3 _x2 _x1
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h h5 t)
  have h7 : ¬ p true 0 4 := fun t => c139 h h3 t _x37 h1 h6 h4
  have h8 : ¬ p true 2 4 := fun t => c4534 h t _x37 _x4 _x3 _x2 _x1
  have h9 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h8)
  have h10 : ¬ p true 5 6 := fun t => c777 h h1 h6 h4 t _x41 _x37
  have h11 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h10)
  have h12 : ¬ p false 4 5 := fun t => c428 h _x2 _x1 _x11 h11 t h9
  have h13 : p true 4 5 := Classical.byContradiction (fun t => c19 h h12 t)
  have h14 : ¬ p true 3 6 := fun t => c773 h h1 h6 h4 h13 _x41 t
  have h15 : ¬ p true 0 2 := fun t => c71 h h3 t h6 h1 _x37 h13
  have h16 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h14)
  have h17 : ¬ p false 3 4 := fun t => c184 h _x2 _x1 _x11 h16 t h9
  have h18 : ¬ p false 1 4 := fun t => c212 h _x3 _x2 h9 t _x11 h16
  have h19 : ¬ p false 2 3 := fun t => c182 h _x4 _x1 _x11 h16 t h9
  have h20 : p true 1 4 := Classical.byContradiction (fun t => c9 h h18 t)
  have h21 : p true 2 3 := Classical.byContradiction (fun t => c12 h h19 t)
  have h22 : ¬ p true 0 1 := fun t => c51 h h3 t h20 _x37 h21 h4
  have h23 : ¬ p true 0 3 := fun t => c123 h h3 t _x37 h20 h6 h4
  have h24 : ¬ p true 1 6 := fun t => c795 h t h1 h21 h4 h13 _x41
  have h25 : p true 2 6 := Classical.byContradiction (fun t => c1160 h h22 h15 h23 h7 h24 t h14 h10)
  have h26 : ¬ p true 1 5 := fun t => c809 h t h1 _x37 _x41 h25 h4
  have h27 : ¬ p true 3 5 := fun t => c813 h h20 h1 t h4 h25 _x41
  have h28 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h26)
  have h29 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h27)
  exact c3580 h _x11 h18 h28 h19 h17 h11 h29 h9 h5 _x4 _x3 _x2 _x1
theorem c4582 (_x19 : ¬ p false 4 5) (_x21 : ¬ p false 5 6) (_x41 : ¬ p true 4 6) (_x11 : p false 1 6) (_x28 : p true 1 2) (_x14 : ¬ p false 2 5) (_x8 : ¬ p false 1 3) (_x13 : p false 2 4) (_x37 : p true 3 4) (_x5 : ¬ p false 0 5) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h2 : ¬ p false 2 3 := fun t => c186 h _x3 _x1 _x11 h1 _x13 t
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c12 h h2 t)
  have h4 : p true 1 3 := Classical.byContradiction (fun t => c8 h _x8 t)
  have h5 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h6 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h7 : ¬ p true 0 4 := fun t => c139 h h5 t _x37 h4 _x28 h6
  have h8 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h9 : ¬ p true 2 6 := fun t => c789 h h4 _x28 t h0 h8 _x37
  have h10 : ¬ p true 1 6 := fun t => c743 h t _x28 h3 _x37 h8 h0
  have h11 : ¬ p true 0 2 := fun t => c71 h h5 t _x28 h4 _x37 h8
  have h12 : ¬ p true 0 1 := fun t => c23 h h5 t _x28 h3 _x37 h8
  have h13 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h9)
  have h14 : ¬ p false 3 4 := fun t => c180 h _x3 _x1 _x11 h13 _x13 t
  have h15 : p false 3 6 := Classical.byContradiction (fun t => c1663 h _x8 h2 h14 t _x5 _x14 _x19 _x21)
  have h16 : ¬ p false 1 4 := fun t => c212 h _x3 _x2 _x13 t _x11 h15
  have h17 : p true 1 4 := Classical.byContradiction (fun t => c9 h h16 t)
  have h18 : ¬ p true 0 3 := fun t => c123 h h5 t _x37 h17 _x28 h6
  exact c2724 h h0 _x41 _x37 _x28 h10 h18 h7 h17 h11 h3 h12 h4 h8
theorem c4583 (_x10 : p false 1 5) (_x11 : p false 1 6) (_x14 : ¬ p false 2 5) (_x37 : p true 3 4) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p true 4 6 := fun t => c4581 h t _x11 _x14 _x37 _x4 _x3 _x2 _x1
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h0)
  have h2 : ¬ p false 1 2 := fun t => c4580 h t _x14 _x37 _x4 _x3 _x2 _x1
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h h2 t)
  have h4 : ¬ p false 1 3 := fun t => c4564 h t _x37 _x4 _x3 _x2 _x1
  have h5 : p true 1 3 := Classical.byContradiction (fun t => c8 h h4 t)
  have h6 : ¬ p true 2 4 := fun t => c4534 h t _x37 _x4 _x3 _x2 _x1
  have h7 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h6)
  have h8 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h9 : p true 0 5 := Classical.byContradiction (fun t => c5 h h8 t)
  have h10 : ¬ p false 5 6 := fun t => c416 h _x2 _x1 _x10 t h1 h7
  have h11 : ¬ p false 3 5 := fun t => c572 h _x4 _x3 t _x10 _x11 h1
  have h12 : p true 3 5 := Classical.byContradiction (fun t => c17 h h11 t)
  have h13 : p false 4 5 := Classical.byContradiction (fun t => c4582 h t h10 h0 _x11 h3 _x14 h4 h7 _x37 h8 _x3 _x2 _x1)
  have h14 : ¬ p false 2 6 := fun t => c460 h _x4 _x2 t _x11 _x10 h13
  have h15 : ¬ p false 0 6 := fun t => c446 h t _x2 h7 h13 _x10 _x11
  have h16 : p true 2 6 := Classical.byContradiction (fun t => c15 h h14 t)
  have h17 : p true 0 6 := Classical.byContradiction (fun t => c6 h h15 t)
  exact c379 h h17 h9 h12 h5 h3 h16
theorem c4584 (_x36 : p true 2 6) (_x22 : ¬ p true 0 1) (_x40 : p true 4 5) (_x31 : p true 1 5) (_x33 : p true 2 3) (_x41 : ¬ p true 4 6) (_x11 : p false 1 6) (_x28 : p true 1 2) (_x35 : p true 2 5) (_x29 : p true 1 3) (_x13 : p false 2 4) (_x37 : p true 3 4) (_x3 : p false 0 3) (_x2 : p false 0 2) : False := by
  have h0 : ¬ p true 5 6 := fun t => c789 h _x29 _x28 _x36 t _x40 _x37
  have h1 : ¬ p true 3 6 := fun t => c779 h _x31 _x28 _x36 t _x37 _x40
  have h2 : ¬ p true 1 6 := fun t => c807 h t _x29 _x37 _x40 _x35 _x36
  have h3 : ¬ p true 1 4 := fun t => c3472 h _x22 _x37 _x28 _x31 _x33 h1 _x41 t _x40 h2 _x29 h0 _x35
  have h4 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h1)
  have h5 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h3)
  exact c212 h _x3 _x2 _x13 h5 _x11 h4
theorem c4585 (_x32 : ¬ p true 1 6) (_x24 : ¬ p true 0 3) (_x30 : p true 1 4) (_x36 : ¬ p true 2 6) (_x22 : ¬ p true 0 1) (_x23 : ¬ p true 0 2) (_x40 : p true 4 5) (_x31 : p true 1 5) (_x33 : p true 2 3) (_x41 : ¬ p true 4 6) (_x25 : ¬ p true 0 4) (_x28 : p true 1 2) (_x35 : p true 2 5) (_x29 : p true 1 3) (_x37 : p true 3 4) : False := by
  have h0 : p true 5 6 := Classical.byContradiction (fun t => c1159 h _x22 _x23 _x24 _x25 _x32 _x36 _x41 t)
  exact c3737 h _x22 _x40 _x33 _x31 _x37 _x30 _x32 _x29 _x41 h0 _x36 _x35 _x28
theorem c4586 (_x24 : ¬ p true 0 3) (_x30 : p true 1 4) (_x37 : p true 3 4) (_x36 : ¬ p true 2 6) (_x22 : ¬ p true 0 1) (_x23 : ¬ p true 0 2) (_x40 : p true 4 5) (_x31 : p true 1 5) (_x33 : p true 2 3) (_x41 : ¬ p true 4 6) (_x25 : ¬ p true 0 4) (_x28 : p true 1 2) (_x35 : p true 2 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 6 := Classical.byContradiction (fun t => c4585 h t _x24 _x30 _x36 _x22 _x23 _x40 _x31 _x33 _x41 _x25 _x28 _x35 _x29 _x37)
  have h1 : ¬ p true 5 6 := fun t => c743 h h0 _x28 _x33 _x37 _x40 t
  exact c3683 h _x40 _x22 _x33 _x30 _x37 _x31 _x41 h0 _x29 h1 _x36 _x35 _x28
theorem c4587 (_x19 : ¬ p false 4 5) (_x10 : ¬ p false 1 5) (_x41 : ¬ p true 4 6) (_x11 : p false 1 6) (_x28 : p true 1 2) (_x14 : ¬ p false 2 5) (_x8 : ¬ p false 1 3) (_x13 : p false 2 4) (_x37 : p true 3 4) (_x5 : ¬ p false 0 5) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h2 : ¬ p false 2 3 := fun t => c186 h _x3 _x1 _x11 h1 _x13 t
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c12 h h2 t)
  have h4 : p true 1 3 := Classical.byContradiction (fun t => c8 h _x8 t)
  have h5 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h6 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h7 : ¬ p true 0 4 := fun t => c139 h h5 t _x37 h4 _x28 h6
  have h8 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h9 : ¬ p true 0 2 := fun t => c71 h h5 t _x28 h4 _x37 h8
  have h10 : ¬ p true 0 1 := fun t => c23 h h5 t _x28 h3 _x37 h8
  have h11 : ¬ p true 2 6 := fun t => c4584 h t h10 h8 h0 h3 _x41 _x11 _x28 h6 h4 _x13 _x37 _x3 _x2
  have h12 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h11)
  have h13 : ¬ p false 3 4 := fun t => c180 h _x3 _x1 _x11 h12 _x13 t
  have h14 : p false 3 6 := Classical.byContradiction (fun t => c1666 h _x8 h2 h13 t _x5 _x10 _x14 _x19)
  have h15 : ¬ p false 1 4 := fun t => c212 h _x3 _x2 _x13 t _x11 h14
  have h16 : p true 1 4 := Classical.byContradiction (fun t => c9 h h15 t)
  have h17 : ¬ p true 0 3 := fun t => c123 h h5 t _x37 h16 _x28 h6
  exact c4586 h h17 h16 _x37 h11 h10 h9 h8 h0 h3 _x41 h7 _x28 h6 h4
theorem c4588 (_x18 : ¬ p false 3 6) (_x21 : ¬ p false 5 6) (_x10 : ¬ p false 1 5) (_x41 : ¬ p true 4 6) (_x11 : p false 1 6) (_x28 : p true 1 2) (_x14 : ¬ p false 2 5) (_x8 : ¬ p false 1 3) (_x34 : ¬ p true 2 4) (_x37 : p true 3 4) (_x5 : ¬ p false 0 5) (_x3 : p false 0 3) (_x1 : p false 0 1) : False := by
  have h0 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h4 : ¬ p false 2 3 := fun t => c186 h _x3 _x1 _x11 h3 h2 t
  have h5 : p true 2 3 := Classical.byContradiction (fun t => c12 h h4 t)
  have h6 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h7 : p true 1 3 := Classical.byContradiction (fun t => c8 h _x8 t)
  have h8 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h9 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h10 : p false 3 4 := Classical.byContradiction (fun t => c1665 h _x8 h4 t _x18 _x5 _x10 _x14 _x21)
  have h11 : ¬ p true 1 4 := fun t => c775 h t _x28 h6 h0 h9 _x37
  have h12 : ¬ p true 0 2 := fun t => c313 h h8 t _x28 h7 h9 h0
  have h13 : ¬ p true 0 1 := fun t => c265 h h8 t _x28 h5 h9 h0
  have h14 : ¬ p false 2 6 := fun t => c180 h _x3 _x1 _x11 t h2 h10
  have h15 : p true 2 6 := Classical.byContradiction (fun t => c15 h h14 t)
  have h16 : ¬ p true 4 5 := fun t => c789 h h7 _x28 h15 h0 t _x37
  exact c3519 h h12 h13 h1 h16 _x41 h11 h5 h7 h0 _x34 h15 h6 _x28
theorem c4589 (_x11 : p false 1 6) (_x14 : ¬ p false 2 5) (_x37 : p true 3 4) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 1 2 := fun t => c4580 h t _x14 _x37 _x4 _x3 _x2 _x1
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h h0 t)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : ¬ p false 1 3 := fun t => c4564 h t _x37 _x4 _x3 _x2 _x1
  have h4 : ¬ p true 2 4 := fun t => c4534 h t _x37 _x4 _x3 _x2 _x1
  have h5 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h4)
  have h6 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h7 : p true 0 5 := Classical.byContradiction (fun t => c5 h h6 t)
  have h8 : ¬ p true 4 6 := fun t => c4581 h t _x11 _x14 _x37 _x4 _x3 _x2 _x1
  have h9 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h8)
  have h10 : ¬ p false 2 3 := fun t => c186 h _x3 _x1 _x11 h9 h5 t
  have h11 : p true 2 3 := Classical.byContradiction (fun t => c12 h h10 t)
  have h12 : ¬ p false 1 5 := fun t => c4583 h t _x11 _x14 _x37 _x4 _x3 _x2 _x1
  have h13 : p false 4 5 := Classical.byContradiction (fun t => c4587 h t h12 h8 _x11 h1 _x14 h3 h5 _x37 h6 _x3 _x2 _x1)
  have h14 : ¬ p false 3 5 := fun t => c544 h _x3 _x1 _x11 h9 h13 t
  have h15 : ¬ p false 5 6 := fun t => c428 h _x2 _x1 _x11 t h13 h5
  have h16 : p true 3 5 := Classical.byContradiction (fun t => c17 h h14 t)
  have h17 : p true 5 6 := Classical.byContradiction (fun t => c21 h h15 t)
  have h18 : p false 3 6 := Classical.byContradiction (fun t => c4588 h t h15 h12 h8 _x11 h1 _x14 h3 h4 _x37 h6 _x3 _x1)
  have h19 : ¬ p false 1 4 := fun t => c212 h _x3 _x2 h5 t _x11 h18
  have h20 : p true 1 4 := Classical.byContradiction (fun t => c9 h h19 t)
  have h21 : ¬ p true 0 2 := fun t => c75 h h7 t h1 h20 _x37 h16
  have h22 : ¬ p true 0 1 := fun t => c51 h h7 t h20 _x37 h11 h2
  have h23 : ¬ p true 0 3 := fun t => c123 h h7 t _x37 h20 h1 h2
  have h24 : ¬ p true 2 6 := fun t => c787 h h20 h1 t h17 h16 _x37
  have h25 : ¬ p true 3 6 := fun t => c775 h h20 h1 h2 h17 t _x37
  have h26 : ¬ p true 1 6 := fun t => c835 h t h20 _x37 h11 h2 h17
  exact c4442 h h11 h21 h23 h24 h25 h20 h22 h26 h1 h17 h16 h7
theorem c4590 (_x41 : p true 4 6) (_x14 : ¬ p false 2 5) (_x37 : p true 3 4) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 1 6 := fun t => c4589 h t _x14 _x37 _x4 _x3 _x2 _x1
  have h1 : p true 1 6 := Classical.byContradiction (fun t => c11 h h0 t)
  have h2 : ¬ p false 1 2 := fun t => c4580 h t _x14 _x37 _x4 _x3 _x2 _x1
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h h2 t)
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h5 : ¬ p false 1 3 := fun t => c4564 h t _x37 _x4 _x3 _x2 _x1
  have h6 : p true 1 3 := Classical.byContradiction (fun t => c8 h h5 t)
  have h7 : ¬ p true 2 4 := fun t => c4534 h t _x37 _x4 _x3 _x2 _x1
  have h8 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h7)
  have h9 : ¬ p true 5 6 := fun t => c777 h h6 h3 h4 t _x41 _x37
  have h10 : ¬ p true 3 5 := fun t => c767 h h1 h3 h4 t _x37 _x41
  have h11 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h9)
  have h12 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h10)
  have h13 : ¬ p false 2 6 := fun t => c696 h _x4 _x3 h12 h11 t h8
  have h14 : p true 2 6 := Classical.byContradiction (fun t => c15 h h13 t)
  have h15 : ¬ p true 1 5 := fun t => c809 h t h6 _x37 _x41 h14 h4
  have h16 : ¬ p true 4 5 := fun t => c807 h h1 h6 _x37 t h4 h14
  have h17 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h15)
  have h18 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h16)
  have h19 : ¬ p false 2 3 := fun t => c62 h _x4 _x1 h17 h12 t h8
  have h20 : ¬ p false 1 4 := fun t => c92 h _x3 _x2 h8 t h17 h12
  have h21 : ¬ p false 3 6 := fun t => c640 h _x3 _x2 h8 h18 h11 t
  have h22 : p true 2 3 := Classical.byContradiction (fun t => c12 h h19 t)
  have h23 : p true 1 4 := Classical.byContradiction (fun t => c9 h h20 t)
  have h24 : p true 3 6 := Classical.byContradiction (fun t => c18 h h21 t)
  exact c4035 h h22 h23 h6 _x37 h24 h10 h3 h14 h1 _x41 h9
theorem c4591 (_x19 : ¬ p false 4 5) (_x21 : ¬ p false 5 6) (_x20 : p false 4 6) (_x11 : ¬ p false 1 6) (_x7 : ¬ p false 1 2) (_x14 : ¬ p false 2 5) (_x8 : ¬ p false 1 3) (_x37 : p true 3 4) (_x5 : ¬ p false 0 5) (_x3 : p false 0 3) (_x1 : p false 0 1) : False := by
  have h0 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h1 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : p true 1 3 := Classical.byContradiction (fun t => c8 h _x8 t)
  have h4 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h5 : p false 1 4 := Classical.byContradiction (fun t => c1314 h _x7 _x8 t _x11 _x5 _x14 _x19 _x21)
  have h6 : ¬ p true 2 6 := fun t => c789 h h3 h2 t h0 h4 _x37
  have h7 : ¬ p true 2 3 := fun t => c743 h h1 h2 t _x37 h4 h0
  have h8 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h6)
  have h9 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h7)
  exact c174 h _x3 _x1 h5 _x20 h8 h9
theorem c4592 (_x10 : p false 1 5) (_x41 : ¬ p true 4 6) (_x11 : ¬ p false 1 6) (_x7 : ¬ p false 1 2) (_x14 : ¬ p false 2 5) (_x8 : ¬ p false 1 3) (_x34 : ¬ p true 2 4) (_x37 : p true 3 4) (_x5 : ¬ p false 0 5) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h1 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h4 : p true 1 3 := Classical.byContradiction (fun t => c8 h _x8 t)
  have h5 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h6 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h7 : ¬ p false 5 6 := fun t => c416 h _x2 _x1 _x10 t h0 h5
  have h8 : p true 5 6 := Classical.byContradiction (fun t => c21 h h7 t)
  have h9 : p false 4 5 := Classical.byContradiction (fun t => c4591 h t h7 h0 _x11 _x7 _x14 _x8 _x37 _x5 _x3 _x1)
  have h10 : ¬ p false 2 3 := fun t => c66 h _x3 _x1 _x10 h9 h5 t
  have h11 : ¬ p false 2 6 := fun t => c412 h _x2 _x1 _x10 h9 h0 t
  have h12 : ¬ p false 3 6 := fun t => c532 h _x3 _x1 _x10 h9 h0 t
  have h13 : p true 2 3 := Classical.byContradiction (fun t => c12 h h10 t)
  have h14 : p true 2 6 := Classical.byContradiction (fun t => c15 h h11 t)
  have h15 : p true 3 6 := Classical.byContradiction (fun t => c18 h h12 t)
  have h16 : ¬ p true 0 1 := fun t => c303 h h6 t h1 h15 h13 h3
  have h17 : ¬ p true 4 5 := fun t => c743 h h1 h2 h13 _x37 t h8
  have h18 : ¬ p true 1 4 := fun t => c835 h h1 t _x37 h13 h3 h8
  have h19 : ¬ p true 0 2 := fun t => c325 h h6 t h13 h4 h1 h8
  exact c3539 h h19 h16 _x41 h17 h18 h13 h1 h4 h8 _x34 h14 h3 h2
theorem c4593 (_x19 : ¬ p false 4 5) (_x20 : p false 4 6) (_x11 : ¬ p false 1 6) (_x7 : ¬ p false 1 2) (_x14 : ¬ p false 2 5) (_x8 : ¬ p false 1 3) (_x13 : p false 2 4) (_x37 : p true 3 4) (_x5 : ¬ p false 0 5) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : p true 1 3 := Classical.byContradiction (fun t => c8 h _x8 t)
  have h4 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h5 : p false 5 6 := Classical.byContradiction (fun t => c4591 h _x19 t _x20 _x11 _x7 _x14 _x8 _x37 _x5 _x3 _x1)
  have h6 : ¬ p true 3 6 := fun t => c771 h h0 h1 h2 h4 _x37 t
  have h7 : ¬ p true 2 6 := fun t => c807 h h0 h3 _x37 h4 h2 t
  have h8 : ¬ p false 3 5 := fun t => c644 h _x3 _x2 _x13 _x20 h5 t
  have h9 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h6)
  have h10 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h7)
  have h11 : p false 1 4 := Classical.byContradiction (fun t => c1316 h _x7 _x8 t _x11 _x5 _x14 h8 _x19)
  exact c168 h _x3 _x1 h11 _x13 h10 h9
theorem c4594 (_x39 : p true 3 6) (_x33 : p true 2 3) (_x36 : p true 2 6) (_x31 : p true 1 5) (_x41 : ¬ p true 4 6) (_x32 : p true 1 6) (_x35 : p true 2 5) (_x29 : p true 1 3) (_x34 : ¬ p true 2 4) (_x37 : p true 3 4) (_x26 : p true 0 5) : False := by
  have h0 : ¬ p true 0 6 := fun t => c377 h t _x26 _x35 _x33 _x29 _x32
  have h1 : ¬ p true 0 3 := fun t => c353 h _x26 t _x29 _x32 _x36 _x35
  have h2 : ¬ p true 4 5 := fun t => c807 h _x32 _x29 _x37 t _x35 _x36
  have h3 : ¬ p true 0 2 := fun t => c329 h _x26 t _x33 _x39 _x32 _x31
  have h4 : ¬ p true 0 1 := fun t => c283 h _x26 t _x29 _x39 _x36 _x35
  have h5 : ¬ p true 1 4 := fun t => c841 h _x31 t _x37 _x39 _x36 _x35
  exact c1054 h h4 h3 h1 h0 h5 _x34 h2 _x41
theorem c4595 (_x33 : p true 2 3) (_x36 : p true 2 6) (_x19 : p false 4 5) (_x31 : p true 1 5) (_x41 : ¬ p true 4 6) (_x32 : p true 1 6) (_x28 : p true 1 2) (_x35 : p true 2 5) (_x29 : p true 1 3) (_x34 : ¬ p true 2 4) (_x37 : p true 3 4) (_x26 : p true 0 5) (_x3 : p false 0 3) (_x2 : p false 0 2) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : ¬ p true 0 6 := fun t => c377 h t _x26 _x35 _x33 _x29 _x32
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h1)
  have h3 : ¬ p true 3 6 := fun t => c4594 h t _x33 _x36 _x31 _x41 _x32 _x35 _x29 _x34 _x37 _x26
  have h4 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h3)
  have h5 : ¬ p false 3 5 := fun t => c638 h h2 _x2 h0 _x19 t h4
  have h6 : ¬ p false 5 6 := fun t => c640 h _x3 _x2 h0 _x19 t h4
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c17 h h5 t)
  have h8 : p true 5 6 := Classical.byContradiction (fun t => c21 h h6 t)
  exact c3555 h _x37 _x33 _x32 _x29 h8 h7 _x34 _x36 _x35 _x28
theorem c4596 (_x39 : p true 3 6) (_x24 : ¬ p true 0 3) (_x40 : ¬ p true 4 5) (_x36 : p true 2 6) (_x31 : p true 1 5) (_x41 : ¬ p true 4 6) (_x28 : p true 1 2) (_x35 : p true 2 5) (_x29 : p true 1 3) (_x34 : ¬ p true 2 4) (_x37 : p true 3 4) (_x26 : p true 0 5) : False := by
  have h0 : ¬ p true 0 6 := fun t => c375 h t _x26 _x35 _x28 _x29 _x39
  have h1 : ¬ p true 0 1 := fun t => c283 h _x26 t _x29 _x39 _x36 _x35
  have h2 : ¬ p true 1 4 := fun t => c841 h _x31 t _x37 _x39 _x36 _x35
  have h3 : ¬ p true 0 2 := fun t => c343 h _x26 t _x36 _x39 _x29 _x31
  exact c1054 h h1 h3 _x24 h0 h2 _x34 _x40 _x41
theorem c4597 (_x36 : p true 2 6) (_x19 : p false 4 5) (_x31 : p true 1 5) (_x41 : ¬ p true 4 6) (_x32 : p true 1 6) (_x28 : p true 1 2) (_x35 : p true 2 5) (_x29 : p true 1 3) (_x34 : ¬ p true 2 4) (_x37 : p true 3 4) (_x26 : p true 0 5) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h1 : ¬ p true 0 4 := fun t => c139 h _x26 t _x37 _x29 _x28 _x35
  have h2 : ¬ p true 4 5 := fun t => c807 h _x32 _x29 _x37 t _x35 _x36
  have h3 : ¬ p true 0 3 := fun t => c353 h _x26 t _x29 _x32 _x36 _x35
  have h4 : ¬ p true 2 3 := fun t => c4595 h t _x36 _x19 _x31 _x41 _x32 _x28 _x35 _x29 _x34 _x37 _x26 _x3 _x2
  have h5 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h4)
  have h6 : ¬ p true 3 6 := fun t => c4596 h t h3 h2 _x36 _x31 _x41 _x28 _x35 _x29 _x34 _x37 _x26
  have h7 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h6)
  have h8 : p true 3 5 := Classical.byContradiction (fun t => c1643 h h3 h4 t h6 h1 _x34 h2 _x41)
  have h9 : ¬ p false 1 4 := fun t => c176 h _x2 _x1 t h0 h7 h5
  have h10 : ¬ p true 1 4 := fun t => c839 h _x32 t _x37 h8 _x35 _x36
  exact c9 h h9 h10
theorem c4598 (_x12 : ¬ p false 2 3) (_x27 : ¬ p true 0 6) (_x18 : ¬ p false 3 6) (_x15 : p false 2 6) (_x19 : p false 4 5) (_x10 : ¬ p false 1 5) (_x41 : ¬ p true 4 6) (_x11 : ¬ p false 1 6) (_x7 : ¬ p false 1 2) (_x35 : p true 2 5) (_x34 : ¬ p true 2 4) (_x37 : p true 3 4) (_x26 : p true 0 5) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h3 : ¬ p false 3 5 := fun t => c664 h _x3 _x2 _x15 h2 _x19 t
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h h3 t)
  have h5 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h6 : ¬ p true 0 2 := fun t => c319 h _x26 t h0 h1 h5 h4
  have h7 : ¬ p true 4 5 := fun t => c771 h h1 h0 _x35 t _x37 h5
  have h8 : ¬ p true 0 3 := fun t => c367 h _x26 t h5 h1 h0 _x35
  have h9 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h10 : ¬ p true 0 1 := fun t => c303 h _x26 t h1 h5 h9 _x35
  have h11 : p true 1 4 := Classical.byContradiction (fun t => c1054 h h10 h6 h8 _x27 t _x34 h7 _x41)
  have h12 : ¬ p true 5 6 := fun t => c775 h h11 h0 _x35 t h5 _x37
  have h13 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h12)
  have h14 : ¬ p false 3 4 := fun t => c668 h _x3 _x2 _x15 h13 _x19 t
  have h15 : ¬ p false 1 4 := fun t => c400 h _x2 _x1 t _x19 h13 _x15
  exact c1212 h _x7 h15 _x10 _x11 _x12 h14 h3 _x18
theorem c4599 (_x12 : p false 2 3) (_x17 : ¬ p false 3 5) (_x15 : p false 2 6) (_x19 : p false 4 5) (_x20 : p false 4 6) (_x11 : ¬ p false 1 6) (_x7 : ¬ p false 1 2) (_x14 : ¬ p false 2 5) (_x8 : ¬ p false 1 3) (_x5 : ¬ p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 1 4 := fun t => c174 h _x3 _x1 t _x20 _x15 _x12
  have h1 : ¬ p false 5 6 := fun t => c680 h _x4 _x3 _x12 _x15 t _x19
  exact c1315 h _x7 _x8 h0 _x11 _x5 _x14 _x17 h1
theorem c4600 (_x14 : ¬ p false 2 5) (_x37 : p true 3 4) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 1 3 := fun t => c4564 h t _x37 _x4 _x3 _x2 _x1
  have h1 : p true 1 3 := Classical.byContradiction (fun t => c8 h h0 t)
  have h2 : ¬ p true 2 4 := fun t => c4534 h t _x37 _x4 _x3 _x2 _x1
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h2)
  have h4 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h5 : p true 0 5 := Classical.byContradiction (fun t => c5 h h4 t)
  have h6 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h7 : ¬ p false 1 2 := fun t => c4580 h t _x14 _x37 _x4 _x3 _x2 _x1
  have h8 : p true 1 2 := Classical.byContradiction (fun t => c7 h h7 t)
  have h9 : ¬ p false 1 6 := fun t => c4589 h t _x14 _x37 _x4 _x3 _x2 _x1
  have h10 : p true 1 6 := Classical.byContradiction (fun t => c11 h h9 t)
  have h11 : ¬ p true 4 6 := fun t => c4590 h t _x14 _x37 _x4 _x3 _x2 _x1
  have h12 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h11)
  have h13 : ¬ p false 1 5 := fun t => c4592 h t h11 h9 h7 _x14 h0 h2 _x37 h4 _x3 _x2 _x1
  have h14 : p true 1 5 := Classical.byContradiction (fun t => c10 h h13 t)
  have h15 : p false 4 5 := Classical.byContradiction (fun t => c4593 h t h12 h9 h7 _x14 h0 h3 _x37 h4 _x3 _x2 _x1)
  have h16 : ¬ p true 2 6 := fun t => c4597 h t h15 h14 h11 h10 h8 h6 h1 h2 _x37 h5 _x3 _x2 _x1
  have h17 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h16)
  have h18 : ¬ p false 3 5 := fun t => c664 h _x3 _x2 h17 h12 h15 t
  have h19 : ¬ p false 2 3 := fun t => c4599 h t h18 h17 h15 h12 h9 h7 _x14 h0 h4 _x4 _x3 _x1
  have h20 : p true 2 3 := Classical.byContradiction (fun t => c12 h h19 t)
  have h21 : ¬ p true 0 6 := fun t => c377 h t h5 h6 h20 h1 h10
  have h22 : p false 3 6 := Classical.byContradiction (fun t => c4598 h h19 h21 t h17 h15 h13 h11 h9 h7 h6 h2 _x37 h5 _x3 _x2 _x1)
  have h23 : ¬ p false 5 6 := fun t => c640 h _x3 _x2 h3 h15 t h22
  have h24 : ¬ p false 1 4 := fun t => c168 h _x3 _x1 t h3 h17 h22
  exact c1315 h h7 h0 h24 h9 h4 _x14 h18 h23
theorem c4601 (_x7 : p false 1 2) (_x39 : p true 3 6) (_x20 : ¬ p false 4 6) (_x10 : p false 1 5) (_x11 : p false 1 6) (_x41 : p true 4 6) (_x14 : p false 2 5) (_x8 : ¬ p false 1 3) (_x13 : p false 2 4) (_x37 : p true 3 4) (_x26 : p true 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 0 6 := fun t => c478 h t _x4 _x13 _x14 _x10 _x11
  have h1 : ¬ p false 3 4 := fun t => c60 h _x3 _x1 _x10 _x14 _x13 t
  have h2 : ¬ p false 5 6 := fun t => c426 h _x4 _x1 _x11 t _x14 _x13
  have h3 : p true 5 6 := Classical.byContradiction (fun t => c21 h h2 t)
  have h4 : ¬ p false 3 5 := fun t => c126 h _x4 _x3 t _x10 _x7 _x13
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17 h h4 t)
  have h6 : ¬ p true 4 5 := fun t => c2317 h _x26 _x37 h5 _x39 t _x41 h3
  have h7 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h6)
  have h8 : ¬ p false 2 3 := fun t => c116 h _x4 _x3 t _x7 _x10 h7
  have h9 : ¬ p false 2 6 := fun t => c420 h _x4 _x1 _x11 t _x14 h7
  exact c1713 h _x8 h8 h1 h4 h0 h9 _x20 h2
theorem c4602 (_x40 : p true 4 5) (_x35 : ¬ p true 2 5) (_x28 : p true 1 2) (_x31 : ¬ p true 1 5) (_x27 : p true 0 6) (_x39 : p true 3 6) (_x22 : ¬ p true 0 1) (_x42 : p true 5 6) (_x29 : p true 1 3) (_x34 : ¬ p true 2 4) (_x37 : p true 3 4) (_x26 : p true 0 5) : False := by
  have h0 : ¬ p true 0 2 := fun t => c313 h _x26 t _x28 _x29 _x39 _x42
  have h1 : ¬ p true 1 6 := fun t => c621 h _x27 _x26 _x40 _x37 _x29 t
  have h2 : ¬ p true 2 6 := fun t => c789 h _x29 _x28 t _x42 _x40 _x37
  have h3 : ¬ p true 1 4 := fun t => c619 h _x27 _x26 _x40 t _x29 _x39
  exact c1193 h _x22 h3 _x31 h1 h0 _x34 _x35 h2
theorem c4603 (_x10 : p false 1 5) (_x11 : p false 1 6) (_x41 : p true 4 6) (_x37 : p true 3 4) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c5 h h0 t)
  have h2 : ¬ p false 1 3 := fun t => c4564 h t _x37 _x4 _x3 _x2 _x1
  have h3 : p true 1 3 := Classical.byContradiction (fun t => c8 h h2 t)
  have h4 : ¬ p true 2 4 := fun t => c4534 h t _x37 _x4 _x3 _x2 _x1
  have h5 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h4)
  have h6 : p false 2 5 := Classical.byContradiction (fun t => c4600 h t _x37 _x4 _x3 _x2 _x1)
  have h7 : ¬ p false 5 6 := fun t => c426 h _x4 _x1 _x11 t h6 h5
  have h8 : p true 5 6 := Classical.byContradiction (fun t => c21 h h7 t)
  have h9 : ¬ p true 0 1 := fun t => c505 h h1 t h3 _x37 _x41 h8
  have h10 : ¬ p false 4 6 := fun t => c452 h _x4 _x2 h6 _x10 _x11 t
  have h11 : ¬ p false 3 6 := fun t => c332 h _x3 _x2 h6 _x10 _x11 t
  have h12 : ¬ p false 0 6 := fun t => c478 h t _x4 h5 h6 _x10 _x11
  have h13 : p true 3 6 := Classical.byContradiction (fun t => c18 h h11 t)
  have h14 : p true 0 6 := Classical.byContradiction (fun t => c6 h h12 t)
  have h15 : ¬ p true 1 5 := fun t => c611 h h14 h1 t h3 _x37 _x41
  have h16 : ¬ p false 1 2 := fun t => c4601 h t h13 h10 _x10 _x11 _x41 h6 h2 h5 _x37 h1 _x4 _x3 _x1
  have h17 : p true 1 2 := Classical.byContradiction (fun t => c7 h h16 t)
  have h18 : ¬ p true 2 5 := fun t => c777 h h3 h17 t h8 _x41 _x37
  have h19 : ¬ p true 0 2 := fun t => c313 h h1 t h17 h3 h13 h8
  have h20 : ¬ p true 4 5 := fun t => c4602 h t h18 h17 h15 h14 h13 h9 h8 h3 h4 _x37 h1
  have h21 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h20)
  have h22 : ¬ p false 2 3 := fun t => c66 h _x3 _x1 _x10 h21 h5 t
  have h23 : ¬ p false 2 6 := fun t => c420 h _x4 _x1 _x11 t h6 h21
  have h24 : p true 2 3 := Classical.byContradiction (fun t => c12 h h22 t)
  have h25 : p true 2 6 := Classical.byContradiction (fun t => c15 h h23 t)
  have h26 : ¬ p true 0 4 := fun t => c717 h h1 t _x37 h24 h25 h8
  have h27 : ¬ p true 0 3 := fun t => c349 h h1 t h3 h17 h25 h8
  have h28 : ¬ p true 3 5 := fun t => c379 h h14 h1 t h3 h17 h25
  exact c1111 h h9 h19 h27 h26 h15 h18 h28 h20
theorem c4604 (_x7 : p false 1 2) (_x6 : p false 0 6) (_x11 : p false 1 6) (_x41 : p true 4 6) (_x14 : p false 2 5) (_x13 : p false 2 4) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 3 6 := fun t => c246 h _x4 _x3 t _x11 _x7 _x13
  have h1 : ¬ p false 4 5 := fun t => c484 h _x6 _x4 t _x14 _x7 _x11
  have h2 : p true 3 6 := Classical.byContradiction (fun t => c18 h h0 t)
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c19 h h1 t)
  exact c3183 h _x11 h2 _x13 h3 _x41 _x14 _x7 _x6 _x4 _x3 _x1
theorem c4605 (_x11 : p false 1 6) (_x41 : p true 4 6) (_x37 : p true 3 4) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 2 5 := Classical.byContradiction (fun t => c4600 h t _x37 _x4 _x3 _x2 _x1)
  have h1 : ¬ p false 1 3 := fun t => c4564 h t _x37 _x4 _x3 _x2 _x1
  have h2 : p true 1 3 := Classical.byContradiction (fun t => c8 h h1 t)
  have h3 : ¬ p true 2 4 := fun t => c4534 h t _x37 _x4 _x3 _x2 _x1
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h3)
  have h5 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h6 : p true 0 5 := Classical.byContradiction (fun t => c5 h h5 t)
  have h7 : ¬ p false 5 6 := fun t => c426 h _x4 _x1 _x11 t h0 h4
  have h8 : p true 5 6 := Classical.byContradiction (fun t => c21 h h7 t)
  have h9 : ¬ p true 0 1 := fun t => c505 h h6 t h2 _x37 _x41 h8
  have h10 : ¬ p false 1 5 := fun t => c4603 h t _x11 _x41 _x37 _x4 _x3 _x2 _x1
  have h11 : p true 1 5 := Classical.byContradiction (fun t => c10 h h10 t)
  have h12 : ¬ p true 0 6 := fun t => c611 h t h6 h11 h2 _x37 _x41
  have h13 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h12)
  have h14 : ¬ p false 1 2 := fun t => c4604 h t h13 _x11 _x41 h0 h4 _x4 _x3 _x1
  have h15 : p true 1 2 := Classical.byContradiction (fun t => c7 h h14 t)
  have h16 : ¬ p true 2 5 := fun t => c777 h h2 h15 t h8 _x41 _x37
  have h17 : ¬ p true 2 3 := fun t => c745 h h11 h15 t _x37 _x41 h8
  have h18 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h17)
  have h19 : ¬ p false 4 6 := fun t => c186 h _x3 _x1 _x11 t h4 h18
  have h20 : ¬ p false 3 6 := fun t => c182 h _x4 _x1 _x11 t h18 h4
  have h21 : ¬ p false 1 4 := fun t => c238 h h13 _x3 h18 h4 t _x11
  have h22 : p true 3 6 := Classical.byContradiction (fun t => c18 h h20 t)
  have h23 : p true 1 4 := Classical.byContradiction (fun t => c9 h h21 t)
  have h24 : p false 2 6 := Classical.byContradiction (fun t => c1362 h h14 h1 h21 h10 t h20 h19 h7)
  have h25 : ¬ p true 0 4 := fun t => c609 h h6 t _x41 h22 h2 h11
  have h26 : ¬ p true 0 3 := fun t => c553 h h6 t h2 h23 _x41 h8
  have h27 : ¬ p false 3 5 := fun t => c300 h _x3 _x1 _x11 h24 h0 t
  have h28 : p true 2 6 := Classical.byContradiction (fun t => c952 h h9 h26 h25 h12 h17 h3 h16 t)
  have h29 : p true 3 5 := Classical.byContradiction (fun t => c17 h h27 t)
  exact c783 h h11 h15 h28 _x41 _x37 h29
theorem c4606 (_x40 : p true 4 5) (_x39 : p true 3 6) (_x38 : p true 3 5) (_x10 : p false 1 5) (_x7 : p false 1 2) (_x32 : p true 1 6) (_x41 : p true 4 6) (_x29 : p true 1 3) (_x13 : p false 2 4) (_x37 : p true 3 4) (_x26 : p true 0 5) (_x4 : p false 0 4) : False := by
  have h0 : ¬ p true 5 6 := fun t => c2332 h _x37 _x38 t _x41 _x40 _x39
  have h1 : ¬ p true 0 6 := fun t => c621 h t _x26 _x40 _x37 _x29 _x32
  have h2 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h0)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h1)
  exact c474 h h3 _x4 _x13 _x7 _x10 h2
theorem c4607 (_x28 : p true 1 2) (_x36 : p true 2 6) (_x33 : p true 2 3) (_x40 : ¬ p true 4 5) (_x39 : p true 3 6) (_x35 : ¬ p true 2 5) (_x38 : p true 3 5) (_x11 : ¬ p false 1 6) (_x41 : p true 4 6) (_x14 : p false 2 5) (_x8 : ¬ p false 1 3) (_x37 : p true 3 4) (_x26 : p true 0 5) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p true 0 2 := fun t => c663 h _x26 t _x36 _x41 _x37 _x38
  have h1 : p true 1 3 := Classical.byContradiction (fun t => c8 h _x8 t)
  have h2 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h3 : ¬ p true 0 4 := fun t => c607 h _x26 t _x41 h2 h1 _x38
  have h4 : ¬ p true 0 1 := fun t => c543 h _x26 t h2 _x41 _x37 _x38
  have h5 : ¬ p true 0 6 := fun t => c379 h t _x26 _x38 h1 _x28 _x36
  have h6 : ¬ p true 1 5 := fun t => c783 h t _x28 _x36 _x41 _x37 _x38
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h5)
  have h8 : p true 5 6 := Classical.byContradiction (fun t => c1099 h h4 h0 h3 h5 h6 _x35 _x40 t)
  have h9 : ¬ p true 1 4 := fun t => c787 h t _x28 _x36 h8 _x38 _x37
  exact c3875 h _x33 _x8 _x39 h9 _x38 _x11 _x41 h8 _x14 _x28 h7 _x3 _x2 _x1
theorem c4608 (_x20 : ¬ p false 4 6) (_x19 : p false 4 5) (_x16 : ¬ p false 3 4) (_x10 : p false 1 5) (_x7 : p false 1 2) (_x11 : ¬ p false 1 6) (_x8 : ¬ p false 1 3) (_x13 : p false 2 4) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 2 3 := fun t => c116 h _x4 _x3 t _x7 _x10 _x19
  have h1 : ¬ p false 3 5 := fun t => c126 h _x4 _x3 t _x10 _x7 _x13
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c4204 h _x10 _x20 _x11 _x13 _x16 _x8 _x19 _x7 t _x4 _x3 _x1)
  have h3 : ¬ p false 5 6 := fun t => c474 h h2 _x4 _x13 _x7 _x10 t
  have h4 : ¬ p false 2 6 := fun t => c482 h h2 _x4 _x19 _x10 _x7 t
  exact c1712 h _x8 h0 _x16 h1 _x11 h4 _x20 h3
theorem c4609 (_x19 : p false 4 5) (_x10 : p false 1 5) (_x7 : p false 1 2) (_x11 : ¬ p false 1 6) (_x37 : p true 3 4) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p true 2 4 := fun t => c4534 h t _x37 _x4 _x3 _x2 _x1
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h0)
  have h2 : ¬ p false 3 5 := fun t => c126 h _x4 _x3 t _x10 _x7 h1
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c4600 h t _x37 _x4 _x3 _x2 _x1)
  have h4 : ¬ p false 3 4 := fun t => c60 h _x3 _x1 _x10 h3 h1 t
  have h5 : ¬ p false 1 3 := fun t => c4564 h t _x37 _x4 _x3 _x2 _x1
  have h6 : ¬ p false 2 3 := fun t => c116 h _x4 _x3 t _x7 _x10 _x19
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c4608 h t _x19 h4 _x10 _x7 _x11 h5 h1 _x4 _x3 _x1)
  have h8 : ¬ p false 0 6 := fun t => c406 h t _x1 _x10 h3 h1 h7
  have h9 : ¬ p false 5 6 := fun t => c436 h _x4 _x2 _x7 _x10 t h7
  have h10 : ¬ p false 2 6 := fun t => c408 h _x4 _x1 _x10 h3 t h7
  exact c1715 h h5 h6 h4 h2 h8 _x11 h10 h9
theorem c4610 (_x10 : p false 1 5) (_x7 : p false 1 2) (_x41 : p true 4 6) (_x37 : p true 3 4) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 1 6 := fun t => c4605 h t _x41 _x37 _x4 _x3 _x2 _x1
  have h1 : p true 1 6 := Classical.byContradiction (fun t => c11 h h0 t)
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c4600 h t _x37 _x4 _x3 _x2 _x1)
  have h3 : ¬ p false 1 3 := fun t => c4564 h t _x37 _x4 _x3 _x2 _x1
  have h4 : p true 1 3 := Classical.byContradiction (fun t => c8 h h3 t)
  have h5 : ¬ p true 2 4 := fun t => c4534 h t _x37 _x4 _x3 _x2 _x1
  have h6 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h5)
  have h7 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h8 : p true 0 5 := Classical.byContradiction (fun t => c5 h h7 t)
  have h9 : ¬ p false 3 4 := fun t => c60 h _x3 _x1 _x10 h2 h6 t
  have h10 : ¬ p false 3 5 := fun t => c126 h _x4 _x3 t _x10 _x7 h6
  have h11 : p true 3 5 := Classical.byContradiction (fun t => c17 h h10 t)
  have h12 : ¬ p false 4 5 := fun t => c4609 h t _x10 _x7 h0 _x37 _x4 _x3 _x2 _x1
  have h13 : p true 4 5 := Classical.byContradiction (fun t => c19 h h12 t)
  have h14 : ¬ p true 0 6 := fun t => c621 h t h8 h13 _x37 h4 h1
  have h15 : ¬ p true 3 6 := fun t => c4606 h h13 t h11 _x10 _x7 h1 _x41 h4 h6 _x37 h8 _x4
  have h16 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h14)
  have h17 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h15)
  have h18 : ¬ p false 4 6 := fun t => c406 h h16 _x1 _x10 h2 h6 t
  have h19 : ¬ p false 5 6 := fun t => c474 h h16 _x4 h6 _x7 _x10 t
  have h20 : ¬ p false 2 6 := fun t => c288 h _x3 _x1 _x10 h2 t h17
  have h21 : ¬ p false 2 3 := fun t => c286 h h16 _x1 _x10 h2 t h17
  exact c1712 h h3 h21 h9 h10 h0 h20 h18 h19
theorem c4611 (_x33 : p true 2 3) (_x22 : ¬ p true 0 1) (_x25 : ¬ p true 0 4) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x24 : ¬ p true 0 3) (_x27 : ¬ p true 0 6) (_x31 : p true 1 5) (_x32 : p true 1 6) (_x41 : p true 4 6) (_x34 : ¬ p true 2 4) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 2 5 := fun t => c851 h _x32 _x31 t _x33 _x37 _x41
  have h1 : ¬ p true 1 2 := fun t => c751 h _x31 t _x33 _x39 _x41 _x40
  have h2 : ¬ p true 2 6 := fun t => c861 h _x32 _x31 _x40 _x37 _x33 t
  exact c953 h _x22 _x24 _x25 _x27 h1 _x34 h0 h2
theorem c4612 (_x36 : p true 2 6) (_x33 : ¬ p true 2 3) (_x22 : ¬ p true 0 1) (_x25 : ¬ p true 0 4) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x24 : ¬ p true 0 3) (_x27 : ¬ p true 0 6) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x29 : p true 1 3) (_x34 : ¬ p true 2 4) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 2 5 := fun t => c809 h _x31 _x29 _x37 _x41 _x36 t
  have h1 : ¬ p true 1 2 := fun t => c779 h _x31 t _x36 _x39 _x37 _x40
  exact c956 h _x22 _x24 _x25 _x27 h1 _x33 _x34 h0
theorem c4613 (_x39 : p true 3 6) (_x40 : p true 4 5) (_x31 : p true 1 5) (_x32 : p true 1 6) (_x41 : p true 4 6) (_x29 : p true 1 3) (_x34 : ¬ p true 2 4) (_x37 : p true 3 4) (_x26 : p true 0 5) : False := by
  have h0 : ¬ p true 0 3 := fun t => c569 h _x26 t _x37 _x41 _x32 _x31
  have h1 : ¬ p true 0 6 := fun t => c611 h t _x26 _x31 _x29 _x37 _x41
  have h2 : ¬ p true 0 4 := fun t => c609 h _x26 t _x41 _x39 _x29 _x31
  have h3 : ¬ p true 0 1 := fun t => c511 h _x26 t _x29 _x39 _x41 _x40
  have h4 : ¬ p true 2 3 := fun t => c4611 h t h3 h2 _x39 _x40 h0 h1 _x31 _x32 _x41 _x34 _x37
  have h5 : ¬ p true 2 6 := fun t => c4612 h t h4 h3 h2 _x39 _x40 h0 h1 _x31 _x41 _x29 _x34 _x37
  have h6 : p true 2 5 := Classical.byContradiction (fun t => c3249 h h2 h1 h4 _x32 _x39 _x31 _x34 _x40 h5 _x41 t _x29)
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c955 h h3 h0 h2 h1 t h4 _x34 h5)
  exact c773 h _x29 h7 h6 _x40 _x41 _x39
theorem c4614 (_x36 : p true 2 6) (_x25 : ¬ p true 0 4) (_x35 : ¬ p true 2 5) (_x38 : p true 3 5) (_x42 : p true 5 6) (_x40 : p true 4 5) (_x24 : ¬ p true 0 3) (_x31 : p true 1 5) (_x32 : p true 1 6) (_x41 : p true 4 6) (_x29 : p true 1 3) (_x34 : ¬ p true 2 4) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 2 3 := fun t => c799 h _x31 _x29 t _x36 _x41 _x40
  have h1 : ¬ p true 1 2 := fun t => c785 h _x29 t _x36 _x41 _x40 _x38
  exact c3197 h _x25 _x24 h0 h1 _x37 _x42 _x32 _x34 _x40 _x41 _x35 _x29
theorem c4615 (_x40 : p true 4 5) (_x7 : p false 1 2) (_x41 : p true 4 6) (_x37 : p true 3 4) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c5 h h0 t)
  have h2 : ¬ p false 1 3 := fun t => c4564 h t _x37 _x4 _x3 _x2 _x1
  have h3 : p true 1 3 := Classical.byContradiction (fun t => c8 h h2 t)
  have h4 : ¬ p false 1 5 := fun t => c4610 h t _x7 _x41 _x37 _x4 _x3 _x2 _x1
  have h5 : p true 1 5 := Classical.byContradiction (fun t => c10 h h4 t)
  have h6 : ¬ p true 0 6 := fun t => c611 h t h1 h5 h3 _x37 _x41
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h6)
  have h8 : ¬ p false 1 6 := fun t => c4605 h t _x41 _x37 _x4 _x3 _x2 _x1
  have h9 : p true 1 6 := Classical.byContradiction (fun t => c11 h h8 t)
  have h10 : ¬ p true 0 3 := fun t => c569 h h1 t _x37 _x41 h9 h5
  have h11 : p false 2 5 := Classical.byContradiction (fun t => c4600 h t _x37 _x4 _x3 _x2 _x1)
  have h12 : ¬ p true 2 4 := fun t => c4534 h t _x37 _x4 _x3 _x2 _x1
  have h13 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h12)
  have h14 : ¬ p true 3 6 := fun t => c4613 h t _x40 h5 h9 _x41 h3 h12 _x37 h1
  have h15 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h14)
  have h16 : ¬ p false 5 6 := fun t => c268 h _x3 _x1 _x7 h11 t h15
  have h17 : ¬ p false 3 5 := fun t => c710 h h7 _x4 h13 h11 t h15
  have h18 : p true 5 6 := Classical.byContradiction (fun t => c21 h h16 t)
  have h19 : p true 3 5 := Classical.byContradiction (fun t => c17 h h17 t)
  have h20 : ¬ p true 2 5 := fun t => c4571 h h17 h8 _x41 _x7 t h2 h12 _x37 h1 _x4 _x3 _x2
  have h21 : ¬ p true 0 1 := fun t => c505 h h1 t h3 _x37 _x41 h18
  have h22 : ¬ p true 0 4 := fun t => c597 h h1 t _x37 h3 h9 h18
  have h23 : ¬ p true 2 6 := fun t => c4614 h t h22 h20 h19 h18 _x40 h10 h5 h9 _x41 h3 h12 _x37
  have h24 : ¬ p true 2 3 := fun t => c3254 h t h18 h19 h9 _x37 h5 h12 _x40 h23 _x41 h20 h3
  exact c952 h h21 h10 h22 h6 h24 h12 h20 h23
theorem c4616 (_x9 : p false 1 4) (_x20 : ¬ p false 4 6) (_x21 : ¬ p false 5 6) (_x17 : ¬ p false 3 5) (_x16 : ¬ p false 3 4) (_x19 : p false 4 5) (_x6 : p false 0 6) (_x11 : ¬ p false 1 6) (_x14 : p false 2 5) (_x8 : ¬ p false 1 3) (_x3 : p false 0 3) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 2 3 := fun t => c54 h _x3 _x1 _x9 _x19 _x14 t
  have h1 : ¬ p false 2 6 := fun t => c398 h _x6 _x1 _x9 _x19 _x14 t
  exact c1712 h _x8 h0 _x16 _x17 _x11 h1 _x20 _x21
theorem c4617 (_x7 : p false 1 2) (_x41 : p true 4 6) (_x37 : p true 3 4) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 1 6 := fun t => c4605 h t _x41 _x37 _x4 _x3 _x2 _x1
  have h1 : p true 1 6 := Classical.byContradiction (fun t => c11 h h0 t)
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c4600 h t _x37 _x4 _x3 _x2 _x1)
  have h3 : ¬ p false 1 3 := fun t => c4564 h t _x37 _x4 _x3 _x2 _x1
  have h4 : p true 1 3 := Classical.byContradiction (fun t => c8 h h3 t)
  have h5 : ¬ p true 2 4 := fun t => c4534 h t _x37 _x4 _x3 _x2 _x1
  have h6 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h5)
  have h7 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h8 : p true 0 5 := Classical.byContradiction (fun t => c5 h h7 t)
  have h9 : ¬ p false 1 5 := fun t => c4610 h t _x7 _x41 _x37 _x4 _x3 _x2 _x1
  have h10 : p true 1 5 := Classical.byContradiction (fun t => c10 h h9 t)
  have h11 : ¬ p true 0 6 := fun t => c611 h t h8 h10 h4 _x37 _x41
  have h12 : ¬ p true 0 3 := fun t => c569 h h8 t _x37 _x41 h1 h10
  have h13 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h11)
  have h14 : ¬ p true 4 5 := fun t => c4615 h t _x7 _x41 _x37 _x4 _x3 _x2 _x1
  have h15 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h14)
  have h16 : ¬ p false 3 4 := fun t => c32 h _x3 _x1 _x7 h2 h15 t
  have h17 : ¬ p false 3 5 := fun t => c28 h _x3 _x1 _x7 h6 h15 t
  have h18 : ¬ p false 3 6 := fun t => c3215 h t h15 h2 h3 _x7 h13 _x4 _x3 _x1
  have h19 : ¬ p false 5 6 := fun t => c382 h h13 _x1 _x7 h6 h15 t
  have h20 : ¬ p false 4 6 := fun t => c386 h h13 _x1 _x7 h2 h15 t
  have h21 : p true 3 5 := Classical.byContradiction (fun t => c17 h h17 t)
  have h22 : ¬ p true 2 5 := fun t => c4571 h h17 h0 _x41 _x7 t h3 h5 _x37 h8 _x4 _x3 _x2
  have h23 : p true 3 6 := Classical.byContradiction (fun t => c18 h h18 t)
  have h24 : p true 5 6 := Classical.byContradiction (fun t => c21 h h19 t)
  have h25 : ¬ p true 0 1 := fun t => c543 h h8 t h1 _x41 _x37 h21
  have h26 : ¬ p false 1 4 := fun t => c4616 h t h20 h19 h17 h16 h15 h13 h0 h2 h3 _x3 _x1
  have h27 : p true 1 4 := Classical.byContradiction (fun t => c9 h h26 t)
  have h28 : p true 2 6 := Classical.byContradiction (fun t => c3268 h h21 h5 h4 h22 h10 h27 h24 h23 _x37 h1 t _x41)
  have h29 : ¬ p true 1 2 := fun t => c783 h h10 t h28 _x41 _x37 h21
  have h30 : ¬ p true 2 3 := fun t => c847 h h10 h27 _x41 h28 t h21
  exact c3190 h h25 h11 h12 h30 h29 h21 h1 h5 _x41 h22 h4
theorem c4618 (_x39 : p true 3 6) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x37 : p true 3 4) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c5 h h0 t)
  have h2 : ¬ p false 1 6 := fun t => c4605 h t _x41 _x37 _x4 _x3 _x2 _x1
  have h3 : p true 1 6 := Classical.byContradiction (fun t => c11 h h2 t)
  have h4 : ¬ p false 1 3 := fun t => c4564 h t _x37 _x4 _x3 _x2 _x1
  have h5 : p true 1 3 := Classical.byContradiction (fun t => c8 h h4 t)
  have h6 : ¬ p true 0 6 := fun t => c621 h t h1 _x40 _x37 h5 h3
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h6)
  have h8 : ¬ p true 0 3 := fun t => c559 h h1 t h5 h3 _x41 _x40
  have h9 : ¬ p false 1 2 := fun t => c4617 h t _x41 _x37 _x4 _x3 _x2 _x1
  have h10 : p true 1 2 := Classical.byContradiction (fun t => c7 h h9 t)
  have h11 : ¬ p true 2 4 := fun t => c4534 h t _x37 _x4 _x3 _x2 _x1
  have h12 : ¬ p true 0 1 := fun t => c511 h h1 t h5 _x39 _x41 _x40
  have h13 : ¬ p true 2 5 := fun t => c773 h h5 h10 t _x40 _x41 _x39
  have h14 : p true 5 6 := Classical.byContradiction (fun t => c3860 h t h13 h9 h7 _x4 _x3 _x2 _x1)
  have h15 : ¬ p true 0 4 := fun t => c597 h h1 t _x37 h5 h3 h14
  have h16 : ¬ p true 2 3 := fun t => c743 h h3 h10 t _x37 _x40 h14
  have h17 : ¬ p true 2 6 := fun t => c789 h h5 h10 t h14 _x40 _x37
  exact c952 h h12 h8 h15 h6 h16 h11 h13 h17
theorem c4620 (_x40 : p true 4 5) (_x41 : p true 4 6) (_x37 : p true 3 4) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 1 2 := fun t => c4617 h t _x41 _x37 _x4 _x3 _x2 _x1
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h h0 t)
  have h2 : ¬ p false 1 6 := fun t => c4605 h t _x41 _x37 _x4 _x3 _x2 _x1
  have h3 : p true 1 6 := Classical.byContradiction (fun t => c11 h h2 t)
  have h4 : p false 2 5 := Classical.byContradiction (fun t => c4600 h t _x37 _x4 _x3 _x2 _x1)
  have h5 : ¬ p false 1 3 := fun t => c4564 h t _x37 _x4 _x3 _x2 _x1
  have h6 : p true 1 3 := Classical.byContradiction (fun t => c8 h h5 t)
  have h7 : ¬ p true 2 4 := fun t => c4534 h t _x37 _x4 _x3 _x2 _x1
  have h8 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h7)
  have h9 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h10 : p true 0 5 := Classical.byContradiction (fun t => c5 h h9 t)
  have h11 : ¬ p true 0 6 := fun t => c621 h t h10 _x40 _x37 h6 h3
  have h12 : ¬ p true 0 3 := fun t => c559 h h10 t h6 h3 _x41 _x40
  have h13 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h11)
  have h14 : ¬ p true 3 6 := fun t => c4618 h t _x40 _x41 _x37 _x4 _x3 _x2 _x1
  have h15 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h14)
  have h16 : ¬ p false 5 6 := fun t => c704 h _x4 _x3 h15 t h4 h8
  have h17 : ¬ p false 3 5 := fun t => c710 h h13 _x4 h8 h4 t h15
  have h18 : p true 5 6 := Classical.byContradiction (fun t => c21 h h16 t)
  have h19 : p true 3 5 := Classical.byContradiction (fun t => c17 h h17 t)
  have h20 : ¬ p true 2 3 := fun t => c743 h h3 h1 t _x37 _x40 h18
  have h21 : p true 2 6 := Classical.byContradiction (fun t => c2697 h _x37 t h20 h1 h11 h19 h12 h10 h18 h3 h6 _x41)
  exact c789 h h6 h1 h21 h18 _x40 _x37
theorem c4621 (_x35 : p true 2 5) (_x30 : p true 1 4) (_x27 : ¬ p true 0 6) (_x36 : p true 2 6) (_x33 : p true 2 3) (_x39 : p true 3 6) (_x40 : ¬ p true 4 5) (_x28 : p true 1 2) (_x32 : p true 1 6) (_x41 : p true 4 6) (_x29 : p true 1 3) (_x37 : p true 3 4) (_x26 : p true 0 5) : False := by
  have h0 : ¬ p true 5 6 := fun t => c775 h _x30 _x28 _x35 t _x39 _x37
  have h1 : ¬ p true 3 5 := fun t => c767 h _x32 _x28 _x35 t _x37 _x41
  have h2 : ¬ p true 0 4 := fun t => c139 h _x26 t _x37 _x29 _x28 _x35
  have h3 : ¬ p true 1 5 := fun t => c809 h t _x29 _x37 _x41 _x36 _x35
  have h4 : ¬ p true 0 3 := fun t => c367 h _x26 t _x39 _x32 _x28 _x35
  have h5 : ¬ p true 0 1 := fun t => c303 h _x26 t _x32 _x39 _x33 _x35
  exact c1093 h h5 h4 h2 _x27 h3 h1 _x40 h0
theorem c4622 (_x27 : ¬ p true 0 6) (_x36 : p true 2 6) (_x10 : p false 1 5) (_x39 : p true 3 6) (_x41 : p true 4 6) (_x37 : p true 3 4) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p true 2 4 := fun t => c4534 h t _x37 _x4 _x3 _x2 _x1
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h0)
  have h2 : ¬ p true 4 5 := fun t => c4620 h t _x41 _x37 _x4 _x3 _x2 _x1
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h2)
  have h4 : ¬ p false 2 3 := fun t => c66 h _x3 _x1 _x10 h3 h1 t
  have h5 : p true 2 3 := Classical.byContradiction (fun t => c12 h h4 t)
  have h6 : ¬ p false 1 2 := fun t => c4617 h t _x41 _x37 _x4 _x3 _x2 _x1
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c7 h h6 t)
  have h8 : ¬ p false 1 6 := fun t => c4605 h t _x41 _x37 _x4 _x3 _x2 _x1
  have h9 : p true 1 6 := Classical.byContradiction (fun t => c11 h h8 t)
  have h10 : p false 2 5 := Classical.byContradiction (fun t => c4600 h t _x37 _x4 _x3 _x2 _x1)
  have h11 : ¬ p false 1 3 := fun t => c4564 h t _x37 _x4 _x3 _x2 _x1
  have h12 : p true 1 3 := Classical.byContradiction (fun t => c8 h h11 t)
  have h13 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h14 : p true 0 5 := Classical.byContradiction (fun t => c5 h h13 t)
  have h15 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h16 : ¬ p false 1 4 := fun t => c3873 h _x10 h3 h11 h1 t h8 h10 h15 _x3 _x2 _x1
  have h17 : p true 1 4 := Classical.byContradiction (fun t => c9 h h16 t)
  have h18 : ¬ p true 2 5 := fun t => c4621 h t h17 _x27 _x36 h5 _x39 h2 h7 h9 _x41 h12 _x37 h14
  have h19 : p true 5 6 := Classical.byContradiction (fun t => c3860 h t h18 h6 h15 _x4 _x3 _x2 _x1)
  have h20 : ¬ p true 3 5 := fun t => c4607 h h7 _x36 h5 h2 _x39 h18 t h8 _x41 h10 h11 _x37 h14 _x3 _x2 _x1
  exact c3916 h _x37 h5 _x36 h2 h1 _x39 h17 h20 h9 _x41 h19 h18 h7 _x4 _x1
theorem c4623 (_x36 : p true 2 6) (_x10 : p false 1 5) (_x39 : p true 3 6) (_x41 : p true 4 6) (_x37 : p true 3 4) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p true 2 4 := fun t => c4534 h t _x37 _x4 _x3 _x2 _x1
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h0)
  have h2 : ¬ p true 4 5 := fun t => c4620 h t _x41 _x37 _x4 _x3 _x2 _x1
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h2)
  have h4 : ¬ p false 2 3 := fun t => c66 h _x3 _x1 _x10 h3 h1 t
  have h5 : p true 2 3 := Classical.byContradiction (fun t => c12 h h4 t)
  have h6 : ¬ p false 1 2 := fun t => c4617 h t _x41 _x37 _x4 _x3 _x2 _x1
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c7 h h6 t)
  have h8 : ¬ p false 1 6 := fun t => c4605 h t _x41 _x37 _x4 _x3 _x2 _x1
  have h9 : p true 1 6 := Classical.byContradiction (fun t => c11 h h8 t)
  have h10 : p false 2 5 := Classical.byContradiction (fun t => c4600 h t _x37 _x4 _x3 _x2 _x1)
  have h11 : ¬ p false 1 3 := fun t => c4564 h t _x37 _x4 _x3 _x2 _x1
  have h12 : p true 1 3 := Classical.byContradiction (fun t => c8 h h11 t)
  have h13 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h14 : p true 0 5 := Classical.byContradiction (fun t => c5 h h13 t)
  have h15 : p true 0 6 := Classical.byContradiction (fun t => c4622 h t _x36 _x10 _x39 _x41 _x37 _x4 _x3 _x2 _x1)
  have h16 : ¬ p true 1 5 := fun t => c611 h h15 h14 t h12 _x37 _x41
  have h17 : ¬ p true 0 1 := fun t => c143 h h15 t h7 h5 _x37 _x41
  have h18 : ¬ p true 3 5 := fun t => c381 h h15 h14 t h5 h7 h9
  have h19 : ¬ p true 2 5 := fun t => c375 h h15 h14 t h7 h12 _x39
  have h20 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h18)
  have h21 : ¬ p true 1 4 := fun t => c3902 h h17 h16 h5 _x37 h2 _x36 _x39 t h18 h9 h19 h7
  have h22 : ¬ p false 1 4 := fun t => c48 h _x3 _x1 t h1 h10 h20
  exact c9 h h22 h21
theorem c4624 (_x10 : p false 1 5) (_x39 : p true 3 6) (_x41 : p true 4 6) (_x37 : p true 3 4) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p true 4 5 := fun t => c4620 h t _x41 _x37 _x4 _x3 _x2 _x1
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h0)
  have h2 : ¬ p false 1 2 := fun t => c4617 h t _x41 _x37 _x4 _x3 _x2 _x1
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h h2 t)
  have h4 : ¬ p false 1 6 := fun t => c4605 h t _x41 _x37 _x4 _x3 _x2 _x1
  have h5 : p true 1 6 := Classical.byContradiction (fun t => c11 h h4 t)
  have h6 : ¬ p false 1 3 := fun t => c4564 h t _x37 _x4 _x3 _x2 _x1
  have h7 : p true 1 3 := Classical.byContradiction (fun t => c8 h h6 t)
  have h8 : ¬ p true 2 4 := fun t => c4534 h t _x37 _x4 _x3 _x2 _x1
  have h9 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h8)
  have h10 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h11 : p true 0 5 := Classical.byContradiction (fun t => c5 h h10 t)
  have h12 : ¬ p false 2 3 := fun t => c66 h _x3 _x1 _x10 h1 h9 t
  have h13 : p true 2 3 := Classical.byContradiction (fun t => c12 h h12 t)
  have h14 : ¬ p true 2 6 := fun t => c4623 h t _x10 _x39 _x41 _x37 _x4 _x3 _x2 _x1
  have h15 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h14)
  have h16 : ¬ p false 0 6 := fun t => c410 h t _x1 _x10 h1 h9 h15
  have h17 : ¬ p false 5 6 := fun t => c414 h _x4 _x1 _x10 t h15 h9
  have h18 : p true 0 6 := Classical.byContradiction (fun t => c6 h h16 t)
  have h19 : p true 5 6 := Classical.byContradiction (fun t => c21 h h17 t)
  have h20 : ¬ p true 1 5 := fun t => c611 h h18 h11 t h7 _x37 _x41
  have h21 : ¬ p true 0 1 := fun t => c143 h h18 t h3 h13 _x37 _x41
  have h22 : ¬ p true 3 5 := fun t => c381 h h18 h11 t h13 h3 h5
  have h23 : ¬ p true 2 5 := fun t => c375 h h18 h11 t h3 h7 _x39
  have h24 : ¬ p true 0 2 := fun t => c191 h h18 t h3 h7 _x37 _x41
  have h25 : ¬ p true 0 4 := fun t => c261 h h18 t _x37 h13 h3 h5
  have h26 : ¬ p true 0 3 := fun t => c357 h h11 t h13 h3 h5 h19
  exact c1111 h h21 h24 h26 h25 h20 h23 h22 h0
theorem c4625 (_x36 : p true 2 6) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x37 : p true 3 4) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c5 h h0 t)
  have h2 : ¬ p false 1 3 := fun t => c4564 h t _x37 _x4 _x3 _x2 _x1
  have h3 : p true 1 3 := Classical.byContradiction (fun t => c8 h h2 t)
  have h4 : ¬ p true 0 6 := fun t => c611 h t h1 _x31 h3 _x37 _x41
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h4)
  have h6 : ¬ p true 4 5 := fun t => c4620 h t _x41 _x37 _x4 _x3 _x2 _x1
  have h7 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h6)
  have h8 : ¬ p false 1 2 := fun t => c4617 h t _x41 _x37 _x4 _x3 _x2 _x1
  have h9 : p true 1 2 := Classical.byContradiction (fun t => c7 h h8 t)
  have h10 : ¬ p false 1 6 := fun t => c4605 h t _x41 _x37 _x4 _x3 _x2 _x1
  have h11 : p false 2 5 := Classical.byContradiction (fun t => c4600 h t _x37 _x4 _x3 _x2 _x1)
  have h12 : ¬ p true 2 4 := fun t => c4534 h t _x37 _x4 _x3 _x2 _x1
  have h13 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h12)
  have h14 : ¬ p true 3 5 := fun t => c783 h _x31 h9 _x36 _x41 _x37 t
  have h15 : ¬ p true 2 5 := fun t => c809 h _x31 h3 _x37 _x41 _x36 t
  have h16 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h14)
  have h17 : ¬ p false 1 4 := fun t => c3894 h t h14 h10 _x41 h15 h8 h5 _x4 _x3 _x2 _x1
  have h18 : p true 5 6 := Classical.byContradiction (fun t => c3860 h t h15 h8 h5 _x4 _x3 _x2 _x1)
  have h19 : ¬ p false 3 6 := fun t => c638 h h5 _x2 h13 h7 h16 t
  have h20 : ¬ p false 2 6 := fun t => c694 h h5 _x3 h16 h7 h13 t
  have h21 : ¬ p false 4 6 := fun t => c690 h h5 _x3 h16 h11 h13 t
  have h22 : ¬ p false 2 3 := fun t => c3915 h t h20 h21 h2 h19 h13 h17 h16 h8 h5 _x4 _x1
  have h23 : ¬ p true 2 3 := fun t => c745 h _x31 h9 t _x37 _x41 h18
  exact c12 h h22 h23
theorem c4626 (_x39 : p true 3 6) (_x41 : p true 4 6) (_x37 : p true 3 4) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p true 4 5 := fun t => c4620 h t _x41 _x37 _x4 _x3 _x2 _x1
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h0)
  have h2 : ¬ p false 1 2 := fun t => c4617 h t _x41 _x37 _x4 _x3 _x2 _x1
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h h2 t)
  have h4 : ¬ p false 1 6 := fun t => c4605 h t _x41 _x37 _x4 _x3 _x2 _x1
  have h5 : p true 1 6 := Classical.byContradiction (fun t => c11 h h4 t)
  have h6 : p false 2 5 := Classical.byContradiction (fun t => c4600 h t _x37 _x4 _x3 _x2 _x1)
  have h7 : ¬ p false 1 3 := fun t => c4564 h t _x37 _x4 _x3 _x2 _x1
  have h8 : p true 1 3 := Classical.byContradiction (fun t => c8 h h7 t)
  have h9 : ¬ p true 2 4 := fun t => c4534 h t _x37 _x4 _x3 _x2 _x1
  have h10 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h9)
  have h11 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h12 : p true 0 5 := Classical.byContradiction (fun t => c5 h h11 t)
  have h13 : ¬ p false 1 5 := fun t => c4624 h t _x39 _x41 _x37 _x4 _x3 _x2 _x1
  have h14 : p true 1 5 := Classical.byContradiction (fun t => c10 h h13 t)
  have h15 : ¬ p true 0 6 := fun t => c611 h t h12 h14 h8 _x37 _x41
  have h16 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h15)
  have h17 : ¬ p true 2 6 := fun t => c4625 h t h14 _x41 _x37 _x4 _x3 _x2 _x1
  have h18 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h17)
  have h19 : ¬ p false 1 4 := fun t => c398 h h16 _x1 t h1 h6 h18
  have h20 : ¬ p false 3 5 := fun t => c694 h h16 _x3 t h1 h10 h18
  have h21 : p true 1 4 := Classical.byContradiction (fun t => c9 h h19 t)
  have h22 : p true 3 5 := Classical.byContradiction (fun t => c17 h h20 t)
  have h23 : ¬ p true 2 5 := fun t => c767 h h5 h3 t h22 _x37 _x41
  have h24 : ¬ p true 5 6 := fun t => c3268 h h22 h9 h8 h23 h14 h21 t _x39 _x37 h5 h17 _x41
  exact c3860 h h24 h23 h2 h16 _x4 _x3 _x2 _x1
theorem c4627 (_x41 : p true 4 6) (_x37 : p true 3 4) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 2 5 := Classical.byContradiction (fun t => c4600 h t _x37 _x4 _x3 _x2 _x1)
  have h1 : ¬ p false 1 3 := fun t => c4564 h t _x37 _x4 _x3 _x2 _x1
  have h2 : p true 1 3 := Classical.byContradiction (fun t => c8 h h1 t)
  have h3 : ¬ p true 2 4 := fun t => c4534 h t _x37 _x4 _x3 _x2 _x1
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h3)
  have h5 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h6 : p true 0 5 := Classical.byContradiction (fun t => c5 h h5 t)
  have h7 : ¬ p false 1 6 := fun t => c4605 h t _x41 _x37 _x4 _x3 _x2 _x1
  have h8 : p true 1 6 := Classical.byContradiction (fun t => c11 h h7 t)
  have h9 : ¬ p false 1 2 := fun t => c4617 h t _x41 _x37 _x4 _x3 _x2 _x1
  have h10 : p true 1 2 := Classical.byContradiction (fun t => c7 h h9 t)
  have h11 : ¬ p true 4 5 := fun t => c4620 h t _x41 _x37 _x4 _x3 _x2 _x1
  have h12 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h11)
  have h13 : ¬ p true 3 6 := fun t => c4626 h t _x41 _x37 _x4 _x3 _x2 _x1
  have h14 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h13)
  have h15 : ¬ p false 5 6 := fun t => c704 h _x4 _x3 h14 t h0 h4
  have h16 : ¬ p false 2 6 := fun t => c700 h _x4 _x3 h14 t h0 h12
  have h17 : ¬ p false 4 6 := fun t => c652 h _x3 _x2 h0 h12 t h14
  have h18 : p true 5 6 := Classical.byContradiction (fun t => c21 h h15 t)
  have h19 : p true 2 6 := Classical.byContradiction (fun t => c15 h h16 t)
  have h20 : ¬ p true 0 1 := fun t => c505 h h6 t h2 _x37 _x41 h18
  have h21 : ¬ p true 0 4 := fun t => c597 h h6 t _x37 h2 h8 h18
  have h22 : ¬ p true 0 3 := fun t => c349 h h6 t h2 h10 h19 h18
  have h23 : ¬ p true 2 5 := fun t => c777 h h2 h10 t h18 _x41 _x37
  have h24 : ¬ p true 1 5 := fun t => c4625 h h19 t _x41 _x37 _x4 _x3 _x2 _x1
  have h25 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h24)
  have h26 : ¬ p false 3 4 := fun t => c60 h _x3 _x1 h25 h0 h4 t
  have h27 : ¬ p false 2 3 := fun t => c66 h _x3 _x1 h25 h12 h4 t
  have h28 : p false 3 5 := Classical.byContradiction (fun t => c1712 h h1 h27 h26 t h7 h16 h17 h15)
  have h29 : p true 2 3 := Classical.byContradiction (fun t => c12 h h27 t)
  have h30 : ¬ p false 1 4 := fun t => c48 h _x3 _x1 t h4 h0 h28
  have h31 : ¬ p false 0 6 := fun t => c638 h t _x2 h4 h12 h28 h14
  have h32 : ¬ p true 0 2 := fun t => c625 h h6 t h29 _x37 _x41 h18
  have h33 : p true 1 4 := Classical.byContradiction (fun t => c9 h h30 t)
  have h34 : p true 0 6 := Classical.byContradiction (fun t => c6 h h31 t)
  have h35 : p true 3 5 := Classical.byContradiction (fun t => c1111 h h20 h32 h22 h21 h24 h23 t h11)
  exact c615 h h34 h6 h35 h2 h33 _x41
theorem c4628 (_x10 : p false 1 5) (_x40 : p true 4 5) (_x20 : p false 4 6) (_x14 : p false 2 5) (_x29 : p true 1 3) (_x13 : p false 2 4) (_x37 : p true 3 4) (_x26 : p true 0 5) (_x4 : p false 0 4) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 1 6 := fun t => c452 h _x4 _x2 _x14 _x10 t _x20
  have h1 : ¬ p false 0 6 := fun t => c406 h t _x1 _x10 _x14 _x13 _x20
  have h2 : p true 1 6 := Classical.byContradiction (fun t => c11 h h0 t)
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c6 h h1 t)
  exact c621 h h3 _x26 _x40 _x37 _x29 h2
theorem c4629 (_x7 : p false 1 2) (_x12 : ¬ p false 2 3) (_x21 : ¬ p false 5 6) (_x11 : p false 1 6) (_x10 : ¬ p false 1 5) (_x19 : ¬ p false 4 5) (_x20 : p false 4 6) (_x8 : ¬ p false 1 3) (_x13 : p false 2 4) (_x5 : ¬ p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) : False := by
  have h0 : ¬ p false 3 6 := fun t => c246 h _x4 _x3 t _x11 _x7 _x13
  have h1 : ¬ p false 3 4 := fun t => c200 h _x3 _x2 _x7 _x11 _x20 t
  exact c1664 h _x8 _x12 h1 h0 _x5 _x10 _x19 _x21
theorem c4630 (_x11 : p false 1 6) (_x39 : p true 3 6) (_x19 : ¬ p false 4 5) (_x37 : p true 3 4) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c5 h h0 t)
  have h2 : ¬ p true 2 4 := fun t => c4534 h t _x37 _x4 _x3 _x2 _x1
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h2)
  have h4 : ¬ p false 1 3 := fun t => c4564 h t _x37 _x4 _x3 _x2 _x1
  have h5 : p true 1 3 := Classical.byContradiction (fun t => c8 h h4 t)
  have h6 : p false 2 5 := Classical.byContradiction (fun t => c4600 h t _x37 _x4 _x3 _x2 _x1)
  have h7 : ¬ p true 4 6 := fun t => c4627 h t _x37 _x4 _x3 _x2 _x1
  have h8 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h7)
  have h9 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h10 : ¬ p false 1 5 := fun t => c4628 h t h9 h8 h6 h5 h3 _x37 h1 _x4 _x2 _x1
  have h11 : p true 1 5 := Classical.byContradiction (fun t => c10 h h10 t)
  have h12 : ¬ p false 5 6 := fun t => c426 h _x4 _x1 _x11 t h6 h3
  have h13 : ¬ p false 2 3 := fun t => c186 h _x3 _x1 _x11 h8 h3 t
  have h14 : p true 5 6 := Classical.byContradiction (fun t => c21 h h12 t)
  have h15 : p true 2 3 := Classical.byContradiction (fun t => c12 h h13 t)
  have h16 : ¬ p false 1 2 := fun t => c4629 h t h13 h12 _x11 h10 _x19 h8 h4 h3 h0 _x4 _x3 _x2
  have h17 : p true 1 2 := Classical.byContradiction (fun t => c7 h h16 t)
  have h18 : ¬ p true 2 6 := fun t => c779 h h11 h17 t _x39 _x37 h9
  have h19 : ¬ p true 1 4 := fun t => c753 h t h17 h15 _x39 h14 h9
  have h20 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h18)
  have h21 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h19)
  have h22 : ¬ p false 3 4 := fun t => c180 h _x3 _x1 _x11 h20 h3 t
  have h23 : ¬ p false 3 6 := fun t => c212 h _x3 _x2 h3 h21 _x11 t
  exact c1664 h h4 h13 h22 h23 h0 h10 _x19 h12
theorem c4631 (_x36 : p true 2 6) (_x42 : p true 5 6) (_x7 : p false 1 2) (_x38 : p true 3 5) (_x22 : ¬ p true 0 1) (_x27 : ¬ p true 0 6) (_x32 : p true 1 6) (_x39 : p true 3 6) (_x31 : p true 1 5) (_x40 : p true 4 5) (_x20 : p false 4 6) (_x29 : p true 1 3) (_x37 : p true 3 4) (_x3 : p false 0 3) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h1 : ¬ p true 2 5 := fun t => c807 h _x32 _x29 _x37 _x40 t _x36
  have h2 : ¬ p true 2 3 := fun t => c861 h _x32 _x31 _x40 _x37 t _x36
  have h3 : ¬ p true 1 4 := fun t => c3271 h _x22 _x27 _x31 _x38 _x37 _x39 _x36 _x32 _x42 _x40 t h1 _x29
  have h4 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h2)
  have h5 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h3)
  exact c234 h h0 _x3 h4 _x7 h5 _x20
theorem c4632 (_x7 : p false 1 2) (_x32 : p true 1 6) (_x39 : p true 3 6) (_x10 : ¬ p false 1 5) (_x19 : ¬ p false 4 5) (_x20 : p false 4 6) (_x14 : p false 2 5) (_x8 : ¬ p false 1 3) (_x34 : ¬ p true 2 4) (_x37 : p true 3 4) (_x5 : ¬ p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x1 : p false 0 1) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h3 : p true 1 3 := Classical.byContradiction (fun t => c8 h _x8 t)
  have h4 : ¬ p true 0 6 := fun t => c621 h t h1 h2 _x37 h3 _x32
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h4)
  have h6 : ¬ p false 3 5 := fun t => c690 h h5 _x3 t _x14 h0 _x20
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c17 h h6 t)
  have h8 : ¬ p true 0 1 := fun t => c539 h h1 t _x32 _x39 _x37 h2
  have h9 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h10 : ¬ p false 3 6 := fun t => c148 h _x3 _x1 _x7 h0 _x20 t
  have h11 : ¬ p false 5 6 := fun t => c388 h _x4 _x1 _x7 _x14 t _x20
  have h12 : p true 5 6 := Classical.byContradiction (fun t => c21 h h11 t)
  have h13 : ¬ p true 2 6 := fun t => c4631 h t h12 _x7 h7 h8 h4 _x32 _x39 h9 h2 _x20 h3 _x37 _x3
  have h14 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h13)
  have h15 : ¬ p false 3 4 := fun t => c152 h _x3 _x1 _x7 h14 _x20 t
  have h16 : p false 2 3 := Classical.byContradiction (fun t => c1664 h _x8 t h15 h10 _x5 _x10 _x19 h11)
  have h17 : ¬ p false 1 4 := fun t => c234 h h5 _x3 h16 _x7 t _x20
  have h18 : p true 1 4 := Classical.byContradiction (fun t => c9 h h17 t)
  have h19 : ¬ p true 0 3 := fun t => c579 h h1 t _x39 _x32 h18 h2
  have h20 : p true 2 5 := Classical.byContradiction (fun t => c3284 h _x39 h3 _x34 h9 h7 _x37 h13 _x32 h12 h2 h18 t)
  have h21 : ¬ p true 2 3 := fun t => c843 h _x32 h18 h2 h20 t _x39
  exact c4555 h _x39 h18 h21 h19 _x32 h9 h2 h20 _x34 _x37 h1
theorem c4633 (_x39 : p true 3 6) (_x19 : ¬ p false 4 5) (_x37 : p true 3 4) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c5 h h0 t)
  have h2 : ¬ p true 2 4 := fun t => c4534 h t _x37 _x4 _x3 _x2 _x1
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h2)
  have h4 : ¬ p false 1 3 := fun t => c4564 h t _x37 _x4 _x3 _x2 _x1
  have h5 : p true 1 3 := Classical.byContradiction (fun t => c8 h h4 t)
  have h6 : p false 2 5 := Classical.byContradiction (fun t => c4600 h t _x37 _x4 _x3 _x2 _x1)
  have h7 : ¬ p true 4 6 := fun t => c4627 h t _x37 _x4 _x3 _x2 _x1
  have h8 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h7)
  have h9 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h10 : ¬ p false 1 5 := fun t => c4628 h t h9 h8 h6 h5 h3 _x37 h1 _x4 _x2 _x1
  have h11 : p true 1 5 := Classical.byContradiction (fun t => c10 h h10 t)
  have h12 : ¬ p false 1 6 := fun t => c4630 h t _x39 _x19 _x37 _x4 _x3 _x2 _x1
  have h13 : p true 1 6 := Classical.byContradiction (fun t => c11 h h12 t)
  have h14 : ¬ p true 0 6 := fun t => c621 h t h1 h9 _x37 h5 h13
  have h15 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h14)
  have h16 : ¬ p false 3 5 := fun t => c690 h h15 _x3 t h6 h3 h8
  have h17 : p true 3 5 := Classical.byContradiction (fun t => c17 h h16 t)
  have h18 : ¬ p false 1 2 := fun t => c4632 h t h13 _x39 h10 _x19 h8 h6 h4 h2 _x37 h0 _x4 _x3 _x1
  have h19 : p true 1 2 := Classical.byContradiction (fun t => c7 h h18 t)
  have h20 : ¬ p true 2 6 := fun t => c779 h h11 h19 t _x39 _x37 h9
  have h21 : ¬ p true 2 5 := fun t => c771 h h13 h19 t h9 _x37 _x39
  have h22 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h20)
  have h23 : p true 5 6 := Classical.byContradiction (fun t => c3860 h t h21 h18 h15 _x4 _x3 _x2 _x1)
  have h24 : ¬ p true 1 4 := fun t => c3284 h _x39 h5 h2 h11 h17 _x37 h20 h13 h23 h9 t h21
  have h25 : ¬ p true 2 3 := fun t => c743 h h13 h19 t _x37 h9 h23
  have h26 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h24)
  have h27 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h25)
  exact c174 h _x3 _x1 h26 h8 h22 h27
theorem c4634 (_x19 : ¬ p false 4 5) (_x37 : p true 3 4) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p true 4 6 := fun t => c4627 h t _x37 _x4 _x3 _x2 _x1
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h0)
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c4600 h t _x37 _x4 _x3 _x2 _x1)
  have h3 : ¬ p false 1 3 := fun t => c4564 h t _x37 _x4 _x3 _x2 _x1
  have h4 : p true 1 3 := Classical.byContradiction (fun t => c8 h h3 t)
  have h5 : ¬ p true 2 4 := fun t => c4534 h t _x37 _x4 _x3 _x2 _x1
  have h6 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h5)
  have h7 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h8 : p true 0 5 := Classical.byContradiction (fun t => c5 h h7 t)
  have h9 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h10 : ¬ p false 1 5 := fun t => c4628 h t h9 h1 h2 h4 h6 _x37 h8 _x4 _x2 _x1
  have h11 : p true 1 5 := Classical.byContradiction (fun t => c10 h h10 t)
  have h12 : ¬ p true 3 6 := fun t => c4633 h t _x19 _x37 _x4 _x3 _x2 _x1
  have h13 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h12)
  have h14 : ¬ p false 5 6 := fun t => c704 h _x4 _x3 h13 t h2 h6
  have h15 : ¬ p false 1 2 := fun t => c148 h _x3 _x1 t h6 h1 h13
  have h16 : ¬ p false 3 5 := fun t => c648 h _x4 _x2 h2 t h13 h1
  have h17 : p true 5 6 := Classical.byContradiction (fun t => c21 h h14 t)
  have h18 : p true 1 2 := Classical.byContradiction (fun t => c7 h h15 t)
  have h19 : ¬ p true 0 2 := fun t => c71 h h8 t h18 h4 _x37 h9
  have h20 : ¬ p true 2 6 := fun t => c789 h h4 h18 t h17 h9 _x37
  have h21 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h20)
  have h22 : ¬ p false 1 4 := fun t => c168 h _x3 _x1 t h6 h21 h13
  have h23 : p true 1 4 := Classical.byContradiction (fun t => c9 h h22 t)
  have h24 : p false 1 6 := Classical.byContradiction (fun t => c1313 h h15 h3 h22 t h7 h16 _x19 h14)
  have h25 : ¬ p false 2 3 := fun t => c186 h _x3 _x1 h24 h1 h6 t
  have h26 : p true 2 3 := Classical.byContradiction (fun t => c12 h h25 t)
  have h27 : ¬ p true 1 6 := fun t => c743 h t h18 h26 _x37 h9 h17
  have h28 : ¬ p true 0 1 := fun t => c23 h h8 t h18 h26 _x37 h9
  have h29 : ¬ p true 0 4 := fun t => c141 h h8 t _x37 h26 h18 h11
  have h30 : ¬ p true 0 3 := fun t => c115 h h8 t h26 h18 h23 h9
  exact c1161 h h28 h19 h30 h29 h27 h20 h12 h0
theorem c4635 (_x10 : p false 1 5) (_x37 : p true 3 4) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p true 4 6 := fun t => c4627 h t _x37 _x4 _x3 _x2 _x1
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h0)
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c4600 h t _x37 _x4 _x3 _x2 _x1)
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c4634 h t _x37 _x4 _x3 _x2 _x1)
  have h4 : ¬ p false 3 6 := fun t => c652 h _x3 _x2 h2 h3 h1 t
  have h5 : p true 3 6 := Classical.byContradiction (fun t => c18 h h4 t)
  have h6 : ¬ p false 1 6 := fun t => c424 h _x2 _x1 t h1 h3 h2
  have h7 : p true 1 6 := Classical.byContradiction (fun t => c11 h h6 t)
  have h8 : ¬ p false 1 3 := fun t => c4564 h t _x37 _x4 _x3 _x2 _x1
  have h9 : p true 1 3 := Classical.byContradiction (fun t => c8 h h8 t)
  have h10 : ¬ p true 2 4 := fun t => c4534 h t _x37 _x4 _x3 _x2 _x1
  have h11 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h10)
  have h12 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h13 : p true 0 5 := Classical.byContradiction (fun t => c5 h h12 t)
  have h14 : ¬ p false 1 2 := fun t => c4609 h h3 _x10 t h6 _x37 _x4 _x3 _x2 _x1
  have h15 : ¬ p false 2 3 := fun t => c66 h _x3 _x1 _x10 h3 h11 t
  have h16 : ¬ p false 0 6 := fun t => c406 h t _x1 _x10 h2 h11 h1
  have h17 : ¬ p false 5 6 := fun t => c416 h _x2 _x1 _x10 t h1 h11
  have h18 : ¬ p true 4 5 := fun t => c4628 h _x10 t h1 h2 h9 h11 _x37 h13 _x4 _x2 _x1
  have h19 : p true 1 2 := Classical.byContradiction (fun t => c7 h h14 t)
  have h20 : p true 2 3 := Classical.byContradiction (fun t => c12 h h15 t)
  have h21 : p true 0 6 := Classical.byContradiction (fun t => c6 h h16 t)
  have h22 : p true 5 6 := Classical.byContradiction (fun t => c21 h h17 t)
  have h23 : ¬ p true 0 2 := fun t => c313 h h13 t h19 h9 h5 h22
  have h24 : ¬ p true 0 3 := fun t => c357 h h13 t h20 h19 h7 h22
  have h25 : ¬ p true 0 1 := fun t => c265 h h13 t h19 h20 h5 h22
  have h26 : ¬ p true 1 5 := fun t => c371 h h21 h13 t h19 h20 h5
  have h27 : ¬ p true 3 5 := fun t => c381 h h21 h13 t h20 h19 h7
  have h28 : ¬ p true 2 5 := fun t => c375 h h21 h13 t h19 h9 h5
  have h29 : ¬ p true 0 4 := fun t => c261 h h21 t _x37 h20 h19 h7
  exact c1111 h h25 h23 h24 h29 h26 h28 h27 h18
theorem c4636 (_x40 : p true 4 5) (_x37 : p true 3 4) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p true 4 6 := fun t => c4627 h t _x37 _x4 _x3 _x2 _x1
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h0)
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c4600 h t _x37 _x4 _x3 _x2 _x1)
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c4634 h t _x37 _x4 _x3 _x2 _x1)
  have h4 : ¬ p false 3 6 := fun t => c652 h _x3 _x2 h2 h3 h1 t
  have h5 : p true 3 6 := Classical.byContradiction (fun t => c18 h h4 t)
  have h6 : ¬ p false 1 6 := fun t => c424 h _x2 _x1 t h1 h3 h2
  have h7 : p true 1 6 := Classical.byContradiction (fun t => c11 h h6 t)
  have h8 : ¬ p false 1 3 := fun t => c4564 h t _x37 _x4 _x3 _x2 _x1
  have h9 : p true 1 3 := Classical.byContradiction (fun t => c8 h h8 t)
  have h10 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h11 : p true 0 5 := Classical.byContradiction (fun t => c5 h h10 t)
  have h12 : ¬ p true 0 6 := fun t => c621 h t h11 _x40 _x37 h9 h7
  have h13 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h12)
  have h14 : ¬ p false 1 2 := fun t => c386 h h13 _x1 t h2 h3 h1
  have h15 : ¬ p false 2 3 := fun t => c674 h h13 _x3 t h2 h3 h1
  have h16 : p true 1 2 := Classical.byContradiction (fun t => c7 h h14 t)
  have h17 : p true 2 3 := Classical.byContradiction (fun t => c12 h h15 t)
  have h18 : ¬ p true 2 5 := fun t => c771 h h7 h16 t _x40 _x37 h5
  have h19 : ¬ p true 5 6 := fun t => c743 h h7 h16 h17 _x37 _x40 t
  exact c3860 h h19 h18 h14 h13 _x4 _x3 _x2 _x1
theorem c4637 (_x27 : p true 0 6) (_x40 : ¬ p true 4 5) (_x31 : p true 1 5) (_x39 : p true 3 6) (_x32 : p true 1 6) (_x19 : p false 4 5) (_x41 : ¬ p true 4 6) (_x14 : p false 2 5) (_x29 : p true 1 3) (_x37 : p true 3 4) (_x26 : p true 0 5) (_x3 : p false 0 3) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p true 0 4 := fun t => c601 h _x26 t _x37 _x39 _x32 _x31
  have h1 : ¬ p true 1 4 := fun t => c613 h _x27 _x26 _x31 t _x37 _x39
  have h2 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h1)
  have h3 : ¬ p false 2 3 := fun t => c54 h _x3 _x1 h2 _x19 _x14 t
  have h4 : p true 2 3 := Classical.byContradiction (fun t => c12 h h3 t)
  have h5 : ¬ p true 0 2 := fun t => c329 h _x26 t h4 _x39 _x32 _x31
  have h6 : ¬ p true 1 2 := fun t => c371 h _x27 _x26 _x31 t h4 _x39
  have h7 : ¬ p true 2 6 := fun t => c373 h _x27 _x26 _x31 _x29 h4 t
  have h8 : ¬ p true 2 5 := fun t => c377 h _x27 _x26 t h4 _x29 _x32
  exact c1499 h h5 h6 h8 h7 h0 h1 _x40 _x41
theorem c4638 (_x36 : p true 2 6) (_x38 : p true 3 5) (_x12 : ¬ p false 2 3) (_x7 : ¬ p false 1 2) (_x40 : ¬ p true 4 5) (_x31 : p true 1 5) (_x39 : p true 3 6) (_x32 : p true 1 6) (_x19 : p false 4 5) (_x41 : ¬ p true 4 6) (_x29 : p true 1 3) (_x34 : ¬ p true 2 4) (_x37 : p true 3 4) (_x26 : p true 0 5) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h3 : ¬ p true 2 5 := fun t => c4595 h h0 _x36 _x19 _x31 _x41 _x32 h1 t _x29 _x34 _x37 _x26 _x3 _x2
  have h4 : p true 5 6 := Classical.byContradiction (fun t => c3855 h _x36 _x38 _x39 _x32 _x12 h2 t h3 _x7 _x3 _x2 _x1)
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c3944 h _x29 _x36 h1 t h0 _x40 _x31 _x32 _x34 _x38 _x41 h4)
  exact c787 h h5 h1 _x36 h4 _x38 _x37
theorem c4639 (_x37 : p true 3 4) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c5 h h0 t)
  have h2 : ¬ p true 2 4 := fun t => c4534 h t _x37 _x4 _x3 _x2 _x1
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h2)
  have h4 : ¬ p false 1 3 := fun t => c4564 h t _x37 _x4 _x3 _x2 _x1
  have h5 : p true 1 3 := Classical.byContradiction (fun t => c8 h h4 t)
  have h6 : p false 2 5 := Classical.byContradiction (fun t => c4600 h t _x37 _x4 _x3 _x2 _x1)
  have h7 : ¬ p true 4 6 := fun t => c4627 h t _x37 _x4 _x3 _x2 _x1
  have h8 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h7)
  have h9 : p false 4 5 := Classical.byContradiction (fun t => c4634 h t _x37 _x4 _x3 _x2 _x1)
  have h10 : ¬ p false 1 6 := fun t => c424 h _x2 _x1 t h8 h9 h6
  have h11 : ¬ p false 3 6 := fun t => c652 h _x3 _x2 h6 h9 h8 t
  have h12 : p true 1 6 := Classical.byContradiction (fun t => c11 h h10 t)
  have h13 : p true 3 6 := Classical.byContradiction (fun t => c18 h h11 t)
  have h14 : ¬ p false 1 5 := fun t => c4635 h t _x37 _x4 _x3 _x2 _x1
  have h15 : p true 1 5 := Classical.byContradiction (fun t => c10 h h14 t)
  have h16 : ¬ p true 4 5 := fun t => c4636 h t _x37 _x4 _x3 _x2 _x1
  have h17 : ¬ p true 0 6 := fun t => c4637 h t h16 h15 h13 h12 h9 h7 h6 h5 _x37 h1 _x3 _x1
  have h18 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h17)
  have h19 : ¬ p false 1 2 := fun t => c386 h h18 _x1 t h6 h9 h8
  have h20 : ¬ p false 3 5 := fun t => c690 h h18 _x3 t h6 h3 h8
  have h21 : ¬ p false 2 3 := fun t => c674 h h18 _x3 t h6 h9 h8
  have h22 : p true 3 5 := Classical.byContradiction (fun t => c17 h h20 t)
  have h23 : ¬ p true 2 6 := fun t => c4638 h t h22 h21 h19 h16 h15 h13 h12 h9 h7 h5 h2 _x37 h1 _x3 _x2 _x1
  have h24 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h23)
  have h25 : ¬ p false 1 4 := fun t => c398 h h18 _x1 t h9 h6 h24
  have h26 : ¬ p false 3 4 := fun t => c686 h h18 _x3 t h9 h6 h24
  exact c1212 h h19 h25 h14 h10 h21 h26 h20 h11
theorem c4640 (_x10 : p false 1 5) (_x20 : ¬ p false 4 6) (_x7 : p false 1 2) (_x11 : p false 1 6) (_x14 : ¬ p false 2 5) (_x19 : ¬ p false 4 5) (_x29 : ¬ p true 1 3) (_x16 : p false 3 4) (_x5 : ¬ p false 0 5) (_x4 : p false 0 4) (_x2 : p false 0 2) : False := by
  have h0 : ¬ p false 3 6 := fun t => c198 h _x4 _x2 _x7 _x11 t _x16
  have h1 : p true 3 6 := Classical.byContradiction (fun t => c18 h h0 t)
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : ¬ p false 2 6 := fun t => c218 h _x4 _x2 t _x11 h3 _x16
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c15 h h4 t)
  have h6 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h7 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h8 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h9 : ¬ p false 3 5 := fun t => c78 h _x4 _x2 _x7 _x10 t _x16
  have h10 : p true 3 5 := Classical.byContradiction (fun t => c17 h h9 t)
  have h11 : p false 0 6 := Classical.byContradiction (fun t => c1868 h _x5 _x14 h9 _x19 t h4 h0 _x20)
  have h12 : ¬ p false 2 4 := fun t => c214 h h11 _x2 t _x16 h3 _x11
  have h13 : ¬ p false 5 6 := fun t => c594 h h11 _x4 _x16 h3 _x10 t
  have h14 : ¬ p false 2 3 := fun t => c260 h h11 _x4 _x16 t _x7 _x11
  have h15 : p true 2 4 := Classical.byContradiction (fun t => c13 h h12 t)
  have h16 : p true 5 6 := Classical.byContradiction (fun t => c21 h h13 t)
  have h17 : p true 2 3 := Classical.byContradiction (fun t => c12 h h14 t)
  have h18 : ¬ p true 0 3 := fun t => c699 h h8 t h1 h5 h15 h7
  exact c4090 h h7 h17 _x29 h5 _x11 h18 h15 _x7 h2 h6 h10 h16 _x4 _x2
theorem c4641 (_x7 : p false 1 2) (_x32 : ¬ p true 1 6) (_x14 : ¬ p false 2 5) (_x19 : ¬ p false 4 5) (_x29 : ¬ p true 1 3) (_x16 : p false 3 4) (_x5 : ¬ p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h2 : ¬ p false 2 6 := fun t => c218 h _x4 _x2 t h1 h0 _x16
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c15 h h2 t)
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h5 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h6 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h7 : ¬ p false 4 6 := fun t => c200 h _x3 _x2 _x7 h1 t _x16
  have h8 : ¬ p false 3 6 := fun t => c198 h _x4 _x2 _x7 h1 t _x16
  have h9 : p true 4 6 := Classical.byContradiction (fun t => c20 h h7 t)
  have h10 : p true 3 6 := Classical.byContradiction (fun t => c18 h h8 t)
  have h11 : ¬ p false 1 5 := fun t => c4640 h t h7 _x7 h1 _x14 _x19 _x29 _x16 _x5 _x4 _x2
  have h12 : p true 1 5 := Classical.byContradiction (fun t => c10 h h11 t)
  have h13 : p false 0 6 := Classical.byContradiction (fun t => c1878 h _x5 h11 _x14 _x19 t h2 h8 h7)
  have h14 : ¬ p false 2 4 := fun t => c214 h h13 _x2 t _x16 h0 h1
  have h15 : ¬ p false 2 3 := fun t => c260 h h13 _x4 _x16 t _x7 h1
  have h16 : p true 2 4 := Classical.byContradiction (fun t => c13 h h14 t)
  have h17 : p true 2 3 := Classical.byContradiction (fun t => c12 h h15 t)
  have h18 : ¬ p true 0 3 := fun t => c699 h h6 t h10 h3 h16 h5
  have h19 : ¬ p true 0 6 := fun t => c739 h t h6 h5 h16 h17 h10
  have h20 : ¬ p true 1 2 := fun t => c751 h h12 t h17 h10 h9 h5
  have h21 : ¬ p true 0 2 := fun t => c631 h h6 t h17 h10 h9 h5
  have h22 : ¬ p true 1 4 := fun t => c849 h h12 t h9 h10 h17 h4
  have h23 : ¬ p true 0 4 := fun t => c729 h h6 t h9 h10 h17 h4
  exact c905 h h21 h18 h23 h19 h20 _x29 h22 _x32
theorem c4642 (_x33 : p true 2 3) (_x34 : p true 2 4) (_x41 : p true 4 6) (_x39 : p true 3 6) (_x10 : p false 1 5) (_x28 : p true 1 2) (_x36 : p true 2 6) (_x32 : ¬ p true 1 6) (_x35 : p true 2 5) (_x40 : p true 4 5) (_x29 : ¬ p true 1 3) (_x16 : p false 3 4) (_x26 : p true 0 5) (_x4 : p false 0 4) : False := by
  have h0 : ¬ p true 0 3 := fun t => c699 h _x26 t _x39 _x36 _x34 _x40
  have h1 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h2 : ¬ p true 0 6 := fun t => c739 h t _x26 _x40 _x34 _x33 _x39
  have h3 : ¬ p true 1 5 := fun t => c751 h t _x28 _x33 _x39 _x41 _x40
  have h4 : ¬ p true 0 2 := fun t => c631 h _x26 t _x33 _x39 _x41 _x40
  have h5 : ¬ p true 0 4 := fun t => c729 h _x26 t _x41 _x39 _x33 _x35
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h2)
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c902 h h4 h0 h5 h2 _x29 t h3 _x32)
  have h8 : ¬ p false 3 5 := fun t => c598 h h6 _x4 _x16 t _x10 h1
  have h9 : ¬ p true 3 5 := fun t => c781 h h7 _x28 _x36 _x39 t _x40
  exact c17 h h8 h9
theorem c4643 (_x6 : p false 0 6) (_x12 : p false 2 3) (_x39 : p true 3 6) (_x10 : p false 1 5) (_x28 : p true 1 2) (_x36 : p true 2 6) (_x11 : p false 1 6) (_x40 : p true 4 5) (_x16 : p false 3 4) (_x4 : p false 0 4) (_x2 : p false 0 2) : False := by
  have h0 : ¬ p false 3 5 := fun t => c598 h _x6 _x4 _x16 t _x10 _x11
  have h1 : ¬ p false 1 4 := fun t => c206 h _x6 _x2 _x12 _x16 t _x11
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h h0 t)
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c9 h h1 t)
  exact c781 h h3 _x28 _x36 _x39 h2 _x40
theorem c4644 (_x12 : p false 2 3) (_x39 : p true 3 6) (_x10 : p false 1 5) (_x28 : p true 1 2) (_x15 : ¬ p false 2 6) (_x11 : p false 1 6) (_x14 : ¬ p false 2 5) (_x40 : p true 4 5) (_x16 : p false 3 4) (_x5 : ¬ p false 0 5) (_x4 : p false 0 4) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h2 : ¬ p false 0 6 := fun t => c4643 h t _x12 _x39 _x10 _x28 h0 _x11 _x40 _x16 _x4 _x2
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c6 h h2 t)
  have h4 : ¬ p true 1 4 := fun t => c499 h h3 h1 _x40 t _x28 h0
  have h5 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h4)
  have h6 : ¬ p false 3 6 := fun t => c208 h _x4 _x2 _x12 t _x11 h5
  have h7 : ¬ p false 3 5 := fun t => c88 h _x4 _x2 _x12 t _x10 h5
  exact c2351 h _x2 h7 _x5 _x14 _x10 h2 h6 _x11 _x15 _x12 _x1 _x16
theorem c4645 (_x13 : p false 2 4) (_x10 : p false 1 5) (_x7 : ¬ p false 1 2) (_x11 : p false 1 6) (_x14 : ¬ p false 2 5) (_x19 : ¬ p false 4 5) (_x8 : p false 1 3) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p true 3 4 := fun t => c4639 h t _x4 _x3 _x2 _x1
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h0)
  have h2 : ¬ p false 2 6 := fun t => c218 h _x4 _x2 t _x11 _x8 h1
  have h3 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h4 : ¬ p false 4 6 := fun t => c216 h _x3 _x2 _x13 t _x11 _x8
  have h5 : ¬ p false 3 6 := fun t => c184 h _x2 _x1 _x11 t h1 _x13
  have h6 : ¬ p false 0 6 := fun t => c214 h t _x2 _x13 h1 _x8 _x11
  have h7 : ¬ p false 3 5 := fun t => c4557 h _x10 h4 h2 _x7 _x19 _x14 t _x13 _x4 _x3 _x2 _x1
  exact c1868 h h3 _x14 h7 _x19 h6 h2 h5 h4
theorem c4646 (_x39 : p true 3 6) (_x10 : p false 1 5) (_x32 : ¬ p true 1 6) (_x14 : ¬ p false 2 5) (_x19 : ¬ p false 4 5) (_x29 : ¬ p true 1 3) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h2 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h3 : ¬ p true 3 4 := fun t => c4639 h t _x4 _x3 _x2 _x1
  have h4 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h3)
  have h5 : ¬ p false 1 2 := fun t => c4641 h t _x32 _x14 _x19 _x29 h4 h2 _x4 _x3 _x2
  have h6 : ¬ p false 2 4 := fun t => c4645 h t _x10 h5 h1 _x14 _x19 h0 _x4 _x3 _x2 _x1
  have h7 : p true 2 4 := Classical.byContradiction (fun t => c13 h h6 t)
  have h8 : p true 1 2 := Classical.byContradiction (fun t => c7 h h5 t)
  have h9 : ¬ p false 2 6 := fun t => c218 h _x4 _x2 t h1 h0 h4
  have h10 : p true 2 6 := Classical.byContradiction (fun t => c15 h h9 t)
  have h11 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h12 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h13 : p true 0 5 := Classical.byContradiction (fun t => c5 h h2 t)
  have h14 : ¬ p false 2 3 := fun t => c4644 h t _x39 _x10 h8 h9 h1 _x14 h12 h4 h2 _x4 _x2 _x1
  have h15 : p true 2 3 := Classical.byContradiction (fun t => c12 h h14 t)
  have h16 : ¬ p true 4 6 := fun t => c4642 h h15 h7 t _x39 _x10 h8 h10 _x32 h11 h12 _x29 h4 h13 _x4
  have h17 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h16)
  have h18 : ¬ p false 5 6 := fun t => c556 h _x4 _x3 h0 _x10 t h17
  have h19 : ¬ p false 3 5 := fun t => c572 h _x4 _x3 t _x10 h1 h17
  exact c1513 h h5 h14 h6 h9 h2 h19 _x19 h18
theorem c4647 (_x17 : ¬ p false 3 5) (_x33 : p true 2 3) (_x41 : p true 4 6) (_x21 : ¬ p false 5 6) (_x18 : p false 3 6) (_x13 : ¬ p false 2 4) (_x7 : ¬ p false 1 2) (_x15 : ¬ p false 2 6) (_x11 : p false 1 6) (_x19 : ¬ p false 4 5) (_x5 : ¬ p false 0 5) (_x4 : p false 0 4) (_x2 : p false 0 2) : False := by
  have h0 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : p false 2 3 := Classical.byContradiction (fun t => c1513 h _x7 t _x13 _x15 _x5 _x17 _x19 _x21)
  have h4 : ¬ p true 1 4 := fun t => c749 h t h1 _x33 h2 h0 _x41
  have h5 : ¬ p false 1 4 := fun t => c208 h _x4 _x2 h3 _x18 _x11 t
  exact c9 h h5 h4
theorem c4648 (_x33 : p true 2 3) (_x41 : p true 4 6) (_x21 : ¬ p false 5 6) (_x39 : ¬ p true 3 6) (_x13 : ¬ p false 2 4) (_x10 : p false 1 5) (_x7 : ¬ p false 1 2) (_x15 : ¬ p false 2 6) (_x32 : ¬ p true 1 6) (_x19 : ¬ p false 4 5) (_x37 : ¬ p true 3 4) (_x5 : ¬ p false 0 5) (_x4 : p false 0 4) (_x2 : p false 0 2) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h4 : ¬ p true 0 1 := fun t => c391 h h1 t h0 h2 _x41 h3
  have h5 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h6 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h7 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h8 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h9 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h10 : ¬ p true 0 3 := fun t => c673 h h1 t _x33 h7 _x41 h5
  have h11 : p false 3 5 := Classical.byContradiction (fun t => c4647 h t _x33 _x41 _x21 h6 _x13 _x7 _x15 h8 _x19 _x5 _x4 _x2)
  have h12 : ¬ p false 0 6 := fun t => c598 h t _x4 h9 h11 _x10 h8
  have h13 : p true 0 6 := Classical.byContradiction (fun t => c6 h h12 t)
  have h14 : ¬ p true 3 5 := fun t => c735 h h13 h1 t _x33 h7 _x41
  have h15 : ¬ p true 1 5 := fun t => c491 h h13 h1 t h0 h7 _x41
  have h16 : ¬ p true 1 4 := fun t => c499 h h13 h1 h3 t h0 h2
  exact c1243 h h4 h16 h15 _x32 h10 _x37 h14 _x39
theorem c4649 (_x41 : p true 4 6) (_x21 : ¬ p false 5 6) (_x39 : ¬ p true 3 6) (_x13 : ¬ p false 2 4) (_x10 : p false 1 5) (_x7 : ¬ p false 1 2) (_x32 : ¬ p true 1 6) (_x19 : ¬ p false 4 5) (_x29 : ¬ p true 1 3) (_x37 : ¬ p true 3 4) (_x5 : ¬ p false 0 5) (_x4 : p false 0 4) (_x2 : p false 0 2) : False := by
  have h0 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h1 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h5 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h6 : ¬ p false 2 6 := fun t => c218 h _x4 _x2 t h5 h3 h4
  have h7 : p true 2 6 := Classical.byContradiction (fun t => c15 h h6 t)
  have h8 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h9 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h10 : ¬ p true 0 1 := fun t => c391 h h9 t h2 h7 _x41 h8
  have h11 : ¬ p true 2 3 := fun t => c4648 h t _x41 _x21 _x39 _x13 _x10 _x7 h6 _x32 _x19 _x37 _x5 _x4 _x2
  have h12 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h11)
  have h13 : ¬ p false 1 4 := fun t => c208 h _x4 _x2 h12 h1 h5 t
  have h14 : p true 1 4 := Classical.byContradiction (fun t => c9 h h13 t)
  have h15 : ¬ p true 0 6 := fun t => c499 h t h9 h8 h14 h2 h7
  have h16 : ¬ p true 0 4 := fun t => c469 h h9 t h14 h2 h7 h0
  have h17 : ¬ p true 0 2 := fun t => c433 h h9 t h2 h14 _x41 h0
  exact c1005 h h10 h17 h16 h15 _x29 h11 _x37 _x39
theorem c4650 (_x10 : p false 1 5) (_x32 : ¬ p true 1 6) (_x14 : ¬ p false 2 5) (_x19 : ¬ p false 4 5) (_x29 : ¬ p true 1 3) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h1 : ¬ p true 3 4 := fun t => c4639 h t _x4 _x3 _x2 _x1
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h1)
  have h3 : ¬ p false 1 2 := fun t => c4641 h t _x32 _x14 _x19 _x29 h2 h0 _x4 _x3 _x2
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h5 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h6 : ¬ p false 2 6 := fun t => c218 h _x4 _x2 t h5 h4 h2
  have h7 : ¬ p false 2 4 := fun t => c4645 h t _x10 h3 h5 _x14 _x19 h4 _x4 _x3 _x2 _x1
  have h8 : ¬ p true 3 6 := fun t => c4646 h t _x10 _x32 _x14 _x19 _x29 _x4 _x3 _x2 _x1
  have h9 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h8)
  have h10 : ¬ p false 5 6 := fun t => c534 h _x4 _x1 _x10 t h9 h2
  have h11 : ¬ p true 4 6 := fun t => c4649 h t h10 h8 h7 _x10 h3 _x32 _x19 _x29 h1 h0 _x4 _x2
  have h12 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h11)
  have h13 : ¬ p false 2 3 := fun t => c204 h _x4 _x2 t h4 h5 h12
  have h14 : ¬ p false 3 5 := fun t => c572 h _x4 _x3 t _x10 h5 h12
  exact c1513 h h3 h13 h7 h6 h0 h14 _x19 h10
theorem c4651 (_x34 : p true 2 4) (_x33 : ¬ p true 2 3) (_x22 : ¬ p true 0 1) (_x41 : p true 4 6) (_x39 : p true 3 6) (_x31 : p true 1 5) (_x28 : p true 1 2) (_x36 : p true 2 6) (_x11 : p false 1 6) (_x35 : p true 2 5) (_x29 : ¬ p true 1 3) (_x37 : ¬ p true 3 4) (_x26 : p true 0 5) (_x2 : p false 0 2) : False := by
  have h0 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h1 : ¬ p true 0 4 := fun t => c489 h _x26 t _x41 _x36 _x28 _x31
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h3 : ¬ p true 0 6 := fun t => c491 h t _x26 _x31 _x28 _x34 _x41
  have h4 : ¬ p true 3 5 := fun t => c763 h _x31 _x28 _x34 _x41 _x39 t
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h3)
  have h6 : ¬ p true 1 4 := fun t => c3311 h h1 _x22 _x33 t _x31 _x37 _x41 h4 _x29 _x34 _x36 _x35
  have h7 : ¬ p false 1 4 := fun t => c206 h h5 _x2 h0 h2 t _x11
  exact c9 h h7 h6
theorem c4652 (_x41 : p true 4 6) (_x39 : p true 3 6) (_x32 : ¬ p true 1 6) (_x14 : ¬ p false 2 5) (_x19 : ¬ p false 4 5) (_x29 : ¬ p true 1 3) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 1 5 := fun t => c4650 h t _x32 _x14 _x19 _x29 _x4 _x3 _x2 _x1
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h h0 t)
  have h2 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h3 : ¬ p true 3 4 := fun t => c4639 h t _x4 _x3 _x2 _x1
  have h4 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h3)
  have h5 : ¬ p false 1 2 := fun t => c4641 h t _x32 _x14 _x19 _x29 h4 h2 _x4 _x3 _x2
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h h5 t)
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h8 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h9 : ¬ p false 2 6 := fun t => c218 h _x4 _x2 t h8 h7 h4
  have h10 : p true 2 6 := Classical.byContradiction (fun t => c15 h h9 t)
  have h11 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h12 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h13 : p true 0 5 := Classical.byContradiction (fun t => c5 h h2 t)
  have h14 : ¬ p true 0 1 := fun t => c391 h h13 t h6 h10 _x41 h12
  have h15 : ¬ p true 2 3 := fun t => c751 h h1 h6 t _x39 _x41 h12
  have h16 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h15)
  have h17 : ¬ p false 4 6 := fun t => c204 h _x4 _x2 h16 h7 h8 t
  have h18 : ¬ p true 2 4 := fun t => c4651 h t h15 h14 _x41 _x39 h1 h6 h10 h8 h11 _x29 h3 h13 _x2
  have h19 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h18)
  have h20 : ¬ p false 0 6 := fun t => c214 h t _x2 h19 h4 h7 h8
  exact c1967 h h17 h0 _x14 _x19 h2 _x1 h20 _x4 _x3 h16 h7 h19
theorem c4653 (_x20 : p false 4 6) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) (_x11 : p false 1 6) (_x19 : ¬ p false 4 5) (_x8 : p false 1 3) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p true 3 4 := fun t => c4639 h t _x4 _x3 _x2 _x1
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h0)
  have h2 : ¬ p false 2 6 := fun t => c218 h _x4 _x2 t _x11 _x8 h1
  have h3 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h4 : ¬ p false 2 4 := fun t => c216 h _x3 _x2 t _x20 _x11 _x8
  have h5 : ¬ p false 2 3 := fun t => c204 h _x4 _x2 t _x8 _x11 _x20
  have h6 : p false 5 6 := Classical.byContradiction (fun t => c1514 h _x7 h5 h4 h2 h3 _x10 _x19 t)
  have h7 : p false 3 5 := Classical.byContradiction (fun t => c1516 h _x7 h5 h4 h2 h3 _x10 t _x19)
  exact c508 h _x4 _x1 _x8 h7 h6 _x20
theorem c4654 (_x12 : ¬ p false 2 3) (_x13 : ¬ p false 2 4) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) (_x15 : ¬ p false 2 6) (_x11 : p false 1 6) (_x19 : ¬ p false 4 5) (_x16 : p false 3 4) (_x5 : ¬ p false 0 5) (_x4 : p false 0 4) (_x1 : p false 0 1) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c1514 h _x7 _x12 _x13 _x15 _x5 _x10 _x19 t)
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c1516 h _x7 _x12 _x13 _x15 _x5 _x10 t _x19)
  exact c546 h _x4 _x1 _x11 h0 h1 _x16
theorem c4655 (_x32 : ¬ p true 1 6) (_x14 : ¬ p false 2 5) (_x19 : ¬ p false 4 5) (_x29 : ¬ p true 1 3) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : ¬ p true 3 4 := fun t => c4639 h t _x4 _x3 _x2 _x1
  have h4 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h3)
  have h5 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h6 : p true 0 5 := Classical.byContradiction (fun t => c5 h h5 t)
  have h7 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h8 : ¬ p false 2 6 := fun t => c218 h _x4 _x2 t h7 h2 h4
  have h9 : p true 2 6 := Classical.byContradiction (fun t => c15 h h8 t)
  have h10 : ¬ p false 1 2 := fun t => c4641 h t _x32 _x14 _x19 _x29 h4 h5 _x4 _x3 _x2
  have h11 : p true 1 2 := Classical.byContradiction (fun t => c7 h h10 t)
  have h12 : ¬ p false 1 5 := fun t => c4650 h t _x32 _x14 _x19 _x29 _x4 _x3 _x2 _x1
  have h13 : p true 1 5 := Classical.byContradiction (fun t => c10 h h12 t)
  have h14 : ¬ p false 4 6 := fun t => c4653 h t h12 h10 h7 _x19 h2 _x4 _x3 _x2 _x1
  have h15 : p true 4 6 := Classical.byContradiction (fun t => c20 h h14 t)
  have h16 : ¬ p true 0 1 := fun t => c391 h h6 t h11 h9 h15 h1
  have h17 : ¬ p true 0 4 := fun t => c489 h h6 t h15 h9 h11 h13
  have h18 : ¬ p true 3 6 := fun t => c4652 h h15 t _x32 _x14 _x19 _x29 _x4 _x3 _x2 _x1
  have h19 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h18)
  have h20 : ¬ p false 2 4 := fun t => c184 h _x2 _x1 h7 h19 h4 t
  have h21 : p true 2 4 := Classical.byContradiction (fun t => c13 h h20 t)
  have h22 : ¬ p true 0 6 := fun t => c491 h t h6 h13 h11 h21 h15
  have h23 : p false 2 3 := Classical.byContradiction (fun t => c4654 h t h20 h12 h10 h8 h7 _x19 h4 h5 _x4 _x1)
  have h24 : ¬ p false 1 4 := fun t => c208 h _x4 _x2 h23 h19 h7 t
  have h25 : p true 1 4 := Classical.byContradiction (fun t => c9 h h24 t)
  have h26 : p true 3 5 := Classical.byContradiction (fun t => c3922 h h22 h17 h16 _x29 h3 h13 h9 h18 h25 t h15)
  have h27 : ¬ p true 2 3 := fun t => c847 h h13 h25 h15 h9 t h26
  exact c3299 h h17 h16 h27 h15 h13 h18 h25 h3 _x29 h21 h9 h0
theorem c4656 (_x7 : p false 1 2) (_x11 : p false 1 6) (_x10 : p false 1 5) (_x14 : ¬ p false 2 5) (_x19 : ¬ p false 4 5) (_x29 : ¬ p true 1 3) (_x16 : p false 3 4) (_x5 : ¬ p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) : False := by
  have h0 : ¬ p false 4 6 := fun t => c200 h _x3 _x2 _x7 _x11 t _x16
  exact c4640 h _x10 h0 _x7 _x11 _x14 _x19 _x29 _x16 _x5 _x4 _x2
theorem c4657 (_x11 : p false 1 6) (_x39 : p true 3 6) (_x10 : p false 1 5) (_x14 : ¬ p false 2 5) (_x19 : ¬ p false 4 5) (_x29 : ¬ p true 1 3) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 1 6 := Classical.byContradiction (fun t => c4655 h t _x14 _x19 _x29 _x4 _x3 _x2 _x1)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : ¬ p true 3 4 := fun t => c4639 h t _x4 _x3 _x2 _x1
  have h4 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h3)
  have h5 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h6 : p true 0 5 := Classical.byContradiction (fun t => c5 h h5 t)
  have h7 : ¬ p false 1 2 := fun t => c4656 h t _x11 _x10 _x14 _x19 _x29 h4 h5 _x4 _x3 _x2
  have h8 : p true 1 2 := Classical.byContradiction (fun t => c7 h h7 t)
  have h9 : ¬ p false 2 4 := fun t => c4645 h t _x10 h7 _x11 _x14 _x19 h2 _x4 _x3 _x2 _x1
  have h10 : p true 2 4 := Classical.byContradiction (fun t => c13 h h9 t)
  have h11 : ¬ p true 0 6 := fun t => c501 h t h6 h1 h10 h8 h0
  have h12 : ¬ p true 3 5 := fun t => c759 h h0 h8 h10 h1 t _x39
  have h13 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h11)
  have h14 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h12)
  exact c598 h h13 _x4 h4 h14 _x10 _x11
theorem c4659 (_x6 : p false 0 6) (_x15 : ¬ p false 2 6) (_x9 : p false 1 4) (_x17 : ¬ p false 3 5) (_x7 : p false 1 2) (_x11 : ¬ p false 1 6) (_x14 : ¬ p false 2 5) (_x19 : ¬ p false 4 5) (_x8 : p false 1 3) (_x16 : p false 3 4) (_x5 : ¬ p false 0 5) (_x2 : p false 0 2) : False := by
  have h0 : ¬ p false 4 6 := fun t => c190 h _x6 _x2 _x7 _x8 _x16 t
  have h1 : ¬ p false 3 6 := fun t => c194 h _x6 _x2 _x7 _x9 _x16 t
  exact c1867 h _x5 _x14 _x17 _x19 _x11 _x15 h1 h0
theorem c4660 (_x15 : ¬ p false 2 6) (_x9 : p false 1 4) (_x17 : ¬ p false 3 5) (_x7 : p false 1 2) (_x11 : ¬ p false 1 6) (_x14 : ¬ p false 2 5) (_x19 : ¬ p false 4 5) (_x8 : p false 1 3) (_x16 : p false 3 4) (_x5 : ¬ p false 0 5) (_x4 : p false 0 4) (_x2 : p false 0 2) : False := by
  have h0 : ¬ p false 0 6 := fun t => c4659 h t _x15 _x9 _x17 _x7 _x11 _x14 _x19 _x8 _x16 _x5 _x2
  have h1 : p false 3 6 := Classical.byContradiction (fun t => c1871 h _x5 _x14 _x17 _x19 h0 _x11 _x15 t)
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c1870 h _x5 _x14 _x17 _x19 h0 _x11 _x15 t)
  exact c192 h _x4 _x2 _x7 _x8 h1 h2
theorem c4661 (_x9 : p false 1 4) (_x17 : ¬ p false 3 5) (_x7 : p false 1 2) (_x11 : ¬ p false 1 6) (_x14 : ¬ p false 2 5) (_x19 : ¬ p false 4 5) (_x8 : p false 1 3) (_x16 : p false 3 4) (_x5 : ¬ p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) : False := by
  have h0 : p false 2 6 := Classical.byContradiction (fun t => c4660 h t _x9 _x17 _x7 _x11 _x14 _x19 _x8 _x16 _x5 _x4 _x2)
  have h1 : ¬ p false 4 6 := fun t => c228 h _x4 _x3 _x8 _x7 h0 t
  have h2 : ¬ p false 3 6 := fun t => c248 h _x4 _x3 t h0 _x7 _x9
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c1869 h _x5 _x14 _x17 _x19 t _x11 h2 h1)
  exact c242 h h3 _x3 _x16 _x9 _x7 h0
theorem c4662 (_x7 : p false 1 2) (_x11 : ¬ p false 1 6) (_x39 : p true 3 6) (_x10 : p false 1 5) (_x32 : p true 1 6) (_x14 : ¬ p false 2 5) (_x19 : ¬ p false 4 5) (_x8 : p false 1 3) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h2 : ¬ p true 3 4 := fun t => c4639 h t _x4 _x3 _x2 _x1
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h2)
  have h4 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h5 : ¬ p false 3 5 := fun t => c78 h _x4 _x2 _x7 _x10 t h3
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h h5 t)
  have h7 : ¬ p false 1 4 := fun t => c4661 h t h5 _x7 _x11 _x14 _x19 _x8 h3 h4 _x4 _x3 _x2
  have h8 : p true 1 4 := Classical.byContradiction (fun t => c9 h h7 t)
  have h9 : ¬ p true 2 4 := fun t => c831 h _x32 h8 t h0 h6 _x39
  have h10 : ¬ p true 2 3 := fun t => c843 h _x32 h8 h1 h0 t _x39
  have h11 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h9)
  have h12 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h10)
  have h13 : p false 2 6 := Classical.byContradiction (fun t => c2358 h _x14 _x2 h3 _x3 _x11 t _x4 h11 _x8 _x7 h12 _x1)
  have h14 : ¬ p false 4 6 := fun t => c228 h _x4 _x3 _x8 _x7 h13 t
  have h15 : ¬ p false 3 6 := fun t => c162 h _x4 _x1 _x8 t h13 h11
  have h16 : ¬ p false 0 6 := fun t => c158 h t _x1 _x8 h3 h11 h13
  exact c1869 h h4 _x14 h5 _x19 h16 _x11 h15 h14
theorem c4663 (_x13 : ¬ p false 2 4) (_x7 : ¬ p false 1 2) (_x11 : ¬ p false 1 6) (_x39 : p true 3 6) (_x10 : p false 1 5) (_x32 : p true 1 6) (_x14 : ¬ p false 2 5) (_x40 : p true 4 5) (_x29 : ¬ p true 1 3) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : ¬ p true 3 4 := fun t => c4639 h t _x4 _x3 _x2 _x1
  have h4 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h3)
  have h5 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h6 : p true 0 5 := Classical.byContradiction (fun t => c5 h h5 t)
  have h7 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h8 : ¬ p true 3 5 := fun t => c759 h _x32 h0 h7 _x40 t _x39
  have h9 : ¬ p true 0 6 := fun t => c501 h t h6 _x40 h7 h0 _x32
  have h10 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h8)
  have h11 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h9)
  have h12 : ¬ p false 5 6 := fun t => c594 h h11 _x4 h4 h2 _x10 t
  have h13 : ¬ p false 4 6 := fun t => c526 h h11 _x1 _x10 h10 h4 t
  have h14 : p true 5 6 := Classical.byContradiction (fun t => c21 h h12 t)
  have h15 : p true 4 6 := Classical.byContradiction (fun t => c20 h h13 t)
  have h16 : ¬ p true 0 4 := fun t => c477 h h6 t h7 h0 _x32 h14
  have h17 : ¬ p true 0 2 := fun t => c439 h h6 t h0 _x32 h15 _x40
  have h18 : ¬ p true 0 1 := fun t => c423 h h6 t _x32 h15 h7 h1
  have h19 : p true 2 3 := Classical.byContradiction (fun t => c1006 h h18 h17 h16 h9 _x29 t h3 h8)
  have h20 : ¬ p true 1 4 := fun t => c843 h _x32 t _x40 h1 h19 _x39
  have h21 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h20)
  have h22 : ¬ p false 2 3 := fun t => c88 h _x4 _x2 t h10 _x10 h21
  have h23 : ¬ p false 3 6 := fun t => c4408 h _x10 h21 _x11 t _x7 h10 h13 _x14 _x4 _x3 _x2
  exact c1562 h _x7 h22 _x13 _x14 _x11 h23 h13 h12
theorem c4664 (_x6 : p false 0 6) (_x17 : ¬ p false 3 5) (_x13 : p false 2 4) (_x28 : p true 1 2) (_x11 : ¬ p false 1 6) (_x39 : p true 3 6) (_x32 : p true 1 6) (_x14 : ¬ p false 2 5) (_x19 : ¬ p false 4 5) (_x8 : p false 1 3) (_x37 : ¬ p true 3 4) (_x5 : ¬ p false 0 5) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : ¬ p true 2 4 := fun t => c759 h _x32 _x28 t h0 h1 _x39
  have h3 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h4 : ¬ p true 0 2 := fun t => c319 h h3 t _x28 _x32 _x39 h1
  have h5 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h6 : ¬ p true 0 3 := fun t => c367 h h3 t _x39 _x32 _x28 h5
  have h7 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h8 : ¬ p false 2 6 := fun t => c158 h _x6 _x1 _x8 h7 _x13 t
  have h9 : p true 2 6 := Classical.byContradiction (fun t => c15 h h8 t)
  have h10 : ¬ p true 1 4 := fun t => c781 h t _x28 h9 _x39 h1 h0
  have h11 : ¬ p true 0 1 := fun t => c271 h h3 t _x28 h9 _x39 h1
  have h12 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h10)
  have h13 : ¬ p false 3 6 := fun t => c210 h _x6 _x2 _x13 h12 _x8 t
  have h14 : p false 4 6 := Classical.byContradiction (fun t => c1867 h _x5 _x14 _x17 _x19 _x11 h8 h13 t)
  have h15 : ¬ p false 2 3 := fun t => c2437 h _x2 _x1 h14 _x8 _x13 t _x14 h8
  have h16 : p true 2 3 := Classical.byContradiction (fun t => c12 h h15 t)
  have h17 : ¬ p true 4 6 := fun t => c747 h _x32 _x28 h16 h1 h0 t
  have h18 : ¬ p true 0 6 := fun t => c381 h t h3 h1 h16 _x28 _x32
  exact c1055 h h11 h4 h6 h18 h10 h2 _x37 h17
theorem c4666 (_x20 : p false 4 6) (_x12 : p false 2 3) (_x13 : p false 2 4) (_x14 : ¬ p false 2 5) (_x8 : p false 1 3) (_x4 : p false 0 4) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 2 6 := fun t => c156 h _x4 _x1 _x8 _x12 t _x20
  exact c2437 h _x2 _x1 _x20 _x8 _x13 _x12 _x14 h0
theorem c4667 (_x39 : p true 3 6) (_x10 : p false 1 5) (_x14 : ¬ p false 2 5) (_x19 : ¬ p false 4 5) (_x29 : ¬ p true 1 3) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 1 6 := Classical.byContradiction (fun t => c4655 h t _x14 _x19 _x29 _x4 _x3 _x2 _x1)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : ¬ p true 3 4 := fun t => c4639 h t _x4 _x3 _x2 _x1
  have h4 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h3)
  have h5 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h6 : p true 0 5 := Classical.byContradiction (fun t => c5 h h5 t)
  have h7 : ¬ p false 1 6 := fun t => c4657 h t _x39 _x10 _x14 _x19 _x29 _x4 _x3 _x2 _x1
  have h8 : ¬ p false 1 2 := fun t => c4662 h t h7 _x39 _x10 h0 _x14 _x19 h2 _x4 _x3 _x2 _x1
  have h9 : p true 1 2 := Classical.byContradiction (fun t => c7 h h8 t)
  have h10 : p false 2 4 := Classical.byContradiction (fun t => c4663 h t h8 h7 _x39 _x10 h0 _x14 h1 _x29 _x4 _x3 _x2 _x1)
  have h11 : ¬ p false 3 5 := fun t => c64 h _x2 _x1 _x10 t h4 h10
  have h12 : p true 3 5 := Classical.byContradiction (fun t => c17 h h11 t)
  have h13 : ¬ p false 0 6 := fun t => c4664 h t h11 h10 h9 h7 _x39 h0 _x14 _x19 h2 h3 h5 _x2 _x1
  have h14 : p true 0 6 := Classical.byContradiction (fun t => c6 h h13 t)
  have h15 : ¬ p true 2 3 := fun t => c381 h h14 h6 h12 t h9 h0
  have h16 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h15)
  have h17 : ¬ p false 4 6 := fun t => c4666 h t h16 h10 _x14 h2 _x4 _x2 _x1
  have h18 : p false 2 6 := Classical.byContradiction (fun t => c1870 h h5 _x14 h11 _x19 h13 h7 t h17)
  have h19 : p false 3 6 := Classical.byContradiction (fun t => c1869 h h5 _x14 h11 _x19 h13 h7 t h17)
  exact c162 h _x4 _x1 h2 h19 h18 h10
theorem c4668 (_x7 : p false 1 2) (_x18 : p false 3 6) (_x10 : p false 1 5) (_x32 : p true 1 6) (_x14 : ¬ p false 2 5) (_x19 : ¬ p false 4 5) (_x8 : p false 1 3) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h2 : ¬ p true 3 4 := fun t => c4639 h t _x4 _x3 _x2 _x1
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h2)
  have h4 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h5 : p true 0 5 := Classical.byContradiction (fun t => c5 h h4 t)
  have h6 : ¬ p false 1 6 := fun t => c198 h _x4 _x2 _x7 t _x18 h3
  have h7 : ¬ p false 3 5 := fun t => c78 h _x4 _x2 _x7 _x10 t h3
  have h8 : ¬ p false 4 6 := fun t => c192 h _x4 _x2 _x7 _x8 _x18 t
  have h9 : ¬ p false 2 6 := fun t => c150 h _x4 _x1 _x7 t _x18 h3
  have h10 : p true 3 5 := Classical.byContradiction (fun t => c17 h h7 t)
  have h11 : ¬ p false 1 4 := fun t => c4661 h t h7 _x7 h6 _x14 _x19 _x8 h3 h4 _x4 _x3 _x2
  have h12 : p true 4 6 := Classical.byContradiction (fun t => c20 h h8 t)
  have h13 : p true 2 6 := Classical.byContradiction (fun t => c15 h h9 t)
  have h14 : ¬ p false 2 4 := fun t => c2378 h h8 _x1 h7 h4 _x19 _x7 h6 t _x14 h9 h3
  have h15 : p true 1 4 := Classical.byContradiction (fun t => c9 h h11 t)
  have h16 : ¬ p true 0 2 := fun t => c459 h h5 t h13 _x32 h15 h1
  have h17 : p true 2 4 := Classical.byContradiction (fun t => c13 h h14 t)
  have h18 : ¬ p true 0 4 := fun t => c473 h h5 t h15 _x32 h13 h0
  exact c3064 h h18 h16 h10 _x32 h13 h1 h17 h12 h0 h15
theorem c4669 (_x11 : p false 1 6) (_x7 : ¬ p false 1 2) (_x18 : p false 3 6) (_x10 : p false 1 5) (_x32 : p true 1 6) (_x35 : p true 2 5) (_x19 : ¬ p false 4 5) (_x8 : p false 1 3) (_x16 : p false 3 4) (_x5 : ¬ p false 0 5) (_x4 : p false 0 4) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : ¬ p false 5 6 := fun t => c534 h _x4 _x1 _x10 t _x18 _x16
  have h2 : p true 5 6 := Classical.byContradiction (fun t => c21 h h1 t)
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h4 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h5 : ¬ p false 2 6 := fun t => c218 h _x4 _x2 t _x11 _x8 _x16
  have h6 : ¬ p false 2 4 := fun t => c184 h _x2 _x1 _x11 _x18 _x16 t
  have h7 : p true 2 6 := Classical.byContradiction (fun t => c15 h h5 t)
  have h8 : p true 2 4 := Classical.byContradiction (fun t => c13 h h6 t)
  have h9 : ¬ p true 0 6 := fun t => c501 h t h4 h3 h8 h0 _x32
  have h10 : ¬ p true 0 4 := fun t => c477 h h4 t h8 h0 _x32 h2
  have h11 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h9)
  have h12 : ¬ p false 3 5 := fun t => c598 h h11 _x4 _x16 t _x10 _x11
  have h13 : p true 3 5 := Classical.byContradiction (fun t => c17 h h12 t)
  have h14 : p false 2 3 := Classical.byContradiction (fun t => c1513 h _x7 t h6 h5 _x5 h12 _x19 h1)
  have h15 : ¬ p false 4 6 := fun t => c204 h _x4 _x2 h14 _x8 _x11 t
  have h16 : ¬ p false 1 4 := fun t => c208 h _x4 _x2 h14 _x18 _x11 t
  have h17 : p true 4 6 := Classical.byContradiction (fun t => c20 h h15 t)
  have h18 : p true 1 4 := Classical.byContradiction (fun t => c9 h h16 t)
  have h19 : ¬ p true 0 2 := fun t => c439 h h4 t h0 _x32 h17 h3
  exact c3064 h h10 h19 h13 _x32 h7 h3 h8 h17 _x35 h18
theorem c4670 (_x41 : p true 4 6) (_x38 : p true 3 5) (_x34 : p true 2 4) (_x28 : p true 1 2) (_x42 : p true 5 6) (_x39 : ¬ p true 3 6) (_x32 : p true 1 6) (_x40 : p true 4 5) (_x29 : ¬ p true 1 3) (_x37 : ¬ p true 3 4) (_x26 : p true 0 5) : False := by
  have h0 : ¬ p true 0 4 := fun t => c477 h _x26 t _x34 _x28 _x32 _x42
  have h1 : ¬ p true 0 1 := fun t => c385 h _x26 t _x28 _x34 _x41 _x42
  have h2 : ¬ p true 0 2 := fun t => c439 h _x26 t _x28 _x32 _x41 _x40
  have h3 : ¬ p true 2 3 := fun t => c747 h _x32 _x28 t _x38 _x40 _x41
  exact c3394 h h0 h2 h1 h3 _x39 _x40 _x29 _x37 _x32 _x34 _x28
theorem c4671 (_x17 : ¬ p false 3 5) (_x13 : ¬ p false 2 4) (_x7 : ¬ p false 1 2) (_x21 : ¬ p false 5 6) (_x39 : ¬ p true 3 6) (_x32 : p true 1 6) (_x19 : ¬ p false 4 5) (_x29 : ¬ p true 1 3) (_x37 : ¬ p true 3 4) (_x5 : ¬ p false 0 5) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h4 : ¬ p true 0 4 := fun t => c477 h h1 t h3 h2 _x32 h0
  have h5 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h6 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h8 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h9 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h10 : ¬ p true 4 6 := fun t => c4670 h t h9 h3 h2 h0 _x39 _x32 h6 _x29 _x37 h1
  have h11 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h10)
  have h12 : ¬ p false 2 6 := fun t => c160 h _x2 _x1 h7 h8 h11 t
  have h13 : p true 2 6 := Classical.byContradiction (fun t => c15 h h12 t)
  have h14 : p false 2 3 := Classical.byContradiction (fun t => c1513 h _x7 t _x13 h12 _x5 _x17 _x19 _x21)
  have h15 : ¬ p true 0 1 := fun t => c419 h h1 t _x32 h13 h3 h6
  have h16 : ¬ p false 1 4 := fun t => c176 h _x2 _x1 t h11 h5 h14
  have h17 : p true 1 4 := Classical.byContradiction (fun t => c9 h h16 t)
  have h18 : ¬ p true 2 3 := fun t => c827 h _x32 h17 h3 t h9 h0
  have h19 : ¬ p true 0 2 := fun t => c445 h h1 t h3 h17 _x32 h0
  exact c3394 h h4 h19 h15 h18 _x39 h6 _x29 _x37 _x32 h3 h2
theorem c4672 (_x13 : ¬ p false 2 4) (_x10 : p false 1 5) (_x14 : ¬ p false 2 5) (_x19 : ¬ p false 4 5) (_x29 : ¬ p true 1 3) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h1 : ¬ p true 3 4 := fun t => c4639 h t _x4 _x3 _x2 _x1
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h1)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h5 : p true 1 6 := Classical.byContradiction (fun t => c4655 h t _x14 _x19 _x29 _x4 _x3 _x2 _x1)
  have h6 : ¬ p true 3 6 := fun t => c4667 h t _x10 _x14 _x19 _x29 _x4 _x3 _x2 _x1
  have h7 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h6)
  have h8 : ¬ p false 1 2 := fun t => c4668 h t h7 _x10 h5 _x14 _x19 h3 _x4 _x3 _x2 _x1
  have h9 : ¬ p false 1 6 := fun t => c4669 h t h8 h7 _x10 h5 h4 _x19 h3 h2 h0 _x4 _x2 _x1
  have h10 : p true 1 2 := Classical.byContradiction (fun t => c7 h h8 t)
  have h11 : ¬ p false 5 6 := fun t => c534 h _x4 _x1 _x10 t h7 h2
  have h12 : p true 5 6 := Classical.byContradiction (fun t => c21 h h11 t)
  have h13 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h14 : p true 0 5 := Classical.byContradiction (fun t => c5 h h0 t)
  have h15 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h16 : ¬ p true 0 6 := fun t => c501 h t h14 h13 h15 h10 h5
  have h17 : p false 3 5 := Classical.byContradiction (fun t => c4671 h t _x13 h8 h11 h6 h5 _x19 _x29 h1 h0 _x2 _x1)
  have h18 : ¬ p false 4 6 := fun t => c528 h _x4 _x1 _x10 h17 h7 t
  have h19 : ¬ p false 2 6 := fun t => c292 h _x2 _x1 _x10 h17 h7 t
  have h20 : ¬ p false 1 4 := fun t => c4408 h _x10 t h9 h7 h8 h17 h18 _x14 _x4 _x3 _x2
  have h21 : p true 4 6 := Classical.byContradiction (fun t => c20 h h18 t)
  have h22 : p true 2 6 := Classical.byContradiction (fun t => c15 h h19 t)
  have h23 : p true 1 4 := Classical.byContradiction (fun t => c9 h h20 t)
  have h24 : ¬ p true 0 1 := fun t => c385 h h14 t h10 h15 h21 h12
  have h25 : ¬ p true 0 2 := fun t => c439 h h14 t h10 h5 h21 h13
  have h26 : ¬ p true 3 5 := fun t => c4670 h h21 t h15 h10 h12 h6 h5 h13 _x29 h1 h14
  exact c3595 h h16 h25 h24 h6 h5 h1 h23 _x29 h26 h22 h4
theorem c4673 (_x10 : p false 1 5) (_x14 : ¬ p false 2 5) (_x19 : ¬ p false 4 5) (_x29 : ¬ p true 1 3) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 1 6 := Classical.byContradiction (fun t => c4655 h t _x14 _x19 _x29 _x4 _x3 _x2 _x1)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : ¬ p true 3 4 := fun t => c4639 h t _x4 _x3 _x2 _x1
  have h5 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h4)
  have h6 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h7 : p true 0 5 := Classical.byContradiction (fun t => c5 h h6 t)
  have h8 : ¬ p true 3 6 := fun t => c4667 h t _x10 _x14 _x19 _x29 _x4 _x3 _x2 _x1
  have h9 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h8)
  have h10 : ¬ p false 1 2 := fun t => c4668 h t h9 _x10 h0 _x14 _x19 h3 _x4 _x3 _x2 _x1
  have h11 : p true 1 2 := Classical.byContradiction (fun t => c7 h h10 t)
  have h12 : ¬ p false 1 6 := fun t => c4669 h t h10 h9 _x10 h0 h1 _x19 h3 h5 h6 _x4 _x2 _x1
  have h13 : p false 2 4 := Classical.byContradiction (fun t => c4672 h t _x10 _x14 _x19 _x29 _x4 _x3 _x2 _x1)
  have h14 : ¬ p false 3 5 := fun t => c64 h _x2 _x1 _x10 t h5 h13
  have h15 : ¬ p false 4 6 := fun t => c164 h _x2 _x1 h3 h9 t h13
  have h16 : ¬ p false 2 6 := fun t => c162 h _x4 _x1 h3 h9 t h13
  have h17 : p true 3 5 := Classical.byContradiction (fun t => c17 h h14 t)
  have h18 : p true 4 6 := Classical.byContradiction (fun t => c20 h h15 t)
  have h19 : p false 0 6 := Classical.byContradiction (fun t => c1870 h h6 _x14 h14 _x19 t h12 h16 h15)
  have h20 : p true 2 6 := Classical.byContradiction (fun t => c15 h h16 t)
  have h21 : ¬ p true 2 3 := fun t => c747 h h0 h11 t h17 h2 h18
  have h22 : ¬ p true 0 1 := fun t => c391 h h7 t h11 h20 h18 h2
  have h23 : ¬ p true 0 2 := fun t => c439 h h7 t h11 h0 h18 h2
  have h24 : ¬ p true 0 4 := fun t => c487 h h7 t h18 h0 h11 h1
  have h25 : ¬ p false 1 4 := fun t => c210 h h19 _x2 h13 t h3 h9
  have h26 : p true 0 6 := Classical.byContradiction (fun t => c1005 h h22 h23 h24 t _x29 h21 h4 h8)
  have h27 : p true 1 4 := Classical.byContradiction (fun t => c9 h h25 t)
  exact c495 h h26 h7 h1 h11 h27 h18
theorem c4674 (_x11 : p false 1 6) (_x39 : p true 3 6) (_x7 : p false 1 2) (_x10 : ¬ p false 1 5) (_x32 : p true 1 6) (_x14 : ¬ p false 2 5) (_x19 : ¬ p false 4 5) (_x8 : p false 1 3) (_x16 : p false 3 4) (_x5 : ¬ p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h2 : ¬ p false 2 6 := fun t => c218 h _x4 _x2 t _x11 _x8 _x16
  have h3 : ¬ p false 3 6 := fun t => c198 h _x4 _x2 _x7 _x11 t _x16
  have h4 : ¬ p false 4 6 := fun t => c200 h _x3 _x2 _x7 _x11 t _x16
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c1878 h _x5 _x10 _x14 _x19 t h2 h3 h4)
  have h6 : ¬ p false 2 4 := fun t => c214 h h5 _x2 t _x16 _x8 _x11
  have h7 : ¬ p false 2 3 := fun t => c260 h h5 _x4 _x16 t _x7 _x11
  have h8 : p true 2 4 := Classical.byContradiction (fun t => c13 h h6 t)
  have h9 : p true 2 3 := Classical.byContradiction (fun t => c12 h h7 t)
  exact c859 h _x32 h0 h1 h8 h9 _x39
theorem c4675 (_x17 : ¬ p false 3 5) (_x34 : p true 2 4) (_x11 : ¬ p false 1 6) (_x39 : p true 3 6) (_x7 : p false 1 2) (_x32 : p true 1 6) (_x14 : ¬ p false 2 5) (_x19 : ¬ p false 4 5) (_x8 : p false 1 3) (_x16 : p false 3 4) (_x5 : ¬ p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : ¬ p false 1 4 := fun t => c4661 h t _x17 _x7 _x11 _x14 _x19 _x8 _x16 _x5 _x4 _x3 _x2
  have h3 : ¬ p true 1 4 := fun t => c831 h _x32 t _x34 h0 h1 _x39
  exact c9 h h2 h3
theorem c4676 (_x15 : ¬ p false 2 6) (_x9 : p false 1 4) (_x20 : ¬ p false 4 6) (_x11 : ¬ p false 1 6) (_x7 : p false 1 2) (_x10 : ¬ p false 1 5) (_x14 : ¬ p false 2 5) (_x19 : ¬ p false 4 5) (_x16 : p false 3 4) (_x5 : ¬ p false 0 5) (_x2 : p false 0 2) : False := by
  have h0 : p false 3 6 := Classical.byContradiction (fun t => c1877 h _x5 _x10 _x14 _x19 _x11 _x15 t _x20)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c1880 h _x5 _x10 _x14 _x19 t _x11 _x15 _x20)
  exact c194 h h1 _x2 _x7 _x9 _x16 h0
theorem c4677 (_x9 : p false 1 4) (_x20 : ¬ p false 4 6) (_x11 : ¬ p false 1 6) (_x7 : p false 1 2) (_x10 : ¬ p false 1 5) (_x14 : ¬ p false 2 5) (_x19 : ¬ p false 4 5) (_x16 : p false 3 4) (_x5 : ¬ p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) : False := by
  have h0 : p false 2 6 := Classical.byContradiction (fun t => c4676 h t _x9 _x20 _x11 _x7 _x10 _x14 _x19 _x16 _x5 _x2)
  have h1 : ¬ p false 3 6 := fun t => c248 h _x4 _x3 t h0 _x7 _x9
  have h2 : ¬ p false 0 6 := fun t => c242 h t _x3 _x16 _x9 _x7 h0
  exact c1879 h _x5 _x10 _x14 _x19 h2 _x11 h1 _x20
theorem c4678 (_x20 : ¬ p false 4 6) (_x42 : p true 5 6) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x7 : p false 1 2) (_x10 : ¬ p false 1 5) (_x32 : p true 1 6) (_x14 : ¬ p false 2 5) (_x19 : ¬ p false 4 5) (_x8 : p false 1 3) (_x16 : p false 3 4) (_x5 : ¬ p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) : False := by
  have h0 : ¬ p false 1 6 := fun t => c4674 h t _x39 _x7 _x10 _x32 _x14 _x19 _x8 _x16 _x5 _x4 _x3 _x2
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h4 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h5 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h6 : ¬ p true 0 2 := fun t => c449 h h4 t _x34 h5 _x32 h1
  have h7 : ¬ p false 1 4 := fun t => c4677 h t _x20 h0 _x7 _x10 _x14 _x19 _x16 _x5 _x4 _x3 _x2
  have h8 : p true 1 4 := Classical.byContradiction (fun t => c9 h h7 t)
  have h9 : ¬ p true 3 5 := fun t => c831 h _x32 h8 _x34 h2 t _x39
  have h10 : ¬ p true 0 6 := fun t => c497 h t h4 h2 _x34 h8 _x32
  have h11 : ¬ p true 2 6 := fun t => c3074 h h6 h1 h9 _x32 t h3 _x42 _x34 h5 h2 h8
  have h12 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h10)
  have h13 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h11)
  exact c258 h h12 _x4 _x16 _x8 _x7 h13
theorem c4679 (_x34 : p true 2 4) (_x39 : p true 3 6) (_x7 : p false 1 2) (_x10 : ¬ p false 1 5) (_x32 : p true 1 6) (_x14 : ¬ p false 2 5) (_x19 : ¬ p false 4 5) (_x8 : p false 1 3) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h1 : ¬ p true 3 4 := fun t => c4639 h t _x4 _x3 _x2 _x1
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h1)
  have h3 : ¬ p false 1 6 := fun t => c4674 h t _x39 _x7 _x10 _x32 _x14 _x19 _x8 h2 h0 _x4 _x3 _x2
  have h4 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h5 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h6 : ¬ p true 2 3 := fun t => c859 h _x32 h4 h5 _x34 t _x39
  have h7 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h6)
  have h8 : p false 3 5 := Classical.byContradiction (fun t => c4675 h t _x34 h3 _x39 _x7 _x32 _x14 _x19 _x8 h2 h0 _x4 _x3 _x2)
  have h9 : ¬ p false 5 6 := fun t => c4550 h t _x10 _x7 _x19 _x14 h8 _x8 _x4 _x3 _x2 _x1
  have h10 : p true 5 6 := Classical.byContradiction (fun t => c21 h h9 t)
  have h11 : p false 4 6 := Classical.byContradiction (fun t => c4678 h t h10 _x34 _x39 _x7 _x10 _x32 _x14 _x19 _x8 h2 h0 _x4 _x3 _x2)
  have h12 : ¬ p false 3 6 := fun t => c192 h _x4 _x2 _x7 _x8 t h11
  have h13 : ¬ p false 2 6 := fun t => c228 h _x4 _x3 _x8 _x7 t h11
  have h14 : ¬ p false 0 6 := fun t => c142 h t _x1 _x7 h7 h2 h11
  exact c1881 h h0 _x10 _x14 _x19 h14 h3 h13 h12
theorem c4680 (_x39 : p true 3 6) (_x7 : p false 1 2) (_x10 : ¬ p false 1 5) (_x32 : p true 1 6) (_x14 : ¬ p false 2 5) (_x19 : ¬ p false 4 5) (_x8 : p false 1 3) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p true 3 4 := fun t => c4639 h t _x4 _x3 _x2 _x1
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h0)
  have h2 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h3 : ¬ p false 1 6 := fun t => c4674 h t _x39 _x7 _x10 _x32 _x14 _x19 _x8 h1 h2 _x4 _x3 _x2
  have h4 : ¬ p true 2 4 := fun t => c4679 h t _x39 _x7 _x10 _x32 _x14 _x19 _x8 _x4 _x3 _x2 _x1
  have h5 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h4)
  have h6 : p false 2 6 := Classical.byContradiction (fun t => c2385 h _x10 _x1 h1 _x7 h3 h5 _x8 _x14 t _x3 _x4)
  have h7 : ¬ p false 4 6 := fun t => c228 h _x4 _x3 _x8 _x7 h6 t
  have h8 : ¬ p false 3 6 := fun t => c162 h _x4 _x1 _x8 t h6 h5
  have h9 : ¬ p false 0 6 := fun t => c158 h t _x1 _x8 h1 h5 h6
  exact c1879 h h2 _x10 _x14 _x19 h9 h3 h8 h7
theorem c4681 (_x7 : p false 1 2) (_x14 : ¬ p false 2 5) (_x19 : ¬ p false 4 5) (_x29 : ¬ p true 1 3) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 1 5 := fun t => c4673 h t _x14 _x19 _x29 _x4 _x3 _x2 _x1
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h h0 t)
  have h2 : p true 1 6 := Classical.byContradiction (fun t => c4655 h t _x14 _x19 _x29 _x4 _x3 _x2 _x1)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h4 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h6 : ¬ p true 3 4 := fun t => c4639 h t _x4 _x3 _x2 _x1
  have h7 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h6)
  have h8 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h9 : p true 0 5 := Classical.byContradiction (fun t => c5 h h8 t)
  have h10 : ¬ p true 3 6 := fun t => c4680 h t _x7 h0 h2 _x14 _x19 h5 _x4 _x3 _x2 _x1
  have h11 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h10)
  have h12 : ¬ p false 1 6 := fun t => c198 h _x4 _x2 _x7 t h11 h7
  have h13 : ¬ p false 4 6 := fun t => c192 h _x4 _x2 _x7 h5 h11 t
  have h14 : ¬ p false 2 6 := fun t => c150 h _x4 _x1 _x7 t h11 h7
  have h15 : p true 4 6 := Classical.byContradiction (fun t => c20 h h13 t)
  have h16 : ¬ p false 1 4 := fun t => c4677 h t h13 h12 _x7 h0 _x14 _x19 h7 h8 _x4 _x3 _x2
  have h17 : p true 2 6 := Classical.byContradiction (fun t => c15 h h14 t)
  have h18 : ¬ p false 2 4 := fun t => c2385 h h0 _x1 h7 _x7 h12 t h5 _x14 h14 _x3 _x4
  have h19 : p true 1 4 := Classical.byContradiction (fun t => c9 h h16 t)
  have h20 : p true 2 4 := Classical.byContradiction (fun t => c13 h h18 t)
  have h21 : p true 3 5 := Classical.byContradiction (fun t => c3369 h h1 h4 h3 h6 h15 h19 t _x29 h2 h20 h17)
  have h22 : ¬ p true 2 3 := fun t => c845 h h2 h19 h4 h21 t h17
  have h23 : ¬ p true 0 1 := fun t => c403 h h9 t h19 h15 h17 h3
  exact c3355 h h23 h19 h22 h10 h1 h6 h15 _x29 h2 h20 h17 h3
theorem c4682 (_x11 : p false 1 6) (_x39 : p true 3 6) (_x14 : ¬ p false 2 5) (_x19 : ¬ p false 4 5) (_x29 : ¬ p true 1 3) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 1 2 := fun t => c4681 h t _x14 _x19 _x29 _x4 _x3 _x2 _x1
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h h0 t)
  have h2 : ¬ p false 1 5 := fun t => c4673 h t _x14 _x19 _x29 _x4 _x3 _x2 _x1
  have h3 : p true 1 5 := Classical.byContradiction (fun t => c10 h h2 t)
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h5 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h7 : ¬ p true 3 4 := fun t => c4639 h t _x4 _x3 _x2 _x1
  have h8 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h7)
  have h9 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h10 : p true 0 5 := Classical.byContradiction (fun t => c5 h h9 t)
  have h11 : ¬ p false 2 6 := fun t => c218 h _x4 _x2 t _x11 h6 h8
  have h12 : ¬ p false 4 6 := fun t => c4653 h t h2 h0 _x11 _x19 h6 _x4 _x3 _x2 _x1
  have h13 : p true 2 6 := Classical.byContradiction (fun t => c15 h h11 t)
  have h14 : p true 4 6 := Classical.byContradiction (fun t => c20 h h12 t)
  have h15 : ¬ p true 0 1 := fun t => c391 h h10 t h1 h13 h14 h5
  have h16 : ¬ p true 2 3 := fun t => c751 h h3 h1 t _x39 h14 h5
  have h17 : ¬ p true 2 4 := fun t => c4651 h t h16 h15 h14 _x39 h3 h1 h13 _x11 h4 _x29 h7 h10 _x2
  have h18 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h16)
  have h19 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h17)
  have h20 : p false 0 6 := Classical.byContradiction (fun t => c1967 h h12 h2 _x14 _x19 h9 _x1 t _x4 _x3 h18 h6 h19)
  exact c214 h h20 _x2 h19 h8 h6 _x11
theorem c4683 (_x34 : p true 2 4) (_x33 : ¬ p true 2 3) (_x41 : p true 4 6) (_x39 : p true 3 6) (_x28 : p true 1 2) (_x32 : p true 1 6) (_x35 : p true 2 5) (_x40 : p true 4 5) (_x29 : ¬ p true 1 3) (_x37 : ¬ p true 3 4) (_x26 : p true 0 5) : False := by
  have h0 : ¬ p true 0 4 := fun t => c487 h _x26 t _x41 _x32 _x28 _x35
  have h1 : ¬ p true 0 2 := fun t => c439 h _x26 t _x28 _x32 _x41 _x40
  have h2 : ¬ p true 0 1 := fun t => c423 h _x26 t _x32 _x41 _x34 _x35
  have h3 : ¬ p true 3 5 := fun t => c759 h _x32 _x28 _x34 _x40 t _x39
  have h4 : ¬ p true 0 6 := fun t => c501 h t _x26 _x40 _x34 _x28 _x32
  exact c1006 h h2 h1 h0 h4 _x29 _x33 _x37 h3
theorem c4684 (_x20 : ¬ p false 4 6) (_x39 : p true 3 6) (_x14 : ¬ p false 2 5) (_x19 : ¬ p false 4 5) (_x29 : ¬ p true 1 3) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 1 6 := fun t => c4682 h t _x39 _x14 _x19 _x29 _x4 _x3 _x2 _x1
  have h1 : ¬ p false 1 2 := fun t => c4681 h t _x14 _x19 _x29 _x4 _x3 _x2 _x1
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h h1 t)
  have h3 : ¬ p false 1 5 := fun t => c4673 h t _x14 _x19 _x29 _x4 _x3 _x2 _x1
  have h4 : p true 1 5 := Classical.byContradiction (fun t => c10 h h3 t)
  have h5 : p true 1 6 := Classical.byContradiction (fun t => c4655 h t _x14 _x19 _x29 _x4 _x3 _x2 _x1)
  have h6 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h7 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h9 : ¬ p true 3 4 := fun t => c4639 h t _x4 _x3 _x2 _x1
  have h10 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h9)
  have h11 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h12 : p true 0 5 := Classical.byContradiction (fun t => c5 h h11 t)
  have h13 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h14 : ¬ p true 2 3 := fun t => c751 h h4 h2 t _x39 h13 h7
  have h15 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h14)
  have h16 : ¬ p true 2 4 := fun t => c4683 h t h14 h13 _x39 h2 h5 h6 h7 _x29 h9 h12
  have h17 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h16)
  have h18 : p false 0 6 := Classical.byContradiction (fun t => c1967 h _x20 h3 _x14 _x19 h11 _x1 t _x4 _x3 h15 h8 h17)
  have h19 : ¬ p false 2 6 := fun t => c158 h h18 _x1 h8 h10 h17 t
  have h20 : p false 3 5 := Classical.byContradiction (fun t => c4664 h h18 t h17 h2 h0 _x39 h5 _x14 _x19 h8 h9 h11 _x2 _x1)
  have h21 : p true 2 6 := Classical.byContradiction (fun t => c15 h h19 t)
  have h22 : p false 3 6 := Classical.byContradiction (fun t => c1877 h h11 h3 _x14 _x19 h0 h19 t _x20)
  have h23 : ¬ p false 5 6 := fun t => c634 h h18 _x2 h17 h10 h20 t
  have h24 : ¬ p false 1 4 := fun t => c210 h h18 _x2 h17 t h8 h22
  have h25 : p true 5 6 := Classical.byContradiction (fun t => c21 h h23 t)
  have h26 : p true 1 4 := Classical.byContradiction (fun t => c9 h h24 t)
  have h27 : p true 3 5 := Classical.byContradiction (fun t => c3598 h h13 h4 h5 h9 h7 h26 _x29 h25 t h21 h6 h2)
  exact c781 h h26 h2 h21 _x39 h27 h7
theorem c4685 (_x34 : p true 2 4) (_x36 : p true 2 6) (_x20 : p false 4 6) (_x39 : p true 3 6) (_x28 : p true 1 2) (_x31 : p true 1 5) (_x32 : p true 1 6) (_x35 : p true 2 5) (_x40 : p true 4 5) (_x29 : ¬ p true 1 3) (_x37 : ¬ p true 3 4) (_x26 : p true 0 5) (_x2 : p false 0 2) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : ¬ p true 2 3 := fun t => c859 h _x32 _x31 _x40 _x34 t _x39
  have h2 : ¬ p true 0 1 := fun t => c419 h _x26 t _x32 _x36 _x34 _x40
  have h3 : ¬ p true 3 5 := fun t => c759 h _x32 _x28 _x34 _x40 t _x39
  have h4 : ¬ p true 0 6 := fun t => c501 h t _x26 _x40 _x34 _x28 _x32
  have h5 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h1)
  have h6 : p true 0 2 := Classical.byContradiction (fun t => c3436 h t h2 _x31 _x40 h1 _x29 _x37 h3 _x32 _x34 _x36 _x35 _x28)
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h4)
  have h8 : ¬ p true 1 4 := fun t => c459 h _x26 h6 _x36 _x32 t _x40
  have h9 : ¬ p false 1 4 := fun t => c202 h h7 _x2 h5 h0 t _x20
  exact c9 h h9 h8
theorem c4686 (_x39 : p true 3 6) (_x14 : ¬ p false 2 5) (_x19 : ¬ p false 4 5) (_x29 : ¬ p true 1 3) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 1 2 := fun t => c4681 h t _x14 _x19 _x29 _x4 _x3 _x2 _x1
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h h0 t)
  have h2 : ¬ p false 1 5 := fun t => c4673 h t _x14 _x19 _x29 _x4 _x3 _x2 _x1
  have h3 : p true 1 5 := Classical.byContradiction (fun t => c10 h h2 t)
  have h4 : p true 1 6 := Classical.byContradiction (fun t => c4655 h t _x14 _x19 _x29 _x4 _x3 _x2 _x1)
  have h5 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h6 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h8 : ¬ p true 3 4 := fun t => c4639 h t _x4 _x3 _x2 _x1
  have h9 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h8)
  have h10 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h11 : p true 0 5 := Classical.byContradiction (fun t => c5 h h10 t)
  have h12 : ¬ p true 0 3 := fun t => c367 h h11 t _x39 h4 h1 h5
  have h13 : p false 4 6 := Classical.byContradiction (fun t => c4684 h t _x39 _x14 _x19 _x29 _x4 _x3 _x2 _x1)
  have h14 : ¬ p false 2 6 := fun t => c160 h _x2 _x1 h7 h9 h13 t
  have h15 : p true 2 6 := Classical.byContradiction (fun t => c15 h h14 t)
  have h16 : ¬ p true 2 4 := fun t => c4685 h t h15 h13 _x39 h1 h3 h4 h5 h6 _x29 h8 h11 _x2
  have h17 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h16)
  have h18 : ¬ p false 2 3 := fun t => c2437 h _x2 _x1 h13 h7 h17 t _x14 h14
  have h19 : p true 2 3 := Classical.byContradiction (fun t => c12 h h18 t)
  have h20 : ¬ p true 0 2 := fun t => c329 h h11 t h19 _x39 h4 h3
  have h21 : ¬ p true 1 4 := fun t => c843 h h4 t h6 h5 h19 _x39
  have h22 : ¬ p true 0 1 := fun t => c303 h h11 t h4 _x39 h19 h5
  have h23 : ¬ p true 4 6 := fun t => c751 h h3 h1 h19 _x39 t h6
  have h24 : ¬ p true 0 6 := fun t => c371 h t h11 h3 h1 h19 _x39
  exact c1055 h h22 h20 h12 h24 h21 h16 h8 h23
theorem c4687 (_x34 : p true 2 4) (_x41 : p true 4 6) (_x39 : ¬ p true 3 6) (_x28 : p true 1 2) (_x31 : p true 1 5) (_x32 : p true 1 6) (_x35 : p true 2 5) (_x40 : p true 4 5) (_x29 : ¬ p true 1 3) (_x37 : ¬ p true 3 4) (_x26 : p true 0 5) : False := by
  have h0 : ¬ p true 0 4 := fun t => c487 h _x26 t _x41 _x32 _x28 _x35
  have h1 : ¬ p true 0 2 := fun t => c439 h _x26 t _x28 _x32 _x41 _x40
  have h2 : ¬ p true 0 6 := fun t => c501 h t _x26 _x40 _x34 _x28 _x32
  have h3 : ¬ p true 0 1 := fun t => c423 h _x26 t _x32 _x41 _x34 _x35
  have h4 : p true 2 3 := Classical.byContradiction (fun t => c3394 h h0 h1 h3 t _x39 _x40 _x29 _x37 _x32 _x34 _x28)
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c1003 h h3 h1 h0 h2 _x29 _x37 t _x39)
  exact c855 h _x32 _x31 h5 h4 _x34 _x41
theorem c4688 (_x30 : p true 1 4) (_x22 : ¬ p true 0 1) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x36 : p true 2 6) (_x41 : p true 4 6) (_x31 : p true 1 5) (_x32 : p true 1 6) (_x23 : ¬ p true 0 2) (_x39 : ¬ p true 3 6) (_x37 : ¬ p true 3 4) (_x35 : p true 2 5) : False := by
  have h0 : p true 2 3 := Classical.byContradiction (fun t => c3514 h _x23 _x22 _x39 _x30 _x41 t _x31 _x37 _x32 _x29 _x36 _x35 _x28)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c3596 h _x23 _x22 _x39 _x41 _x31 _x32 _x37 _x30 _x29 t _x36 _x35 _x28)
  exact c847 h _x31 _x30 _x41 _x36 h0 h1
theorem c4689 (_x20 : ¬ p false 4 6) (_x39 : ¬ p true 3 6) (_x28 : p true 1 2) (_x10 : ¬ p false 1 5) (_x32 : p true 1 6) (_x14 : ¬ p false 2 5) (_x19 : ¬ p false 4 5) (_x29 : ¬ p true 1 3) (_x37 : ¬ p true 3 4) (_x5 : ¬ p false 0 5) (_x4 : p false 0 4) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h5 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h6 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h7 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h8 : ¬ p true 0 2 := fun t => c439 h h6 t _x28 _x32 h7 h3
  have h9 : ¬ p true 2 4 := fun t => c4687 h t h7 _x39 _x28 h1 _x32 h2 h3 _x29 _x37 h6
  have h10 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h9)
  have h11 : ¬ p false 1 6 := fun t => c184 h _x2 _x1 t h0 h5 h10
  have h12 : ¬ p false 2 6 := fun t => c162 h _x4 _x1 h4 h0 t h10
  have h13 : p true 2 6 := Classical.byContradiction (fun t => c15 h h12 t)
  have h14 : p false 0 6 := Classical.byContradiction (fun t => c1880 h _x5 _x10 _x14 _x19 t h11 h12 _x20)
  have h15 : ¬ p true 0 1 := fun t => c391 h h6 t _x28 h13 h7 h3
  have h16 : ¬ p false 1 4 := fun t => c210 h h14 _x2 h10 t h4 h0
  have h17 : p true 1 4 := Classical.byContradiction (fun t => c9 h h16 t)
  exact c4688 h h17 h15 _x28 _x29 h13 h7 h1 _x32 h8 _x39 _x37 h2
theorem c4690 (_x12 : ¬ p false 2 3) (_x13 : ¬ p false 2 4) (_x15 : ¬ p false 2 6) (_x20 : p false 4 6) (_x7 : ¬ p false 1 2) (_x10 : ¬ p false 1 5) (_x19 : ¬ p false 4 5) (_x8 : p false 1 3) (_x5 : ¬ p false 0 5) (_x4 : p false 0 4) (_x1 : p false 0 1) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c1514 h _x7 _x12 _x13 _x15 _x5 _x10 _x19 t)
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c1516 h _x7 _x12 _x13 _x15 _x5 _x10 t _x19)
  exact c508 h _x4 _x1 _x8 h1 h0 _x20
theorem c4691 (_x14 : ¬ p false 2 5) (_x19 : ¬ p false 4 5) (_x29 : ¬ p true 1 3) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : ¬ p true 3 4 := fun t => c4639 h t _x4 _x3 _x2 _x1
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h2)
  have h4 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h5 : p true 0 5 := Classical.byContradiction (fun t => c5 h h4 t)
  have h6 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h7 : p true 1 6 := Classical.byContradiction (fun t => c4655 h t _x14 _x19 _x29 _x4 _x3 _x2 _x1)
  have h8 : ¬ p false 1 5 := fun t => c4673 h t _x14 _x19 _x29 _x4 _x3 _x2 _x1
  have h9 : p true 1 5 := Classical.byContradiction (fun t => c10 h h8 t)
  have h10 : ¬ p false 1 2 := fun t => c4681 h t _x14 _x19 _x29 _x4 _x3 _x2 _x1
  have h11 : p true 1 2 := Classical.byContradiction (fun t => c7 h h10 t)
  have h12 : ¬ p true 3 6 := fun t => c4686 h t _x14 _x19 _x29 _x4 _x3 _x2 _x1
  have h13 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h12)
  have h14 : p false 4 6 := Classical.byContradiction (fun t => c4689 h t h12 h11 h8 h7 _x14 _x19 _x29 h2 h4 _x4 _x2 _x1)
  have h15 : ¬ p false 2 6 := fun t => c160 h _x2 _x1 h1 h3 h14 t
  have h16 : ¬ p false 2 4 := fun t => c164 h _x2 _x1 h1 h13 h14 t
  have h17 : p true 2 6 := Classical.byContradiction (fun t => c15 h h15 t)
  have h18 : p true 2 4 := Classical.byContradiction (fun t => c13 h h16 t)
  have h19 : ¬ p true 0 1 := fun t => c419 h h5 t h7 h17 h18 h0
  have h20 : ¬ p true 0 4 := fun t => c481 h h5 t h18 h17 h7 h9
  have h21 : ¬ p true 0 6 := fun t => c501 h t h5 h0 h18 h11 h7
  have h22 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h21)
  have h23 : p false 2 3 := Classical.byContradiction (fun t => c4690 h t h16 h15 h14 h10 h8 _x19 h1 h4 _x4 _x1)
  have h24 : ¬ p false 1 4 := fun t => c202 h h22 _x2 h23 h1 t h14
  have h25 : p true 1 4 := Classical.byContradiction (fun t => c9 h h24 t)
  have h26 : ¬ p true 0 2 := fun t => c459 h h5 t h17 h7 h25 h0
  have h27 : p true 2 3 := Classical.byContradiction (fun t => c3394 h h20 h26 h19 t h12 h0 _x29 h2 h7 h18 h11)
  have h28 : p true 3 5 := Classical.byContradiction (fun t => c3595 h h21 h26 h19 h12 h7 h2 h25 _x29 t h17 h6)
  exact c845 h h7 h25 h0 h28 h27 h17
theorem c4692 (_x7 : p false 1 2) (_x32 : ¬ p true 1 6) (_x39 : p true 3 6) (_x19 : ¬ p false 4 5) (_x29 : ¬ p true 1 3) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : ¬ p true 3 4 := fun t => c4639 h t _x4 _x3 _x2 _x1
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h1)
  have h3 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h4 : ¬ p false 2 6 := fun t => c218 h _x4 _x2 t h3 h0 h2
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c15 h h4 t)
  have h6 : p false 2 5 := Classical.byContradiction (fun t => c4691 h t _x19 _x29 _x4 _x3 _x2 _x1)
  have h7 : ¬ p false 5 6 := fun t => c336 h _x3 _x2 h6 t h3 h0
  have h8 : p true 5 6 := Classical.byContradiction (fun t => c21 h h7 t)
  have h9 : ¬ p false 1 5 := fun t => c98 h _x4 _x2 h6 t h0 h2
  have h10 : p true 1 5 := Classical.byContradiction (fun t => c10 h h9 t)
  have h11 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h12 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h13 : p true 0 5 := Classical.byContradiction (fun t => c5 h h12 t)
  have h14 : ¬ p false 3 5 := fun t => c30 h _x4 _x1 _x7 h6 t h2
  have h15 : ¬ p false 3 6 := fun t => c198 h _x4 _x2 _x7 h3 t h2
  have h16 : ¬ p false 4 6 := fun t => c200 h _x3 _x2 _x7 h3 t h2
  have h17 : p true 3 5 := Classical.byContradiction (fun t => c17 h h14 t)
  have h18 : p false 0 6 := Classical.byContradiction (fun t => c1873 h h12 h9 h14 _x19 t h4 h15 h16)
  have h19 : p true 4 6 := Classical.byContradiction (fun t => c20 h h16 t)
  have h20 : ¬ p false 2 4 := fun t => c214 h h18 _x2 t h2 h0 h3
  have h21 : ¬ p false 2 3 := fun t => c260 h h18 _x4 h2 t _x7 h3
  have h22 : p true 2 4 := Classical.byContradiction (fun t => c13 h h20 t)
  have h23 : p true 2 3 := Classical.byContradiction (fun t => c12 h h21 t)
  have h24 : ¬ p true 0 3 := fun t => c699 h h13 t _x39 h5 h22 h11
  have h25 : ¬ p true 0 2 := fun t => c643 h h13 t h22 h19 _x39 h17
  have h26 : ¬ p true 1 4 := fun t => c833 h h10 t h22 h5 _x39 h17
  have h27 : ¬ p true 0 6 := fun t => c739 h t h13 h11 h22 h23 _x39
  exact c3019 h _x32 h25 h27 h26 _x29 h24 h17 h8 h22 _x39 h19 h11 h23
theorem c4693 (_x34 : p true 2 4) (_x41 : p true 4 6) (_x28 : p true 1 2) (_x11 : p false 1 6) (_x39 : p true 3 6) (_x31 : p true 1 5) (_x14 : p false 2 5) (_x8 : p false 1 3) (_x26 : p true 0 5) (_x2 : p false 0 2) : False := by
  have h0 : ¬ p true 3 5 := fun t => c763 h _x31 _x28 _x34 _x41 _x39 t
  have h1 : ¬ p true 0 6 := fun t => c491 h t _x26 _x31 _x28 _x34 _x41
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h0)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h1)
  exact c334 h h3 _x2 _x14 h2 _x8 _x11
theorem c4694 (_x32 : ¬ p true 1 6) (_x39 : p true 3 6) (_x19 : ¬ p false 4 5) (_x29 : ¬ p true 1 3) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p true 3 4 := fun t => c4639 h t _x4 _x3 _x2 _x1
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h0)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c4691 h t _x19 _x29 _x4 _x3 _x2 _x1)
  have h4 : ¬ p false 1 5 := fun t => c98 h _x4 _x2 h3 t h2 h1
  have h5 : p true 1 5 := Classical.byContradiction (fun t => c10 h h4 t)
  have h6 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h7 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h8 : p true 0 5 := Classical.byContradiction (fun t => c5 h h7 t)
  have h9 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h10 : ¬ p false 1 2 := fun t => c4692 h t _x32 _x39 _x19 _x29 _x4 _x3 _x2 _x1
  have h11 : p true 1 2 := Classical.byContradiction (fun t => c7 h h10 t)
  have h12 : ¬ p false 4 6 := fun t => c4653 h t h4 h10 h9 _x19 h2 _x4 _x3 _x2 _x1
  have h13 : p true 4 6 := Classical.byContradiction (fun t => c20 h h12 t)
  have h14 : ¬ p true 2 3 := fun t => c751 h h5 h11 t _x39 h13 h6
  have h15 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h14)
  have h16 : ¬ p true 2 4 := fun t => c4693 h t h13 h11 h9 _x39 h5 h3 h2 h8 _x2
  have h17 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h16)
  have h18 : ¬ p false 3 5 := fun t => c42 h _x4 _x1 h2 t h3 h17
  exact c2335 h h9 _x2 _x19 h18 _x4 h4 h7 h17 _x3 h2 h15 _x1 h1
theorem c4695 (_x11 : p false 1 6) (_x12 : p false 2 3) (_x20 : ¬ p false 4 6) (_x15 : ¬ p false 2 6) (_x17 : ¬ p false 3 5) (_x7 : p false 1 2) (_x10 : ¬ p false 1 5) (_x19 : ¬ p false 4 5) (_x16 : p false 3 4) (_x5 : ¬ p false 0 5) (_x4 : p false 0 4) (_x2 : p false 0 2) : False := by
  have h0 : ¬ p false 3 6 := fun t => c198 h _x4 _x2 _x7 _x11 t _x16
  have h1 : ¬ p false 0 6 := fun t => c260 h t _x4 _x16 _x12 _x7 _x11
  exact c1873 h _x5 _x10 _x17 _x19 h1 _x15 h0 _x20
theorem c4696 (_x34 : p true 2 4) (_x20 : ¬ p false 4 6) (_x15 : ¬ p false 2 6) (_x17 : ¬ p false 3 5) (_x7 : p false 1 2) (_x32 : p true 1 6) (_x39 : p true 3 6) (_x10 : ¬ p false 1 5) (_x19 : ¬ p false 4 5) (_x16 : p false 3 4) (_x5 : ¬ p false 0 5) (_x4 : p false 0 4) (_x2 : p false 0 2) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h4 : ¬ p true 2 3 := fun t => c859 h _x32 h2 h3 _x34 t _x39
  have h5 : ¬ p true 1 4 := fun t => c833 h h2 t _x34 h0 _x39 h1
  have h6 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h4)
  have h7 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h5)
  have h8 : ¬ p false 1 6 := fun t => c4695 h t h6 _x20 _x15 _x17 _x7 _x10 _x19 _x16 _x5 _x4 _x2
  have h9 : p false 3 6 := Classical.byContradiction (fun t => c1872 h _x5 _x10 _x17 _x19 h8 _x15 t _x20)
  have h10 : p false 0 6 := Classical.byContradiction (fun t => c1875 h _x5 _x10 _x17 _x19 t h8 _x15 _x20)
  exact c194 h h10 _x2 _x7 h7 _x16 h9
theorem c4697 (_x20 : ¬ p false 4 6) (_x7 : p false 1 2) (_x32 : p true 1 6) (_x39 : p true 3 6) (_x14 : p false 2 5) (_x19 : ¬ p false 4 5) (_x8 : p false 1 3) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p true 3 4 := fun t => c4639 h t _x4 _x3 _x2 _x1
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h0)
  have h2 : ¬ p false 1 5 := fun t => c98 h _x4 _x2 _x14 t _x8 h1
  have h3 : ¬ p false 2 6 := fun t => c2364 h _x8 h2 _x4 _x14 t _x2 _x7 _x1 h1
  have h4 : ¬ p false 3 5 := fun t => c30 h _x4 _x1 _x7 _x14 t h1
  have h5 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h6 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h7 : ¬ p true 2 4 := fun t => c4696 h t _x20 h3 h4 _x7 _x32 _x39 h2 _x19 h1 h5 _x4 _x2
  have h8 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h7)
  have h9 : p false 1 6 := Classical.byContradiction (fun t => c2337 h h3 t _x2 _x7 _x19 h4 _x4 h2 h5 h8 _x3 _x8)
  have h10 : ¬ p false 0 6 := fun t => c4604 h _x7 t h9 h6 _x14 h8 _x4 _x3 _x1
  have h11 : ¬ p false 3 6 := fun t => c198 h _x4 _x2 _x7 h9 t h1
  exact c1873 h h5 h2 h4 _x19 h10 h3 h11 _x20
theorem c4698 (_x7 : p false 1 2) (_x32 : p true 1 6) (_x39 : p true 3 6) (_x14 : p false 2 5) (_x19 : ¬ p false 4 5) (_x8 : p false 1 3) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p true 3 4 := fun t => c4639 h t _x4 _x3 _x2 _x1
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h0)
  have h2 : ¬ p false 1 5 := fun t => c98 h _x4 _x2 _x14 t _x8 h1
  have h3 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h4 : ¬ p false 3 5 := fun t => c30 h _x4 _x1 _x7 _x14 t h1
  have h5 : ¬ p false 2 6 := fun t => c2364 h _x8 h2 _x4 _x14 t _x2 _x7 _x1 h1
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c4697 h t _x7 _x32 _x39 _x14 _x19 _x8 _x4 _x3 _x2 _x1)
  have h7 : ¬ p false 3 6 := fun t => c192 h _x4 _x2 _x7 _x8 t h6
  have h8 : ¬ p false 0 6 := fun t => c190 h t _x2 _x7 _x8 h1 h6
  have h9 : ¬ p false 1 6 := fun t => c200 h _x3 _x2 _x7 t h6 h1
  exact c1876 h h3 h2 h4 _x19 h8 h9 h5 h7
theorem c4699 (_x34 : p true 2 4) (_x41 : p true 4 6) (_x39 : p true 3 6) (_x19 : ¬ p false 4 5) (_x29 : ¬ p true 1 3) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p true 3 4 := fun t => c4639 h t _x4 _x3 _x2 _x1
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h0)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c4691 h t _x19 _x29 _x4 _x3 _x2 _x1)
  have h4 : ¬ p false 1 5 := fun t => c98 h _x4 _x2 h3 t h2 h1
  have h5 : p true 1 5 := Classical.byContradiction (fun t => c10 h h4 t)
  have h6 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h7 : p true 1 6 := Classical.byContradiction (fun t => c4694 h t _x39 _x19 _x29 _x4 _x3 _x2 _x1)
  have h8 : ¬ p false 1 2 := fun t => c4698 h t h7 _x39 h3 _x19 h2 _x4 _x3 _x2 _x1
  have h9 : p true 1 2 := Classical.byContradiction (fun t => c7 h h8 t)
  have h10 : ¬ p true 2 3 := fun t => c751 h h5 h9 t _x39 _x41 h6
  have h11 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h12 : p true 0 5 := Classical.byContradiction (fun t => c5 h h11 t)
  have h13 : ¬ p true 3 5 := fun t => c759 h h7 h9 _x34 h6 t _x39
  have h14 : ¬ p true 0 6 := fun t => c491 h t h12 h5 h9 _x34 _x41
  have h15 : ¬ p false 1 4 := fun t => c3804 h h1 _x39 _x34 t _x41 h3 h9 _x3 _x2 _x1
  have h16 : ¬ p true 2 5 := fun t => c4683 h _x34 h10 _x41 _x39 h9 h7 t h6 _x29 h0 h12
  have h17 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h13)
  have h18 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h14)
  have h19 : p true 1 4 := Classical.byContradiction (fun t => c9 h h15 t)
  have h20 : p true 5 6 := Classical.byContradiction (fun t => c3860 h t h16 h8 h18 _x4 _x3 _x2 _x1)
  have h21 : ¬ p false 2 6 := fun t => c278 h h18 _x1 h2 h17 h3 t
  have h22 : ¬ p true 2 6 := fun t => c4350 h h6 _x34 h7 h19 h9 h0 _x39 t h3 h13 h20 _x4 _x2
  exact c15 h h21 h22
theorem c4700 (_x15 : ¬ p false 2 6) (_x11 : ¬ p false 1 6) (_x17 : ¬ p false 3 5) (_x13 : p false 2 4) (_x20 : ¬ p false 4 6) (_x28 : p true 1 2) (_x39 : p true 3 6) (_x10 : ¬ p false 1 5) (_x19 : ¬ p false 4 5) (_x8 : p false 1 3) (_x5 : ¬ p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x1 : p false 0 1) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h3 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h4 : ¬ p true 2 3 := fun t => c751 h h1 _x28 t _x39 h3 h2
  have h5 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h4)
  have h6 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h7 : p false 3 6 := Classical.byContradiction (fun t => c1957 h _x17 _x19 _x5 t _x11 _x15 _x20 _x4 _x3 _x8 _x13)
  have h8 : ¬ p true 1 4 := fun t => c781 h t _x28 h6 _x39 h0 h2
  have h9 : ¬ p false 1 4 := fun t => c2412 h h7 _x17 _x19 _x5 _x10 _x1 _x20 _x15 _x13 h5 _x4 t
  exact c9 h h9 h8
theorem c4701 (_x20 : ¬ p false 4 6) (_x39 : p true 3 6) (_x19 : ¬ p false 4 5) (_x29 : ¬ p true 1 3) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c4691 h t _x19 _x29 _x4 _x3 _x2 _x1)
  have h2 : p true 1 6 := Classical.byContradiction (fun t => c4694 h t _x39 _x19 _x29 _x4 _x3 _x2 _x1)
  have h3 : ¬ p false 1 2 := fun t => c4698 h t h2 _x39 h1 _x19 h0 _x4 _x3 _x2 _x1
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h h3 t)
  have h5 : ¬ p true 3 4 := fun t => c4639 h t _x4 _x3 _x2 _x1
  have h6 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h5)
  have h7 : ¬ p false 1 5 := fun t => c98 h _x4 _x2 h1 t h0 h6
  have h8 : p true 1 5 := Classical.byContradiction (fun t => c10 h h7 t)
  have h9 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h10 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h11 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h12 : ¬ p true 2 3 := fun t => c751 h h8 h4 t _x39 h11 h9
  have h13 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h12)
  have h14 : ¬ p true 2 4 := fun t => c4699 h t h11 _x39 _x19 _x29 _x4 _x3 _x2 _x1
  have h15 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h14)
  have h16 : ¬ p false 3 5 := fun t => c42 h _x4 _x1 h0 t h1 h15
  have h17 : ¬ p false 1 6 := fun t => c2335 h t _x2 _x19 h16 _x4 h7 h10 h15 _x3 h0 h13 _x1 h6
  have h18 : p false 2 6 := Classical.byContradiction (fun t => c4700 h t h17 h16 h15 _x20 h4 _x39 h7 _x19 h0 h10 _x4 _x3 _x1)
  have h19 : p false 0 6 := Classical.byContradiction (fun t => c2408 h h0 h10 t h17 h7 _x1 _x20 h1 h18 h15 h13 _x4)
  exact c158 h h19 _x1 h0 h6 h15 h18
theorem c4702 (_x34 : p true 2 4) (_x36 : p true 2 6) (_x42 : p true 5 6) (_x28 : p true 1 2) (_x32 : p true 1 6) (_x39 : p true 3 6) (_x14 : p false 2 5) (_x40 : p true 4 5) (_x29 : ¬ p true 1 3) (_x37 : ¬ p true 3 4) (_x4 : p false 0 4) (_x2 : p false 0 2) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : ¬ p false 1 5 := fun t => c98 h _x4 _x2 _x14 t h1 h0
  have h3 : p true 1 5 := Classical.byContradiction (fun t => c10 h h2 t)
  have h4 : ¬ p true 2 3 := fun t => c859 h _x32 h3 _x40 _x34 t _x39
  have h5 : ¬ p true 3 5 := fun t => c759 h _x32 _x28 _x34 _x40 t _x39
  have h6 : ¬ p true 1 4 := fun t => c3898 h _x37 h3 _x28 h4 _x40 _x29 _x36 _x34 t h5 _x32 _x42
  have h7 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h5)
  have h8 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h6)
  exact c102 h _x4 _x2 _x14 h7 h1 h8
theorem c4703 (_x39 : p true 3 6) (_x19 : ¬ p false 4 5) (_x29 : ¬ p true 1 3) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p true 3 4 := fun t => c4639 h t _x4 _x3 _x2 _x1
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h0)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c4691 h t _x19 _x29 _x4 _x3 _x2 _x1)
  have h4 : ¬ p false 1 5 := fun t => c98 h _x4 _x2 h3 t h2 h1
  have h5 : p true 1 5 := Classical.byContradiction (fun t => c10 h h4 t)
  have h6 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h7 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h8 : p true 0 5 := Classical.byContradiction (fun t => c5 h h7 t)
  have h9 : p true 1 6 := Classical.byContradiction (fun t => c4694 h t _x39 _x19 _x29 _x4 _x3 _x2 _x1)
  have h10 : ¬ p false 1 2 := fun t => c4698 h t h9 _x39 h3 _x19 h2 _x4 _x3 _x2 _x1
  have h11 : p true 1 2 := Classical.byContradiction (fun t => c7 h h10 t)
  have h12 : p false 4 6 := Classical.byContradiction (fun t => c4701 h t _x39 _x19 _x29 _x4 _x3 _x2 _x1)
  have h13 : ¬ p false 5 6 := fun t => c656 h _x3 _x2 h3 t h12 h1
  have h14 : ¬ p false 2 6 := fun t => c160 h _x2 _x1 h2 h1 h12 t
  have h15 : ¬ p false 1 6 := fun t => c4653 h h12 h4 h10 t _x19 h2 _x4 _x3 _x2 _x1
  have h16 : p true 5 6 := Classical.byContradiction (fun t => c21 h h13 t)
  have h17 : p true 2 6 := Classical.byContradiction (fun t => c15 h h14 t)
  have h18 : ¬ p true 0 3 := fun t => c369 h h8 t _x39 h17 h11 h5
  have h19 : ¬ p true 2 4 := fun t => c4702 h t h17 h16 h11 h9 _x39 h3 h6 _x29 h0 _x4 _x2
  have h20 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h19)
  have h21 : ¬ p false 3 6 := fun t => c164 h _x2 _x1 h2 t h12 h20
  have h22 : ¬ p false 3 5 := fun t => c42 h _x4 _x1 h2 t h3 h20
  have h23 : p false 0 6 := Classical.byContradiction (fun t => c1876 h h7 h4 h22 _x19 t h15 h14 h21)
  have h24 : p true 3 5 := Classical.byContradiction (fun t => c17 h h22 t)
  have h25 : ¬ p false 2 3 := fun t => c154 h h23 _x1 h2 t h20 h12
  have h26 : ¬ p true 0 2 := fun t => c319 h h8 t h11 h9 _x39 h24
  have h27 : ¬ p true 0 1 := fun t => c271 h h8 t h11 h17 _x39 h24
  have h28 : ¬ p true 1 4 := fun t => c781 h t h11 h17 _x39 h24 h6
  have h29 : p true 2 3 := Classical.byContradiction (fun t => c12 h h25 t)
  have h30 : ¬ p true 4 6 := fun t => c751 h h5 h11 h29 _x39 t h6
  have h31 : ¬ p true 0 6 := fun t => c371 h t h8 h5 h11 h29 _x39
  exact c1055 h h27 h26 h18 h31 h28 h19 h0 h30
theorem c4704 (_x11 : p false 1 6) (_x19 : ¬ p false 4 5) (_x29 : ¬ p true 1 3) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c4691 h t _x19 _x29 _x4 _x3 _x2 _x1)
  have h2 : ¬ p true 3 6 := fun t => c4703 h t _x19 _x29 _x4 _x3 _x2 _x1
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h2)
  have h4 : ¬ p false 5 6 := fun t => c284 h _x2 _x1 h0 h3 t h1
  have h5 : p true 5 6 := Classical.byContradiction (fun t => c21 h h4 t)
  have h6 : ¬ p true 3 4 := fun t => c4639 h t _x4 _x3 _x2 _x1
  have h7 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h6)
  have h8 : ¬ p false 1 5 := fun t => c98 h _x4 _x2 h1 t h0 h7
  have h9 : p true 1 5 := Classical.byContradiction (fun t => c10 h h8 t)
  have h10 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h11 : p true 0 5 := Classical.byContradiction (fun t => c5 h h10 t)
  have h12 : ¬ p false 2 6 := fun t => c218 h _x4 _x2 t _x11 h0 h7
  have h13 : ¬ p false 1 2 := fun t => c198 h _x4 _x2 t _x11 h3 h7
  have h14 : ¬ p false 2 4 := fun t => c184 h _x2 _x1 _x11 h3 h7 t
  have h15 : ¬ p false 4 6 := fun t => c4653 h t h8 h13 _x11 _x19 h0 _x4 _x3 _x2 _x1
  have h16 : ¬ p false 3 5 := fun t => c304 h _x2 _x1 _x11 h3 t h1
  have h17 : p true 2 6 := Classical.byContradiction (fun t => c15 h h12 t)
  have h18 : p true 1 2 := Classical.byContradiction (fun t => c7 h h13 t)
  have h19 : p true 2 4 := Classical.byContradiction (fun t => c13 h h14 t)
  have h20 : p false 2 3 := Classical.byContradiction (fun t => c4654 h t h14 h8 h13 h12 _x11 _x19 h7 h10 _x4 _x1)
  have h21 : p true 4 6 := Classical.byContradiction (fun t => c20 h h15 t)
  have h22 : ¬ p true 0 1 := fun t => c385 h h11 t h18 h19 h21 h5
  have h23 : ¬ p false 1 4 := fun t => c208 h _x4 _x2 h20 h3 _x11 t
  have h24 : ¬ p true 0 4 := fun t => c489 h h11 t h21 h17 h18 h9
  have h25 : ¬ p true 0 6 := fun t => c491 h t h11 h9 h18 h19 h21
  have h26 : ¬ p true 2 3 := fun t => c4647 h h16 t h21 h4 h3 h14 h13 h12 _x11 _x19 h10 _x4 _x2
  have h27 : p true 1 4 := Classical.byContradiction (fun t => c9 h h23 t)
  have h28 : p true 0 2 := Classical.byContradiction (fun t => c1005 h h22 t h24 h25 _x29 h26 h6 h2)
  exact c463 h h11 h28 h17 h21 h27 h9
theorem c4705 (_x7 : p false 1 2) (_x20 : ¬ p false 4 6) (_x19 : ¬ p false 4 5) (_x29 : ¬ p true 1 3) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h1 : ¬ p false 1 6 := fun t => c4704 h t _x19 _x29 _x4 _x3 _x2 _x1
  have h2 : p true 1 6 := Classical.byContradiction (fun t => c11 h h1 t)
  have h3 : ¬ p true 3 6 := fun t => c4703 h t _x19 _x29 _x4 _x3 _x2 _x1
  have h4 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h3)
  have h5 : ¬ p true 3 4 := fun t => c4639 h t _x4 _x3 _x2 _x1
  have h6 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h5)
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h8 : p false 2 5 := Classical.byContradiction (fun t => c4691 h t _x19 _x29 _x4 _x3 _x2 _x1)
  have h9 : ¬ p false 1 5 := fun t => c98 h _x4 _x2 h8 t h7 h6
  have h10 : p true 1 5 := Classical.byContradiction (fun t => c10 h h9 t)
  have h11 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h12 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h13 : p true 0 5 := Classical.byContradiction (fun t => c5 h h12 t)
  have h14 : ¬ p false 3 5 := fun t => c30 h _x4 _x1 _x7 h8 t h6
  have h15 : ¬ p false 2 6 := fun t => c2364 h h7 h9 _x4 h8 t _x2 _x7 _x1 h6
  have h16 : ¬ p false 2 4 := fun t => c2337 h h15 h1 _x2 _x7 _x19 h14 _x4 h9 h12 t _x3 h7
  have h17 : p true 3 5 := Classical.byContradiction (fun t => c17 h h14 t)
  have h18 : p false 0 6 := Classical.byContradiction (fun t => c1875 h h12 h9 h14 _x19 t h1 h15 _x20)
  have h19 : p true 2 6 := Classical.byContradiction (fun t => c15 h h15 t)
  have h20 : p true 2 4 := Classical.byContradiction (fun t => c13 h h16 t)
  have h21 : ¬ p false 1 4 := fun t => c194 h h18 _x2 _x7 t h6 h4
  have h22 : ¬ p true 2 3 := fun t => c855 h h2 h10 h17 t h20 h0
  have h23 : ¬ p true 0 4 := fun t => c481 h h13 t h20 h19 h2 h10
  have h24 : ¬ p true 0 1 := fun t => c419 h h13 t h2 h19 h20 h11
  have h25 : ¬ p true 0 2 := fun t => c449 h h13 t h20 h0 h2 h10
  have h26 : p true 1 4 := Classical.byContradiction (fun t => c9 h h21 t)
  have h27 : p true 0 6 := Classical.byContradiction (fun t => c1005 h h24 h25 h23 t _x29 h22 h5 h3)
  exact c493 h h27 h13 h10 h26 h20 h19
theorem c4706 (_x34 : p true 2 4) (_x28 : p true 1 2) (_x41 : p true 4 6) (_x32 : p true 1 6) (_x42 : p true 5 6) (_x39 : ¬ p true 3 6) (_x40 : p true 4 5) (_x29 : ¬ p true 1 3) (_x37 : ¬ p true 3 4) (_x26 : p true 0 5) : False := by
  have h0 : ¬ p true 0 2 := fun t => c439 h _x26 t _x28 _x32 _x41 _x40
  have h1 : ¬ p true 3 5 := fun t => c4670 h _x41 t _x34 _x28 _x42 _x39 _x32 _x40 _x29 _x37 _x26
  have h2 : ¬ p true 0 6 := fun t => c501 h t _x26 _x40 _x34 _x28 _x32
  have h3 : ¬ p true 0 1 := fun t => c385 h _x26 t _x28 _x34 _x41 _x42
  have h4 : ¬ p true 0 4 := fun t => c477 h _x26 t _x34 _x28 _x32 _x42
  exact c1003 h h3 h0 h4 h2 _x29 _x37 h1 _x39
theorem c4707 (_x20 : ¬ p false 4 6) (_x19 : ¬ p false 4 5) (_x29 : ¬ p true 1 3) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 1 6 := fun t => c4704 h t _x19 _x29 _x4 _x3 _x2 _x1
  have h1 : p true 1 6 := Classical.byContradiction (fun t => c11 h h0 t)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c4691 h t _x19 _x29 _x4 _x3 _x2 _x1)
  have h4 : ¬ p true 3 6 := fun t => c4703 h t _x19 _x29 _x4 _x3 _x2 _x1
  have h5 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h4)
  have h6 : ¬ p false 5 6 := fun t => c284 h _x2 _x1 h2 h5 t h3
  have h7 : p true 5 6 := Classical.byContradiction (fun t => c21 h h6 t)
  have h8 : ¬ p true 3 4 := fun t => c4639 h t _x4 _x3 _x2 _x1
  have h9 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h8)
  have h10 : ¬ p false 1 5 := fun t => c98 h _x4 _x2 h3 t h2 h9
  have h11 : p true 1 5 := Classical.byContradiction (fun t => c10 h h10 t)
  have h12 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h13 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h14 : p true 0 5 := Classical.byContradiction (fun t => c5 h h13 t)
  have h15 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h16 : ¬ p false 1 2 := fun t => c4705 h t _x20 _x19 _x29 _x4 _x3 _x2 _x1
  have h17 : p true 1 2 := Classical.byContradiction (fun t => c7 h h16 t)
  have h18 : ¬ p true 0 2 := fun t => c439 h h14 t h17 h1 h15 h12
  have h19 : ¬ p true 2 4 := fun t => c4706 h t h17 h15 h1 h7 h4 h12 _x29 h8 h14
  have h20 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h19)
  have h21 : ¬ p false 3 5 := fun t => c42 h _x4 _x1 h2 t h3 h20
  have h22 : ¬ p false 2 6 := fun t => c162 h _x4 _x1 h2 h5 t h20
  have h23 : p true 3 5 := Classical.byContradiction (fun t => c17 h h21 t)
  have h24 : p false 0 6 := Classical.byContradiction (fun t => c1875 h h13 h10 h21 _x19 t h0 h22 _x20)
  have h25 : p true 2 6 := Classical.byContradiction (fun t => c15 h h22 t)
  have h26 : ¬ p true 2 3 := fun t => c747 h h1 h17 t h23 h12 h15
  have h27 : ¬ p false 1 4 := fun t => c210 h h24 _x2 h20 t h2 h5
  have h28 : ¬ p true 0 4 := fun t => c489 h h14 t h15 h25 h17 h11
  have h29 : ¬ p true 0 1 := fun t => c391 h h14 t h17 h25 h15 h12
  have h30 : p true 1 4 := Classical.byContradiction (fun t => c9 h h27 t)
  have h31 : p true 0 6 := Classical.byContradiction (fun t => c1005 h h29 h18 h28 t _x29 h26 h8 h4)
  exact c499 h h31 h14 h12 h30 h17 h25
theorem c4708 (_x19 : ¬ p false 4 5) (_x29 : ¬ p true 1 3) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : ¬ p true 3 4 := fun t => c4639 h t _x4 _x3 _x2 _x1
  have h2 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c4691 h t _x19 _x29 _x4 _x3 _x2 _x1)
  have h4 : ¬ p true 3 6 := fun t => c4703 h t _x19 _x29 _x4 _x3 _x2 _x1
  have h5 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h4)
  have h6 : ¬ p false 5 6 := fun t => c284 h _x2 _x1 h0 h5 t h3
  have h7 : ¬ p false 1 6 := fun t => c4704 h t _x19 _x29 _x4 _x3 _x2 _x1
  have h8 : p true 1 6 := Classical.byContradiction (fun t => c11 h h7 t)
  have h9 : p false 4 6 := Classical.byContradiction (fun t => c4707 h t _x19 _x29 _x4 _x3 _x2 _x1)
  have h10 : ¬ p false 1 2 := fun t => c192 h _x4 _x2 t h0 h5 h9
  have h11 : ¬ p false 3 5 := fun t => c648 h _x4 _x2 h3 t h5 h9
  have h12 : ¬ p false 2 4 := fun t => c164 h _x2 _x1 h0 h5 h9 t
  exact c4671 h h11 h12 h10 h6 h4 h8 _x19 _x29 h1 h2 _x2 _x1
theorem c4709 (_x7 : p false 1 2) (_x20 : ¬ p false 4 6) (_x32 : ¬ p true 1 6) (_x39 : p true 3 6) (_x14 : ¬ p false 2 5) (_x19 : p false 4 5) (_x29 : ¬ p true 1 3) (_x16 : p false 3 4) (_x5 : ¬ p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) : False := by
  have h0 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h3 : ¬ p false 2 6 := fun t => c218 h _x4 _x2 t h2 h1 _x16
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c15 h h3 t)
  have h5 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h6 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h7 : ¬ p false 1 5 := fun t => c80 h _x3 _x2 _x7 t _x19 _x16
  have h8 : ¬ p false 3 6 := fun t => c198 h _x4 _x2 _x7 h2 t _x16
  have h9 : ¬ p false 3 5 := fun t => c72 h _x4 _x2 _x7 h1 t _x19
  have h10 : p true 1 5 := Classical.byContradiction (fun t => c10 h h7 t)
  have h11 : p false 0 6 := Classical.byContradiction (fun t => c1883 h _x5 h7 _x14 h9 t h3 h8 _x20)
  have h12 : p true 3 5 := Classical.byContradiction (fun t => c17 h h9 t)
  have h13 : ¬ p false 2 4 := fun t => c214 h h11 _x2 t _x16 h1 h2
  have h14 : ¬ p false 2 3 := fun t => c260 h h11 _x4 _x16 t _x7 h2
  have h15 : p true 2 4 := Classical.byContradiction (fun t => c13 h h13 t)
  have h16 : p true 2 3 := Classical.byContradiction (fun t => c12 h h14 t)
  have h17 : ¬ p true 1 2 := fun t => c763 h h10 t h15 h0 _x39 h12
  have h18 : ¬ p true 0 2 := fun t => c643 h h6 t h15 h0 _x39 h12
  have h19 : ¬ p true 1 4 := fun t => c833 h h10 t h15 h4 _x39 h12
  have h20 : ¬ p true 0 4 := fun t => c713 h h6 t h15 h4 _x39 h12
  have h21 : ¬ p true 0 3 := fun t => c703 h h6 t _x39 h0 h15 h5
  have h22 : ¬ p true 0 6 := fun t => c735 h t h6 h12 h16 h15 h0
  exact c905 h h18 h21 h20 h22 h17 _x29 h19 _x32
theorem c4710 (_x10 : p false 1 5) (_x13 : ¬ p false 2 4) (_x7 : ¬ p false 1 2) (_x20 : ¬ p false 4 6) (_x11 : p false 1 6) (_x14 : ¬ p false 2 5) (_x19 : p false 4 5) (_x8 : p false 1 3) (_x16 : p false 3 4) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) : False := by
  have h0 : ¬ p false 0 6 := fun t => c566 h t _x3 _x16 _x19 _x10 _x11
  have h1 : ¬ p false 2 3 := fun t => c84 h _x4 _x2 t _x8 _x10 _x19
  have h2 : ¬ p false 3 6 := fun t => c580 h _x4 _x3 t _x11 _x10 _x19
  exact c4269 h h2 _x13 _x8 h1 _x7 _x20 _x19 _x14 h0 _x4 _x3
theorem c4711 (_x13 : ¬ p false 2 4) (_x7 : ¬ p false 1 2) (_x20 : ¬ p false 4 6) (_x11 : p false 1 6) (_x39 : p true 3 6) (_x14 : ¬ p false 2 5) (_x19 : p false 4 5) (_x8 : p false 1 3) (_x16 : p false 3 4) (_x26 : p true 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h3 : ¬ p false 1 5 := fun t => c4710 h t _x13 _x7 _x20 _x11 _x14 _x19 _x8 _x16 _x4 _x3 _x2
  have h4 : p true 1 5 := Classical.byContradiction (fun t => c10 h h3 t)
  have h5 : ¬ p true 3 5 := fun t => c763 h h4 h0 h2 h1 _x39 t
  have h6 : ¬ p true 0 6 := fun t => c491 h t _x26 h4 h0 h2 h1
  have h7 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h5)
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h6)
  exact c604 h h8 _x4 _x19 h7 _x8 _x11
theorem c4712 (_x20 : ¬ p false 4 6) (_x32 : ¬ p true 1 6) (_x39 : p true 3 6) (_x29 : ¬ p true 1 3) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : ¬ p true 3 4 := fun t => c4639 h t _x4 _x3 _x2 _x1
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h1)
  have h3 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h4 : ¬ p false 2 6 := fun t => c218 h _x4 _x2 t h3 h0 h2
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c4708 h t _x29 _x4 _x3 _x2 _x1)
  have h6 : ¬ p false 2 5 := fun t => c40 h _x2 _x1 h0 h2 h5 t
  have h7 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h8 : p true 0 5 := Classical.byContradiction (fun t => c5 h h7 t)
  have h9 : ¬ p false 1 2 := fun t => c4709 h t _x20 _x32 _x39 h6 h5 _x29 h2 h7 _x4 _x3 _x2
  have h10 : p false 2 4 := Classical.byContradiction (fun t => c4711 h t h9 _x20 h3 _x39 h6 h5 h0 h2 h8 _x4 _x3 _x2)
  have h11 : ¬ p false 3 6 := fun t => c184 h _x2 _x1 h3 t h2 h10
  have h12 : ¬ p false 1 5 := fun t => c96 h _x3 _x2 h10 h5 t h0
  have h13 : ¬ p false 3 5 := fun t => c44 h _x2 _x1 h0 t h5 h10
  have h14 : ¬ p false 0 6 := fun t => c214 h t _x2 h10 h2 h0 h3
  exact c1883 h h7 h12 h6 h13 h14 h4 h11 _x20
theorem c4713 (_x32 : ¬ p true 1 6) (_x39 : p true 3 6) (_x29 : ¬ p true 1 3) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c4708 h t _x29 _x4 _x3 _x2 _x1)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : ¬ p true 3 4 := fun t => c4639 h t _x4 _x3 _x2 _x1
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h2)
  have h4 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h5 : p true 0 5 := Classical.byContradiction (fun t => c5 h h4 t)
  have h6 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h7 : ¬ p false 5 6 := fun t => c548 h _x3 _x1 h6 t h0 h3
  have h8 : ¬ p false 2 6 := fun t => c218 h _x4 _x2 t h6 h1 h3
  have h9 : p true 5 6 := Classical.byContradiction (fun t => c21 h h7 t)
  have h10 : p false 4 6 := Classical.byContradiction (fun t => c4712 h t _x32 _x39 _x29 _x4 _x3 _x2 _x1)
  have h11 : ¬ p false 1 2 := fun t => c200 h _x3 _x2 t h6 h10 h3
  have h12 : ¬ p false 2 4 := fun t => c216 h _x3 _x2 t h10 h6 h1
  have h13 : ¬ p false 2 3 := fun t => c204 h _x4 _x2 t h1 h6 h10
  have h14 : ¬ p false 3 5 := fun t => c544 h _x3 _x1 h6 h10 h0 t
  have h15 : p true 1 2 := Classical.byContradiction (fun t => c7 h h11 t)
  have h16 : p true 2 4 := Classical.byContradiction (fun t => c13 h h12 t)
  have h17 : p true 2 3 := Classical.byContradiction (fun t => c12 h h13 t)
  have h18 : p true 3 5 := Classical.byContradiction (fun t => c17 h h14 t)
  have h19 : p false 1 5 := Classical.byContradiction (fun t => c1515 h h11 h13 h12 h8 h4 t h14 h7)
  have h20 : ¬ p true 0 1 := fun t => c265 h h5 t h15 h17 _x39 h9
  have h21 : ¬ p true 0 4 := fun t => c709 h h5 t h16 h17 _x39 h9
  have h22 : ¬ p false 0 6 := fun t => c566 h t _x3 h3 h0 h19 h6
  have h23 : p true 0 6 := Classical.byContradiction (fun t => c6 h h22 t)
  have h24 : ¬ p true 4 5 := fun t => c739 h h23 h5 t h16 h17 _x39
  have h25 : ¬ p true 4 6 := fun t => c735 h h23 h5 h18 h17 h16 t
  have h26 : ¬ p true 1 5 := fun t => c371 h h23 h5 t h15 h17 _x39
  exact c1293 h h20 _x29 h26 _x32 h21 h2 h24 h25
theorem c4714 (_x11 : p false 1 6) (_x12 : p false 2 3) (_x17 : ¬ p false 3 5) (_x10 : ¬ p false 1 5) (_x7 : p false 1 2) (_x20 : ¬ p false 4 6) (_x14 : ¬ p false 2 5) (_x8 : p false 1 3) (_x16 : p false 3 4) (_x5 : ¬ p false 0 5) (_x4 : p false 0 4) (_x2 : p false 0 2) : False := by
  have h0 : ¬ p false 2 6 := fun t => c218 h _x4 _x2 t _x11 _x8 _x16
  have h1 : ¬ p false 3 6 := fun t => c198 h _x4 _x2 _x7 _x11 t _x16
  have h2 : ¬ p false 0 6 := fun t => c260 h t _x4 _x16 _x12 _x7 _x11
  exact c1883 h _x5 _x10 _x14 _x17 h2 h0 h1 _x20
theorem c4715 (_x15 : ¬ p false 2 6) (_x11 : ¬ p false 1 6) (_x9 : p false 1 4) (_x17 : ¬ p false 3 5) (_x10 : ¬ p false 1 5) (_x7 : p false 1 2) (_x20 : ¬ p false 4 6) (_x14 : ¬ p false 2 5) (_x16 : p false 3 4) (_x5 : ¬ p false 0 5) (_x2 : p false 0 2) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c1885 h _x5 _x10 _x14 _x17 t _x11 _x15 _x20)
  have h1 : p false 3 6 := Classical.byContradiction (fun t => c1882 h _x5 _x10 _x14 _x17 _x11 _x15 t _x20)
  exact c194 h h0 _x2 _x7 _x9 _x16 h1
theorem c4716 (_x34 : p true 2 4) (_x17 : ¬ p false 3 5) (_x10 : ¬ p false 1 5) (_x7 : p false 1 2) (_x20 : ¬ p false 4 6) (_x32 : p true 1 6) (_x39 : p true 3 6) (_x14 : ¬ p false 2 5) (_x8 : p false 1 3) (_x16 : p false 3 4) (_x5 : ¬ p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h4 : ¬ p true 2 3 := fun t => c855 h _x32 h1 h0 t _x34 h2
  have h5 : ¬ p true 1 4 := fun t => c831 h _x32 t _x34 h3 h0 _x39
  have h6 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h4)
  have h7 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h5)
  have h8 : ¬ p false 1 6 := fun t => c4714 h t h6 _x17 _x10 _x7 _x20 _x14 _x8 _x16 _x5 _x4 _x2
  have h9 : p false 2 6 := Classical.byContradiction (fun t => c4715 h t h8 h7 _x17 _x10 _x7 _x20 _x14 _x16 _x5 _x2)
  have h10 : ¬ p false 3 6 := fun t => c248 h _x4 _x3 t h9 _x7 h7
  have h11 : ¬ p false 0 6 := fun t => c258 h t _x4 _x16 _x8 _x7 h9
  exact c1884 h _x5 _x10 _x14 _x17 h11 h8 h10 _x20
theorem c4717 (_x11 : p false 1 6) (_x13 : p false 2 4) (_x17 : ¬ p false 3 5) (_x10 : ¬ p false 1 5) (_x7 : p false 1 2) (_x20 : ¬ p false 4 6) (_x14 : ¬ p false 2 5) (_x8 : p false 1 3) (_x16 : p false 3 4) (_x5 : ¬ p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) : False := by
  have h0 : ¬ p false 2 6 := fun t => c218 h _x4 _x2 t _x11 _x8 _x16
  have h1 : ¬ p false 3 6 := fun t => c198 h _x4 _x2 _x7 _x11 t _x16
  have h2 : ¬ p false 0 6 := fun t => c244 h t _x3 _x16 _x13 _x7 _x11
  exact c1883 h _x5 _x10 _x14 _x17 h2 h0 h1 _x20
theorem c4718 (_x7 : p false 1 2) (_x20 : ¬ p false 4 6) (_x39 : p true 3 6) (_x29 : ¬ p true 1 3) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 1 6 := Classical.byContradiction (fun t => c4713 h t _x39 _x29 _x4 _x3 _x2 _x1)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : ¬ p true 3 4 := fun t => c4639 h t _x4 _x3 _x2 _x1
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h2)
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c4708 h t _x29 _x4 _x3 _x2 _x1)
  have h5 : ¬ p false 2 5 := fun t => c40 h _x2 _x1 h1 h3 h4 t
  have h6 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h7 : ¬ p false 1 5 := fun t => c80 h _x3 _x2 _x7 t h4 h3
  have h8 : ¬ p false 3 5 := fun t => c72 h _x4 _x2 _x7 h1 t h4
  have h9 : ¬ p true 2 4 := fun t => c4716 h t h8 h7 _x7 _x20 h0 _x39 h5 h1 h3 h6 _x4 _x3 _x2
  have h10 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h9)
  have h11 : ¬ p false 1 6 := fun t => c4717 h t h10 h8 h7 _x7 _x20 h5 h1 h3 h6 _x4 _x3 _x2
  have h12 : p false 2 6 := Classical.byContradiction (fun t => c2385 h h7 _x1 h3 _x7 h11 h10 h1 h5 t _x3 _x4)
  have h13 : ¬ p false 3 6 := fun t => c162 h _x4 _x1 h1 t h12 h10
  have h14 : ¬ p false 0 6 := fun t => c158 h t _x1 h1 h3 h10 h12
  exact c1884 h h6 h7 h5 h8 h14 h11 h13 _x20
theorem c4720 (_x6 : p false 0 6) (_x11 : ¬ p false 1 6) (_x12 : ¬ p false 2 3) (_x13 : ¬ p false 2 4) (_x10 : p false 1 5) (_x7 : ¬ p false 1 2) (_x20 : ¬ p false 4 6) (_x14 : ¬ p false 2 5) (_x19 : p false 4 5) (_x8 : p false 1 3) (_x16 : p false 3 4) (_x4 : p false 0 4) : False := by
  have h0 : ¬ p false 3 6 := fun t => c602 h _x6 _x4 _x19 _x10 _x8 t
  have h1 : ¬ p false 5 6 := fun t => c594 h _x6 _x4 _x16 _x8 _x10 t
  exact c1562 h _x7 _x12 _x13 _x14 _x11 h0 _x20 h1
theorem c4721 (_x10 : p false 1 5) (_x7 : ¬ p false 1 2) (_x20 : ¬ p false 4 6) (_x29 : ¬ p true 1 3) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : ¬ p true 3 4 := fun t => c4639 h t _x4 _x3 _x2 _x1
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h1)
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c4708 h t _x29 _x4 _x3 _x2 _x1)
  have h4 : ¬ p false 2 5 := fun t => c40 h _x2 _x1 h0 h2 h3 t
  have h5 : ¬ p false 2 4 := fun t => c96 h _x3 _x2 t h3 _x10 h0
  have h6 : ¬ p false 2 3 := fun t => c84 h _x4 _x2 t h0 _x10 h3
  have h7 : ¬ p false 1 6 := fun t => c4710 h _x10 h5 _x7 _x20 t h4 h3 h0 h2 _x4 _x3 _x2
  have h8 : ¬ p false 0 6 := fun t => c4720 h t h7 h6 h5 _x10 _x7 _x20 h4 h3 h0 h2 _x4
  have h9 : ¬ p false 5 6 := fun t => c3990 h h0 _x10 h4 h3 _x7 t h8 _x4 _x3 _x2 _x1
  exact c1564 h _x7 h6 h5 h4 h8 h7 _x20 h9
theorem c4722 (_x11 : p false 1 6) (_x20 : ¬ p false 4 6) (_x39 : p true 3 6) (_x29 : ¬ p true 1 3) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 1 2 := fun t => c4718 h t _x20 _x39 _x29 _x4 _x3 _x2 _x1
  have h1 : ¬ p false 1 5 := fun t => c4721 h t h0 _x20 _x29 _x4 _x3 _x2 _x1
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : ¬ p true 3 4 := fun t => c4639 h t _x4 _x3 _x2 _x1
  have h4 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h3)
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c4708 h t _x29 _x4 _x3 _x2 _x1)
  have h6 : ¬ p false 2 5 := fun t => c40 h _x2 _x1 h2 h4 h5 t
  have h7 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h8 : p true 0 5 := Classical.byContradiction (fun t => c5 h h7 t)
  have h9 : ¬ p false 2 6 := fun t => c218 h _x4 _x2 t _x11 h2 h4
  have h10 : p false 2 4 := Classical.byContradiction (fun t => c4711 h t h0 _x20 _x11 _x39 h6 h5 h2 h4 h8 _x4 _x3 _x2)
  have h11 : ¬ p false 3 5 := fun t => c44 h _x2 _x1 h2 t h5 h10
  have h12 : ¬ p false 3 6 := fun t => c184 h _x2 _x1 _x11 t h4 h10
  have h13 : ¬ p false 0 6 := fun t => c214 h t _x2 h10 h4 h2 _x11
  exact c1883 h h7 h1 h6 h11 h13 h9 h12 _x20
theorem c4723 (_x34 : p true 2 4) (_x11 : ¬ p false 1 6) (_x31 : p true 1 5) (_x7 : ¬ p false 1 2) (_x41 : p true 4 6) (_x32 : p true 1 6) (_x39 : p true 3 6) (_x19 : p false 4 5) (_x29 : ¬ p true 1 3) (_x37 : ¬ p true 3 4) (_x26 : p true 0 5) (_x4 : p false 0 4) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h2 : ¬ p false 2 5 := fun t => c40 h _x2 _x1 h0 h1 _x19 t
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h h2 t)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : ¬ p true 0 4 := fun t => c487 h _x26 t _x41 _x32 h4 h3
  have h6 : ¬ p true 0 1 := fun t => c423 h _x26 t _x32 _x41 _x34 h3
  have h7 : ¬ p true 0 6 := fun t => c491 h t _x26 _x31 h4 _x34 _x41
  have h8 : ¬ p true 3 5 := fun t => c763 h _x31 h4 _x34 _x41 _x39 t
  have h9 : ¬ p true 0 2 := fun t => c449 h _x26 t _x34 _x41 _x32 _x31
  have h10 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h7)
  have h11 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h8)
  have h12 : p true 2 3 := Classical.byContradiction (fun t => c1006 h h6 h9 h5 h7 _x29 t _x37 h8)
  have h13 : ¬ p false 1 4 := fun t => c3428 h t _x19 _x11 h0 h11 _x7 h10 _x4 _x2 _x1
  have h14 : ¬ p true 1 4 := fun t => c849 h _x31 t _x41 _x39 h12 h3
  exact c9 h h13 h14
theorem c4724 (_x6 : p false 0 6) (_x9 : p false 1 4) (_x17 : ¬ p false 3 5) (_x13 : p false 2 4) (_x11 : ¬ p false 1 6) (_x10 : ¬ p false 1 5) (_x20 : ¬ p false 4 6) (_x14 : ¬ p false 2 5) (_x8 : p false 1 3) (_x16 : p false 3 4) (_x5 : ¬ p false 0 5) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 2 6 := fun t => c158 h _x6 _x1 _x8 _x16 _x13 t
  have h1 : ¬ p false 3 6 := fun t => c210 h _x6 _x2 _x13 _x9 _x8 t
  exact c1882 h _x5 _x10 _x14 _x17 _x11 h0 h1 _x20
theorem c4725 (_x20 : ¬ p false 4 6) (_x39 : p true 3 6) (_x29 : ¬ p true 1 3) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 1 6 := Classical.byContradiction (fun t => c4713 h t _x39 _x29 _x4 _x3 _x2 _x1)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : ¬ p true 3 4 := fun t => c4639 h t _x4 _x3 _x2 _x1
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h2)
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c4708 h t _x29 _x4 _x3 _x2 _x1)
  have h5 : ¬ p false 2 5 := fun t => c40 h _x2 _x1 h1 h3 h4 t
  have h6 : p true 2 5 := Classical.byContradiction (fun t => c14 h h5 t)
  have h7 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h8 : p true 0 5 := Classical.byContradiction (fun t => c5 h h7 t)
  have h9 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h10 : ¬ p false 1 2 := fun t => c4718 h t _x20 _x39 _x29 _x4 _x3 _x2 _x1
  have h11 : p true 1 2 := Classical.byContradiction (fun t => c7 h h10 t)
  have h12 : ¬ p false 1 5 := fun t => c4721 h t h10 _x20 _x29 _x4 _x3 _x2 _x1
  have h13 : p true 1 5 := Classical.byContradiction (fun t => c10 h h12 t)
  have h14 : ¬ p false 1 6 := fun t => c4722 h t _x20 _x39 _x29 _x4 _x3 _x2 _x1
  have h15 : ¬ p true 2 4 := fun t => c4723 h t h14 h13 h10 h9 h0 _x39 h4 _x29 h2 h8 _x4 _x2 _x1
  have h16 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h15)
  have h17 : ¬ p false 3 5 := fun t => c44 h _x2 _x1 h1 t h4 h16
  have h18 : p true 3 5 := Classical.byContradiction (fun t => c17 h h17 t)
  have h19 : ¬ p true 1 4 := fun t => c769 h t h11 h6 h18 _x39 h9
  have h20 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h19)
  have h21 : ¬ p false 0 6 := fun t => c4724 h t h20 h17 h16 h14 h12 _x20 h5 h1 h3 h7 _x2 _x1
  have h22 : p false 2 6 := Classical.byContradiction (fun t => c1885 h h7 h12 h5 h17 h21 h14 t _x20)
  have h23 : p false 3 6 := Classical.byContradiction (fun t => c1884 h h7 h12 h5 h17 h21 h14 t _x20)
  exact c162 h _x4 _x1 h1 h23 h22 h16
theorem c4726 (_x7 : p false 1 2) (_x15 : ¬ p false 2 6) (_x20 : p false 4 6) (_x14 : ¬ p false 2 5) (_x19 : p false 4 5) (_x8 : p false 1 3) (_x16 : p false 3 4) (_x5 : ¬ p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) : False := by
  have h0 : ¬ p false 1 5 := fun t => c80 h _x3 _x2 _x7 t _x19 _x16
  have h1 : ¬ p false 3 6 := fun t => c192 h _x4 _x2 _x7 _x8 t _x20
  have h2 : ¬ p false 3 5 := fun t => c72 h _x4 _x2 _x7 _x8 t _x19
  have h3 : ¬ p false 1 6 := fun t => c200 h _x3 _x2 _x7 t _x20 _x16
  have h4 : ¬ p false 0 6 := fun t => c190 h t _x2 _x7 _x8 _x16 _x20
  exact c1886 h _x5 h0 _x14 h2 h4 h3 _x15 h1
theorem c4727 (_x10 : p false 1 5) (_x39 : p true 3 6) (_x29 : ¬ p true 1 3) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h1 : ¬ p true 3 4 := fun t => c4639 h t _x4 _x3 _x2 _x1
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h1)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c4708 h t _x29 _x4 _x3 _x2 _x1)
  have h5 : ¬ p false 2 5 := fun t => c40 h _x2 _x1 h3 h2 h4 t
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c4725 h t _x39 _x29 _x4 _x3 _x2 _x1)
  have h7 : ¬ p false 2 6 := fun t => c160 h _x2 _x1 h3 h2 h6 t
  have h8 : ¬ p false 1 2 := fun t => c4726 h t h7 h6 h5 h4 h3 h2 h0 _x4 _x3 _x2
  have h9 : p true 1 2 := Classical.byContradiction (fun t => c7 h h8 t)
  have h10 : p true 1 6 := Classical.byContradiction (fun t => c4713 h t _x39 _x29 _x4 _x3 _x2 _x1)
  have h11 : p true 0 5 := Classical.byContradiction (fun t => c5 h h0 t)
  have h12 : ¬ p false 2 4 := fun t => c96 h _x3 _x2 t h4 _x10 h3
  have h13 : ¬ p false 2 3 := fun t => c84 h _x4 _x2 t h3 _x10 h4
  have h14 : ¬ p false 3 6 := fun t => c532 h _x3 _x1 _x10 h4 h6 t
  have h15 : ¬ p false 0 6 := fun t => c554 h t _x3 h3 _x10 h4 h6
  have h16 : ¬ p false 5 6 := fun t => c556 h _x4 _x3 h3 _x10 t h6
  have h17 : p true 2 3 := Classical.byContradiction (fun t => c12 h h13 t)
  have h18 : p true 0 6 := Classical.byContradiction (fun t => c6 h h15 t)
  have h19 : p false 1 6 := Classical.byContradiction (fun t => c1565 h h8 h13 h12 h5 h15 t h14 h16)
  have h20 : ¬ p true 3 5 := fun t => c381 h h18 h11 t h17 h9 h10
  have h21 : ¬ p false 3 5 := fun t => c544 h _x3 _x1 h19 h6 h4 t
  exact c17 h h21 h20
theorem c4728 (_x11 : p false 1 6) (_x39 : p true 3 6) (_x29 : ¬ p true 1 3) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 1 5 := fun t => c4727 h t _x39 _x29 _x4 _x3 _x2 _x1
  have h1 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h2 : ¬ p true 3 4 := fun t => c4639 h t _x4 _x3 _x2 _x1
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h2)
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c4708 h t _x29 _x4 _x3 _x2 _x1)
  have h6 : ¬ p false 2 5 := fun t => c40 h _x2 _x1 h4 h3 h5 t
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c4725 h t _x39 _x29 _x4 _x3 _x2 _x1)
  have h8 : ¬ p false 2 6 := fun t => c160 h _x2 _x1 h4 h3 h7 t
  have h9 : ¬ p false 1 2 := fun t => c4726 h t h8 h7 h6 h5 h4 h3 h1 _x4 _x3 _x2
  have h10 : ¬ p false 5 6 := fun t => c548 h _x3 _x1 _x11 t h5 h3
  have h11 : ¬ p false 2 4 := fun t => c216 h _x3 _x2 t h7 _x11 h4
  have h12 : ¬ p false 2 3 := fun t => c204 h _x4 _x2 t h4 _x11 h7
  have h13 : ¬ p false 3 5 := fun t => c544 h _x3 _x1 _x11 h7 h5 t
  exact c1515 h h9 h12 h11 h8 h1 h0 h13 h10
theorem c4729 (_x17 : ¬ p false 3 5) (_x40 : ¬ p true 4 5) (_x41 : ¬ p true 4 6) (_x34 : p true 2 4) (_x11 : ¬ p false 1 6) (_x10 : ¬ p false 1 5) (_x28 : p true 1 2) (_x20 : p false 4 6) (_x32 : p true 1 6) (_x39 : p true 3 6) (_x14 : ¬ p false 2 5) (_x8 : p false 1 3) (_x37 : ¬ p true 3 4) (_x5 : ¬ p false 0 5) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : ¬ p true 0 3 := fun t => c367 h h0 t _x39 _x32 _x28 h1
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h4 : ¬ p false 2 6 := fun t => c160 h _x2 _x1 _x8 h3 _x20 t
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c15 h h4 t)
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h7 : ¬ p true 0 2 := fun t => c319 h h0 t _x28 _x32 _x39 h6
  have h8 : ¬ p true 1 4 := fun t => c831 h _x32 t _x34 h1 h6 _x39
  have h9 : ¬ p true 0 1 := fun t => c271 h h0 t _x28 h5 _x39 h6
  have h10 : p true 0 6 := Classical.byContradiction (fun t => c1053 h h9 h7 h2 t h8 _x37 _x40 _x41)
  have h11 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h8)
  have h12 : ¬ p true 2 3 := fun t => c381 h h10 h0 h6 t _x28 _x32
  have h13 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h12)
  have h14 : ¬ p false 3 6 := fun t => c176 h _x2 _x1 h11 _x20 t h13
  have h15 : ¬ p false 0 6 := fun t => c202 h t _x2 h13 _x8 h11 _x20
  exact c1886 h _x5 _x10 _x14 _x17 h15 _x11 h4 h14
theorem c4730 (_x34 : p true 2 4) (_x11 : ¬ p false 1 6) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) (_x20 : p false 4 6) (_x32 : p true 1 6) (_x39 : p true 3 6) (_x19 : p false 4 5) (_x29 : ¬ p true 1 3) (_x37 : ¬ p true 3 4) (_x5 : ¬ p false 0 5) (_x4 : p false 0 4) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h4 : ¬ p false 2 6 := fun t => c160 h _x2 _x1 h2 h3 _x20 t
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c15 h h4 t)
  have h6 : ¬ p false 2 5 := fun t => c40 h _x2 _x1 h2 h3 _x19 t
  have h7 : p true 2 5 := Classical.byContradiction (fun t => c14 h h6 t)
  have h8 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h9 : ¬ p true 4 6 := fun t => c4723 h _x34 _x11 h0 _x7 t _x32 _x39 _x19 _x29 _x37 h8 _x4 _x2 _x1
  have h10 : ¬ p true 4 5 := fun t => c4685 h _x34 h5 _x20 _x39 h1 h0 _x32 h7 t _x29 _x37 h8 _x2
  have h11 : p false 3 5 := Classical.byContradiction (fun t => c4729 h t h10 h9 _x34 _x11 _x10 h1 _x20 _x32 _x39 h6 h2 _x37 _x5 _x2 _x1)
  have h12 : ¬ p false 0 6 := fun t => c506 h t _x1 h2 h11 _x19 _x20
  have h13 : p true 0 6 := Classical.byContradiction (fun t => c6 h h12 t)
  have h14 : ¬ p true 1 4 := fun t => c497 h h13 h8 h7 _x34 t _x32
  have h15 : ¬ p true 2 3 := fun t => c371 h h13 h8 h0 h1 t _x39
  have h16 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h14)
  have h17 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h15)
  exact c56 h _x2 _x1 h16 _x19 h11 h17
theorem c4731 (_x39 : p true 3 6) (_x29 : ¬ p true 1 3) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : ¬ p true 3 4 := fun t => c4639 h t _x4 _x3 _x2 _x1
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h1)
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c4708 h t _x29 _x4 _x3 _x2 _x1)
  have h4 : ¬ p false 2 5 := fun t => c40 h _x2 _x1 h0 h2 h3 t
  have h5 : p true 2 5 := Classical.byContradiction (fun t => c14 h h4 t)
  have h6 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h7 : p true 1 6 := Classical.byContradiction (fun t => c4713 h t _x39 _x29 _x4 _x3 _x2 _x1)
  have h8 : p false 4 6 := Classical.byContradiction (fun t => c4725 h t _x39 _x29 _x4 _x3 _x2 _x1)
  have h9 : ¬ p false 2 6 := fun t => c160 h _x2 _x1 h0 h2 h8 t
  have h10 : p true 2 6 := Classical.byContradiction (fun t => c15 h h9 t)
  have h11 : ¬ p false 1 2 := fun t => c4726 h t h9 h8 h4 h3 h0 h2 h6 _x4 _x3 _x2
  have h12 : p true 1 2 := Classical.byContradiction (fun t => c7 h h11 t)
  have h13 : ¬ p false 1 5 := fun t => c4727 h t _x39 _x29 _x4 _x3 _x2 _x1
  have h14 : p true 1 5 := Classical.byContradiction (fun t => c10 h h13 t)
  have h15 : ¬ p false 1 6 := fun t => c4728 h t _x39 _x29 _x4 _x3 _x2 _x1
  have h16 : ¬ p true 2 4 := fun t => c4730 h t h15 h13 h11 h8 h7 _x39 h3 _x29 h1 h6 _x4 _x2 _x1
  have h17 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h16)
  have h18 : ¬ p false 2 3 := fun t => c2437 h _x2 _x1 h8 h0 h17 t h4 h9
  have h19 : ¬ p false 3 6 := fun t => c164 h _x2 _x1 h0 t h8 h17
  have h20 : ¬ p false 3 5 := fun t => c44 h _x2 _x1 h0 t h3 h17
  have h21 : p true 2 3 := Classical.byContradiction (fun t => c12 h h18 t)
  have h22 : p false 0 6 := Classical.byContradiction (fun t => c1886 h h6 h13 h4 h20 t h15 h9 h19)
  have h23 : p true 3 5 := Classical.byContradiction (fun t => c17 h h20 t)
  have h24 : ¬ p false 5 6 := fun t => c502 h h22 _x1 h0 h2 h3 t
  have h25 : ¬ p true 5 6 := fun t => c3511 h h21 h14 h1 h7 h0 t h23 h16 h10 h5 h12 h22 _x2 _x1
  exact c21 h h24 h25
theorem c4732 (_x7 : p false 1 2) (_x20 : ¬ p false 4 6) (_x29 : ¬ p true 1 3) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h1 : ¬ p true 3 6 := fun t => c4731 h t _x29 _x4 _x3 _x2 _x1
  have h2 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h1)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : ¬ p true 3 4 := fun t => c4639 h t _x4 _x3 _x2 _x1
  have h5 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h4)
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c4708 h t _x29 _x4 _x3 _x2 _x1)
  have h7 : ¬ p false 2 5 := fun t => c40 h _x2 _x1 h3 h5 h6 t
  have h8 : p true 2 5 := Classical.byContradiction (fun t => c14 h h7 t)
  have h9 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h10 : p true 0 5 := Classical.byContradiction (fun t => c5 h h9 t)
  have h11 : ¬ p false 1 5 := fun t => c80 h _x3 _x2 _x7 t h6 h5
  have h12 : ¬ p false 3 5 := fun t => c72 h _x4 _x2 _x7 h3 t h6
  have h13 : ¬ p false 1 6 := fun t => c198 h _x4 _x2 _x7 t h2 h5
  have h14 : ¬ p false 2 6 := fun t => c150 h _x4 _x1 _x7 t h2 h5
  have h15 : p true 1 5 := Classical.byContradiction (fun t => c10 h h11 t)
  have h16 : p true 3 5 := Classical.byContradiction (fun t => c17 h h12 t)
  have h17 : p true 1 6 := Classical.byContradiction (fun t => c11 h h13 t)
  have h18 : ¬ p false 1 4 := fun t => c4715 h h14 h13 t h12 h11 _x7 _x20 h7 h5 h9 _x2
  have h19 : p true 2 6 := Classical.byContradiction (fun t => c15 h h14 t)
  have h20 : ¬ p false 2 4 := fun t => c2385 h h11 _x1 h5 _x7 h13 t h3 h7 h14 _x3 _x4
  have h21 : p true 1 4 := Classical.byContradiction (fun t => c9 h h18 t)
  have h22 : p true 2 4 := Classical.byContradiction (fun t => c13 h h20 t)
  have h23 : ¬ p true 2 3 := fun t => c847 h h15 h21 h0 h19 t h16
  have h24 : ¬ p true 0 1 := fun t => c403 h h10 t h21 h0 h19 h8
  exact c3355 h h24 h21 h23 h1 h15 h4 h0 _x29 h17 h22 h19 h8
theorem c4733 (_x11 : p false 1 6) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) (_x41 : p true 4 6) (_x39 : ¬ p true 3 6) (_x19 : p false 4 5) (_x29 : ¬ p true 1 3) (_x37 : ¬ p true 3 4) (_x5 : ¬ p false 0 5) (_x4 : p false 0 4) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h4 : ¬ p false 5 6 := fun t => c512 h _x4 _x1 h2 h3 t _x19
  have h5 : p true 5 6 := Classical.byContradiction (fun t => c21 h h4 t)
  have h6 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h7 : ¬ p false 2 5 := fun t => c40 h _x2 _x1 h2 h6 _x19 t
  have h8 : p true 2 5 := Classical.byContradiction (fun t => c14 h h7 t)
  have h9 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h10 : ¬ p false 2 6 := fun t => c218 h _x4 _x2 t _x11 h2 h6
  have h11 : ¬ p false 3 5 := fun t => c540 h _x4 _x1 _x11 h3 t _x19
  have h12 : ¬ p false 2 4 := fun t => c184 h _x2 _x1 _x11 h3 h6 t
  have h13 : p true 2 6 := Classical.byContradiction (fun t => c15 h h10 t)
  have h14 : p true 3 5 := Classical.byContradiction (fun t => c17 h h11 t)
  have h15 : p true 2 4 := Classical.byContradiction (fun t => c13 h h12 t)
  have h16 : p false 2 3 := Classical.byContradiction (fun t => c1515 h _x7 t h12 h10 _x5 _x10 h11 h4)
  have h17 : ¬ p true 0 4 := fun t => c489 h h9 t _x41 h13 h1 h0
  have h18 : ¬ p true 0 1 := fun t => c385 h h9 t h1 h15 _x41 h5
  have h19 : ¬ p false 1 4 := fun t => c208 h _x4 _x2 h16 h3 _x11 t
  have h20 : p true 1 4 := Classical.byContradiction (fun t => c9 h h19 t)
  have h21 : ¬ p true 2 3 := fun t => c847 h h0 h20 _x41 h13 t h14
  exact c3299 h h17 h18 h21 _x41 h0 _x39 h20 _x37 _x29 h15 h13 h8
theorem c4734 (_x34 : p true 2 4) (_x25 : ¬ p true 0 4) (_x32 : p true 1 6) (_x31 : p true 1 5) (_x28 : p true 1 2) (_x41 : p true 4 6) (_x42 : p true 5 6) (_x39 : ¬ p true 3 6) (_x29 : ¬ p true 1 3) (_x37 : ¬ p true 3 4) (_x26 : p true 0 5) : False := by
  have h0 : ¬ p true 0 6 := fun t => c491 h t _x26 _x31 _x28 _x34 _x41
  have h1 : ¬ p true 0 1 := fun t => c385 h _x26 t _x28 _x34 _x41 _x42
  have h2 : ¬ p true 0 2 := fun t => c449 h _x26 t _x34 _x41 _x32 _x31
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c1005 h h1 h2 _x25 h0 _x29 t _x37 _x39)
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c1003 h h1 h2 _x25 h0 _x29 _x37 t _x39)
  exact c855 h _x32 _x31 h4 h3 _x34 _x41
theorem c4735 (_x20 : ¬ p false 4 6) (_x29 : ¬ p true 1 3) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c4708 h t _x29 _x4 _x3 _x2 _x1)
  have h2 : ¬ p true 3 6 := fun t => c4731 h t _x29 _x4 _x3 _x2 _x1
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h2)
  have h4 : ¬ p false 5 6 := fun t => c512 h _x4 _x1 h0 h3 t h1
  have h5 : p true 5 6 := Classical.byContradiction (fun t => c21 h h4 t)
  have h6 : ¬ p true 3 4 := fun t => c4639 h t _x4 _x3 _x2 _x1
  have h7 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h6)
  have h8 : ¬ p false 2 5 := fun t => c40 h _x2 _x1 h0 h7 h1 t
  have h9 : p true 2 5 := Classical.byContradiction (fun t => c14 h h8 t)
  have h10 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h11 : p true 0 5 := Classical.byContradiction (fun t => c5 h h10 t)
  have h12 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h13 : ¬ p false 1 2 := fun t => c4732 h t _x20 _x29 _x4 _x3 _x2 _x1
  have h14 : p true 1 2 := Classical.byContradiction (fun t => c7 h h13 t)
  have h15 : ¬ p false 1 5 := fun t => c4721 h t h13 _x20 _x29 _x4 _x3 _x2 _x1
  have h16 : p true 1 5 := Classical.byContradiction (fun t => c10 h h15 t)
  have h17 : ¬ p false 1 6 := fun t => c4733 h t h15 h13 h12 h2 h1 _x29 h6 h10 _x4 _x2 _x1
  have h18 : p true 1 6 := Classical.byContradiction (fun t => c11 h h17 t)
  have h19 : ¬ p true 0 4 := fun t => c487 h h11 t h12 h18 h14 h9
  have h20 : ¬ p true 2 4 := fun t => c4734 h t h19 h18 h16 h14 h12 h5 h2 _x29 h6 h11
  have h21 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h20)
  have h22 : ¬ p false 3 5 := fun t => c44 h _x2 _x1 h0 t h1 h21
  have h23 : ¬ p false 2 6 := fun t => c162 h _x4 _x1 h0 h3 t h21
  have h24 : p false 0 6 := Classical.byContradiction (fun t => c1885 h h10 h15 h8 h22 t h17 h23 _x20)
  have h25 : ¬ p false 1 4 := fun t => c4724 h h24 t h22 h21 h17 h15 _x20 h8 h0 h7 h10 _x2 _x1
  have h26 : p true 2 6 := Classical.byContradiction (fun t => c15 h h23 t)
  have h27 : p true 1 4 := Classical.byContradiction (fun t => c9 h h25 t)
  have h28 : ¬ p true 0 2 := fun t => c463 h h11 t h26 h12 h27 h16
  have h29 : ¬ p true 0 1 := fun t => c403 h h11 t h27 h12 h26 h9
  exact c4688 h h27 h29 h14 _x29 h26 h12 h16 h18 h28 h2 h6 h9
theorem c4736 (_x11 : p false 1 6) (_x29 : ¬ p true 1 3) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p true 3 6 := fun t => c4731 h t _x29 _x4 _x3 _x2 _x1
  have h1 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h0)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c4735 h t _x29 _x4 _x3 _x2 _x1)
  have h4 : ¬ p false 2 4 := fun t => c164 h _x2 _x1 h2 h1 h3 t
  have h5 : ¬ p false 1 2 := fun t => c192 h _x4 _x2 t h2 h1 h3
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c4708 h t _x29 _x4 _x3 _x2 _x1)
  have h7 : ¬ p false 1 5 := fun t => c532 h _x3 _x1 t h6 h3 h1
  have h8 : ¬ p true 3 4 := fun t => c4639 h t _x4 _x3 _x2 _x1
  have h9 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h8)
  have h10 : ¬ p false 2 6 := fun t => c160 h _x2 _x1 h2 h9 h3 t
  have h11 : ¬ p false 5 6 := fun t => c512 h _x4 _x1 h2 h1 t h6
  have h12 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h13 : ¬ p false 2 3 := fun t => c204 h _x4 _x2 t h2 _x11 h3
  have h14 : ¬ p false 3 5 := fun t => c544 h _x3 _x1 _x11 h3 h6 t
  exact c1515 h h5 h13 h4 h10 h12 h7 h14 h11
theorem c4737 (_x17 : ¬ p false 3 5) (_x32 : p true 1 6) (_x7 : ¬ p false 1 2) (_x10 : ¬ p false 1 5) (_x20 : p false 4 6) (_x21 : ¬ p false 5 6) (_x39 : ¬ p true 3 6) (_x29 : ¬ p true 1 3) (_x37 : ¬ p true 3 4) (_x5 : ¬ p false 0 5) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h2 : ¬ p false 2 6 := fun t => c160 h _x2 _x1 h0 h1 _x20 t
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c15 h h2 t)
  have h4 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h5 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h6 : ¬ p false 2 4 := fun t => c164 h _x2 _x1 h0 h5 _x20 t
  have h7 : p true 2 4 := Classical.byContradiction (fun t => c13 h h6 t)
  have h8 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h9 : ¬ p true 0 4 := fun t => c481 h h4 t h7 h3 _x32 h8
  have h10 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h11 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h12 : p false 2 3 := Classical.byContradiction (fun t => c1515 h _x7 t h6 h2 _x5 _x10 _x17 _x21)
  have h13 : ¬ p false 1 4 := fun t => c176 h _x2 _x1 t _x20 h5 h12
  have h14 : p true 1 4 := Classical.byContradiction (fun t => c9 h h13 t)
  have h15 : ¬ p true 0 6 := fun t => c493 h t h4 h8 h14 h7 h3
  have h16 : ¬ p true 0 2 := fun t => c445 h h4 t h7 h14 _x32 h10
  have h17 : ¬ p true 2 3 := fun t => c827 h _x32 h14 h7 t h11 h10
  have h18 : ¬ p true 0 1 := fun t => c397 h h4 t h14 h7 h3 h10
  exact c1005 h h18 h16 h9 h15 _x29 h17 _x37 _x39
theorem c4738 (_x29 : ¬ p true 1 3) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p true 3 4 := fun t => c4639 h t _x4 _x3 _x2 _x1
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h0)
  have h2 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h3 : p true 0 5 := Classical.byContradiction (fun t => c5 h h2 t)
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c4708 h t _x29 _x4 _x3 _x2 _x1)
  have h6 : ¬ p false 2 5 := fun t => c40 h _x2 _x1 h4 h1 h5 t
  have h7 : p true 2 5 := Classical.byContradiction (fun t => c14 h h6 t)
  have h8 : ¬ p true 3 6 := fun t => c4731 h t _x29 _x4 _x3 _x2 _x1
  have h9 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h8)
  have h10 : ¬ p false 5 6 := fun t => c512 h _x4 _x1 h4 h9 t h5
  have h11 : p true 5 6 := Classical.byContradiction (fun t => c21 h h10 t)
  have h12 : p false 4 6 := Classical.byContradiction (fun t => c4735 h t _x29 _x4 _x3 _x2 _x1)
  have h13 : ¬ p false 2 6 := fun t => c160 h _x2 _x1 h4 h1 h12 t
  have h14 : ¬ p false 1 5 := fun t => c532 h _x3 _x1 t h5 h12 h9
  have h15 : ¬ p false 1 2 := fun t => c192 h _x4 _x2 t h4 h9 h12
  have h16 : ¬ p false 2 4 := fun t => c164 h _x2 _x1 h4 h9 h12 t
  have h17 : p true 2 6 := Classical.byContradiction (fun t => c15 h h13 t)
  have h18 : p true 1 5 := Classical.byContradiction (fun t => c10 h h14 t)
  have h19 : p true 1 2 := Classical.byContradiction (fun t => c7 h h15 t)
  have h20 : p true 2 4 := Classical.byContradiction (fun t => c13 h h16 t)
  have h21 : ¬ p false 1 6 := fun t => c4736 h t _x29 _x4 _x3 _x2 _x1
  have h22 : p true 1 6 := Classical.byContradiction (fun t => c11 h h21 t)
  have h23 : ¬ p true 0 4 := fun t => c481 h h3 t h20 h17 h22 h18
  have h24 : ¬ p true 4 6 := fun t => c4734 h h20 h23 h22 h18 h19 t h11 h8 _x29 h0 h3
  have h25 : p false 3 5 := Classical.byContradiction (fun t => c4737 h t h22 h15 h14 h12 h10 h8 _x29 h0 h2 _x2 _x1)
  have h26 : ¬ p false 0 6 := fun t => c506 h t _x1 h4 h25 h5 h12
  have h27 : p true 0 6 := Classical.byContradiction (fun t => c6 h h26 t)
  have h28 : ¬ p true 1 4 := fun t => c497 h h27 h3 h7 h20 t h22
  have h29 : ¬ p true 4 5 := fun t => c501 h h27 h3 t h20 h19 h22
  have h30 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h28)
  have h31 : ¬ p false 2 3 := fun t => c56 h _x2 _x1 h30 h5 h25 t
  have h32 : p true 2 3 := Classical.byContradiction (fun t => c12 h h31 t)
  have h33 : ¬ p true 0 3 := fun t => c357 h h3 t h32 h19 h22 h11
  have h34 : ¬ p true 3 5 := fun t => c381 h h27 h3 t h32 h19 h22
  exact c1649 h h33 _x29 h34 h8 h23 h28 h29 h24
end A5.SevenCert
