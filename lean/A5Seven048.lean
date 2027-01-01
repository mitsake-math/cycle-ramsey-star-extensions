import A5Seven047
namespace A5.SevenCert
variable {p : Coloring} (h : Bad p)
include h
theorem c10540 (_x16 : ¬ p false 3 4) (_x21 : p false 5 6) (_x9 : p false 1 4) (_x7 : ¬ p false 1 2) (_x14 : ¬ p false 2 5) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 3 := Classical.byContradiction (fun t => c10519 h t _x14 _x34 _x27 _x29)
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : p false 0 1 := Classical.byContradiction (fun t => c10538 h t _x9 _x7 _x14 _x34 _x27 _x29)
  have h5 : ¬ p false 3 5 := fun t => c46 h h3 h4 _x9 h1 h0 t
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h h5 t)
  have h7 : ¬ p true 0 2 := fun t => c5792 h h0 _x29 h6 t
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h9 : ¬ p false 3 6 := fun t => c166 h h8 h4 _x9 h1 h0 t
  have h10 : p true 3 6 := Classical.byContradiction (fun t => c18 h h9 t)
  have h11 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h12 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h13 : ¬ p true 4 5 := fun t => c10434 h _x21 _x16 h4 t _x9 h10 _x7 _x14 h1 h8 _x29
  exact c10415 h _x21 h7 h4 h12 h13 _x9 h10 h11 _x34 _x27 _x29
theorem c10541 (_x21 : p false 5 6) (_x9 : p false 1 4) (_x7 : ¬ p false 1 2) (_x14 : ¬ p false 2 5) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c10538 h t _x9 _x7 _x14 _x34 _x27 _x29)
  have h2 : ¬ p false 2 6 := fun t => c10539 h t h1 _x9 h0 _x14 _x34 _x27 _x29
  have h3 : p false 2 3 := Classical.byContradiction (fun t => c10519 h t _x14 _x34 _x27 _x29)
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h5 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h5)
  have h7 : ¬ p false 3 5 := fun t => c46 h h6 h1 _x9 h4 h3 t
  have h8 : p true 3 5 := Classical.byContradiction (fun t => c17 h h7 t)
  have h9 : ¬ p true 0 2 := fun t => c5792 h h3 _x29 h8 t
  have h10 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h9)
  have h11 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h12 : ¬ p false 3 6 := fun t => c166 h h11 h1 _x9 h4 h3 t
  have h13 : ¬ p false 1 6 := fun t => c444 h h6 h10 h4 _x9 t _x21
  have h14 : ¬ p false 1 5 := fun t => c442 h h11 h10 h4 _x9 t _x21
  have h15 : p false 3 4 := Classical.byContradiction (fun t => c10540 h t _x21 _x9 _x7 _x14 _x34 _x27 _x29)
  have h16 : ¬ p false 4 6 := fun t => c624 h h6 h10 h3 h15 t _x21
  have h17 : ¬ p false 4 5 := fun t => c622 h h11 h10 h3 h15 t _x21
  exact c1862 h h14 _x14 h7 h17 h13 h2 h12 h16
theorem c10542 (_x22 : p true 0 1) (_x40 : ¬ p true 4 5) (_x31 : p true 1 5) (_x32 : p true 1 6) (_x42 : p true 5 6) (_x36 : p true 2 6) (_x23 : ¬ p true 0 2) (_x39 : p true 3 6) (_x38 : p true 3 5) (_x28 : p true 1 2) (_x35 : p true 2 5) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 3 := fun t => c289 h t _x22 _x31 _x35 _x36 _x39
  exact c10533 h _x40 _x38 _x32 _x23 h0 _x42 _x36 _x22 _x28 _x35 _x34 _x27 _x29
theorem c10543 (_x37 : ¬ p true 3 4) (_x22 : ¬ p true 0 1) (_x40 : ¬ p true 4 5) (_x31 : p true 1 5) (_x36 : p true 2 6) (_x23 : ¬ p true 0 2) (_x39 : p true 3 6) (_x38 : p true 3 5) (_x28 : p true 1 2) (_x35 : p true 2 5) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x26 : ¬ p true 0 5) : False := by
  have h0 : p true 4 6 := Classical.byContradiction (fun t => c1047 h _x22 _x23 _x26 _x27 _x34 _x37 _x40 t)
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c3528 h _x26 _x23 _x22 _x40 t _x31 _x37 _x38 _x34 _x36 _x28)
  exact c769 h h1 _x28 _x35 _x38 _x39 h0
theorem c10544 (_x40 : ¬ p true 4 5) (_x31 : p true 1 5) (_x32 : p true 1 6) (_x42 : p true 5 6) (_x36 : p true 2 6) (_x23 : ¬ p true 0 2) (_x39 : p true 3 6) (_x38 : p true 3 5) (_x28 : p true 1 2) (_x35 : p true 2 5) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h1 : ¬ p true 0 1 := fun t => c10542 h t _x40 _x31 _x32 _x42 _x36 _x23 _x39 _x38 _x28 _x35 _x34 _x27 _x29
  have h2 : p true 3 4 := Classical.byContradiction (fun t => c10543 h t h1 _x40 _x31 _x36 _x23 _x39 _x38 _x28 _x35 _x34 _x27 h0)
  have h3 : ¬ p true 1 4 := fun t => c839 h _x32 t h2 _x38 _x35 _x36
  have h4 : ¬ p true 4 6 := fun t => c809 h _x31 _x29 h2 t _x36 _x35
  exact c1049 h h1 _x23 h0 _x27 h3 _x34 _x40 h4
theorem c10545 (_x16 : p false 3 4) (_x42 : p true 5 6) (_x36 : p true 2 6) (_x39 : p true 3 6) (_x38 : p true 3 5) (_x9 : p false 1 4) (_x28 : p true 1 2) (_x14 : ¬ p false 2 5) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 3 := Classical.byContradiction (fun t => c10519 h t _x14 _x34 _x27 _x29)
  have h1 : ¬ p true 0 2 := fun t => c5792 h h0 _x29 _x38 t
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h1)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h5 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h5)
  have h7 : ¬ p false 1 6 := fun t => c206 h h4 h2 h0 _x16 _x9 t
  have h8 : ¬ p false 1 5 := fun t => c86 h h6 h2 h0 _x16 _x9 t
  have h9 : p true 1 6 := Classical.byContradiction (fun t => c11 h h7 t)
  have h10 : p true 1 5 := Classical.byContradiction (fun t => c10 h h8 t)
  have h11 : p true 4 5 := Classical.byContradiction (fun t => c10544 h t h10 h9 _x42 _x36 h1 _x39 _x38 _x28 h3 _x34 _x27 _x29)
  have h12 : ¬ p true 3 4 := fun t => c789 h _x29 _x28 _x36 _x42 h11 t
  have h13 : ¬ p true 4 6 := fun t => c785 h _x29 _x28 _x36 t h11 _x38
  have h14 : ¬ p true 1 4 := fun t => c821 h t _x29 _x39 _x36 h3 h11
  have h15 : p true 0 1 := Classical.byContradiction (fun t => c3546 h h5 h1 t h13 h14 h12 h9 _x38 _x34 h3 _x28)
  have h16 : p true 0 3 := Classical.byContradiction (fun t => c1040 h h1 t h5 _x27 h14 _x34 h12 h13)
  exact c289 h h16 h15 h10 h3 _x36 _x39
theorem c10546 (_x9 : p false 1 4) (_x7 : ¬ p false 1 2) (_x14 : ¬ p false 2 5) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p false 2 3 := Classical.byContradiction (fun t => c10519 h t _x14 _x34 _x27 _x29)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h5 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h5)
  have h7 : p false 0 1 := Classical.byContradiction (fun t => c10538 h t _x9 _x7 _x14 _x34 _x27 _x29)
  have h8 : ¬ p false 3 5 := fun t => c46 h h6 h7 _x9 h3 h1 t
  have h9 : ¬ p false 3 6 := fun t => c166 h h4 h7 _x9 h3 h1 t
  have h10 : p true 3 5 := Classical.byContradiction (fun t => c17 h h8 t)
  have h11 : p true 3 6 := Classical.byContradiction (fun t => c18 h h9 t)
  have h12 : ¬ p true 0 2 := fun t => c5792 h h1 _x29 h10 t
  have h13 : ¬ p false 2 6 := fun t => c10539 h t h7 _x9 h0 _x14 _x34 _x27 _x29
  have h14 : p true 2 6 := Classical.byContradiction (fun t => c15 h h13 t)
  have h15 : ¬ p false 5 6 := fun t => c10541 h t _x9 _x7 _x14 _x34 _x27 _x29
  have h16 : p true 5 6 := Classical.byContradiction (fun t => c21 h h15 t)
  have h17 : ¬ p false 3 4 := fun t => c10545 h t h16 h14 h11 h10 _x9 h0 _x14 _x34 _x27 _x29
  have h18 : p true 3 4 := Classical.byContradiction (fun t => c16 h h17 t)
  have h19 : ¬ p true 1 4 := fun t => c787 h t h0 h14 h16 h10 h18
  have h20 : ¬ p true 4 5 := fun t => c789 h _x29 h0 h14 h16 t h18
  have h21 : ¬ p true 4 6 := fun t => c777 h _x29 h0 h2 h16 t h18
  have h22 : p true 0 3 := Classical.byContradiction (fun t => c10376 h h19 h12 t h16 h20 h0 h2 _x34 _x27 _x29)
  have h23 : p true 0 1 := Classical.byContradiction (fun t => c1049 h t h12 h5 _x27 h19 _x34 h20 h21)
  exact c269 h h22 h23 h0 h2 h16 h11
theorem c10547 (_x40 : ¬ p true 4 5) (_x38 : ¬ p true 3 5) (_x37 : p true 3 4) (_x42 : ¬ p true 5 6) (_x22 : p true 0 1) (_x25 : p true 0 4) (_x21 : p false 5 6) (_x41 : p true 4 6) (_x30 : p true 1 4) (_x28 : p true 1 2) (_x12 : p false 2 3) (_x34 : ¬ p true 2 4) (_x6 : p false 0 6) (_x26 : ¬ p true 0 5) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h3 : ¬ p false 0 3 := fun t => c670 h _x6 t _x12 h0 h2 _x21
  have h4 : ¬ p false 3 6 := fun t => c738 h _x6 h1 h2 h0 _x12 t
  have h5 : p true 0 3 := Classical.byContradiction (fun t => c3 h h3 t)
  have h6 : p true 3 6 := Classical.byContradiction (fun t => c18 h h4 t)
  have h7 : ¬ p true 2 6 := fun t => c153 h h5 _x22 _x28 t _x41 _x37
  have h8 : ¬ p true 0 2 := fun t => c197 h h5 t _x28 _x30 _x41 h6
  have h9 : ¬ p true 2 3 := fun t => c145 h _x25 _x22 _x28 t h6 _x41
  exact c1543 h h8 h9 _x34 h7 _x26 _x38 _x40 _x42
theorem c10548 (_x11 : ¬ p false 1 6) (_x19 : ¬ p false 4 5) (_x2 : p false 0 2) (_x16 : ¬ p false 3 4) (_x1 : ¬ p false 0 1) (_x4 : ¬ p false 0 4) (_x21 : p false 5 6) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) (_x6 : p false 0 6) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c1278 h _x1 _x7 t _x11 _x4 _x16 _x19 _x20)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c1273 h _x1 _x7 t _x11 _x4 _x16 _x19 _x20)
  exact c322 h _x6 _x2 _x12 h0 h1 _x21
theorem c10549 (_x16 : ¬ p false 3 4) (_x1 : ¬ p false 0 1) (_x21 : p false 5 6) (_x17 : p false 3 5) (_x30 : p true 1 4) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) (_x35 : p true 2 5) (_x34 : ¬ p true 2 4) (_x6 : p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h3 : ¬ p false 4 6 := fun t => c734 h _x6 h2 _x17 _x12 h0 t
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c20 h h3 t)
  have h5 : ¬ p false 0 4 := fun t => c706 h _x6 t h0 _x12 _x17 _x21
  have h6 : p true 0 4 := Classical.byContradiction (fun t => c4 h h5 t)
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h8 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h9 : ¬ p true 5 6 := fun t => c389 h h6 h8 h7 _x35 t h4
  have h10 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h11 : ¬ p true 3 5 := fun t => c31 h h6 h8 h7 _x35 t h10
  have h12 : p true 4 5 := Classical.byContradiction (fun t => c10547 h t h11 h10 h9 h8 h6 _x21 h4 _x30 h7 _x12 _x34 _x6 h1)
  have h13 : ¬ p true 0 2 := fun t => c41 h t h8 _x29 h10 h12 _x35
  have h14 : ¬ p true 3 6 := fun t => c773 h _x29 h7 _x35 h12 h4 t
  have h15 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h13)
  have h16 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h14)
  have h17 : ¬ p false 4 5 := fun t => c738 h _x6 h2 t h0 _x12 h16
  have h18 : p false 1 6 := Classical.byContradiction (fun t => c10548 h t h17 h15 _x16 _x1 h5 _x21 h3 _x7 _x12 _x6)
  have h19 : ¬ p false 1 5 := fun t => c326 h _x6 h15 _x12 _x17 t h18
  have h20 : ¬ p false 1 3 := fun t => c324 h h2 h15 _x12 t h18 _x21
  exact c1283 h _x1 _x7 h20 h19 h5 _x16 h17 h3
theorem c10550 (_x16 : p false 3 4) (_x21 : p false 5 6) (_x9 : ¬ p false 1 4) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) (_x14 : ¬ p false 2 5) (_x13 : p false 2 4) (_x6 : p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c7932 h h0 _x29 _x9 t)
  have h2 : ¬ p false 0 4 := fun t => c706 h _x6 t _x13 _x12 h1 _x21
  have h3 : p true 0 4 := Classical.byContradiction (fun t => c4 h h2 t)
  have h4 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h4)
  have h6 : ¬ p false 4 6 := fun t => c734 h _x6 h5 h1 _x12 _x13 t
  have h7 : p true 4 6 := Classical.byContradiction (fun t => c20 h h6 t)
  have h8 : ¬ p false 2 6 := fun t => c736 h _x6 h5 h1 _x16 _x13 t
  have h9 : ¬ p false 0 2 := fun t => c634 h _x6 t _x13 _x16 h1 _x21
  have h10 : p true 2 6 := Classical.byContradiction (fun t => c15 h h8 t)
  have h11 : p false 4 5 := Classical.byContradiction (fun t => c1474 h h9 _x7 _x14 h8 h2 _x9 t h6)
  have h12 : ¬ p true 0 3 := fun t => c229 h h3 t _x29 h0 h10 h7
  have h13 : ¬ p false 0 3 := fun t => c670 h _x6 t _x12 _x13 h11 _x21
  exact c3 h h13 h12
theorem c10551 (_x15 : p false 2 6) (_x1 : p false 0 1) (_x16 : ¬ p false 3 4) (_x21 : p false 5 6) (_x17 : p false 3 5) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) (_x35 : p true 2 5) (_x34 : ¬ p true 2 4) (_x6 : p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : ¬ p false 4 6 := fun t => c734 h _x6 h3 _x17 _x12 h1 t
  have h5 : p true 4 6 := Classical.byContradiction (fun t => c20 h h4 t)
  have h6 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h7 : ¬ p true 5 6 := fun t => c777 h _x29 h0 _x35 t h5 h6
  have h8 : ¬ p false 0 4 := fun t => c706 h _x6 t h1 _x12 _x17 _x21
  have h9 : p true 0 4 := Classical.byContradiction (fun t => c4 h h8 t)
  have h10 : ¬ p false 1 5 := fun t => c290 h _x6 _x1 t _x17 _x12 _x15
  have h11 : ¬ p false 1 6 := fun t => c298 h h3 _x1 t _x15 _x12 _x17
  have h12 : ¬ p false 1 3 := fun t => c276 h h3 _x1 t _x12 _x15 _x21
  have h13 : p true 1 5 := Classical.byContradiction (fun t => c10 h h10 t)
  have h14 : p true 1 6 := Classical.byContradiction (fun t => c11 h h11 t)
  have h15 : p false 4 5 := Classical.byContradiction (fun t => c1263 h _x7 h12 h10 h11 h8 _x16 t h4)
  have h16 : ¬ p true 0 2 := fun t => c99 h h9 t _x35 h13 _x29 h6
  have h17 : ¬ p true 2 6 := fun t => c809 h h13 _x29 h6 h5 t _x35
  have h18 : ¬ p true 2 3 := fun t => c851 h h14 h13 _x35 t h6 h5
  have h19 : ¬ p true 3 5 := fun t => c767 h h14 h0 _x35 t h6 h5
  have h20 : ¬ p false 3 6 := fun t => c738 h _x6 h3 h15 h1 _x12 t
  have h21 : p true 4 5 := Classical.byContradiction (fun t => c1543 h h16 h18 _x34 h17 h2 h19 t h7)
  have h22 : p true 3 6 := Classical.byContradiction (fun t => c18 h h20 t)
  exact c773 h _x29 h0 _x35 h21 h5 h22
theorem c10552 (_x21 : p false 5 6) (_x9 : ¬ p false 1 4) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) (_x14 : ¬ p false 2 5) (_x34 : ¬ p true 2 4) (_x6 : p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c7932 h h3 _x29 _x9 t)
  have h5 : ¬ p false 4 6 := fun t => c734 h _x6 h2 h4 _x12 h0 t
  have h6 : p true 4 6 := Classical.byContradiction (fun t => c20 h h5 t)
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h8 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h9 : ¬ p false 0 4 := fun t => c706 h _x6 t h0 _x12 h4 _x21
  have h10 : p true 0 4 := Classical.byContradiction (fun t => c4 h h9 t)
  have h11 : ¬ p false 3 4 := fun t => c10550 h t _x21 _x9 _x7 _x12 _x14 h0 _x6 _x29
  have h12 : p true 3 4 := Classical.byContradiction (fun t => c16 h h11 t)
  have h13 : p false 0 1 := Classical.byContradiction (fun t => c10549 h h11 t _x21 h4 h7 _x7 _x12 h8 _x34 _x6 _x29)
  have h14 : ¬ p false 2 6 := fun t => c10551 h t h13 h11 _x21 h4 _x7 _x12 h8 _x34 _x6 _x29
  have h15 : p true 2 6 := Classical.byContradiction (fun t => c15 h h14 t)
  have h16 : p false 0 2 := Classical.byContradiction (fun t => c1475 h t _x7 _x14 h14 h9 _x9 h11 h5)
  have h17 : ¬ p true 0 3 := fun t => c229 h h10 t _x29 h3 h15 h6
  have h18 : ¬ p true 1 5 := fun t => c809 h t _x29 h12 h6 h15 h8
  have h19 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h17)
  have h20 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h18)
  have h21 : p false 3 6 := Classical.byContradiction (fun t => c5002 h t h5 _x14 h14 h19 h16 h13)
  exact c296 h h16 h13 h20 _x21 h21 _x12
theorem c10553 (_x1 : ¬ p false 0 1) (_x21 : ¬ p false 5 6) (_x9 : ¬ p false 1 4) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) (_x35 : p true 2 5) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c7932 h h3 _x29 _x9 t)
  have h5 : ¬ p false 4 6 := fun t => c734 h h0 h2 h4 _x12 _x13 t
  have h6 : p true 4 6 := Classical.byContradiction (fun t => c20 h h5 t)
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h8 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h9 : ¬ p true 3 4 := fun t => c777 h _x29 h3 _x35 h8 h6 t
  have h10 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h9)
  have h11 : ¬ p false 2 6 := fun t => c736 h h0 h2 h4 h10 _x13 t
  have h12 : p true 2 6 := Classical.byContradiction (fun t => c15 h h11 t)
  have h13 : ¬ p true 3 5 := fun t => c813 h h7 _x29 t _x35 h12 h6
  have h14 : ¬ p true 2 3 := fun t => c797 h h7 _x29 t _x35 h8 h6
  have h15 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h16 : ¬ p true 0 4 := fun t => c389 h t h15 h3 _x35 h8 h6
  have h17 : ¬ p true 0 2 := fun t => c405 h t h15 h7 h6 h8 _x35
  have h18 : p true 3 6 := Classical.byContradiction (fun t => c987 h h17 h16 h1 _x27 h14 h9 h13 t)
  have h19 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h17)
  have h20 : ¬ p true 4 5 := fun t => c821 h h7 _x29 h18 h12 _x35 t
  have h21 : ¬ p true 0 3 := fun t => c269 h t h15 h3 _x35 h8 h18
  have h22 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h20)
  have h23 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h21)
  have h24 : ¬ p false 3 6 := fun t => c738 h h0 h2 h22 _x13 _x12 t
  have h25 : ¬ p false 1 5 := fun t => c7890 h t h11 h22 _x21 h24 h10 h5 _x1 h2 h19 h23 _x13 _x9
  exact c1372 h _x1 _x7 _x9 h25 h11 h24 h5 _x21
theorem c10554 (_x19 : p false 4 5) (_x1 : p false 0 1) (_x16 : p false 3 4) (_x21 : ¬ p false 5 6) (_x9 : ¬ p false 1 4) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) (_x13 : p false 2 4) (_x6 : p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h0)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c7932 h h2 _x29 _x9 t)
  have h4 : ¬ p false 2 6 := fun t => c736 h _x6 h1 h3 _x16 _x13 t
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c15 h h4 t)
  have h6 : ¬ p false 4 6 := fun t => c734 h _x6 h1 h3 _x12 _x13 t
  have h7 : p true 4 6 := Classical.byContradiction (fun t => c20 h h6 t)
  have h8 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h9 : ¬ p false 3 6 := fun t => c738 h _x6 h1 _x19 _x13 _x12 t
  have h10 : ¬ p false 1 3 := fun t => c34 h h1 _x1 t _x12 _x13 _x19
  have h11 : p false 1 5 := Classical.byContradiction (fun t => c1362 h _x7 h10 _x9 t h4 h9 h6 _x21)
  have h12 : ¬ p false 0 2 := fun t => c68 h t _x1 h11 _x19 _x16 _x12
  have h13 : ¬ p false 0 3 := fun t => c66 h t _x1 h11 _x19 _x13 _x12
  have h14 : p true 0 2 := Classical.byContradiction (fun t => c2 h h12 t)
  have h15 : p true 0 3 := Classical.byContradiction (fun t => c3 h h13 t)
  exact c225 h h15 h14 h5 h7 h8 _x29
theorem c10555 (_x7 : ¬ p false 1 2) (_x14 : ¬ p false 2 5) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 3 := Classical.byContradiction (fun t => c10519 h t _x14 _x34 _x27 _x29)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h4 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h4)
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h7 : ¬ p false 1 4 := fun t => c10546 h t _x7 _x14 _x34 _x27 _x29
  have h8 : p true 1 4 := Classical.byContradiction (fun t => c9 h h7 t)
  have h9 : p false 3 5 := Classical.byContradiction (fun t => c7932 h h6 _x29 h7 t)
  have h10 : ¬ p false 4 6 := fun t => c734 h h3 h5 h9 h0 h2 t
  have h11 : p true 4 6 := Classical.byContradiction (fun t => c20 h h10 t)
  have h12 : ¬ p false 5 6 := fun t => c10552 h t h7 _x7 h0 _x14 _x34 h3 _x29
  have h13 : p true 5 6 := Classical.byContradiction (fun t => c21 h h12 t)
  have h14 : ¬ p true 3 4 := fun t => c777 h _x29 h6 h1 h13 h11 t
  have h15 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h14)
  have h16 : ¬ p false 2 6 := fun t => c736 h h3 h5 h9 h15 h2 t
  have h17 : p true 2 6 := Classical.byContradiction (fun t => c15 h h16 t)
  have h18 : ¬ p true 3 5 := fun t => c813 h h8 _x29 t h1 h17 h11
  have h19 : p false 0 1 := Classical.byContradiction (fun t => c10553 h t h12 h7 _x7 h0 h1 h2 _x27 _x29)
  have h20 : ¬ p false 4 5 := fun t => c10554 h t h19 h15 h12 h7 _x7 h0 h2 h3 _x29
  have h21 : p true 4 5 := Classical.byContradiction (fun t => c19 h h20 t)
  have h22 : ¬ p true 3 6 := fun t => c773 h _x29 h6 h1 h21 h11 t
  have h23 : ¬ p true 1 6 := fun t => c3605 h h21 h8 h11 h14 t _x29 h13 h18 h17 h1 h6
  have h24 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h22)
  have h25 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h23)
  have h26 : ¬ p false 0 4 := fun t => c182 h t h19 h25 h24 h0 h2
  have h27 : ¬ p false 0 2 := fun t => c184 h t h19 h25 h24 h15 h2
  exact c1474 h h27 _x7 _x14 h16 h26 h7 h20 h10
theorem c10556 (_x16 : p false 3 4) (_x41 : p true 4 6) (_x2 : p false 0 2) (_x40 : p true 4 5) (_x31 : p true 1 5) (_x15 : p false 2 6) (_x22 : p true 0 1) (_x9 : p false 1 4) (_x7 : p false 1 2) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p false 0 3 := fun t => c242 h _x6 t _x16 _x9 _x7 _x15
  have h1 : ¬ p false 3 6 := fun t => c194 h _x6 _x2 _x7 _x9 _x16 t
  have h2 : p true 0 3 := Classical.byContradiction (fun t => c3 h h0 t)
  have h3 : p true 3 6 := Classical.byContradiction (fun t => c18 h h1 t)
  exact c533 h h2 _x22 _x31 _x40 _x41 h3
theorem c10557 (_x15 : p false 2 6) (_x1 : ¬ p false 0 1) (_x21 : p false 5 6) (_x9 : p false 1 4) (_x7 : p false 1 2) (_x12 : p false 2 3) (_x35 : p true 2 5) (_x13 : p false 2 4) (_x6 : p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h3 : ¬ p false 1 5 := fun t => c492 h _x6 h2 t _x9 _x13 _x15
  have h4 : ¬ p false 4 5 := fun t => c498 h _x6 h2 t _x9 _x7 _x15
  have h5 : ¬ p false 0 4 := fun t => c468 h h2 t _x9 _x7 _x15 _x21
  have h6 : p true 1 5 := Classical.byContradiction (fun t => c10 h h3 t)
  have h7 : p true 4 5 := Classical.byContradiction (fun t => c19 h h4 t)
  have h8 : ¬ p true 0 2 := fun t => c10529 h t h7 _x21 h0 _x9 _x12 _x35 _x13 _x6 _x29
  have h9 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h8)
  have h10 : ¬ p false 4 6 := fun t => c432 h h2 h9 _x7 _x9 t _x21
  have h11 : ¬ p false 1 6 := fun t => c444 h h2 h9 _x13 _x9 t _x21
  have h12 : p true 4 6 := Classical.byContradiction (fun t => c20 h h10 t)
  have h13 : ¬ p false 3 4 := fun t => c10556 h t h12 h9 h7 h6 _x15 h0 _x9 _x7 _x6
  have h14 : p false 1 3 := Classical.byContradiction (fun t => c1268 h _x1 t h3 h11 h5 h13 h4 h10)
  have h15 : ¬ p false 0 3 := fun t => c230 h _x6 t h14 _x9 _x13 _x15
  have h16 : ¬ p false 3 6 := fun t => c210 h _x6 h9 _x13 _x9 h14 t
  have h17 : p true 0 3 := Classical.byContradiction (fun t => c3 h h15 t)
  have h18 : p true 3 6 := Classical.byContradiction (fun t => c18 h h16 t)
  exact c533 h h17 h0 h6 h7 h12 h18
theorem c10558 (_x19 : p false 4 5) (_x16 : p false 3 4) (_x15 : ¬ p false 2 6) (_x1 : ¬ p false 0 1) (_x21 : p false 5 6) (_x9 : p false 1 4) (_x7 : p false 1 2) (_x12 : p false 2 3) (_x35 : p true 2 5) (_x13 : p false 2 4) (_x6 : p false 0 6) (_x5 : p false 0 5) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : ¬ p false 3 6 := fun t => c752 h _x9 _x7 _x12 t _x21 _x19
  have h3 : ¬ p false 0 3 := fun t => c670 h _x6 t _x12 _x13 _x19 _x21
  have h4 : ¬ p false 1 6 := fun t => c500 h _x6 _x5 _x19 _x13 _x7 t
  have h5 : ¬ p false 0 2 := fun t => c430 h _x6 t _x7 _x9 _x19 _x21
  have h6 : p true 3 6 := Classical.byContradiction (fun t => c18 h h2 t)
  have h7 : p true 0 3 := Classical.byContradiction (fun t => c3 h h3 t)
  have h8 : ¬ p true 1 5 := fun t => c289 h h7 h1 t _x35 h0 h6
  have h9 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h8)
  have h10 : ¬ p false 4 6 := fun t => c744 h h9 _x7 _x12 _x16 t _x21
  have h11 : ¬ p false 0 4 := fun t => c474 h _x6 t _x13 _x7 h9 _x21
  exact c1136 h _x1 h5 h3 h11 h4 _x15 h2 h10
theorem c10559 (_x16 : p false 3 4) (_x1 : ¬ p false 0 1) (_x21 : p false 5 6) (_x9 : p false 1 4) (_x7 : p false 1 2) (_x12 : p false 2 3) (_x14 : ¬ p false 2 5) (_x13 : p false 2 4) (_x6 : p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : ¬ p false 2 6 := fun t => c10557 h t _x1 _x21 _x9 _x7 _x12 h0 _x13 _x6 _x29
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h5 : ¬ p false 4 5 := fun t => c10558 h t _x16 h1 _x1 _x21 _x9 _x7 _x12 h0 _x13 _x6 h4
  have h6 : p true 4 5 := Classical.byContradiction (fun t => c19 h h5 t)
  have h7 : ¬ p true 0 2 := fun t => c10529 h t h6 _x21 h2 _x9 _x12 h0 _x13 _x6 _x29
  have h8 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h7)
  have h9 : ¬ p false 4 6 := fun t => c432 h h4 h8 _x7 _x9 t _x21
  have h10 : ¬ p false 1 6 := fun t => c444 h h4 h8 _x13 _x9 t _x21
  have h11 : ¬ p false 1 5 := fun t => c442 h _x6 h8 _x13 _x9 t _x21
  have h12 : ¬ p false 3 5 := fun t => c634 h _x6 h8 _x13 _x16 t _x21
  have h13 : ¬ p false 3 6 := fun t => c194 h _x6 h8 _x7 _x9 _x16 t
  exact c1862 h h11 _x14 h12 h5 h10 h1 h13 h9
theorem c10560 (_x19 : p false 4 5) (_x37 : p true 3 4) (_x36 : p true 2 6) (_x22 : p true 0 1) (_x21 : p false 5 6) (_x9 : p false 1 4) (_x7 : p false 1 2) (_x12 : p false 2 3) (_x35 : p true 2 5) (_x34 : ¬ p true 2 4) (_x6 : p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h3 : ¬ p false 3 6 := fun t => c752 h _x9 _x7 _x12 t _x21 _x19
  have h4 : ¬ p false 0 3 := fun t => c670 h _x6 t _x12 h0 _x19 _x21
  have h5 : ¬ p false 1 6 := fun t => c500 h _x6 h2 _x19 h0 _x7 t
  have h6 : ¬ p false 0 2 := fun t => c430 h _x6 t _x7 _x9 _x19 _x21
  have h7 : p true 3 6 := Classical.byContradiction (fun t => c18 h h3 t)
  have h8 : p true 0 3 := Classical.byContradiction (fun t => c3 h h4 t)
  have h9 : p true 1 6 := Classical.byContradiction (fun t => c11 h h5 t)
  have h10 : p true 0 2 := Classical.byContradiction (fun t => c2 h h6 t)
  have h11 : ¬ p true 1 5 := fun t => c289 h h8 _x22 t _x35 _x36 h7
  have h12 : ¬ p true 3 5 := fun t => c301 h h8 _x22 h9 _x36 _x35 t
  have h13 : ¬ p true 5 6 := fun t => c285 h h10 _x22 _x29 h7 t _x35
  have h14 : ¬ p true 1 4 := fun t => c10397 h t h10 _x22 _x37 _x19 _x9 h7 _x35 h0 _x6 h2
  have h15 : ¬ p true 4 6 := fun t => c161 h h10 _x22 _x29 _x37 t _x36
  have h16 : ¬ p true 0 4 := fun t => c219 h t h10 _x36 h9 _x29 _x37
  exact c1804 h h16 h14 _x34 h15 h1 h11 h12 h13
theorem c10561 (_x1 : ¬ p false 0 1) (_x21 : p false 5 6) (_x9 : p false 1 4) (_x7 : p false 1 2) (_x12 : p false 2 3) (_x14 : ¬ p false 2 5) (_x34 : ¬ p true 2 4) (_x6 : p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h5 : ¬ p false 2 6 := fun t => c10557 h t _x1 _x21 _x9 _x7 _x12 h0 h1 _x6 _x29
  have h6 : p true 2 6 := Classical.byContradiction (fun t => c15 h h5 t)
  have h7 : ¬ p false 3 4 := fun t => c10559 h t _x1 _x21 _x9 _x7 _x12 _x14 h1 _x6 _x29
  have h8 : p true 3 4 := Classical.byContradiction (fun t => c16 h h7 t)
  have h9 : ¬ p false 4 5 := fun t => c10560 h t h8 h6 h4 _x21 _x9 _x7 _x12 h0 _x34 _x6 _x29
  have h10 : p true 4 5 := Classical.byContradiction (fun t => c19 h h9 t)
  have h11 : ¬ p true 0 2 := fun t => c10529 h t h10 _x21 h4 _x9 _x12 h0 h1 _x6 _x29
  have h12 : ¬ p true 1 6 := fun t => c807 h t _x29 h8 h10 h0 h6
  have h13 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h11)
  have h14 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h12)
  exact c444 h h3 h13 h1 _x9 h14 _x21
theorem c10562 (_x21 : p false 5 6) (_x9 : p false 1 4) (_x7 : p false 1 2) (_x12 : p false 2 3) (_x14 : ¬ p false 2 5) (_x34 : ¬ p true 2 4) (_x6 : p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c10561 h t _x21 _x9 _x7 _x12 _x14 _x34 _x6 _x29)
  have h4 : ¬ p false 3 5 := fun t => c46 h h2 h3 _x9 h0 _x12 t
  have h5 : ¬ p false 3 6 := fun t => c264 h h2 h3 _x7 _x12 t _x21
  have h6 : ¬ p false 2 6 := fun t => c396 h h2 h3 _x9 h0 t _x21
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c17 h h4 t)
  have h8 : ¬ p false 0 2 := fun t => c10472 h _x21 t h6 h4 h5 h3 _x9 _x7 _x14 h0 _x6 h2
  have h9 : ¬ p true 0 2 := fun t => c5792 h _x12 _x29 h7 t
  exact c2 h h8 h9
theorem c10563 (_x16 : p false 3 4) (_x15 : p false 2 6) (_x22 : p true 0 1) (_x42 : p true 5 6) (_x9 : p false 1 4) (_x7 : p false 1 2) (_x12 : p false 2 3) (_x35 : p true 2 5) (_x13 : p false 2 4) (_x6 : p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h0)
  have h2 : ¬ p false 4 5 := fun t => c498 h _x6 h1 t _x9 _x7 _x15
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c19 h h2 t)
  have h4 : ¬ p false 1 5 := fun t => c492 h _x6 h1 t _x9 _x13 _x15
  have h5 : p true 1 5 := Classical.byContradiction (fun t => c10 h h4 t)
  have h6 : ¬ p false 0 3 := fun t => c242 h _x6 t _x16 _x9 _x7 _x15
  have h7 : ¬ p false 3 5 := fun t => c736 h _x6 h1 t _x16 _x13 _x15
  have h8 : ¬ p true 0 2 := fun t => c10535 h t _x16 h3 _x22 _x9 _x12 _x35 _x13 _x6 _x29
  have h9 : p true 0 3 := Classical.byContradiction (fun t => c3 h h6 t)
  have h10 : p true 3 5 := Classical.byContradiction (fun t => c17 h h7 t)
  have h11 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h8)
  have h12 : ¬ p false 1 6 := fun t => c206 h _x6 h11 _x12 _x16 _x9 t
  have h13 : ¬ p false 3 6 := fun t => c194 h _x6 h11 _x7 _x9 _x16 t
  have h14 : ¬ p true 4 6 := fun t => c10556 h _x16 t h11 h3 h5 _x15 _x22 _x9 _x7 _x6
  have h15 : p true 1 6 := Classical.byContradiction (fun t => c11 h h12 t)
  have h16 : p true 3 6 := Classical.byContradiction (fun t => c18 h h13 t)
  have h17 : ¬ p true 2 6 := fun t => c301 h h9 _x22 h15 t _x35 h10
  have h18 : ¬ p true 3 4 := fun t => c549 h h9 _x22 h15 _x42 h3 t
  have h19 : ¬ p true 0 4 := fun t => c561 h t h9 _x29 h15 _x42 h3
  have h20 : ¬ p true 2 3 := fun t => c307 h h9 _x22 h15 _x42 _x35 t
  have h21 : ¬ p true 1 4 := fun t => c521 h h9 _x22 t h3 _x42 h16
  have h22 : ¬ p true 1 2 := fun t => c269 h h9 _x22 t _x35 _x42 h16
  exact c1505 h h8 h22 h20 h17 h19 h21 h18 h14
theorem c10564 (_x11 : ¬ p false 1 6) (_x8 : ¬ p false 1 3) (_x4 : ¬ p false 0 4) (_x16 : ¬ p false 3 4) (_x19 : ¬ p false 4 5) (_x10 : ¬ p false 1 5) (_x1 : ¬ p false 0 1) (_x42 : p true 5 6) (_x9 : p false 1 4) (_x7 : p false 1 2) (_x12 : p false 2 3) (_x6 : p false 0 6) : False := by
  have h0 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c1268 h _x1 _x8 _x10 _x11 _x4 _x16 _x19 t)
  have h5 : ¬ p true 0 3 := fun t => c549 h t h2 h3 _x42 h1 h0
  have h6 : ¬ p false 0 3 := fun t => c234 h _x6 t _x12 _x7 _x9 h4
  exact c3 h h6 h5
theorem c10565 (_x18 : p false 3 6) (_x15 : p false 2 6) (_x1 : ¬ p false 0 1) (_x9 : p false 1 4) (_x14 : ¬ p false 2 5) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c10555 h t _x14 _x34 _x27 _x29)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : ¬ p false 4 5 := fun t => c498 h h1 h3 t _x9 h0 _x15
  have h5 : p true 4 5 := Classical.byContradiction (fun t => c19 h h4 t)
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h7 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h8 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h9 : p false 2 3 := Classical.byContradiction (fun t => c10519 h t _x14 _x34 _x27 _x29)
  have h10 : ¬ p false 5 6 := fun t => c10562 h t _x9 h0 h9 _x14 _x34 h1 _x29
  have h11 : p true 5 6 := Classical.byContradiction (fun t => c21 h h10 t)
  have h12 : ¬ p false 3 4 := fun t => c10563 h t _x15 h6 h11 _x9 h0 h9 h7 h8 h1 _x29
  have h13 : p true 3 4 := Classical.byContradiction (fun t => c16 h h12 t)
  have h14 : ¬ p true 0 2 := fun t => c41 h t h6 _x29 h13 h5 h7
  have h15 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h14)
  have h16 : ¬ p false 1 5 := fun t => c492 h h1 h3 t _x9 h8 _x15
  have h17 : p true 1 5 := Classical.byContradiction (fun t => c10 h h16 t)
  have h18 : ¬ p false 0 4 := fun t => c250 h h1 t _x9 h0 h9 _x18
  have h19 : ¬ p false 1 3 := fun t => c210 h h1 h15 h8 _x9 t _x18
  have h20 : p true 0 4 := Classical.byContradiction (fun t => c4 h h18 t)
  have h21 : ¬ p true 2 3 := fun t => c37 h h20 h6 _x29 t h7 h5
  have h22 : ¬ p true 3 6 := fun t => c535 h h20 h6 h17 h11 t h13
  have h23 : p false 1 6 := Classical.byContradiction (fun t => c10564 h t h19 h18 h12 h4 h16 _x1 h11 _x9 h0 h9 h1)
  have h24 : ¬ p false 3 5 := fun t => c380 h h1 h3 t h9 h0 h23
  have h25 : p true 3 5 := Classical.byContradiction (fun t => c17 h h24 t)
  have h26 : ¬ p true 1 2 := fun t => c31 h h20 h6 t h7 h25 h13
  have h27 : ¬ p true 1 6 := fun t => c547 h h20 h6 t h11 h25 h13
  have h28 : ¬ p true 4 6 := fun t => c509 h h20 h6 _x29 h25 h11 t
  exact c1611 h h14 h26 h21 _x34 _x27 h27 h22 h28
theorem c10566 (_x15 : p false 2 6) (_x1 : ¬ p false 0 1) (_x9 : p false 1 4) (_x14 : ¬ p false 2 5) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h2 : p false 2 3 := Classical.byContradiction (fun t => c10519 h t _x14 _x34 _x27 _x29)
  have h3 : p false 1 2 := Classical.byContradiction (fun t => c10555 h t _x14 _x34 _x27 _x29)
  have h4 : ¬ p false 5 6 := fun t => c10562 h t _x9 h3 h2 _x14 _x34 h1 _x29
  have h5 : p true 5 6 := Classical.byContradiction (fun t => c21 h h4 t)
  have h6 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h7 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h8 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h8)
  have h10 : ¬ p false 1 5 := fun t => c492 h h1 h9 t _x9 h7 _x15
  have h11 : ¬ p false 4 5 := fun t => c498 h h1 h9 t _x9 h3 _x15
  have h12 : p true 1 5 := Classical.byContradiction (fun t => c10 h h10 t)
  have h13 : p true 4 5 := Classical.byContradiction (fun t => c19 h h11 t)
  have h14 : ¬ p false 3 4 := fun t => c10563 h t _x15 h0 h5 _x9 h3 h2 h6 h7 h1 _x29
  have h15 : p true 3 4 := Classical.byContradiction (fun t => c16 h h14 t)
  have h16 : ¬ p false 3 6 := fun t => c10565 h t _x15 _x1 _x9 _x14 _x34 _x27 _x29
  have h17 : p true 3 6 := Classical.byContradiction (fun t => c18 h h16 t)
  have h18 : ¬ p true 0 4 := fun t => c535 h t h0 h12 h5 h17 h15
  have h19 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h18)
  have h20 : ¬ p false 3 5 := fun t => c130 h h9 h19 _x9 h3 h2 t
  have h21 : ¬ p false 1 3 := fun t => c252 h h1 h19 _x9 t h2 _x15
  have h22 : p true 3 5 := Classical.byContradiction (fun t => c17 h h20 t)
  have h23 : p false 0 3 := Classical.byContradiction (fun t => c1672 h t h21 h14 h16 h10 _x14 h11 h4)
  have h24 : ¬ p true 4 6 := fun t => c2329 h h6 h15 h22 h17 h13 t h5
  have h25 : ¬ p false 4 6 := fun t => c234 h h1 h23 h2 h3 _x9 t
  exact c20 h h25 h24
theorem c10567 (_x40 : ¬ p true 4 5) (_x36 : p true 2 6) (_x22 : p true 0 1) (_x42 : p true 5 6) (_x9 : p false 1 4) (_x7 : p false 1 2) (_x12 : p false 2 3) (_x35 : p true 2 5) (_x34 : ¬ p true 2 4) (_x6 : p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h4 : ¬ p false 0 3 := fun t => c114 h h2 t _x12 _x7 _x9 h3
  have h5 : ¬ p false 1 6 := fun t => c500 h _x6 h2 h3 h0 _x7 t
  have h6 : ¬ p false 3 6 := fun t => c738 h _x6 h2 h3 h0 _x12 t
  have h7 : p true 0 3 := Classical.byContradiction (fun t => c3 h h4 t)
  have h8 : p true 1 6 := Classical.byContradiction (fun t => c11 h h5 t)
  have h9 : p true 3 6 := Classical.byContradiction (fun t => c18 h h6 t)
  have h10 : ¬ p true 1 2 := fun t => c269 h h7 _x22 t _x35 _x42 h9
  have h11 : ¬ p true 0 2 := fun t => c337 h h7 t _x35 _x42 h8 _x29
  have h12 : ¬ p true 2 3 := fun t => c307 h h7 _x22 h8 _x42 _x35 t
  have h13 : ¬ p true 3 5 := fun t => c301 h h7 _x22 h8 _x36 _x35 t
  have h14 : ¬ p true 1 5 := fun t => c289 h h7 _x22 t _x35 _x36 h9
  exact c1561 h h11 h10 h12 _x34 h1 h14 h13 _x40
theorem c10568 (_x16 : p false 3 4) (_x40 : p true 4 5) (_x15 : ¬ p false 2 6) (_x22 : p true 0 1) (_x9 : p false 1 4) (_x7 : p false 1 2) (_x12 : p false 2 3) (_x14 : ¬ p false 2 5) (_x13 : p false 2 4) (_x6 : p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : ¬ p true 0 2 := fun t => c10535 h t _x16 _x40 _x22 _x9 _x12 h1 _x13 _x6 _x29
  have h5 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h4)
  have h6 : ¬ p false 1 6 := fun t => c206 h _x6 h5 _x12 _x16 _x9 t
  have h7 : ¬ p false 1 5 := fun t => c86 h h3 h5 _x12 _x16 _x9 t
  have h8 : ¬ p false 3 6 := fun t => c194 h _x6 h5 _x7 _x9 _x16 t
  have h9 : ¬ p false 3 5 := fun t => c74 h h3 h5 _x7 _x9 _x16 t
  have h10 : p true 1 5 := Classical.byContradiction (fun t => c10 h h7 t)
  have h11 : p true 3 6 := Classical.byContradiction (fun t => c18 h h8 t)
  have h12 : ¬ p true 0 3 := fun t => c289 h t _x22 h10 h1 h0 h11
  have h13 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h12)
  have h14 : ¬ p false 4 6 := fun t => c234 h _x6 h13 _x12 _x7 _x9 t
  have h15 : ¬ p false 4 5 := fun t => c114 h h3 h13 _x12 _x7 _x9 t
  exact c1862 h h7 _x14 h9 h15 h6 _x15 h8 h14
theorem c10569 (_x18 : p false 3 6) (_x1 : ¬ p false 0 1) (_x9 : p false 1 4) (_x14 : ¬ p false 2 5) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h1 : p false 2 3 := Classical.byContradiction (fun t => c10519 h t _x14 _x34 _x27 _x29)
  have h2 : p false 1 2 := Classical.byContradiction (fun t => c10555 h t _x14 _x34 _x27 _x29)
  have h3 : ¬ p false 5 6 := fun t => c10562 h t _x9 h2 h1 _x14 _x34 h0 _x29
  have h4 : p true 5 6 := Classical.byContradiction (fun t => c21 h h3 t)
  have h5 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h7 : ¬ p false 2 6 := fun t => c10566 h t _x1 _x9 _x14 _x34 _x27 _x29
  have h8 : p true 2 6 := Classical.byContradiction (fun t => c15 h h7 t)
  have h9 : p true 4 5 := Classical.byContradiction (fun t => c10567 h t h8 h6 h4 _x9 h2 h1 h5 _x34 h0 _x29)
  have h10 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h11 : ¬ p false 3 4 := fun t => c10568 h t h9 h7 h6 _x9 h2 h1 _x14 h10 h0 _x29
  have h12 : p true 3 4 := Classical.byContradiction (fun t => c16 h h11 t)
  have h13 : ¬ p true 1 2 := fun t => c789 h _x29 t h8 h4 h9 h12
  have h14 : ¬ p true 1 6 := fun t => c807 h t _x29 h12 h9 h5 h8
  have h15 : ¬ p true 0 2 := fun t => c41 h t h6 _x29 h12 h9 h5
  have h16 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h17 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h16)
  have h18 : ¬ p false 0 4 := fun t => c250 h h0 t _x9 h2 h1 _x18
  have h19 : ¬ p false 1 5 := fun t => c370 h h0 h17 t h2 h1 _x18
  have h20 : p true 0 4 := Classical.byContradiction (fun t => c4 h h18 t)
  have h21 : p true 1 5 := Classical.byContradiction (fun t => c10 h h19 t)
  have h22 : ¬ p true 2 3 := fun t => c37 h h20 h6 _x29 t h5 h9
  have h23 : ¬ p true 3 6 := fun t => c513 h h20 h6 _x29 t h4 h9
  have h24 : ¬ p true 4 6 := fun t => c409 h h20 h6 h21 h5 h8 t
  exact c1611 h h15 h13 h22 _x34 _x27 h14 h23 h24
theorem c10570 (_x1 : ¬ p false 0 1) (_x9 : p false 1 4) (_x14 : ¬ p false 2 5) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h1 : p false 2 3 := Classical.byContradiction (fun t => c10519 h t _x14 _x34 _x27 _x29)
  have h2 : p false 1 2 := Classical.byContradiction (fun t => c10555 h t _x14 _x34 _x27 _x29)
  have h3 : ¬ p false 5 6 := fun t => c10562 h t _x9 h2 h1 _x14 _x34 h0 _x29
  have h4 : p true 5 6 := Classical.byContradiction (fun t => c21 h h3 t)
  have h5 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h6 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h7 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h8 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h9 : ¬ p false 2 6 := fun t => c10566 h t _x1 _x9 _x14 _x34 _x27 _x29
  have h10 : p true 2 6 := Classical.byContradiction (fun t => c15 h h9 t)
  have h11 : p true 4 5 := Classical.byContradiction (fun t => c10567 h t h10 h8 h4 _x9 h2 h1 h5 _x34 h0 _x29)
  have h12 : ¬ p false 3 4 := fun t => c10568 h t h11 h9 h8 _x9 h2 h1 _x14 h6 h0 _x29
  have h13 : p true 3 4 := Classical.byContradiction (fun t => c16 h h12 t)
  have h14 : ¬ p true 0 2 := fun t => c41 h t h8 _x29 h13 h11 h5
  have h15 : ¬ p true 1 6 := fun t => c807 h t _x29 h13 h11 h5 h10
  have h16 : ¬ p true 1 2 := fun t => c789 h _x29 t h10 h4 h11 h13
  have h17 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h15)
  have h18 : ¬ p false 0 3 := fun t => c238 h h0 t h1 h6 _x9 h17
  have h19 : p true 0 3 := Classical.byContradiction (fun t => c3 h h18 t)
  have h20 : ¬ p false 3 6 := fun t => c10569 h t _x1 _x9 _x14 _x34 _x27 _x29
  have h21 : p true 3 6 := Classical.byContradiction (fun t => c18 h h20 t)
  have h22 : ¬ p true 0 4 := fun t => c513 h t h8 _x29 h21 h4 h11
  have h23 : ¬ p true 1 5 := fun t => c289 h h19 h8 t h5 h10 h21
  have h24 : ¬ p true 1 4 := fun t => c821 h t _x29 h21 h10 h5 h11
  exact c893 h h14 h22 h7 _x27 h16 h24 h23 h15
theorem c10571 (_x15 : p false 2 6) (_x1 : p false 0 1) (_x21 : ¬ p false 5 6) (_x9 : p false 1 4) (_x7 : p false 1 2) (_x12 : p false 2 3) (_x14 : ¬ p false 2 5) (_x13 : p false 2 4) (_x6 : p false 0 6) (_x5 : p false 0 5) : False := by
  have h0 : ¬ p false 3 5 := fun t => c46 h _x5 _x1 _x9 _x13 _x12 t
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h h0 t)
  have h2 : ¬ p false 3 6 := fun t => c166 h _x6 _x1 _x9 _x13 _x12 t
  have h3 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h4 : ¬ p false 1 5 := fun t => c492 h _x6 _x5 t _x9 _x13 _x15
  have h5 : ¬ p false 4 5 := fun t => c498 h _x6 _x5 t _x9 _x7 _x15
  have h6 : ¬ p false 3 4 := fun t => c170 h _x6 _x1 _x9 t _x12 _x15
  have h7 : p true 4 5 := Classical.byContradiction (fun t => c19 h h5 t)
  have h8 : ¬ p true 4 6 := fun t => c5348 h _x9 _x15 h7 _x1 _x13 t _x6 h3 _x12 h1
  have h9 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h8)
  have h10 : ¬ p false 0 3 := fun t => c234 h _x6 t _x12 _x7 _x9 h9
  have h11 : ¬ p false 1 3 := fun t => c154 h _x6 _x1 t _x12 _x13 h9
  exact c1672 h h10 h11 h6 h2 h4 _x14 h5 _x21
theorem c10572 (_x40 : ¬ p true 4 5) (_x9 : p false 1 4) (_x14 : ¬ p false 2 5) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h0)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h4 : p false 2 3 := Classical.byContradiction (fun t => c10519 h t _x14 _x34 _x27 _x29)
  have h5 : p false 1 2 := Classical.byContradiction (fun t => c10555 h t _x14 _x34 _x27 _x29)
  have h6 : ¬ p false 5 6 := fun t => c10562 h t _x9 h5 h4 _x14 _x34 h2 _x29
  have h7 : p false 0 1 := Classical.byContradiction (fun t => c10570 h t _x9 _x14 _x34 _x27 _x29)
  have h8 : ¬ p false 2 6 := fun t => c10571 h t h7 h6 _x9 h5 h4 _x14 h3 h2 h1
  have h9 : p true 2 6 := Classical.byContradiction (fun t => c15 h h8 t)
  have h10 : ¬ p false 3 5 := fun t => c46 h h1 h7 _x9 h3 h4 t
  have h11 : p true 3 5 := Classical.byContradiction (fun t => c17 h h10 t)
  have h12 : ¬ p true 0 2 := fun t => c5792 h h4 _x29 h11 t
  have h13 : p true 5 6 := Classical.byContradiction (fun t => c21 h h6 t)
  have h14 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h15 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h16 : ¬ p true 0 1 := fun t => c10567 h _x40 h9 t h13 _x9 h5 h4 h14 _x34 h2 _x29
  have h17 : ¬ p false 3 4 := fun t => c22 h h1 h7 h5 h4 t h15
  have h18 : ¬ p false 0 3 := fun t => c114 h h1 t h4 h5 _x9 h15
  have h19 : ¬ p false 1 6 := fun t => c500 h h2 h1 h15 h3 h5 t
  have h20 : ¬ p false 1 3 := fun t => c34 h h1 h7 t h4 h3 h15
  have h21 : p true 3 4 := Classical.byContradiction (fun t => c16 h h17 t)
  have h22 : p true 1 6 := Classical.byContradiction (fun t => c11 h h19 t)
  have h23 : p false 4 6 := Classical.byContradiction (fun t => c1722 h h18 h20 h17 h10 h19 h8 t h6)
  have h24 : ¬ p true 1 4 := fun t => c839 h h22 t h21 h11 h14 h9
  have h25 : ¬ p false 1 5 := fun t => c490 h h2 h1 t h5 h3 h23
  have h26 : p true 4 6 := Classical.byContradiction (fun t => c1049 h h16 h12 h0 _x27 h24 _x34 _x40 t)
  have h27 : p true 1 5 := Classical.byContradiction (fun t => c10 h h25 t)
  exact c809 h h27 _x29 h21 h26 h9 h14
theorem c10573 (_x16 : p false 3 4) (_x15 : ¬ p false 2 6) (_x2 : p false 0 2) (_x18 : ¬ p false 3 6) (_x17 : ¬ p false 3 5) (_x1 : p false 0 1) (_x9 : p false 1 4) (_x7 : p false 1 2) (_x12 : p false 2 3) (_x14 : ¬ p false 2 5) (_x6 : p false 0 6) (_x5 : p false 0 5) : False := by
  have h0 : ¬ p false 4 6 := fun t => c142 h _x6 _x1 _x7 _x12 _x16 t
  have h1 : ¬ p false 4 5 := fun t => c22 h _x5 _x1 _x7 _x12 _x16 t
  have h2 : ¬ p false 1 6 := fun t => c206 h _x6 _x2 _x12 _x16 _x9 t
  have h3 : ¬ p false 1 5 := fun t => c86 h _x5 _x2 _x12 _x16 _x9 t
  exact c1862 h h3 _x14 _x17 h1 h2 _x15 _x18 h0
theorem c10574 (_x9 : p false 1 4) (_x14 : ¬ p false 2 5) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c10555 h t _x14 _x34 _x27 _x29)
  have h1 : p false 2 3 := Classical.byContradiction (fun t => c10519 h t _x14 _x34 _x27 _x29)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h5 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h5)
  have h7 : ¬ p false 5 6 := fun t => c10562 h t _x9 h0 h1 _x14 _x34 h4 _x29
  have h8 : p true 5 6 := Classical.byContradiction (fun t => c21 h h7 t)
  have h9 : p false 0 1 := Classical.byContradiction (fun t => c10570 h t _x9 _x14 _x34 _x27 _x29)
  have h10 : ¬ p false 3 5 := fun t => c46 h h6 h9 _x9 h3 h1 t
  have h11 : ¬ p false 3 6 := fun t => c166 h h4 h9 _x9 h3 h1 t
  have h12 : p true 3 5 := Classical.byContradiction (fun t => c17 h h10 t)
  have h13 : p true 3 6 := Classical.byContradiction (fun t => c18 h h11 t)
  have h14 : ¬ p true 0 2 := fun t => c5792 h h1 _x29 h12 t
  have h15 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h14)
  have h16 : ¬ p false 2 6 := fun t => c10571 h t h9 h7 _x9 h0 h1 _x14 h3 h4 h6
  have h17 : p true 2 6 := Classical.byContradiction (fun t => c15 h h16 t)
  have h18 : p true 4 5 := Classical.byContradiction (fun t => c10572 h t _x9 _x14 _x34 _x27 _x29)
  have h19 : ¬ p false 3 4 := fun t => c10573 h t h16 h15 h11 h10 h9 _x9 h0 h1 _x14 h4 h6
  have h20 : p true 3 4 := Classical.byContradiction (fun t => c16 h h19 t)
  have h21 : ¬ p true 4 6 := fun t => c3184 h h12 h8 t h13 h17 h18 h20
  have h22 : ¬ p true 1 6 := fun t => c807 h t _x29 h20 h18 h2 h17
  have h23 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h21)
  have h24 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h22)
  have h25 : ¬ p false 1 5 := fun t => c490 h h4 h6 t h0 h3 h23
  have h26 : ¬ p false 0 3 := fun t => c234 h h4 t h1 h0 _x9 h23
  have h27 : ¬ p false 1 3 := fun t => c154 h h4 h9 t h1 h3 h23
  have h28 : ¬ p false 4 5 := fun t => c500 h h4 h6 t h3 h0 h24
  exact c1672 h h26 h27 h19 h11 h25 _x14 h28 h7
theorem c10575 (_x8 : p false 1 3) (_x42 : p true 5 6) (_x2 : p false 0 2) (_x38 : p true 3 5) (_x16 : p false 3 4) (_x15 : p false 2 6) (_x22 : p true 0 1) (_x7 : p false 1 2) (_x6 : p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 4 6 := fun t => c190 h _x6 _x2 _x7 _x8 _x16 t
  have h1 : ¬ p false 0 4 := fun t => c258 h _x6 t _x16 _x8 _x7 _x15
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c20 h h0 t)
  have h3 : p true 0 4 := Classical.byContradiction (fun t => c4 h h1 t)
  exact c509 h h3 _x22 _x29 _x38 _x42 h2
theorem c10576 (_x16 : p false 3 4) (_x15 : p false 2 6) (_x1 : ¬ p false 0 1) (_x14 : ¬ p false 2 5) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : ¬ p false 1 4 := fun t => c10574 h t _x14 _x34 _x27 _x29
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c9 h h1 t)
  have h3 : p false 1 2 := Classical.byContradiction (fun t => c10555 h t _x14 _x34 _x27 _x29)
  have h4 : p false 2 3 := Classical.byContradiction (fun t => c10519 h t _x14 _x34 _x27 _x29)
  have h5 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h7 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h7)
  have h9 : ¬ p true 2 3 := fun t => c10476 h _x15 _x1 h1 _x16 h3 t _x14 _x34 h6 _x29
  have h10 : ¬ p false 3 5 := fun t => c736 h h6 h8 t _x16 h5 _x15
  have h11 : ¬ p false 4 5 := fun t => c740 h h6 h8 t _x16 h4 _x15
  have h12 : p true 3 5 := Classical.byContradiction (fun t => c17 h h10 t)
  have h13 : ¬ p true 1 2 := fun t => c7932 h t _x29 h1 h10
  have h14 : ¬ p true 3 6 := fun t => c8000 h _x1 h7 t _x29 h1 h10
  have h15 : ¬ p true 0 2 := fun t => c5792 h h4 _x29 h12 t
  have h16 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h14)
  have h17 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h15)
  have h18 : ¬ p false 1 5 := fun t => c370 h h6 h8 t h3 h4 h16
  have h19 : ¬ p false 5 6 := fun t => c636 h h8 h17 h5 _x16 h16 t
  have h20 : p true 1 5 := Classical.byContradiction (fun t => c10 h h18 t)
  have h21 : p true 5 6 := Classical.byContradiction (fun t => c21 h h19 t)
  have h22 : ¬ p false 1 3 := fun t => c10575 h t h21 h17 h12 _x16 _x15 h0 h3 h6 _x29
  have h23 : p false 1 6 := Classical.byContradiction (fun t => c5730 h _x14 h19 h22 _x1 h1 h6 _x15 t h5 h11 _x16)
  have h24 : ¬ p false 0 4 := fun t => c260 h h6 t _x16 h4 h3 h23
  have h25 : ¬ p false 0 3 := fun t => c244 h h6 t _x16 h5 h3 h23
  have h26 : p true 0 4 := Classical.byContradiction (fun t => c4 h h24 t)
  have h27 : p true 0 3 := Classical.byContradiction (fun t => c3 h h25 t)
  have h28 : ¬ p true 4 6 := fun t => c557 h h26 h27 _x29 h20 h21 t
  have h29 : ¬ p true 1 6 := fun t => c577 h h26 h27 h12 h21 t h2
  exact c1611 h h15 h13 h9 _x34 _x27 h29 h14 h28
theorem c10577 (_x11 : ¬ p false 1 6) (_x8 : ¬ p false 1 3) (_x33 : ¬ p true 2 3) (_x23 : ¬ p true 0 2) (_x4 : ¬ p false 0 4) (_x19 : ¬ p false 4 5) (_x10 : ¬ p false 1 5) (_x21 : p false 5 6) (_x16 : ¬ p false 3 4) (_x1 : ¬ p false 0 1) (_x9 : ¬ p false 1 4) (_x12 : p false 2 3) (_x34 : ¬ p true 2 4) (_x6 : p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h2 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h4 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h5 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h6 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h6)
  have h8 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h9 : p false 4 6 := Classical.byContradiction (fun t => c1268 h _x1 _x8 _x10 _x11 _x4 _x16 _x19 t)
  have h10 : ¬ p false 3 5 := fun t => c734 h _x6 h7 t _x12 h5 h9
  have h11 : ¬ p false 0 3 := fun t => c672 h h7 t _x12 h5 h9 _x21
  have h12 : p true 3 5 := Classical.byContradiction (fun t => c17 h h10 t)
  have h13 : ¬ p true 1 2 := fun t => c7932 h t _x29 _x9 h10
  have h14 : ¬ p true 3 6 := fun t => c8000 h _x1 h6 t _x29 _x9 h10
  have h15 : p true 0 3 := Classical.byContradiction (fun t => c3 h h11 t)
  have h16 : ¬ p true 5 6 := fun t => c547 h h0 h3 h8 t h12 h2
  have h17 : ¬ p true 4 6 := fun t => c545 h h15 h3 h8 t h1 h12
  exact c9748 h h16 h4 _x34 _x33 h13 _x23 h15 h12 h14 h1 h17
theorem c10578 (_x42 : ¬ p true 5 6) (_x24 : p true 0 3) (_x39 : ¬ p true 3 6) (_x28 : ¬ p true 1 2) (_x38 : p true 3 5) (_x33 : ¬ p true 2 3) (_x23 : ¬ p true 0 2) (_x40 : p true 4 5) (_x22 : p true 0 1) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 4 6 := Classical.byContradiction (fun t => c1608 h _x23 _x28 _x33 _x34 _x27 _x39 t _x42)
  have h1 : p true 1 6 := Classical.byContradiction (fun t => c1610 h _x23 _x28 _x33 _x34 _x27 t _x39 _x42)
  exact c545 h _x24 _x22 h1 h0 _x40 _x38
theorem c10579 (_x18 : p false 3 6) (_x21 : p false 5 6) (_x16 : ¬ p false 3 4) (_x1 : ¬ p false 0 1) (_x14 : ¬ p false 2 5) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : ¬ p false 1 4 := fun t => c10574 h t _x14 _x34 _x27 _x29
  have h3 : p false 1 2 := Classical.byContradiction (fun t => c10555 h t _x14 _x34 _x27 _x29)
  have h4 : p false 2 3 := Classical.byContradiction (fun t => c10519 h t _x14 _x34 _x27 _x29)
  have h5 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h6 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h8 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h8)
  have h10 : ¬ p false 1 5 := fun t => c370 h h7 h9 t h3 h4 _x18
  have h11 : ¬ p false 4 5 := fun t => c738 h h7 h9 t h6 h4 _x18
  have h12 : ¬ p false 0 4 := fun t => c708 h h9 t h6 h4 _x18 _x21
  have h13 : p true 4 5 := Classical.byContradiction (fun t => c19 h h11 t)
  have h14 : p true 0 4 := Classical.byContradiction (fun t => c4 h h12 t)
  have h15 : ¬ p true 0 2 := fun t => c41 h t h1 _x29 h0 h13 h5
  have h16 : ¬ p true 2 3 := fun t => c37 h h14 h1 _x29 t h5 h13
  have h17 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h15)
  have h18 : ¬ p false 1 3 := fun t => c312 h h9 h17 h3 t _x18 _x21
  have h19 : p false 1 6 := Classical.byContradiction (fun t => c10577 h t h18 h16 h15 h12 h11 h10 _x21 _x16 _x1 h2 h4 _x34 h7 _x29)
  have h20 : ¬ p false 3 5 := fun t => c380 h h7 h9 t h4 h3 h19
  have h21 : ¬ p false 0 3 := fun t => c356 h h9 t h4 h3 h19 _x21
  have h22 : p true 3 5 := Classical.byContradiction (fun t => c17 h h20 t)
  have h23 : ¬ p true 1 2 := fun t => c7932 h t _x29 h2 h20
  have h24 : ¬ p true 3 6 := fun t => c8000 h _x1 h8 t _x29 h2 h20
  have h25 : p true 0 3 := Classical.byContradiction (fun t => c3 h h21 t)
  have h26 : p true 5 6 := Classical.byContradiction (fun t => c10578 h t h25 h24 h23 h22 h16 h15 h13 h1 _x34 _x27)
  have h27 : ¬ p true 1 6 := fun t => c561 h h14 h25 _x29 t h26 h13
  have h28 : ¬ p true 4 6 := fun t => c509 h h14 h1 _x29 h22 h26 t
  exact c1611 h h15 h23 h16 _x34 _x27 h27 h24 h28
theorem c10580 (_x23 : p true 0 2) (_x25 : p true 0 4) (_x32 : p true 1 6) (_x41 : p true 4 6) (_x39 : p true 3 6) (_x37 : p true 3 4) (_x22 : p true 0 1) (_x30 : p true 1 4) (_x35 : p true 2 5) (_x34 : ¬ p true 2 4) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 5 6 := fun t => c285 h _x23 _x22 _x29 _x39 t _x35
  have h1 : ¬ p true 1 5 := fun t => c453 h _x25 _x23 _x35 t _x32 _x41
  have h2 : ¬ p true 4 5 := fun t => c41 h _x23 _x22 _x29 _x37 t _x35
  have h3 : ¬ p true 2 3 := fun t => c189 h _x23 _x22 _x32 _x41 _x37 t
  exact c8791 h _x25 h2 _x30 _x39 _x34 _x23 h0 h3 h1 _x41 _x29
theorem c10581 (_x38 : p true 3 5) (_x42 : ¬ p true 5 6) (_x40 : ¬ p true 4 5) (_x23 : ¬ p true 0 2) (_x25 : p true 0 4) (_x41 : p true 4 6) (_x39 : p true 3 6) (_x37 : p true 3 4) (_x22 : p true 0 1) (_x30 : p true 1 4) (_x35 : p true 2 5) (_x13 : p false 2 4) (_x6 : p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h1 : ¬ p true 1 2 := fun t => c31 h _x25 _x22 t _x35 _x38 _x37
  have h2 : ¬ p true 2 6 := fun t => c813 h _x30 _x29 _x38 _x35 t _x41
  have h3 : ¬ p true 1 5 := fun t => c529 h _x25 _x22 t _x38 _x39 _x41
  exact c7997 h _x40 h3 _x25 _x42 h2 _x22 _x23 h0 _x39 h1 _x13 _x6
theorem c10582 (_x42 : ¬ p true 5 6) (_x40 : ¬ p true 4 5) (_x25 : p true 0 4) (_x32 : p true 1 6) (_x41 : p true 4 6) (_x39 : p true 3 6) (_x21 : p false 5 6) (_x37 : p true 3 4) (_x22 : p true 0 1) (_x30 : p true 1 4) (_x12 : p false 2 3) (_x35 : p true 2 5) (_x34 : ¬ p true 2 4) (_x6 : p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 2 := fun t => c10580 h t _x25 _x32 _x41 _x39 _x37 _x22 _x30 _x35 _x34 _x29
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h3 : ¬ p true 3 5 := fun t => c10581 h t _x42 _x40 h0 _x25 _x41 _x39 _x37 _x22 _x30 _x35 h1 _x6 _x29
  have h4 : ¬ p true 1 2 := fun t => c10547 h _x40 h3 _x37 _x42 _x22 _x25 _x21 _x41 _x30 t _x12 _x34 _x6 h2
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c1548 h h0 h4 _x34 t h2 h3 _x40 _x42)
  have h6 : p true 2 3 := Classical.byContradiction (fun t => c1558 h h0 h4 t _x34 h2 h3 _x40 _x42)
  exact c179 h _x25 _x22 _x32 h5 h6 _x37
theorem c10583 (_x40 : ¬ p true 4 5) (_x25 : p true 0 4) (_x32 : p true 1 6) (_x41 : p true 4 6) (_x39 : p true 3 6) (_x21 : p false 5 6) (_x37 : p true 3 4) (_x22 : p true 0 1) (_x30 : p true 1 4) (_x12 : p false 2 3) (_x35 : p true 2 5) (_x34 : ¬ p true 2 4) (_x6 : p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 2 := fun t => c10580 h t _x25 _x32 _x41 _x39 _x37 _x22 _x30 _x35 _x34 _x29
  have h1 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h2 : p true 5 6 := Classical.byContradiction (fun t => c10582 h t _x40 _x25 _x32 _x41 _x39 _x21 _x37 _x22 _x30 _x12 _x35 _x34 _x6 _x29)
  have h3 : ¬ p true 1 5 := fun t => c535 h _x25 _x22 t h2 _x39 _x37
  have h4 : ¬ p true 3 5 := fun t => c547 h _x25 _x22 _x32 h2 t _x37
  have h5 : ¬ p true 1 2 := fun t => c775 h _x30 t _x35 h2 _x39 _x37
  have h6 : ¬ p true 2 3 := fun t => c797 h _x30 _x29 t _x35 h2 _x41
  exact c1561 h h0 h5 h6 _x34 h1 h3 h4 _x40
theorem c10584 (_x21 : p false 5 6) (_x15 : p false 2 6) (_x1 : ¬ p false 0 1) (_x14 : ¬ p false 2 5) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 3 4 := fun t => c10576 h t _x15 _x1 _x14 _x34 _x27 _x29
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c16 h h0 t)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : ¬ p false 1 4 := fun t => c10574 h t _x14 _x34 _x27 _x29
  have h4 : p true 1 4 := Classical.byContradiction (fun t => c9 h h3 t)
  have h5 : p false 1 2 := Classical.byContradiction (fun t => c10555 h t _x14 _x34 _x27 _x29)
  have h6 : p false 2 3 := Classical.byContradiction (fun t => c10519 h t _x14 _x34 _x27 _x29)
  have h7 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h8 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h9 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h10 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h11 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h10)
  have h12 : ¬ p false 3 6 := fun t => c10579 h t _x21 h0 _x1 _x14 _x34 _x27 _x29
  have h13 : p true 3 6 := Classical.byContradiction (fun t => c18 h h12 t)
  have h14 : p false 3 5 := Classical.byContradiction (fun t => c8000 h _x1 h10 h13 _x29 h3 t)
  have h15 : ¬ p false 4 6 := fun t => c734 h h9 h11 h14 h6 h8 t
  have h16 : ¬ p false 1 6 := fun t => c380 h h9 h11 h14 h6 h5 t
  have h17 : ¬ p false 0 4 := fun t => c706 h h9 t h8 h6 h14 _x21
  have h18 : ¬ p false 1 3 := fun t => c378 h h9 h11 h14 t h5 _x15
  have h19 : p true 4 6 := Classical.byContradiction (fun t => c20 h h15 t)
  have h20 : p true 1 6 := Classical.byContradiction (fun t => c11 h h16 t)
  have h21 : p true 0 4 := Classical.byContradiction (fun t => c4 h h17 t)
  have h22 : p true 4 5 := Classical.byContradiction (fun t => c10583 h t h21 h20 h19 h13 _x21 h1 h2 h4 h6 h7 _x34 h9 _x29)
  have h23 : ¬ p true 2 6 := fun t => c821 h h4 _x29 h13 t h7 h22
  have h24 : ¬ p true 2 3 := fun t => c795 h h20 _x29 t h7 h22 h19
  have h25 : ¬ p true 1 2 := fun t => c773 h _x29 t h7 h22 h19 h13
  have h26 : ¬ p true 3 5 := fun t => c541 h h21 h2 h20 h13 t h22
  have h27 : ¬ p true 5 6 := fun t => c513 h h21 h2 _x29 h13 t h22
  have h28 : p true 1 5 := Classical.byContradiction (fun t => c1540 h h25 h24 _x34 h23 h10 t h26 h27)
  have h29 : ¬ p true 0 3 := fun t => c533 h t h2 h28 h22 h19 h13
  have h30 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h29)
  have h31 : ¬ p false 1 5 := fun t => c354 h h9 h30 h6 h5 t _x21
  have h32 : ¬ p false 4 5 := fun t => c670 h h9 h30 h6 h8 t _x21
  exact c1268 h _x1 h18 h31 h16 h17 h0 h32 h15
theorem c10585 (_x17 : ¬ p false 3 5) (_x24 : ¬ p true 0 3) (_x36 : ¬ p true 2 6) (_x33 : ¬ p true 2 3) (_x32 : p true 1 6) (_x42 : p true 5 6) (_x37 : p true 3 4) (_x22 : p true 0 1) (_x9 : ¬ p false 1 4) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : ¬ p true 1 2 := fun t => c7932 h t _x29 _x9 _x17
  have h3 : ¬ p true 0 4 := fun t => c547 h t _x22 _x32 _x42 h1 _x37
  exact c940 h _x24 h3 h0 _x27 h2 _x33 _x34 _x36
theorem c10586 (_x11 : ¬ p false 1 6) (_x18 : p false 3 6) (_x15 : p false 2 6) (_x1 : ¬ p false 0 1) (_x14 : ¬ p false 2 5) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h3 : p false 2 3 := Classical.byContradiction (fun t => c10519 h t _x14 _x34 _x27 _x29)
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h5 : ¬ p false 4 5 := fun t => c738 h h0 h2 t h4 h3 _x18
  have h6 : p true 4 5 := Classical.byContradiction (fun t => c19 h h5 t)
  have h7 : p false 1 2 := Classical.byContradiction (fun t => c10555 h t _x14 _x34 _x27 _x29)
  have h8 : ¬ p false 1 5 := fun t => c370 h h0 h2 t h7 h3 _x18
  have h9 : ¬ p false 5 6 := fun t => c10584 h t _x15 _x1 _x14 _x34 _x27 _x29
  have h10 : p true 5 6 := Classical.byContradiction (fun t => c21 h h9 t)
  have h11 : ¬ p false 3 4 := fun t => c10576 h t _x15 _x1 _x14 _x34 _x27 _x29
  have h12 : p true 3 4 := Classical.byContradiction (fun t => c16 h h11 t)
  have h13 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h14 : ¬ p false 1 4 := fun t => c10574 h t _x14 _x34 _x27 _x29
  have h15 : p true 1 4 := Classical.byContradiction (fun t => c9 h h14 t)
  have h16 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h17 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h18 : ¬ p true 2 3 := fun t => c835 h h17 h15 h12 t h16 h10
  have h19 : ¬ p true 2 6 := fun t => c807 h h17 _x29 h12 h6 h16 t
  have h20 : ¬ p true 0 3 := fun t => c549 h t h13 h17 h10 h6 h12
  have h21 : p false 3 5 := Classical.byContradiction (fun t => c10585 h t h20 h19 h18 h17 h10 h12 h13 h14 _x34 _x27 _x29)
  have h22 : ¬ p false 4 6 := fun t => c734 h h0 h2 h21 h3 h4 t
  have h23 : ¬ p false 1 3 := fun t => c378 h h0 h2 h21 t h7 _x15
  have h24 : ¬ p false 0 4 := fun t => c712 h h2 t h4 _x15 _x18 h21
  exact c1268 h _x1 h23 h8 _x11 h24 h11 h5 h22
theorem c10587 (_x32 : p true 1 6) (_x17 : ¬ p false 3 5) (_x40 : p true 4 5) (_x42 : p true 5 6) (_x37 : p true 3 4) (_x22 : p true 0 1) (_x14 : ¬ p false 2 5) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 1 4 := fun t => c10574 h t _x14 _x34 _x27 _x29
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c9 h h0 t)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : ¬ p true 2 3 := fun t => c835 h _x32 h1 _x37 t h2 _x42
  have h4 : ¬ p true 2 6 := fun t => c807 h _x32 _x29 _x37 _x40 h2 t
  have h5 : ¬ p true 0 3 := fun t => c549 h t _x22 _x32 _x42 _x40 _x37
  exact c10585 h _x17 h5 h4 h3 _x32 _x42 _x37 _x22 h0 _x34 _x27 _x29
theorem c10588 (_x41 : ¬ p true 4 6) (_x32 : ¬ p true 1 6) (_x39 : ¬ p true 3 6) (_x28 : ¬ p true 1 2) (_x40 : p true 4 5) (_x31 : p true 1 5) (_x42 : p true 5 6) (_x37 : p true 3 4) (_x22 : p true 0 1) (_x14 : ¬ p false 2 5) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : ¬ p true 0 2 := fun t => c41 h t _x22 _x29 _x37 _x40 h0
  have h2 : ¬ p false 1 4 := fun t => c10574 h t _x14 _x34 _x27 _x29
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c9 h h2 t)
  have h4 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h5 : p true 2 3 := Classical.byContradiction (fun t => c1611 h h1 _x28 t _x34 _x27 _x32 _x39 _x41)
  have h6 : ¬ p true 0 4 := fun t => c59 h t _x22 _x31 h0 h5 _x37
  have h7 : ¬ p true 0 3 := fun t => c55 h t _x22 h3 _x40 h0 h5
  have h8 : ¬ p true 2 6 := fun t => c801 h h3 _x29 h5 t _x42 _x40
  exact c1141 h h1 h7 h6 h4 _x32 h8 _x39 _x41
theorem c10589 (_x18 : p false 3 6) (_x15 : p false 2 6) (_x1 : ¬ p false 0 1) (_x14 : ¬ p false 2 5) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 5 6 := fun t => c10584 h t _x15 _x1 _x14 _x34 _x27 _x29
  have h1 : p true 5 6 := Classical.byContradiction (fun t => c21 h h0 t)
  have h2 : ¬ p false 3 4 := fun t => c10576 h t _x15 _x1 _x14 _x34 _x27 _x29
  have h3 : p true 3 4 := Classical.byContradiction (fun t => c16 h h2 t)
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h5 : ¬ p false 1 4 := fun t => c10574 h t _x14 _x34 _x27 _x29
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c9 h h5 t)
  have h7 : p false 1 2 := Classical.byContradiction (fun t => c10555 h t _x14 _x34 _x27 _x29)
  have h8 : p false 2 3 := Classical.byContradiction (fun t => c10519 h t _x14 _x34 _x27 _x29)
  have h9 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h10 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h11 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h12 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h13 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h12)
  have h14 : ¬ p false 1 5 := fun t => c370 h h11 h13 t h7 h8 _x18
  have h15 : ¬ p false 4 5 := fun t => c738 h h11 h13 t h10 h8 _x18
  have h16 : p true 1 5 := Classical.byContradiction (fun t => c10 h h14 t)
  have h17 : p true 4 5 := Classical.byContradiction (fun t => c19 h h15 t)
  have h18 : p false 1 6 := Classical.byContradiction (fun t => c10586 h t _x18 _x15 _x1 _x14 _x34 _x27 _x29)
  have h19 : ¬ p false 3 5 := fun t => c380 h h11 h13 t h8 h7 h18
  have h20 : p true 3 5 := Classical.byContradiction (fun t => c17 h h19 t)
  have h21 : ¬ p true 1 2 := fun t => c7932 h t _x29 h5 h19
  have h22 : ¬ p true 3 6 := fun t => c8000 h _x1 h12 t _x29 h5 h19
  have h23 : ¬ p true 1 6 := fun t => c10587 h t h19 h17 h1 h3 h4 _x14 _x34 _x27 _x29
  have h24 : p true 4 6 := Classical.byContradiction (fun t => c10588 h t h23 h22 h21 h17 h16 h1 h3 h4 _x14 _x34 _x27 _x29)
  have h25 : ¬ p true 0 4 := fun t => c509 h t h4 _x29 h20 h1 h24
  have h26 : ¬ p true 2 3 := fun t => c797 h h6 _x29 t h9 h1 h24
  have h27 : ¬ p true 2 6 := fun t => c809 h h16 _x29 h3 h24 t h9
  have h28 : ¬ p true 0 3 := fun t => c537 h t h4 h16 h1 h24 h3
  exact c940 h h28 h25 h12 _x27 h21 h26 _x34 h27
theorem c10590 (_x40 : ¬ p true 4 5) (_x33 : ¬ p true 2 3) (_x41 : p true 4 6) (_x28 : ¬ p true 1 2) (_x23 : ¬ p true 0 2) (_x17 : p false 3 5) (_x42 : p true 5 6) (_x37 : p true 3 4) (_x15 : p false 2 6) (_x22 : p true 0 1) (_x30 : p true 1 4) (_x34 : ¬ p true 2 4) (_x6 : p false 0 6) (_x26 : ¬ p true 0 5) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h2 : ¬ p false 0 3 := fun t => c694 h _x6 t _x17 h1 h0 _x15
  have h3 : p true 0 3 := Classical.byContradiction (fun t => c3 h h2 t)
  have h4 : ¬ p true 3 5 := fun t => c525 h h3 _x22 _x30 _x41 _x42 t
  have h5 : ¬ p true 1 5 := fun t => c537 h h3 _x22 t _x42 _x41 _x37
  exact c1561 h _x23 _x28 _x33 _x34 _x26 h5 h4 _x40
theorem c10591 (_x15 : p false 2 6) (_x1 : ¬ p false 0 1) (_x14 : ¬ p false 2 5) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : ¬ p false 1 4 := fun t => c10574 h t _x14 _x34 _x27 _x29
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c9 h h1 t)
  have h3 : p false 2 3 := Classical.byContradiction (fun t => c10519 h t _x14 _x34 _x27 _x29)
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h5 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h7 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h7)
  have h9 : ¬ p false 3 4 := fun t => c10576 h t _x15 _x1 _x14 _x34 _x27 _x29
  have h10 : p true 3 4 := Classical.byContradiction (fun t => c16 h h9 t)
  have h11 : ¬ p false 5 6 := fun t => c10584 h t _x15 _x1 _x14 _x34 _x27 _x29
  have h12 : p true 5 6 := Classical.byContradiction (fun t => c21 h h11 t)
  have h13 : ¬ p false 3 6 := fun t => c10589 h t _x15 _x1 _x14 _x34 _x27 _x29
  have h14 : p true 3 6 := Classical.byContradiction (fun t => c18 h h13 t)
  have h15 : p false 3 5 := Classical.byContradiction (fun t => c8000 h _x1 h7 h14 _x29 h1 t)
  have h16 : ¬ p true 0 2 := fun t => c285 h t h0 _x29 h14 h12 h4
  have h17 : ¬ p true 1 2 := fun t => c775 h h2 t h4 h12 h14 h10
  have h18 : ¬ p false 4 6 := fun t => c734 h h6 h8 h15 h3 h5 t
  have h19 : p true 4 6 := Classical.byContradiction (fun t => c20 h h18 t)
  have h20 : ¬ p true 2 3 := fun t => c797 h h2 _x29 t h4 h12 h19
  have h21 : p true 4 5 := Classical.byContradiction (fun t => c10590 h t h20 h19 h17 h16 h15 h12 h10 _x15 h0 h2 _x34 h6 h7)
  have h22 : ¬ p true 2 6 := fun t => c821 h h2 _x29 h14 t h4 h21
  have h23 : ¬ p true 0 4 := fun t => c513 h t h0 _x29 h14 h12 h21
  have h24 : ¬ p true 0 3 := fun t => c521 h t h0 h2 h21 h12 h14
  exact c940 h h24 h23 h7 _x27 h17 h20 _x34 h22
theorem c10592 (_x21 : p false 5 6) (_x20 : ¬ p false 4 6) (_x17 : p false 3 5) (_x18 : ¬ p false 3 6) (_x11 : ¬ p false 1 6) (_x19 : p false 4 5) (_x16 : p false 3 4) (_x15 : ¬ p false 2 6) (_x1 : ¬ p false 0 1) (_x12 : p false 2 3) (_x13 : p false 2 4) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p false 0 3 := fun t => c670 h _x6 t _x12 _x13 _x19 _x21
  have h1 : ¬ p false 0 2 := fun t => c622 h _x6 t _x12 _x16 _x19 _x21
  have h2 : ¬ p false 0 4 := fun t => c706 h _x6 t _x13 _x12 _x17 _x21
  exact c1136 h _x1 h1 h0 h2 _x11 _x15 _x18 _x20
theorem c10593 (_x40 : ¬ p true 4 5) (_x16 : p false 3 4) (_x15 : ¬ p false 2 6) (_x1 : ¬ p false 0 1) (_x9 : ¬ p false 1 4) (_x7 : p false 1 2) (_x12 : p false 2 3) (_x35 : p true 2 5) (_x34 : ¬ p true 2 4) (_x6 : p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h4 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h4)
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h7 : ¬ p false 1 6 := fun t => c500 h _x6 h5 h6 h3 _x7 t
  have h8 : ¬ p false 3 6 := fun t => c738 h _x6 h5 h6 h3 _x12 t
  have h9 : p true 3 6 := Classical.byContradiction (fun t => c18 h h8 t)
  have h10 : p false 3 5 := Classical.byContradiction (fun t => c8000 h _x1 h4 h9 _x29 _x9 t)
  have h11 : ¬ p false 4 6 := fun t => c734 h _x6 h5 h10 _x12 h3 t
  have h12 : p true 4 6 := Classical.byContradiction (fun t => c20 h h11 t)
  have h13 : ¬ p true 3 5 := fun t => c813 h h2 _x29 t _x35 h0 h12
  have h14 : ¬ p false 5 6 := fun t => c10592 h t h11 h10 h8 h7 h6 _x16 _x15 _x1 _x12 h3 _x6
  have h15 : p true 5 6 := Classical.byContradiction (fun t => c21 h h14 t)
  have h16 : ¬ p true 0 2 := fun t => c285 h t h1 _x29 h9 h15 _x35
  have h17 : ¬ p true 2 3 := fun t => c797 h h2 _x29 t _x35 h15 h12
  have h18 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h16)
  have h19 : ¬ p false 1 3 := fun t => c70 h h5 h18 _x7 t _x16 h6
  have h20 : p false 1 5 := Classical.byContradiction (fun t => c1367 h _x1 h19 _x9 t _x15 h8 h11 h14)
  have h21 : ¬ p false 0 3 := fun t => c80 h t h18 _x7 h20 h6 _x16
  have h22 : ¬ p false 0 4 := fun t => c140 h h5 t _x16 _x12 _x7 h20
  have h23 : p true 0 3 := Classical.byContradiction (fun t => c3 h h21 t)
  have h24 : p true 0 4 := Classical.byContradiction (fun t => c4 h h22 t)
  have h25 : ¬ p true 1 5 := fun t => c585 h h24 h23 h9 h15 t h2
  have h26 : ¬ p true 1 2 := fun t => c269 h h23 h1 t _x35 h15 h9
  exact c1561 h h16 h26 h17 _x34 h4 h25 h13 _x40
theorem c10594 (_x21 : p false 5 6) (_x31 : p true 1 5) (_x40 : p true 4 5) (_x16 : p false 3 4) (_x36 : p true 2 6) (_x22 : p true 0 1) (_x30 : p true 1 4) (_x12 : p false 2 3) (_x35 : p true 2 5) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 3 6 := fun t => c821 h _x30 _x29 t _x36 _x35 _x40
  have h1 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h0)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : ¬ p false 0 4 := fun t => c708 h h3 t _x13 _x12 h1 _x21
  have h5 : ¬ p false 0 2 := fun t => c636 h h3 t _x13 _x16 h1 _x21
  have h6 : p true 0 4 := Classical.byContradiction (fun t => c4 h h4 t)
  have h7 : p true 0 2 := Classical.byContradiction (fun t => c2 h h5 t)
  have h8 : ¬ p true 2 3 := fun t => c37 h h6 _x22 _x29 t _x35 _x40
  have h9 : ¬ p true 1 6 := fun t => c421 h h6 _x22 t _x36 _x35 _x40
  have h10 : ¬ p true 4 6 := fun t => c409 h h6 _x22 _x31 _x35 _x36 t
  have h11 : ¬ p true 3 5 := fun t => c5792 h _x12 _x29 t h7
  have h12 : ¬ p true 5 6 := fun t => c401 h h7 _x22 _x30 _x40 t _x36
  have h13 : ¬ p true 3 4 := fun t => c99 h h6 h7 _x35 _x31 _x29 t
  have h14 : ¬ p true 0 3 := fun t => c105 h t h7 _x35 _x40 _x30 _x29
  exact c1744 h h14 h8 h13 h11 _x27 h9 h10 h12
theorem c10595 (_x17 : ¬ p false 3 5) (_x16 : p false 3 4) (_x1 : ¬ p false 0 1) (_x14 : ¬ p false 2 5) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 2 6 := fun t => c10591 h t _x1 _x14 _x34 _x27 _x29
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c15 h h0 t)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h4 : p false 2 3 := Classical.byContradiction (fun t => c10519 h t _x14 _x34 _x27 _x29)
  have h5 : p false 1 2 := Classical.byContradiction (fun t => c10555 h t _x14 _x34 _x27 _x29)
  have h6 : ¬ p false 1 4 := fun t => c10574 h t _x14 _x34 _x27 _x29
  have h7 : p true 4 5 := Classical.byContradiction (fun t => c10593 h t _x16 h0 _x1 h6 h5 h4 h3 _x34 h2 _x29)
  have h8 : p true 1 4 := Classical.byContradiction (fun t => c9 h h6 t)
  have h9 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h10 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h11 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h12 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h11)
  have h13 : ¬ p true 3 6 := fun t => c821 h h8 _x29 t h1 h3 h7
  have h14 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h13)
  have h15 : ¬ p false 1 5 := fun t => c370 h h2 h12 t h5 h4 h14
  have h16 : p true 1 5 := Classical.byContradiction (fun t => c10 h h15 t)
  have h17 : ¬ p false 5 6 := fun t => c10594 h t h16 h7 _x16 h1 h9 h8 h4 h3 h10 _x27 _x29
  have h18 : p true 5 6 := Classical.byContradiction (fun t => c21 h h17 t)
  have h19 : ¬ p true 0 2 := fun t => c401 h t h9 h8 h7 h18 h1
  have h20 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h19)
  have h21 : ¬ p true 2 3 := fun t => c801 h h8 _x29 t h1 h18 h7
  have h22 : ¬ p false 4 5 := fun t => c738 h h2 h12 t h10 h4 h14
  have h23 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h24 : ¬ p true 1 2 := fun t => c7932 h t _x29 h6 _x17
  have h25 : ¬ p true 4 6 := fun t => c813 h h8 _x29 h23 h3 h1 t
  have h26 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h25)
  have h27 : p true 1 6 := Classical.byContradiction (fun t => c1611 h h19 h24 h21 _x34 _x27 t h13 h25)
  have h28 : ¬ p false 1 3 := fun t => c190 h h2 h20 h5 t _x16 h26
  have h29 : ¬ p true 0 4 := fun t => c421 h t h9 h27 h1 h3 h7
  have h30 : p false 1 6 := Classical.byContradiction (fun t => c1317 h _x1 h28 h6 t _x14 _x17 h22 h17)
  have h31 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h29)
  exact c260 h h2 h31 _x16 h4 h5 h30
theorem c10596 (_x16 : p false 3 4) (_x1 : ¬ p false 0 1) (_x14 : ¬ p false 2 5) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 2 6 := fun t => c10591 h t _x1 _x14 _x34 _x27 _x29
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c15 h h0 t)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : ¬ p false 1 4 := fun t => c10574 h t _x14 _x34 _x27 _x29
  have h4 : p true 1 4 := Classical.byContradiction (fun t => c9 h h3 t)
  have h5 : p false 1 2 := Classical.byContradiction (fun t => c10555 h t _x14 _x34 _x27 _x29)
  have h6 : p false 2 3 := Classical.byContradiction (fun t => c10519 h t _x14 _x34 _x27 _x29)
  have h7 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h8 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h9 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h10 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h11 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h10)
  have h12 : p true 4 5 := Classical.byContradiction (fun t => c10593 h t _x16 h0 _x1 h3 h5 h6 h7 _x34 h9 _x29)
  have h13 : ¬ p true 3 6 := fun t => c821 h h4 _x29 t h1 h7 h12
  have h14 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h13)
  have h15 : ¬ p false 1 5 := fun t => c370 h h9 h11 t h5 h6 h14
  have h16 : p true 1 5 := Classical.byContradiction (fun t => c10 h h15 t)
  have h17 : ¬ p false 5 6 := fun t => c10594 h t h16 h12 _x16 h1 h2 h4 h6 h7 h8 _x27 _x29
  have h18 : p true 5 6 := Classical.byContradiction (fun t => c21 h h17 t)
  have h19 : ¬ p true 0 2 := fun t => c401 h t h2 h4 h12 h18 h1
  have h20 : ¬ p true 2 3 := fun t => c801 h h4 _x29 t h1 h18 h12
  have h21 : p false 3 5 := Classical.byContradiction (fun t => c10595 h t _x16 _x1 _x14 _x34 _x27 _x29)
  have h22 : ¬ p false 4 6 := fun t => c734 h h9 h11 h21 h6 h8 t
  have h23 : p true 4 6 := Classical.byContradiction (fun t => c20 h h22 t)
  have h24 : ¬ p true 3 5 := fun t => c813 h h4 _x29 t h7 h1 h23
  have h25 : ¬ p true 3 4 := fun t => c809 h h16 _x29 t h23 h1 h7
  have h26 : ¬ p true 0 4 := fun t => c409 h t h2 h16 h7 h1 h23
  exact c987 h h19 h26 h10 _x27 h20 h25 h24 h13
theorem c10597 (_x21 : p false 5 6) (_x17 : p false 3 5) (_x32 : p true 1 6) (_x40 : ¬ p true 4 5) (_x37 : p true 3 4) (_x22 : p true 0 1) (_x30 : p true 1 4) (_x12 : p false 2 3) (_x35 : p true 2 5) (_x34 : ¬ p true 2 4) (_x6 : p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h3 : ¬ p false 4 6 := fun t => c734 h _x6 h2 _x17 _x12 h0 t
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c20 h h3 t)
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h6 : ¬ p false 3 6 := fun t => c738 h _x6 h2 h5 h0 _x12 t
  have h7 : p true 3 6 := Classical.byContradiction (fun t => c18 h h6 t)
  have h8 : ¬ p false 0 4 := fun t => c706 h _x6 t h0 _x12 _x17 _x21
  have h9 : ¬ p true 0 4 := fun t => c10583 h _x40 t _x32 h4 h7 _x21 _x37 _x22 _x30 _x12 _x35 _x34 _x6 _x29
  exact c4 h h8 h9
theorem c10598 (_x40 : ¬ p true 4 5) (_x37 : p true 3 4) (_x36 : p true 2 6) (_x1 : ¬ p false 0 1) (_x9 : ¬ p false 1 4) (_x7 : p false 1 2) (_x12 : p false 2 3) (_x35 : p true 2 5) (_x34 : ¬ p true 2 4) (_x6 : p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h3 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h6 : ¬ p false 1 6 := fun t => c500 h _x6 h4 h5 h2 _x7 t
  have h7 : ¬ p false 3 6 := fun t => c738 h _x6 h4 h5 h2 _x12 t
  have h8 : p true 1 6 := Classical.byContradiction (fun t => c11 h h6 t)
  have h9 : p true 3 6 := Classical.byContradiction (fun t => c18 h h7 t)
  have h10 : ¬ p true 3 5 := fun t => c839 h h8 h1 _x37 t _x35 _x36
  have h11 : p false 3 5 := Classical.byContradiction (fun t => c8000 h _x1 h3 h9 _x29 _x9 t)
  have h12 : ¬ p true 0 2 := fun t => c173 h t h0 h1 _x37 h9 _x36
  have h13 : ¬ p true 1 5 := fun t => c841 h t h1 _x37 h9 _x36 _x35
  have h14 : ¬ p false 5 6 := fun t => c10597 h t h11 h8 _x40 _x37 h0 h1 _x12 _x35 _x34 _x6 _x29
  have h15 : p true 5 6 := Classical.byContradiction (fun t => c21 h h14 t)
  have h16 : ¬ p true 2 3 := fun t => c835 h h8 h1 _x37 t _x35 h15
  have h17 : ¬ p true 1 2 := fun t => c775 h h1 t _x35 h15 h9 _x37
  exact c1561 h h12 h17 h16 _x34 h3 h13 h10 _x40
theorem c10599 (_x1 : ¬ p false 0 1) (_x14 : ¬ p false 2 5) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 1 4 := fun t => c10574 h t _x14 _x34 _x27 _x29
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c9 h h0 t)
  have h2 : p false 1 2 := Classical.byContradiction (fun t => c10555 h t _x14 _x34 _x27 _x29)
  have h3 : p false 2 3 := Classical.byContradiction (fun t => c10519 h t _x14 _x34 _x27 _x29)
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h6 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h6)
  have h8 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h9 : ¬ p false 2 6 := fun t => c10591 h t _x1 _x14 _x34 _x27 _x29
  have h10 : p true 2 6 := Classical.byContradiction (fun t => c15 h h9 t)
  have h11 : ¬ p false 3 4 := fun t => c10596 h t _x1 _x14 _x34 _x27 _x29
  have h12 : p true 3 4 := Classical.byContradiction (fun t => c16 h h11 t)
  have h13 : p true 4 5 := Classical.byContradiction (fun t => c10598 h t h12 h10 _x1 h0 h2 h3 h4 _x34 h5 _x29)
  have h14 : ¬ p true 3 6 := fun t => c821 h h1 _x29 t h10 h4 h13
  have h15 : ¬ p true 1 6 := fun t => c807 h t _x29 h12 h13 h4 h10
  have h16 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h14)
  have h17 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h15)
  have h18 : ¬ p false 1 5 := fun t => c370 h h5 h7 t h2 h3 h16
  have h19 : ¬ p false 5 6 := fun t => c10579 h h16 t h11 _x1 _x14 _x34 _x27 _x29
  have h20 : ¬ p false 3 5 := fun t => c380 h h5 h7 t h3 h2 h17
  have h21 : p true 1 5 := Classical.byContradiction (fun t => c10 h h18 t)
  have h22 : p true 5 6 := Classical.byContradiction (fun t => c21 h h19 t)
  have h23 : ¬ p true 1 2 := fun t => c7932 h t _x29 h0 h20
  have h24 : ¬ p true 4 6 := fun t => c809 h h21 _x29 h12 t h10 h4
  exact c10588 h h24 h15 h14 h23 h13 h21 h22 h12 h8 _x14 _x34 _x27 _x29
theorem c10600 (_x21 : p false 5 6) (_x8 : ¬ p false 1 3) (_x15 : p false 2 6) (_x18 : ¬ p false 3 6) (_x17 : ¬ p false 3 5) (_x19 : ¬ p false 4 5) (_x20 : ¬ p false 4 6) (_x16 : p false 3 4) (_x9 : ¬ p false 1 4) (_x12 : p false 2 3) (_x13 : p false 2 4) (_x5 : p false 0 5) : False := by
  have h0 : ¬ p false 0 4 := fun t => c716 h _x5 t _x16 _x12 _x15 _x21
  have h1 : ¬ p false 0 3 := fun t => c684 h _x5 t _x16 _x13 _x15 _x21
  exact c1624 h h1 _x8 _x17 _x18 h0 _x9 _x19 _x20
theorem c10601 (_x16 : p false 3 4) (_x14 : ¬ p false 2 5) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c10599 h t _x14 _x34 _x27 _x29)
  have h1 : ¬ p false 1 4 := fun t => c10574 h t _x14 _x34 _x27 _x29
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c9 h h1 t)
  have h3 : p false 1 2 := Classical.byContradiction (fun t => c10555 h t _x14 _x34 _x27 _x29)
  have h4 : p false 2 3 := Classical.byContradiction (fun t => c10519 h t _x14 _x34 _x27 _x29)
  have h5 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h6 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h8 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h8)
  have h10 : ¬ p false 4 6 := fun t => c142 h h7 h0 h3 h4 _x16 t
  have h11 : ¬ p false 4 5 := fun t => c22 h h9 h0 h3 h4 _x16 t
  have h12 : ¬ p false 3 5 := fun t => c26 h h9 h0 h3 h6 _x16 t
  have h13 : ¬ p false 3 6 := fun t => c146 h h7 h0 h3 h6 _x16 t
  have h14 : p true 4 6 := Classical.byContradiction (fun t => c20 h h10 t)
  have h15 : p true 4 5 := Classical.byContradiction (fun t => c19 h h11 t)
  have h16 : p true 3 5 := Classical.byContradiction (fun t => c17 h h12 t)
  have h17 : ¬ p true 1 2 := fun t => c7932 h t _x29 h1 h12
  have h18 : p true 3 6 := Classical.byContradiction (fun t => c18 h h13 t)
  have h19 : ¬ p true 2 6 := fun t => c813 h h2 _x29 h16 h5 t h14
  have h20 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h19)
  have h21 : ¬ p false 1 3 := fun t => c158 h h7 h0 t _x16 h6 h20
  have h22 : ¬ p false 5 6 := fun t => c10600 h t h21 h20 h13 h12 h11 h10 _x16 h1 h4 h6 h9
  have h23 : p true 5 6 := Classical.byContradiction (fun t => c21 h h22 t)
  have h24 : ¬ p false 1 5 := fun t => c8011 h t h23 h8 h18 _x29 h1 h12
  have h25 : ¬ p true 1 5 := fun t => c2290 h _x29 t h17 _x34 _x27 h2 h19 h18 h15 h14 h23
  exact c10 h h24 h25
theorem c10602 (_x32 : p true 1 6) (_x22 : p true 0 1) (_x36 : ¬ p true 2 6) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x28 : ¬ p true 1 2) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x30 : p true 1 4) (_x35 : p true 2 5) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x26 : ¬ p true 0 5) : False := by
  have h0 : ¬ p true 2 3 := fun t => c843 h _x32 _x30 _x40 _x35 t _x39
  have h1 : ¬ p true 0 4 := fun t => c541 h t _x22 _x32 _x39 _x38 _x40
  have h2 : ¬ p true 0 3 := fun t => c545 h t _x22 _x32 _x41 _x40 _x38
  exact c940 h h2 h1 _x26 _x27 _x28 h0 _x34 _x36
theorem c10603 (_x11 : p false 1 6) (_x8 : ¬ p false 1 3) (_x19 : ¬ p false 4 5) (_x20 : ¬ p false 4 6) (_x17 : ¬ p false 3 5) (_x18 : ¬ p false 3 6) (_x21 : p false 5 6) (_x9 : ¬ p false 1 4) (_x7 : p false 1 2) (_x12 : p false 2 3) (_x13 : p false 2 4) (_x5 : p false 0 5) : False := by
  have h0 : ¬ p false 0 4 := fun t => c476 h _x5 t _x13 _x7 _x11 _x21
  have h1 : ¬ p false 0 3 := fun t => c356 h _x5 t _x12 _x7 _x11 _x21
  exact c1624 h h1 _x8 _x17 _x18 h0 _x9 _x19 _x20
theorem c10604 (_x21 : p false 5 6) (_x14 : ¬ p false 2 5) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c10599 h t _x14 _x34 _x27 _x29)
  have h1 : ¬ p false 1 4 := fun t => c10574 h t _x14 _x34 _x27 _x29
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c9 h h1 t)
  have h3 : p false 1 2 := Classical.byContradiction (fun t => c10555 h t _x14 _x34 _x27 _x29)
  have h4 : p false 2 3 := Classical.byContradiction (fun t => c10519 h t _x14 _x34 _x27 _x29)
  have h5 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h6 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h8 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h8)
  have h10 : ¬ p false 3 6 := fun t => c264 h h9 h0 h3 h4 t _x21
  have h11 : ¬ p false 3 5 := fun t => c262 h h7 h0 h3 h4 t _x21
  have h12 : ¬ p false 4 6 := fun t => c384 h h9 h0 h3 h6 t _x21
  have h13 : ¬ p false 4 5 := fun t => c382 h h7 h0 h3 h6 t _x21
  have h14 : p true 3 6 := Classical.byContradiction (fun t => c18 h h10 t)
  have h15 : p true 3 5 := Classical.byContradiction (fun t => c17 h h11 t)
  have h16 : ¬ p true 1 2 := fun t => c7932 h t _x29 h1 h11
  have h17 : p true 4 6 := Classical.byContradiction (fun t => c20 h h12 t)
  have h18 : p true 4 5 := Classical.byContradiction (fun t => c19 h h13 t)
  have h19 : ¬ p true 2 6 := fun t => c821 h h2 _x29 h14 t h5 h18
  have h20 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h19)
  have h21 : ¬ p false 1 3 := fun t => c276 h h9 h0 t h4 h20 _x21
  have h22 : ¬ p false 1 6 := fun t => c10603 h t h21 h13 h12 h11 h10 _x21 h1 h3 h4 h6 h9
  have h23 : p true 1 6 := Classical.byContradiction (fun t => c11 h h22 t)
  have h24 : ¬ p true 2 3 := fun t => c843 h h23 h2 h18 h5 t h14
  have h25 : ¬ p true 0 1 := fun t => c10602 h h23 t h19 h18 h17 h16 h15 h14 h2 h5 _x34 _x27 h8
  have h26 : p true 0 4 := Classical.byContradiction (fun t => c945 h h25 t h8 _x27 h16 h24 _x34 h19)
  have h27 : p true 0 3 := Classical.byContradiction (fun t => c2167 h h24 _x34 h8 t h25 _x27 _x29 h19 h14 h18 h17)
  have h28 : ¬ p true 1 5 := fun t => c581 h h26 h27 h14 h23 t h18
  have h29 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h28)
  have h30 : ¬ p false 0 3 := fun t => c294 h t h0 h29 _x21 h20 h4
  have h31 : ¬ p false 0 4 := fun t => c414 h t h0 h29 _x21 h20 h6
  exact c1624 h h30 h21 h11 h10 h31 h1 h13 h12
theorem c10605 (_x17 : ¬ p false 3 5) (_x39 : p true 3 6) (_x32 : p true 1 6) (_x42 : p true 5 6) (_x37 : p true 3 4) (_x1 : p false 0 1) (_x9 : ¬ p false 1 4) (_x35 : p true 2 5) (_x34 : ¬ p true 2 4) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h1 : ¬ p true 1 2 := fun t => c775 h h0 t _x35 _x42 _x39 _x37
  have h2 : ¬ p true 2 3 := fun t => c835 h _x32 h0 _x37 t _x35 _x42
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h4 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h6 : ¬ p false 1 5 := fun t => c8011 h t _x42 h4 _x39 _x29 _x9 _x17
  have h7 : p true 4 6 := Classical.byContradiction (fun t => c7978 h t h4 _x39 _x29 _x9 _x17)
  have h8 : ¬ p true 0 2 := fun t => c7943 h t h4 _x39 _x29 _x9 _x17
  have h9 : ¬ p true 2 6 := fun t => c813 h h0 _x29 h5 _x35 t h7
  have h10 : p true 1 5 := Classical.byContradiction (fun t => c10 h h6 t)
  have h11 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h8)
  have h12 : p true 0 1 := Classical.byContradiction (fun t => c3122 h t _x37 _x29 h1 h2 h10 h0 h9 _x42 _x32 _x34 _x39 h7)
  have h13 : ¬ p true 0 4 := fun t => c529 h t h12 h10 h5 _x39 h7
  exact c8009 h h13 _x42 _x1 h7 h11 h4 _x39 h1 h3 _x29 h0 _x17
theorem c10606 (_x40 : ¬ p true 4 5) (_x42 : p true 5 6) (_x37 : p true 3 4) (_x1 : p false 0 1) (_x9 : ¬ p false 1 4) (_x7 : p false 1 2) (_x12 : p false 2 3) (_x35 : p true 2 5) (_x34 : ¬ p true 2 4) (_x6 : p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h5 : ¬ p false 1 6 := fun t => c500 h _x6 h3 h4 h1 _x7 t
  have h6 : ¬ p false 3 6 := fun t => c738 h _x6 h3 h4 h1 _x12 t
  have h7 : p true 1 6 := Classical.byContradiction (fun t => c11 h h5 t)
  have h8 : p true 3 6 := Classical.byContradiction (fun t => c18 h h6 t)
  have h9 : ¬ p true 2 3 := fun t => c835 h h7 h0 _x37 t _x35 _x42
  have h10 : ¬ p true 1 2 := fun t => c775 h h0 t _x35 _x42 h8 _x37
  have h11 : p false 3 5 := Classical.byContradiction (fun t => c10605 h t h8 h7 _x42 _x37 _x1 _x9 _x35 _x34 _x29)
  have h12 : ¬ p false 0 3 := fun t => c28 h t _x1 _x7 h1 h4 h11
  have h13 : ¬ p false 4 6 := fun t => c734 h _x6 h3 h11 _x12 h1 t
  have h14 : ¬ p false 0 4 := fun t => c24 h t _x1 _x7 _x12 h11 h4
  have h15 : p true 0 3 := Classical.byContradiction (fun t => c3 h h12 t)
  have h16 : p true 4 6 := Classical.byContradiction (fun t => c20 h h13 t)
  have h17 : p true 0 4 := Classical.byContradiction (fun t => c4 h h14 t)
  have h18 : ¬ p true 0 2 := fun t => c657 h h15 t _x35 _x42 h16 _x37
  have h19 : ¬ p true 3 5 := fun t => c577 h h17 h15 t _x42 h7 h0
  have h20 : ¬ p true 1 5 := fun t => c557 h h17 h15 _x29 t _x42 h16
  exact c1561 h h18 h10 h9 _x34 h2 h20 h19 _x40
theorem c10607 (_x41 : ¬ p true 4 6) (_x18 : p false 3 6) (_x17 : ¬ p false 3 5) (_x14 : ¬ p false 2 5) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 3 := Classical.byContradiction (fun t => c10519 h t _x14 _x34 _x27 _x29)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h2 : p false 1 2 := Classical.byContradiction (fun t => c10555 h t _x14 _x34 _x27 _x29)
  have h3 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h5 : ¬ p false 1 5 := fun t => c370 h h1 h4 t h2 h0 _x18
  have h6 : p true 1 5 := Classical.byContradiction (fun t => c10 h h5 t)
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h8 : ¬ p true 0 2 := fun t => c5792 h h0 _x29 h7 t
  have h9 : ¬ p false 1 4 := fun t => c10574 h t _x14 _x34 _x27 _x29
  have h10 : ¬ p true 1 2 := fun t => c7932 h t _x29 h9 _x17
  have h11 : ¬ p false 5 6 := fun t => c10604 h t _x14 _x34 _x27 _x29
  have h12 : p true 5 6 := Classical.byContradiction (fun t => c21 h h11 t)
  have h13 : p false 0 1 := Classical.byContradiction (fun t => c10599 h t _x14 _x34 _x27 _x29)
  have h14 : p true 1 4 := Classical.byContradiction (fun t => c9 h h9 t)
  have h15 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h16 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h17 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h18 : ¬ p true 3 6 := fun t => c7978 h _x41 h3 t _x29 h9 _x17
  have h19 : ¬ p false 0 3 := fun t => c148 h t h13 h2 h16 h17 _x18
  have h20 : ¬ p false 0 4 := fun t => c144 h t h13 h2 h0 _x18 h17
  have h21 : p true 0 3 := Classical.byContradiction (fun t => c3 h h19 t)
  have h22 : p true 0 4 := Classical.byContradiction (fun t => c4 h h20 t)
  have h23 : ¬ p true 2 3 := fun t => c121 h h22 h21 t h15 h6 h14
  have h24 : ¬ p true 1 6 := fun t => c577 h h22 h21 h7 h12 t h14
  exact c1611 h h8 h10 h23 _x34 _x27 h24 h18 _x41
theorem c10608 (_x22 : p true 0 1) (_x41 : p true 4 6) (_x17 : ¬ p false 3 5) (_x14 : ¬ p false 2 5) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : ¬ p false 1 4 := fun t => c10574 h t _x14 _x34 _x27 _x29
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c9 h h2 t)
  have h4 : ¬ p true 2 6 := fun t => c813 h h3 _x29 h0 h1 t _x41
  have h5 : ¬ p false 5 6 := fun t => c10604 h t _x14 _x34 _x27 _x29
  have h6 : p true 5 6 := Classical.byContradiction (fun t => c21 h h5 t)
  have h7 : ¬ p true 2 3 := fun t => c797 h h3 _x29 t h1 h6 _x41
  have h8 : ¬ p true 1 2 := fun t => c7932 h t _x29 h2 _x17
  have h9 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h10 : ¬ p true 0 3 := fun t => c525 h t _x22 h3 _x41 h6 h0
  have h11 : ¬ p true 0 4 := fun t => c509 h t _x22 _x29 h0 h6 _x41
  exact c940 h h10 h11 h9 _x27 h8 h7 _x34 h4
theorem c10609 (_x18 : p false 3 6) (_x17 : ¬ p false 3 5) (_x14 : ¬ p false 2 5) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 1 4 := fun t => c10574 h t _x14 _x34 _x27 _x29
  have h1 : ¬ p true 1 2 := fun t => c7932 h t _x29 h0 _x17
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : ¬ p false 5 6 := fun t => c10604 h t _x14 _x34 _x27 _x29
  have h4 : p true 5 6 := Classical.byContradiction (fun t => c21 h h3 t)
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c9 h h0 t)
  have h6 : p false 1 2 := Classical.byContradiction (fun t => c10555 h t _x14 _x34 _x27 _x29)
  have h7 : p false 2 3 := Classical.byContradiction (fun t => c10519 h t _x14 _x34 _x27 _x29)
  have h8 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h9 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h10 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h11 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h10)
  have h12 : ¬ p false 1 5 := fun t => c370 h h9 h11 t h6 h7 _x18
  have h13 : p true 1 5 := Classical.byContradiction (fun t => c10 h h12 t)
  have h14 : p true 4 6 := Classical.byContradiction (fun t => c10607 h t _x18 _x17 _x14 _x34 _x27 _x29)
  have h15 : ¬ p true 2 3 := fun t => c797 h h5 _x29 t h8 h4 h14
  have h16 : ¬ p true 2 6 := fun t => c813 h h5 _x29 h2 h8 t h14
  have h17 : ¬ p true 0 1 := fun t => c10608 h t h14 _x17 _x14 _x34 _x27 _x29
  have h18 : p true 0 3 := Classical.byContradiction (fun t => c950 h h17 t h10 _x27 h1 h15 _x34 h16)
  have h19 : p true 0 4 := Classical.byContradiction (fun t => c945 h h17 t h10 _x27 h1 h15 _x34 h16)
  exact c557 h h19 h18 _x29 h13 h4 h14
theorem c10610 (_x17 : ¬ p false 3 5) (_x14 : ¬ p false 2 5) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : p false 2 3 := Classical.byContradiction (fun t => c10519 h t _x14 _x34 _x27 _x29)
  have h3 : p false 1 2 := Classical.byContradiction (fun t => c10555 h t _x14 _x34 _x27 _x29)
  have h4 : ¬ p false 1 4 := fun t => c10574 h t _x14 _x34 _x27 _x29
  have h5 : p false 0 1 := Classical.byContradiction (fun t => c10599 h t _x14 _x34 _x27 _x29)
  have h6 : ¬ p false 3 4 := fun t => c10601 h t _x14 _x34 _x27 _x29
  have h7 : p true 3 4 := Classical.byContradiction (fun t => c16 h h6 t)
  have h8 : ¬ p false 5 6 := fun t => c10604 h t _x14 _x34 _x27 _x29
  have h9 : p true 5 6 := Classical.byContradiction (fun t => c21 h h8 t)
  have h10 : p true 4 5 := Classical.byContradiction (fun t => c10606 h t h9 h7 h5 h4 h3 h2 h1 _x34 h0 _x29)
  have h11 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h12 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h13 : ¬ p false 3 6 := fun t => c10609 h t _x17 _x14 _x34 _x27 _x29
  have h14 : p true 3 6 := Classical.byContradiction (fun t => c18 h h13 t)
  have h15 : ¬ p true 4 6 := fun t => c2314 h _x27 h7 h12 h14 h10 t h9
  exact c7978 h h15 h11 h14 _x29 h4 _x17
theorem c10611 (_x14 : ¬ p false 2 5) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h5 : p false 2 3 := Classical.byContradiction (fun t => c10519 h t _x14 _x34 _x27 _x29)
  have h6 : p false 1 2 := Classical.byContradiction (fun t => c10555 h t _x14 _x34 _x27 _x29)
  have h7 : ¬ p false 1 4 := fun t => c10574 h t _x14 _x34 _x27 _x29
  have h8 : p true 1 4 := Classical.byContradiction (fun t => c9 h h7 t)
  have h9 : p false 0 1 := Classical.byContradiction (fun t => c10599 h t _x14 _x34 _x27 _x29)
  have h10 : ¬ p false 3 4 := fun t => c10601 h t _x14 _x34 _x27 _x29
  have h11 : p true 3 4 := Classical.byContradiction (fun t => c16 h h10 t)
  have h12 : ¬ p false 5 6 := fun t => c10604 h t _x14 _x34 _x27 _x29
  have h13 : p true 5 6 := Classical.byContradiction (fun t => c21 h h12 t)
  have h14 : p true 4 5 := Classical.byContradiction (fun t => c10606 h t h13 h11 h9 h7 h6 h5 h4 _x34 h1 _x29)
  have h15 : p false 3 5 := Classical.byContradiction (fun t => c10610 h t _x14 _x34 _x27 _x29)
  have h16 : ¬ p false 4 6 := fun t => c734 h h1 h3 h15 h5 h0 t
  have h17 : ¬ p false 1 6 := fun t => c380 h h1 h3 h15 h5 h6 t
  have h18 : p true 4 6 := Classical.byContradiction (fun t => c20 h h16 t)
  have h19 : p true 1 6 := Classical.byContradiction (fun t => c11 h h17 t)
  have h20 : ¬ p true 1 2 := fun t => c777 h _x29 t h4 h13 h18 h11
  have h21 : ¬ p true 2 6 := fun t => c807 h h19 _x29 h11 h14 h4 t
  have h22 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h21)
  have h23 : ¬ p false 1 5 := fun t => c290 h h1 h9 t h15 h5 h22
  have h24 : ¬ p false 3 6 := fun t => c270 h h3 h9 h6 h22 t h15
  have h25 : p true 1 5 := Classical.byContradiction (fun t => c10 h h23 t)
  have h26 : p true 3 6 := Classical.byContradiction (fun t => c18 h h24 t)
  exact c2290 h _x29 h25 h20 _x34 _x27 h8 h21 h26 h14 h18 h13
theorem c10612 (_x41 : ¬ p true 4 6) (_x1 : ¬ p false 0 1) (_x12 : ¬ p false 2 3) (_x9 : p false 1 4) (_x18 : p false 3 6) (_x17 : ¬ p false 3 5) (_x14 : p false 2 5) (_x34 : ¬ p true 2 4) (_x6 : p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h3 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h5 : ¬ p false 1 6 := fun t => c496 h _x6 h4 _x14 h2 _x9 t
  have h6 : p true 1 6 := Classical.byContradiction (fun t => c11 h h5 t)
  have h7 : ¬ p false 3 4 := fun t => c732 h _x6 h4 _x14 h2 t _x18
  have h8 : p true 3 4 := Classical.byContradiction (fun t => c16 h h7 t)
  have h9 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h10 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h11 : ¬ p false 0 3 := fun t => c702 h h4 t _x18 h10 h2 _x14
  have h12 : ¬ p false 1 2 := fun t => c494 h _x6 h4 _x14 t _x9 h10
  have h13 : p true 0 3 := Classical.byContradiction (fun t => c3 h h11 t)
  have h14 : p false 1 5 := Classical.byContradiction (fun t => c1226 h _x1 h12 t h5 h11 _x12 h7 _x17)
  have h15 : ¬ p false 0 2 := fun t => c450 h _x6 t _x14 h14 _x9 h10
  have h16 : ¬ p false 2 6 := fun t => c492 h _x6 h4 h14 _x9 h2 t
  have h17 : p true 0 2 := Classical.byContradiction (fun t => c2 h h15 t)
  have h18 : p true 2 6 := Classical.byContradiction (fun t => c15 h h16 t)
  have h19 : ¬ p true 5 6 := fun t => c309 h h17 h0 h6 t h9 h1
  have h20 : ¬ p true 0 4 := fun t => c219 h t h17 h18 h6 _x29 h8
  have h21 : ¬ p true 1 4 := fun t => c221 h h13 h17 h18 h6 t h8
  have h22 : ¬ p true 1 5 := fun t => c341 h h13 h17 h18 h6 t h9
  have h23 : ¬ p true 2 5 := fun t => c301 h h13 h0 h6 h18 t h9
  exact c1805 h h20 h21 _x34 _x41 h3 h22 h23 h19
theorem c10613 (_x35 : p true 2 5) (_x8 : ¬ p false 1 3) (_x2 : p false 0 2) (_x41 : p true 4 6) (_x12 : ¬ p false 2 3) (_x9 : p false 1 4) (_x16 : ¬ p false 3 4) (_x17 : ¬ p false 3 5) (_x14 : p false 2 5) (_x13 : p false 2 4) (_x6 : p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h3 : ¬ p false 1 6 := fun t => c496 h _x6 h2 _x14 _x13 _x9 t
  have h4 : p true 1 6 := Classical.byContradiction (fun t => c11 h h3 t)
  have h5 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h7 : ¬ p true 4 5 := fun t => c795 h h4 _x29 h0 _x35 t _x41
  have h8 : ¬ p true 1 5 := fun t => c851 h h4 t _x35 h0 h5 _x41
  have h9 : ¬ p true 1 2 := fun t => c767 h h4 t _x35 h6 h5 _x41
  have h10 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h7)
  have h11 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h8)
  have h12 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h9)
  have h13 : ¬ p false 2 6 := fun t => c498 h _x6 h2 h10 _x9 h12 t
  have h14 : ¬ p false 4 6 := fun t => c450 h _x6 _x2 _x14 h11 _x9 t
  have h15 : ¬ p false 5 6 := fun t => c442 h _x6 _x2 _x13 _x9 h11 t
  exact c1712 h _x8 _x12 _x16 _x17 h3 h13 h14 h15
theorem c10614 (_x7 : ¬ p false 1 2) (_x41 : p true 4 6) (_x1 : ¬ p false 0 1) (_x12 : ¬ p false 2 3) (_x9 : p false 1 4) (_x18 : p false 3 6) (_x17 : ¬ p false 3 5) (_x14 : p false 2 5) (_x13 : p false 2 4) (_x6 : p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h3 : ¬ p false 3 4 := fun t => c732 h _x6 h2 _x14 _x13 t _x18
  have h4 : p true 3 4 := Classical.byContradiction (fun t => c16 h h3 t)
  have h5 : ¬ p false 1 6 := fun t => c496 h _x6 h2 _x14 _x13 _x9 t
  have h6 : p true 1 6 := Classical.byContradiction (fun t => c11 h h5 t)
  have h7 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h8 : ¬ p true 0 2 := fun t => c189 h t h0 h6 _x41 h4 h7
  have h9 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h8)
  have h10 : ¬ p false 1 3 := fun t => c210 h _x6 h9 _x13 _x9 t _x18
  have h11 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h12 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h13 : ¬ p true 4 5 := fun t => c747 h h6 h12 h7 h11 t _x41
  have h14 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h13)
  have h15 : ¬ p false 2 6 := fun t => c10348 h t h3 h14 _x1 h9 _x9 _x18 _x7 _x12 _x13 _x6 h2
  have h16 : p true 2 6 := Classical.byContradiction (fun t => c15 h h15 t)
  have h17 : ¬ p true 0 4 := fun t => c179 h t h0 h6 h16 h7 h4
  have h18 : ¬ p true 0 3 := fun t => c153 h t h0 h12 h16 _x41 h4
  have h19 : ¬ p true 1 5 := fun t => c783 h t h12 h16 _x41 h4 h11
  have h20 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h17)
  have h21 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h18)
  have h22 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h19)
  have h23 : ¬ p false 5 6 := fun t => c8501 h t _x17 _x6 h20 h9 _x13 h22 _x29
  have h24 : ¬ p false 4 6 := fun t => c702 h h2 h21 _x18 t _x13 _x14
  exact c1712 h h10 _x12 h3 _x17 h5 h15 h24 h23
theorem c10615 (_x21 : p false 5 6) (_x20 : ¬ p false 4 6) (_x7 : p false 1 2) (_x8 : ¬ p false 1 3) (_x2 : p false 0 2) (_x1 : ¬ p false 0 1) (_x11 : ¬ p false 1 6) (_x9 : p false 1 4) (_x16 : ¬ p false 3 4) (_x14 : p false 2 5) (_x13 : p false 2 4) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p false 0 4 := fun t => c466 h _x6 t _x9 _x7 _x14 _x21
  have h1 : ¬ p false 1 5 := fun t => c442 h _x6 _x2 _x13 _x9 t _x21
  have h2 : ¬ p false 4 5 := fun t => c430 h _x6 _x2 _x7 _x9 t _x21
  exact c1268 h _x1 _x8 h1 _x11 h0 _x16 h2 _x20
theorem c10616 (_x1 : ¬ p false 0 1) (_x12 : ¬ p false 2 3) (_x9 : p false 1 4) (_x18 : p false 3 6) (_x17 : ¬ p false 3 5) (_x14 : p false 2 5) (_x34 : ¬ p true 2 4) (_x6 : p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : ¬ p false 1 6 := fun t => c496 h _x6 h3 _x14 h1 _x9 t
  have h5 : p true 1 6 := Classical.byContradiction (fun t => c11 h h4 t)
  have h6 : ¬ p false 3 4 := fun t => c732 h _x6 h3 _x14 h1 t _x18
  have h7 : p true 3 4 := Classical.byContradiction (fun t => c16 h h6 t)
  have h8 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h9 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h10 : p true 4 6 := Classical.byContradiction (fun t => c10612 h t _x1 _x12 _x9 _x18 _x17 _x14 _x34 _x6 _x29)
  have h11 : ¬ p true 0 2 := fun t => c189 h t h9 h5 h10 h7 h0
  have h12 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h11)
  have h13 : ¬ p false 1 3 := fun t => c210 h _x6 h12 h1 _x9 t _x18
  have h14 : ¬ p true 2 5 := fun t => c10613 h t h13 h12 h10 _x12 _x9 h6 _x17 _x14 h1 _x6 _x29
  have h15 : p false 1 2 := Classical.byContradiction (fun t => c10614 h t h10 _x1 _x12 _x9 _x18 _x17 _x14 h1 _x6 _x29)
  have h16 : ¬ p false 4 6 := fun t => c494 h _x6 h3 _x14 h15 _x9 t
  have h17 : ¬ p false 5 6 := fun t => c10615 h t h16 h15 h13 h12 _x1 h4 _x9 h6 _x14 h1 _x6
  have h18 : p true 5 6 := Classical.byContradiction (fun t => c21 h h17 t)
  have h19 : p false 2 6 := Classical.byContradiction (fun t => c1712 h h13 _x12 h6 _x17 h4 t h16 h17)
  have h20 : ¬ p false 1 5 := fun t => c492 h _x6 h3 t _x9 h1 h19
  have h21 : ¬ p false 4 5 := fun t => c498 h _x6 h3 t _x9 h15 h19
  have h22 : p true 1 5 := Classical.byContradiction (fun t => c10 h h20 t)
  have h23 : p true 4 5 := Classical.byContradiction (fun t => c19 h h21 t)
  have h24 : ¬ p true 2 6 := fun t => c861 h h5 h22 h23 h7 h0 t
  exact c3254 h h0 h18 h8 h5 h7 h22 _x34 h23 h24 h10 h14 _x29
theorem c10617 (_x41 : ¬ p true 4 6) (_x1 : p false 0 1) (_x33 : p true 2 3) (_x9 : p false 1 4) (_x37 : p true 3 4) (_x38 : p true 3 5) (_x14 : p false 2 5) (_x34 : ¬ p true 2 4) (_x6 : p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : ¬ p false 5 6 := fun t => c394 h _x6 _x1 _x9 h0 _x14 t
  have h2 : p true 5 6 := Classical.byContradiction (fun t => c21 h h1 t)
  have h3 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h5 : ¬ p false 1 6 := fun t => c496 h _x6 h4 _x14 h0 _x9 t
  have h6 : p true 1 6 := Classical.byContradiction (fun t => c11 h h5 t)
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h8 : ¬ p false 2 6 := fun t => c402 h h4 _x1 _x9 h7 t _x14
  have h9 : ¬ p false 1 2 := fun t => c494 h _x6 h4 _x14 t _x9 h7
  have h10 : ¬ p false 1 5 := fun t => c406 h _x6 _x1 t _x14 h0 h7
  have h11 : p true 2 6 := Classical.byContradiction (fun t => c15 h h8 t)
  have h12 : p true 1 2 := Classical.byContradiction (fun t => c7 h h9 t)
  have h13 : p true 1 5 := Classical.byContradiction (fun t => c10 h h10 t)
  have h14 : ¬ p true 4 5 := fun t => c789 h _x29 h12 h11 h2 t _x37
  have h15 : p true 1 4 := Classical.byContradiction (fun t => c3944 h _x29 h11 h12 t _x33 h14 h13 h6 _x34 _x38 _x41 h2)
  exact c787 h h15 h12 h11 h2 _x38 _x37
theorem c10618 (_x28 : p true 1 2) (_x41 : p true 4 6) (_x1 : p false 0 1) (_x12 : ¬ p false 2 3) (_x9 : p false 1 4) (_x18 : p false 3 6) (_x38 : p true 3 5) (_x14 : p false 2 5) (_x13 : p false 2 4) (_x6 : p false 0 6) (_x5 : p false 0 5) : False := by
  have h0 : ¬ p false 5 6 := fun t => c394 h _x6 _x1 _x9 _x13 _x14 t
  have h1 : p true 5 6 := Classical.byContradiction (fun t => c21 h h0 t)
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h3 : ¬ p false 1 6 := fun t => c496 h _x6 _x5 _x14 _x13 _x9 t
  have h4 : p true 1 6 := Classical.byContradiction (fun t => c11 h h3 t)
  have h5 : ¬ p false 3 4 := fun t => c732 h _x6 _x5 _x14 _x13 t _x18
  have h6 : p true 3 4 := Classical.byContradiction (fun t => c16 h h5 t)
  have h7 : ¬ p true 4 5 := fun t => c747 h h4 _x28 h2 _x38 t _x41
  have h8 : ¬ p true 1 5 := fun t => c745 h t _x28 h2 h6 _x41 h1
  have h9 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h7)
  have h10 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h8)
  have h11 : ¬ p false 2 6 := fun t => c398 h _x6 _x1 _x9 h9 _x14 t
  have h12 : p false 4 6 := Classical.byContradiction (fun t => c10495 h _x18 t h3 h9 h0 h11 _x1 _x9 h5 _x12 _x6 _x5)
  exact c406 h _x6 _x1 h10 _x14 _x13 h12
theorem c10619 (_x12 : ¬ p false 2 3) (_x9 : p false 1 4) (_x18 : p false 3 6) (_x17 : ¬ p false 3 5) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 5 := Classical.byContradiction (fun t => c10611 h t _x34 _x27 _x29)
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h3 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h5 : ¬ p false 1 6 := fun t => c496 h h2 h4 h0 h1 _x9 t
  have h6 : p true 1 6 := Classical.byContradiction (fun t => c11 h h5 t)
  have h7 : ¬ p false 3 4 := fun t => c732 h h2 h4 h0 h1 t _x18
  have h8 : p true 3 4 := Classical.byContradiction (fun t => c16 h h7 t)
  have h9 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h10 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h11 : p false 0 1 := Classical.byContradiction (fun t => c10616 h t _x12 _x9 _x18 _x17 h0 _x34 h2 _x29)
  have h12 : ¬ p false 5 6 := fun t => c394 h h2 h11 _x9 h1 h0 t
  have h13 : p true 5 6 := Classical.byContradiction (fun t => c21 h h12 t)
  have h14 : p true 4 6 := Classical.byContradiction (fun t => c10617 h t h11 h10 _x9 h8 h9 h0 _x34 h2 _x29)
  have h15 : ¬ p true 1 2 := fun t => c10618 h t h14 h11 _x12 _x9 _x18 h9 h0 h1 h2 h4
  have h16 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h15)
  have h17 : ¬ p false 4 6 := fun t => c494 h h2 h4 h0 h16 _x9 t
  have h18 : ¬ p false 1 3 := fun t => c374 h h2 h4 h0 h16 t _x18
  have h19 : p false 2 6 := Classical.byContradiction (fun t => c1712 h h18 _x12 h7 _x17 h5 t h17 h12)
  have h20 : ¬ p false 4 5 := fun t => c398 h h2 h11 _x9 t h0 h19
  have h21 : ¬ p false 1 5 := fun t => c492 h h2 h4 t _x9 h1 h19
  have h22 : ¬ p false 0 3 := fun t => c168 h t h11 _x9 h1 h19 _x18
  have h23 : p true 4 5 := Classical.byContradiction (fun t => c19 h h20 t)
  have h24 : p true 1 5 := Classical.byContradiction (fun t => c10 h h21 t)
  have h25 : p true 0 3 := Classical.byContradiction (fun t => c3 h h22 t)
  have h26 : ¬ p true 0 4 := fun t => c561 h t h25 _x29 h6 h13 h23
  have h27 : ¬ p true 2 6 := fun t => c861 h h6 h24 h23 h8 h10 t
  exact c2203 h h6 h15 h13 h24 _x34 h26 _x27 _x29 h27 h8 h23 h14
theorem c10620 (_x41 : ¬ p true 4 6) (_x23 : ¬ p true 0 2) (_x12 : p false 2 3) (_x9 : p false 1 4) (_x18 : p false 3 6) (_x14 : p false 2 5) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x5 : p false 0 5) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h2 : ¬ p false 0 1 := fun t => c166 h h0 t _x9 h1 _x12 _x18
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h h2 t)
  have h4 : ¬ p false 4 5 := fun t => c738 h h0 _x5 t h1 _x12 _x18
  have h5 : p true 4 5 := Classical.byContradiction (fun t => c19 h h4 t)
  have h6 : ¬ p false 1 6 := fun t => c496 h h0 _x5 _x14 h1 _x9 t
  have h7 : p true 1 6 := Classical.byContradiction (fun t => c11 h h6 t)
  have h8 : ¬ p false 3 4 := fun t => c732 h h0 _x5 _x14 h1 t _x18
  have h9 : p true 3 4 := Classical.byContradiction (fun t => c16 h h8 t)
  have h10 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h11 : ¬ p false 0 3 := fun t => c702 h _x5 t _x18 h10 h1 _x14
  have h12 : ¬ p false 1 2 := fun t => c494 h h0 _x5 _x14 t _x9 h10
  have h13 : ¬ p false 1 5 := fun t => c848 h t _x9 h10 _x18 _x12 _x14
  have h14 : ¬ p false 0 4 := fun t => c728 h _x5 t h10 _x18 _x12 _x14
  have h15 : p true 0 3 := Classical.byContradiction (fun t => c3 h h11 t)
  have h16 : p true 1 2 := Classical.byContradiction (fun t => c7 h h12 t)
  have h17 : p true 1 5 := Classical.byContradiction (fun t => c10 h h13 t)
  have h18 : p true 0 4 := Classical.byContradiction (fun t => c4 h h14 t)
  have h19 : ¬ p true 5 6 := fun t => c549 h h15 h3 h7 t h5 h9
  have h20 : ¬ p true 2 5 := fun t => c33 h h15 h3 h16 t h5 h9
  have h21 : ¬ p true 2 3 := fun t => c117 h h18 h15 t h16 h17 h5
  have h22 : ¬ p true 3 6 := fun t => c581 h h18 h15 t h7 h17 h5
  exact c1593 h _x23 h21 _x34 h20 _x27 h22 _x41 h19
theorem c10621 (_x9 : p false 1 4) (_x18 : p false 3 6) (_x17 : ¬ p false 3 5) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c10611 h t _x34 _x27 _x29)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h3 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h5 : ¬ p false 3 4 := fun t => c732 h h2 h4 h1 h0 t _x18
  have h6 : p true 3 4 := Classical.byContradiction (fun t => c16 h h5 t)
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h8 : ¬ p false 1 6 := fun t => c496 h h2 h4 h1 h0 _x9 t
  have h9 : p true 1 6 := Classical.byContradiction (fun t => c11 h h8 t)
  have h10 : p false 2 3 := Classical.byContradiction (fun t => c10619 h t _x9 _x18 _x17 _x34 _x27 _x29)
  have h11 : ¬ p true 0 2 := fun t => c5792 h h10 _x29 h7 t
  have h12 : ¬ p false 4 5 := fun t => c738 h h2 h4 t h0 h10 _x18
  have h13 : ¬ p false 0 1 := fun t => c166 h h2 t _x9 h0 h10 _x18
  have h14 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h11)
  have h15 : p true 4 5 := Classical.byContradiction (fun t => c19 h h12 t)
  have h16 : p true 0 1 := Classical.byContradiction (fun t => c1 h h13 t)
  have h17 : ¬ p false 1 3 := fun t => c210 h h2 h14 h0 _x9 t _x18
  have h18 : p true 4 6 := Classical.byContradiction (fun t => c10620 h t h11 h10 _x9 _x18 h1 _x34 _x27 h4)
  have h19 : ¬ p true 0 3 := fun t => c545 h t h16 h9 h18 h15 h7
  have h20 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h19)
  have h21 : ¬ p false 4 6 := fun t => c702 h h4 h20 _x18 t h0 h1
  have h22 : ¬ p false 1 5 := fun t => c118 h h4 h20 h10 h0 _x9 t
  have h23 : p false 0 4 := Classical.byContradiction (fun t => c1268 h h13 h17 h22 h8 t h5 h12 h21)
  have h24 : ¬ p false 1 2 := fun t => c250 h h2 h23 _x9 t h10 _x18
  have h25 : ¬ p false 5 6 := fun t => c708 h h4 h23 h0 h10 _x18 t
  have h26 : p true 1 2 := Classical.byContradiction (fun t => c7 h h24 t)
  have h27 : p true 5 6 := Classical.byContradiction (fun t => c21 h h25 t)
  have h28 : ¬ p true 2 5 := fun t => c777 h _x29 h26 t h27 h18 h6
  have h29 : ¬ p true 2 3 := fun t => c747 h h9 h26 t h7 h15 h18
  have h30 : ¬ p true 2 6 := fun t => c785 h _x29 h26 t h18 h15 h7
  have h31 : ¬ p true 0 4 := fun t => c547 h t h16 h9 h27 h7 h6
  exact c937 h h19 h31 h3 _x27 h29 _x34 h28 h30
theorem c10622 (_x1 : ¬ p false 0 1) (_x41 : ¬ p true 4 6) (_x12 : ¬ p false 2 3) (_x18 : p false 3 6) (_x17 : ¬ p false 3 5) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h0)
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c10611 h t _x34 _x27 _x29)
  have h3 : ¬ p false 1 4 := fun t => c10621 h t _x18 _x17 _x34 _x27 _x29
  have h4 : ¬ p true 1 2 := fun t => c7932 h t _x29 h3 _x17
  have h5 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h4)
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h7 : ¬ p false 1 5 := fun t => c9142 h h1 h5 _x17 h2 t h6 _x29
  have h8 : p true 1 5 := Classical.byContradiction (fun t => c10 h h7 t)
  have h9 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h10 : ¬ p false 0 3 := fun t => c702 h h1 t _x18 h6 h9 h2
  have h11 : p true 0 3 := Classical.byContradiction (fun t => c3 h h10 t)
  have h12 : ¬ p true 3 6 := fun t => c7978 h _x41 h0 t _x29 h3 _x17
  have h13 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h14 : p true 1 4 := Classical.byContradiction (fun t => c9 h h3 t)
  have h15 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h16 : ¬ p false 3 4 := fun t => c732 h h15 h1 h2 h9 t _x18
  have h17 : p true 3 4 := Classical.byContradiction (fun t => c16 h h16 t)
  have h18 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h19 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h20 : ¬ p false 0 4 := fun t => c7730 h h5 _x1 h2 h6 h16 t h1 h10 _x29 h3 _x17
  have h21 : p false 1 6 := Classical.byContradiction (fun t => c1221 h _x1 h3 h7 t h10 _x12 h16 _x17)
  have h22 : p true 0 4 := Classical.byContradiction (fun t => c4 h h20 t)
  have h23 : ¬ p false 4 5 := fun t => c500 h h15 h1 t h9 h5 h21
  have h24 : ¬ p true 2 5 := fun t => c59 h h22 h19 h8 t h13 h17
  have h25 : ¬ p true 0 2 := fun t => c89 h h22 t h13 h18 h8 h14
  have h26 : p true 4 5 := Classical.byContradiction (fun t => c19 h h23 t)
  have h27 : p true 1 6 := Classical.byContradiction (fun t => c9548 h h12 t h17 h25 h24 _x34 h4 h22 h8 _x41 _x29)
  have h28 : p true 5 6 := Classical.byContradiction (fun t => c1598 h h25 h4 _x34 h24 _x27 h12 _x41 t)
  exact c561 h h22 h11 _x29 h27 h28 h26
theorem c10623 (_x41 : ¬ p true 4 6) (_x12 : ¬ p false 2 3) (_x18 : p false 3 6) (_x17 : ¬ p false 3 5) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h1 : ¬ p false 1 4 := fun t => c10621 h t _x18 _x17 _x34 _x27 _x29
  have h2 : ¬ p true 1 2 := fun t => c7932 h t _x29 h1 _x17
  have h3 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h2)
  have h4 : p true 1 4 := Classical.byContradiction (fun t => c9 h h1 t)
  have h5 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h6 : p false 2 5 := Classical.byContradiction (fun t => c10611 h t _x34 _x27 _x29)
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h8 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h8)
  have h10 : ¬ p false 3 4 := fun t => c732 h h7 h9 h6 h5 t _x18
  have h11 : p true 3 4 := Classical.byContradiction (fun t => c16 h h10 t)
  have h12 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h13 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h14 : ¬ p false 0 3 := fun t => c702 h h9 t _x18 h13 h5 h6
  have h15 : ¬ p false 1 5 := fun t => c9142 h h9 h3 _x17 h6 t h13 _x29
  have h16 : p true 0 3 := Classical.byContradiction (fun t => c3 h h14 t)
  have h17 : p true 1 5 := Classical.byContradiction (fun t => c10 h h15 t)
  have h18 : p false 0 1 := Classical.byContradiction (fun t => c10622 h t _x41 _x12 _x18 _x17 _x34 _x27 _x29)
  have h19 : ¬ p false 5 6 := fun t => c384 h h9 h18 h3 h5 h13 t
  have h20 : ¬ p false 1 6 := fun t => c422 h h9 h18 t h13 h5 h6
  have h21 : ¬ p false 4 5 := fun t => c386 h h7 h18 h3 h6 t h13
  have h22 : p true 5 6 := Classical.byContradiction (fun t => c21 h h19 t)
  have h23 : p true 1 6 := Classical.byContradiction (fun t => c11 h h20 t)
  have h24 : p true 4 5 := Classical.byContradiction (fun t => c19 h h21 t)
  have h25 : ¬ p true 2 5 := fun t => c835 h h23 h4 h11 h0 t h22
  have h26 : ¬ p true 2 6 := fun t => c837 h h17 h4 h11 h0 t h22
  have h27 : ¬ p true 0 4 := fun t => c577 h t h16 h12 h22 h23 h4
  have h28 : ¬ p true 0 1 := fun t => c549 h h16 t h23 h22 h24 h11
  exact c943 h h28 h27 h8 _x27 h2 _x34 h25 h26
theorem c10624 (_x20 : p false 4 6) (_x11 : ¬ p false 1 6) (_x19 : p false 4 5) (_x1 : ¬ p false 0 1) (_x9 : ¬ p false 1 4) (_x16 : ¬ p false 3 4) (_x18 : p false 3 6) (_x17 : ¬ p false 3 5) (_x14 : p false 2 5) (_x13 : p false 2 4) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 1 2 := fun t => c7932 h t _x29 _x9 _x17
  have h1 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h0)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : ¬ p false 0 3 := fun t => c702 h h3 t _x18 _x20 _x13 _x14
  have h5 : ¬ p false 1 5 := fun t => c9142 h h3 h1 _x17 _x14 t _x20 _x29
  exact c7711 h h5 _x1 _x16 _x11 _x19 h3 h4 _x29 _x9 _x17
theorem c10625 (_x42 : ¬ p true 5 6) (_x40 : ¬ p true 4 5) (_x1 : ¬ p false 0 1) (_x41 : p true 4 6) (_x33 : p true 2 3) (_x9 : ¬ p false 1 4) (_x18 : p false 3 6) (_x17 : ¬ p false 3 5) (_x14 : p false 2 5) (_x34 : ¬ p true 2 4) (_x6 : p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h3 : ¬ p false 3 4 := fun t => c732 h _x6 h2 _x14 h0 t _x18
  have h4 : p true 3 4 := Classical.byContradiction (fun t => c16 h h3 t)
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h6 : ¬ p true 1 2 := fun t => c7932 h t _x29 _x9 _x17
  have h7 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h6)
  have h8 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h9 : ¬ p false 1 6 := fun t => c500 h _x6 h2 h8 h0 h7 t
  have h10 : p true 1 6 := Classical.byContradiction (fun t => c11 h h9 t)
  have h11 : ¬ p true 0 2 := fun t => c189 h t h5 h10 _x41 h4 _x33
  have h12 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h11)
  have h13 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h14 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h15 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h16 : ¬ p false 0 3 := fun t => c640 h t h12 h0 h8 h15 _x18
  have h17 : p true 0 3 := Classical.byContradiction (fun t => c3 h h16 t)
  have h18 : p false 1 5 := Classical.byContradiction (fun t => c7711 h t _x1 h3 h9 h8 h2 h16 _x29 _x9 _x17)
  have h19 : ¬ p true 2 6 := fun t => c175 h h17 h5 h13 _x41 t _x33
  have h20 : ¬ p false 0 4 := fun t => c7985 h t h18 h8 _x14 h5 _x41 h2 h7 h0 _x6 h13 _x17
  have h21 : p true 1 5 := Classical.byContradiction (fun t => c1549 h h11 h6 _x34 h19 h1 t _x40 _x42)
  have h22 : p true 0 4 := Classical.byContradiction (fun t => c4 h h20 t)
  exact c573 h h22 h17 h14 h21 h10 _x41
theorem c10626 (_x40 : ¬ p true 4 5) (_x1 : ¬ p false 0 1) (_x12 : ¬ p false 2 3) (_x18 : p false 3 6) (_x17 : ¬ p false 3 5) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c10623 h t _x12 _x18 _x17 _x34 _x27 _x29)
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h3 : ¬ p false 1 4 := fun t => c10621 h t _x18 _x17 _x34 _x27 _x29
  have h4 : ¬ p true 1 2 := fun t => c7932 h t _x29 h3 _x17
  have h5 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h4)
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c9 h h3 t)
  have h7 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h8 : p false 2 5 := Classical.byContradiction (fun t => c10611 h t _x34 _x27 _x29)
  have h9 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h10 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h11 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h10)
  have h12 : ¬ p false 3 4 := fun t => c732 h h9 h11 h8 h7 t _x18
  have h13 : p true 3 4 := Classical.byContradiction (fun t => c16 h h12 t)
  have h14 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h15 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h16 : ¬ p false 1 6 := fun t => c500 h h9 h11 h15 h7 h5 t
  have h17 : p true 1 6 := Classical.byContradiction (fun t => c11 h h16 t)
  have h18 : p true 5 6 := Classical.byContradiction (fun t => c10625 h t _x40 _x1 h1 h2 h3 _x18 _x17 h8 _x34 h9 _x29)
  have h19 : ¬ p true 0 4 := fun t => c509 h t h0 _x29 h14 h18 h1
  have h20 : ¬ p true 2 5 := fun t => c835 h h17 h6 h13 h2 t h18
  have h21 : ¬ p true 0 3 := fun t => c525 h t h0 h6 h1 h18 h14
  have h22 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h19)
  have h23 : p true 2 6 := Classical.byContradiction (fun t => c938 h h21 h19 h10 _x27 h4 _x34 h20 t)
  have h24 : ¬ p false 1 5 := fun t => c7985 h h22 t h15 h8 h0 h1 h11 h5 h7 h9 h6 _x17
  have h25 : ¬ p true 1 5 := fun t => c837 h t h6 h13 h2 h23 h18
  exact c10 h h24 h25
theorem c10627 (_x32 : p true 1 6) (_x40 : p true 4 5) (_x1 : ¬ p false 0 1) (_x41 : p true 4 6) (_x33 : p true 2 3) (_x28 : ¬ p true 1 2) (_x30 : p true 1 4) (_x18 : p false 3 6) (_x38 : p true 3 5) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c10611 h t _x34 _x27 _x29)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h5 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h6 : ¬ p false 1 3 := fun t => c374 h h4 h2 h3 h5 t _x18
  have h7 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h8 : ¬ p false 3 4 := fun t => c732 h h4 h2 h3 h7 t _x18
  have h9 : ¬ p true 2 6 := fun t => c845 h _x32 _x30 _x40 _x38 _x33 t
  have h10 : ¬ p true 0 3 := fun t => c545 h t h0 _x32 _x41 _x40 _x38
  have h11 : ¬ p true 2 5 := fun t => c795 h _x32 _x29 _x33 t _x40 _x41
  have h12 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h9)
  have h13 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h10)
  have h14 : p true 0 4 := Classical.byContradiction (fun t => c938 h h10 t h1 _x27 _x28 _x34 h11 h9)
  have h15 : ¬ p false 4 6 := fun t => c702 h h2 h13 _x18 t h7 h3
  have h16 : ¬ p false 1 6 := fun t => c366 h h2 h13 _x18 t h5 h3
  have h17 : ¬ p false 1 5 := fun t => c368 h h2 h13 _x18 h12 h5 t
  have h18 : ¬ p false 4 5 := fun t => c698 h h2 h13 _x18 h12 h7 t
  have h19 : ¬ p true 5 6 := fun t => c509 h h14 h0 _x29 _x38 t _x41
  have h20 : p false 0 4 := Classical.byContradiction (fun t => c1268 h _x1 h6 h17 h16 t h8 h18 h15)
  have h21 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h19)
  exact c704 h h20 h13 _x18 h21 h3 h7
theorem c10628 (_x1 : ¬ p false 0 1) (_x12 : ¬ p false 2 3) (_x18 : p false 3 6) (_x17 : ¬ p false 3 5) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 4 6 := Classical.byContradiction (fun t => c10623 h t _x12 _x18 _x17 _x34 _x27 _x29)
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h2 : ¬ p false 1 4 := fun t => c10621 h t _x18 _x17 _x34 _x27 _x29
  have h3 : ¬ p true 1 2 := fun t => c7932 h t _x29 h2 _x17
  have h4 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h3)
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c9 h h2 t)
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h7 : p false 2 5 := Classical.byContradiction (fun t => c10611 h t _x34 _x27 _x29)
  have h8 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h8)
  have h10 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h11 : ¬ p true 3 6 := fun t => c8000 h _x1 h8 t _x29 h2 _x17
  have h12 : p true 4 5 := Classical.byContradiction (fun t => c10626 h t _x1 _x12 _x18 _x17 _x34 _x27 _x29)
  have h13 : ¬ p true 0 2 := fun t => c57 h t h10 h5 h12 h6 h1
  have h14 : ¬ p true 1 6 := fun t => c10627 h t h12 _x1 h0 h1 h3 h5 _x18 h6 _x34 _x27 _x29
  have h15 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h14)
  have h16 : ¬ p false 0 3 := fun t => c366 h h9 t _x18 h15 h4 h7
  have h17 : p true 0 3 := Classical.byContradiction (fun t => c3 h h16 t)
  have h18 : ¬ p true 5 6 := fun t => c525 h h17 h10 h5 h0 t h6
  have h19 : ¬ p true 2 5 := fun t => c55 h h17 h10 h5 h12 t h1
  exact c1600 h h13 h3 _x34 h19 _x27 h14 h11 h18
theorem c10629 (_x19 : p false 4 5) (_x12 : ¬ p false 2 3) (_x18 : p false 3 6) (_x17 : ¬ p false 3 5) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c10628 h t _x12 _x18 _x17 _x34 _x27 _x29)
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c10623 h t _x12 _x18 _x17 _x34 _x27 _x29)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : p false 2 5 := Classical.byContradiction (fun t => c10611 h t _x34 _x27 _x29)
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h6 : ¬ p false 1 4 := fun t => c10621 h t _x18 _x17 _x34 _x27 _x29
  have h7 : ¬ p true 1 2 := fun t => c7932 h t _x29 h6 _x17
  have h8 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h7)
  have h9 : ¬ p false 1 3 := fun t => c374 h h5 h3 h4 h8 t _x18
  have h10 : p true 1 4 := Classical.byContradiction (fun t => c9 h h6 t)
  have h11 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h12 : ¬ p false 3 4 := fun t => c732 h h5 h3 h4 h11 t _x18
  have h13 : p true 3 4 := Classical.byContradiction (fun t => c16 h h12 t)
  have h14 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h15 : ¬ p false 5 6 := fun t => c382 h h5 h0 h8 h11 _x19 t
  have h16 : ¬ p false 4 6 := fun t => c386 h h5 h0 h8 h4 _x19 t
  have h17 : ¬ p false 1 6 := fun t => c500 h h5 h3 _x19 h11 h8 t
  have h18 : p true 5 6 := Classical.byContradiction (fun t => c21 h h15 t)
  have h19 : p false 2 6 := Classical.byContradiction (fun t => c1712 h h9 _x12 h12 _x17 h17 t h16 h15)
  have h20 : ¬ p true 2 6 := fun t => c3217 h _x12 h10 _x17 h15 h11 h12 h17 h16 _x19 t h9 h5 h0
  have h21 : p true 1 6 := Classical.byContradiction (fun t => c11 h h17 t)
  have h22 : ¬ p false 1 5 := fun t => c9100 h _x17 h0 h4 h19 t _x19 _x29
  have h23 : ¬ p false 0 3 := fun t => c698 h h3 t _x18 h19 h11 _x19
  have h24 : p true 1 5 := Classical.byContradiction (fun t => c10 h h22 t)
  have h25 : p true 0 3 := Classical.byContradiction (fun t => c3 h h23 t)
  have h26 : ¬ p true 0 4 := fun t => c573 h t h25 h14 h24 h21 h1
  have h27 : ¬ p true 0 1 := fun t => c525 h h25 t h10 h1 h18 h14
  exact c2305 h h27 h2 h26 h21 h7 _x34 _x27 h10 h20 h13 h18
theorem c10630 (_x21 : p false 5 6) (_x35 : ¬ p true 2 5) (_x32 : p true 1 6) (_x19 : ¬ p false 4 5) (_x1 : p false 0 1) (_x41 : p true 4 6) (_x12 : ¬ p false 2 3) (_x28 : ¬ p true 1 2) (_x9 : ¬ p false 1 4) (_x18 : p false 3 6) (_x17 : ¬ p false 3 5) (_x14 : p false 2 5) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x26 : ¬ p true 0 5) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h4 : ¬ p true 2 6 := fun t => c845 h _x32 h0 h3 h2 h1 t
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h4)
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h8 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h9 : ¬ p false 1 3 := fun t => c374 h h7 h6 _x14 h8 t _x18
  have h10 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h11 : ¬ p false 4 6 := fun t => c384 h h6 _x1 h8 h10 t _x21
  have h12 : ¬ p false 0 3 := fun t => c268 h t _x1 h8 _x14 _x21 _x18
  have h13 : p false 0 4 := Classical.byContradiction (fun t => c1634 h h12 h9 _x12 _x17 t _x9 _x19 h11)
  have h14 : p true 0 3 := Classical.byContradiction (fun t => c3 h h12 t)
  have h15 : ¬ p false 1 5 := fun t => c414 h h13 _x1 t _x21 h5 h10
  have h16 : ¬ p true 0 1 := fun t => c545 h h14 t _x32 _x41 h3 h2
  have h17 : p true 1 5 := Classical.byContradiction (fun t => c10 h h15 t)
  have h18 : p true 0 4 := Classical.byContradiction (fun t => c943 h h16 t _x26 _x27 _x28 _x34 _x35 h4)
  exact c573 h h18 h14 h2 h17 _x32 _x41
theorem c10631 (_x32 : p true 1 6) (_x12 : ¬ p false 2 3) (_x18 : p false 3 6) (_x17 : ¬ p false 3 5) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 4 5 := fun t => c10629 h t _x12 _x18 _x17 _x34 _x27 _x29
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c19 h h0 t)
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c10628 h t _x12 _x18 _x17 _x34 _x27 _x29)
  have h3 : p true 4 6 := Classical.byContradiction (fun t => c10623 h t _x12 _x18 _x17 _x34 _x27 _x29)
  have h4 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h5 : ¬ p false 1 4 := fun t => c10621 h t _x18 _x17 _x34 _x27 _x29
  have h6 : ¬ p true 1 2 := fun t => c7932 h t _x29 h5 _x17
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c9 h h5 t)
  have h8 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h9 : p false 2 5 := Classical.byContradiction (fun t => c10611 h t _x34 _x27 _x29)
  have h10 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h11 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h12 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h11)
  have h13 : ¬ p false 3 4 := fun t => c732 h h10 h12 h9 h8 t _x18
  have h14 : p true 3 4 := Classical.byContradiction (fun t => c16 h h13 t)
  have h15 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h16 : ¬ p true 2 6 := fun t => c845 h _x32 h7 h1 h15 h4 t
  have h17 : ¬ p true 2 5 := fun t => c795 h _x32 _x29 h4 t h1 h3
  have h18 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h16)
  have h19 : ¬ p false 5 6 := fun t => c10630 h t h17 _x32 h0 h2 h3 _x12 h6 h5 _x18 _x17 h9 _x34 _x27 h11
  have h20 : p true 5 6 := Classical.byContradiction (fun t => c21 h h19 t)
  have h21 : ¬ p true 1 5 := fun t => c3254 h h4 h20 h15 _x32 h14 t _x34 h1 h16 h3 h17 _x29
  have h22 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h21)
  have h23 : ¬ p false 0 3 := fun t => c288 h t h2 h22 h9 h18 _x18
  have h24 : p true 0 3 := Classical.byContradiction (fun t => c3 h h23 t)
  have h25 : ¬ p true 0 1 := fun t => c545 h h24 t _x32 h3 h1 h15
  have h26 : ¬ p true 0 4 := fun t => c577 h t h24 h15 h20 _x32 h7
  exact c2305 h h25 h11 h26 _x32 h6 _x34 _x27 h7 h16 h14 h20
theorem c10632 (_x12 : ¬ p false 2 3) (_x18 : p false 3 6) (_x17 : ¬ p false 3 5) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h0)
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c10611 h t _x34 _x27 _x29)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h4 : ¬ p false 1 4 := fun t => c10621 h t _x18 _x17 _x34 _x27 _x29
  have h5 : ¬ p true 1 2 := fun t => c7932 h t _x29 h4 _x17
  have h6 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h5)
  have h7 : ¬ p false 1 3 := fun t => c374 h h3 h1 h2 h6 t _x18
  have h8 : p true 1 4 := Classical.byContradiction (fun t => c9 h h4 t)
  have h9 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h10 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h11 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h12 : p true 4 6 := Classical.byContradiction (fun t => c10623 h t _x12 _x18 _x17 _x34 _x27 _x29)
  have h13 : p false 0 1 := Classical.byContradiction (fun t => c10628 h t _x12 _x18 _x17 _x34 _x27 _x29)
  have h14 : ¬ p false 4 5 := fun t => c10629 h t _x12 _x18 _x17 _x34 _x27 _x29
  have h15 : p true 4 5 := Classical.byContradiction (fun t => c19 h h14 t)
  have h16 : ¬ p true 1 6 := fun t => c10631 h t _x12 _x18 _x17 _x34 _x27 _x29
  have h17 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h16)
  have h18 : ¬ p false 4 6 := fun t => c422 h h1 h13 h17 t h10 h2
  have h19 : ¬ p false 0 3 := fun t => c366 h h1 t _x18 h17 h6 h2
  have h20 : p false 0 4 := Classical.byContradiction (fun t => c6917 h _x17 h19 h7 h18 h13 h4 h14 h1 h2 h17 t)
  have h21 : p true 0 3 := Classical.byContradiction (fun t => c3 h h19 t)
  have h22 : ¬ p false 5 6 := fun t => c426 h h20 h13 h17 t h2 h10
  have h23 : ¬ p false 1 5 := fun t => c478 h h3 h20 h10 h2 t h17
  have h24 : p true 5 6 := Classical.byContradiction (fun t => c21 h h22 t)
  have h25 : p true 1 5 := Classical.byContradiction (fun t => c10 h h23 t)
  have h26 : ¬ p true 2 5 := fun t => c797 h h8 _x29 h11 t h24 h12
  have h27 : ¬ p true 2 6 := fun t => c801 h h8 _x29 h11 t h24 h15
  have h28 : ¬ p true 0 1 := fun t => c525 h h21 t h8 h12 h24 h9
  have h29 : ¬ p true 0 4 := fun t => c557 h t h21 _x29 h25 h24 h12
  exact c943 h h28 h29 h0 _x27 h5 _x34 h26 h27
theorem c10633 (_x42 : ¬ p true 5 6) (_x24 : p true 0 3) (_x41 : ¬ p true 4 6) (_x39 : ¬ p true 3 6) (_x22 : p true 0 1) (_x40 : p true 4 5) (_x23 : ¬ p true 0 2) (_x28 : ¬ p true 1 2) (_x30 : p true 1 4) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 2 3 := Classical.byContradiction (fun t => c1608 h _x23 _x28 t _x34 _x27 _x39 _x41 _x42)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c1598 h _x23 _x28 _x34 t _x27 _x39 _x41 _x42)
  exact c55 h _x24 _x22 _x30 _x40 h1 h0
theorem c10634 (_x41 : ¬ p true 4 6) (_x39 : ¬ p true 3 6) (_x22 : p true 0 1) (_x40 : p true 4 5) (_x23 : ¬ p true 0 2) (_x28 : ¬ p true 1 2) (_x30 : p true 1 4) (_x18 : p false 3 6) (_x14 : p false 2 5) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x5 : p false 0 5) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h2 : ¬ p false 3 4 := fun t => c732 h h1 _x5 _x14 h0 t _x18
  have h3 : p true 3 4 := Classical.byContradiction (fun t => c16 h h2 t)
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h5 : ¬ p false 0 3 := fun t => c702 h _x5 t _x18 h4 h0 _x14
  have h6 : p true 0 3 := Classical.byContradiction (fun t => c3 h h5 t)
  have h7 : p true 5 6 := Classical.byContradiction (fun t => c10633 h t h6 _x41 _x39 _x22 _x40 _x23 _x28 _x30 _x34 _x27)
  have h8 : ¬ p true 1 6 := fun t => c549 h h6 _x22 t h7 _x40 h3
  have h9 : p true 2 5 := Classical.byContradiction (fun t => c1601 h _x23 _x28 _x34 t _x27 h8 _x39 _x41)
  have h10 : p true 2 3 := Classical.byContradiction (fun t => c1611 h _x23 _x28 t _x34 _x27 h8 _x39 _x41)
  exact c55 h h6 _x22 _x30 _x40 h9 h10
theorem c10635 (_x32 : p true 1 6) (_x41 : p true 4 6) (_x1 : ¬ p false 0 1) (_x12 : p false 2 3) (_x28 : ¬ p true 1 2) (_x30 : p true 1 4) (_x18 : p false 3 6) (_x38 : p true 3 5) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h3 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h5 : ¬ p false 1 5 := fun t => c370 h h2 h4 t h1 _x12 _x18
  have h6 : p true 1 5 := Classical.byContradiction (fun t => c10 h h5 t)
  have h7 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h8 : ¬ p false 4 5 := fun t => c738 h h2 h4 t h7 _x12 _x18
  have h9 : p true 4 5 := Classical.byContradiction (fun t => c19 h h8 t)
  have h10 : p false 2 5 := Classical.byContradiction (fun t => c10611 h t _x34 _x27 _x29)
  have h11 : ¬ p false 1 3 := fun t => c374 h h2 h4 h10 h1 t _x18
  have h12 : ¬ p false 3 4 := fun t => c732 h h2 h4 h10 h7 t _x18
  have h13 : p true 3 4 := Classical.byContradiction (fun t => c16 h h12 t)
  have h14 : ¬ p true 2 3 := fun t => c10627 h _x32 h9 _x1 _x41 t _x28 _x30 _x18 _x38 _x34 _x27 _x29
  have h15 : ¬ p true 0 3 := fun t => c545 h t h0 _x32 _x41 h9 _x38
  have h16 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h15)
  have h17 : ¬ p false 4 6 := fun t => c702 h h4 h16 _x18 t h7 h10
  have h18 : ¬ p false 1 6 := fun t => c366 h h4 h16 _x18 t h1 h10
  have h19 : p false 0 4 := Classical.byContradiction (fun t => c1268 h _x1 h11 h5 h18 t h12 h8 h17)
  have h20 : ¬ p false 5 6 := fun t => c708 h h4 h19 h7 _x12 _x18 t
  have h21 : p true 5 6 := Classical.byContradiction (fun t => c21 h h20 t)
  have h22 : ¬ p true 0 4 := fun t => c509 h t h0 _x29 _x38 h21 _x41
  have h23 : p true 2 5 := Classical.byContradiction (fun t => c2071 h h3 h15 h14 _x34 _x28 _x29 h22 t h13 h9 h21)
  have h24 : p true 2 6 := Classical.byContradiction (fun t => c3107 h h22 _x28 _x34 _x38 h21 h6 t h14 h13 _x32 h9 _x41 _x29)
  exact c813 h _x30 _x29 _x38 h23 h24 _x41
theorem c10636 (_x1 : ¬ p false 0 1) (_x18 : p false 3 6) (_x17 : ¬ p false 3 5) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 1 4 := fun t => c10621 h t _x18 _x17 _x34 _x27 _x29
  have h1 : ¬ p true 1 2 := fun t => c7932 h t _x29 h0 _x17
  have h2 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h1)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h4 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h4)
  have h6 : p false 2 3 := Classical.byContradiction (fun t => c10632 h t _x18 _x17 _x34 _x27 _x29)
  have h7 : ¬ p false 1 5 := fun t => c370 h h3 h5 t h2 h6 _x18
  have h8 : p true 1 5 := Classical.byContradiction (fun t => c10 h h7 t)
  have h9 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h10 : ¬ p false 4 5 := fun t => c738 h h3 h5 t h9 h6 _x18
  have h11 : p true 4 5 := Classical.byContradiction (fun t => c19 h h10 t)
  have h12 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h13 : ¬ p true 0 2 := fun t => c5792 h h6 _x29 h12 t
  have h14 : p true 1 4 := Classical.byContradiction (fun t => c9 h h0 t)
  have h15 : p false 2 5 := Classical.byContradiction (fun t => c10611 h t _x34 _x27 _x29)
  have h16 : ¬ p false 3 4 := fun t => c732 h h3 h5 h15 h9 t _x18
  have h17 : p true 3 4 := Classical.byContradiction (fun t => c16 h h16 t)
  have h18 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h19 : ¬ p true 3 6 := fun t => c8000 h _x1 h4 t _x29 h0 _x17
  have h20 : p true 4 6 := Classical.byContradiction (fun t => c10634 h t h19 h18 h11 h13 h1 h14 _x18 h15 _x34 _x27 h5)
  have h21 : ¬ p true 1 6 := fun t => c10635 h t h20 _x1 h6 h1 h14 _x18 h12 _x34 _x27 _x29
  have h22 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h21)
  have h23 : ¬ p false 0 3 := fun t => c366 h h5 t _x18 h22 h2 h15
  have h24 : p true 0 3 := Classical.byContradiction (fun t => c3 h h23 t)
  have h25 : ¬ p true 5 6 := fun t => c537 h h24 h18 h8 t h20 h17
  have h26 : p true 2 3 := Classical.byContradiction (fun t => c1610 h h13 h1 t _x34 _x27 h21 h19 h25)
  have h27 : p true 2 5 := Classical.byContradiction (fun t => c1600 h h13 h1 _x34 t _x27 h21 h19 h25)
  exact c55 h h24 h18 h14 h11 h27 h26
theorem c10637 (_x20 : p false 4 6) (_x32 : p true 1 6) (_x42 : p true 5 6) (_x12 : p false 2 3) (_x30 : p true 1 4) (_x18 : p false 3 6) (_x38 : p true 3 5) (_x14 : p false 2 5) (_x13 : p false 2 4) (_x5 : p false 0 5) : False := by
  have h0 : ¬ p false 0 3 := fun t => c702 h _x5 t _x18 _x20 _x13 _x14
  have h1 : ¬ p false 0 4 := fun t => c728 h _x5 t _x20 _x18 _x12 _x14
  have h2 : p true 0 3 := Classical.byContradiction (fun t => c3 h h0 t)
  have h3 : p true 0 4 := Classical.byContradiction (fun t => c4 h h1 t)
  exact c577 h h3 h2 _x38 _x42 _x32 _x30
theorem c10638 (_x33 : p true 2 3) (_x41 : p true 4 6) (_x32 : p true 1 6) (_x42 : p true 5 6) (_x31 : p true 1 5) (_x40 : p true 4 5) (_x30 : p true 1 4) (_x37 : p true 3 4) (_x38 : p true 3 5) (_x34 : ¬ p true 2 4) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 2 6 := fun t => c845 h _x32 _x30 _x40 _x38 _x33 t
  have h1 : ¬ p true 2 5 := fun t => c795 h _x32 _x29 _x33 t _x40 _x41
  exact c3254 h _x33 _x42 _x38 _x32 _x37 _x31 _x34 _x40 h0 _x41 h1 _x29
theorem c10639 (_x18 : p false 3 6) (_x17 : ¬ p false 3 5) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c10611 h t _x34 _x27 _x29)
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h4 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h4)
  have h6 : ¬ p false 3 4 := fun t => c732 h h3 h5 h1 h2 t _x18
  have h7 : p true 3 4 := Classical.byContradiction (fun t => c16 h h6 t)
  have h8 : ¬ p false 1 4 := fun t => c10621 h t _x18 _x17 _x34 _x27 _x29
  have h9 : p true 1 4 := Classical.byContradiction (fun t => c9 h h8 t)
  have h10 : ¬ p true 1 2 := fun t => c7932 h t _x29 h8 _x17
  have h11 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h10)
  have h12 : p false 2 3 := Classical.byContradiction (fun t => c10632 h t _x18 _x17 _x34 _x27 _x29)
  have h13 : ¬ p false 4 5 := fun t => c738 h h3 h5 t h2 h12 _x18
  have h14 : ¬ p false 1 5 := fun t => c370 h h3 h5 t h11 h12 _x18
  have h15 : p true 4 5 := Classical.byContradiction (fun t => c19 h h13 t)
  have h16 : p true 1 5 := Classical.byContradiction (fun t => c10 h h14 t)
  have h17 : p false 0 1 := Classical.byContradiction (fun t => c10636 h t _x18 _x17 _x34 _x27 _x29)
  have h18 : ¬ p false 5 6 := fun t => c264 h h5 h17 h11 h12 _x18 t
  have h19 : ¬ p false 1 6 := fun t => c302 h h5 h17 t _x18 h12 h1
  have h20 : p true 5 6 := Classical.byContradiction (fun t => c21 h h18 t)
  have h21 : p true 1 6 := Classical.byContradiction (fun t => c11 h h19 t)
  have h22 : ¬ p false 4 6 := fun t => c10637 h t h21 h20 h12 h9 _x18 h0 h1 h2 h5
  have h23 : p true 4 6 := Classical.byContradiction (fun t => c20 h h22 t)
  have h24 : ¬ p true 2 3 := fun t => c10638 h t h23 h21 h20 h16 h15 h9 h7 h0 _x34 _x29
  have h25 : p true 2 5 := Classical.byContradiction (fun t => c3198 h h9 h24 _x29 h16 h10 h7 h20 h0 h21 _x34 h15 h23 t)
  have h26 : ¬ p true 2 6 := fun t => c813 h h9 _x29 h0 h25 t h23
  have h27 : p true 0 4 := Classical.byContradiction (fun t => c3093 h h4 t h24 _x34 h21 h16 h0 h26 h10 h15 h23 _x29)
  have h28 : ¬ p true 0 3 := fun t => c557 h h27 t _x29 h16 h20 h23
  have h29 : ¬ p true 0 1 := fun t => c7297 h t h27 h12 h21 h20 h17 h11 h3 _x29 h0
  exact c950 h h29 h28 h4 _x27 h10 h24 _x34 h26
theorem c10640 (_x2 : p false 0 2) (_x21 : p false 5 6) (_x7 : ¬ p false 1 2) (_x20 : p false 4 6) (_x11 : ¬ p false 1 6) (_x9 : p false 1 4) (_x1 : ¬ p false 0 1) (_x12 : ¬ p false 2 3) (_x18 : ¬ p false 3 6) (_x17 : ¬ p false 3 5) (_x14 : p false 2 5) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p false 1 5 := fun t => c450 h _x6 _x2 _x14 t _x9 _x20
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c1222 h _x1 _x7 h0 _x11 _x12 t _x17 _x18)
  have h2 : p false 0 3 := Classical.byContradiction (fun t => c1224 h _x1 _x7 h0 _x11 t _x12 _x17 _x18)
  exact c656 h h2 _x2 _x14 _x21 _x20 h1
theorem c10641 (_x36 : p true 2 6) (_x25 : ¬ p true 0 4) (_x30 : p true 1 4) (_x35 : ¬ p true 2 5) (_x23 : p true 0 2) (_x42 : ¬ p true 5 6) (_x41 : ¬ p true 4 6) (_x22 : p true 0 1) (_x39 : p true 3 6) (_x38 : p true 3 5) (_x34 : ¬ p true 2 4) (_x26 : ¬ p true 0 5) : False := by
  have h0 : ¬ p true 3 4 := fun t => c173 h _x23 _x22 _x30 t _x39 _x36
  have h1 : ¬ p true 1 5 := fun t => c293 h _x23 _x22 t _x38 _x39 _x36
  exact c1795 h _x25 _x34 h0 _x41 _x26 h1 _x35 _x42
theorem c10642 (_x15 : p false 2 6) (_x19 : p false 4 5) (_x7 : ¬ p false 1 2) (_x9 : p false 1 4) (_x1 : ¬ p false 0 1) (_x12 : ¬ p false 2 3) (_x18 : ¬ p false 3 6) (_x17 : ¬ p false 3 5) (_x14 : p false 2 5) (_x13 : p false 2 4) (_x6 : p false 0 6) (_x5 : p false 0 5) : False := by
  have h0 : ¬ p false 1 6 := fun t => c496 h _x6 _x5 _x14 _x13 _x9 t
  have h1 : ¬ p false 1 5 := fun t => c492 h _x6 _x5 t _x9 _x13 _x15
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c1222 h _x1 _x7 h1 h0 _x12 t _x17 _x18)
  have h3 : p false 0 3 := Classical.byContradiction (fun t => c1224 h _x1 _x7 h1 h0 t _x12 _x17 _x18)
  exact c686 h _x6 h3 h2 _x19 _x14 _x15
theorem c10643 (_x30 : p true 1 4) (_x36 : p true 2 6) (_x23 : p true 0 2) (_x42 : ¬ p true 5 6) (_x41 : ¬ p true 4 6) (_x32 : p true 1 6) (_x22 : p true 0 1) (_x33 : p true 2 3) (_x39 : p true 3 6) (_x38 : p true 3 5) (_x34 : ¬ p true 2 4) (_x26 : ¬ p true 0 5) : False := by
  have h0 : ¬ p true 2 5 := fun t => c305 h _x23 _x22 _x32 _x39 _x38 t
  have h1 : ¬ p true 0 4 := fun t => c209 h t _x23 _x33 _x39 _x32 _x30
  exact c10641 h _x36 h1 _x30 h0 _x23 _x42 _x41 _x22 _x39 _x38 _x34 _x26
theorem c10644 (_x36 : p true 2 6) (_x23 : p true 0 2) (_x42 : ¬ p true 5 6) (_x41 : ¬ p true 4 6) (_x32 : p true 1 6) (_x22 : p true 0 1) (_x33 : p true 2 3) (_x39 : p true 3 6) (_x38 : p true 3 5) (_x34 : ¬ p true 2 4) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 2 5 := fun t => c305 h _x23 _x22 _x32 _x39 _x38 t
  have h1 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h2 : ¬ p true 1 5 := fun t => c293 h _x23 _x22 t _x38 _x39 _x36
  have h3 : ¬ p true 1 4 := fun t => c10643 h t _x36 _x23 _x42 _x41 _x32 _x22 _x33 _x39 _x38 _x34 h1
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c1805 h t h3 _x34 _x41 h1 h2 h0 _x42)
  have h5 : p true 3 4 := Classical.byContradiction (fun t => c1790 h h3 _x34 t _x41 h1 h2 h0 _x42)
  exact c219 h h4 _x23 _x36 _x32 _x29 h5
theorem c10645 (_x15 : p false 2 6) (_x20 : p false 4 6) (_x9 : p false 1 4) (_x1 : ¬ p false 0 1) (_x12 : ¬ p false 2 3) (_x18 : ¬ p false 3 6) (_x17 : ¬ p false 3 5) (_x14 : p false 2 5) (_x13 : p false 2 4) (_x6 : p false 0 6) (_x5 : p false 0 5) : False := by
  have h0 : ¬ p false 1 2 := fun t => c494 h _x6 _x5 _x14 t _x9 _x20
  have h1 : ¬ p false 1 6 := fun t => c496 h _x6 _x5 _x14 _x13 _x9 t
  have h2 : ¬ p false 1 5 := fun t => c492 h _x6 _x5 t _x9 _x13 _x15
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c1222 h _x1 h0 h2 h1 _x12 t _x17 _x18)
  have h4 : p false 0 3 := Classical.byContradiction (fun t => c1224 h _x1 h0 h2 h1 t _x12 _x17 _x18)
  exact c688 h _x5 h4 h3 _x20 _x15 _x14
theorem c10646 (_x42 : ¬ p true 5 6) (_x41 : ¬ p true 4 6) (_x1 : ¬ p false 0 1) (_x12 : ¬ p false 2 3) (_x18 : ¬ p false 3 6) (_x17 : ¬ p false 3 5) (_x14 : p false 2 5) (_x34 : ¬ p true 2 4) (_x6 : p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h0)
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h3 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h4 : p false 1 4 := Classical.byContradiction (fun t => c8000 h _x1 h0 h3 _x29 t _x17)
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h6 : ¬ p false 2 6 := fun t => c10645 h t h5 h4 _x1 _x12 _x18 _x17 _x14 h2 _x6 h1
  have h7 : p true 2 6 := Classical.byContradiction (fun t => c15 h h6 t)
  have h8 : ¬ p false 1 2 := fun t => c494 h _x6 h1 _x14 t h4 h5
  have h9 : ¬ p false 1 6 := fun t => c496 h _x6 h1 _x14 h2 h4 t
  have h10 : p true 1 6 := Classical.byContradiction (fun t => c11 h h9 t)
  have h11 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h12 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h13 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h14 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h15 : ¬ p true 0 2 := fun t => c10644 h h7 t _x42 _x41 h10 h11 h12 h3 h13 _x34 _x29
  have h16 : ¬ p false 0 2 := fun t => c10640 h t h14 h8 h5 h9 h4 _x1 _x12 _x18 _x17 _x14 _x6
  exact c2 h h16 h15
theorem c10648 (_x30 : p true 1 4) (_x42 : p true 5 6) (_x36 : p true 2 6) (_x28 : p true 1 2) (_x41 : ¬ p true 4 6) (_x22 : p true 0 1) (_x38 : p true 3 5) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 3 := fun t => c273 h t _x22 _x28 _x36 _x42 _x38
  have h1 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h0)
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c10611 h t _x34 _x27 _x29)
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h4 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h4)
  have h6 : ¬ p true 4 5 := fun t => c4194 h _x28 h3 _x30 t _x29 _x36 h2 _x38 h5 h1
  exact c7928 h _x36 _x27 h4 _x22 _x41 _x42 h6 _x34 _x28 _x29 _x30 _x38
theorem c10649 (_x41 : ¬ p true 4 6) (_x1 : ¬ p false 0 1) (_x12 : ¬ p false 2 3) (_x17 : ¬ p false 3 5) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 5 := Classical.byContradiction (fun t => c10611 h t _x34 _x27 _x29)
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h3 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h5 : ¬ p false 3 6 := fun t => c10639 h t _x17 _x34 _x27 _x29
  have h6 : p true 3 6 := Classical.byContradiction (fun t => c18 h h5 t)
  have h7 : p false 1 4 := Classical.byContradiction (fun t => c8000 h _x1 h3 h6 _x29 t _x17)
  have h8 : ¬ p false 1 6 := fun t => c496 h h2 h4 h0 h1 h7 t
  have h9 : p true 1 6 := Classical.byContradiction (fun t => c11 h h8 t)
  have h10 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h11 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h12 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h13 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h14 : ¬ p false 1 2 := fun t => c494 h h2 h4 h0 t h7 h13
  have h15 : p true 1 2 := Classical.byContradiction (fun t => c7 h h14 t)
  have h16 : ¬ p false 2 6 := fun t => c10645 h t h13 h7 _x1 _x12 h5 _x17 h0 h1 h2 h4
  have h17 : p true 2 6 := Classical.byContradiction (fun t => c15 h h16 t)
  have h18 : p true 5 6 := Classical.byContradiction (fun t => c10646 h t _x41 _x1 _x12 h5 _x17 h0 _x34 h2 _x29)
  have h19 : ¬ p true 0 3 := fun t => c273 h t h10 h15 h17 h18 h12
  have h20 : ¬ p true 0 2 := fun t => c309 h t h10 h9 h18 h12 h11
  have h21 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h19)
  have h22 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h20)
  have h23 : ¬ p false 1 5 := fun t => c8861 h h0 h1 h21 h15 h2 h22 t h13 _x29
  have h24 : p true 1 5 := Classical.byContradiction (fun t => c10 h h23 t)
  have h25 : ¬ p true 1 4 := fun t => c10648 h t h18 h17 h15 _x41 h10 h12 _x34 _x27 _x29
  have h26 : p true 4 5 := Classical.byContradiction (fun t => c1039 h h20 h19 h3 _x27 h25 _x34 t _x41)
  have h27 : p true 3 4 := Classical.byContradiction (fun t => c3938 h h11 h25 h15 _x34 _x41 h24 t _x29 h18 h12 h6 h17)
  exact c861 h h9 h24 h26 h27 h11 h17
theorem c10650 (_x23 : p true 0 2) (_x36 : p true 2 6) (_x25 : ¬ p true 0 4) (_x42 : ¬ p true 5 6) (_x41 : p true 4 6) (_x32 : p true 1 6) (_x22 : p true 0 1) (_x33 : p true 2 3) (_x39 : p true 3 6) (_x38 : p true 3 5) (_x34 : ¬ p true 2 4) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h1 : ¬ p true 3 4 := fun t => c161 h _x23 _x22 _x29 t _x41 _x36
  have h2 : ¬ p true 1 4 := fun t => c177 h _x23 _x22 t _x41 _x39 _x33
  have h3 : ¬ p true 2 5 := fun t => c305 h _x23 _x22 _x32 _x39 _x38 t
  have h4 : ¬ p true 1 5 := fun t => c293 h _x23 _x22 t _x38 _x39 _x36
  exact c1810 h _x25 h2 _x34 h1 h0 h4 h3 _x42
theorem c10651 (_x7 : ¬ p false 1 2) (_x42 : ¬ p true 5 6) (_x41 : p true 4 6) (_x1 : ¬ p false 0 1) (_x12 : ¬ p false 2 3) (_x18 : ¬ p false 3 6) (_x17 : ¬ p false 3 5) (_x14 : p false 2 5) (_x34 : ¬ p true 2 4) (_x6 : p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h5 : p false 1 4 := Classical.byContradiction (fun t => c8000 h _x1 h2 h4 _x29 t _x17)
  have h6 : ¬ p false 1 6 := fun t => c496 h _x6 h3 _x14 h1 h5 t
  have h7 : p true 1 6 := Classical.byContradiction (fun t => c11 h h6 t)
  have h8 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h9 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h10 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h11 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h12 : ¬ p true 4 5 := fun t => c747 h h7 h11 h9 h10 t _x41
  have h13 : ¬ p true 0 4 := fun t => c145 h t h8 h11 h9 h4 _x41
  have h14 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h12)
  have h15 : ¬ p false 2 6 := fun t => c10642 h t h14 _x7 h5 _x1 _x12 _x18 _x17 _x14 h1 _x6 h3
  have h16 : p true 2 6 := Classical.byContradiction (fun t => c15 h h15 t)
  have h17 : ¬ p true 0 2 := fun t => c10650 h t h16 h13 _x42 _x41 h7 h8 h9 h4 h10 _x34 _x29
  have h18 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h17)
  have h19 : ¬ p false 1 5 := fun t => c442 h _x6 h18 h1 h5 t h0
  have h20 : p false 3 4 := Classical.byContradiction (fun t => c1222 h _x1 _x7 h19 h6 _x12 t _x17 _x18)
  have h21 : p false 0 3 := Classical.byContradiction (fun t => c1224 h _x1 _x7 h19 h6 t _x12 _x17 _x18)
  exact c682 h _x6 h21 h20 h1 _x14 h0
theorem c10652 (_x42 : ¬ p true 5 6) (_x41 : p true 4 6) (_x1 : ¬ p false 0 1) (_x12 : ¬ p false 2 3) (_x18 : ¬ p false 3 6) (_x17 : ¬ p false 3 5) (_x14 : p false 2 5) (_x34 : ¬ p true 2 4) (_x6 : p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h3 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h4 : p false 1 4 := Classical.byContradiction (fun t => c8000 h _x1 h1 h3 _x29 t _x17)
  have h5 : ¬ p false 1 6 := fun t => c496 h _x6 h2 _x14 h0 h4 t
  have h6 : p true 1 6 := Classical.byContradiction (fun t => c11 h h5 t)
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h8 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h9 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h10 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h11 : p false 1 2 := Classical.byContradiction (fun t => c10651 h t _x42 _x41 _x1 _x12 _x18 _x17 _x14 _x34 _x6 _x29)
  have h12 : ¬ p false 0 4 := fun t => c466 h _x6 t h4 h11 _x14 h10
  have h13 : p true 0 4 := Classical.byContradiction (fun t => c4 h h12 t)
  have h14 : ¬ p true 2 6 := fun t => c157 h h13 h7 _x29 h8 t _x41
  have h15 : ¬ p true 1 5 := fun t => c529 h h13 h7 t h9 h3 _x41
  have h16 : ¬ p true 4 5 := fun t => c541 h h13 h7 h6 h3 h9 t
  have h17 : ¬ p true 1 2 := fun t => c145 h h13 h7 t h8 h3 _x41
  have h18 : ¬ p true 0 2 := fun t => c205 h h13 t h8 _x29 h6 _x41
  exact c7997 h h16 h15 h13 _x42 h14 h7 h18 h1 h3 h17 h0 _x6
theorem c10653 (_x7 : ¬ p false 1 2) (_x1 : ¬ p false 0 1) (_x12 : ¬ p false 2 3) (_x17 : ¬ p false 3 5) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c10611 h t _x34 _x27 _x29)
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h4 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h4)
  have h6 : ¬ p false 3 6 := fun t => c10639 h t _x17 _x34 _x27 _x29
  have h7 : p true 3 6 := Classical.byContradiction (fun t => c18 h h6 t)
  have h8 : p false 1 4 := Classical.byContradiction (fun t => c8000 h _x1 h4 h7 _x29 t _x17)
  have h9 : ¬ p false 1 6 := fun t => c496 h h3 h5 h1 h2 h8 t
  have h10 : p true 1 6 := Classical.byContradiction (fun t => c11 h h9 t)
  have h11 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h12 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h13 : p true 4 6 := Classical.byContradiction (fun t => c10649 h t _x1 _x12 _x17 _x34 _x27 _x29)
  have h14 : p true 5 6 := Classical.byContradiction (fun t => c10652 h t h13 _x1 _x12 h6 _x17 h1 _x34 h3 _x29)
  have h15 : ¬ p true 0 2 := fun t => c309 h t h12 h10 h14 h11 h0
  have h16 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h15)
  have h17 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h18 : ¬ p true 4 5 := fun t => c747 h h10 h17 h0 h11 t h13
  have h19 : ¬ p true 1 4 := fun t => c749 h t h17 h0 h11 h14 h13
  have h20 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h18)
  have h21 : ¬ p false 2 6 := fun t => c10642 h t h20 _x7 h8 _x1 _x12 h6 _x17 h1 h2 h3 h5
  have h22 : p true 2 6 := Classical.byContradiction (fun t => c15 h h21 t)
  have h23 : ¬ p true 0 3 := fun t => c273 h t h12 h17 h22 h14 h11
  have h24 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h23)
  have h25 : p true 3 4 := Classical.byContradiction (fun t => c1041 h h15 h23 h4 _x27 h19 _x34 t h18)
  have h26 : ¬ p false 1 3 := fun t => c110 h h5 h24 t h8 h2 h1
  have h27 : ¬ p true 1 5 := fun t => c783 h t h17 h22 h13 h25 h11
  have h28 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h27)
  have h29 : ¬ p false 5 6 := fun t => c442 h h3 h16 h2 h8 h28 t
  have h30 : ¬ p false 3 4 := fun t => c100 h h24 h16 h1 h28 h8 t
  have h31 : ¬ p false 4 6 := fun t => c8861 h h1 h2 h24 h17 h3 h16 h28 t _x29
  exact c1712 h h26 _x12 h30 _x17 h9 h21 h31 h29
theorem c10654 (_x15 : p false 2 6) (_x7 : p false 1 2) (_x2 : p false 0 2) (_x42 : p true 5 6) (_x41 : p true 4 6) (_x9 : p false 1 4) (_x22 : p true 0 1) (_x39 : p true 3 6) (_x38 : p true 3 5) (_x13 : p false 2 4) (_x6 : p false 0 6) (_x5 : p false 0 5) : False := by
  have h0 : ¬ p false 1 5 := fun t => c492 h _x6 _x5 t _x9 _x13 _x15
  have h1 : ¬ p false 4 5 := fun t => c498 h _x6 _x5 t _x9 _x7 _x15
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c10 h h0 t)
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c19 h h1 t)
  have h4 : ¬ p false 3 4 := fun t => c10556 h t _x41 _x2 h3 h2 _x15 _x22 _x9 _x7 _x6
  have h5 : ¬ p true 3 4 := fun t => c2332 h t _x38 _x42 _x41 h3 _x39
  exact c16 h h4 h5
theorem c10656 (_x3 : p false 0 3) (_x15 : ¬ p false 2 6) (_x21 : ¬ p false 5 6) (_x20 : ¬ p false 4 6) (_x7 : p false 1 2) (_x11 : ¬ p false 1 6) (_x9 : p false 1 4) (_x12 : ¬ p false 2 3) (_x17 : ¬ p false 3 5) (_x14 : p false 2 5) (_x13 : p false 2 4) (_x5 : p false 0 5) : False := by
  have h0 : ¬ p false 3 4 := fun t => c122 h _x5 _x3 t _x9 _x7 _x14
  have h1 : ¬ p false 1 3 := fun t => c110 h _x5 _x3 t _x9 _x13 _x14
  exact c1712 h h1 _x12 h0 _x17 _x11 _x15 _x20 _x21
theorem c10657 (_x1 : ¬ p false 0 1) (_x12 : ¬ p false 2 3) (_x17 : ¬ p false 3 5) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h1 : ¬ p false 3 6 := fun t => c10639 h t _x17 _x34 _x27 _x29
  have h2 : p true 3 6 := Classical.byContradiction (fun t => c18 h h1 t)
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h4 : p false 2 5 := Classical.byContradiction (fun t => c10611 h t _x34 _x27 _x29)
  have h5 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h7 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h7)
  have h9 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h10 : p false 1 4 := Classical.byContradiction (fun t => c8000 h _x1 h7 h2 _x29 t _x17)
  have h11 : ¬ p false 1 6 := fun t => c496 h h6 h8 h4 h5 h10 t
  have h12 : p true 1 6 := Classical.byContradiction (fun t => c11 h h11 t)
  have h13 : p true 4 6 := Classical.byContradiction (fun t => c10649 h t _x1 _x12 _x17 _x34 _x27 _x29)
  have h14 : p true 5 6 := Classical.byContradiction (fun t => c10652 h t h13 _x1 _x12 h1 _x17 h4 _x34 h6 _x29)
  have h15 : ¬ p true 0 2 := fun t => c309 h t h9 h12 h14 h3 h0
  have h16 : ¬ p true 0 4 := fun t => c509 h t h9 _x29 h3 h14 h13
  have h17 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h15)
  have h18 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h16)
  have h19 : p false 1 2 := Classical.byContradiction (fun t => c10653 h t _x1 _x12 _x17 _x34 _x27 _x29)
  have h20 : ¬ p false 4 6 := fun t => c494 h h6 h8 h4 h19 h10 t
  have h21 : ¬ p false 5 6 := fun t => c466 h h6 h18 h10 h19 h4 t
  have h22 : ¬ p false 2 6 := fun t => c10654 h t h19 h17 h14 h13 h10 h9 h2 h3 h5 h6 h8
  have h23 : ¬ p false 0 3 := fun t => c10656 h t h22 h21 h20 h19 h11 h10 _x12 _x17 h4 h5 h8
  have h24 : p false 3 4 := Classical.byContradiction (fun t => c1717 h h23 _x12 t _x17 h11 h22 h20 h21)
  have h25 : p false 1 3 := Classical.byContradiction (fun t => c1727 h h23 t _x12 _x17 h11 h22 h20 h21)
  exact c138 h h8 h18 h24 h25 h19 h4
theorem c10658 (_x41 : ¬ p true 4 6) (_x1 : p false 0 1) (_x33 : p true 2 3) (_x39 : p true 3 6) (_x17 : ¬ p false 3 5) (_x14 : p false 2 5) (_x34 : ¬ p true 2 4) (_x6 : p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h5 : p false 1 4 := Classical.byContradiction (fun t => c7978 h _x41 h2 _x39 _x29 t _x17)
  have h6 : ¬ p false 1 2 := fun t => c494 h _x6 h3 _x14 t h5 h4
  have h7 : ¬ p false 1 5 := fun t => c406 h _x6 _x1 t _x14 h1 h4
  have h8 : ¬ p false 1 6 := fun t => c422 h h3 _x1 t h4 h1 _x14
  have h9 : ¬ p false 5 6 := fun t => c394 h _x6 _x1 h5 h1 _x14 t
  have h10 : ¬ p true 3 4 := fun t => c10617 h _x41 _x1 _x33 h5 t h0 _x14 _x34 _x6 _x29
  have h11 : ¬ p false 2 6 := fun t => c402 h h3 _x1 h5 h4 t _x14
  have h12 : p true 1 2 := Classical.byContradiction (fun t => c7 h h6 t)
  have h13 : p true 1 5 := Classical.byContradiction (fun t => c10 h h7 t)
  have h14 : p true 1 6 := Classical.byContradiction (fun t => c11 h h8 t)
  have h15 : p true 5 6 := Classical.byContradiction (fun t => c21 h h9 t)
  have h16 : p true 2 6 := Classical.byContradiction (fun t => c15 h h11 t)
  have h17 : p true 4 5 := Classical.byContradiction (fun t => c3946 h _x29 h16 _x41 h13 _x34 h12 t h10 h15 h0 _x39 _x33)
  have h18 : p true 1 4 := Classical.byContradiction (fun t => c3938 h _x33 t h12 _x34 _x41 h13 h10 _x29 h15 h0 _x39 h16)
  exact c845 h h14 h18 h17 h0 _x33 h16
theorem c10659 (_x22 : p true 0 1) (_x15 : ¬ p false 2 6) (_x28 : p true 1 2) (_x42 : p true 5 6) (_x32 : p true 1 6) (_x41 : p true 4 6) (_x1 : p false 0 1) (_x33 : p true 2 3) (_x38 : p true 3 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h1 : ¬ p true 0 3 := fun t => c273 h t _x22 _x28 h0 _x42 _x38
  have h2 : ¬ p true 0 2 := fun t => c309 h t _x22 _x32 _x42 _x38 _x33
  have h3 : ¬ p true 0 4 := fun t => c509 h t _x22 _x29 _x38 _x42 _x41
  have h4 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h1)
  have h5 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h2)
  have h6 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h3)
  exact c4875 h _x15 h6 h4 h5 _x1
theorem c10660 (_x31 : p true 1 5) (_x22 : ¬ p true 0 1) (_x36 : p true 2 6) (_x30 : ¬ p true 1 4) (_x40 : ¬ p true 4 5) (_x28 : p true 1 2) (_x32 : p true 1 6) (_x41 : p true 4 6) (_x38 : p true 3 5) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x26 : ¬ p true 0 5) : False := by
  have h0 : ¬ p true 3 4 := fun t => c783 h _x31 _x28 _x36 _x41 t _x38
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c1046 h _x22 t _x26 _x27 _x30 _x34 h0 _x40)
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c3528 h _x26 t _x22 _x40 _x30 _x31 h0 _x38 _x34 _x36 _x28)
  exact c341 h h1 h2 _x36 _x32 _x31 _x38
theorem c10661 (_x3 : p false 0 3) (_x20 : ¬ p false 4 6) (_x10 : p false 1 5) (_x15 : ¬ p false 2 6) (_x21 : ¬ p false 5 6) (_x11 : ¬ p false 1 6) (_x9 : p false 1 4) (_x1 : p false 0 1) (_x12 : ¬ p false 2 3) (_x17 : ¬ p false 3 5) (_x14 : p false 2 5) (_x13 : p false 2 4) (_x5 : p false 0 5) : False := by
  have h0 : ¬ p false 1 3 := fun t => c110 h _x5 _x3 t _x9 _x13 _x14
  have h1 : ¬ p false 3 4 := fun t => c60 h _x3 _x1 _x10 _x14 _x13 t
  exact c1712 h h0 _x12 h1 _x17 _x11 _x15 _x20 _x21
theorem c10662 (_x20 : ¬ p false 4 6) (_x10 : p false 1 5) (_x5 : p false 0 5) (_x15 : ¬ p false 2 6) (_x21 : ¬ p false 5 6) (_x11 : ¬ p false 1 6) (_x9 : p false 1 4) (_x1 : p false 0 1) (_x12 : ¬ p false 2 3) (_x17 : ¬ p false 3 5) (_x14 : p false 2 5) (_x13 : p false 2 4) : False := by
  have h0 : ¬ p false 0 3 := fun t => c10661 h t _x20 _x10 _x15 _x21 _x11 _x9 _x1 _x12 _x17 _x14 _x13 _x5
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c1717 h h0 _x12 t _x17 _x11 _x15 _x20 _x21)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c1727 h h0 t _x12 _x17 _x11 _x15 _x20 _x21)
  exact c38 h _x5 _x1 h2 h1 _x13 _x14
theorem c10663 (_x28 : p true 1 2) (_x9 : p false 1 4) (_x12 : ¬ p false 2 3) (_x17 : ¬ p false 3 5) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c10657 h t _x12 _x17 _x34 _x27 _x29)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c10611 h t _x34 _x27 _x29)
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h4 : ¬ p false 5 6 := fun t => c394 h h1 h0 _x9 h3 h2 t
  have h5 : p true 5 6 := Classical.byContradiction (fun t => c21 h h4 t)
  have h6 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h6)
  have h8 : ¬ p false 1 6 := fun t => c496 h h1 h7 h2 h3 _x9 t
  have h9 : p true 1 6 := Classical.byContradiction (fun t => c11 h h8 t)
  have h10 : ¬ p false 3 6 := fun t => c10639 h t _x17 _x34 _x27 _x29
  have h11 : p true 3 6 := Classical.byContradiction (fun t => c18 h h10 t)
  have h12 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h13 : p true 4 6 := Classical.byContradiction (fun t => c10658 h t h0 h12 h11 _x17 h2 _x34 h1 _x29)
  have h14 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h15 : ¬ p true 4 5 := fun t => c747 h h9 _x28 h12 h14 t h13
  have h16 : ¬ p true 1 4 := fun t => c749 h t _x28 h12 h14 h5 h13
  have h17 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h15)
  have h18 : ¬ p false 2 6 := fun t => c398 h h1 h0 _x9 h17 h2 t
  have h19 : p true 2 6 := Classical.byContradiction (fun t => c15 h h18 t)
  have h20 : ¬ p true 0 1 := fun t => c10659 h t h18 _x28 h5 h9 h13 h0 h12 h14 _x29
  have h21 : ¬ p true 1 5 := fun t => c10660 h t h20 h19 h16 h15 _x28 h9 h13 h14 _x34 _x27 h6
  have h22 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h21)
  have h23 : ¬ p false 4 6 := fun t => c406 h h1 h0 h22 h2 h3 t
  exact c10662 h h23 h22 h7 h18 h4 h8 _x9 h0 _x12 _x17 h2 h3
theorem c10664 (_x22 : p true 0 1) (_x7 : p false 1 2) (_x9 : p false 1 4) (_x41 : p true 4 6) (_x1 : p false 0 1) (_x12 : ¬ p false 2 3) (_x39 : p true 3 6) (_x17 : ¬ p false 3 5) (_x14 : p false 2 5) (_x13 : p false 2 4) (_x6 : p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h0)
  have h2 : ¬ p false 4 6 := fun t => c494 h _x6 h1 _x14 _x7 _x9 t
  have h3 : ¬ p false 5 6 := fun t => c394 h _x6 _x1 _x9 _x13 _x14 t
  have h4 : p true 5 6 := Classical.byContradiction (fun t => c21 h h3 t)
  have h5 : ¬ p false 1 6 := fun t => c496 h _x6 h1 _x14 _x13 _x9 t
  have h6 : p true 1 6 := Classical.byContradiction (fun t => c11 h h5 t)
  have h7 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h8 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h9 : ¬ p true 0 2 := fun t => c309 h t _x22 h6 h4 h8 h7
  have h10 : ¬ p true 0 4 := fun t => c509 h t _x22 _x29 h8 h4 _x41
  have h11 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h9)
  have h12 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h10)
  have h13 : ¬ p false 0 3 := fun t => c4881 h h12 t _x1 h11
  have h14 : ¬ p false 2 6 := fun t => c10654 h t _x7 h11 h4 _x41 _x9 _x22 _x39 h8 _x13 _x6 h1
  have h15 : p false 3 4 := Classical.byContradiction (fun t => c1717 h h13 _x12 t _x17 h5 h14 h2 h3)
  have h16 : p false 1 3 := Classical.byContradiction (fun t => c1727 h h13 t _x12 _x17 h5 h14 h2 h3)
  exact c38 h h1 _x1 h16 h15 _x13 _x14
theorem c10665 (_x15 : p false 2 6) (_x22 : ¬ p true 0 1) (_x28 : ¬ p true 1 2) (_x9 : p false 1 4) (_x41 : p true 4 6) (_x1 : p false 0 1) (_x33 : p true 2 3) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c10611 h t _x34 _x27 _x29)
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h3 : ¬ p false 5 6 := fun t => c394 h h0 _x1 _x9 h2 h1 t
  have h4 : p true 5 6 := Classical.byContradiction (fun t => c21 h h3 t)
  have h5 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h5)
  have h7 : ¬ p false 1 6 := fun t => c496 h h0 h6 h1 h2 _x9 t
  have h8 : p true 1 6 := Classical.byContradiction (fun t => c11 h h7 t)
  have h9 : ¬ p false 4 5 := fun t => c398 h h0 _x1 _x9 t h1 _x15
  have h10 : ¬ p false 1 5 := fun t => c492 h h0 h6 t _x9 h2 _x15
  have h11 : p true 4 5 := Classical.byContradiction (fun t => c19 h h9 t)
  have h12 : p true 1 5 := Classical.byContradiction (fun t => c10 h h10 t)
  have h13 : ¬ p true 2 5 := fun t => c795 h h8 _x29 _x33 t h11 _x41
  have h14 : ¬ p true 2 6 := fun t => c799 h h12 _x29 _x33 t _x41 h11
  have h15 : p true 0 3 := Classical.byContradiction (fun t => c948 h _x22 t h5 _x27 _x28 _x34 h13 h14)
  have h16 : p true 0 4 := Classical.byContradiction (fun t => c943 h _x22 t h5 _x27 _x28 _x34 h13 h14)
  exact c557 h h16 h15 _x29 h12 h4 _x41
theorem c10666 (_x9 : p false 1 4) (_x12 : ¬ p false 2 3) (_x17 : ¬ p false 3 5) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c10611 h t _x34 _x27 _x29)
  have h2 : ¬ p false 3 6 := fun t => c10639 h t _x17 _x34 _x27 _x29
  have h3 : p true 3 6 := Classical.byContradiction (fun t => c18 h h2 t)
  have h4 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h5 : p false 0 1 := Classical.byContradiction (fun t => c10657 h t _x12 _x17 _x34 _x27 _x29)
  have h6 : p true 4 6 := Classical.byContradiction (fun t => c10658 h t h5 h4 h3 _x17 h1 _x34 h0 _x29)
  have h7 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h8 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h8)
  have h10 : ¬ p false 1 6 := fun t => c496 h h0 h9 h1 h7 _x9 t
  have h11 : ¬ p false 5 6 := fun t => c394 h h0 h5 _x9 h7 h1 t
  have h12 : ¬ p true 1 2 := fun t => c10663 h t _x9 _x12 _x17 _x34 _x27 _x29
  have h13 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h12)
  have h14 : ¬ p false 4 6 := fun t => c494 h h0 h9 h1 h13 _x9 t
  have h15 : ¬ p true 0 1 := fun t => c10664 h t h13 _x9 h6 h5 _x12 h3 _x17 h1 h7 h0 _x29
  have h16 : ¬ p false 2 6 := fun t => c10665 h t h15 h12 _x9 h6 h5 h4 _x34 _x27 _x29
  have h17 : ¬ p false 0 3 := fun t => c10656 h t h16 h11 h14 h13 h10 _x9 _x12 _x17 h1 h7 h9
  have h18 : p false 3 4 := Classical.byContradiction (fun t => c1717 h h17 _x12 t _x17 h10 h16 h14 h11)
  have h19 : p false 1 3 := Classical.byContradiction (fun t => c1727 h h17 t _x12 _x17 h10 h16 h14 h11)
  exact c38 h h9 h5 h19 h18 h7 h1
theorem c10667 (_x32 : p true 1 6) (_x22 : p true 0 1) (_x40 : p true 4 5) (_x12 : ¬ p false 2 3) (_x17 : ¬ p false 3 5) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 1 4 := fun t => c10666 h t _x12 _x17 _x34 _x27 _x29
  have h1 : ¬ p true 1 2 := fun t => c7932 h t _x29 h0 _x17
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c9 h h0 t)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h4 : p false 2 5 := Classical.byContradiction (fun t => c10611 h t _x34 _x27 _x29)
  have h5 : ¬ p false 3 6 := fun t => c10639 h t _x17 _x34 _x27 _x29
  have h6 : p true 3 6 := Classical.byContradiction (fun t => c18 h h5 t)
  have h7 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h8 : p false 0 1 := Classical.byContradiction (fun t => c10657 h t _x12 _x17 _x34 _x27 _x29)
  have h9 : p true 4 6 := Classical.byContradiction (fun t => c10658 h t h8 h7 h6 _x17 h4 _x34 h3 _x29)
  have h10 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h11 : ¬ p true 2 5 := fun t => c795 h _x32 _x29 h7 t _x40 h9
  have h12 : ¬ p true 2 6 := fun t => c845 h _x32 h2 _x40 h10 h7 t
  have h13 : ¬ p true 0 3 := fun t => c545 h t _x22 _x32 h9 _x40 h10
  have h14 : ¬ p true 0 4 := fun t => c541 h t _x22 _x32 h6 h10 _x40
  exact c3242 h h14 _x27 h13 h1 h10 h6 _x34 h2 h12 h9 h11
theorem c10668 (_x11 : p false 1 6) (_x21 : p false 5 6) (_x2 : p false 0 2) (_x7 : p false 1 2) (_x9 : ¬ p false 1 4) (_x1 : p false 0 1) (_x12 : ¬ p false 2 3) (_x18 : ¬ p false 3 6) (_x17 : ¬ p false 3 5) (_x14 : p false 2 5) (_x13 : p false 2 4) (_x6 : p false 0 6) (_x5 : p false 0 5) : False := by
  have h0 : ¬ p false 4 5 := fun t => c382 h _x6 _x1 _x7 _x13 t _x21
  have h1 : ¬ p false 4 6 := fun t => c384 h _x5 _x1 _x7 _x13 t _x21
  have h2 : ¬ p false 0 4 := fun t => c476 h _x5 t _x13 _x7 _x11 _x21
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c6124 h _x13 _x11 _x21 h1 t _x5 _x18 _x1 _x14 _x12 _x2 _x17)
  exact c6924 h h3 _x7 h1 _x5 _x21 _x2 _x6 h0 _x9 _x14 _x11 h2
theorem c10669 (_x21 : p false 5 6) (_x12 : ¬ p false 2 3) (_x17 : ¬ p false 3 5) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 3 6 := fun t => c10639 h t _x17 _x34 _x27 _x29
  have h1 : p true 3 6 := Classical.byContradiction (fun t => c18 h h0 t)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h3 : ¬ p false 1 4 := fun t => c10666 h t _x12 _x17 _x34 _x27 _x29
  have h4 : ¬ p true 0 2 := fun t => c7943 h t h2 h1 _x29 h3 _x17
  have h5 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h4)
  have h6 : ¬ p true 1 2 := fun t => c7932 h t _x29 h3 _x17
  have h7 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h6)
  have h8 : p true 1 4 := Classical.byContradiction (fun t => c9 h h3 t)
  have h9 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h10 : p false 2 5 := Classical.byContradiction (fun t => c10611 h t _x34 _x27 _x29)
  have h11 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h12 : p false 0 1 := Classical.byContradiction (fun t => c10657 h t _x12 _x17 _x34 _x27 _x29)
  have h13 : p true 4 6 := Classical.byContradiction (fun t => c10658 h t h12 h11 h1 _x17 h10 _x34 h9 _x29)
  have h14 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h15 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h16 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h17 : ¬ p false 4 6 := fun t => c384 h h16 h12 h7 h15 t _x21
  have h18 : ¬ p false 4 5 := fun t => c382 h h9 h12 h7 h15 t _x21
  have h19 : p true 4 5 := Classical.byContradiction (fun t => c19 h h18 t)
  have h20 : ¬ p false 1 6 := fun t => c10668 h t _x21 h5 h7 h3 h12 _x12 h0 _x17 h10 h15 h9 h16
  have h21 : p true 1 6 := Classical.byContradiction (fun t => c11 h h20 t)
  have h22 : ¬ p true 2 5 := fun t => c795 h h21 _x29 h11 t h19 h13
  have h23 : ¬ p true 2 6 := fun t => c845 h h21 h8 h19 h14 h11 t
  have h24 : ¬ p true 0 1 := fun t => c10667 h h21 t h19 _x12 _x17 _x34 _x27 _x29
  have h25 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h23)
  have h26 : p true 0 3 := Classical.byContradiction (fun t => c948 h h24 t h2 _x27 h6 _x34 h22 h23)
  have h27 : p true 0 4 := Classical.byContradiction (fun t => c943 h h24 t h2 _x27 h6 _x34 h22 h23)
  have h28 : ¬ p true 1 5 := fun t => c573 h h27 h26 h14 t h21 h13
  have h29 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h28)
  have h30 : ¬ p false 0 4 := fun t => c414 h t h12 h29 _x21 h25 h15
  exact c10513 h _x17 h29 h16 h5 h30 h17 _x21 h18 h25 h3 h7 _x12
theorem c10670 (_x12 : ¬ p false 2 3) (_x17 : ¬ p false 3 5) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 3 6 := fun t => c10639 h t _x17 _x34 _x27 _x29
  have h1 : p true 3 6 := Classical.byContradiction (fun t => c18 h h0 t)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c10611 h t _x34 _x27 _x29)
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h6 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h7 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h8 : p false 0 1 := Classical.byContradiction (fun t => c10657 h t _x12 _x17 _x34 _x27 _x29)
  have h9 : p true 4 6 := Classical.byContradiction (fun t => c10658 h t h8 h7 h1 _x17 h3 _x34 h5 _x29)
  have h10 : ¬ p false 1 4 := fun t => c10666 h t _x12 _x17 _x34 _x27 _x29
  have h11 : p true 1 4 := Classical.byContradiction (fun t => c9 h h10 t)
  have h12 : ¬ p true 1 2 := fun t => c7932 h t _x29 h10 _x17
  have h13 : ¬ p true 0 2 := fun t => c7943 h t h6 h1 _x29 h10 _x17
  have h14 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h13)
  have h15 : ¬ p false 5 6 := fun t => c10669 h t _x12 _x17 _x34 _x27 _x29
  have h16 : p true 5 6 := Classical.byContradiction (fun t => c21 h h15 t)
  have h17 : ¬ p false 1 5 := fun t => c8011 h t h16 h6 h1 _x29 h10 _x17
  have h18 : ¬ p true 2 5 := fun t => c797 h h11 _x29 h7 t h16 h9
  have h19 : p true 0 4 := Classical.byContradiction (fun t => c8009 h t h16 h8 h9 h14 h6 h1 h12 h4 _x29 h11 _x17)
  have h20 : p true 1 5 := Classical.byContradiction (fun t => c10 h h17 t)
  have h21 : ¬ p true 0 3 := fun t => c557 h h19 t _x29 h20 h16 h9
  have h22 : ¬ p true 0 1 := fun t => c509 h h19 t _x29 h2 h16 h9
  have h23 : ¬ p true 2 6 := fun t => c847 h h20 h11 h9 t h7 h2
  exact c948 h h22 h21 h6 _x27 h12 _x34 h18 h23
theorem c10671 (_x20 : p false 4 6) (_x1 : ¬ p false 0 1) (_x17 : ¬ p false 3 5) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 5 := Classical.byContradiction (fun t => c10611 h t _x34 _x27 _x29)
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h3 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h5 : ¬ p false 3 6 := fun t => c10639 h t _x17 _x34 _x27 _x29
  have h6 : p true 3 6 := Classical.byContradiction (fun t => c18 h h5 t)
  have h7 : p false 1 4 := Classical.byContradiction (fun t => c8000 h _x1 h3 h6 _x29 t _x17)
  have h8 : ¬ p false 1 6 := fun t => c496 h h2 h4 h0 h1 h7 t
  have h9 : p true 1 6 := Classical.byContradiction (fun t => c11 h h8 t)
  have h10 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h11 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h12 : p false 2 3 := Classical.byContradiction (fun t => c10670 h t _x17 _x34 _x27 _x29)
  have h13 : ¬ p true 0 2 := fun t => c5792 h h12 _x29 h11 t
  have h14 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h13)
  have h15 : ¬ p false 1 2 := fun t => c494 h h2 h4 h0 t h7 _x20
  have h16 : ¬ p false 3 4 := fun t => c730 h h2 h4 h0 h12 t _x20
  have h17 : ¬ p false 1 5 := fun t => c450 h h2 h14 h0 t h7 _x20
  have h18 : p true 1 2 := Classical.byContradiction (fun t => c7 h h15 t)
  have h19 : p true 3 4 := Classical.byContradiction (fun t => c16 h h16 t)
  have h20 : p false 0 3 := Classical.byContradiction (fun t => c1223 h _x1 h15 h17 h8 t h16 _x17 h5)
  have h21 : ¬ p false 4 5 := fun t => c674 h h2 h20 h12 h0 t _x20
  have h22 : ¬ p false 5 6 := fun t => c672 h h4 h20 h12 h1 _x20 t
  have h23 : p true 4 5 := Classical.byContradiction (fun t => c19 h h21 t)
  have h24 : p true 5 6 := Classical.byContradiction (fun t => c21 h h22 t)
  have h25 : ¬ p true 2 6 := fun t => c789 h _x29 h18 t h24 h23 h19
  have h26 : ¬ p true 0 4 := fun t => c513 h t h10 _x29 h6 h24 h23
  have h27 : ¬ p true 2 5 := fun t => c771 h h9 h18 t h23 h19 h6
  have h28 : ¬ p true 2 3 := fun t => c743 h h9 h18 t h19 h23 h24
  have h29 : ¬ p true 0 3 := fun t => c549 h t h10 h9 h24 h23 h19
  exact c937 h h29 h26 h3 _x27 h28 _x34 h27 h25
theorem c10672 (_x21 : p false 5 6) (_x1 : ¬ p false 0 1) (_x17 : ¬ p false 3 5) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 4 6 := fun t => c10671 h t _x1 _x17 _x34 _x27 _x29
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c20 h h0 t)
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c10611 h t _x34 _x27 _x29)
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h5 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h5)
  have h7 : ¬ p false 3 6 := fun t => c10639 h t _x17 _x34 _x27 _x29
  have h8 : p true 3 6 := Classical.byContradiction (fun t => c18 h h7 t)
  have h9 : p false 1 4 := Classical.byContradiction (fun t => c8000 h _x1 h5 h8 _x29 t _x17)
  have h10 : ¬ p false 1 6 := fun t => c496 h h4 h6 h2 h3 h9 t
  have h11 : p true 1 6 := Classical.byContradiction (fun t => c11 h h10 t)
  have h12 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h13 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h14 : p false 2 3 := Classical.byContradiction (fun t => c10670 h t _x17 _x34 _x27 _x29)
  have h15 : ¬ p true 0 2 := fun t => c5792 h h14 _x29 h13 t
  have h16 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h15)
  have h17 : ¬ p false 1 5 := fun t => c442 h h4 h16 h3 h9 t _x21
  have h18 : p true 1 5 := Classical.byContradiction (fun t => c10 h h17 t)
  have h19 : ¬ p true 0 4 := fun t => c529 h t h12 h18 h13 h8 h1
  have h20 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h19)
  have h21 : ¬ p false 3 4 := fun t => c714 h h4 h20 t h14 h2 _x21
  have h22 : ¬ p false 1 2 := fun t => c466 h h4 h20 h9 t h2 _x21
  have h23 : p true 3 4 := Classical.byContradiction (fun t => c16 h h21 t)
  have h24 : p false 0 3 := Classical.byContradiction (fun t => c1223 h _x1 h22 h17 h10 t h21 _x17 h7)
  have h25 : p true 1 2 := Classical.byContradiction (fun t => c7 h h22 t)
  have h26 : ¬ p true 2 5 := fun t => c767 h h11 h25 t h13 h23 h1
  have h27 : ¬ p false 4 5 := fun t => c670 h h4 h24 h14 h3 t _x21
  have h28 : ¬ p true 2 6 := fun t => c783 h h18 h25 t h1 h23 h13
  have h29 : p true 4 5 := Classical.byContradiction (fun t => c19 h h27 t)
  have h30 : ¬ p true 2 3 := fun t => c747 h h11 h25 t h13 h29 h1
  exact c2205 h h12 h30 h26 h18 _x34 h19 _x27 _x29 h28 h8 h29 h1
theorem c10673 (_x15 : p false 2 6) (_x19 : p false 4 5) (_x33 : p true 2 3) (_x28 : p true 1 2) (_x42 : p true 5 6) (_x41 : p true 4 6) (_x9 : p false 1 4) (_x12 : p false 2 3) (_x13 : p false 2 4) (_x6 : p false 0 6) (_x5 : p false 0 5) : False := by
  have h0 : ¬ p false 1 5 := fun t => c492 h _x6 _x5 t _x9 _x13 _x15
  have h1 : ¬ p false 3 4 := fun t => c740 h _x6 _x5 _x19 t _x12 _x15
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c10 h h0 t)
  have h3 : p true 3 4 := Classical.byContradiction (fun t => c16 h h1 t)
  exact c745 h h2 _x28 _x33 h3 _x41 _x42
theorem c10674 (_x15 : ¬ p false 2 6) (_x7 : ¬ p false 1 2) (_x8 : ¬ p false 1 3) (_x21 : ¬ p false 5 6) (_x20 : ¬ p false 4 6) (_x9 : p false 1 4) (_x1 : ¬ p false 0 1) (_x12 : p false 2 3) (_x18 : ¬ p false 3 6) (_x38 : p true 3 5) (_x13 : p false 2 4) (_x5 : p false 0 5) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h4 : p false 1 5 := Classical.byContradiction (fun t => c1377 h _x1 _x7 _x8 t _x15 _x18 _x20 _x21)
  have h5 : ¬ p true 0 3 := fun t => c273 h t h2 h0 h3 h1 _x38
  have h6 : ¬ p false 0 3 := fun t => c118 h _x5 t _x12 _x13 _x9 h4
  exact c3 h h6 h5
theorem c10675 (_x33 : p true 2 3) (_x15 : p false 2 6) (_x28 : p true 1 2) (_x42 : p true 5 6) (_x41 : p true 4 6) (_x32 : p true 1 6) (_x9 : p false 1 4) (_x12 : p false 2 3) (_x38 : p true 3 5) (_x13 : p false 2 4) (_x6 : p false 0 6) (_x5 : p false 0 5) : False := by
  have h0 : ¬ p true 4 5 := fun t => c747 h _x32 _x28 _x33 _x38 t _x41
  have h1 : ¬ p false 4 5 := fun t => c10673 h _x15 t _x33 _x28 _x42 _x41 _x9 _x12 _x13 _x6 _x5
  exact c19 h h1 h0
theorem c10676 (_x37 : p true 3 4) (_x33 : ¬ p true 2 3) (_x31 : p true 1 5) (_x28 : p true 1 2) (_x25 : ¬ p true 0 4) (_x42 : p true 5 6) (_x41 : p true 4 6) (_x32 : p true 1 6) (_x22 : p true 0 1) (_x38 : p true 3 5) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x26 : ¬ p true 0 5) : False := by
  have h0 : ¬ p true 2 5 := fun t => c767 h _x32 _x28 t _x38 _x37 _x41
  have h1 : ¬ p true 2 6 := fun t => c783 h _x31 _x28 t _x41 _x37 _x38
  have h2 : ¬ p true 0 3 := fun t => c537 h t _x22 _x31 _x42 _x41 _x37
  exact c937 h h2 _x25 _x26 _x27 _x33 _x34 h0 h1
theorem c10677 (_x7 : ¬ p false 1 2) (_x1 : ¬ p false 0 1) (_x17 : ¬ p false 3 5) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 5 := Classical.byContradiction (fun t => c10611 h t _x34 _x27 _x29)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h3 : p false 2 3 := Classical.byContradiction (fun t => c10670 h t _x17 _x34 _x27 _x29)
  have h4 : ¬ p false 3 6 := fun t => c10639 h t _x17 _x34 _x27 _x29
  have h5 : p true 3 6 := Classical.byContradiction (fun t => c18 h h4 t)
  have h6 : p false 1 4 := Classical.byContradiction (fun t => c8000 h _x1 h1 h5 _x29 t _x17)
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h8 : ¬ p false 4 6 := fun t => c10671 h t _x1 _x17 _x34 _x27 _x29
  have h9 : p true 4 6 := Classical.byContradiction (fun t => c20 h h8 t)
  have h10 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h11 : ¬ p false 5 6 := fun t => c10672 h t _x1 _x17 _x34 _x27 _x29
  have h12 : p true 5 6 := Classical.byContradiction (fun t => c21 h h11 t)
  have h13 : ¬ p true 0 4 := fun t => c509 h t h10 _x29 h7 h12 h9
  have h14 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h13)
  have h15 : ¬ p false 1 3 := fun t => c132 h h2 h14 h6 t h3 h0
  have h16 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h17 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h18 : ¬ p false 1 6 := fun t => c496 h h17 h2 h0 h16 h6 t
  have h19 : p true 1 6 := Classical.byContradiction (fun t => c11 h h18 t)
  have h20 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h21 : p false 2 6 := Classical.byContradiction (fun t => c10674 h t _x7 h15 h11 h8 h6 _x1 h3 h4 h7 h16 h2)
  have h22 : ¬ p false 1 5 := fun t => c492 h h17 h2 t h6 h16 h21
  have h23 : p true 1 5 := Classical.byContradiction (fun t => c10 h h22 t)
  have h24 : ¬ p true 2 3 := fun t => c10675 h t h21 h20 h12 h9 h19 h6 h3 h7 h16 h17 h2
  have h25 : ¬ p true 3 4 := fun t => c10676 h t h24 h23 h20 h13 h12 h9 h19 h10 h7 _x34 _x27 h1
  have h26 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h25)
  have h27 : ¬ p false 4 5 := fun t => c740 h h17 h2 t h26 h3 h21
  have h28 : p true 4 5 := Classical.byContradiction (fun t => c19 h h27 t)
  have h29 : ¬ p true 2 5 := fun t => c773 h _x29 h20 t h28 h9 h5
  have h30 : ¬ p true 2 6 := fun t => c785 h _x29 h20 t h9 h28 h7
  exact c2205 h h10 h24 h29 h23 _x34 h13 _x27 _x29 h30 h5 h28 h9
theorem c10678 (_x28 : p true 1 2) (_x36 : p true 2 6) (_x7 : p false 1 2) (_x42 : p true 5 6) (_x41 : p true 4 6) (_x9 : p false 1 4) (_x22 : p true 0 1) (_x12 : p false 2 3) (_x38 : p true 3 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h0)
  have h2 : ¬ p true 4 5 := fun t => c785 h _x29 _x28 _x36 _x41 t _x38
  have h3 : ¬ p true 0 3 := fun t => c273 h t _x22 _x28 _x36 _x42 _x38
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h2)
  have h5 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h3)
  exact c114 h h1 h5 _x12 _x7 _x9 h4
theorem c10679 (_x3 : ¬ p false 0 3) (_x33 : p true 2 3) (_x15 : ¬ p false 2 6) (_x8 : ¬ p false 1 3) (_x21 : ¬ p false 5 6) (_x20 : ¬ p false 4 6) (_x11 : ¬ p false 1 6) (_x9 : p false 1 4) (_x22 : p true 0 1) (_x2 : p false 0 2) (_x12 : p false 2 3) (_x17 : ¬ p false 3 5) (_x5 : p false 0 5) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h1 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h2 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c1722 h _x3 _x8 t _x17 _x11 _x15 _x20 _x21)
  have h4 : ¬ p true 1 5 := fun t => c295 h h2 _x22 t h1 h0 _x33
  have h5 : ¬ p false 1 5 := fun t => c86 h _x5 _x2 _x12 h3 _x9 t
  exact c10 h h5 h4
theorem c10680 (_x3 : p false 0 3) (_x7 : p false 1 2) (_x42 : p true 5 6) (_x41 : p true 4 6) (_x9 : p false 1 4) (_x12 : p false 2 3) (_x39 : p true 3 6) (_x38 : p true 3 5) (_x14 : p false 2 5) (_x27 : ¬ p true 0 6) (_x5 : p false 0 5) : False := by
  have h0 : ¬ p false 3 4 := fun t => c122 h _x5 _x3 t _x9 _x7 _x14
  have h1 : ¬ p false 4 5 := fun t => c114 h _x5 _x3 _x12 _x7 _x9 t
  have h2 : p true 3 4 := Classical.byContradiction (fun t => c16 h h0 t)
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c19 h h1 t)
  exact c2314 h _x27 h2 _x38 _x39 h3 _x41 _x42
theorem c10681 (_x1 : ¬ p false 0 1) (_x17 : ¬ p false 3 5) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : p false 2 3 := Classical.byContradiction (fun t => c10670 h t _x17 _x34 _x27 _x29)
  have h2 : ¬ p true 0 2 := fun t => c5792 h h1 _x29 h0 t
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h2)
  have h4 : ¬ p false 3 6 := fun t => c10639 h t _x17 _x34 _x27 _x29
  have h5 : p true 3 6 := Classical.byContradiction (fun t => c18 h h4 t)
  have h6 : p false 2 5 := Classical.byContradiction (fun t => c10611 h t _x34 _x27 _x29)
  have h7 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h9 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h10 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h9)
  have h11 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h12 : p false 1 4 := Classical.byContradiction (fun t => c8000 h _x1 h9 h5 _x29 t _x17)
  have h13 : ¬ p false 1 6 := fun t => c496 h h8 h10 h6 h7 h12 t
  have h14 : p true 1 6 := Classical.byContradiction (fun t => c11 h h13 t)
  have h15 : ¬ p false 4 6 := fun t => c10671 h t _x1 _x17 _x34 _x27 _x29
  have h16 : p true 4 6 := Classical.byContradiction (fun t => c20 h h15 t)
  have h17 : ¬ p false 5 6 := fun t => c10672 h t _x1 _x17 _x34 _x27 _x29
  have h18 : p true 5 6 := Classical.byContradiction (fun t => c21 h h17 t)
  have h19 : ¬ p true 0 4 := fun t => c509 h t h11 _x29 h0 h18 h16
  have h20 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h19)
  have h21 : ¬ p false 1 3 := fun t => c132 h h10 h20 h12 t h1 h6
  have h22 : p false 1 2 := Classical.byContradiction (fun t => c10677 h t _x1 _x17 _x34 _x27 _x29)
  have h23 : ¬ p false 2 6 := fun t => c10654 h t h22 h3 h18 h16 h12 h11 h5 h0 h7 h8 h10
  have h24 : p true 2 6 := Classical.byContradiction (fun t => c15 h h23 t)
  have h25 : ¬ p true 1 2 := fun t => c10678 h t h24 h22 h18 h16 h12 h11 h1 h0 _x29
  have h26 : ¬ p false 0 3 := fun t => c10680 h t h22 h18 h16 h12 h1 h5 h0 h6 _x27 h10
  have h27 : p true 0 3 := Classical.byContradiction (fun t => c3 h h26 t)
  have h28 : p false 3 4 := Classical.byContradiction (fun t => c1722 h h26 h21 t _x17 h13 h23 h15 h17)
  have h29 : ¬ p true 2 3 := fun t => c10679 h h26 t h23 h21 h17 h15 h13 h12 h11 h3 h1 _x17 h10
  have h30 : ¬ p true 4 5 := fun t => c545 h h27 h11 h14 h16 t h0
  have h31 : ¬ p true 1 4 := fun t => c525 h h27 h11 t h16 h18 h0
  have h32 : ¬ p true 2 5 := fun t => c301 h h27 h11 h14 h24 t h0
  have h33 : ¬ p false 1 5 := fun t => c86 h h10 h3 h1 h28 h12 t
  have h34 : p true 3 4 := Classical.byContradiction (fun t => c1511 h h2 h25 h29 h32 h19 h31 t h30)
  have h35 : p true 1 5 := Classical.byContradiction (fun t => c10 h h33 t)
  exact c537 h h27 h11 h35 h18 h16 h34
theorem c10682 (_x41 : ¬ p true 4 6) (_x37 : p true 3 4) (_x9 : p false 1 4) (_x1 : p false 0 1) (_x23 : ¬ p true 0 2) (_x39 : p true 3 6) (_x38 : p true 3 5) (_x14 : p false 2 5) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x26 : ¬ p true 0 5) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h2 : ¬ p false 5 6 := fun t => c394 h h0 _x1 _x9 h1 _x14 t
  have h3 : p true 5 6 := Classical.byContradiction (fun t => c21 h h2 t)
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h6 : ¬ p false 1 2 := fun t => c494 h h0 h4 _x14 t _x9 h5
  have h7 : ¬ p false 1 5 := fun t => c406 h h0 _x1 t _x14 h1 h5
  have h8 : ¬ p false 2 6 := fun t => c402 h h4 _x1 _x9 h5 t _x14
  have h9 : p true 1 2 := Classical.byContradiction (fun t => c7 h h6 t)
  have h10 : p true 1 5 := Classical.byContradiction (fun t => c10 h h7 t)
  have h11 : p true 2 6 := Classical.byContradiction (fun t => c15 h h8 t)
  have h12 : ¬ p true 1 4 := fun t => c787 h t h9 h11 h3 _x38 _x37
  have h13 : ¬ p true 4 5 := fun t => c779 h h10 h9 h11 _x39 _x37 t
  have h14 : p true 0 1 := Classical.byContradiction (fun t => c1049 h t _x23 _x26 _x27 h12 _x34 h13 _x41)
  have h15 : p true 0 3 := Classical.byContradiction (fun t => c1039 h _x23 t _x26 _x27 h12 _x34 h13 _x41)
  exact c273 h h15 h14 h9 h11 h3 _x38
theorem c10683 (_x9 : p false 1 4) (_x1 : p false 0 1) (_x23 : ¬ p true 0 2) (_x12 : p false 2 3) (_x39 : p true 3 6) (_x17 : ¬ p false 3 5) (_x14 : p false 2 5) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x26 : ¬ p true 0 5) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h4 : ¬ p false 1 6 := fun t => c496 h h2 h3 _x14 h1 _x9 t
  have h5 : ¬ p false 5 6 := fun t => c394 h h2 _x1 _x9 h1 _x14 t
  have h6 : ¬ p false 3 4 := fun t => c50 h h3 _x1 _x9 t _x12 _x14
  have h7 : p true 5 6 := Classical.byContradiction (fun t => c21 h h5 t)
  have h8 : p true 3 4 := Classical.byContradiction (fun t => c16 h h6 t)
  have h9 : p true 4 6 := Classical.byContradiction (fun t => c10682 h t h8 _x9 _x1 _x23 _x39 h0 _x14 _x34 _x27 _x26)
  have h10 : ¬ p false 1 3 := fun t => c3881 h t h1 _x39 _x12 h0 h9 h7 _x14 h3 _x1
  have h11 : ¬ p true 4 5 := fun t => c2314 h _x27 h8 h0 _x39 t h9 h7
  have h12 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h11)
  have h13 : ¬ p false 0 3 := fun t => c54 h t _x1 _x9 h12 _x14 _x12
  have h14 : ¬ p false 2 6 := fun t => c398 h h2 _x1 _x9 h12 _x14 t
  have h15 : p true 2 6 := Classical.byContradiction (fun t => c15 h h14 t)
  have h16 : p false 4 6 := Classical.byContradiction (fun t => c1722 h h13 h10 h6 _x17 h4 h14 t h5)
  have h17 : ¬ p false 1 2 := fun t => c494 h h2 h3 _x14 t _x9 h16
  have h18 : ¬ p false 1 5 := fun t => c406 h h2 _x1 t _x14 h1 h16
  have h19 : p true 1 2 := Classical.byContradiction (fun t => c7 h h17 t)
  have h20 : p true 1 5 := Classical.byContradiction (fun t => c10 h h18 t)
  exact c783 h h20 h19 h15 h9 h8 h0
theorem c10684 (_x22 : p true 0 1) (_x32 : p true 1 6) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x1 : p false 0 1) (_x2 : p false 0 2) (_x39 : p true 3 6) (_x38 : p true 3 5) (_x6 : p false 0 6) (_x5 : p false 0 5) : False := by
  have h0 : ¬ p true 0 3 := fun t => c545 h t _x22 _x32 _x41 _x40 _x38
  have h1 : ¬ p true 0 4 := fun t => c541 h t _x22 _x32 _x39 _x38 _x40
  have h2 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h0)
  have h3 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h1)
  exact c3932 h _x41 _x6 _x5 h3 h2 _x2 _x1
theorem c10685 (_x10 : p false 1 5) (_x37 : p true 3 4) (_x15 : p false 2 6) (_x19 : ¬ p false 4 5) (_x20 : ¬ p false 4 6) (_x21 : p false 5 6) (_x9 : ¬ p false 1 4) (_x1 : p false 0 1) (_x12 : p false 2 3) (_x18 : ¬ p false 3 6) (_x17 : ¬ p false 3 5) (_x14 : p false 2 5) (_x13 : p false 2 4) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p false 1 3 := fun t => c274 h _x6 _x1 t _x12 _x14 _x21
  have h1 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : ¬ p false 0 3 := fun t => c5785 h _x10 _x6 _x1 _x15 h1 _x13 _x14 _x37 t _x12 h2
  have h4 : ¬ p false 0 4 := fun t => c414 h t _x1 _x10 _x21 _x15 _x13
  exact c1624 h h3 h0 _x17 _x18 h4 _x9 _x19 _x20
theorem c10686 (_x36 : ¬ p true 2 6) (_x21 : p false 5 6) (_x17 : ¬ p false 3 5) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h0)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h4 : ¬ p false 3 6 := fun t => c10639 h t _x17 _x34 _x27 _x29
  have h5 : p true 3 6 := Classical.byContradiction (fun t => c18 h h4 t)
  have h6 : p false 2 3 := Classical.byContradiction (fun t => c10670 h t _x17 _x34 _x27 _x29)
  have h7 : ¬ p true 0 2 := fun t => c5792 h h6 _x29 h3 t
  have h8 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h7)
  have h9 : p false 0 1 := Classical.byContradiction (fun t => c10681 h t _x17 _x34 _x27 _x29)
  have h10 : p false 2 5 := Classical.byContradiction (fun t => c10611 h t _x34 _x27 _x29)
  have h11 : ¬ p false 1 4 := fun t => c10683 h t h9 h7 h6 h5 _x17 h10 _x34 _x27 h0
  have h12 : p true 4 6 := Classical.byContradiction (fun t => c7978 h t h0 h5 _x29 h11 _x17)
  have h13 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h14 : ¬ p true 1 2 := fun t => c7932 h t _x29 h11 _x17
  have h15 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h14)
  have h16 : ¬ p false 4 5 := fun t => c382 h h2 h9 h15 h13 t _x21
  have h17 : p true 4 5 := Classical.byContradiction (fun t => c19 h h16 t)
  have h18 : ¬ p false 1 3 := fun t => c274 h h2 h9 t h6 h10 _x21
  have h19 : ¬ p false 4 6 := fun t => c384 h h1 h9 h15 h13 t _x21
  have h20 : ¬ p false 1 6 := fun t => c10603 h t h18 h16 h19 _x17 h4 _x21 h11 h15 h6 h13 h1
  have h21 : p true 1 6 := Classical.byContradiction (fun t => c11 h h20 t)
  have h22 : ¬ p true 0 1 := fun t => c10684 h t h21 h17 h12 h9 h8 h5 h3 h2 h1
  have h23 : p true 1 4 := Classical.byContradiction (fun t => c9 h h11 t)
  have h24 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h25 : ¬ p false 3 4 := fun t => c10600 h _x21 h18 h24 h4 _x17 h16 h19 t h11 h6 h13 h1
  have h26 : p true 3 4 := Classical.byContradiction (fun t => c16 h h25 t)
  have h27 : ¬ p false 1 5 := fun t => c10685 h t h26 h24 h16 h19 _x21 h11 h9 h6 h4 _x17 h10 h13 h2
  have h28 : p true 1 5 := Classical.byContradiction (fun t => c10 h h27 t)
  have h29 : p true 2 5 := Classical.byContradiction (fun t => c3247 h h3 h21 _x29 h5 h26 h28 _x34 h23 h17 _x36 h12 t)
  have h30 : ¬ p true 2 3 := fun t => c795 h h21 _x29 t h29 h17 h12
  have h31 : p true 0 4 := Classical.byContradiction (fun t => c3093 h h0 t h30 _x34 h21 h28 h3 _x36 h14 h17 h12 _x29)
  have h32 : p true 0 3 := Classical.byContradiction (fun t => c2167 h h30 _x34 h0 t h22 _x27 _x29 _x36 h5 h17 h12)
  exact c573 h h31 h32 h3 h28 h21 h12
theorem c10687 (_x21 : p false 5 6) (_x17 : ¬ p false 3 5) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c10611 h t _x34 _x27 _x29)
  have h2 : ¬ p false 3 6 := fun t => c10639 h t _x17 _x34 _x27 _x29
  have h3 : p true 3 6 := Classical.byContradiction (fun t => c18 h h2 t)
  have h4 : p false 2 3 := Classical.byContradiction (fun t => c10670 h t _x17 _x34 _x27 _x29)
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h6 : ¬ p true 0 2 := fun t => c5792 h h4 _x29 h5 t
  have h7 : p false 0 1 := Classical.byContradiction (fun t => c10681 h t _x17 _x34 _x27 _x29)
  have h8 : ¬ p false 1 4 := fun t => c10683 h t h7 h6 h4 h3 _x17 h1 _x34 _x27 h0
  have h9 : ¬ p true 1 2 := fun t => c7932 h t _x29 h8 _x17
  have h10 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h9)
  have h11 : p true 4 6 := Classical.byContradiction (fun t => c7978 h t h0 h3 _x29 h8 _x17)
  have h12 : p true 1 4 := Classical.byContradiction (fun t => c9 h h8 t)
  have h13 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h6)
  have h14 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h15 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h16 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h0)
  have h17 : ¬ p false 1 3 := fun t => c274 h h15 h7 t h4 h1 _x21
  have h18 : ¬ p false 4 6 := fun t => c384 h h16 h7 h10 h14 t _x21
  have h19 : ¬ p false 4 5 := fun t => c382 h h15 h7 h10 h14 t _x21
  have h20 : ¬ p false 1 6 := fun t => c10603 h t h17 h19 h18 _x17 h2 _x21 h8 h10 h4 h14 h16
  have h21 : p true 4 5 := Classical.byContradiction (fun t => c19 h h19 t)
  have h22 : p true 1 6 := Classical.byContradiction (fun t => c11 h h20 t)
  have h23 : ¬ p true 0 1 := fun t => c10684 h t h22 h21 h11 h7 h13 h3 h5 h15 h16
  have h24 : p true 2 6 := Classical.byContradiction (fun t => c10686 h t _x21 _x17 _x34 _x27 _x29)
  have h25 : ¬ p true 2 3 := fun t => c845 h h22 h12 h21 h5 t h24
  have h26 : ¬ p true 2 5 := fun t => c813 h h12 _x29 h5 t h24 h11
  have h27 : p true 0 4 := Classical.byContradiction (fun t => c946 h h23 t h0 _x27 h9 h25 _x34 h26)
  have h28 : p true 0 3 := Classical.byContradiction (fun t => c951 h h23 t h0 _x27 h9 h25 _x34 h26)
  have h29 : ¬ p true 1 5 := fun t => c573 h h27 h28 h5 t h22 h11
  have h30 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h29)
  have h31 : ¬ p false 0 3 := fun t => c354 h h15 t h4 h10 h30 _x21
  have h32 : ¬ p false 0 4 := fun t => c474 h h15 t h14 h10 h30 _x21
  exact c1624 h h31 h17 _x17 h2 h32 h8 h19 h18
theorem c10689 (_x19 : p false 4 5) (_x17 : ¬ p false 3 5) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : ¬ p false 3 6 := fun t => c10639 h t _x17 _x34 _x27 _x29
  have h2 : p true 3 6 := Classical.byContradiction (fun t => c18 h h1 t)
  have h3 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h4 : p false 2 5 := Classical.byContradiction (fun t => c10611 h t _x34 _x27 _x29)
  have h5 : p false 2 3 := Classical.byContradiction (fun t => c10670 h t _x17 _x34 _x27 _x29)
  have h6 : ¬ p true 0 2 := fun t => c5792 h h5 _x29 h0 t
  have h7 : p false 0 1 := Classical.byContradiction (fun t => c10681 h t _x17 _x34 _x27 _x29)
  have h8 : ¬ p false 1 4 := fun t => c10683 h t h7 h6 h5 h2 _x17 h4 _x34 _x27 h3
  have h9 : p true 4 6 := Classical.byContradiction (fun t => c7978 h t h3 h2 _x29 h8 _x17)
  have h10 : ¬ p false 5 6 := fun t => c10687 h t _x17 _x34 _x27 _x29
  have h11 : p true 5 6 := Classical.byContradiction (fun t => c21 h h10 t)
  have h12 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h6)
  have h13 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h14 : ¬ p true 1 2 := fun t => c7932 h t _x29 h8 _x17
  have h15 : p true 1 4 := Classical.byContradiction (fun t => c9 h h8 t)
  have h16 : p true 0 4 := Classical.byContradiction (fun t => c8009 h t h11 h7 h9 h12 h3 h2 h14 h13 _x29 h15 _x17)
  have h17 : ¬ p true 0 1 := fun t => c509 h h16 t _x29 h0 h11 h9
  have h18 : ¬ p false 1 5 := fun t => c8011 h t h11 h3 h2 _x29 h8 _x17
  have h19 : p true 1 5 := Classical.byContradiction (fun t => c10 h h18 t)
  have h20 : ¬ p true 0 3 := fun t => c585 h h16 t h2 h11 h19 h15
  have h21 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h14)
  have h22 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h23 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h24 : ¬ p false 3 4 := fun t => c22 h h23 h7 h21 h5 t _x19
  have h25 : ¬ p false 1 6 := fun t => c500 h h22 h23 _x19 h13 h21 t
  have h26 : p true 3 4 := Classical.byContradiction (fun t => c16 h h24 t)
  have h27 : p true 1 6 := Classical.byContradiction (fun t => c11 h h25 t)
  have h28 : ¬ p true 2 5 := fun t => c10605 h _x17 h2 h27 h11 h26 h7 h8 t _x34 _x29
  have h29 : p true 2 3 := Classical.byContradiction (fun t => c951 h h17 h20 h3 _x27 h14 t _x34 h28)
  have h30 : p true 2 6 := Classical.byContradiction (fun t => c948 h h17 h20 h3 _x27 h14 _x34 h28 t)
  exact c837 h h19 h15 h26 h29 h30 h11
theorem c10690 (_x17 : ¬ p false 3 5) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 5 := Classical.byContradiction (fun t => c10611 h t _x34 _x27 _x29)
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h4 : ¬ p false 3 6 := fun t => c10639 h t _x17 _x34 _x27 _x29
  have h5 : p true 3 6 := Classical.byContradiction (fun t => c18 h h4 t)
  have h6 : p false 2 3 := Classical.byContradiction (fun t => c10670 h t _x17 _x34 _x27 _x29)
  have h7 : ¬ p true 0 2 := fun t => c5792 h h6 _x29 h3 t
  have h8 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h7)
  have h9 : p false 0 1 := Classical.byContradiction (fun t => c10681 h t _x17 _x34 _x27 _x29)
  have h10 : ¬ p false 1 4 := fun t => c10683 h t h9 h7 h6 h5 _x17 h0 _x34 _x27 h2
  have h11 : p true 1 4 := Classical.byContradiction (fun t => c9 h h10 t)
  have h12 : ¬ p true 1 2 := fun t => c7932 h t _x29 h10 _x17
  have h13 : p true 4 6 := Classical.byContradiction (fun t => c7978 h t h2 h5 _x29 h10 _x17)
  have h14 : ¬ p false 5 6 := fun t => c10687 h t _x17 _x34 _x27 _x29
  have h15 : p true 5 6 := Classical.byContradiction (fun t => c21 h h14 t)
  have h16 : ¬ p false 1 5 := fun t => c8011 h t h15 h2 h5 _x29 h10 _x17
  have h17 : p true 0 4 := Classical.byContradiction (fun t => c8009 h t h15 h9 h13 h8 h2 h5 h12 h1 _x29 h11 _x17)
  have h18 : p true 1 5 := Classical.byContradiction (fun t => c10 h h16 t)
  have h19 : ¬ p true 0 3 := fun t => c585 h h17 t h5 h15 h18 h11
  have h20 : ¬ p true 0 1 := fun t => c509 h h17 t _x29 h3 h15 h13
  have h21 : ¬ p false 4 5 := fun t => c10689 h t _x17 _x34 _x27 _x29
  have h22 : p true 4 5 := Classical.byContradiction (fun t => c19 h h21 t)
  have h23 : p true 2 6 := Classical.byContradiction (fun t => c2290 h _x29 h18 h12 _x34 _x27 h11 t h5 h22 h13 h15)
  have h24 : ¬ p true 2 5 := fun t => c813 h h11 _x29 h3 t h23 h13
  have h25 : ¬ p true 2 3 := fun t => c847 h h18 h11 h13 h23 t h3
  exact c951 h h20 h19 h2 _x27 h12 h25 _x34 h24
theorem c10691 (_x39 : ¬ p true 3 6) (_x41 : ¬ p true 4 6) (_x9 : p false 1 4) (_x22 : p true 0 1) (_x33 : p true 2 3) (_x17 : p false 3 5) (_x14 : p false 2 5) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x26 : ¬ p true 0 5) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h2 : ¬ p false 0 3 := fun t => c690 h h0 t _x17 _x14 _x13 h1
  have h3 : p true 0 3 := Classical.byContradiction (fun t => c3 h h2 t)
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h5 : ¬ p false 1 2 := fun t => c494 h h0 h4 _x14 t _x9 h1
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h h5 t)
  have h7 : ¬ p false 1 6 := fun t => c496 h h0 h4 _x14 _x13 _x9 t
  have h8 : p true 1 6 := Classical.byContradiction (fun t => c11 h h7 t)
  have h9 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h10 : ¬ p false 3 4 := fun t => c732 h h0 h4 _x14 _x13 t h9
  have h11 : ¬ p false 0 4 := fun t => c710 h h0 t _x13 _x14 _x17 h9
  have h12 : ¬ p false 0 2 := fun t => c642 h h4 t _x13 h1 h9 _x17
  have h13 : p true 3 4 := Classical.byContradiction (fun t => c16 h h10 t)
  have h14 : p true 0 4 := Classical.byContradiction (fun t => c4 h h11 t)
  have h15 : p true 0 2 := Classical.byContradiction (fun t => c2 h h12 t)
  have h16 : ¬ p true 2 6 := fun t => c179 h h14 _x22 h8 t _x33 h13
  have h17 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h16)
  have h18 : ¬ p false 1 5 := fun t => c492 h h0 h4 t _x9 _x13 h17
  have h19 : p true 1 5 := Classical.byContradiction (fun t => c10 h h18 t)
  have h20 : ¬ p true 3 5 := fun t => c79 h h14 h15 h6 h19 t h13
  have h21 : ¬ p true 4 5 := fun t => c117 h h14 h3 _x33 h6 h19 t
  have h22 : ¬ p true 2 5 := fun t => c59 h h14 _x22 h19 t _x33 h13
  exact c1893 h _x26 h22 h20 h21 _x27 h16 _x39 _x41
theorem c10692 (_x18 : p false 3 6) (_x39 : p true 3 6) (_x28 : p true 1 2) (_x20 : p false 4 6) (_x32 : p true 1 6) (_x17 : p false 3 5) (_x14 : p false 2 5) (_x13 : p false 2 4) (_x6 : p false 0 6) (_x5 : p false 0 5) : False := by
  have h0 : ¬ p false 3 4 := fun t => c732 h _x6 _x5 _x14 _x13 t _x18
  have h1 : ¬ p false 0 4 := fun t => c710 h _x6 t _x13 _x14 _x17 _x18
  have h2 : ¬ p false 0 2 := fun t => c642 h _x5 t _x13 _x20 _x18 _x17
  have h3 : p true 3 4 := Classical.byContradiction (fun t => c16 h h0 t)
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c4 h h1 t)
  have h5 : p true 0 2 := Classical.byContradiction (fun t => c2 h h2 t)
  exact c199 h h4 h5 _x28 _x32 _x39 h3
theorem c10693 (_x15 : p false 2 6) (_x18 : ¬ p false 3 6) (_x3 : ¬ p false 0 3) (_x7 : ¬ p false 1 2) (_x11 : ¬ p false 1 6) (_x9 : p false 1 4) (_x1 : ¬ p false 0 1) (_x12 : ¬ p false 2 3) (_x17 : p false 3 5) (_x13 : p false 2 4) (_x6 : p false 0 6) (_x5 : p false 0 5) : False := by
  have h0 : ¬ p false 1 5 := fun t => c492 h _x6 _x5 t _x9 _x13 _x15
  have h1 : ¬ p false 3 4 := fun t => c736 h _x6 _x5 _x17 t _x13 _x15
  exact c1225 h _x1 _x7 h0 _x11 _x3 _x12 h1 _x18
theorem c10694 (_x2 : p false 0 2) (_x21 : p false 5 6) (_x18 : ¬ p false 3 6) (_x7 : ¬ p false 1 2) (_x20 : p false 4 6) (_x11 : ¬ p false 1 6) (_x9 : p false 1 4) (_x1 : ¬ p false 0 1) (_x12 : ¬ p false 2 3) (_x17 : p false 3 5) (_x14 : p false 2 5) (_x13 : p false 2 4) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p false 0 3 := fun t => c690 h _x6 t _x17 _x14 _x13 _x20
  have h1 : ¬ p false 3 4 := fun t => c634 h _x6 _x2 _x13 t _x17 _x21
  have h2 : ¬ p false 1 5 := fun t => c450 h _x6 _x2 _x14 t _x9 _x20
  exact c1225 h _x1 _x7 h2 _x11 h0 _x12 h1 _x18
theorem c10696 (_x25 : ¬ p true 0 4) (_x35 : ¬ p true 2 5) (_x38 : ¬ p true 3 5) (_x23 : p true 0 2) (_x42 : ¬ p true 5 6) (_x36 : p true 2 6) (_x39 : p true 3 6) (_x41 : ¬ p true 4 6) (_x22 : p true 0 1) (_x34 : ¬ p true 2 4) (_x26 : ¬ p true 0 5) : False := by
  have h0 : p true 3 4 := Classical.byContradiction (fun t => c1793 h _x25 _x34 t _x41 _x26 _x35 _x38 _x42)
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c1803 h _x25 t _x34 _x41 _x26 _x35 _x38 _x42)
  exact c173 h _x23 _x22 h1 h0 _x39 _x36
theorem c10697 (_x42 : ¬ p true 5 6) (_x39 : p true 3 6) (_x41 : ¬ p true 4 6) (_x9 : p false 1 4) (_x1 : ¬ p false 0 1) (_x12 : ¬ p false 2 3) (_x17 : p false 3 5) (_x14 : p false 2 5) (_x34 : ¬ p true 2 4) (_x6 : p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h0)
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h3 : ¬ p false 1 6 := fun t => c496 h _x6 h1 _x14 h2 _x9 t
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h5 : ¬ p false 1 2 := fun t => c494 h _x6 h1 _x14 t _x9 h4
  have h6 : ¬ p false 0 3 := fun t => c690 h _x6 t _x17 _x14 h2 h4
  have h7 : p true 1 6 := Classical.byContradiction (fun t => c11 h h3 t)
  have h8 : p true 1 2 := Classical.byContradiction (fun t => c7 h h5 t)
  have h9 : ¬ p false 3 6 := fun t => c10692 h t _x39 h8 h4 h7 _x17 _x14 h2 _x6 h1
  have h10 : ¬ p false 2 6 := fun t => c10693 h t h9 h6 h5 h3 _x9 _x1 _x12 _x17 h2 _x6 h1
  have h11 : p true 2 6 := Classical.byContradiction (fun t => c15 h h10 t)
  have h12 : p true 0 3 := Classical.byContradiction (fun t => c3 h h6 t)
  have h13 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h14 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h15 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h16 : ¬ p false 0 2 := fun t => c10694 h t h15 h9 h5 h4 h3 _x9 _x1 _x12 _x17 _x14 h2 _x6
  have h17 : p true 0 2 := Classical.byContradiction (fun t => c2 h h16 t)
  have h18 : ¬ p true 3 5 := fun t => c10644 h h11 h17 _x42 _x41 h7 h13 h14 _x39 t _x34 _x29
  have h19 : ¬ p true 2 5 := fun t => c10371 h h12 h7 h11 h17 h13 _x39 h8 h14 t _x34 _x29
  have h20 : p true 0 4 := Classical.byContradiction (fun t => c10696 h t h19 h18 h17 _x42 h11 _x39 _x41 h13 _x34 h0)
  have h21 : ¬ p true 3 4 := fun t => c219 h h20 h17 h11 h7 _x29 t
  have h22 : ¬ p true 1 4 := fun t => c241 h h20 h12 h14 h11 h7 t
  exact c1788 h h22 _x34 h21 _x41 h0 h19 h18 _x42
theorem c10698 (_x25 : ¬ p true 0 4) (_x23 : p true 0 2) (_x35 : ¬ p true 2 5) (_x31 : ¬ p true 1 5) (_x38 : ¬ p true 3 5) (_x36 : p true 2 6) (_x39 : p true 3 6) (_x41 : ¬ p true 4 6) (_x22 : p true 0 1) (_x34 : ¬ p true 2 4) (_x26 : ¬ p true 0 5) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c1806 h _x25 t _x34 _x41 _x26 _x31 _x35 _x38)
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c1796 h _x25 _x34 t _x41 _x26 _x31 _x35 _x38)
  exact c173 h _x23 _x22 h0 h1 _x39 _x36
theorem c10699 (_x41 : ¬ p true 4 6) (_x9 : p false 1 4) (_x1 : ¬ p false 0 1) (_x12 : ¬ p false 2 3) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 5 := Classical.byContradiction (fun t => c10611 h t _x34 _x27 _x29)
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h3 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h5 : ¬ p false 1 6 := fun t => c496 h h2 h4 h0 h1 _x9 t
  have h6 : p true 1 6 := Classical.byContradiction (fun t => c11 h h5 t)
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h8 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h9 : p false 3 5 := Classical.byContradiction (fun t => c10690 h t _x34 _x27 _x29)
  have h10 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h11 : ¬ p false 1 2 := fun t => c494 h h2 h4 h0 t _x9 h10
  have h12 : ¬ p false 0 3 := fun t => c690 h h2 t h9 h0 h1 h10
  have h13 : p true 1 2 := Classical.byContradiction (fun t => c7 h h11 t)
  have h14 : p true 0 3 := Classical.byContradiction (fun t => c3 h h12 t)
  have h15 : p true 3 6 := Classical.byContradiction (fun t => c10691 h t _x41 _x9 h7 h8 h9 h0 h1 _x27 h3)
  have h16 : ¬ p false 3 6 := fun t => c10692 h t h15 h13 h10 h6 h9 h0 h1 h2 h4
  have h17 : ¬ p false 2 6 := fun t => c10693 h t h16 h12 h11 h5 _x9 _x1 _x12 h9 h1 h2 h4
  have h18 : p true 2 6 := Classical.byContradiction (fun t => c15 h h17 t)
  have h19 : p true 5 6 := Classical.byContradiction (fun t => c10697 h t h15 _x41 _x9 _x1 _x12 h9 h0 _x34 h2 _x29)
  have h20 : ¬ p true 3 5 := fun t => c273 h h14 h7 h13 h18 h19 t
  have h21 : ¬ p true 1 5 := fun t => c295 h h14 h7 t h19 h18 h8
  have h22 : ¬ p true 2 5 := fun t => c269 h h14 h7 h13 t h19 h15
  have h23 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h21)
  have h24 : ¬ p false 0 2 := fun t => c450 h h2 t h0 h23 _x9 h10
  have h25 : p true 0 2 := Classical.byContradiction (fun t => c2 h h24 t)
  have h26 : p true 0 4 := Classical.byContradiction (fun t => c10698 h t h25 h22 h21 h20 h18 h15 _x41 h7 _x34 h3)
  have h27 : ¬ p true 3 4 := fun t => c219 h h26 h25 h18 h6 _x29 t
  have h28 : ¬ p true 1 4 := fun t => c241 h h26 h14 h8 h18 h6 t
  exact c1791 h h28 _x34 h27 _x41 h3 h21 h22 h20
theorem c10700 (_x18 : p false 3 6) (_x41 : p true 4 6) (_x9 : p false 1 4) (_x1 : ¬ p false 0 1) (_x33 : p true 2 3) (_x17 : p false 3 5) (_x14 : p false 2 5) (_x13 : p false 2 4) (_x6 : p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h0)
  have h2 : ¬ p false 1 6 := fun t => c496 h _x6 h1 _x14 _x13 _x9 t
  have h3 : p true 1 6 := Classical.byContradiction (fun t => c11 h h2 t)
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h5 : ¬ p false 3 4 := fun t => c732 h _x6 h1 _x14 _x13 t _x18
  have h6 : ¬ p false 0 4 := fun t => c710 h _x6 t _x13 _x14 _x17 _x18
  have h7 : p true 3 4 := Classical.byContradiction (fun t => c16 h h5 t)
  have h8 : p true 0 4 := Classical.byContradiction (fun t => c4 h h6 t)
  have h9 : ¬ p true 0 2 := fun t => c189 h t h4 h3 _x41 h7 _x33
  have h10 : ¬ p true 2 6 := fun t => c157 h h8 h4 _x29 _x33 t _x41
  have h11 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h9)
  have h12 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h10)
  have h13 : ¬ p false 4 5 := fun t => c638 h _x6 h11 _x13 t _x17 _x18
  have h14 : ¬ p false 1 3 := fun t => c210 h _x6 h11 _x13 _x9 t _x18
  have h15 : ¬ p false 4 6 := fun t => c642 h h1 h11 _x13 t _x18 _x17
  have h16 : ¬ p false 1 5 := fun t => c492 h _x6 h1 t _x9 _x13 h12
  exact c1268 h _x1 h14 h16 h2 h6 h5 h13 h15
theorem c10701 (_x38 : p true 3 5) (_x23 : p true 0 2) (_x36 : p true 2 6) (_x24 : p true 0 3) (_x28 : p true 1 2) (_x39 : p true 3 6) (_x41 : p true 4 6) (_x32 : p true 1 6) (_x22 : p true 0 1) (_x33 : p true 2 3) (_x34 : ¬ p true 2 4) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 4 := fun t => c145 h t _x22 _x28 _x33 _x39 _x41
  have h1 : ¬ p true 5 6 := fun t => c273 h _x24 _x22 _x28 _x36 t _x38
  exact c10650 h _x23 _x36 h0 h1 _x41 _x32 _x22 _x33 _x39 _x38 _x34 _x29
theorem c10702 (_x20 : p false 4 6) (_x41 : p true 4 6) (_x9 : p false 1 4) (_x1 : ¬ p false 0 1) (_x12 : ¬ p false 2 3) (_x17 : p false 3 5) (_x14 : p false 2 5) (_x34 : ¬ p true 2 4) (_x6 : p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h2 : ¬ p false 3 6 := fun t => c10700 h t _x41 _x9 _x1 h1 _x17 _x14 h0 _x6 _x29
  have h3 : p true 3 6 := Classical.byContradiction (fun t => c18 h h2 t)
  have h4 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h4)
  have h6 : ¬ p false 1 6 := fun t => c496 h _x6 h5 _x14 h0 _x9 t
  have h7 : p true 1 6 := Classical.byContradiction (fun t => c11 h h6 t)
  have h8 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h9 : ¬ p false 1 2 := fun t => c494 h _x6 h5 _x14 t _x9 _x20
  have h10 : ¬ p false 0 3 := fun t => c690 h _x6 t _x17 _x14 h0 _x20
  have h11 : p true 1 2 := Classical.byContradiction (fun t => c7 h h9 t)
  have h12 : p true 0 3 := Classical.byContradiction (fun t => c3 h h10 t)
  have h13 : ¬ p false 2 6 := fun t => c10693 h t h2 h10 h9 h6 _x9 _x1 _x12 _x17 h0 _x6 h5
  have h14 : ¬ p true 0 4 := fun t => c145 h t h8 h11 h1 h3 _x41
  have h15 : p true 2 6 := Classical.byContradiction (fun t => c15 h h13 t)
  have h16 : ¬ p true 1 4 := fun t => c175 h h12 h8 t _x41 h15 h1
  have h17 : ¬ p true 3 4 := fun t => c153 h h12 h8 h11 h15 _x41 t
  have h18 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h17)
  have h19 : ¬ p false 0 2 := fun t => c646 h _x6 t _x14 _x17 h18 _x20
  have h20 : p true 0 2 := Classical.byContradiction (fun t => c2 h h19 t)
  have h21 : ¬ p true 2 5 := fun t => c10371 h h12 h7 h15 h20 h8 h3 h11 h1 t _x34 _x29
  have h22 : ¬ p true 3 5 := fun t => c10701 h t h20 h15 h12 h11 h3 _x41 h7 h8 h1 _x34 _x29
  have h23 : p true 1 5 := Classical.byContradiction (fun t => c1811 h h14 h16 _x34 h17 h4 t h21 h22)
  have h24 : p true 5 6 := Classical.byContradiction (fun t => c1808 h h14 h16 _x34 h17 h4 h21 h22 t)
  exact c297 h h20 h8 h23 h24 h3 h1
theorem c10703 (_x15 : p false 2 6) (_x7 : ¬ p false 1 2) (_x28 : p true 1 2) (_x18 : ¬ p false 3 6) (_x41 : p true 4 6) (_x11 : ¬ p false 1 6) (_x9 : p false 1 4) (_x1 : ¬ p false 0 1) (_x12 : ¬ p false 2 3) (_x17 : p false 3 5) (_x13 : p false 2 4) (_x6 : p false 0 6) (_x5 : p false 0 5) : False := by
  have h0 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h2 : ¬ p false 1 5 := fun t => c492 h _x6 _x5 t _x9 _x13 _x15
  have h3 : p false 0 3 := Classical.byContradiction (fun t => c10693 h _x15 _x18 t _x7 _x11 _x9 _x1 _x12 _x17 _x13 _x6 _x5)
  have h4 : p true 1 5 := Classical.byContradiction (fun t => c10 h h2 t)
  have h5 : ¬ p false 4 5 := fun t => c694 h _x6 h3 _x17 t _x13 _x15
  have h6 : ¬ p true 4 5 := fun t => c751 h h4 _x28 h1 h0 _x41 t
  exact c19 h h5 h6
theorem c10704 (_x42 : ¬ p true 5 6) (_x38 : p true 3 5) (_x36 : p true 2 6) (_x28 : p true 1 2) (_x39 : p true 3 6) (_x41 : p true 4 6) (_x32 : p true 1 6) (_x9 : p false 1 4) (_x22 : p true 0 1) (_x33 : p true 2 3) (_x17 : p false 3 5) (_x34 : ¬ p true 2 4) (_x6 : p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 4 := fun t => c145 h t _x22 _x28 _x33 _x39 _x41
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h2 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h3 : ¬ p true 0 2 := fun t => c10650 h t _x36 h0 _x42 _x41 _x32 _x22 _x33 _x39 _x38 _x34 _x29
  have h4 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h3)
  have h5 : ¬ p false 3 4 := fun t => c634 h _x6 h4 h1 t _x17 h2
  have h6 : ¬ p false 1 5 := fun t => c442 h _x6 h4 h1 _x9 t h2
  have h7 : p true 3 4 := Classical.byContradiction (fun t => c16 h h5 t)
  have h8 : p true 1 5 := Classical.byContradiction (fun t => c10 h h6 t)
  exact c783 h h8 _x28 _x36 _x41 h7 _x38
theorem c10705 (_x38 : p true 3 5) (_x36 : p true 2 6) (_x28 : p true 1 2) (_x39 : p true 3 6) (_x41 : p true 4 6) (_x9 : p false 1 4) (_x22 : p true 0 1) (_x33 : p true 2 3) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 5 := Classical.byContradiction (fun t => c10611 h t _x34 _x27 _x29)
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h3 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h5 : ¬ p false 1 6 := fun t => c496 h h2 h4 h0 h1 _x9 t
  have h6 : p true 1 6 := Classical.byContradiction (fun t => c11 h h5 t)
  have h7 : p false 3 5 := Classical.byContradiction (fun t => c10690 h t _x34 _x27 _x29)
  have h8 : ¬ p true 4 5 := fun t => c747 h h6 _x28 _x33 _x38 t _x41
  have h9 : p true 5 6 := Classical.byContradiction (fun t => c10704 h t _x38 _x36 _x28 _x39 _x41 h6 _x9 _x22 _x33 h7 _x34 h2 _x29)
  have h10 : ¬ p true 0 2 := fun t => c309 h t _x22 h6 h9 _x38 _x33
  have h11 : ¬ p true 1 4 := fun t => c749 h t _x28 _x33 _x38 h9 _x41
  have h12 : ¬ p true 0 3 := fun t => c273 h t _x22 _x28 _x36 h9 _x38
  have h13 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h10)
  have h14 : p true 3 4 := Classical.byContradiction (fun t => c1041 h h10 h12 h3 _x27 h11 _x34 t h8)
  have h15 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h12)
  have h16 : ¬ p true 1 5 := fun t => c783 h t _x28 _x36 _x41 h14 _x38
  have h17 : ¬ p false 1 5 := fun t => c92 h h15 h13 h1 _x9 t h7
  exact c10 h h17 h16
theorem c10706 (_x23 : p true 0 2) (_x42 : ¬ p true 5 6) (_x38 : ¬ p true 3 5) (_x36 : p true 2 6) (_x28 : p true 1 2) (_x39 : p true 3 6) (_x41 : p true 4 6) (_x32 : p true 1 6) (_x22 : p true 0 1) (_x33 : p true 2 3) (_x14 : p false 2 5) (_x34 : ¬ p true 2 4) (_x6 : p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h1 : ¬ p true 0 4 := fun t => c145 h t _x22 _x28 _x33 _x39 _x41
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h3 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h4 : ¬ p true 3 4 := fun t => c161 h _x23 _x22 _x29 t _x41 _x36
  have h5 : ¬ p true 1 4 := fun t => c177 h _x23 _x22 t _x41 _x39 _x33
  have h6 : p true 1 5 := Classical.byContradiction (fun t => c10370 h h4 h5 t _x38 _x42 _x23 _x39 _x28 _x34 _x29)
  have h7 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h4)
  have h8 : p true 2 5 := Classical.byContradiction (fun t => c1808 h h1 h5 _x34 h4 h3 t _x38 _x42)
  have h9 : ¬ p false 0 3 := fun t => c682 h _x6 t h7 h2 _x14 h0
  have h10 : ¬ p true 0 3 := fun t => c333 h t _x23 h8 h6 _x32 _x39
  exact c3 h h9 h10
theorem c10707 (_x42 : ¬ p true 5 6) (_x36 : p true 2 6) (_x28 : p true 1 2) (_x39 : p true 3 6) (_x41 : p true 4 6) (_x9 : p false 1 4) (_x22 : p true 0 1) (_x33 : p true 2 3) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 3 5 := fun t => c10705 h t _x36 _x28 _x39 _x41 _x9 _x22 _x33 _x34 _x27 _x29
  have h1 : ¬ p true 0 4 := fun t => c145 h t _x22 _x28 _x33 _x39 _x41
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c10611 h t _x34 _x27 _x29)
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h5 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h5)
  have h7 : ¬ p false 1 6 := fun t => c496 h h4 h6 h2 h3 _x9 t
  have h8 : p true 1 6 := Classical.byContradiction (fun t => c11 h h7 t)
  have h9 : p false 3 5 := Classical.byContradiction (fun t => c10690 h t _x34 _x27 _x29)
  have h10 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h11 : ¬ p true 0 2 := fun t => c10706 h t _x42 h0 _x36 _x28 _x39 _x41 h8 _x22 _x33 h2 _x34 h4 _x29
  have h12 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h11)
  have h13 : ¬ p false 3 4 := fun t => c634 h h4 h12 h3 t h9 h10
  have h14 : ¬ p false 1 5 := fun t => c442 h h4 h12 h3 _x9 t h10
  have h15 : p true 3 4 := Classical.byContradiction (fun t => c16 h h13 t)
  have h16 : p true 1 5 := Classical.byContradiction (fun t => c10 h h14 t)
  have h17 : ¬ p true 0 3 := fun t => c153 h t _x22 _x28 _x36 _x41 h15
  have h18 : ¬ p true 4 5 := fun t => c779 h h16 _x28 _x36 _x39 h15 t
  have h19 : ¬ p true 2 5 := fun t => c851 h h8 h16 t _x33 h15 _x41
  exact c1087 h h11 h17 h1 _x27 h19 h0 h18 _x42
theorem c10708 (_x23 : p true 0 2) (_x42 : p true 5 6) (_x38 : ¬ p true 3 5) (_x36 : p true 2 6) (_x25 : ¬ p true 0 4) (_x39 : p true 3 6) (_x41 : p true 4 6) (_x22 : p true 0 1) (_x33 : p true 2 3) (_x34 : ¬ p true 2 4) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h1 : ¬ p true 3 4 := fun t => c161 h _x23 _x22 _x29 t _x41 _x36
  have h2 : ¬ p true 1 4 := fun t => c177 h _x23 _x22 t _x41 _x39 _x33
  have h3 : ¬ p true 1 5 := fun t => c297 h _x23 _x22 t _x42 _x39 _x33
  have h4 : ¬ p true 2 5 := fun t => c285 h _x23 _x22 _x29 _x39 _x42 t
  exact c1811 h _x25 h2 _x34 h1 h0 h3 h4 _x38
theorem c10709 (_x37 : ¬ p true 3 4) (_x8 : ¬ p false 1 3) (_x2 : p false 0 2) (_x42 : p true 5 6) (_x38 : ¬ p true 3 5) (_x15 : ¬ p false 2 6) (_x7 : ¬ p false 1 2) (_x28 : p true 1 2) (_x20 : ¬ p false 4 6) (_x18 : ¬ p false 3 6) (_x41 : p true 4 6) (_x9 : p false 1 4) (_x1 : ¬ p false 0 1) (_x33 : p true 2 3) (_x17 : p false 3 5) (_x34 : ¬ p true 2 4) (_x6 : p false 0 6) (_x26 : ¬ p true 0 5) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h3 : ¬ p true 0 4 := fun t => c145 h t h1 _x28 _x33 h2 _x41
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h5 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h6 : ¬ p false 5 6 := fun t => c634 h _x6 _x2 h4 h5 _x17 t
  have h7 : p false 1 5 := Classical.byContradiction (fun t => c1377 h _x1 _x7 _x8 t _x15 _x18 _x20 h6)
  have h8 : ¬ p false 0 3 := fun t => c92 h t _x2 h4 _x9 h7 _x17
  have h9 : p true 0 3 := Classical.byContradiction (fun t => c3 h h8 t)
  have h10 : ¬ p true 1 4 := fun t => c175 h h9 h1 t _x41 h0 _x33
  have h11 : ¬ p true 2 5 := fun t => c269 h h9 h1 _x28 t _x42 h2
  have h12 : ¬ p true 1 5 := fun t => c295 h h9 h1 t _x42 h0 _x33
  exact c1811 h h3 h10 _x34 _x37 _x26 h12 h11 _x38
theorem c10710 (_x7 : ¬ p false 1 2) (_x28 : p true 1 2) (_x9 : p false 1 4) (_x1 : ¬ p false 0 1) (_x12 : ¬ p false 2 3) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c10611 h t _x34 _x27 _x29)
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c10690 h t _x34 _x27 _x29)
  have h5 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h6 : p true 4 6 := Classical.byContradiction (fun t => c10699 h t _x9 _x1 _x12 _x34 _x27 _x29)
  have h7 : ¬ p false 3 6 := fun t => c10700 h t h6 _x9 _x1 h5 h4 h3 h2 h1 _x29
  have h8 : p true 3 6 := Classical.byContradiction (fun t => c18 h h7 t)
  have h9 : ¬ p true 0 4 := fun t => c145 h t h0 _x28 h5 h8 h6
  have h10 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h9)
  have h11 : ¬ p false 4 6 := fun t => c10702 h t h6 _x9 _x1 _x12 h4 h3 _x34 h1 _x29
  have h12 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h13 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h12)
  have h14 : ¬ p false 1 6 := fun t => c496 h h1 h13 h3 h2 _x9 t
  have h15 : ¬ p false 2 6 := fun t => c10703 h t _x7 _x28 h7 h6 h14 _x9 _x1 _x12 h4 h2 h1 h13
  have h16 : p true 2 6 := Classical.byContradiction (fun t => c15 h h15 t)
  have h17 : ¬ p true 3 5 := fun t => c10705 h t h16 _x28 h8 h6 _x9 h0 h5 _x34 _x27 _x29
  have h18 : p true 5 6 := Classical.byContradiction (fun t => c10707 h t h16 _x28 h8 h6 _x9 h0 h5 _x34 _x27 _x29)
  have h19 : ¬ p true 0 2 := fun t => c10708 h t h18 h17 h16 h9 h8 h6 h0 h5 _x34 _x29
  have h20 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h19)
  have h21 : ¬ p false 1 3 := fun t => c102 h h10 h20 h3 h4 t _x9
  have h22 : p true 3 4 := Classical.byContradiction (fun t => c10709 h t h21 h20 h18 h17 h15 _x7 _x28 h11 h7 h6 _x9 _x1 h5 h4 _x34 h1 h12)
  have h23 : ¬ p true 0 3 := fun t => c153 h t h0 _x28 h16 h6 h22
  have h24 : ¬ p true 4 5 := fun t => c789 h _x29 _x28 h16 h18 t h22
  have h25 : ¬ p true 1 5 := fun t => c745 h t _x28 h5 h22 h6 h18
  have h26 : ¬ p true 2 5 := fun t => c777 h _x29 _x28 t h18 h6 h22
  exact c1091 h h19 h23 h9 _x27 h25 h26 h17 h24
theorem c10711 (_x15 : p false 2 6) (_x42 : p true 5 6) (_x28 : p true 1 2) (_x41 : p true 4 6) (_x9 : p false 1 4) (_x33 : p true 2 3) (_x17 : p false 3 5) (_x13 : p false 2 4) (_x6 : p false 0 6) (_x5 : p false 0 5) : False := by
  have h0 : ¬ p false 1 5 := fun t => c492 h _x6 _x5 t _x9 _x13 _x15
  have h1 : ¬ p false 3 4 := fun t => c736 h _x6 _x5 _x17 t _x13 _x15
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c10 h h0 t)
  have h3 : p true 3 4 := Classical.byContradiction (fun t => c16 h h1 t)
  exact c745 h h2 _x28 _x33 h3 _x41 _x42
theorem c10712 (_x28 : p true 1 2) (_x9 : p false 1 4) (_x1 : ¬ p false 0 1) (_x12 : ¬ p false 2 3) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c10611 h t _x34 _x27 _x29)
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c10690 h t _x34 _x27 _x29)
  have h4 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h5 : p true 4 6 := Classical.byContradiction (fun t => c10699 h t _x9 _x1 _x12 _x34 _x27 _x29)
  have h6 : ¬ p false 3 6 := fun t => c10700 h t h5 _x9 _x1 h4 h3 h2 h1 h0 _x29
  have h7 : p true 3 6 := Classical.byContradiction (fun t => c18 h h6 t)
  have h8 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h9 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h10 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h9)
  have h11 : ¬ p true 0 4 := fun t => c145 h t h8 _x28 h4 h7 h5
  have h12 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h11)
  have h13 : p false 1 2 := Classical.byContradiction (fun t => c10710 h t _x28 _x9 _x1 _x12 _x34 _x27 _x29)
  have h14 : ¬ p false 0 3 := fun t => c128 h h12 t h3 h2 h13 _x9
  have h15 : ¬ p false 5 6 := fun t => c466 h h0 h12 _x9 h13 h2 t
  have h16 : p true 0 3 := Classical.byContradiction (fun t => c3 h h14 t)
  have h17 : p true 5 6 := Classical.byContradiction (fun t => c21 h h15 t)
  have h18 : ¬ p true 2 5 := fun t => c269 h h16 h8 _x28 t h17 h7
  have h19 : ¬ p false 2 6 := fun t => c10711 h t h17 _x28 h5 _x9 h4 h3 h1 h0 h10
  have h20 : p true 2 6 := Classical.byContradiction (fun t => c15 h h19 t)
  have h21 : ¬ p true 3 5 := fun t => c10705 h t h20 _x28 h7 h5 _x9 h8 h4 _x34 _x27 _x29
  have h22 : ¬ p true 1 4 := fun t => c175 h h16 h8 t h5 h20 h4
  have h23 : ¬ p true 3 4 := fun t => c153 h h16 h8 _x28 h20 h5 t
  have h24 : ¬ p true 1 5 := fun t => c295 h h16 h8 t h17 h20 h4
  exact c1811 h h11 h22 _x34 h23 h9 h24 h18 h21
theorem c10713 (_x15 : p false 2 6) (_x7 : p false 1 2) (_x20 : ¬ p false 4 6) (_x39 : p true 3 6) (_x41 : p true 4 6) (_x9 : p false 1 4) (_x1 : ¬ p false 0 1) (_x17 : p false 3 5) (_x14 : p false 2 5) (_x13 : p false 2 4) (_x6 : p false 0 6) (_x5 : p false 0 5) : False := by
  have h0 : ¬ p false 1 6 := fun t => c496 h _x6 _x5 _x14 _x13 _x9 t
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : ¬ p false 1 5 := fun t => c492 h _x6 _x5 t _x9 _x13 _x15
  have h3 : ¬ p false 4 5 := fun t => c498 h _x6 _x5 t _x9 _x7 _x15
  have h4 : ¬ p false 3 4 := fun t => c736 h _x6 _x5 _x17 t _x13 _x15
  have h5 : ¬ p false 1 3 := fun t => c378 h _x6 _x5 _x17 t _x7 _x15
  have h6 : p true 1 5 := Classical.byContradiction (fun t => c10 h h2 t)
  have h7 : p false 0 4 := Classical.byContradiction (fun t => c1268 h _x1 h5 h2 h0 t h4 h3 _x20)
  have h8 : p true 4 5 := Classical.byContradiction (fun t => c19 h h3 t)
  have h9 : ¬ p false 0 3 := fun t => c128 h h7 t _x17 _x14 _x7 _x9
  have h10 : ¬ p true 0 3 := fun t => c533 h t h1 h6 h8 _x41 _x39
  exact c3 h h9 h10
theorem c10714 (_x9 : p false 1 4) (_x1 : ¬ p false 0 1) (_x12 : ¬ p false 2 3) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c10690 h t _x34 _x27 _x29)
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c10611 h t _x34 _x27 _x29)
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h6 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h6)
  have h8 : ¬ p false 1 6 := fun t => c496 h h5 h7 h3 h4 _x9 t
  have h9 : p true 1 6 := Classical.byContradiction (fun t => c11 h h8 t)
  have h10 : p true 4 6 := Classical.byContradiction (fun t => c10699 h t _x9 _x1 _x12 _x34 _x27 _x29)
  have h11 : ¬ p false 3 6 := fun t => c10700 h t h10 _x9 _x1 h1 h2 h3 h4 h5 _x29
  have h12 : p true 3 6 := Classical.byContradiction (fun t => c18 h h11 t)
  have h13 : ¬ p false 4 6 := fun t => c10702 h t h10 _x9 _x1 _x12 h2 h3 _x34 h5 _x29
  have h14 : ¬ p true 1 2 := fun t => c10712 h t _x9 _x1 _x12 _x34 _x27 _x29
  have h15 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h14)
  have h16 : ¬ p false 2 6 := fun t => c10713 h t h15 h13 h12 h10 _x9 _x1 h2 h3 h4 h5 h7
  have h17 : p true 2 6 := Classical.byContradiction (fun t => c15 h h16 t)
  have h18 : ¬ p true 0 4 := fun t => c157 h t h0 _x29 h1 h17 h10
  have h19 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h18)
  have h20 : ¬ p false 0 3 := fun t => c128 h h19 t h2 h3 h15 _x9
  have h21 : ¬ p false 1 3 := fun t => c134 h h7 h19 h4 h15 t h2
  have h22 : ¬ p false 5 6 := fun t => c466 h h5 h19 _x9 h15 h3 t
  have h23 : p true 5 6 := Classical.byContradiction (fun t => c21 h h22 t)
  have h24 : p false 3 4 := Classical.byContradiction (fun t => c1732 h h20 h21 _x12 t h8 h16 h13 h22)
  have h25 : ¬ p false 0 2 := fun t => c74 h h7 t h15 _x9 h24 h2
  have h26 : p true 0 2 := Classical.byContradiction (fun t => c2 h h25 t)
  have h27 : ¬ p true 3 5 := fun t => c309 h h26 h0 h9 h23 t h1
  exact c10708 h h26 h23 h27 h17 h18 h12 h10 h0 h1 _x34 _x29
theorem c10715 (_x38 : p true 3 5) (_x36 : ¬ p true 2 6) (_x28 : p true 1 2) (_x23 : p true 0 2) (_x25 : p true 0 4) (_x37 : p true 3 4) (_x39 : ¬ p true 3 6) (_x41 : ¬ p true 4 6) (_x22 : p true 0 1) (_x33 : p true 2 3) (_x27 : ¬ p true 0 6) (_x26 : ¬ p true 0 5) : False := by
  have h0 : ¬ p true 4 5 := fun t => c25 h _x25 _x22 _x28 _x33 _x38 t
  have h1 : ¬ p true 2 5 := fun t => c31 h _x25 _x22 _x28 t _x38 _x37
  have h2 : ¬ p true 1 5 := fun t => c79 h _x25 _x23 _x28 t _x38 _x37
  exact c1903 h _x26 h2 h1 h0 _x27 _x36 _x39 _x41
theorem c10716 (_x31 : ¬ p true 1 5) (_x38 : ¬ p true 3 5) (_x36 : ¬ p true 2 6) (_x23 : p true 0 2) (_x25 : p true 0 4) (_x37 : p true 3 4) (_x39 : ¬ p true 3 6) (_x24 : p true 0 3) (_x41 : ¬ p true 4 6) (_x30 : p true 1 4) (_x22 : p true 0 1) (_x33 : p true 2 3) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c10317 h _x25 _x31 _x38 _x37 t _x23 _x22 _x39 _x33 _x27 _x29)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c1908 h h0 _x31 t _x38 _x27 _x36 _x39 _x41)
  exact c55 h _x24 _x22 _x30 h1 h2 _x33
theorem c10717 (_x36 : ¬ p true 2 6) (_x28 : p true 1 2) (_x23 : p true 0 2) (_x25 : p true 0 4) (_x37 : p true 3 4) (_x39 : ¬ p true 3 6) (_x24 : p true 0 3) (_x41 : ¬ p true 4 6) (_x30 : p true 1 4) (_x22 : p true 0 1) (_x33 : p true 2 3) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h1 : ¬ p true 3 5 := fun t => c10715 h t _x36 _x28 _x23 _x25 _x37 _x39 _x41 _x22 _x33 _x27 h0
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c10716 h t h1 _x36 _x23 _x25 _x37 _x39 _x24 _x41 _x30 _x22 _x33 _x27 _x29)
  have h3 : ¬ p true 2 5 := fun t => c59 h _x25 _x22 h2 t _x33 _x37
  have h4 : ¬ p true 4 5 := fun t => c85 h _x25 _x23 _x33 _x29 h2 t
  exact c1893 h h0 h3 h1 h4 _x27 _x36 _x39 _x41
theorem c10718 (_x38 : p true 3 5) (_x32 : ¬ p true 1 6) (_x28 : p true 1 2) (_x23 : p true 0 2) (_x25 : p true 0 4) (_x37 : p true 3 4) (_x39 : ¬ p true 3 6) (_x41 : ¬ p true 4 6) (_x22 : p true 0 1) (_x33 : p true 2 3) (_x27 : ¬ p true 0 6) (_x26 : ¬ p true 0 5) : False := by
  have h0 : ¬ p true 4 5 := fun t => c25 h _x25 _x22 _x28 _x33 _x38 t
  have h1 : ¬ p true 2 5 := fun t => c31 h _x25 _x22 _x28 t _x38 _x37
  have h2 : ¬ p true 1 5 := fun t => c79 h _x25 _x23 _x28 t _x38 _x37
  exact c1904 h _x26 h2 h1 h0 _x27 _x32 _x39 _x41
theorem c10719 (_x31 : ¬ p true 1 5) (_x38 : ¬ p true 3 5) (_x32 : ¬ p true 1 6) (_x23 : p true 0 2) (_x37 : p true 3 4) (_x39 : ¬ p true 3 6) (_x41 : ¬ p true 4 6) (_x22 : p true 0 1) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c1909 h h0 _x31 t _x38 _x27 _x32 _x39 _x41)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c1899 h h0 _x31 _x38 t _x27 _x32 _x39 _x41)
  exact c41 h _x23 _x22 _x29 _x37 h2 h1
theorem c10720 (_x28 : p true 1 2) (_x23 : p true 0 2) (_x25 : p true 0 4) (_x37 : p true 3 4) (_x39 : ¬ p true 3 6) (_x24 : p true 0 3) (_x41 : ¬ p true 4 6) (_x30 : p true 1 4) (_x22 : p true 0 1) (_x33 : p true 2 3) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c10717 h t _x28 _x23 _x25 _x37 _x39 _x24 _x41 _x30 _x22 _x33 _x27 _x29)
  have h2 : ¬ p true 1 6 := fun t => c179 h _x25 _x22 t h1 _x33 _x37
  have h3 : ¬ p true 3 5 := fun t => c10718 h t h2 _x28 _x23 _x25 _x37 _x39 _x41 _x22 _x33 _x27 h0
  have h4 : p true 1 5 := Classical.byContradiction (fun t => c10719 h t h3 h2 _x23 _x37 _x39 _x41 _x22 _x27 _x29)
  have h5 : ¬ p true 2 5 := fun t => c59 h _x25 _x22 h4 t _x33 _x37
  have h6 : ¬ p true 4 5 := fun t => c85 h _x25 _x23 _x33 _x29 h4 t
  exact c1894 h h0 h5 h3 h6 _x27 h2 _x39 _x41
theorem c10721 (_x39 : ¬ p true 3 6) (_x41 : ¬ p true 4 6) (_x30 : p true 1 4) (_x22 : p true 0 1) (_x33 : p true 2 3) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 5 := Classical.byContradiction (fun t => c10690 h t _x34 _x27 _x29)
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c10611 h t _x34 _x27 _x29)
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h5 : ¬ p false 0 3 := fun t => c690 h h2 t h0 h3 h1 h4
  have h6 : p true 0 3 := Classical.byContradiction (fun t => c3 h h5 t)
  have h7 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h7)
  have h9 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h10 : ¬ p false 3 4 := fun t => c732 h h2 h8 h3 h1 t h9
  have h11 : ¬ p false 0 4 := fun t => c710 h h2 t h1 h3 h0 h9
  have h12 : ¬ p false 0 2 := fun t => c642 h h8 t h1 h4 h9 h0
  have h13 : p true 3 4 := Classical.byContradiction (fun t => c16 h h10 t)
  have h14 : p true 0 4 := Classical.byContradiction (fun t => c4 h h11 t)
  have h15 : p true 0 2 := Classical.byContradiction (fun t => c2 h h12 t)
  have h16 : ¬ p true 1 2 := fun t => c10720 h t h15 h14 h13 _x39 h6 _x41 _x30 _x22 _x33 _x27 _x29
  have h17 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h16)
  have h18 : ¬ p false 1 5 := fun t => c490 h h2 h8 t h17 h1 h4
  have h19 : p true 1 5 := Classical.byContradiction (fun t => c10 h h18 t)
  have h20 : ¬ p true 2 5 := fun t => c59 h h14 _x22 h19 t _x33 h13
  have h21 : ¬ p true 3 5 := fun t => c89 h h14 h15 _x33 t h19 _x30
  have h22 : ¬ p true 4 5 := fun t => c85 h h14 h15 _x33 _x29 h19 t
  have h23 : p true 2 6 := Classical.byContradiction (fun t => c1893 h h7 h20 h21 h22 _x27 t _x39 _x41)
  have h24 : p true 1 6 := Classical.byContradiction (fun t => c1894 h h7 h20 h21 h22 _x27 t _x39 _x41)
  exact c179 h h14 _x22 h24 h23 _x33 h13
theorem c10722 (_x38 : p true 3 5) (_x23 : p true 0 2) (_x25 : p true 0 4) (_x37 : p true 3 4) (_x28 : p true 1 2) (_x39 : p true 3 6) (_x24 : p true 0 3) (_x30 : p true 1 4) (_x22 : p true 0 1) (_x33 : p true 2 3) (_x26 : ¬ p true 0 5) : False := by
  have h0 : ¬ p true 4 5 := fun t => c25 h _x25 _x22 _x28 _x33 _x38 t
  have h1 : ¬ p true 2 5 := fun t => c31 h _x25 _x22 _x28 t _x38 _x37
  have h2 : ¬ p true 1 5 := fun t => c79 h _x25 _x23 _x28 t _x38 _x37
  exact c7633 h _x39 h2 _x33 h0 _x23 _x26 h1 _x25 _x24 _x28 _x30
theorem c10723 (_x31 : ¬ p true 1 5) (_x38 : ¬ p true 3 5) (_x23 : p true 0 2) (_x32 : ¬ p true 1 6) (_x37 : p true 3 4) (_x36 : ¬ p true 2 6) (_x41 : ¬ p true 4 6) (_x22 : p true 0 1) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c1910 h h0 _x31 t _x38 _x27 _x32 _x36 _x41)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c1900 h h0 _x31 _x38 t _x27 _x32 _x36 _x41)
  exact c41 h _x23 _x22 _x29 _x37 h2 h1
theorem c10724 (_x18 : p false 3 6) (_x36 : ¬ p true 2 6) (_x28 : p true 1 2) (_x41 : ¬ p true 4 6) (_x30 : p true 1 4) (_x22 : p true 0 1) (_x33 : p true 2 3) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c10690 h t _x34 _x27 _x29)
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h6 : ¬ p false 3 4 := fun t => c736 h h3 h2 h4 t h0 h5
  have h7 : p true 3 4 := Classical.byContradiction (fun t => c16 h h6 t)
  have h8 : p true 3 6 := Classical.byContradiction (fun t => c10721 h t _x41 _x30 _x22 _x33 _x34 _x27 _x29)
  have h9 : p false 2 5 := Classical.byContradiction (fun t => c10611 h t _x34 _x27 _x29)
  have h10 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h11 : ¬ p false 0 3 := fun t => c690 h h3 t h4 h9 h0 h10
  have h12 : p true 0 3 := Classical.byContradiction (fun t => c3 h h11 t)
  have h13 : ¬ p false 0 4 := fun t => c710 h h3 t h0 h9 h4 _x18
  have h14 : ¬ p true 1 6 := fun t => c10692 h _x18 h8 _x28 h10 t h4 h9 h0 h3 h2
  have h15 : ¬ p false 0 2 := fun t => c642 h h2 t h0 h10 _x18 h4
  have h16 : p true 0 4 := Classical.byContradiction (fun t => c4 h h13 t)
  have h17 : p true 0 2 := Classical.byContradiction (fun t => c2 h h15 t)
  have h18 : ¬ p true 3 5 := fun t => c10722 h t h17 h16 h7 _x28 h8 h12 _x30 _x22 _x33 h1
  have h19 : p true 1 5 := Classical.byContradiction (fun t => c10723 h t h18 h17 h14 h7 _x36 _x41 _x22 _x27 _x29)
  have h20 : ¬ p true 2 5 := fun t => c59 h h16 _x22 h19 t _x33 h7
  have h21 : ¬ p true 4 5 := fun t => c85 h h16 h17 _x33 _x29 h19 t
  exact c1895 h h1 h20 h18 h21 _x27 h14 _x36 _x41
theorem c10725 (_x10 : p false 1 5) (_x38 : p true 3 5) (_x18 : ¬ p false 3 6) (_x16 : ¬ p false 3 4) (_x28 : p true 1 2) (_x39 : p true 3 6) (_x3 : ¬ p false 0 3) (_x20 : p false 4 6) (_x9 : ¬ p false 1 4) (_x1 : ¬ p false 0 1) (_x12 : ¬ p false 2 3) (_x14 : p false 2 5) (_x13 : p false 2 4) (_x6 : p false 0 6) (_x26 : ¬ p true 0 5) : False := by
  have h0 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h4 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h6 : ¬ p false 1 2 := fun t => c490 h _x6 h5 _x10 t _x13 _x20
  have h7 : p false 1 6 := Classical.byContradiction (fun t => c1230 h _x1 h6 _x9 t _x3 _x12 _x16 _x18)
  have h8 : ¬ p false 0 2 := fun t => c448 h h5 t _x13 _x20 h7 _x10
  have h9 : ¬ p false 0 4 := fun t => c478 h _x6 t _x13 _x14 _x10 h7
  have h10 : p true 0 2 := Classical.byContradiction (fun t => c2 h h8 t)
  have h11 : p true 0 4 := Classical.byContradiction (fun t => c4 h h9 t)
  exact c10722 h _x38 h10 h11 h0 _x28 _x39 h1 h2 h3 h4 _x26
theorem c10726 (_x38 : p true 3 5) (_x18 : ¬ p false 3 6) (_x16 : ¬ p false 3 4) (_x28 : p true 1 2) (_x39 : p true 3 6) (_x3 : ¬ p false 0 3) (_x20 : p false 4 6) (_x9 : ¬ p false 1 4) (_x1 : ¬ p false 0 1) (_x12 : ¬ p false 2 3) (_x14 : p false 2 5) (_x13 : p false 2 4) (_x6 : p false 0 6) (_x26 : ¬ p true 0 5) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h3 : ¬ p false 1 5 := fun t => c10725 h t _x38 _x18 _x16 _x28 _x39 _x3 _x20 _x9 _x1 _x12 _x14 _x13 _x6 _x26
  have h4 : p false 1 2 := Classical.byContradiction (fun t => c1235 h _x1 t _x9 h3 _x3 _x12 _x16 _x18)
  have h5 : p false 1 6 := Classical.byContradiction (fun t => c1220 h _x1 _x9 h3 t _x3 _x12 _x16 _x18)
  have h6 : ¬ p false 4 5 := fun t => c500 h _x6 h2 t _x13 h4 h5
  have h7 : ¬ p false 0 4 := fun t => c486 h h2 t _x20 h5 h4 _x14
  have h8 : p true 4 5 := Classical.byContradiction (fun t => c19 h h6 t)
  have h9 : p true 0 4 := Classical.byContradiction (fun t => c4 h h7 t)
  exact c25 h h9 h0 _x28 h1 _x38 h8
theorem c10727 (_x10 : p false 1 5) (_x4 : p false 0 4) (_x18 : ¬ p false 3 6) (_x16 : ¬ p false 3 4) (_x3 : ¬ p false 0 3) (_x20 : p false 4 6) (_x9 : ¬ p false 1 4) (_x1 : ¬ p false 0 1) (_x12 : ¬ p false 2 3) (_x14 : p false 2 5) (_x13 : p false 2 4) (_x6 : p false 0 6) (_x5 : p false 0 5) : False := by
  have h0 : ¬ p false 1 2 := fun t => c490 h _x6 _x5 _x10 t _x13 _x20
  have h1 : ¬ p false 1 6 := fun t => c478 h _x6 _x4 _x13 _x14 _x10 t
  exact c1230 h _x1 h0 _x9 h1 _x3 _x12 _x16 _x18
theorem c10728 (_x4 : p false 0 4) (_x18 : ¬ p false 3 6) (_x5 : p false 0 5) (_x16 : ¬ p false 3 4) (_x3 : ¬ p false 0 3) (_x20 : p false 4 6) (_x9 : ¬ p false 1 4) (_x1 : ¬ p false 0 1) (_x12 : ¬ p false 2 3) (_x14 : p false 2 5) (_x13 : p false 2 4) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p false 1 5 := fun t => c10727 h t _x4 _x18 _x16 _x3 _x20 _x9 _x1 _x12 _x14 _x13 _x6 _x5
  have h1 : p false 1 2 := Classical.byContradiction (fun t => c1235 h _x1 t _x9 h0 _x3 _x12 _x16 _x18)
  have h2 : p false 1 6 := Classical.byContradiction (fun t => c1220 h _x1 _x9 h0 t _x3 _x12 _x16 _x18)
  exact c486 h _x5 _x4 _x20 h2 h1 _x14
theorem c10729 (_x31 : ¬ p true 1 5) (_x25 : p true 0 4) (_x38 : ¬ p true 3 5) (_x18 : ¬ p false 3 6) (_x16 : ¬ p false 3 4) (_x36 : ¬ p true 2 6) (_x39 : p true 3 6) (_x3 : ¬ p false 0 3) (_x41 : ¬ p true 4 6) (_x9 : ¬ p false 1 4) (_x1 : ¬ p false 0 1) (_x12 : ¬ p false 2 3) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h4 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h6 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h6)
  have h8 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h9 : ¬ p false 1 2 := fun t => c490 h h5 h7 h8 t _x13 h1
  have h10 : p false 1 6 := Classical.byContradiction (fun t => c1230 h _x1 h9 _x9 t _x3 _x12 _x16 _x18)
  have h11 : ¬ p false 0 2 := fun t => c448 h h7 t _x13 h1 h10 h8
  have h12 : p true 0 2 := Classical.byContradiction (fun t => c2 h h11 t)
  have h13 : ¬ p true 1 6 := fun t => c209 h _x25 h12 h4 _x39 t h2
  exact c10723 h _x31 _x38 h12 h13 h0 _x36 _x41 h3 _x27 _x29
theorem c10730 (_x7 : ¬ p false 1 2) (_x2 : p false 0 2) (_x18 : ¬ p false 3 6) (_x16 : ¬ p false 3 4) (_x3 : ¬ p false 0 3) (_x20 : p false 4 6) (_x9 : ¬ p false 1 4) (_x1 : ¬ p false 0 1) (_x12 : ¬ p false 2 3) (_x13 : p false 2 4) (_x5 : p false 0 5) : False := by
  have h0 : p false 1 6 := Classical.byContradiction (fun t => c1230 h _x1 _x7 _x9 t _x3 _x12 _x16 _x18)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c1235 h _x1 _x7 _x9 t _x3 _x12 _x16 _x18)
  exact c448 h _x5 _x2 _x13 _x20 h0 h1
theorem c10731 (_x36 : ¬ p true 2 6) (_x28 : p true 1 2) (_x41 : ¬ p true 4 6) (_x1 : ¬ p false 0 1) (_x12 : ¬ p false 2 3) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : ¬ p false 1 4 := fun t => c10714 h t _x1 _x12 _x34 _x27 _x29
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c9 h h2 t)
  have h4 : p true 3 6 := Classical.byContradiction (fun t => c10721 h t _x41 h3 h1 h0 _x34 _x27 _x29)
  have h5 : p false 3 5 := Classical.byContradiction (fun t => c10690 h t _x34 _x27 _x29)
  have h6 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h8 : p false 2 5 := Classical.byContradiction (fun t => c10611 h t _x34 _x27 _x29)
  have h9 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h10 : ¬ p false 0 3 := fun t => c690 h h7 t h5 h8 h6 h9
  have h11 : p true 0 3 := Classical.byContradiction (fun t => c3 h h10 t)
  have h12 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h13 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h12)
  have h14 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h15 : ¬ p false 3 4 := fun t => c736 h h7 h13 h5 t h6 h14
  have h16 : p true 3 4 := Classical.byContradiction (fun t => c16 h h15 t)
  have h17 : ¬ p false 3 6 := fun t => c10724 h t _x36 _x28 _x41 h3 h1 h0 _x34 _x27 _x29
  have h18 : ¬ p true 3 5 := fun t => c10726 h t h17 h15 _x28 h4 h10 h9 h2 _x1 _x12 h8 h6 h7 h12
  have h19 : ¬ p false 0 4 := fun t => c10728 h t h17 h13 h15 h10 h9 h2 _x1 _x12 h8 h6 h7
  have h20 : p true 0 4 := Classical.byContradiction (fun t => c4 h h19 t)
  have h21 : p true 1 5 := Classical.byContradiction (fun t => c10729 h t h20 h18 h17 h15 _x36 h4 h10 _x41 h2 _x1 _x12 h6 _x27 _x29)
  have h22 : ¬ p true 2 5 := fun t => c59 h h20 h1 h21 t h0 h16
  have h23 : ¬ p true 4 5 := fun t => c117 h h20 h11 h0 _x28 h21 t
  have h24 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h23)
  have h25 : p true 1 6 := Classical.byContradiction (fun t => c1895 h h12 h22 h18 h23 _x27 t _x36 _x41)
  have h26 : ¬ p true 0 2 := fun t => c209 h h20 t h0 h4 h25 h3
  have h27 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h26)
  have h28 : p false 1 2 := Classical.byContradiction (fun t => c10730 h t h27 h17 h15 h10 h9 h2 _x1 _x12 h6 h13)
  have h29 : ¬ p false 1 5 := fun t => c490 h h7 h13 t h28 h6 h9
  have h30 : ¬ p false 1 6 := fun t => c500 h h7 h13 h24 h6 h28 t
  exact c1220 h _x1 h2 h29 h30 h10 _x12 h15 h17
theorem c10732 (_x38 : p true 3 5) (_x23 : p true 0 2) (_x36 : p true 2 6) (_x28 : p true 1 2) (_x39 : p true 3 6) (_x24 : p true 0 3) (_x41 : ¬ p true 4 6) (_x30 : p true 1 4) (_x22 : p true 0 1) (_x33 : p true 2 3) (_x14 : p false 2 5) (_x34 : ¬ p true 2 4) (_x6 : p false 0 6) (_x26 : ¬ p true 0 5) : False := by
  have h0 : ¬ p true 0 4 := fun t => c249 h t _x24 _x39 _x36 _x28 _x30
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h0)
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h3 : ¬ p true 5 6 := fun t => c273 h _x24 _x22 _x28 _x36 t _x38
  have h4 : ¬ p true 1 5 := fun t => c293 h _x23 _x22 t _x38 _x39 _x36
  have h5 : ¬ p true 1 6 := fun t => c10643 h _x30 _x36 _x23 h3 _x41 t _x22 _x33 _x39 _x38 _x34 _x26
  have h6 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h4)
  have h7 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h5)
  exact c478 h _x6 h1 h2 _x14 h6 h7
theorem c10733 (_x31 : ¬ p true 1 5) (_x38 : ¬ p true 3 5) (_x37 : ¬ p true 3 4) (_x23 : p true 0 2) (_x25 : ¬ p true 0 4) (_x28 : p true 1 2) (_x39 : p true 3 6) (_x41 : ¬ p true 4 6) (_x30 : p true 1 4) (_x22 : p true 0 1) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 5 := Classical.byContradiction (fun t => c10690 h t _x34 _x27 _x29)
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c10611 h t _x34 _x27 _x29)
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h5 : ¬ p false 0 3 := fun t => c690 h h2 t h0 h3 h1 h4
  have h6 : p true 0 3 := Classical.byContradiction (fun t => c3 h h5 t)
  have h7 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h8 : p true 2 5 := Classical.byContradiction (fun t => c1796 h _x25 _x34 _x37 _x41 h7 _x31 t _x38)
  have h9 : p true 5 6 := Classical.byContradiction (fun t => c1794 h _x25 _x34 _x37 _x41 h7 _x31 _x38 t)
  have h10 : ¬ p true 4 5 := fun t => c105 h h6 _x23 h8 t _x30 _x29
  exact c7927 h h8 _x27 h7 _x22 _x41 h9 h10 _x39 _x34 _x28 _x29 _x30
theorem c10734 (_x28 : p true 1 2) (_x41 : ¬ p true 4 6) (_x1 : ¬ p false 0 1) (_x12 : ¬ p false 2 3) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : ¬ p false 1 4 := fun t => c10714 h t _x1 _x12 _x34 _x27 _x29
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c9 h h2 t)
  have h4 : p true 3 6 := Classical.byContradiction (fun t => c10721 h t _x41 h3 h1 h0 _x34 _x27 _x29)
  have h5 : p false 3 5 := Classical.byContradiction (fun t => c10690 h t _x34 _x27 _x29)
  have h6 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h8 : p false 2 5 := Classical.byContradiction (fun t => c10611 h t _x34 _x27 _x29)
  have h9 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h10 : ¬ p false 0 3 := fun t => c690 h h7 t h5 h8 h6 h9
  have h11 : p true 0 3 := Classical.byContradiction (fun t => c3 h h10 t)
  have h12 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h13 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h12)
  have h14 : p true 2 6 := Classical.byContradiction (fun t => c10731 h t _x28 _x41 _x1 _x12 _x34 _x27 _x29)
  have h15 : ¬ p true 0 4 := fun t => c249 h t h11 h4 h14 _x28 h3
  have h16 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h15)
  have h17 : ¬ p false 3 6 := fun t => c710 h h7 h16 h6 h8 h5 t
  have h18 : p false 3 4 := Classical.byContradiction (fun t => c10728 h h16 h17 h13 t h10 h9 h2 _x1 _x12 h8 h6 h7)
  have h19 : ¬ p false 0 2 := fun t => c646 h h7 t h8 h5 h18 h9
  have h20 : p true 0 2 := Classical.byContradiction (fun t => c2 h h19 t)
  have h21 : ¬ p true 3 4 := fun t => c173 h h20 h1 h3 t h4 h14
  have h22 : ¬ p true 3 5 := fun t => c10732 h t h20 h14 _x28 h4 h11 _x41 h3 h1 h0 h8 _x34 h7 h12
  have h23 : p true 1 5 := Classical.byContradiction (fun t => c10733 h t h22 h21 h20 h15 _x28 h4 _x41 h3 h1 _x34 _x27 _x29)
  have h24 : ¬ p true 2 5 := fun t => c289 h h11 h1 h23 t h14 h4
  have h25 : ¬ p true 5 6 := fun t => c295 h h11 h1 h23 t h14 h0
  exact c1793 h h15 _x34 h21 _x41 h12 h24 h22 h25
theorem c10735 (_x18 : p false 3 6) (_x36 : ¬ p true 2 6) (_x31 : p true 1 5) (_x41 : ¬ p true 4 6) (_x30 : p true 1 4) (_x22 : p true 0 1) (_x33 : p true 2 3) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c10690 h t _x34 _x27 _x29)
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h6 : ¬ p false 3 4 := fun t => c736 h h3 h2 h4 t h0 h5
  have h7 : p true 3 4 := Classical.byContradiction (fun t => c16 h h6 t)
  have h8 : p true 3 6 := Classical.byContradiction (fun t => c10721 h t _x41 _x30 _x22 _x33 _x34 _x27 _x29)
  have h9 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h10 : p false 2 5 := Classical.byContradiction (fun t => c10611 h t _x34 _x27 _x29)
  have h11 : ¬ p false 0 4 := fun t => c710 h h3 t h0 h10 h4 _x18
  have h12 : ¬ p false 0 2 := fun t => c642 h h2 t h0 h9 _x18 h4
  have h13 : p true 0 4 := Classical.byContradiction (fun t => c4 h h11 t)
  have h14 : p true 0 2 := Classical.byContradiction (fun t => c2 h h12 t)
  have h15 : ¬ p true 2 5 := fun t => c59 h h13 _x22 _x31 t _x33 h7
  have h16 : ¬ p true 4 5 := fun t => c85 h h13 h14 _x33 _x29 _x31 t
  have h17 : ¬ p true 1 6 := fun t => c209 h h13 h14 _x33 h8 t _x30
  have h18 : ¬ p true 3 5 := fun t => c89 h h13 h14 _x33 t _x31 _x30
  exact c1895 h h1 h15 h18 h16 _x27 h17 _x36 _x41
theorem c10736 (_x36 : ¬ p true 2 6) (_x41 : ¬ p true 4 6) (_x1 : ¬ p false 0 1) (_x12 : ¬ p false 2 3) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h5 : ¬ p true 1 2 := fun t => c10734 h t _x41 _x1 _x12 _x34 _x27 _x29
  have h6 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h5)
  have h7 : ¬ p false 1 5 := fun t => c490 h h1 h3 t h6 h0 h4
  have h8 : p true 1 5 := Classical.byContradiction (fun t => c10 h h7 t)
  have h9 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h10 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h11 : ¬ p false 1 4 := fun t => c10714 h t _x1 _x12 _x34 _x27 _x29
  have h12 : p true 1 4 := Classical.byContradiction (fun t => c9 h h11 t)
  have h13 : p true 3 6 := Classical.byContradiction (fun t => c10721 h t _x41 h12 h10 h9 _x34 _x27 _x29)
  have h14 : p false 3 5 := Classical.byContradiction (fun t => c10690 h t _x34 _x27 _x29)
  have h15 : p false 2 5 := Classical.byContradiction (fun t => c10611 h t _x34 _x27 _x29)
  have h16 : ¬ p false 0 3 := fun t => c690 h h1 t h14 h15 h0 h4
  have h17 : p true 0 3 := Classical.byContradiction (fun t => c3 h h16 t)
  have h18 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h19 : ¬ p false 3 4 := fun t => c736 h h1 h3 h14 t h0 h18
  have h20 : p true 3 4 := Classical.byContradiction (fun t => c16 h h19 t)
  have h21 : ¬ p false 3 6 := fun t => c10735 h t _x36 h8 _x41 h12 h10 h9 _x34 _x27 _x29
  have h22 : ¬ p false 0 4 := fun t => c10728 h t h21 h3 h19 h16 h4 h11 _x1 _x12 h15 h0 h1
  have h23 : p false 1 6 := Classical.byContradiction (fun t => c1220 h _x1 h11 h7 t h16 _x12 h19 h21)
  have h24 : p true 0 4 := Classical.byContradiction (fun t => c4 h h22 t)
  have h25 : ¬ p false 4 5 := fun t => c500 h h1 h3 t h0 h6 h23
  have h26 : ¬ p true 2 5 := fun t => c59 h h24 h10 h8 t h9 h20
  have h27 : ¬ p true 5 6 := fun t => c535 h h24 h10 h8 t h13 h20
  have h28 : p true 4 5 := Classical.byContradiction (fun t => c19 h h25 t)
  have h29 : ¬ p true 0 2 := fun t => c69 h t h10 h8 h28 h20 h9
  have h30 : ¬ p true 1 6 := fun t => c581 h h24 h17 h13 t h8 h28
  exact c1599 h h29 h5 _x34 h26 _x27 h30 _x41 h27
theorem c10737 (_x18 : p false 3 6) (_x36 : p true 2 6) (_x39 : p true 3 6) (_x20 : p false 4 6) (_x30 : p true 1 4) (_x22 : p true 0 1) (_x17 : p false 3 5) (_x14 : p false 2 5) (_x13 : p false 2 4) (_x6 : p false 0 6) (_x5 : p false 0 5) : False := by
  have h0 : ¬ p false 3 4 := fun t => c732 h _x6 _x5 _x14 _x13 t _x18
  have h1 : ¬ p false 0 2 := fun t => c642 h _x5 t _x13 _x20 _x18 _x17
  have h2 : p true 3 4 := Classical.byContradiction (fun t => c16 h h0 t)
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c2 h h1 t)
  exact c173 h h3 _x22 _x30 h2 _x39 _x36
theorem c10738 (_x23 : p true 0 2) (_x42 : ¬ p true 5 6) (_x35 : ¬ p true 2 5) (_x36 : p true 2 6) (_x31 : p true 1 5) (_x39 : p true 3 6) (_x41 : ¬ p true 4 6) (_x30 : p true 1 4) (_x22 : p true 0 1) (_x34 : ¬ p true 2 4) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h1 : ¬ p true 0 4 := fun t => c223 h t _x23 _x36 _x39 _x29 _x30
  have h2 : ¬ p true 3 5 := fun t => c293 h _x23 _x22 _x31 t _x39 _x36
  exact c10696 h h1 _x35 h2 _x23 _x42 _x36 _x39 _x41 _x22 _x34 h0
theorem c10739 (_x41 : ¬ p true 4 6) (_x1 : ¬ p false 0 1) (_x12 : ¬ p false 2 3) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 1 4 := fun t => c10714 h t _x1 _x12 _x34 _x27 _x29
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c9 h h0 t)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c10690 h t _x34 _x27 _x29)
  have h5 : p false 2 5 := Classical.byContradiction (fun t => c10611 h t _x34 _x27 _x29)
  have h6 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h8 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h8)
  have h10 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h11 : ¬ p false 0 3 := fun t => c690 h h7 t h4 h5 h6 h10
  have h12 : p true 0 3 := Classical.byContradiction (fun t => c3 h h11 t)
  have h13 : p true 3 6 := Classical.byContradiction (fun t => c10721 h t _x41 h1 h2 h3 _x34 _x27 _x29)
  have h14 : ¬ p true 1 2 := fun t => c10734 h t _x41 _x1 _x12 _x34 _x27 _x29
  have h15 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h14)
  have h16 : ¬ p false 1 5 := fun t => c490 h h7 h9 t h15 h6 h10
  have h17 : p true 1 5 := Classical.byContradiction (fun t => c10 h h16 t)
  have h18 : p true 2 6 := Classical.byContradiction (fun t => c10736 h t _x41 _x1 _x12 _x34 _x27 _x29)
  have h19 : ¬ p true 2 5 := fun t => c289 h h12 h2 h17 t h18 h13
  have h20 : ¬ p true 5 6 := fun t => c295 h h12 h2 h17 t h18 h3
  have h21 : ¬ p false 3 6 := fun t => c10737 h t h18 h13 h10 h1 h2 h4 h5 h6 h7 h9
  have h22 : ¬ p true 0 2 := fun t => c10738 h t h20 h19 h18 h17 h13 _x41 h1 h2 _x34 _x29
  have h23 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h22)
  have h24 : p true 1 6 := Classical.byContradiction (fun t => c1599 h h22 h14 _x34 h19 _x27 t _x41 h20)
  have h25 : ¬ p false 3 4 := fun t => c646 h h7 h23 h5 h4 t h10
  have h26 : ¬ p true 0 4 := fun t => c241 h t h12 h3 h18 h24 h1
  have h27 : ¬ p false 0 4 := fun t => c10728 h t h21 h9 h25 h11 h10 h0 _x1 _x12 h5 h6 h7
  exact c4 h h27 h26
theorem c10740 (_x38 : p true 3 5) (_x31 : ¬ p true 1 5) (_x28 : p true 1 2) (_x23 : p true 0 2) (_x25 : p true 0 4) (_x37 : p true 3 4) (_x36 : ¬ p true 2 6) (_x41 : p true 4 6) (_x30 : p true 1 4) (_x22 : p true 0 1) (_x33 : p true 2 3) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h1 : ¬ p true 4 5 := fun t => c73 h _x25 _x23 _x28 _x29 _x38 t
  have h2 : ¬ p true 2 5 := fun t => c53 h _x23 _x22 _x30 _x37 _x38 t
  exact c7409 h _x41 _x31 _x33 _x23 h0 _x25 _x36 h2 h1 _x28 _x29 _x30
theorem c10741 (_x31 : ¬ p true 1 5) (_x28 : p true 1 2) (_x23 : p true 0 2) (_x24 : p true 0 3) (_x25 : p true 0 4) (_x39 : ¬ p true 3 6) (_x37 : p true 3 4) (_x36 : ¬ p true 2 6) (_x41 : p true 4 6) (_x30 : p true 1 4) (_x22 : p true 0 1) (_x33 : p true 2 3) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 1 6 := fun t => c189 h _x23 _x22 t _x41 _x37 _x33
  have h1 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h2 : ¬ p true 3 5 := fun t => c10740 h t _x31 _x28 _x23 _x25 _x37 _x36 _x41 _x30 _x22 _x33 _x29
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c1901 h h1 _x31 h2 t _x27 h0 _x36 _x39)
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c1911 h h1 _x31 t h2 _x27 h0 _x36 _x39)
  exact c55 h _x24 _x22 _x30 h3 h4 _x33
theorem c10742 (_x31 : p true 1 5) (_x32 : ¬ p true 1 6) (_x23 : p true 0 2) (_x25 : p true 0 4) (_x39 : ¬ p true 3 6) (_x37 : p true 3 4) (_x36 : ¬ p true 2 6) (_x30 : p true 1 4) (_x22 : p true 0 1) (_x33 : p true 2 3) (_x27 : ¬ p true 0 6) (_x26 : ¬ p true 0 5) : False := by
  have h0 : ¬ p true 2 5 := fun t => c59 h _x25 _x22 _x31 t _x33 _x37
  have h1 : ¬ p true 3 5 := fun t => c89 h _x25 _x23 _x33 t _x31 _x30
  have h2 : ¬ p true 4 5 := fun t => c69 h _x23 _x22 _x31 t _x37 _x33
  exact c1896 h _x26 h0 h1 h2 _x27 _x32 _x36 _x39
theorem c10743 (_x20 : p false 4 6) (_x39 : ¬ p true 3 6) (_x36 : ¬ p true 2 6) (_x41 : p true 4 6) (_x30 : p true 1 4) (_x22 : p true 0 1) (_x33 : p true 2 3) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 5 := Classical.byContradiction (fun t => c10690 h t _x34 _x27 _x29)
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c10611 h t _x34 _x27 _x29)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h4 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h5 : ¬ p false 0 4 := fun t => c710 h h3 t h1 h2 h0 h4
  have h6 : p true 0 4 := Classical.byContradiction (fun t => c4 h h5 t)
  have h7 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h7)
  have h9 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h10 : ¬ p false 3 4 := fun t => c736 h h3 h8 h0 t h1 h9
  have h11 : p true 3 4 := Classical.byContradiction (fun t => c16 h h10 t)
  have h12 : ¬ p false 0 3 := fun t => c690 h h3 t h0 h2 h1 _x20
  have h13 : ¬ p false 0 2 := fun t => c642 h h8 t h1 _x20 h4 h0
  have h14 : p true 0 3 := Classical.byContradiction (fun t => c3 h h12 t)
  have h15 : p true 0 2 := Classical.byContradiction (fun t => c2 h h13 t)
  have h16 : ¬ p true 1 6 := fun t => c189 h h15 _x22 t _x41 h11 _x33
  have h17 : ¬ p true 1 5 := fun t => c10742 h t h16 h15 h6 _x39 h11 _x36 _x30 _x22 _x33 _x27 h7
  have h18 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h17)
  have h19 : ¬ p true 1 2 := fun t => c10741 h h17 t h15 h14 h6 _x39 h11 _x36 _x41 _x30 _x22 _x33 _x27 _x29
  have h20 : ¬ p false 1 2 := fun t => c490 h h3 h8 h18 t h1 _x20
  exact c7 h h20 h19
end A5.SevenCert
