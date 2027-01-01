import A5Seven043
namespace A5.SevenCert
variable {p : Coloring} (h : Bad p)
include h
theorem c9727 (_x2 : ¬ p false 0 2) (_x17 : ¬ p false 3 5) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h4 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h4)
  have h6 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h7 : ¬ p false 2 3 := fun t => c5792 h t _x29 h1 h6
  have h8 : ¬ p true 1 4 := fun t => c7804 h h6 h3 _x26 _x29 t h1
  have h9 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h8)
  have h10 : ¬ p false 4 5 := fun t => c9696 h t _x2 _x17 _x39 _x26 _x29
  have h11 : p false 2 5 := Classical.byContradiction (fun t => c9712 h t _x2 _x17 _x39 _x26 _x29)
  have h12 : p false 0 3 := Classical.byContradiction (fun t => c9722 h t _x2 _x17 _x39 _x26 _x29)
  have h13 : p false 1 2 := Classical.byContradiction (fun t => c9724 h t _x2 _x17 _x39 _x26 _x29)
  have h14 : ¬ p false 0 5 := fun t => c494 h h0 t h11 h13 h9 h5
  have h15 : p false 0 1 := Classical.byContradiction (fun t => c9726 h t h13 h12 h11 _x2 _x17 h2 _x26 _x29)
  have h16 : ¬ p false 5 6 := fun t => c268 h h12 h15 h13 h11 t h2
  have h17 : ¬ p false 2 4 := fun t => c148 h h12 h15 h13 t h5 h2
  have h18 : p true 5 6 := Classical.byContradiction (fun t => c21 h h16 t)
  have h19 : p true 2 4 := Classical.byContradiction (fun t => c13 h h17 t)
  have h20 : p false 2 6 := Classical.byContradiction (fun t => c1518 h _x2 h7 h17 t h14 _x17 h10 h16)
  have h21 : ¬ p true 0 1 := fun t => c45 h h6 t _x29 h1 h3 h19
  have h22 : ¬ p false 0 4 := fun t => c248 h t h12 h2 h20 h13 h9
  have h23 : ¬ p false 3 4 := fun t => c242 h h0 h12 t h9 h13 h20
  have h24 : p true 2 6 := Classical.byContradiction (fun t => c9708 h t h12 h13 h21 h6 _x17 h2 _x26 _x29)
  have h25 : p true 0 4 := Classical.byContradiction (fun t => c4 h h22 t)
  have h26 : p true 3 4 := Classical.byContradiction (fun t => c16 h h23 t)
  exact c667 h h25 h6 h24 h18 h1 h26
theorem c9728 (_x23 : p true 0 2) (_x22 : p true 0 1) (_x7 : ¬ p false 1 2) (_x24 : p true 0 3) (_x17 : ¬ p false 3 5) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : ¬ p true 2 4 := fun t => c107 h _x26 _x24 _x29 h1 t h0
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h2)
  have h4 : p false 1 4 := Classical.byContradiction (fun t => c7932 h h1 _x29 t _x17)
  have h5 : p false 0 2 := Classical.byContradiction (fun t => c9727 h t _x17 _x39 _x26 _x29)
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h8 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h9 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h10 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h9)
  have h11 : ¬ p true 3 4 := fun t => c71 h _x26 _x23 h1 _x29 t h0
  have h12 : ¬ p true 0 4 := fun t => c73 h t _x23 h1 _x29 h7 h0
  have h13 : ¬ p true 2 5 := fun t => c9680 h _x24 h1 t _x23 h7 _x39 _x26 _x29
  have h14 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h11)
  have h15 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h12)
  have h16 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h13)
  have h17 : ¬ p false 5 6 := fun t => c654 h h15 h5 h16 t h8 h14
  have h18 : ¬ p false 1 5 := fun t => c450 h h6 h5 h16 t h4 h10
  have h19 : ¬ p false 0 5 := fun t => c732 h h6 t h16 h3 h14 h8
  have h20 : p true 5 6 := Classical.byContradiction (fun t => c21 h h17 t)
  have h21 : p true 2 6 := Classical.byContradiction (fun t => c9692 h t h18 _x24 h19 _x7 _x22 _x23 _x17 _x39 _x26 _x29)
  exact c349 h _x26 _x24 _x29 h1 h21 h20
theorem c9729 (_x33 : p true 2 3) (_x36 : ¬ p true 2 6) (_x35 : p true 2 5) (_x22 : p true 0 1) (_x28 : p true 1 2) (_x24 : p true 0 3) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h1 : ¬ p true 0 4 := fun t => c109 h t _x24 _x29 _x28 _x35 h0
  have h2 : ¬ p true 3 4 := fun t => c33 h _x24 _x22 _x28 _x35 h0 t
  have h3 : ¬ p true 2 4 := fun t => c107 h _x26 _x24 _x29 _x28 t h0
  have h4 : ¬ p true 1 4 := fun t => c115 h _x26 _x24 _x33 _x28 t h0
  have h5 : p true 1 6 := Classical.byContradiction (fun t => c9683 h _x36 t h2 h1 h3 _x22 _x35 _x33 h4 _x39 _x29)
  have h6 : ¬ p true 0 6 := fun t => c377 h t _x26 _x35 _x33 _x29 h5
  have h7 : ¬ p true 5 6 := fun t => c357 h _x26 _x24 _x33 _x28 h5 t
  exact c1858 h h1 h4 h3 h2 h6 _x36 _x39 h7
theorem c9730 (_x5 : ¬ p false 0 5) (_x11 : ¬ p false 1 6) (_x12 : p false 2 3) (_x15 : p false 2 6) (_x4 : p false 0 4) (_x14 : ¬ p false 2 5) (_x1 : ¬ p false 0 1) (_x8 : ¬ p false 1 3) (_x7 : ¬ p false 1 2) (_x2 : p false 0 2) (_x17 : ¬ p false 3 5) (_x18 : p false 3 6) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c1330 h _x1 _x7 _x8 _x11 _x5 _x14 _x17 t)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c6479 h _x7 _x11 _x5 _x14 _x1 _x4 _x15 _x18 t _x2 _x17)
  exact c632 h _x4 _x2 _x12 _x18 h0 h1
theorem c9731 (_x36 : ¬ p true 2 6) (_x14 : ¬ p false 2 5) (_x1 : ¬ p false 0 1) (_x7 : ¬ p false 1 2) (_x24 : p true 0 3) (_x17 : ¬ p false 3 5) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : ¬ p true 0 4 := fun t => c109 h t _x24 _x29 h1 h2 h0
  have h4 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h3)
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h6 : ¬ p true 3 4 := fun t => c33 h _x24 h5 h1 h2 h0 t
  have h7 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h6)
  have h8 : p false 0 2 := Classical.byContradiction (fun t => c9727 h t _x17 _x39 _x26 _x29)
  have h9 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h10 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h11 : p false 1 4 := Classical.byContradiction (fun t => c7932 h h1 _x29 t _x17)
  have h12 : ¬ p true 2 4 := fun t => c107 h _x26 _x24 _x29 h1 t h0
  have h13 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h12)
  have h14 : ¬ p false 1 3 := fun t => c210 h h10 h8 h13 h11 t h9
  have h15 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h16 : ¬ p true 2 3 := fun t => c9729 h t _x36 h2 h5 h1 _x24 _x39 _x26 _x29
  have h17 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h16)
  have h18 : ¬ p false 1 6 := fun t => c9238 h h17 t _x17 h9 h1 h10 h2 _x26 _x29
  have h19 : p false 0 5 := Classical.byContradiction (fun t => c9730 h t h18 h17 h15 h4 _x14 _x1 h14 _x7 h8 _x17 h9)
  have h20 : p false 4 5 := Classical.byContradiction (fun t => c8275 h h7 _x7 h4 h14 h18 h17 h13 h10 _x1 h8 h15 h9 t)
  exact c738 h h10 h19 h20 h13 h17 h9
theorem c9732 (_x14 : ¬ p false 2 5) (_x1 : ¬ p false 0 1) (_x7 : ¬ p false 1 2) (_x3 : ¬ p false 0 3) (_x17 : ¬ p false 3 5) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h2 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : ¬ p true 2 4 := fun t => c107 h _x26 h2 _x29 h3 t h1
  have h5 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h4)
  have h6 : p false 1 4 := Classical.byContradiction (fun t => c7932 h h3 _x29 t _x17)
  have h7 : p false 0 2 := Classical.byContradiction (fun t => c9727 h t _x17 _x39 _x26 _x29)
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h9 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h10 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h11 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h12 : ¬ p true 3 4 := fun t => c33 h h2 h0 h3 h11 h1 t
  have h13 : ¬ p true 0 4 := fun t => c109 h t h2 _x29 h3 h11 h1
  have h14 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h12)
  have h15 : p true 2 6 := Classical.byContradiction (fun t => c9731 h t _x14 _x1 _x7 h2 _x17 _x39 _x26 _x29)
  have h16 : ¬ p true 1 6 := fun t => c301 h h2 h0 t h15 h11 h9
  have h17 : ¬ p true 5 6 := fun t => c273 h h2 h0 h3 h15 t h9
  have h18 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h16)
  have h19 : p true 1 4 := Classical.byContradiction (fun t => c9677 h h2 h16 h4 h13 h12 h3 h11 t h9 _x39 _x26 _x29)
  have h20 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h17)
  have h21 : ¬ p false 2 3 := fun t => c206 h h8 h7 t h14 h6 h18
  have h22 : p false 0 5 := Classical.byContradiction (fun t => c7793 h h18 h21 h11 t _x3 h4 h3 h5 _x29 h19 _x17)
  exact c636 h h22 h7 h5 h14 h10 h20
theorem c9733 (_x33 : p true 2 3) (_x25 : ¬ p true 0 4) (_x4 : p false 0 4) (_x36 : ¬ p true 2 6) (_x14 : p false 2 5) (_x22 : p true 0 1) (_x34 : ¬ p true 2 4) (_x28 : p true 1 2) (_x24 : p true 0 3) (_x2 : p false 0 2) (_x38 : p true 3 5) (_x39 : ¬ p true 3 6) (_x40 : p true 4 5) (_x26 : p true 0 5) : False := by
  have h0 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h1 : ¬ p true 1 4 := fun t => c115 h _x26 _x24 _x33 _x28 t _x40
  have h2 : ¬ p true 3 4 := fun t => c23 h _x26 _x22 _x28 _x33 t _x40
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h2)
  have h4 : ¬ p false 5 6 := fun t => c654 h _x4 _x2 _x14 t h0 h3
  have h5 : p true 5 6 := Classical.byContradiction (fun t => c21 h h4 t)
  have h6 : ¬ p true 1 6 := fun t => c357 h _x26 _x24 _x33 _x28 t h5
  have h7 : ¬ p true 0 6 := fun t => c263 h t _x22 _x28 _x33 _x38 h5
  exact c1861 h _x25 h1 _x34 h2 h7 h6 _x36 _x39
theorem c9734 (_x33 : ¬ p true 2 3) (_x4 : p false 0 4) (_x15 : p false 2 6) (_x14 : p false 2 5) (_x1 : ¬ p false 0 1) (_x7 : ¬ p false 1 2) (_x24 : p true 0 3) (_x17 : ¬ p false 3 5) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h0)
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c9727 h t _x17 _x39 _x26 _x29)
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h6 : p false 1 4 := Classical.byContradiction (fun t => c7932 h h5 _x29 t _x17)
  have h7 : ¬ p false 1 5 := fun t => c450 h h4 h2 _x14 t h6 h1
  have h8 : ¬ p false 4 5 := fun t => c9436 h _x7 h7 h3 h4 _x17 h2 _x4 _x14 _x1 t h1
  have h9 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h10 : ¬ p true 0 2 := fun t => c9728 h t h9 _x7 _x24 _x17 _x39 _x26 _x29
  have h11 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h12 : ¬ p true 2 4 := fun t => c107 h _x26 _x24 _x29 h5 t h11
  have h13 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h12)
  have h14 : ¬ p false 1 3 := fun t => c210 h h4 h2 h13 h6 t h3
  have h15 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h16 : ¬ p false 1 6 := fun t => c2042 h h4 h15 h13 h2 t h6 _x4 _x14
  have h17 : p true 1 6 := Classical.byContradiction (fun t => c11 h h16 t)
  have h18 : ¬ p false 3 4 := fun t => c8275 h t _x7 _x4 h14 h16 h15 h13 h4 _x1 h2 _x15 h3 h8
  have h19 : p true 3 4 := Classical.byContradiction (fun t => c16 h h18 t)
  have h20 : ¬ p true 2 5 := fun t => c33 h _x24 h9 h5 t h11 h19
  have h21 : ¬ p true 0 6 := fun t => c621 h t _x26 h11 h19 _x29 h17
  have h22 : ¬ p true 5 6 := fun t => c549 h _x24 h9 h17 t h11 h19
  exact c1593 h h10 _x33 h12 h20 h21 _x39 h0 h22
theorem c9735 (_x4 : p false 0 4) (_x36 : ¬ p true 2 6) (_x14 : p false 2 5) (_x1 : ¬ p false 0 1) (_x7 : ¬ p false 1 2) (_x24 : p true 0 3) (_x17 : ¬ p false 3 5) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : ¬ p true 2 4 := fun t => c107 h _x26 _x24 _x29 h3 t h2
  have h5 : p false 0 2 := Classical.byContradiction (fun t => c9727 h t _x17 _x39 _x26 _x29)
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h7 : p true 2 3 := Classical.byContradiction (fun t => c9734 h t _x4 h0 _x14 _x1 _x7 _x24 _x17 _x39 _x26 _x29)
  have h8 : ¬ p true 0 4 := fun t => c25 h t h1 h3 h7 h6 h2
  exact c9733 h h7 h8 _x4 _x36 _x14 h1 h4 h3 _x24 h5 h6 _x39 h2 _x26
theorem c9736 (_x32 : p true 1 6) (_x35 : ¬ p true 2 5) (_x33 : ¬ p true 2 3) (_x25 : p true 0 4) (_x23 : ¬ p true 0 2) (_x34 : ¬ p true 2 4) (_x24 : p true 0 3) (_x38 : p true 3 5) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h1 : ¬ p true 5 6 := fun t => c561 h _x25 _x24 _x29 _x32 t h0
  exact c7812 h _x32 h0 _x23 _x33 _x25 _x35 _x26 h1 _x39 _x34 _x29 _x38
theorem c9737 (_x25 : p true 0 4) (_x31 : p true 1 5) (_x23 : ¬ p true 0 2) (_x22 : p true 0 1) (_x28 : p true 1 2) (_x24 : p true 0 3) (_x17 : ¬ p false 3 5) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h1 : ¬ p true 2 4 := fun t => c107 h _x26 _x24 _x29 _x28 t h0
  have h2 : p false 1 4 := Classical.byContradiction (fun t => c7932 h _x28 _x29 t _x17)
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c9727 h t _x17 _x39 _x26 _x29)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h6 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h7 : ¬ p true 2 3 := fun t => c117 h _x25 _x24 t _x28 _x31 h0
  have h8 : ¬ p true 2 5 := fun t => c109 h _x25 _x24 _x29 _x28 t h0
  have h9 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h7)
  have h10 : ¬ p true 1 6 := fun t => c9736 h t h8 h7 _x25 _x23 h1 _x24 h5 _x39 _x26 _x29
  have h11 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h10)
  have h12 : p true 5 6 := Classical.byContradiction (fun t => c6716 h h1 h8 _x25 t _x24 _x39 h10 h0 h6 _x31 _x23)
  have h13 : p true 0 6 := Classical.byContradiction (fun t => c1596 h _x23 h7 h1 h8 t h10 _x39 h6)
  have h14 : ¬ p false 3 4 := fun t => c206 h h4 h3 h9 t h2 h11
  have h15 : ¬ p true 3 4 := fun t => c503 h h13 _x22 _x29 t h0 h12
  exact c16 h h14 h15
theorem c9738 (_x1 : ¬ p false 0 1) (_x7 : ¬ p false 1 2) (_x3 : ¬ p false 0 3) (_x17 : ¬ p false 3 5) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : ¬ p true 2 4 := fun t => c107 h _x26 h1 _x29 h2 t h0
  have h4 : p false 1 4 := Classical.byContradiction (fun t => c7932 h h2 _x29 t _x17)
  have h5 : p false 0 2 := Classical.byContradiction (fun t => c9727 h t _x17 _x39 _x26 _x29)
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h8 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h9 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h10 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h9)
  have h11 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h12 : ¬ p true 0 2 := fun t => c9728 h t h11 _x7 h1 _x17 _x39 _x26 _x29
  have h13 : p false 2 5 := Classical.byContradiction (fun t => c9732 h t _x1 _x7 _x3 _x17 _x39 _x26 _x29)
  have h14 : ¬ p false 1 5 := fun t => c450 h h6 h5 h13 t h4 h10
  have h15 : p true 1 5 := Classical.byContradiction (fun t => c10 h h14 t)
  have h16 : ¬ p true 0 4 := fun t => c9737 h t h15 h12 h11 h2 h1 _x17 _x39 _x26 _x29
  have h17 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h16)
  have h18 : p true 2 6 := Classical.byContradiction (fun t => c9735 h h17 t h13 _x1 _x7 h1 _x17 _x39 _x26 _x29)
  have h19 : ¬ p true 5 6 := fun t => c273 h h1 h11 h2 h18 t h7
  have h20 : ¬ p true 0 6 := fun t => c379 h t _x26 h7 _x29 h2 h18
  have h21 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h19)
  have h22 : ¬ p false 3 4 := fun t => c654 h h17 h5 h13 h21 h8 t
  have h23 : ¬ p false 1 6 := fun t => c456 h h17 h5 h13 h21 t h4
  have h24 : p true 3 4 := Classical.byContradiction (fun t => c16 h h22 t)
  have h25 : p true 1 6 := Classical.byContradiction (fun t => c11 h h23 t)
  have h26 : ¬ p true 2 5 := fun t => c33 h h1 h11 h2 t h0 h24
  exact c7754 h h18 h9 h11 h20 h25 h12 h19 h26 _x26 h3 h2 h7
theorem c9739 (_x15 : p false 2 6) (_x4 : p false 0 4) (_x14 : ¬ p false 2 5) (_x1 : p false 0 1) (_x13 : p false 2 4) (_x9 : p false 1 4) (_x28 : p true 1 2) (_x3 : ¬ p false 0 3) (_x2 : p false 0 2) (_x6 : p false 0 6) (_x18 : p false 3 6) (_x20 : p false 4 6) (_x26 : p true 0 5) : False := by
  have h0 : ¬ p false 2 3 := fun t => c166 h _x6 _x1 _x9 _x13 t _x18
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c12 h h0 t)
  have h2 : ¬ p false 1 3 := fun t => c210 h _x6 _x2 _x13 _x9 t _x18
  have h3 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h4 : ¬ p false 3 4 := fun t => c172 h _x2 _x1 _x9 t _x18 _x15
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c6360 h t h2 _x4 h4 _x9 _x1 _x15 _x20 _x3 _x14 h0 _x2)
  have h6 : ¬ p false 5 6 := fun t => c396 h h5 _x1 _x9 _x13 _x15 t
  have h7 : ¬ p false 1 5 := fun t => c492 h _x6 h5 t _x9 _x13 _x15
  have h8 : p true 5 6 := Classical.byContradiction (fun t => c21 h h6 t)
  have h9 : p false 4 5 := Classical.byContradiction (fun t => c1682 h _x3 h2 h0 h4 h7 _x14 t h6)
  have h10 : ¬ p true 1 6 := fun t => c357 h _x26 h3 h1 _x28 t h8
  have h11 : ¬ p false 1 6 := fun t => c418 h h5 _x1 t _x15 _x13 h9
  exact c11 h h11 h10
theorem c9740 (_x14 : ¬ p false 2 5) (_x1 : p false 0 1) (_x9 : p false 1 4) (_x28 : p true 1 2) (_x3 : ¬ p false 0 3) (_x2 : p false 0 2) (_x6 : p false 0 6) (_x18 : p false 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h2 : ¬ p true 2 4 := fun t => c107 h _x26 h1 _x29 _x28 t h0
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h2)
  have h4 : ¬ p false 2 3 := fun t => c166 h _x6 _x1 _x9 h3 t _x18
  have h5 : ¬ p false 1 3 := fun t => c210 h _x6 _x2 h3 _x9 t _x18
  have h6 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h6)
  have h8 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h9 : ¬ p true 0 4 := fun t => c109 h t h1 _x29 _x28 h8 h0
  have h10 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h9)
  have h11 : ¬ p false 2 6 := fun t => c9739 h t h10 _x14 _x1 h3 _x9 _x28 _x3 _x2 _x6 _x18 h7 _x26
  have h12 : p true 2 6 := Classical.byContradiction (fun t => c15 h h11 t)
  have h13 : ¬ p true 5 6 := fun t => c349 h _x26 h1 _x29 _x28 h12 t
  have h14 : ¬ p true 1 6 := fun t => c353 h _x26 h1 _x29 t h12 h8
  have h15 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h13)
  have h16 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h14)
  have h17 : ¬ p false 1 5 := fun t => c416 h _x2 _x1 t h15 h7 h3
  have h18 : ¬ p false 0 5 := fun t => c444 h t _x2 h3 _x9 h16 h15
  have h19 : ¬ p false 3 4 := fun t => c184 h _x2 _x1 h16 _x18 t h3
  have h20 : ¬ p false 4 5 := fun t => c428 h _x2 _x1 h16 h15 t h3
  exact c1686 h _x3 h5 h4 h19 h18 h17 _x14 h20
theorem c9741 (_x7 : ¬ p false 1 2) (_x3 : ¬ p false 0 3) (_x17 : ¬ p false 3 5) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c9727 h t _x17 _x39 _x26 _x29)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h4 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h5 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h5)
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h8 : p false 1 4 := Classical.byContradiction (fun t => c7932 h h7 _x29 t _x17)
  have h9 : ¬ p true 2 4 := fun t => c107 h _x26 h0 _x29 h7 t h4
  have h10 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h9)
  have h11 : ¬ p false 1 3 := fun t => c210 h h2 h1 h10 h8 t h3
  have h12 : p false 0 1 := Classical.byContradiction (fun t => c9738 h t _x7 _x3 _x17 _x39 _x26 _x29)
  have h13 : ¬ p false 2 3 := fun t => c166 h h2 h12 h8 h10 t h3
  have h14 : p true 2 3 := Classical.byContradiction (fun t => c12 h h13 t)
  have h15 : p false 2 5 := Classical.byContradiction (fun t => c9740 h t h12 h8 h7 _x3 h1 h2 h3 _x26 _x29)
  have h16 : ¬ p false 1 5 := fun t => c450 h h2 h1 h15 t h8 h6
  have h17 : ¬ p false 5 6 := fun t => c404 h h1 h12 h8 h6 t h15
  have h18 : p true 5 6 := Classical.byContradiction (fun t => c21 h h17 t)
  have h19 : ¬ p true 1 6 := fun t => c357 h _x26 h0 h14 h7 t h18
  have h20 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h19)
  have h21 : ¬ p false 4 5 := fun t => c424 h h1 h12 h20 h6 t h15
  have h22 : ¬ p false 3 4 := fun t => c184 h h1 h12 h20 h3 t h10
  have h23 : ¬ p false 0 5 := fun t => c496 h h2 t h15 h10 h8 h20
  exact c1684 h _x3 h11 h13 h22 h23 h16 h21 h17
theorem c9742 (_x28 : p true 1 2) (_x35 : p true 2 5) (_x22 : p true 0 1) (_x7 : p false 1 2) (_x24 : p true 0 3) (_x2 : p false 0 2) (_x17 : ¬ p false 3 5) (_x18 : p false 3 6) (_x40 : p true 4 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c7932 h _x28 _x29 t _x17)
  have h2 : ¬ p true 3 4 := fun t => c33 h _x24 _x22 _x28 _x35 _x40 t
  have h3 : ¬ p false 3 4 := fun t => c194 h h0 _x2 _x7 h1 t _x18
  exact c16 h h3 h2
theorem c9743 (_x16 : p false 3 4) (_x4 : p false 0 4) (_x15 : p false 2 6) (_x14 : ¬ p false 2 5) (_x1 : ¬ p false 0 1) (_x7 : p false 1 2) (_x24 : p true 0 3) (_x2 : p false 0 2) (_x17 : ¬ p false 3 5) (_x18 : p false 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h0)
  have h2 : ¬ p false 1 3 := fun t => c192 h _x4 _x2 _x7 t _x18 h1
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h6 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h7 : ¬ p false 1 4 := fun t => c194 h h5 _x2 _x7 t _x16 _x18
  have h8 : ¬ p false 1 6 := fun t => c198 h _x4 _x2 _x7 t _x18 _x16
  have h9 : p true 1 4 := Classical.byContradiction (fun t => c9 h h7 t)
  have h10 : ¬ p true 2 3 := fun t => c55 h _x24 h4 h9 h6 h3 t
  have h11 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h10)
  have h12 : ¬ p false 0 5 := fun t => c7721 h h11 _x15 h1 _x16 _x2 h6 _x4 t _x24 _x29 h7 _x17
  have h13 : p false 4 5 := Classical.byContradiction (fun t => c1321 h _x1 h2 h7 h8 h12 _x14 _x17 t)
  have h14 : p false 5 6 := Classical.byContradiction (fun t => c1320 h _x1 h2 h7 h8 h12 _x14 _x17 t)
  exact c632 h _x4 _x2 h11 _x18 h14 h13
theorem c9744 (_x5 : ¬ p false 0 5) (_x32 : ¬ p true 1 6) (_x21 : ¬ p false 5 6) (_x9 : p false 1 4) (_x4 : p false 0 4) (_x14 : ¬ p false 2 5) (_x22 : p true 0 1) (_x3 : ¬ p false 0 3) (_x17 : ¬ p false 3 5) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h1 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h2 : p false 1 2 := Classical.byContradiction (fun t => c9741 h t _x3 _x17 _x39 _x26 _x29)
  have h3 : ¬ p false 2 3 := fun t => c250 h h0 _x4 _x9 h2 t h1
  have h4 : p false 0 2 := Classical.byContradiction (fun t => c9727 h t _x17 _x39 _x26 _x29)
  have h5 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h5)
  have h7 : ¬ p false 1 3 := fun t => c192 h _x4 h4 h2 t h1 h6
  have h8 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h9 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h10 : ¬ p true 0 2 := fun t => c9684 h _x22 h9 t h8 _x39 _x26 _x29
  have h11 : p false 1 5 := Classical.byContradiction (fun t => c9310 h _x39 _x21 _x5 h10 _x4 _x32 _x17 h2 t h0 _x14 _x22 _x26 _x29)
  have h12 : p false 4 5 := Classical.byContradiction (fun t => c2177 h h7 h3 _x3 t h2 _x5 _x14 _x21 h0 h4 _x9)
  exact c434 h h0 h4 h2 h11 h12 h6
theorem c9745 (_x9 : p false 1 4) (_x16 : ¬ p false 3 4) (_x4 : p false 0 4) (_x15 : p false 2 6) (_x14 : ¬ p false 2 5) (_x22 : p true 0 1) (_x3 : ¬ p false 0 3) (_x17 : ¬ p false 3 5) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c9727 h t _x17 _x39 _x26 _x29)
  have h2 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h2)
  have h4 : p false 1 2 := Classical.byContradiction (fun t => c9741 h t _x3 _x17 _x39 _x26 _x29)
  have h5 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h6 : ¬ p false 1 3 := fun t => c192 h _x4 h1 h4 t h5 h3
  have h7 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h9 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h10 : ¬ p false 2 3 := fun t => c250 h h8 _x4 _x9 h4 t h5
  have h11 : ¬ p false 5 6 := fun t => c8164 h t _x14 h6 h10 _x9 h8 _x16 _x15 _x3 h1 h4 _x4
  have h12 : p true 5 6 := Classical.byContradiction (fun t => c21 h h11 t)
  have h13 : ¬ p true 1 6 := fun t => c549 h h7 _x22 t h12 h9 h0
  have h14 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h13)
  have h15 : p false 0 5 := Classical.byContradiction (fun t => c9744 h t h13 h11 _x9 _x4 _x14 _x22 _x3 _x17 _x39 _x26 _x29)
  have h16 : ¬ p false 4 5 := fun t => c498 h h8 h15 t _x9 h4 _x15
  have h17 : ¬ p false 1 5 := fun t => c488 h h15 _x4 h3 _x15 h4 t
  exact c2185 h h6 h10 _x3 h16 h11 h14 _x14 h4 h17 _x4 h1
theorem c9746 (_x42 : ¬ p true 5 6) (_x33 : ¬ p true 2 3) (_x34 : ¬ p true 2 4) (_x37 : p true 3 4) (_x28 : ¬ p true 1 2) (_x23 : ¬ p true 0 2) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h1 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h2 : p true 1 6 := Classical.byContradiction (fun t => c1607 h _x23 _x28 _x33 _x34 t _x39 h1 _x42)
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c1608 h _x23 _x28 _x33 _x34 t _x39 h1 _x42)
  exact c621 h h3 _x26 h0 _x37 _x29 h2
theorem c9747 (_x4 : p false 0 4) (_x15 : p false 2 6) (_x14 : ¬ p false 2 5) (_x1 : ¬ p false 0 1) (_x3 : ¬ p false 0 3) (_x17 : ¬ p false 3 5) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h1 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c9727 h t _x17 _x39 _x26 _x29)
  have h3 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h4 : p false 1 2 := Classical.byContradiction (fun t => c9741 h t _x3 _x17 _x39 _x26 _x29)
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h6 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h7 : ¬ p true 1 2 := fun t => c9742 h t h6 h5 h4 h3 h2 _x17 h1 h0 _x29
  have h8 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h9 : ¬ p true 0 2 := fun t => c9684 h h5 h6 t h8 _x39 _x26 _x29
  have h10 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h11 : ¬ p false 3 4 := fun t => c9743 h t _x4 _x15 _x14 _x1 h4 h3 h2 _x17 h1 _x26 _x29
  have h12 : p true 3 4 := Classical.byContradiction (fun t => c16 h h11 t)
  have h13 : ¬ p true 2 4 := fun t => c39 h _x26 h5 _x29 h12 t h6
  have h14 : ¬ p false 1 4 := fun t => c9745 h t h11 _x4 _x15 _x14 h5 _x3 _x17 _x39 _x26 _x29
  have h15 : p true 1 4 := Classical.byContradiction (fun t => c9 h h14 t)
  have h16 : ¬ p true 2 3 := fun t => c55 h h3 h5 h15 h0 h6 t
  have h17 : p true 5 6 := Classical.byContradiction (fun t => c9746 h t h16 h13 h12 h7 h9 _x39 _x26 _x29)
  have h18 : ¬ p true 1 6 := fun t => c565 h _x26 h3 h12 h15 t h17
  have h19 : ¬ p true 0 6 := fun t => c503 h t h5 _x29 h12 h0 h17
  exact c1611 h h9 h7 h16 h13 h19 h18 _x39 h10
theorem c9748 (_x42 : ¬ p true 5 6) (_x30 : p true 1 4) (_x34 : ¬ p true 2 4) (_x33 : ¬ p true 2 3) (_x28 : ¬ p true 1 2) (_x23 : ¬ p true 0 2) (_x24 : p true 0 3) (_x38 : p true 3 5) (_x39 : ¬ p true 3 6) (_x40 : p true 4 5) (_x41 : ¬ p true 4 6) : False := by
  have h0 : p true 1 6 := Classical.byContradiction (fun t => c1607 h _x23 _x28 _x33 _x34 t _x39 _x41 _x42)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c1608 h _x23 _x28 _x33 _x34 t _x39 _x41 _x42)
  exact c575 h h1 _x24 _x38 _x40 _x30 h0
theorem c9749 (_x30 : p true 1 4) (_x34 : ¬ p true 2 4) (_x33 : ¬ p true 2 3) (_x25 : p true 0 4) (_x28 : ¬ p true 1 2) (_x23 : ¬ p true 0 2) (_x24 : p true 0 3) (_x38 : p true 3 5) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h1 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h2 : p true 5 6 := Classical.byContradiction (fun t => c9748 h t _x30 _x34 _x33 _x28 _x23 _x24 _x38 _x39 h0 h1)
  have h3 : ¬ p true 1 6 := fun t => c561 h _x25 _x24 _x29 t h2 h0
  have h4 : ¬ p true 0 6 := fun t => c587 h t _x25 _x30 _x29 _x38 h2
  exact c1611 h _x23 _x28 _x33 _x34 h4 h3 _x39 h1
theorem c9750 (_x25 : p true 0 4) (_x35 : p true 2 5) (_x22 : p true 0 1) (_x3 : ¬ p false 0 3) (_x17 : ¬ p false 3 5) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h1 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c9727 h t _x17 _x39 _x26 _x29)
  have h3 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h4 : p false 1 2 := Classical.byContradiction (fun t => c9741 h t _x3 _x17 _x39 _x26 _x29)
  have h5 : ¬ p true 1 2 := fun t => c9742 h t _x35 _x22 h4 h3 h2 _x17 h1 h0 _x29
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h7 : ¬ p true 0 2 := fun t => c9684 h _x22 _x35 t h6 _x39 _x26 _x29
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h9 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h10 : ¬ p true 2 3 := fun t => c37 h _x25 _x22 _x29 t _x35 h0
  have h11 : ¬ p true 2 4 := fun t => c43 h _x25 _x22 _x29 h6 _x35 t
  have h12 : ¬ p true 1 4 := fun t => c9749 h t h11 h10 _x25 h5 h7 h3 h6 _x39 _x26 _x29
  have h13 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h12)
  have h14 : ¬ p false 3 4 := fun t => c194 h h8 h2 h4 h13 t h1
  have h15 : p true 3 4 := Classical.byContradiction (fun t => c16 h h14 t)
  have h16 : p true 5 6 := Classical.byContradiction (fun t => c9746 h t h10 h11 h15 h5 h7 _x39 _x26 _x29)
  have h17 : ¬ p true 0 6 := fun t => c503 h t _x22 _x29 h15 h0 h16
  have h18 : ¬ p true 1 6 := fun t => c561 h _x25 h3 _x29 t h16 h0
  exact c1611 h h7 h5 h10 h11 h17 h18 _x39 h9
theorem c9751 (_x14 : ¬ p false 2 5) (_x1 : ¬ p false 0 1) (_x3 : ¬ p false 0 3) (_x17 : ¬ p false 3 5) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p false 1 2 := Classical.byContradiction (fun t => c9741 h t _x3 _x17 _x39 _x26 _x29)
  have h2 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c9727 h t _x17 _x39 _x26 _x29)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h6 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h7 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h8 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h9 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h8)
  have h10 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h11 : ¬ p true 0 2 := fun t => c9684 h h0 h10 t h5 _x39 _x26 _x29
  have h12 : ¬ p true 1 2 := fun t => c9742 h t h10 h0 h1 h2 h3 _x17 h6 h7 _x29
  have h13 : ¬ p true 0 4 := fun t => c9750 h t h10 h0 _x3 _x17 _x39 _x26 _x29
  have h14 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h13)
  have h15 : ¬ p false 1 3 := fun t => c192 h h14 h3 h1 t h6 h9
  have h16 : ¬ p false 2 6 := fun t => c9747 h h14 t _x14 _x1 _x3 _x17 _x39 _x26 _x29
  have h17 : p true 2 6 := Classical.byContradiction (fun t => c15 h h16 t)
  have h18 : ¬ p true 0 6 := fun t => c279 h t h0 _x29 h5 h10 h17
  have h19 : ¬ p true 1 6 := fun t => c353 h _x26 h2 _x29 t h17 h10
  have h20 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h19)
  have h21 : ¬ p false 3 4 := fun t => c198 h h14 h3 h1 h20 h6 t
  have h22 : p true 3 4 := Classical.byContradiction (fun t => c16 h h21 t)
  have h23 : ¬ p true 2 4 := fun t => c39 h _x26 h0 _x29 h22 t h10
  have h24 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h23)
  have h25 : p true 2 3 := Classical.byContradiction (fun t => c1611 h h11 h12 t h23 h18 h19 _x39 h8)
  have h26 : ¬ p true 1 4 := fun t => c55 h h2 h0 t h7 h10 h25
  have h27 : ¬ p true 5 6 := fun t => c277 h _x26 h0 _x29 h25 h17 t
  have h28 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h26)
  have h29 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h27)
  have h30 : ¬ p false 2 3 := fun t => c250 h h4 h14 h28 h1 t h6
  have h31 : ¬ p false 1 5 := fun t => c8501 h h29 _x17 h4 h14 h3 h24 t _x29
  have h32 : ¬ p false 0 5 := fun t => c432 h t h3 h1 h28 h9 h29
  have h33 : ¬ p false 4 5 := fun t => c430 h h4 h3 h1 h28 t h29
  exact c1686 h _x3 h15 h30 h21 h32 h31 _x14 h33
theorem c9752 (_x16 : p false 3 4) (_x8 : ¬ p false 1 3) (_x4 : p false 0 4) (_x14 : p false 2 5) (_x1 : ¬ p false 0 1) (_x7 : p false 1 2) (_x2 : p false 0 2) (_x17 : ¬ p false 3 5) (_x18 : p false 3 6) (_x40 : p true 4 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : ¬ p false 4 5 := fun t => c650 h h0 _x2 _x14 t _x16 _x18
  have h3 : ¬ p false 5 6 := fun t => c654 h _x4 _x2 _x14 t _x18 _x16
  have h4 : ¬ p false 1 4 := fun t => c194 h h0 _x2 _x7 t _x16 _x18
  have h5 : ¬ p false 1 6 := fun t => c198 h _x4 _x2 _x7 t _x18 _x16
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c1318 h _x1 _x8 h4 h5 t _x17 h2 h3)
  have h7 : p true 1 6 := Classical.byContradiction (fun t => c11 h h5 t)
  exact c5742 h _x14 h7 _x4 h0 h6 _x40 _x18 _x16 _x29 h1
theorem c9753 (_x9 : p false 1 4) (_x16 : ¬ p false 3 4) (_x4 : p false 0 4) (_x14 : p false 2 5) (_x22 : p true 0 1) (_x7 : p false 1 2) (_x3 : ¬ p false 0 3) (_x2 : p false 0 2) (_x6 : p false 0 6) (_x18 : p false 3 6) (_x40 : p true 4 5) (_x20 : p false 4 6) : False := by
  have h0 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h1 : ¬ p false 1 3 := fun t => c192 h _x4 _x2 _x7 t _x18 _x20
  have h2 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h3 : ¬ p false 5 6 := fun t => c466 h _x6 _x4 _x9 _x7 _x14 t
  have h4 : ¬ p false 2 3 := fun t => c250 h _x6 _x4 _x9 _x7 t _x18
  have h5 : ¬ p false 1 5 := fun t => c450 h _x6 _x2 _x14 t _x9 _x20
  have h6 : ¬ p false 0 5 := fun t => c494 h _x6 t _x14 _x7 _x9 _x20
  have h7 : p true 5 6 := Classical.byContradiction (fun t => c21 h h3 t)
  have h8 : p false 4 5 := Classical.byContradiction (fun t => c1684 h _x3 h1 h4 _x16 h6 h5 t h3)
  have h9 : ¬ p true 1 6 := fun t => c549 h h2 _x22 t h7 _x40 h0
  have h10 : ¬ p false 1 6 := fun t => c484 h _x6 _x4 h8 _x14 _x7 t
  exact c11 h h10 h9
theorem c9754 (_x32 : p true 1 6) (_x5 : ¬ p false 0 5) (_x9 : ¬ p false 1 4) (_x37 : p true 3 4) (_x4 : p false 0 4) (_x1 : ¬ p false 0 1) (_x24 : p true 0 3) (_x17 : ¬ p false 3 5) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h3 : ¬ p true 0 2 := fun t => c7804 h t h1 _x26 _x29 h2 h0
  have h4 : ¬ p true 1 2 := fun t => c7932 h t _x29 _x9 _x17
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h6 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h7 : ¬ p true 0 6 := fun t => c621 h t _x26 h1 _x37 _x29 _x32
  have h8 : ¬ p true 5 6 := fun t => c549 h _x24 h5 _x32 t h1 _x37
  have h9 : ¬ p true 2 4 := fun t => c7243 h _x5 _x4 h8 _x1 h4 t _x29 _x9 _x17
  have h10 : p true 2 3 := Classical.byContradiction (fun t => c9746 h h8 t h9 _x37 h4 h3 _x39 _x26 _x29)
  have h11 : p true 2 5 := Classical.byContradiction (fun t => c1598 h h3 h4 h9 t h7 _x39 h6 h8)
  exact c55 h _x24 h5 h2 h1 h11 h10
theorem c9755 (_x42 : ¬ p true 5 6) (_x32 : ¬ p true 1 6) (_x23 : ¬ p true 0 2) (_x28 : ¬ p true 1 2) (_x30 : p true 1 4) (_x22 : p true 0 1) (_x24 : p true 0 3) (_x38 : p true 3 5) (_x39 : ¬ p true 3 6) (_x40 : p true 4 5) (_x41 : ¬ p true 4 6) (_x26 : p true 0 5) : False := by
  have h0 : p true 2 3 := Classical.byContradiction (fun t => c6494 h _x28 t _x42 _x32 _x39 _x41 _x30 _x24 _x22 _x23 _x38)
  exact c6493 h h0 _x42 _x32 _x39 _x40 _x41 _x30 _x26 _x24 _x22 _x23 _x38
theorem c9756 (_x4 : p false 0 4) (_x1 : ¬ p false 0 1) (_x3 : ¬ p false 0 3) (_x17 : ¬ p false 3 5) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 5 := Classical.byContradiction (fun t => c9751 h t _x1 _x3 _x17 _x39 _x26 _x29)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p false 1 2 := Classical.byContradiction (fun t => c9741 h t _x3 _x17 _x39 _x26 _x29)
  have h3 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h4 : p false 0 2 := Classical.byContradiction (fun t => c9727 h t _x17 _x39 _x26 _x29)
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h7 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h8 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h9 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h10 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h9)
  have h11 : ¬ p false 1 3 := fun t => c192 h _x4 h4 h2 t h7 h10
  have h12 : ¬ p false 3 4 := fun t => c9752 h t h11 _x4 h0 _x1 h2 h4 _x17 h7 h8 _x29
  have h13 : p true 3 4 := Classical.byContradiction (fun t => c16 h h12 t)
  have h14 : ¬ p false 1 4 := fun t => c9753 h t h12 _x4 h0 h1 h2 _x3 h4 h5 h7 h8 h10
  have h15 : p true 1 4 := Classical.byContradiction (fun t => c9 h h14 t)
  have h16 : ¬ p false 0 5 := fun t => c7730 h h2 _x1 h0 h10 h12 _x4 t _x3 _x29 h14 _x17
  have h17 : ¬ p true 1 2 := fun t => c7932 h t _x29 h14 _x17
  have h18 : ¬ p true 0 2 := fun t => c7804 h t h8 _x26 _x29 h15 h6
  have h19 : ¬ p true 1 6 := fun t => c9754 h t h16 h14 h13 _x4 _x1 h3 _x17 _x39 _x26 _x29
  have h20 : p true 5 6 := Classical.byContradiction (fun t => c9755 h t h19 h18 h17 h15 h1 h3 h6 _x39 h8 h9 _x26)
  have h21 : ¬ p true 0 6 := fun t => c503 h t h1 _x29 h13 h8 h20
  have h22 : ¬ p true 2 4 := fun t => c7166 h _x26 h13 h20 _x1 h17 t _x29 h14 _x17
  have h23 : p true 2 5 := Classical.byContradiction (fun t => c2764 h h20 h13 h18 h17 t h15 h22 h1 h8 _x29 h3 _x26)
  have h24 : p true 2 3 := Classical.byContradiction (fun t => c1611 h h18 h17 t h22 h21 h19 _x39 h9)
  exact c55 h h3 h1 h15 h8 h23 h24
theorem c9757 (_x32 : p true 1 6) (_x13 : p false 2 4) (_x28 : ¬ p true 1 2) (_x30 : p true 1 4) (_x16 : p false 3 4) (_x25 : p true 0 4) (_x7 : p false 1 2) (_x24 : p true 0 3) (_x38 : p true 3 5) (_x18 : p false 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h1 : ¬ p true 0 2 := fun t => c7804 h t h0 _x26 _x29 _x30 _x38
  have h2 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h3 : ¬ p true 0 6 := fun t => c575 h t _x24 _x38 h0 _x30 _x32
  have h4 : ¬ p true 5 6 := fun t => c577 h _x25 _x24 _x38 t _x32 _x30
  have h5 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h4)
  have h6 : ¬ p true 1 5 := fun t => c6915 h h2 h4 h1 _x28 _x24 h3 _x29 _x38 _x26 t _x30 _x25 _x16
  have h7 : ¬ p false 1 5 := fun t => c756 h t _x7 _x13 _x16 _x18 h5
  exact c10 h h7 h6
theorem c9758 (_x16 : p false 3 4) (_x1 : ¬ p false 0 1) (_x3 : ¬ p false 0 3) (_x17 : ¬ p false 3 5) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : ¬ p false 0 4 := fun t => c9756 h t _x1 _x3 _x17 _x39 _x26 _x29
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c4 h h1 t)
  have h3 : ¬ p true 2 5 := fun t => c9750 h h2 t h0 _x3 _x17 _x39 _x26 _x29
  have h4 : p false 1 2 := Classical.byContradiction (fun t => c9741 h t _x3 _x17 _x39 _x26 _x29)
  have h5 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h6 : p false 0 2 := Classical.byContradiction (fun t => c9727 h t _x17 _x39 _x26 _x29)
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h8 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h9 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h10 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h11 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h12 : ¬ p false 1 4 := fun t => c194 h h7 h6 h4 t _x16 h9
  have h13 : p true 1 4 := Classical.byContradiction (fun t => c9 h h12 t)
  have h14 : ¬ p true 1 2 := fun t => c7932 h t _x29 h12 _x17
  have h15 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 h12 _x17)
  have h16 : ¬ p true 0 2 := fun t => c7804 h t h10 _x26 _x29 h13 h8
  have h17 : ¬ p true 1 6 := fun t => c9757 h t h15 h14 h13 _x16 h2 h4 h5 h8 h9 _x26 _x29
  have h18 : p true 5 6 := Classical.byContradiction (fun t => c9755 h t h17 h16 h14 h13 h0 h5 h8 _x39 h10 h11 _x26)
  have h19 : ¬ p true 0 6 := fun t => c551 h t h5 _x29 h13 h10 h18
  have h20 : p true 2 3 := Classical.byContradiction (fun t => c7174 h t h3 h2 _x16 h18 _x1 h14 _x29 h12 _x17)
  have h21 : p true 2 4 := Classical.byContradiction (fun t => c1601 h h16 h14 t h3 h19 h17 _x39 h11)
  exact c35 h _x26 h0 _x29 h20 h21 h10
theorem c9759 (_x28 : p true 1 2) (_x32 : p true 1 6) (_x31 : p true 1 5) (_x37 : p true 3 4) (_x25 : p true 0 4) (_x22 : p true 0 1) (_x38 : p true 3 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h1 : ¬ p true 0 2 := fun t => c71 h _x26 t _x28 _x29 _x37 h0
  have h2 : ¬ p true 2 3 := fun t => c23 h _x26 _x22 _x28 t _x37 h0
  exact c9525 h _x37 _x32 h1 _x38 h2 _x28 _x25 _x31 _x26 _x29
theorem c9760 (_x23 : p true 0 2) (_x31 : p true 1 5) (_x37 : p true 3 4) (_x22 : p true 0 1) (_x38 : p true 3 5) (_x40 : p true 4 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 2 3 := fun t => c5792 h t _x29 _x38 _x23
  have h1 : ¬ p true 2 3 := fun t => c69 h _x23 _x22 _x31 _x40 _x37 t
  exact c12 h h0 h1
theorem c9761 (_x32 : p true 1 6) (_x31 : p true 1 5) (_x37 : p true 3 4) (_x35 : ¬ p true 2 5) (_x25 : p true 0 4) (_x22 : p true 0 1) (_x7 : p false 1 2) (_x17 : ¬ p false 3 5) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : ¬ p true 0 2 := fun t => c9760 h t _x31 _x37 _x22 h1 h0 _x29
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c9727 h t _x17 _x39 _x26 _x29)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h5 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h6 : ¬ p true 5 6 := fun t => c597 h _x26 _x25 _x37 _x29 _x32 t
  have h7 : ¬ p true 0 6 := fun t => c605 h t _x25 h0 h1 _x29 _x32
  have h8 : ¬ p true 1 2 := fun t => c9759 h t _x32 _x31 _x37 _x25 _x22 h1 _x26 _x29
  have h9 : p true 2 3 := Classical.byContradiction (fun t => c1603 h h2 h8 t _x35 h7 _x39 h5 h6)
  exact c9539 h h9 h2 h8 h7 _x37 _x32 h4 _x7 h3 _x25 _x22 _x31 _x26 _x29
theorem c9762 (_x31 : p true 1 5) (_x1 : ¬ p false 0 1) (_x3 : ¬ p false 0 3) (_x17 : ¬ p false 3 5) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 3 4 := fun t => c9758 h t _x1 _x3 _x17 _x39 _x26 _x29
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c16 h h0 t)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : ¬ p false 0 4 := fun t => c9756 h t _x1 _x3 _x17 _x39 _x26 _x29
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c4 h h3 t)
  have h5 : ¬ p true 2 5 := fun t => c9750 h h4 t h2 _x3 _x17 _x39 _x26 _x29
  have h6 : p false 1 2 := Classical.byContradiction (fun t => c9741 h t _x3 _x17 _x39 _x26 _x29)
  have h7 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h8 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h9 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h10 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h11 : ¬ p true 0 2 := fun t => c9760 h t _x31 h1 h2 h8 h9 _x29
  have h12 : ¬ p true 1 6 := fun t => c9761 h t _x31 h1 h5 h4 h2 h6 _x17 _x39 _x26 _x29
  have h13 : ¬ p true 1 2 := fun t => c9737 h h4 _x31 h11 h2 t h7 _x17 _x39 _x26 _x29
  have h14 : p true 2 4 := Classical.byContradiction (fun t => c9548 h _x39 h12 h1 h11 h5 t h13 h4 _x31 h10 _x29)
  have h15 : ¬ p true 2 3 := fun t => c35 h _x26 h2 _x29 t h14 h9
  have h16 : p true 5 6 := Classical.byContradiction (fun t => c1602 h h11 h13 h15 h5 h12 _x39 h10 t)
  have h17 : p true 0 6 := Classical.byContradiction (fun t => c1606 h h11 h13 h15 h5 t h12 _x39 h10)
  exact c595 h h17 h4 h1 _x29 _x31 h16
theorem c9763 (_x32 : p true 1 6) (_x23 : ¬ p true 0 2) (_x28 : ¬ p true 1 2) (_x37 : p true 3 4) (_x35 : ¬ p true 2 5) (_x25 : p true 0 4) (_x22 : p true 0 1) (_x38 : p true 3 5) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h1 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h2 : ¬ p true 5 6 := fun t => c597 h _x26 _x25 _x37 _x29 _x32 t
  have h3 : ¬ p true 0 6 := fun t => c605 h t _x25 h0 _x38 _x29 _x32
  have h4 : p true 2 3 := Classical.byContradiction (fun t => c1603 h _x23 _x28 t _x35 h3 _x39 h1 h2)
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c1598 h _x23 _x28 t _x35 h3 _x39 h1 h2)
  exact c35 h _x26 _x22 _x29 h4 h5 h0
theorem c9764 (_x1 : ¬ p false 0 1) (_x3 : ¬ p false 0 3) (_x17 : ¬ p false 3 5) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c9727 h t _x17 _x39 _x26 _x29)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h4 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h5 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h5)
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h8 : p false 2 5 := Classical.byContradiction (fun t => c9751 h t _x1 _x3 _x17 _x39 _x26 _x29)
  have h9 : ¬ p false 0 4 := fun t => c9756 h t _x1 _x3 _x17 _x39 _x26 _x29
  have h10 : p true 0 4 := Classical.byContradiction (fun t => c4 h h9 t)
  have h11 : ¬ p true 2 5 := fun t => c9750 h h10 t h7 _x3 _x17 _x39 _x26 _x29
  have h12 : ¬ p false 3 4 := fun t => c9758 h t _x1 _x3 _x17 _x39 _x26 _x29
  have h13 : p true 3 4 := Classical.byContradiction (fun t => c16 h h12 t)
  have h14 : ¬ p true 1 5 := fun t => c9762 h t _x1 _x3 _x17 _x39 _x26 _x29
  have h15 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h14)
  have h16 : ¬ p false 1 4 := fun t => c450 h h2 h1 h8 h15 t h6
  have h17 : p true 1 4 := Classical.byContradiction (fun t => c9 h h16 t)
  have h18 : ¬ p true 1 2 := fun t => c7932 h t _x29 h16 _x17
  have h19 : ¬ p true 0 2 := fun t => c7804 h t h4 _x26 _x29 h17 h3
  have h20 : ¬ p true 1 6 := fun t => c9763 h t h19 h18 h13 h11 h10 h7 h3 _x39 _x26 _x29
  have h21 : p true 5 6 := Classical.byContradiction (fun t => c9755 h t h20 h19 h18 h17 h7 h0 h3 _x39 h4 h5 _x26)
  have h22 : ¬ p true 2 4 := fun t => c7166 h _x26 h13 h21 _x1 h18 t _x29 h16 _x17
  exact c2764 h h21 h13 h19 h18 h11 h17 h22 h7 h4 _x29 h0 _x26
theorem c9765 (_x22 : p true 0 1) (_x14 : ¬ p false 2 5) (_x9 : p false 1 4) (_x3 : ¬ p false 0 3) (_x17 : ¬ p false 3 5) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c9727 h t _x17 _x39 _x26 _x29)
  have h2 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h3 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h3)
  have h5 : p false 0 1 := Classical.byContradiction (fun t => c9764 h t _x3 _x17 _x39 _x26 _x29)
  have h6 : ¬ p false 2 3 := fun t => c176 h h1 h5 _x9 h4 h2 t
  have h7 : p true 2 3 := Classical.byContradiction (fun t => c12 h h6 t)
  have h8 : p false 1 2 := Classical.byContradiction (fun t => c9741 h t _x3 _x17 _x39 _x26 _x29)
  have h9 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h10 : ¬ p false 3 4 := fun t => c194 h h9 h1 h8 _x9 t h2
  have h11 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h12 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h13 : ¬ p true 2 4 := fun t => c35 h _x26 _x22 _x29 h7 t h12
  have h14 : ¬ p true 0 4 := fun t => c9750 h t h0 _x22 _x3 _x17 _x39 _x26 _x29
  have h15 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h13)
  have h16 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h14)
  have h17 : ¬ p false 1 3 := fun t => c210 h h9 h1 h15 _x9 t h2
  have h18 : ¬ p false 2 6 := fun t => c9745 h _x9 h10 h16 t _x14 _x22 _x3 _x17 _x39 _x26 _x29
  have h19 : p true 2 6 := Classical.byContradiction (fun t => c15 h h18 t)
  have h20 : ¬ p true 1 6 := fun t => c353 h _x26 h11 _x29 t h19 h0
  have h21 : ¬ p true 5 6 := fun t => c277 h _x26 _x22 _x29 h7 h19 t
  have h22 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h20)
  have h23 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h21)
  have h24 : ¬ p false 4 5 := fun t => c428 h h1 h5 h22 h23 t h15
  have h25 : ¬ p false 1 5 := fun t => c416 h h1 h5 t h23 h4 h15
  have h26 : ¬ p false 0 5 := fun t => c432 h t h1 h8 _x9 h4 h23
  exact c1686 h _x3 h17 h6 h10 h26 h25 _x14 h24
theorem c9766 (_x15 : p false 2 6) (_x8 : ¬ p false 1 3) (_x4 : p false 0 4) (_x14 : ¬ p false 2 5) (_x12 : ¬ p false 2 3) (_x16 : ¬ p false 3 4) (_x9 : p false 1 4) (_x1 : p false 0 1) (_x7 : p false 1 2) (_x3 : ¬ p false 0 3) (_x2 : p false 0 2) (_x6 : p false 0 6) (_x20 : p false 4 6) : False := by
  have h0 : ¬ p false 5 6 := fun t => c8164 h t _x14 _x8 _x12 _x9 _x6 _x16 _x15 _x3 _x2 _x7 _x4
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c6360 h t _x8 _x4 _x16 _x9 _x1 _x15 _x20 _x3 _x14 _x12 _x2)
  have h2 : ¬ p false 4 5 := fun t => c498 h _x6 h1 t _x9 _x7 _x15
  have h3 : ¬ p false 1 5 := fun t => c488 h h1 _x4 _x20 _x15 _x7 t
  exact c1682 h _x3 _x8 _x12 _x16 h3 _x14 h2 h0
theorem c9767 (_x21 : p false 5 6) (_x8 : ¬ p false 1 3) (_x4 : p false 0 4) (_x14 : ¬ p false 2 5) (_x12 : ¬ p false 2 3) (_x16 : ¬ p false 3 4) (_x9 : p false 1 4) (_x7 : p false 1 2) (_x3 : ¬ p false 0 3) (_x2 : p false 0 2) (_x6 : p false 0 6) (_x20 : p false 4 6) : False := by
  have h0 : ¬ p false 0 5 := fun t => c432 h t _x2 _x7 _x9 _x20 _x21
  have h1 : ¬ p false 4 5 := fun t => c430 h _x6 _x2 _x7 _x9 t _x21
  have h2 : ¬ p false 1 5 := fun t => c436 h _x4 _x2 _x7 t _x21 _x20
  exact c1686 h _x3 _x8 _x12 _x16 h0 h2 _x14 h1
theorem c9768 (_x10 : p false 1 5) (_x13 : p false 2 4) (_x21 : ¬ p false 5 6) (_x11 : p false 1 6) (_x8 : ¬ p false 1 3) (_x14 : ¬ p false 2 5) (_x12 : ¬ p false 2 3) (_x16 : ¬ p false 3 4) (_x7 : p false 1 2) (_x3 : ¬ p false 0 3) (_x2 : p false 0 2) (_x6 : p false 0 6) (_x20 : p false 4 6) : False := by
  have h0 : ¬ p false 4 5 := fun t => c434 h _x6 _x2 _x7 _x10 t _x20
  have h1 : ¬ p false 0 5 := fun t => c448 h t _x2 _x13 _x20 _x11 _x10
  exact c1683 h _x3 _x8 _x12 _x16 h1 _x14 h0 _x21
theorem c9769 (_x13 : p false 2 4) (_x21 : ¬ p false 5 6) (_x20 : p false 4 6) (_x11 : p false 1 6) (_x8 : ¬ p false 1 3) (_x14 : ¬ p false 2 5) (_x12 : ¬ p false 2 3) (_x16 : ¬ p false 3 4) (_x7 : p false 1 2) (_x3 : ¬ p false 0 3) (_x2 : p false 0 2) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p false 1 5 := fun t => c9768 h t _x13 _x21 _x11 _x8 _x14 _x12 _x16 _x7 _x3 _x2 _x6 _x20
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c1682 h _x3 _x8 _x12 _x16 h0 _x14 t _x21)
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c1685 h _x3 _x8 _x12 _x16 t h0 _x14 _x21)
  exact c438 h h2 _x2 _x7 _x11 _x20 h1
theorem c9770 (_x4 : p false 0 4) (_x14 : ¬ p false 2 5) (_x9 : p false 1 4) (_x1 : p false 0 1) (_x7 : p false 1 2) (_x3 : ¬ p false 0 3) (_x2 : p false 0 2) (_x6 : p false 0 6) (_x18 : p false 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : ¬ p false 3 4 := fun t => c194 h _x6 _x2 _x7 _x9 t _x18
  have h2 : p true 3 4 := Classical.byContradiction (fun t => c16 h h1 t)
  have h3 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h3)
  have h5 : ¬ p false 2 3 := fun t => c176 h _x2 _x1 _x9 h4 _x18 t
  have h6 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h7 : ¬ p false 1 3 := fun t => c192 h _x4 _x2 _x7 t _x18 h4
  have h8 : ¬ p false 2 6 := fun t => c9766 h t h7 _x4 _x14 h5 h1 _x9 _x1 _x7 _x3 _x2 _x6 h4
  have h9 : p true 2 6 := Classical.byContradiction (fun t => c15 h h8 t)
  have h10 : ¬ p true 1 6 := fun t => c353 h _x26 h6 _x29 t h9 h0
  have h11 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h10)
  have h12 : ¬ p false 5 6 := fun t => c9767 h t h7 _x4 _x14 h5 h1 _x9 _x7 _x3 _x2 _x6 h4
  have h13 : p true 5 6 := Classical.byContradiction (fun t => c21 h h12 t)
  have h14 : ¬ p true 2 4 := fun t => c685 h _x26 h6 h2 t h9 h13
  have h15 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h14)
  exact c9769 h h15 h12 h4 h11 h7 _x14 h5 h1 _x7 _x3 _x2 _x6
theorem c9771 (_x32 : p true 1 6) (_x14 : ¬ p false 2 5) (_x9 : p false 1 4) (_x3 : ¬ p false 0 3) (_x17 : ¬ p false 3 5) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c9727 h t _x17 _x39 _x26 _x29)
  have h2 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h3 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h3)
  have h5 : p false 0 1 := Classical.byContradiction (fun t => c9764 h t _x3 _x17 _x39 _x26 _x29)
  have h6 : ¬ p false 2 3 := fun t => c176 h h1 h5 _x9 h4 h2 t
  have h7 : p true 2 3 := Classical.byContradiction (fun t => c12 h h6 t)
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h9 : p false 1 2 := Classical.byContradiction (fun t => c9741 h t _x3 _x17 _x39 _x26 _x29)
  have h10 : ¬ p false 0 4 := fun t => c9770 h t _x14 _x9 h5 h9 _x3 h1 h8 h2 _x26 _x29
  have h11 : p true 0 4 := Classical.byContradiction (fun t => c4 h h10 t)
  have h12 : ¬ p true 1 4 := fun t => c133 h _x26 h11 t _x29 h7 h0
  have h13 : ¬ p true 0 1 := fun t => c9765 h t _x14 _x9 _x3 _x17 _x39 _x26 _x29
  have h14 : ¬ p true 1 2 := fun t => c9740 h _x14 h5 _x9 t _x3 h1 h8 h2 _x26 _x29
  have h15 : ¬ p false 3 4 := fun t => c194 h h8 h1 h9 _x9 t h2
  have h16 : p true 3 4 := Classical.byContradiction (fun t => c16 h h15 t)
  have h17 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h18 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h19 : ¬ p true 0 6 := fun t => c621 h t _x26 h18 h16 _x29 _x32
  have h20 : ¬ p true 2 6 := fun t => c353 h _x26 h17 _x29 _x32 t h0
  have h21 : ¬ p true 5 6 := fun t => c597 h _x26 h11 h16 _x29 _x32 t
  have h22 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h20)
  have h23 : p true 1 5 := Classical.byContradiction (fun t => c1401 h h13 h14 h12 t h19 h20 _x39 h3)
  have h24 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h21)
  have h25 : ¬ p true 2 4 := fun t => c113 h h11 h17 _x29 h23 h0 t
  have h26 : ¬ p false 4 5 := fun t => c400 h h1 h5 _x9 t h24 h22
  have h27 : ¬ p false 0 5 := fun t => c432 h t h1 h9 _x9 h4 h24
  have h28 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h25)
  have h29 : ¬ p false 1 3 := fun t => c210 h h8 h1 h28 _x9 t h2
  have h30 : ¬ p false 1 5 := fun t => c416 h h1 h5 t h24 h4 h28
  exact c1686 h _x3 h29 h6 h15 h27 h30 _x14 h26
theorem c9772 (_x42 : ¬ p true 5 6) (_x30 : ¬ p true 1 4) (_x25 : p true 0 4) (_x22 : ¬ p true 0 1) (_x28 : ¬ p true 1 2) (_x14 : ¬ p false 2 5) (_x9 : p false 1 4) (_x1 : p false 0 1) (_x7 : p false 1 2) (_x3 : ¬ p false 0 3) (_x2 : p false 0 2) (_x6 : p false 0 6) (_x38 : p true 3 5) (_x39 : ¬ p true 3 6) (_x41 : ¬ p true 4 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h2 : ¬ p false 3 4 := fun t => c194 h _x6 _x2 _x7 _x9 t h1
  have h3 : p true 3 4 := Classical.byContradiction (fun t => c16 h h2 t)
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h5 : ¬ p false 2 3 := fun t => c176 h _x2 _x1 _x9 h4 h1 t
  have h6 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h7 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h8 : p true 1 5 := Classical.byContradiction (fun t => c9061 h _x42 _x38 _x39 _x22 _x30 h3 _x25 _x28 h0 t _x41)
  have h9 : ¬ p false 0 5 := fun t => c432 h t _x2 _x7 _x9 h4 h7
  have h10 : ¬ p false 4 5 := fun t => c430 h _x6 _x2 _x7 _x9 t h7
  have h11 : ¬ p true 2 4 := fun t => c113 h _x25 h6 _x29 h8 h0 t
  have h12 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h11)
  have h13 : ¬ p false 1 3 := fun t => c210 h _x6 _x2 h12 _x9 t h1
  have h14 : ¬ p false 1 5 := fun t => c416 h _x2 _x1 t h7 h4 h12
  exact c1686 h _x3 h13 h5 h2 h9 h14 _x14 h10
theorem c9773 (_x14 : ¬ p false 2 5) (_x9 : p false 1 4) (_x3 : ¬ p false 0 3) (_x17 : ¬ p false 3 5) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 2 := Classical.byContradiction (fun t => c9727 h t _x17 _x39 _x26 _x29)
  have h1 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h2 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h2)
  have h4 : p false 0 1 := Classical.byContradiction (fun t => c9764 h t _x3 _x17 _x39 _x26 _x29)
  have h5 : ¬ p false 2 3 := fun t => c176 h h0 h4 _x9 h3 h1 t
  have h6 : p true 2 3 := Classical.byContradiction (fun t => c12 h h5 t)
  have h7 : p false 1 2 := Classical.byContradiction (fun t => c9741 h t _x3 _x17 _x39 _x26 _x29)
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h9 : ¬ p false 3 4 := fun t => c194 h h8 h0 h7 _x9 t h1
  have h10 : p true 3 4 := Classical.byContradiction (fun t => c16 h h9 t)
  have h11 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h12 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h13 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h14 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h15 : ¬ p true 1 2 := fun t => c9740 h _x14 h4 _x9 t _x3 h0 h8 h1 _x26 _x29
  have h16 : ¬ p true 0 1 := fun t => c9765 h t _x14 _x9 _x3 _x17 _x39 _x26 _x29
  have h17 : ¬ p false 0 4 := fun t => c9770 h t _x14 _x9 h4 h7 _x3 h0 h8 h1 _x26 _x29
  have h18 : p true 0 4 := Classical.byContradiction (fun t => c4 h h17 t)
  have h19 : ¬ p true 1 4 := fun t => c133 h _x26 h18 t _x29 h6 h14
  have h20 : ¬ p true 1 6 := fun t => c9771 h t _x14 _x9 _x3 _x17 _x39 _x26 _x29
  have h21 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h20)
  have h22 : p true 5 6 := Classical.byContradiction (fun t => c9772 h t h19 h18 h16 h15 _x14 _x9 h4 h7 _x3 h0 h8 h12 _x39 h2 _x29)
  have h23 : ¬ p true 0 6 := fun t => c715 h t h18 h10 h6 h14 h22
  have h24 : ¬ p true 2 6 := fun t => c681 h h18 h11 h6 t h22 h13
  have h25 : p true 1 5 := Classical.byContradiction (fun t => c1401 h h16 h15 h19 t h23 h24 _x39 h2)
  have h26 : ¬ p true 2 4 := fun t => c113 h h18 h11 _x29 h25 h14 t
  have h27 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h26)
  have h28 : ¬ p false 1 3 := fun t => c210 h h8 h0 h27 _x9 t h1
  have h29 : p false 5 6 := Classical.byContradiction (fun t => c9769 h h27 t h3 h21 h28 _x14 h5 h9 h7 _x3 h0 h8)
  have h30 : ¬ p false 0 5 := fun t => c432 h t h0 h7 _x9 h3 h29
  have h31 : ¬ p false 4 5 := fun t => c430 h h8 h0 h7 _x9 t h29
  have h32 : ¬ p false 1 5 := fun t => c416 h h0 h4 t h29 h3 h27
  exact c1686 h _x3 h28 h5 h9 h30 h32 _x14 h31
theorem c9774 (_x9 : p false 1 4) (_x3 : ¬ p false 0 3) (_x17 : ¬ p false 3 5) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c9764 h t _x3 _x17 _x39 _x26 _x29)
  have h1 : p false 1 2 := Classical.byContradiction (fun t => c9741 h t _x3 _x17 _x39 _x26 _x29)
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c9727 h t _x17 _x39 _x26 _x29)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h4 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h5 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h5)
  have h7 : ¬ p false 3 4 := fun t => c194 h h3 h2 h1 _x9 t h4
  have h8 : ¬ p false 2 3 := fun t => c176 h h2 h0 _x9 h6 h4 t
  have h9 : p true 2 3 := Classical.byContradiction (fun t => c12 h h8 t)
  have h10 : p false 2 5 := Classical.byContradiction (fun t => c9773 h t _x9 _x3 _x17 _x39 _x26 _x29)
  have h11 : ¬ p false 5 6 := fun t => c404 h h2 h0 _x9 h6 t h10
  have h12 : ¬ p false 4 5 := fun t => c386 h h3 h0 h1 h10 t h6
  have h13 : ¬ p false 1 5 := fun t => c450 h h3 h2 h10 t _x9 h6
  have h14 : ¬ p false 0 5 := fun t => c494 h h3 t h10 h1 _x9 h6
  have h15 : p true 1 5 := Classical.byContradiction (fun t => c10 h h13 t)
  have h16 : p false 1 3 := Classical.byContradiction (fun t => c1684 h _x3 t h8 h7 h14 h13 h12 h11)
  have h17 : ¬ p false 2 4 := fun t => c164 h h2 h0 h16 h4 h6 t
  have h18 : ¬ p false 0 4 := fun t => c192 h t h2 h1 h16 h4 h6
  have h19 : p true 2 4 := Classical.byContradiction (fun t => c13 h h17 t)
  have h20 : p true 0 4 := Classical.byContradiction (fun t => c4 h h18 t)
  exact c137 h _x26 h20 h19 h9 _x29 h15
theorem c9775 (_x21 : p false 5 6) (_x12 : ¬ p false 2 3) (_x4 : p false 0 4) (_x14 : ¬ p false 2 5) (_x16 : ¬ p false 3 4) (_x8 : ¬ p false 1 3) (_x13 : p false 2 4) (_x1 : p false 0 1) (_x7 : p false 1 2) (_x3 : ¬ p false 0 3) (_x2 : p false 0 2) (_x6 : p false 0 6) (_x20 : p false 4 6) : False := by
  have h0 : ¬ p false 0 5 := fun t => c384 h t _x1 _x7 _x13 _x20 _x21
  have h1 : ¬ p false 1 5 := fun t => c436 h _x4 _x2 _x7 t _x21 _x20
  have h2 : ¬ p false 4 5 := fun t => c382 h _x6 _x1 _x7 _x13 t _x21
  exact c1686 h _x3 _x8 _x12 _x16 h0 h1 _x14 h2
theorem c9776 (_x4 : p false 0 4) (_x14 : ¬ p false 2 5) (_x13 : p false 2 4) (_x30 : p true 1 4) (_x1 : p false 0 1) (_x7 : p false 1 2) (_x3 : ¬ p false 0 3) (_x2 : p false 0 2) (_x6 : p false 0 6) (_x18 : p false 3 6) (_x20 : p false 4 6) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : ¬ p false 3 4 := fun t => c146 h _x6 _x1 _x7 _x13 t _x18
  have h2 : p true 3 4 := Classical.byContradiction (fun t => c16 h h1 t)
  have h3 : ¬ p false 1 3 := fun t => c164 h _x2 _x1 t _x18 _x20 _x13
  have h4 : ¬ p false 2 3 := fun t => c144 h _x4 _x1 _x7 t _x18 _x20
  have h5 : p true 2 3 := Classical.byContradiction (fun t => c12 h h4 t)
  have h6 : ¬ p false 5 6 := fun t => c9775 h t h4 _x4 _x14 h1 h3 _x13 _x1 _x7 _x3 _x2 _x6 _x20
  have h7 : p true 5 6 := Classical.byContradiction (fun t => c21 h h6 t)
  have h8 : ¬ p false 1 6 := fun t => c9769 h _x13 h6 _x20 t h3 _x14 h4 h1 _x7 _x3 _x2 _x6
  have h9 : ¬ p true 1 6 := fun t => c835 h t _x30 h2 h5 h0 h7
  exact c11 h h8 h9
theorem c9777 (_x14 : ¬ p false 2 5) (_x3 : ¬ p false 0 3) (_x17 : ¬ p false 3 5) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h2 : ¬ p false 1 4 := fun t => c9774 h t _x3 _x17 _x39 _x26 _x29
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c9 h h2 t)
  have h4 : ¬ p true 0 2 := fun t => c7804 h t h1 _x26 _x29 h3 h0
  have h5 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 h2 _x17)
  have h6 : ¬ p true 1 2 := fun t => c7932 h t _x29 h2 _x17
  have h7 : p false 0 1 := Classical.byContradiction (fun t => c9764 h t _x3 _x17 _x39 _x26 _x29)
  have h8 : p false 1 2 := Classical.byContradiction (fun t => c9741 h t _x3 _x17 _x39 _x26 _x29)
  have h9 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h10 : p false 0 2 := Classical.byContradiction (fun t => c9727 h t _x17 _x39 _x26 _x29)
  have h11 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h12 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h13 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h14 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h13)
  have h15 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h16 : ¬ p true 2 4 := fun t => c111 h _x26 h9 _x29 h3 t h15
  have h17 : ¬ p false 0 4 := fun t => c9776 h t _x14 h5 h3 h7 h8 _x3 h10 h11 h12 h14
  have h18 : p true 0 4 := Classical.byContradiction (fun t => c4 h h17 t)
  have h19 : ¬ p true 2 3 := fun t => c133 h _x26 h18 h3 _x29 t h15
  exact c9749 h h3 h16 h19 h18 h6 h4 h9 h0 _x39 _x26 _x29
theorem c9778 (_x4 : p false 0 4) (_x10 : ¬ p false 1 5) (_x19 : ¬ p false 4 5) (_x14 : p false 2 5) (_x16 : ¬ p false 3 4) (_x8 : ¬ p false 1 3) (_x30 : p true 1 4) (_x1 : p false 0 1) (_x7 : p false 1 2) (_x3 : ¬ p false 0 3) (_x18 : p false 3 6) (_x20 : p false 4 6) (_x26 : p true 0 5) : False := by
  have h0 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h2 : ¬ p false 2 3 := fun t => c144 h _x4 _x1 _x7 t _x18 _x20
  have h3 : ¬ p false 5 6 := fun t => c388 h _x4 _x1 _x7 _x14 t _x20
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c1684 h _x3 _x8 h2 _x16 t _x10 _x19 h3)
  have h5 : p true 5 6 := Classical.byContradiction (fun t => c21 h h3 t)
  have h6 : ¬ p false 1 6 := fun t => c486 h h4 _x4 _x20 t _x7 _x14
  have h7 : ¬ p true 1 6 := fun t => c565 h _x26 h1 h0 _x30 t h5
  exact c11 h h6 h7
theorem c9779 (_x33 : p true 2 3) (_x27 : ¬ p true 0 6) (_x42 : ¬ p true 5 6) (_x25 : p true 0 4) (_x31 : p true 1 5) (_x23 : ¬ p true 0 2) (_x28 : ¬ p true 1 2) (_x30 : p true 1 4) (_x24 : p true 0 3) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h1 : ¬ p true 2 4 := fun t => c119 h _x26 _x24 _x33 t _x30 _x31
  have h2 : ¬ p true 2 5 := fun t => c133 h _x26 _x25 _x30 _x29 _x33 t
  exact c1598 h _x23 _x28 h1 h2 _x27 _x39 h0 _x42
theorem c9780 (_x27 : ¬ p true 0 6) (_x42 : ¬ p true 5 6) (_x25 : p true 0 4) (_x31 : p true 1 5) (_x23 : ¬ p true 0 2) (_x28 : ¬ p true 1 2) (_x30 : p true 1 4) (_x24 : p true 0 3) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h1 : ¬ p true 2 3 := fun t => c9779 h t _x27 _x42 _x25 _x31 _x23 _x28 _x30 _x24 _x39 _x26 _x29
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c1603 h _x23 _x28 h1 t _x27 _x39 h0 _x42)
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c1608 h _x23 _x28 h1 t _x27 _x39 h0 _x42)
  exact c111 h _x26 _x24 _x29 _x30 h3 h2
theorem c9781 (_x42 : ¬ p true 5 6) (_x3 : ¬ p false 0 3) (_x17 : ¬ p false 3 5) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h0)
  have h2 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h3 : p false 1 2 := Classical.byContradiction (fun t => c9741 h t _x3 _x17 _x39 _x26 _x29)
  have h4 : p false 0 1 := Classical.byContradiction (fun t => c9764 h t _x3 _x17 _x39 _x26 _x29)
  have h5 : ¬ p false 1 4 := fun t => c9774 h t _x3 _x17 _x39 _x26 _x29
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c9 h h5 t)
  have h7 : p false 0 2 := Classical.byContradiction (fun t => c9727 h t _x17 _x39 _x26 _x29)
  have h8 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 h5 _x17)
  have h9 : ¬ p false 1 3 := fun t => c164 h h7 h4 t h2 h1 h8
  have h10 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h11 : ¬ p false 3 4 := fun t => c146 h h10 h4 h3 h8 t h2
  have h12 : p false 2 5 := Classical.byContradiction (fun t => c9777 h t _x3 _x17 _x39 _x26 _x29)
  have h13 : ¬ p false 4 5 := fun t => c386 h h10 h4 h3 h12 t h1
  have h14 : ¬ p false 1 5 := fun t => c406 h h10 h4 t h12 h8 h1
  have h15 : ¬ p false 0 4 := fun t => c9778 h t h14 h13 h12 h11 h9 h6 h4 h3 _x3 h2 h1 _x26
  have h16 : p true 0 4 := Classical.byContradiction (fun t => c4 h h15 t)
  have h17 : p true 1 5 := Classical.byContradiction (fun t => c10 h h14 t)
  have h18 : p true 3 4 := Classical.byContradiction (fun t => c16 h h11 t)
  have h19 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h20 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h21 : ¬ p true 0 2 := fun t => c7804 h t h20 _x26 _x29 h6 h19
  have h22 : ¬ p true 1 2 := fun t => c7932 h t _x29 h5 _x17
  have h23 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h24 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h25 : p true 0 6 := Classical.byContradiction (fun t => c9780 h t _x42 h16 h17 h21 h22 h6 h23 _x39 _x26 _x29)
  have h26 : ¬ p true 1 6 := fun t => c575 h h25 h23 h19 h20 h6 t
  have h27 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h26)
  have h28 : ¬ p false 2 3 := fun t => c6717 h h8 _x42 h12 _x39 h6 h26 h20 h0 h17 h24 _x26 h4 t h21 h19 _x29
  have h29 : ¬ p true 2 5 := fun t => c6715 h t h16 _x42 h23 _x39 h6 h26 h20 h0 h17 _x26 h21 _x29
  have h30 : ¬ p true 2 4 := fun t => c6179 h h23 h27 h24 h15 t h5 h1 h6 h2 h4 h12 h28 h7 _x17
  exact c9548 h _x39 h26 h18 h21 h29 h30 h22 h16 h17 h0 _x29
theorem c9782 (_x35 : p true 2 5) (_x25 : p true 0 4) (_x28 : ¬ p true 1 2) (_x30 : p true 1 4) (_x24 : p true 0 3) (_x38 : p true 3 5) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h1 : ¬ p true 0 2 := fun t => c7804 h t h0 _x26 _x29 _x30 _x38
  have h2 : ¬ p true 2 4 := fun t => c111 h _x26 _x24 _x29 _x30 t _x35
  have h3 : ¬ p true 2 3 := fun t => c133 h _x26 _x25 _x30 _x29 t _x35
  exact c9749 h _x30 h2 h3 _x25 _x28 h1 _x24 _x38 _x39 _x26 _x29
theorem c9783 (_x3 : ¬ p false 0 3) (_x17 : ¬ p false 3 5) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 2 := Classical.byContradiction (fun t => c9727 h t _x17 _x39 _x26 _x29)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h4 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h5 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h5)
  have h7 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h8 : p false 1 2 := Classical.byContradiction (fun t => c9741 h t _x3 _x17 _x39 _x26 _x29)
  have h9 : p false 0 1 := Classical.byContradiction (fun t => c9764 h t _x3 _x17 _x39 _x26 _x29)
  have h10 : ¬ p false 1 4 := fun t => c9774 h t _x3 _x17 _x39 _x26 _x29
  have h11 : p true 1 4 := Classical.byContradiction (fun t => c9 h h10 t)
  have h12 : ¬ p true 1 2 := fun t => c7932 h t _x29 h10 _x17
  have h13 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 h10 _x17)
  have h14 : ¬ p true 0 2 := fun t => c7804 h t h4 _x26 _x29 h11 h2
  have h15 : ¬ p false 1 3 := fun t => c164 h h0 h9 t h3 h6 h13
  have h16 : ¬ p false 3 4 := fun t => c146 h h1 h9 h8 h13 t h3
  have h17 : p true 3 4 := Classical.byContradiction (fun t => c16 h h16 t)
  have h18 : p false 2 5 := Classical.byContradiction (fun t => c9777 h t _x3 _x17 _x39 _x26 _x29)
  have h19 : ¬ p false 4 5 := fun t => c386 h h1 h9 h8 h18 t h6
  have h20 : ¬ p false 1 5 := fun t => c406 h h1 h9 t h18 h13 h6
  have h21 : p true 1 5 := Classical.byContradiction (fun t => c10 h h20 t)
  have h22 : ¬ p false 0 4 := fun t => c9778 h t h20 h19 h18 h16 h15 h11 h9 h8 _x3 h3 h6 _x26
  have h23 : p true 0 4 := Classical.byContradiction (fun t => c4 h h22 t)
  have h24 : p true 5 6 := Classical.byContradiction (fun t => c9781 h t _x3 _x17 _x39 _x26 _x29)
  have h25 : ¬ p true 1 6 := fun t => c565 h _x26 h7 h17 h11 t h24
  have h26 : ¬ p true 0 6 := fun t => c551 h t h7 _x29 h11 h4 h24
  have h27 : ¬ p true 2 5 := fun t => c9782 h t h23 h12 h11 h7 h2 _x39 _x26 _x29
  have h28 : p true 2 4 := Classical.byContradiction (fun t => c9548 h _x39 h25 h17 h14 h27 t h12 h23 h21 h5 _x29)
  exact c7300 h _x26 h26 h7 h25 h24 h21 h27 h3 h14 h9 h12 h28 _x29 h11
theorem c9785 (_x13 : p false 2 4) (_x21 : p false 5 6) (_x16 : p false 3 4) (_x7 : ¬ p false 1 2) (_x9 : p false 1 4) (_x14 : ¬ p false 2 5) (_x1 : ¬ p false 0 1) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x6 : p false 0 6) (_x17 : ¬ p false 3 5) (_x18 : p false 3 6) : False := by
  have h0 : ¬ p false 1 6 := fun t => c212 h _x3 _x2 _x13 _x9 t _x18
  have h1 : ¬ p false 1 3 := fun t => c210 h _x6 _x2 _x13 _x9 t _x18
  have h2 : ¬ p false 4 5 := fun t => c640 h _x3 _x2 _x13 t _x21 _x18
  have h3 : ¬ p false 0 5 := fun t => c636 h t _x2 _x13 _x16 _x18 _x21
  exact c1331 h _x1 _x7 h1 h0 h3 _x14 _x17 h2
theorem c9786 (_x21 : p false 5 6) (_x32 : p true 1 6) (_x16 : p false 3 4) (_x4 : p false 0 4) (_x9 : p false 1 4) (_x14 : ¬ p false 2 5) (_x1 : ¬ p false 0 1) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x17 : ¬ p false 3 5) (_x18 : p false 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h0)
  have h2 : ¬ p false 1 2 := fun t => c196 h _x3 _x2 t _x9 h1 _x18
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h h2 t)
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h8 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h9 : ¬ p false 2 4 := fun t => c9785 h t _x21 _x16 h2 _x9 _x14 _x1 _x3 _x2 h6 _x17 _x18
  have h10 : p true 2 4 := Classical.byContradiction (fun t => c13 h h9 t)
  have h11 : ¬ p true 2 3 := fun t => c35 h _x26 h5 _x29 t h10 h8
  have h12 : ¬ p true 2 6 := fun t => c815 h _x32 _x29 h7 h8 h10 t
  have h13 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h11)
  have h14 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h12)
  have h15 : ¬ p false 0 5 := fun t => c7528 h t h13 _x16 _x2 _x4 _x3 h1 h14 _x18 _x17
  have h16 : ¬ p false 1 6 := fun t => c9238 h h13 t _x17 _x18 h3 h6 h4 _x26 _x29
  have h17 : p false 4 5 := Classical.byContradiction (fun t => c5120 h h16 h14 _x1 _x17 _x14 h6 h15 t _x4 h2 h13)
  exact c632 h _x4 _x2 h13 _x18 _x21 h17
theorem c9787 (_x13 : p false 2 4) (_x21 : ¬ p false 5 6) (_x32 : p true 1 6) (_x9 : p false 1 4) (_x14 : ¬ p false 2 5) (_x1 : ¬ p false 0 1) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x17 : ¬ p false 3 5) (_x18 : p false 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h0)
  have h2 : ¬ p false 1 2 := fun t => c196 h _x3 _x2 t _x9 h1 _x18
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h4 : ¬ p false 1 6 := fun t => c212 h _x3 _x2 _x13 _x9 t _x18
  have h5 : ¬ p false 1 3 := fun t => c210 h h3 _x2 _x13 _x9 t _x18
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c1330 h _x1 h2 h5 h4 t _x14 _x17 _x21)
  have h7 : p false 4 5 := Classical.byContradiction (fun t => c1327 h _x1 h2 h5 h4 _x14 _x17 t _x21)
  have h8 : ¬ p false 2 6 := fun t => c698 h h6 _x3 _x18 t _x13 h7
  have h9 : ¬ p true 2 6 := fun t => c9242 h _x32 t _x17 _x18 h2 h3 _x14 _x1 h7 _x26 _x29
  exact c15 h h8 h9
theorem c9788 (_x32 : p true 1 6) (_x16 : p false 3 4) (_x4 : p false 0 4) (_x9 : p false 1 4) (_x23 : ¬ p true 0 2) (_x14 : ¬ p false 2 5) (_x1 : ¬ p false 0 1) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x17 : ¬ p false 3 5) (_x18 : p false 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h0)
  have h2 : ¬ p false 1 2 := fun t => c196 h _x3 _x2 t _x9 h1 _x18
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h h2 t)
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h6 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h7 : ¬ p false 5 6 := fun t => c9786 h t _x32 _x16 _x4 _x9 _x14 _x1 _x3 _x2 _x17 _x18 _x26 _x29
  have h8 : p true 5 6 := Classical.byContradiction (fun t => c21 h h7 t)
  have h9 : ¬ p false 2 4 := fun t => c9787 h t h7 _x32 _x9 _x14 _x1 _x3 _x2 _x17 _x18 _x26 _x29
  have h10 : p true 2 4 := Classical.byContradiction (fun t => c13 h h9 t)
  have h11 : ¬ p true 2 3 := fun t => c35 h _x26 h4 _x29 t h10 h6
  have h12 : ¬ p true 0 4 := fun t => c135 h _x26 t h10 h3 _x29 h5
  have h13 : ¬ p true 3 4 := fun t => c27 h _x26 h4 h3 h10 t h5
  have h14 : ¬ p true 2 6 := fun t => c815 h _x32 _x29 h5 h6 h10 t
  have h15 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h11)
  have h16 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h14)
  have h17 : p false 0 5 := Classical.byContradiction (fun t => c6892 h _x17 _x3 h5 t h3 h12 _x32 _x23 h8 h0 h14 _x1 h10 h13)
  exact c7528 h h17 h15 _x16 _x2 _x4 _x3 h1 h16 _x18 _x17
theorem c9789 (_x11 : p false 1 6) (_x9 : p false 1 4) (_x35 : p true 2 5) (_x22 : p true 0 1) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x17 : ¬ p false 3 5) (_x18 : p false 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h0)
  have h2 : ¬ p false 1 2 := fun t => c196 h _x3 _x2 t _x9 h1 _x18
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h h2 t)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h5 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h6 : ¬ p false 2 3 := fun t => c9238 h t _x11 _x17 _x18 h3 h4 _x35 _x26 _x29
  have h7 : ¬ p false 2 4 := fun t => c212 h _x3 _x2 t _x9 _x11 _x18
  have h8 : p true 2 3 := Classical.byContradiction (fun t => c12 h h6 t)
  have h9 : p true 2 4 := Classical.byContradiction (fun t => c13 h h7 t)
  exact c35 h _x26 _x22 _x29 h8 h9 h5
theorem c9790 (_x4 : p false 0 4) (_x9 : p false 1 4) (_x23 : ¬ p true 0 2) (_x14 : ¬ p false 2 5) (_x1 : ¬ p false 0 1) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x17 : ¬ p false 3 5) (_x18 : p false 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : ¬ p false 1 6 := fun t => c9789 h t _x9 h1 h0 _x3 _x2 _x17 _x18 _x26 _x29
  have h3 : p true 1 6 := Classical.byContradiction (fun t => c11 h h2 t)
  have h4 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h4)
  have h6 : ¬ p false 1 2 := fun t => c196 h _x3 _x2 t _x9 h5 _x18
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c7 h h6 t)
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h9 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h10 : ¬ p false 3 4 := fun t => c9788 h h3 t _x4 _x9 _x23 _x14 _x1 _x3 _x2 _x17 _x18 _x26 _x29
  have h11 : p true 3 4 := Classical.byContradiction (fun t => c16 h h10 t)
  have h12 : ¬ p true 2 4 := fun t => c39 h _x26 h0 _x29 h11 t h1
  have h13 : ¬ p true 2 3 := fun t => c23 h _x26 h0 h7 t h11 h9
  have h14 : ¬ p true 2 6 := fun t => c807 h h3 _x29 h11 h9 h1 t
  have h15 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h12)
  have h16 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h13)
  have h17 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h14)
  have h18 : ¬ p false 1 3 := fun t => c210 h h8 _x2 h15 _x9 t _x18
  have h19 : p false 5 6 := Classical.byContradiction (fun t => c9787 h h15 t h3 _x9 _x14 _x1 _x3 _x2 _x17 _x18 _x26 _x29)
  have h20 : ¬ p false 0 5 := fun t => c708 h t _x4 h15 h16 _x18 h19
  exact c9730 h h20 h2 h16 h17 _x4 _x14 _x1 h18 h6 _x2 _x17 _x18
theorem c9791 (_x9 : p false 1 4) (_x23 : ¬ p true 0 2) (_x14 : ¬ p false 2 5) (_x1 : ¬ p false 0 1) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x17 : ¬ p false 3 5) (_x18 : p false 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h4 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h4)
  have h6 : ¬ p false 1 2 := fun t => c196 h _x3 _x2 t _x9 h5 _x18
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c7 h h6 t)
  have h8 : ¬ p false 1 6 := fun t => c9789 h t _x9 h0 h1 _x3 _x2 _x17 _x18 _x26 _x29
  have h9 : p true 1 6 := Classical.byContradiction (fun t => c11 h h8 t)
  have h10 : ¬ p false 0 4 := fun t => c9790 h t _x9 _x23 _x14 _x1 _x3 _x2 _x17 _x18 _x26 _x29
  have h11 : p true 0 4 := Classical.byContradiction (fun t => c4 h h10 t)
  have h12 : ¬ p true 2 4 := fun t => c43 h h11 h1 _x29 h3 h0 t
  have h13 : ¬ p true 3 4 := fun t => c139 h _x26 h11 t _x29 h7 h0
  have h14 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h12)
  have h15 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h13)
  have h16 : ¬ p false 5 6 := fun t => c9785 h h14 t h15 h6 _x9 _x14 _x1 _x3 _x2 h2 _x17 _x18
  exact c9787 h h14 h16 h9 _x9 _x14 _x1 _x3 _x2 _x17 _x18 _x26 _x29
theorem c9792 (_x21 : p false 5 6) (_x16 : p false 3 4) (_x9 : ¬ p false 1 4) (_x14 : ¬ p false 2 5) (_x1 : ¬ p false 0 1) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x17 : ¬ p false 3 5) (_x18 : p false 3 6) (_x20 : p false 4 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h1 : ¬ p true 1 2 := fun t => c7932 h t _x29 _x9 _x17
  have h2 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h1)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h4 : ¬ p false 1 6 := fun t => c244 h h3 _x3 _x16 h0 h2 t
  have h5 : ¬ p false 4 5 := fun t => c640 h _x3 _x2 h0 t _x21 _x18
  have h6 : ¬ p false 0 5 := fun t => c636 h t _x2 h0 _x16 _x18 _x21
  exact c7810 h _x1 _x20 h4 h6 _x14 h5 _x3 _x29 _x9 _x17
theorem c9793 (_x4 : p false 0 4) (_x5 : p false 0 5) (_x21 : ¬ p false 5 6) (_x16 : p false 3 4) (_x7 : p false 1 2) (_x13 : p false 2 4) (_x14 : ¬ p false 2 5) (_x1 : ¬ p false 0 1) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x6 : p false 0 6) (_x17 : ¬ p false 3 5) (_x18 : p false 3 6) (_x20 : p false 4 6) (_x26 : p true 0 5) : False := by
  have h0 : ¬ p false 1 6 := fun t => c244 h _x6 _x3 _x16 _x13 _x7 t
  have h1 : p true 1 6 := Classical.byContradiction (fun t => c11 h h0 t)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c6482 h _x7 _x14 _x16 _x4 _x21 _x18 _x20 t _x3 _x2 _x17)
  have h5 : ¬ p false 2 6 := fun t => c698 h _x5 _x3 _x18 t _x13 h4
  have h6 : ¬ p false 2 3 := fun t => c9295 h _x18 _x21 t _x4 _x2 h1 _x17 _x7 _x6 _x14 _x1 h4 _x20 _x26
  have h7 : p true 2 6 := Classical.byContradiction (fun t => c15 h h5 t)
  have h8 : p true 2 3 := Classical.byContradiction (fun t => c12 h h6 t)
  exact c299 h _x26 h2 h1 h7 h8 h3
theorem c9794 (_x16 : p false 3 4) (_x9 : ¬ p false 1 4) (_x14 : ¬ p false 2 5) (_x1 : ¬ p false 0 1) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x17 : ¬ p false 3 5) (_x18 : p false 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h0)
  have h2 : ¬ p true 1 2 := fun t => c7932 h t _x29 _x9 _x17
  have h3 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h2)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h5 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h6 : ¬ p false 1 3 := fun t => c226 h h4 _x3 t h3 h5 h1
  have h7 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h8 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h9 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h10 : ¬ p false 1 6 := fun t => c244 h h4 _x3 _x16 h5 h3 t
  have h11 : ¬ p false 5 6 := fun t => c9792 h t _x16 _x9 _x14 _x1 _x3 _x2 _x17 _x18 h1 _x29
  have h12 : p false 0 5 := Classical.byContradiction (fun t => c1320 h _x1 h6 _x9 h10 t _x14 _x17 h11)
  have h13 : ¬ p false 0 4 := fun t => c9793 h t h12 h11 _x16 h3 h5 _x14 _x1 _x3 _x2 h4 _x17 _x18 h1 _x26
  have h14 : p false 4 5 := Classical.byContradiction (fun t => c1317 h _x1 h6 _x9 h10 _x14 _x17 t h11)
  have h15 : ¬ p false 2 3 := fun t => c738 h h4 h12 h14 h5 t _x18
  have h16 : p true 0 4 := Classical.byContradiction (fun t => c4 h h13 t)
  have h17 : p true 2 3 := Classical.byContradiction (fun t => c12 h h15 t)
  exact c37 h h16 h8 _x29 h17 h7 h9
theorem c9795 (_x21 : p false 5 6) (_x4 : p false 0 4) (_x15 : p false 2 6) (_x12 : p false 2 3) (_x13 : p false 2 4) (_x14 : ¬ p false 2 5) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x17 : ¬ p false 3 5) (_x18 : p false 3 6) (_x20 : p false 4 6) : False := by
  have h0 : ¬ p false 4 5 := fun t => c640 h _x3 _x2 _x13 t _x21 _x18
  have h1 : ¬ p false 0 5 := fun t => c708 h t _x4 _x13 _x12 _x18 _x21
  exact c6480 h h1 _x14 _x4 _x15 _x18 _x20 h0 _x3 _x12 _x2 _x17
theorem c9796 (_x14 : ¬ p false 2 5) (_x1 : ¬ p false 0 1) (_x17 : ¬ p false 3 5) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p false 0 3 := Classical.byContradiction (fun t => c9783 h t _x17 _x39 _x26 _x29)
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c9727 h t _x17 _x39 _x26 _x29)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h5 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h6 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h7 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h8 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h7)
  have h9 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h10 : ¬ p true 0 2 := fun t => c9684 h h0 h9 t h4 _x39 _x26 _x29
  have h11 : ¬ p false 1 4 := fun t => c9791 h t h10 _x14 _x1 h1 h2 _x17 h5 _x26 _x29
  have h12 : p true 1 4 := Classical.byContradiction (fun t => c9 h h11 t)
  have h13 : ¬ p true 1 2 := fun t => c7932 h t _x29 h11 _x17
  have h14 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 h11 _x17)
  have h15 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h13)
  have h16 : ¬ p false 1 3 := fun t => c226 h h3 h1 t h15 h14 h8
  have h17 : ¬ p false 3 4 := fun t => c9794 h t h11 _x14 _x1 h1 h2 _x17 h5 _x26 _x29
  have h18 : p true 3 4 := Classical.byContradiction (fun t => c16 h h17 t)
  have h19 : ¬ p true 2 4 := fun t => c39 h _x26 h0 _x29 h18 t h9
  have h20 : ¬ p true 2 3 := fun t => c51 h _x26 h0 h12 h18 t h9
  have h21 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h20)
  have h22 : p true 5 6 := Classical.byContradiction (fun t => c9746 h t h20 h19 h18 h13 h10 _x39 _x26 _x29)
  have h23 : ¬ p true 0 6 := fun t => c503 h t h0 _x29 h18 h6 h22
  have h24 : p true 1 6 := Classical.byContradiction (fun t => c1611 h h10 h13 h20 h19 h23 t _x39 h7)
  have h25 : ¬ p true 2 6 := fun t => c807 h h24 _x29 h18 h6 h9 t
  have h26 : ¬ p true 0 4 := fun t => c547 h t h0 h24 h22 h4 h18
  have h27 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h25)
  have h28 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h26)
  have h29 : ¬ p false 1 6 := fun t => c236 h h28 h1 h21 h15 t h8
  have h30 : ¬ p false 5 6 := fun t => c9795 h t h28 h27 h21 h14 _x14 h1 h2 _x17 h5 h8
  have h31 : p false 4 5 := Classical.byContradiction (fun t => c1317 h _x1 h16 h11 h29 _x14 _x17 t h30)
  exact c9295 h h5 h30 h21 h28 h2 h24 _x17 h15 h3 _x14 _x1 h31 h8 _x26
theorem c9797 (_x13 : p false 2 4) (_x21 : ¬ p false 5 6) (_x9 : p false 1 4) (_x14 : p false 2 5) (_x1 : ¬ p false 0 1) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x6 : p false 0 6) (_x17 : ¬ p false 3 5) (_x18 : p false 3 6) (_x20 : p false 4 6) : False := by
  have h0 : ¬ p false 1 2 := fun t => c196 h _x3 _x2 t _x9 _x20 _x18
  have h1 : ¬ p false 4 5 := fun t => c652 h _x3 _x2 _x14 t _x20 _x18
  have h2 : ¬ p false 1 6 := fun t => c212 h _x3 _x2 _x13 _x9 t _x18
  have h3 : ¬ p false 0 5 := fun t => c702 h t _x3 _x18 _x20 _x13 _x14
  have h4 : ¬ p false 1 3 := fun t => c210 h _x6 _x2 _x13 _x9 t _x18
  exact c1328 h _x1 h0 h4 h2 h3 _x17 h1 _x21
theorem c9798 (_x4 : p false 0 4) (_x12 : p false 2 3) (_x34 : p true 2 4) (_x21 : ¬ p false 5 6) (_x7 : ¬ p false 1 2) (_x14 : p false 2 5) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x17 : ¬ p false 3 5) (_x18 : p false 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h1 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h1)
  have h3 : ¬ p false 4 5 := fun t => c652 h _x3 _x2 _x14 t h2 _x18
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h5 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h6 : ¬ p true 2 6 := fun t => c8592 h h4 h5 _x18 t _x4 _x34 h0 _x12 _x29
  have h7 : ¬ p false 0 5 := fun t => c728 h t _x4 h2 _x18 _x12 _x14
  have h8 : ¬ p false 2 6 := fun t => c6486 h _x7 h7 _x4 _x21 t _x18 h2 h3 _x3 _x12 _x2 _x17
  exact c15 h h8 h6
theorem c9799 (_x21 : ¬ p false 5 6) (_x9 : p false 1 4) (_x14 : p false 2 5) (_x1 : ¬ p false 0 1) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x17 : ¬ p false 3 5) (_x18 : p false 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h0)
  have h2 : ¬ p false 1 2 := fun t => c196 h _x3 _x2 t _x9 h1 _x18
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h h2 t)
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h7 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h8 : ¬ p false 2 4 := fun t => c9797 h t _x21 _x9 _x14 _x1 _x3 _x2 h5 _x17 _x18 h1
  have h9 : p true 2 4 := Classical.byContradiction (fun t => c13 h h8 t)
  have h10 : ¬ p true 2 3 := fun t => c35 h _x26 h4 _x29 t h9 h7
  have h11 : ¬ p true 0 4 := fun t => c135 h _x26 t h9 h3 _x29 h6
  have h12 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h10)
  have h13 : ¬ p false 0 4 := fun t => c9798 h t h12 h9 _x21 h2 _x14 _x3 _x2 _x17 _x18 _x26 _x29
  exact c4 h h13 h11
theorem c9800 (_x9 : p false 1 4) (_x1 : ¬ p false 0 1) (_x17 : ¬ p false 3 5) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 5 := Classical.byContradiction (fun t => c9796 h t _x1 _x17 _x39 _x26 _x29)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p false 0 3 := Classical.byContradiction (fun t => c9783 h t _x17 _x39 _x26 _x29)
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c9727 h t _x17 _x39 _x26 _x29)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h6 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h7 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h8 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h9 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h8)
  have h10 : ¬ p false 1 2 := fun t => c196 h h2 h3 t _x9 h9 h6
  have h11 : ¬ p false 1 5 := fun t => c450 h h4 h3 h0 t _x9 h9
  have h12 : p true 1 2 := Classical.byContradiction (fun t => c7 h h10 t)
  have h13 : p true 1 5 := Classical.byContradiction (fun t => c10 h h11 t)
  have h14 : ¬ p true 0 2 := fun t => c9723 h h1 h12 h2 h0 t h5 _x39 _x26 _x29
  have h15 : p false 5 6 := Classical.byContradiction (fun t => c9799 h t _x9 h0 _x1 h2 h3 _x17 h6 _x26 _x29)
  have h16 : ¬ p false 3 4 := fun t => c656 h h2 h3 h0 h15 h9 t
  have h17 : p true 3 4 := Classical.byContradiction (fun t => c16 h h16 t)
  have h18 : ¬ p true 2 4 := fun t => c27 h _x26 h1 h12 t h17 h5
  have h19 : ¬ p true 2 3 := fun t => c23 h _x26 h1 h12 t h17 h7
  have h20 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h18)
  have h21 : ¬ p false 1 6 := fun t => c212 h h2 h3 h20 _x9 t h6
  have h22 : ¬ p false 0 4 := fun t => c704 h t h2 h6 h15 h0 h20
  have h23 : p true 1 6 := Classical.byContradiction (fun t => c11 h h21 t)
  have h24 : p true 0 4 := Classical.byContradiction (fun t => c4 h h22 t)
  exact c9525 h h17 h23 h14 h5 h19 h12 h24 h13 _x26 _x29
theorem c9801 (_x16 : p false 3 4) (_x5 : ¬ p false 0 5) (_x9 : ¬ p false 1 4) (_x19 : ¬ p false 4 5) (_x14 : p false 2 5) (_x1 : ¬ p false 0 1) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x17 : ¬ p false 3 5) (_x20 : p false 4 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 1 2 := fun t => c7932 h t _x29 _x9 _x17
  have h1 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h0)
  have h2 : ¬ p false 5 6 := fun t => c656 h _x3 _x2 _x14 t _x20 _x16
  have h3 : ¬ p false 1 6 := fun t => c200 h _x3 _x2 h1 t _x20 _x16
  exact c7866 h h3 _x5 _x19 h2 _x1 _x20 _x3 _x29 _x9 _x17
theorem c9802 (_x4 : p false 0 4) (_x9 : ¬ p false 1 4) (_x19 : ¬ p false 4 5) (_x14 : p false 2 5) (_x1 : ¬ p false 0 1) (_x3 : p false 0 3) (_x17 : ¬ p false 3 5) (_x18 : p false 3 6) (_x20 : p false 4 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 _x9 _x17)
  have h1 : ¬ p false 0 5 := fun t => c702 h t _x3 _x18 _x20 h0 _x14
  have h2 : ¬ p true 1 2 := fun t => c7932 h t _x29 _x9 _x17
  have h3 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h2)
  have h4 : ¬ p false 5 6 := fun t => c704 h _x4 _x3 _x18 t _x14 h0
  have h5 : ¬ p false 1 6 := fun t => c246 h _x4 _x3 _x18 t h3 h0
  exact c7866 h h5 h1 _x19 h4 _x1 _x20 _x3 _x29 _x9 _x17
theorem c9803 (_x32 : p true 1 6) (_x31 : p true 1 5) (_x1 : ¬ p false 0 1) (_x17 : ¬ p false 3 5) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h0)
  have h2 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h3 : p false 0 3 := Classical.byContradiction (fun t => c9783 h t _x17 _x39 _x26 _x29)
  have h4 : p false 2 5 := Classical.byContradiction (fun t => c9796 h t _x1 _x17 _x39 _x26 _x29)
  have h5 : p false 0 2 := Classical.byContradiction (fun t => c9727 h t _x17 _x39 _x26 _x29)
  have h6 : ¬ p false 4 5 := fun t => c652 h h3 h5 h4 t h1 h2
  have h7 : ¬ p false 1 4 := fun t => c9800 h t _x1 _x17 _x39 _x26 _x29
  have h8 : ¬ p false 0 4 := fun t => c9802 h t h7 h6 h4 _x1 h3 _x17 h2 h1 _x29
  have h9 : p true 0 4 := Classical.byContradiction (fun t => c4 h h8 t)
  have h10 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 h7 _x17)
  have h11 : ¬ p false 0 5 := fun t => c702 h t h3 h2 h1 h10 h4
  have h12 : ¬ p false 3 4 := fun t => c9801 h t h11 h7 h6 h4 _x1 h3 h5 _x17 h1 _x29
  have h13 : p true 3 4 := Classical.byContradiction (fun t => c16 h h12 t)
  have h14 : ¬ p true 1 2 := fun t => c7932 h t _x29 h7 _x17
  have h15 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h14)
  have h16 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h17 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h18 : p true 1 4 := Classical.byContradiction (fun t => c9 h h7 t)
  have h19 : ¬ p true 0 2 := fun t => c7804 h t h17 _x26 _x29 h18 h16
  have h20 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h21 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h22 : p true 2 3 := Classical.byContradiction (fun t => c9551 h _x32 _x39 h13 t h14 h16 h18 h8 h9 h20 _x31 _x26 _x29)
  exact c9547 h _x32 h13 h19 h22 h14 h16 h21 h15 h5 h9 h20 _x31 _x26 _x29
theorem c9804 (_x34 : ¬ p true 2 4) (_x21 : p false 5 6) (_x1 : ¬ p false 0 1) (_x17 : ¬ p false 3 5) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 2 := Classical.byContradiction (fun t => c9727 h t _x17 _x39 _x26 _x29)
  have h1 : ¬ p false 1 4 := fun t => c9800 h t _x1 _x17 _x39 _x26 _x29
  have h2 : ¬ p true 1 2 := fun t => c7932 h t _x29 h1 _x17
  have h3 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h2)
  have h4 : p false 0 3 := Classical.byContradiction (fun t => c9783 h t _x17 _x39 _x26 _x29)
  have h5 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h6 : ¬ p false 1 5 := fun t => c316 h h4 h0 h3 t _x21 h5
  have h7 : p true 1 5 := Classical.byContradiction (fun t => c10 h h6 t)
  have h8 : ¬ p true 1 6 := fun t => c9803 h t h7 _x1 _x17 _x39 _x26 _x29
  have h9 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h10 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h9)
  have h11 : p false 2 5 := Classical.byContradiction (fun t => c9796 h t _x1 _x17 _x39 _x26 _x29)
  have h12 : ¬ p false 4 5 := fun t => c652 h h4 h0 h11 t h10 h5
  have h13 : ¬ p false 0 4 := fun t => c9802 h t h1 h12 h11 _x1 h4 _x17 h5 h10 _x29
  have h14 : p true 0 4 := Classical.byContradiction (fun t => c4 h h13 t)
  have h15 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 h1 _x17)
  have h16 : ¬ p false 0 5 := fun t => c702 h t h4 h5 h10 h15 h11
  have h17 : ¬ p false 3 4 := fun t => c9801 h t h16 h1 h12 h11 _x1 h4 h0 _x17 h10 _x29
  have h18 : p true 3 4 := Classical.byContradiction (fun t => c16 h h17 t)
  have h19 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h20 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h21 : p true 1 4 := Classical.byContradiction (fun t => c9 h h1 t)
  have h22 : ¬ p true 0 2 := fun t => c7804 h t h20 _x26 _x29 h21 h19
  have h23 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h24 : p true 2 5 := Classical.byContradiction (fun t => c9548 h _x39 h8 h18 h22 t _x34 h2 h14 h7 h9 _x29)
  have h25 : ¬ p true 2 3 := fun t => c51 h _x26 h23 h21 h18 t h24
  have h26 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h25)
  have h27 : ¬ p true 0 6 := fun t => c6489 h _x21 h12 h21 h25 h4 h23 h26 h22 _x17 t _x29
  exact c1611 h h22 h2 h25 _x34 h27 h8 _x39 h9
theorem c9805 (_x21 : p false 5 6) (_x1 : ¬ p false 0 1) (_x17 : ¬ p false 3 5) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h0)
  have h2 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h3 : p false 0 3 := Classical.byContradiction (fun t => c9783 h t _x17 _x39 _x26 _x29)
  have h4 : p false 2 5 := Classical.byContradiction (fun t => c9796 h t _x1 _x17 _x39 _x26 _x29)
  have h5 : p false 0 2 := Classical.byContradiction (fun t => c9727 h t _x17 _x39 _x26 _x29)
  have h6 : ¬ p false 4 5 := fun t => c652 h h3 h5 h4 t h1 h2
  have h7 : ¬ p false 1 4 := fun t => c9800 h t _x1 _x17 _x39 _x26 _x29
  have h8 : ¬ p false 0 4 := fun t => c9802 h t h7 h6 h4 _x1 h3 _x17 h2 h1 _x29
  have h9 : p true 0 4 := Classical.byContradiction (fun t => c4 h h8 t)
  have h10 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 h7 _x17)
  have h11 : ¬ p false 0 5 := fun t => c702 h t h3 h2 h1 h10 h4
  have h12 : ¬ p false 3 4 := fun t => c9801 h t h11 h7 h6 h4 _x1 h3 h5 _x17 h1 _x29
  have h13 : p true 3 4 := Classical.byContradiction (fun t => c16 h h12 t)
  have h14 : ¬ p true 1 2 := fun t => c7932 h t _x29 h7 _x17
  have h15 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h14)
  have h16 : p true 1 4 := Classical.byContradiction (fun t => c9 h h7 t)
  have h17 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h18 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h19 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h20 : ¬ p false 1 5 := fun t => c316 h h3 h5 h15 t _x21 h2
  have h21 : p true 1 5 := Classical.byContradiction (fun t => c10 h h20 t)
  have h22 : p true 2 4 := Classical.byContradiction (fun t => c9804 h t _x21 _x1 _x17 _x39 _x26 _x29)
  have h23 : ¬ p true 5 6 := fun t => c7166 h _x26 h13 t _x1 h14 h22 _x29 h7 _x17
  have h24 : ¬ p true 2 3 := fun t => c35 h _x26 h17 _x29 t h22 h19
  exact c7232 h _x26 h21 h24 h8 h9 h23 h17 h14 h22 _x29 h16 h18
theorem c9806 (_x1 : ¬ p false 0 1) (_x17 : ¬ p false 3 5) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 3 := Classical.byContradiction (fun t => c9783 h t _x17 _x39 _x26 _x29)
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c9727 h t _x17 _x39 _x26 _x29)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h4 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h5 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h5)
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h8 : p false 2 5 := Classical.byContradiction (fun t => c9796 h t _x1 _x17 _x39 _x26 _x29)
  have h9 : ¬ p false 4 5 := fun t => c652 h h0 h1 h8 t h6 h3
  have h10 : ¬ p false 1 4 := fun t => c9800 h t _x1 _x17 _x39 _x26 _x29
  have h11 : p true 1 4 := Classical.byContradiction (fun t => c9 h h10 t)
  have h12 : ¬ p true 1 2 := fun t => c7932 h t _x29 h10 _x17
  have h13 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 h10 _x17)
  have h14 : ¬ p true 0 2 := fun t => c7804 h t h4 _x26 _x29 h11 h2
  have h15 : ¬ p false 0 5 := fun t => c702 h t h0 h3 h6 h13 h8
  have h16 : ¬ p false 3 4 := fun t => c9801 h t h15 h10 h9 h8 _x1 h0 h1 _x17 h6 _x29
  have h17 : p true 3 4 := Classical.byContradiction (fun t => c16 h h16 t)
  have h18 : ¬ p false 0 4 := fun t => c9802 h t h10 h9 h8 _x1 h0 _x17 h3 h6 _x29
  have h19 : p true 0 4 := Classical.byContradiction (fun t => c4 h h18 t)
  have h20 : ¬ p false 5 6 := fun t => c9805 h t _x1 _x17 _x39 _x26 _x29
  have h21 : p true 5 6 := Classical.byContradiction (fun t => c21 h h20 t)
  have h22 : ¬ p true 0 6 := fun t => c503 h t h7 _x29 h17 h4 h21
  have h23 : ¬ p true 1 6 := fun t => c547 h h19 h7 t h21 h2 h17
  have h24 : ¬ p true 2 4 := fun t => c7166 h _x26 h17 h21 _x1 h12 t _x29 h10 _x17
  have h25 : p true 2 3 := Classical.byContradiction (fun t => c1611 h h14 h12 t h24 h22 h23 _x39 h5)
  have h26 : p true 2 5 := Classical.byContradiction (fun t => c1601 h h14 h12 h24 t h22 h23 _x39 h5)
  exact c51 h _x26 h7 h11 h17 h25 h26
theorem c9807 (_x35 : p true 2 5) (_x27 : ¬ p true 0 6) (_x22 : ¬ p true 0 1) (_x30 : ¬ p true 1 4) (_x34 : ¬ p true 2 4) (_x23 : ¬ p true 0 2) (_x28 : p true 1 2) (_x25 : p true 0 4) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h1 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h2 : ¬ p true 3 4 := fun t => c139 h _x26 _x25 t _x29 _x28 _x35
  have h3 : ¬ p true 0 3 := fun t => c109 h _x25 t _x29 _x28 _x35 h0
  exact c1055 h _x22 _x23 h3 _x27 _x30 _x34 h2 h1
theorem c9808 (_x9 : p false 1 4) (_x1 : p false 0 1) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x38 : p true 3 5) (_x18 : p false 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 0 4 := fun t => c4881 h t _x3 _x1 _x2
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c4 h h0 t)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h3 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h3)
  have h5 : ¬ p false 1 2 := fun t => c196 h _x3 _x2 t _x9 h4 _x18
  have h6 : ¬ p false 2 3 := fun t => c176 h _x2 _x1 _x9 h4 _x18 t
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c7 h h5 t)
  have h8 : p true 2 3 := Classical.byContradiction (fun t => c12 h h6 t)
  have h9 : ¬ p true 0 2 := fun t => c73 h h1 t h7 _x29 _x38 h2
  have h10 : ¬ p true 2 4 := fun t => c135 h _x26 h1 t h7 _x29 _x38
  have h11 : ¬ p true 1 4 := fun t => c131 h _x26 h1 t h7 h8 _x38
  have h12 : ¬ p true 0 1 := fun t => c25 h h1 t h7 h8 _x38 h2
  have h13 : ¬ p false 2 6 := fun t => c6378 h _x26 h7 t _x18 h1 _x1 _x3 h8 _x38 _x29
  have h14 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h10)
  have h15 : p true 2 6 := Classical.byContradiction (fun t => c15 h h13 t)
  have h16 : ¬ p false 1 6 := fun t => c212 h _x3 _x2 h14 _x9 t _x18
  have h17 : ¬ p true 0 6 := fun t => c379 h t _x26 _x38 _x29 h7 h15
  have h18 : p true 1 6 := Classical.byContradiction (fun t => c11 h h16 t)
  have h19 : ¬ p true 2 5 := fun t => c9807 h t h17 h12 h11 h10 h9 h7 h1 _x26 _x29
  have h20 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h19)
  have h21 : ¬ p false 5 6 := fun t => c404 h _x2 _x1 _x9 h4 t h20
  have h22 : p true 5 6 := Classical.byContradiction (fun t => c21 h h21 t)
  have h23 : ¬ p true 3 4 := fun t => c789 h _x29 h7 h15 h22 h2 t
  have h24 : ¬ p true 0 3 := fun t => c561 h h1 t _x29 h18 h22 h2
  exact c1055 h h12 h9 h24 h17 h11 h10 h23 h3
theorem c9809 (_x17 : ¬ p false 3 5) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h1 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h1)
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h4 : p false 0 2 := Classical.byContradiction (fun t => c9727 h t _x17 _x39 _x26 _x29)
  have h5 : p false 0 3 := Classical.byContradiction (fun t => c9783 h t _x17 _x39 _x26 _x29)
  have h6 : p false 0 1 := Classical.byContradiction (fun t => c9806 h t _x17 _x39 _x26 _x29)
  have h7 : ¬ p false 1 4 := fun t => c9808 h t h6 h5 h4 h3 h0 _x26 _x29
  have h8 : ¬ p true 1 2 := fun t => c7932 h t _x29 h7 _x17
  have h9 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 h7 _x17)
  have h10 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h8)
  exact c148 h h5 h6 h10 h9 h2 h0
theorem c9810 (_x33 : p true 2 3) (_x21 : p false 5 6) (_x28 : p true 1 2) (_x30 : ¬ p true 1 4) (_x37 : ¬ p true 3 4) (_x35 : p true 2 5) (_x9 : p false 1 4) (_x3 : ¬ p false 0 3) (_x1 : ¬ p false 0 1) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h2 : ¬ p true 0 4 := fun t => c109 h t h1 _x29 _x28 _x35 h0
  have h3 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h2)
  have h4 : ¬ p true 2 4 := fun t => c107 h _x26 h1 _x29 _x28 t h0
  have h5 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h4)
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h7 : p false 3 5 := Classical.byContradiction (fun t => c9809 h t _x39 _x26 _x29)
  have h8 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h9 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h10 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h9)
  have h11 : p true 2 6 := Classical.byContradiction (fun t => c9729 h _x33 t _x35 h6 _x28 h1 _x39 _x26 _x29)
  have h12 : ¬ p true 5 6 := fun t => c277 h _x26 h6 _x29 _x33 h11 t
  have h13 : ¬ p true 1 6 := fun t => c353 h _x26 h1 _x29 t h11 _x35
  have h14 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h13)
  have h15 : p true 0 6 := Classical.byContradiction (fun t => c1859 h h2 _x30 h4 _x37 t h13 _x39 h12)
  have h16 : ¬ p false 0 5 := fun t => c592 h t h3 _x9 h14 h8 h7
  have h17 : ¬ p true 1 5 := fun t => c351 h h15 h1 _x29 t _x35 h11
  have h18 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h17)
  have h19 : ¬ p false 0 6 := fun t => c9037 h h3 h8 t h7 _x28 h1 _x35 h14 h18 _x26
  exact c6833 h h5 h16 h14 _x1 _x3 h19 h18 h10 h8 h7 _x9 _x21
theorem c9811 (_x21 : p false 5 6) (_x7 : ¬ p false 1 2) (_x35 : p true 2 5) (_x9 : p false 1 4) (_x2 : ¬ p false 0 2) (_x3 : ¬ p false 0 3) (_x1 : ¬ p false 0 1) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : ¬ p true 0 4 := fun t => c109 h t h1 _x29 h2 _x35 h0
  have h4 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h3)
  have h5 : ¬ p true 2 4 := fun t => c107 h _x26 h1 _x29 h2 t h0
  have h6 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h5)
  have h7 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h8 : ¬ p true 1 4 := fun t => c105 h h1 h7 _x35 h0 t _x29
  have h9 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h10 : ¬ p true 3 4 := fun t => c41 h h7 h9 _x29 t h0 _x35
  have h11 : p false 3 5 := Classical.byContradiction (fun t => c9809 h t _x39 _x26 _x29)
  have h12 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h13 : ¬ p true 2 3 := fun t => c9810 h t _x21 h2 h8 h10 _x35 _x9 _x3 _x1 _x39 _x26 _x29
  have h14 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h13)
  have h15 : ¬ p false 0 6 := fun t => c706 h t h4 h6 h14 h11 _x21
  have h16 : ¬ p false 0 5 := fun t => c708 h t h4 h6 h14 h12 _x21
  have h17 : ¬ p false 1 5 := fun t => c828 h t _x9 h6 h14 h12 _x21
  have h18 : ¬ p false 1 6 := fun t => c826 h t _x9 h6 h14 h11 _x21
  have h19 : p true 0 6 := Classical.byContradiction (fun t => c6 h h15 t)
  have h20 : p true 1 5 := Classical.byContradiction (fun t => c10 h h17 t)
  have h21 : p false 1 3 := Classical.byContradiction (fun t => c874 h _x2 _x3 h16 h15 _x7 t h17 h18)
  have h22 : ¬ p true 2 6 := fun t => c351 h h19 h1 _x29 h20 _x35 t
  have h23 : ¬ p false 2 6 := fun t => c816 h _x9 h21 h11 _x21 t h6
  exact c15 h h23 h22
theorem c9812 (_x7 : ¬ p false 1 2) (_x35 : p true 2 5) (_x9 : p false 1 4) (_x2 : ¬ p false 0 2) (_x3 : ¬ p false 0 3) (_x1 : ¬ p false 0 1) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h3 : ¬ p true 1 4 := fun t => c105 h h1 h0 _x35 h2 t _x29
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h5 : ¬ p true 3 4 := fun t => c41 h h0 h4 _x29 t h2 _x35
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h7 : ¬ p true 2 4 := fun t => c107 h _x26 h1 _x29 h6 t h2
  have h8 : ¬ p true 0 4 := fun t => c109 h t h1 _x29 h6 _x35 h2
  have h9 : ¬ p false 5 6 := fun t => c9811 h t _x7 _x35 _x9 _x2 _x3 _x1 _x39 _x26 _x29
  have h10 : p true 5 6 := Classical.byContradiction (fun t => c21 h h9 t)
  have h11 : ¬ p true 2 6 := fun t => c349 h _x26 h1 _x29 h6 t h10
  have h12 : ¬ p true 1 6 := fun t => c337 h h1 h0 _x35 h10 t _x29
  exact c9676 h h11 h1 h12 h7 h8 h5 h6 _x35 h3 _x39 _x29
theorem c9813 (_x21 : p false 5 6) (_x7 : p false 1 2) (_x16 : p false 3 4) (_x35 : p true 2 5) (_x9 : p false 1 4) (_x24 : p true 0 3) (_x22 : p true 0 1) (_x17 : p false 3 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h1 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h1)
  have h3 : ¬ p false 2 6 := fun t => c786 h _x9 _x7 t _x21 _x17 _x16
  have h4 : ¬ p false 2 3 := fun t => c748 h _x9 _x7 t _x17 _x21 h2
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c15 h h3 t)
  have h6 : p true 2 3 := Classical.byContradiction (fun t => c12 h h4 t)
  have h7 : ¬ p true 1 6 := fun t => c353 h _x26 _x24 _x29 t h5 _x35
  have h8 : ¬ p true 2 4 := fun t => c35 h _x26 _x22 _x29 h6 t h0
  have h9 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h7)
  have h10 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h8)
  exact c754 h h9 _x7 h10 _x16 _x17 _x21
theorem c9814 (_x13 : p false 2 4) (_x14 : ¬ p false 2 5) (_x9 : p false 1 4) (_x2 : ¬ p false 0 2) (_x3 : ¬ p false 0 3) (_x1 : ¬ p false 0 1) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h2 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c9809 h t _x39 _x26 _x29)
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h5 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h6 : ¬ p true 3 4 := fun t => c41 h h1 h4 _x29 t h5 h0
  have h7 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h6)
  have h8 : p false 1 2 := Classical.byContradiction (fun t => c9812 h t h0 _x9 _x2 _x3 _x1 _x39 _x26 _x29)
  have h9 : ¬ p false 5 6 := fun t => c9813 h t h8 h7 h0 _x9 h2 h4 h3 _x26 _x29
  have h10 : p true 5 6 := Classical.byContradiction (fun t => c21 h h9 t)
  have h11 : ¬ p true 1 6 := fun t => c337 h h2 h1 h0 h10 t _x29
  have h12 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h11)
  have h13 : ¬ p true 1 4 := fun t => c105 h h2 h1 h0 h5 t _x29
  have h14 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h15 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h16 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h15)
  have h17 : ¬ p false 1 5 := fun t => c762 h t h8 _x13 h16 h14 h3
  have h18 : ¬ p false 4 5 := fun t => c758 h h12 h8 _x13 t h3 h14
  have h19 : p true 1 5 := Classical.byContradiction (fun t => c10 h h17 t)
  have h20 : p false 0 6 := Classical.byContradiction (fun t => c1079 h _x1 _x2 _x3 t h17 _x14 h18 h9)
  have h21 : p false 0 4 := Classical.byContradiction (fun t => c1084 h _x1 _x2 _x3 t h17 _x14 h18 h9)
  have h22 : ¬ p true 2 6 := fun t => c345 h h2 h1 t h10 h19 _x29
  have h23 : ¬ p true 2 4 := fun t => c97 h h2 h1 t h5 h19 _x29
  have h24 : ¬ p false 2 3 := fun t => c250 h h20 h21 _x9 h8 t h14
  have h25 : p true 2 3 := Classical.byContradiction (fun t => c12 h h24 t)
  have h26 : ¬ p true 0 4 := fun t => c37 h t h4 _x29 h25 h0 h5
  exact c9683 h h22 h11 h6 h26 h23 h4 h0 h25 h13 _x39 _x29
theorem c9815 (_x14 : ¬ p false 2 5) (_x9 : p false 1 4) (_x2 : ¬ p false 0 2) (_x3 : ¬ p false 0 3) (_x1 : ¬ p false 0 1) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c9809 h t _x39 _x26 _x29)
  have h4 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h5 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h6 : ¬ p true 3 5 := fun t => c9684 h h2 h5 h0 t _x39 _x26 _x29
  have h7 : ¬ p true 3 4 := fun t => c41 h h0 h2 _x29 t h4 h5
  have h8 : ¬ p true 1 4 := fun t => c105 h h1 h0 h5 h4 t _x29
  have h9 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h7)
  have h10 : p false 1 2 := Classical.byContradiction (fun t => c9812 h t h5 _x9 _x2 _x3 _x1 _x39 _x26 _x29)
  have h11 : ¬ p false 5 6 := fun t => c9813 h t h10 h9 h5 _x9 h1 h2 h3 _x26 _x29
  have h12 : p true 5 6 := Classical.byContradiction (fun t => c21 h h11 t)
  have h13 : ¬ p true 1 6 := fun t => c337 h h1 h0 h5 h12 t _x29
  have h14 : ¬ p false 2 4 := fun t => c9814 h t _x14 _x9 _x2 _x3 _x1 _x39 _x26 _x29
  have h15 : p true 2 4 := Classical.byContradiction (fun t => c13 h h14 t)
  have h16 : ¬ p true 2 3 := fun t => c35 h _x26 h2 _x29 t h15 h4
  have h17 : ¬ p true 1 2 := fun t => c107 h _x26 h1 _x29 t h15 h4
  have h18 : ¬ p true 1 5 := fun t => c97 h h1 h0 h15 h4 t _x29
  exact c1237 h h17 h8 h18 h13 h16 h7 h6 _x39
theorem c9816 (_x4 : p false 0 4) (_x33 : p true 2 3) (_x35 : ¬ p true 2 5) (_x14 : p false 2 5) (_x9 : p false 1 4) (_x2 : ¬ p false 0 2) (_x3 : ¬ p false 0 3) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 5 := Classical.byContradiction (fun t => c9809 h t _x39 _x26 _x29)
  have h1 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h1)
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h4 : ¬ p false 1 2 := fun t => c768 h _x9 t _x14 h0 h3 h2
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h h4 t)
  have h6 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h7 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h8 : ¬ p true 2 4 := fun t => c107 h _x26 h6 _x29 h5 t h7
  have h9 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h8)
  have h10 : ¬ p false 1 6 := fun t => c830 h t _x9 h9 _x14 h0 h3
  have h11 : p true 1 6 := Classical.byContradiction (fun t => c11 h h10 t)
  have h12 : ¬ p true 5 6 := fun t => c357 h _x26 h6 _x33 h5 h11 t
  have h13 : ¬ p true 1 4 := fun t => c115 h _x26 h6 _x33 h5 t h7
  have h14 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h15 : ¬ p true 3 4 := fun t => c71 h _x26 h14 h5 _x29 t h7
  have h16 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h15)
  have h17 : ¬ p false 0 6 := fun t => c710 h t _x4 h9 _x14 h0 h3
  have h18 : p true 0 6 := Classical.byContradiction (fun t => c6 h h17 t)
  have h19 : ¬ p true 3 5 := fun t => c381 h h18 _x26 t _x33 h5 h11
  have h20 : p true 1 5 := Classical.byContradiction (fun t => c1787 h h13 h8 h15 h1 t _x35 h19 h12)
  have h21 : ¬ p true 2 6 := fun t => c373 h h18 _x26 h20 _x29 _x33 t
  have h22 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h21)
  have h23 : p false 0 5 := Classical.byContradiction (fun t => c9408 h _x9 t h17 h16 _x3 h22 h4 h3 h0 _x2 _x14 h20 _x26 _x29)
  exact c720 h h23 _x4 h16 h3 h22 _x14
theorem c9817 (_x33 : p true 2 3) (_x35 : ¬ p true 2 5) (_x14 : p false 2 5) (_x9 : p false 1 4) (_x2 : ¬ p false 0 2) (_x3 : ¬ p false 0 3) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 5 := Classical.byContradiction (fun t => c9809 h t _x39 _x26 _x29)
  have h1 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h3 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h4 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h4)
  have h6 : ¬ p false 1 2 := fun t => c768 h _x9 t _x14 h0 h1 h5
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c7 h h6 t)
  have h8 : ¬ p true 2 4 := fun t => c107 h _x26 h3 _x29 h7 t h2
  have h9 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h8)
  have h10 : ¬ p false 1 6 := fun t => c830 h t _x9 h9 _x14 h0 h1
  have h11 : p true 1 6 := Classical.byContradiction (fun t => c11 h h10 t)
  have h12 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h13 : ¬ p true 3 4 := fun t => c71 h _x26 h12 h7 _x29 t h2
  have h14 : ¬ p true 1 4 := fun t => c115 h _x26 h3 _x33 h7 t h2
  have h15 : ¬ p true 5 6 := fun t => c357 h _x26 h3 _x33 h7 h11 t
  have h16 : ¬ p false 0 4 := fun t => c9816 h t _x33 _x35 _x14 _x9 _x2 _x3 _x39 _x26 _x29
  have h17 : p true 0 4 := Classical.byContradiction (fun t => c4 h h16 t)
  have h18 : ¬ p true 3 5 := fun t => c73 h h17 h12 h7 _x29 t h2
  have h19 : ¬ p true 1 5 := fun t => c85 h h17 h12 _x33 _x29 t h2
  exact c1787 h h14 h8 h13 h4 h19 _x35 h18 h15
theorem c9818 (_x4 : p false 0 4) (_x21 : p false 5 6) (_x12 : p false 2 3) (_x13 : p false 2 4) (_x14 : p false 2 5) (_x9 : p false 1 4) (_x2 : ¬ p false 0 2) (_x3 : ¬ p false 0 3) (_x17 : p false 3 5) (_x18 : p false 3 6) (_x20 : p false 4 6) : False := by
  have h0 : ¬ p false 1 6 := fun t => c830 h t _x9 _x13 _x14 _x17 _x18
  have h1 : ¬ p false 1 2 := fun t => c768 h _x9 t _x14 _x17 _x18 _x20
  have h2 : ¬ p false 0 6 := fun t => c710 h t _x4 _x13 _x14 _x17 _x18
  have h3 : ¬ p false 0 5 := fun t => c728 h t _x4 _x20 _x18 _x12 _x14
  exact c9411 h _x9 h0 h3 _x12 _x3 h2 _x13 _x21 h1 _x18 _x2 _x14 _x20
theorem c9819 (_x21 : p false 5 6) (_x12 : p false 2 3) (_x16 : p false 3 4) (_x13 : p false 2 4) (_x14 : p false 2 5) (_x9 : p false 1 4) (_x2 : ¬ p false 0 2) (_x3 : ¬ p false 0 3) (_x17 : p false 3 5) (_x18 : p false 3 6) (_x20 : p false 4 6) : False := by
  have h0 : ¬ p false 1 6 := fun t => c830 h t _x9 _x13 _x14 _x17 _x18
  have h1 : ¬ p false 1 2 := fun t => c768 h _x9 t _x14 _x17 _x18 _x20
  have h2 : ¬ p false 1 3 := fun t => c824 h _x9 t _x18 _x21 _x14 _x13
  have h3 : ¬ p false 0 4 := fun t => c9818 h t _x21 _x12 _x13 _x14 _x9 _x2 _x3 _x17 _x18 _x20
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c5094 h h2 h0 h3 _x2 _x18 _x20 t _x3 _x14 h1 _x12)
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c9496 h _x9 t h0 _x21 _x3 _x12 h3 _x18 h1 _x2 _x14 _x20)
  exact c732 h h4 h5 _x14 _x13 _x16 _x18
theorem c9820 (_x9 : p false 1 4) (_x2 : ¬ p false 0 2) (_x3 : ¬ p false 0 3) (_x1 : ¬ p false 0 1) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c9809 h t _x39 _x26 _x29)
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h4 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h5 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h5)
  have h7 : p false 2 5 := Classical.byContradiction (fun t => c9815 h t _x9 _x2 _x3 _x1 _x39 _x26 _x29)
  have h8 : ¬ p false 1 2 := fun t => c768 h _x9 t h7 h2 h3 h6
  have h9 : p true 1 2 := Classical.byContradiction (fun t => c7 h h8 t)
  have h10 : ¬ p true 2 5 := fun t => c9812 h h8 t _x9 _x2 _x3 _x1 _x39 _x26 _x29
  have h11 : ¬ p true 2 4 := fun t => c107 h _x26 h1 _x29 h9 t h4
  have h12 : ¬ p true 3 4 := fun t => c71 h _x26 h0 h9 _x29 t h4
  have h13 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h11)
  have h14 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h12)
  have h15 : ¬ p false 1 6 := fun t => c830 h t _x9 h13 h7 h2 h3
  have h16 : p true 1 6 := Classical.byContradiction (fun t => c11 h h15 t)
  have h17 : ¬ p true 2 3 := fun t => c9817 h t h10 h7 _x9 _x2 _x3 _x39 _x26 _x29
  have h18 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h17)
  have h19 : ¬ p false 1 5 := fun t => c848 h t _x9 h6 h3 h18 h7
  have h20 : ¬ p false 5 6 := fun t => c9819 h t h18 h14 h13 h7 _x9 _x2 _x3 h2 h3 h6
  have h21 : p true 5 6 := Classical.byContradiction (fun t => c21 h h20 t)
  have h22 : ¬ p true 2 6 := fun t => c349 h _x26 h1 _x29 h9 t h21
  have h23 : ¬ p true 0 4 := fun t => c441 h t h0 h9 h16 h21 h4
  have h24 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h22)
  have h25 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h23)
  have h26 : ¬ p false 1 3 := fun t => c812 h _x9 t h2 h7 h24 h6
  have h27 : p false 0 6 := Classical.byContradiction (fun t => c8137 h _x3 t h13 _x2 h26 h19 h8 h2 h15 h24 h3)
  exact c718 h h27 h25 h14 h2 h7 h24
theorem c9821 (_x4 : p false 0 4) (_x21 : p false 5 6) (_x13 : p false 2 4) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) (_x14 : p false 2 5) (_x9 : ¬ p false 1 4) (_x2 : ¬ p false 0 2) (_x3 : ¬ p false 0 3) (_x17 : p false 3 5) (_x18 : p false 3 6) (_x20 : p false 4 6) : False := by
  have h0 : ¬ p false 0 6 := fun t => c710 h t _x4 _x13 _x14 _x17 _x18
  have h1 : ¬ p false 0 5 := fun t => c728 h t _x4 _x20 _x18 _x12 _x14
  have h2 : ¬ p false 1 6 := fun t => c9422 h _x13 t _x21 _x7 h1 h0 _x3 _x12 _x17 _x2 _x14 _x20
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c875 h _x2 _x3 h1 h0 _x7 t _x9 h2)
  have h4 : p false 1 5 := Classical.byContradiction (fun t => c873 h _x2 _x3 h1 h0 _x7 _x9 t h2)
  exact c822 h h4 h3 _x18 _x20 _x13 _x14
theorem c9822 (_x6 : p false 0 6) (_x4 : ¬ p false 0 4) (_x16 : p false 3 4) (_x13 : p false 2 4) (_x7 : ¬ p false 1 2) (_x14 : p false 2 5) (_x9 : ¬ p false 1 4) (_x2 : ¬ p false 0 2) (_x3 : ¬ p false 0 3) (_x17 : p false 3 5) (_x18 : p false 3 6) (_x20 : p false 4 6) : False := by
  have h0 : ¬ p false 0 5 := fun t => c732 h _x6 t _x14 _x13 _x16 _x18
  have h1 : ¬ p false 1 5 := fun t => c8930 h _x13 _x7 _x16 _x3 _x14 _x6 _x9 _x17 _x18 t _x20
  have h2 : p false 1 6 := Classical.byContradiction (fun t => c883 h _x2 _x3 _x4 h0 _x7 _x9 h1 t)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c886 h _x2 _x3 _x4 h0 _x7 t _x9 h1)
  exact c810 h h2 h3 _x17 _x14 _x13 _x20
theorem c9823 (_x21 : p false 5 6) (_x16 : p false 3 4) (_x13 : p false 2 4) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) (_x14 : p false 2 5) (_x9 : ¬ p false 1 4) (_x2 : ¬ p false 0 2) (_x3 : ¬ p false 0 3) (_x17 : p false 3 5) (_x18 : p false 3 6) (_x40 : p true 4 5) (_x20 : p false 4 6) (_x26 : p true 0 5) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h2 : ¬ p false 0 4 := fun t => c9821 h t _x21 _x13 _x7 _x12 _x14 _x9 _x2 _x3 _x17 _x18 _x20
  have h3 : ¬ p false 0 6 := fun t => c9822 h t h2 _x16 _x13 _x7 _x14 _x9 _x2 _x3 _x17 _x18 _x20
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c6 h h3 t)
  have h5 : ¬ p true 2 6 := fun t => c499 h h4 _x26 _x40 h1 h0 t
  have h6 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h5)
  have h7 : p false 1 6 := Classical.byContradiction (fun t => c9472 h _x3 _x9 t _x21 h3 _x16 _x13 h2 h6 _x7 _x2)
  have h8 : ¬ p false 1 3 := fun t => c810 h h7 t _x17 _x14 _x13 _x20
  have h9 : ¬ p false 1 5 := fun t => c852 h h7 t _x14 _x13 _x16 _x18
  exact c8103 h _x3 _x2 h9 _x13 h3 h8 _x7 _x17 _x9 h6 _x18
theorem c9824 (_x7 : ¬ p false 1 2) (_x9 : ¬ p false 1 4) (_x2 : ¬ p false 0 2) (_x3 : ¬ p false 0 3) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h3 : ¬ p true 2 3 := fun t => c83 h _x26 h0 t _x29 h2 h1
  have h4 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h3)
  have h5 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h6 : ¬ p true 2 5 := fun t => c105 h h5 h0 t h1 h2 _x29
  have h7 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h6)
  have h8 : p false 3 5 := Classical.byContradiction (fun t => c9809 h t _x39 _x26 _x29)
  have h9 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h10 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h11 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h10)
  have h12 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h13 : ¬ p true 2 4 := fun t => c107 h _x26 h5 _x29 h12 t h1
  have h14 : ¬ p true 3 4 := fun t => c71 h _x26 h0 h12 _x29 t h1
  have h15 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h13)
  have h16 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h14)
  have h17 : ¬ p false 5 6 := fun t => c9823 h t h16 h15 _x7 h4 h7 _x9 _x2 _x3 h8 h9 h1 h11 _x26
  have h18 : p true 5 6 := Classical.byContradiction (fun t => c21 h h17 t)
  have h19 : ¬ p true 2 6 := fun t => c349 h _x26 h5 _x29 h12 t h18
  have h20 : ¬ p true 0 6 := fun t => c551 h t h5 _x29 h2 h1 h18
  have h21 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h19)
  have h22 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h20)
  have h23 : ¬ p false 0 4 := fun t => c718 h h22 t h16 h8 h7 h21
  exact c9822 h h22 h23 h16 h15 _x7 h7 _x9 _x2 _x3 h8 h9 h11
theorem c9825 (_x4 : p false 0 4) (_x11 : ¬ p false 1 6) (_x8 : ¬ p false 1 3) (_x10 : ¬ p false 1 5) (_x13 : p false 2 4) (_x12 : p false 2 3) (_x14 : p false 2 5) (_x9 : ¬ p false 1 4) (_x2 : ¬ p false 0 2) (_x3 : ¬ p false 0 3) (_x17 : p false 3 5) (_x18 : p false 3 6) (_x20 : p false 4 6) : False := by
  have h0 : ¬ p false 0 6 := fun t => c710 h t _x4 _x13 _x14 _x17 _x18
  have h1 : ¬ p false 0 5 := fun t => c728 h t _x4 _x20 _x18 _x12 _x14
  exact c872 h _x2 _x3 h1 h0 _x8 _x9 _x10 _x11
theorem c9826 (_x11 : ¬ p false 1 6) (_x8 : ¬ p false 1 3) (_x20 : p false 4 6) (_x10 : ¬ p false 1 5) (_x13 : p false 2 4) (_x12 : p false 2 3) (_x14 : p false 2 5) (_x9 : ¬ p false 1 4) (_x2 : ¬ p false 0 2) (_x3 : ¬ p false 0 3) (_x17 : p false 3 5) (_x18 : p false 3 6) : False := by
  have h0 : ¬ p false 0 4 := fun t => c9825 h t _x11 _x8 _x10 _x13 _x12 _x14 _x9 _x2 _x3 _x17 _x18 _x20
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c882 h _x2 _x3 h0 t _x8 _x9 _x10 _x11)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c877 h _x2 _x3 h0 t _x8 _x9 _x10 _x11)
  exact c734 h h2 h1 _x17 _x12 _x13 _x20
theorem c9827 (_x27 : p true 0 6) (_x28 : ¬ p true 1 2) (_x37 : p true 3 4) (_x34 : ¬ p true 2 4) (_x33 : ¬ p true 2 3) (_x35 : ¬ p true 2 5) (_x30 : p true 1 4) (_x24 : p true 0 3) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h1 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h2 : ¬ p true 5 6 := fun t => c551 h _x27 _x24 _x29 _x30 h0 t
  have h3 : ¬ p true 1 6 := fun t => c621 h _x27 _x26 h0 _x37 _x29 t
  exact c1587 h _x28 _x33 _x34 _x35 h3 _x39 h1 h2
theorem c9828 (_x13 : p false 2 4) (_x21 : p false 5 6) (_x9 : ¬ p false 1 4) (_x2 : ¬ p false 0 2) (_x3 : ¬ p false 0 3) (_x22 : p true 0 1) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c9824 h t _x9 _x2 _x3 _x39 _x26 _x29)
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h4 : ¬ p true 2 3 := fun t => c83 h _x26 h1 t _x29 h3 h2
  have h5 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h4)
  have h6 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h7 : ¬ p true 2 5 := fun t => c105 h h6 h1 t h2 h3 _x29
  have h8 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h7)
  have h9 : p false 3 5 := Classical.byContradiction (fun t => c9809 h t _x39 _x26 _x29)
  have h10 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h11 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h12 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h11)
  have h13 : ¬ p false 1 5 := fun t => c762 h t h0 _x13 h12 h10 h9
  have h14 : ¬ p false 1 3 := fun t => c764 h t h0 _x13 h12 _x21 h9
  have h15 : p true 1 5 := Classical.byContradiction (fun t => c10 h h13 t)
  have h16 : ¬ p true 2 4 := fun t => c97 h h6 h1 t h2 h15 _x29
  have h17 : p false 1 6 := Classical.byContradiction (fun t => c9826 h t h14 h12 h13 _x13 h5 h8 _x9 _x2 _x3 h9 h10)
  have h18 : ¬ p false 3 4 := fun t => c754 h h17 h0 _x13 t h9 _x21
  have h19 : p true 3 4 := Classical.byContradiction (fun t => c16 h h18 t)
  have h20 : ¬ p true 1 2 := fun t => c71 h _x26 h1 t _x29 h19 h2
  have h21 : ¬ p true 0 6 := fun t => c9827 h t h20 h19 h16 h4 h7 h3 h6 _x39 _x26 _x29
  have h22 : p true 1 6 := Classical.byContradiction (fun t => c1591 h h20 h4 h16 h7 h21 t _x39 h11)
  have h23 : p true 5 6 := Classical.byContradiction (fun t => c1588 h h20 h4 h16 h7 h21 _x39 h11 t)
  exact c549 h h6 _x22 h22 h23 h2 h19
theorem c9829 (_x21 : p false 5 6) (_x2 : ¬ p false 0 2) (_x3 : ¬ p false 0 3) (_x1 : ¬ p false 0 1) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 1 4 := fun t => c9820 h t _x2 _x3 _x1 _x39 _x26 _x29
  have h1 : p false 1 2 := Classical.byContradiction (fun t => c9824 h t h0 _x2 _x3 _x39 _x26 _x29)
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h4 : p true 1 4 := Classical.byContradiction (fun t => c9 h h0 t)
  have h5 : ¬ p true 2 3 := fun t => c83 h _x26 h2 t _x29 h4 h3
  have h6 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h5)
  have h7 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h8 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h9 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h10 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h11 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h10)
  have h12 : ¬ p false 2 4 := fun t => c9828 h t _x21 h0 _x2 _x3 h8 _x39 _x26 _x29
  have h13 : p true 2 4 := Classical.byContradiction (fun t => c13 h h12 t)
  have h14 : ¬ p true 1 5 := fun t => c97 h h7 h2 h13 h3 t _x29
  have h15 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h14)
  have h16 : ¬ p false 3 4 := fun t => c744 h h15 h1 h6 t h11 _x21
  have h17 : ¬ p false 4 5 := fun t => c750 h h15 h1 h6 h9 h11 t
  have h18 : p false 0 6 := Classical.byContradiction (fun t => c1031 h _x1 _x2 _x3 t h0 h12 h16 h17)
  have h19 : p false 0 5 := Classical.byContradiction (fun t => c1036 h _x1 _x2 _x3 t h0 h12 h16 h17)
  exact c370 h h18 h19 h15 h1 h6 h9
theorem c9830 (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x42 : p true 5 6) (_x7 : p false 1 2) (_x33 : ¬ p true 2 3) (_x35 : ¬ p true 2 5) (_x23 : p true 0 2) (_x24 : p true 0 3) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c9809 h t _x39 _x26 _x29)
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h4 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h5 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h5)
  have h7 : ¬ p false 1 5 := fun t => c762 h t _x7 _x13 h6 h3 h2
  have h8 : ¬ p false 0 4 := fun t => c710 h h0 t _x13 h1 h2 h3
  have h9 : p true 1 5 := Classical.byContradiction (fun t => c10 h h7 t)
  have h10 : p true 0 4 := Classical.byContradiction (fun t => c4 h h8 t)
  have h11 : ¬ p true 2 4 := fun t => c97 h _x24 _x23 t h4 h9 _x29
  have h12 : ¬ p true 1 6 := fun t => c561 h h10 _x24 _x29 t _x42 h4
  have h13 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h12)
  have h14 : p true 1 2 := Classical.byContradiction (fun t => c1591 h t _x33 h11 _x35 _x27 h12 _x39 h5)
  have h15 : ¬ p false 3 4 := fun t => c766 h h13 _x7 h1 h2 t h6
  have h16 : ¬ p true 3 4 := fun t => c71 h _x26 _x23 h14 _x29 t h4
  exact c16 h h15 h16
theorem c9831 (_x2 : ¬ p false 0 2) (_x3 : ¬ p false 0 3) (_x1 : ¬ p false 0 1) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c9809 h t _x39 _x26 _x29)
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h4 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h5 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h5)
  have h7 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h8 : ¬ p false 1 4 := fun t => c9820 h t _x2 _x3 _x1 _x39 _x26 _x29
  have h9 : p true 1 4 := Classical.byContradiction (fun t => c9 h h8 t)
  have h10 : ¬ p true 2 5 := fun t => c105 h h0 h7 t h4 h9 _x29
  have h11 : ¬ p true 2 3 := fun t => c83 h _x26 h7 t _x29 h9 h4
  have h12 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h11)
  have h13 : p false 1 2 := Classical.byContradiction (fun t => c9824 h t h8 _x2 _x3 _x39 _x26 _x29)
  have h14 : ¬ p false 5 6 := fun t => c9829 h t _x2 _x3 _x1 _x39 _x26 _x29
  have h15 : p true 5 6 := Classical.byContradiction (fun t => c21 h h14 t)
  have h16 : ¬ p true 2 6 := fun t => c401 h h7 h1 h9 h4 h15 t
  have h17 : ¬ p true 0 6 := fun t => c551 h t h0 _x29 h9 h4 h15
  have h18 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h16)
  have h19 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h17)
  have h20 : ¬ p false 2 4 := fun t => c9830 h t h17 h15 h13 h11 h10 h7 h0 _x39 _x26 _x29
  have h21 : p true 2 4 := Classical.byContradiction (fun t => c13 h h20 t)
  have h22 : ¬ p true 1 5 := fun t => c97 h h0 h7 h21 h4 t _x29
  have h23 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h22)
  have h24 : ¬ p false 4 5 := fun t => c750 h h23 h13 h12 h3 h6 t
  have h25 : ¬ p false 3 4 := fun t => c782 h h23 h13 h18 h6 t h2
  have h26 : ¬ p false 0 5 := fun t => c370 h h19 t h23 h13 h12 h3
  exact c1036 h _x1 _x2 _x3 h26 h8 h20 h25 h24
theorem c9832 (_x14 : ¬ p false 2 5) (_x21 : p false 5 6) (_x5 : ¬ p false 0 5) (_x7 : ¬ p false 1 2) (_x2 : p false 0 2) (_x3 : ¬ p false 0 3) (_x1 : ¬ p false 0 1) (_x17 : p false 3 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : ¬ p true 2 4 := fun t => c107 h _x26 h1 _x29 h2 t h0
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h3)
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h6 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h6)
  have h8 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h9 : ¬ p true 3 4 := fun t => c33 h h1 h5 h2 h8 h0 t
  have h10 : ¬ p true 0 4 := fun t => c109 h t h1 _x29 h2 h8 h0
  have h11 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h9)
  have h12 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h10)
  have h13 : ¬ p false 0 6 := fun t => c634 h t _x2 h4 h11 _x17 _x21
  have h14 : ¬ p false 2 6 := fun t => c666 h h12 _x2 t _x21 _x17 h11
  have h15 : ¬ p false 2 3 := fun t => c628 h h12 _x2 t _x17 _x21 h7
  exact c924 h _x1 _x3 _x5 h13 _x7 h15 _x14 h14
theorem c9833 (_x6 : ¬ p false 0 6) (_x8 : ¬ p false 1 3) (_x4 : ¬ p false 0 4) (_x14 : p false 2 5) (_x5 : ¬ p false 0 5) (_x7 : ¬ p false 1 2) (_x9 : p false 1 4) (_x3 : ¬ p false 0 3) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c9809 h t _x39 _x26 _x29)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : ¬ p true 2 4 := fun t => c107 h _x26 h0 _x29 h4 t h2
  have h6 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h5)
  have h7 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h8 : ¬ p false 1 6 := fun t => c830 h t _x9 h6 _x14 h3 h7
  have h9 : p true 1 6 := Classical.byContradiction (fun t => c11 h h8 t)
  have h10 : ¬ p true 5 6 := fun t => c561 h h1 h0 _x29 h9 t h2
  have h11 : ¬ p true 2 5 := fun t => c109 h h1 h0 _x29 h4 t h2
  have h12 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h13 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h12)
  have h14 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h15 : ¬ p false 2 6 := fun t => c9527 h _x9 h8 _x4 _x5 _x3 h7 t h6 h3 _x6 _x7 _x14 h13
  have h16 : ¬ p false 2 3 := fun t => c5102 h _x8 h8 _x4 h13 h7 _x6 _x3 _x5 _x14 _x7 t
  have h17 : p true 2 6 := Classical.byContradiction (fun t => c15 h h15 t)
  have h18 : p true 2 3 := Classical.byContradiction (fun t => c12 h h16 t)
  have h19 : ¬ p true 1 4 := fun t => c499 h h14 _x26 h2 t h4 h17
  have h20 : ¬ p true 1 5 := fun t => c361 h _x26 h0 h18 h17 h9 t
  exact c8886 h h4 h19 h11 h10 h17 h5 h14 h20 _x26 _x29
theorem c9834 (_x21 : p false 5 6) (_x7 : ¬ p false 1 2) (_x9 : p false 1 4) (_x3 : ¬ p false 0 3) (_x1 : ¬ p false 0 1) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h0)
  have h2 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c9831 h t _x3 _x1 _x39 _x26 _x29)
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c9809 h t _x39 _x26 _x29)
  have h5 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h6 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h8 : ¬ p true 2 4 := fun t => c107 h _x26 h6 _x29 h7 t h5
  have h9 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h8)
  have h10 : ¬ p false 0 5 := fun t => c642 h t h3 h9 h1 h2 h4
  have h11 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h12 : p false 2 5 := Classical.byContradiction (fun t => c9832 h t _x21 h10 _x7 h3 _x3 _x1 h4 _x26 _x29)
  have h13 : ¬ p false 0 4 := fun t => c648 h t h3 h12 h4 h2 h1
  have h14 : ¬ p false 1 6 := fun t => c830 h t _x9 h9 h12 h4 h2
  have h15 : ¬ p false 1 3 := fun t => c824 h _x9 t h2 _x21 h12 h9
  have h16 : p true 0 4 := Classical.byContradiction (fun t => c4 h h13 t)
  have h17 : p true 1 6 := Classical.byContradiction (fun t => c11 h h14 t)
  have h18 : ¬ p true 2 5 := fun t => c109 h h16 h6 _x29 h7 t h5
  have h19 : ¬ p true 5 6 := fun t => c561 h h16 h6 _x29 h17 t h5
  have h20 : p false 0 6 := Classical.byContradiction (fun t => c9833 h t h15 h13 h12 h10 _x7 _x9 _x3 _x39 _x26 _x29)
  have h21 : ¬ p false 3 4 := fun t => c646 h h20 h3 h12 h4 t h1
  have h22 : p true 3 4 := Classical.byContradiction (fun t => c16 h h21 t)
  have h23 : ¬ p true 2 3 := fun t => c23 h _x26 h11 h7 t h22 h5
  have h24 : ¬ p true 0 2 := fun t => c71 h _x26 t h7 _x29 h22 h5
  have h25 : ¬ p true 0 6 := fun t => c621 h t _x26 h5 h22 _x29 h17
  exact c1593 h h24 h23 h8 h18 h25 _x39 h0 h19
theorem c9835 (_x35 : p true 2 5) (_x7 : ¬ p false 1 2) (_x9 : p false 1 4) (_x3 : ¬ p false 0 3) (_x1 : ¬ p false 0 1) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h2 : ¬ p false 5 6 := fun t => c9834 h t _x7 _x9 _x3 _x1 _x39 _x26 _x29
  have h3 : p true 5 6 := Classical.byContradiction (fun t => c21 h h2 t)
  have h4 : ¬ p true 2 6 := fun t => c349 h _x26 h1 _x29 h0 t h3
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h4)
  have h6 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h7 : ¬ p true 2 4 := fun t => c107 h _x26 h1 _x29 h0 t h6
  have h8 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h7)
  have h9 : p false 0 2 := Classical.byContradiction (fun t => c9831 h t _x3 _x1 _x39 _x26 _x29)
  have h10 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h11 : p false 3 5 := Classical.byContradiction (fun t => c9809 h t _x39 _x26 _x29)
  have h12 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h13 : ¬ p true 3 4 := fun t => c33 h h1 h10 h0 _x35 h6 t
  have h14 : ¬ p true 0 4 := fun t => c109 h t h1 _x29 h0 _x35 h6
  have h15 : ¬ p true 0 6 := fun t => c347 h t h1 _x29 h0 _x35 h3
  have h16 : ¬ p true 2 3 := fun t => c9729 h t h4 _x35 h10 h0 h1 _x39 _x26 _x29
  have h17 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h13)
  have h18 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h14)
  have h19 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h15)
  have h20 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h16)
  have h21 : ¬ p false 4 5 := fun t => c724 h h19 h18 t h11 h20 h5
  have h22 : ¬ p false 1 3 := fun t => c222 h h18 h9 h5 h12 t _x9
  have h23 : ¬ p false 1 6 := fun t => c206 h h19 h9 h20 h17 _x9 t
  exact c8275 h h17 _x7 h18 h22 h23 h20 h8 h19 _x1 h9 h5 h12 h21
theorem c9836 (_x7 : ¬ p false 1 2) (_x9 : p false 1 4) (_x3 : ¬ p false 0 3) (_x1 : ¬ p false 0 1) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 2 := Classical.byContradiction (fun t => c9831 h t _x3 _x1 _x39 _x26 _x29)
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c9809 h t _x39 _x26 _x29)
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h4 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h5 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h5)
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h8 : ¬ p true 2 4 := fun t => c107 h _x26 h1 _x29 h7 t h4
  have h9 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h8)
  have h10 : ¬ p false 5 6 := fun t => c9834 h t _x7 _x9 _x3 _x1 _x39 _x26 _x29
  have h11 : p true 5 6 := Classical.byContradiction (fun t => c21 h h10 t)
  have h12 : ¬ p true 2 5 := fun t => c9835 h t _x7 _x9 _x3 _x1 _x39 _x26 _x29
  have h13 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h12)
  have h14 : ¬ p false 0 4 := fun t => c648 h t h0 h13 h2 h3 h6
  have h15 : ¬ p false 1 6 := fun t => c830 h t _x9 h9 h13 h2 h3
  have h16 : p true 0 4 := Classical.byContradiction (fun t => c4 h h14 t)
  have h17 : p true 1 6 := Classical.byContradiction (fun t => c11 h h15 t)
  exact c561 h h16 h1 _x29 h17 h11 h4
theorem c9837 (_x21 : p false 5 6) (_x13 : p false 2 4) (_x7 : p false 1 2) (_x9 : p false 1 4) (_x2 : p false 0 2) (_x3 : ¬ p false 0 3) (_x22 : p true 0 1) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 5 := Classical.byContradiction (fun t => c9809 h t _x39 _x26 _x29)
  have h1 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h1)
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h4 : ¬ p false 1 5 := fun t => c762 h t _x7 _x13 h2 h3 h0
  have h5 : ¬ p false 0 5 := fun t => c642 h t _x2 _x13 h2 h3 h0
  have h6 : ¬ p false 2 5 := fun t => c768 h _x9 _x7 t h0 h3 h2
  have h7 : p true 2 5 := Classical.byContradiction (fun t => c14 h h6 t)
  have h8 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h9 : ¬ p false 2 3 := fun t => c748 h _x9 _x7 t h0 _x21 h2
  have h10 : ¬ p false 1 3 := fun t => c764 h t _x7 _x13 h2 _x21 h0
  have h11 : ¬ p false 3 4 := fun t => c9813 h _x21 _x7 t h7 _x9 h8 _x22 h0 _x26 _x29
  have h12 : p true 2 3 := Classical.byContradiction (fun t => c12 h h9 t)
  have h13 : p false 4 5 := Classical.byContradiction (fun t => c1686 h _x3 h10 h9 h11 h5 h4 h6 t)
  have h14 : ¬ p false 0 6 := fun t => c430 h t _x2 _x7 _x9 h13 _x21
  have h15 : ¬ p false 1 6 := fun t => c758 h t _x7 _x13 h13 h0 h3
  have h16 : p true 0 6 := Classical.byContradiction (fun t => c6 h h14 t)
  have h17 : p true 1 6 := Classical.byContradiction (fun t => c11 h h15 t)
  exact c377 h h16 _x26 h7 h12 _x29 h17
theorem c9838 (_x33 : p true 2 3) (_x21 : ¬ p false 5 6) (_x10 : ¬ p false 1 5) (_x5 : ¬ p false 0 5) (_x13 : p false 2 4) (_x14 : ¬ p false 2 5) (_x7 : p false 1 2) (_x9 : p false 1 4) (_x2 : p false 0 2) (_x24 : p true 0 3) (_x22 : p true 0 1) (_x18 : p false 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h3 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h3)
  have h5 : ¬ p true 0 4 := fun t => c37 h t _x22 _x29 _x33 h1 h2
  have h6 : ¬ p true 1 6 := fun t => c307 h _x24 _x22 t h0 h1 _x33
  have h7 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h5)
  have h8 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h6)
  have h9 : ¬ p false 3 4 := fun t => c198 h h7 _x2 _x7 h8 _x18 t
  have h10 : ¬ p false 2 3 := fun t => c208 h h7 _x2 t _x18 h8 _x9
  exact c9311 h _x18 h10 _x13 h9 _x21 _x5 _x2 h7 h8 _x7 _x10 _x14 h4
theorem c9839 (_x4 : p false 0 4) (_x12 : p false 2 3) (_x42 : p true 5 6) (_x31 : p true 1 5) (_x35 : p true 2 5) (_x7 : p false 1 2) (_x9 : p false 1 4) (_x2 : p false 0 2) (_x24 : p true 0 3) (_x22 : p true 0 1) (_x18 : p false 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h1 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h2 : ¬ p false 1 6 := fun t => c208 h _x4 _x2 _x12 _x18 t _x9
  have h3 : ¬ p false 0 6 := fun t => c250 h t _x4 _x9 _x7 _x12 _x18
  have h4 : p true 1 6 := Classical.byContradiction (fun t => c11 h h2 t)
  have h5 : p true 0 6 := Classical.byContradiction (fun t => c6 h h3 t)
  have h6 : ¬ p true 0 2 := fun t => c337 h _x24 t _x35 _x42 h4 _x29
  have h7 : ¬ p true 2 6 := fun t => c353 h _x26 _x24 _x29 h4 t _x35
  have h8 : ¬ p true 0 4 := fun t => c561 h t _x24 _x29 h4 _x42 h0
  have h9 : ¬ p true 3 4 := fun t => c549 h _x24 _x22 h4 _x42 h0 t
  have h10 : ¬ p true 1 4 := fun t => c551 h h5 _x24 _x29 t h0 _x42
  exact c6680 h h7 h8 _x29 h0 h9 h10 h1 h4 _x31 _x24 _x42 _x26 h6 h5
theorem c9840 (_x13 : p false 2 4) (_x9 : p false 1 4) (_x3 : ¬ p false 0 3) (_x1 : ¬ p false 0 1) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 5 := Classical.byContradiction (fun t => c9809 h t _x39 _x26 _x29)
  have h1 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h1)
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h4 : p false 1 2 := Classical.byContradiction (fun t => c9836 h t _x9 _x3 _x1 _x39 _x26 _x29)
  have h5 : ¬ p false 2 5 := fun t => c768 h _x9 h4 t h0 h3 h2
  have h6 : p true 2 5 := Classical.byContradiction (fun t => c14 h h5 t)
  have h7 : p false 0 2 := Classical.byContradiction (fun t => c9831 h t _x3 _x1 _x39 _x26 _x29)
  have h8 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h9 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h10 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h11 : ¬ p false 0 5 := fun t => c642 h t h7 _x13 h2 h3 h0
  have h12 : ¬ p false 1 5 := fun t => c762 h t h4 _x13 h2 h3 h0
  have h13 : p true 1 5 := Classical.byContradiction (fun t => c10 h h12 t)
  have h14 : ¬ p false 5 6 := fun t => c9837 h t _x13 h4 _x9 h7 _x3 h9 _x39 _x26 _x29
  have h15 : p true 5 6 := Classical.byContradiction (fun t => c21 h h14 t)
  have h16 : ¬ p true 2 3 := fun t => c9838 h t h14 h12 h11 _x13 h5 h4 _x9 h7 h8 h9 h3 _x26 _x29
  have h17 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h16)
  have h18 : ¬ p false 0 4 := fun t => c9839 h t h17 h15 h13 h6 h4 _x9 h7 h8 h9 h3 _x26 _x29
  have h19 : p true 0 4 := Classical.byContradiction (fun t => c4 h h18 t)
  have h20 : ¬ p true 1 2 := fun t => c109 h h19 h8 _x29 t h6 h10
  have h21 : ¬ p true 2 4 := fun t => c113 h h19 h8 _x29 h13 h6 t
  have h22 : ¬ p true 1 6 := fun t => c561 h h19 h8 _x29 t h15 h10
  have h23 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h22)
  have h24 : ¬ p false 4 5 := fun t => c758 h h23 h4 _x13 t h0 h3
  have h25 : p false 0 6 := Classical.byContradiction (fun t => c1069 h _x1 _x3 h18 t h12 h5 h24 h14)
  have h26 : ¬ p false 3 4 := fun t => c5543 h h25 h14 h12 h2 t _x9 h3 h5 _x13 h24 h4 h17
  have h27 : p true 3 4 := Classical.byContradiction (fun t => c16 h h26 t)
  have h28 : ¬ p true 0 2 := fun t => c41 h t h9 _x29 h27 h10 h6
  have h29 : ¬ p true 0 6 := fun t => c595 h t h19 h27 _x29 h13 h15
  exact c1611 h h28 h20 h16 h21 h29 h22 _x39 h1
theorem c9841 (_x4 : p false 0 4) (_x42 : p true 5 6) (_x12 : p false 2 3) (_x35 : p true 2 5) (_x7 : p false 1 2) (_x9 : p false 1 4) (_x2 : p false 0 2) (_x24 : p true 0 3) (_x22 : p true 0 1) (_x18 : p false 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 1 5 := fun t => c8614 h _x9 _x18 _x2 _x7 _x4 _x12 t _x29
  have h1 : ¬ p true 1 5 := fun t => c9839 h _x4 _x12 _x42 t _x35 _x7 _x9 _x2 _x24 _x22 _x18 _x26 _x29
  exact c10 h h0 h1
theorem c9842 (_x9 : p false 1 4) (_x3 : ¬ p false 0 3) (_x1 : ¬ p false 0 1) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 2 := Classical.byContradiction (fun t => c9831 h t _x3 _x1 _x39 _x26 _x29)
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c9809 h t _x39 _x26 _x29)
  have h4 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h5 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h6 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h6)
  have h8 : p false 1 2 := Classical.byContradiction (fun t => c9836 h t _x9 _x3 _x1 _x39 _x26 _x29)
  have h9 : ¬ p false 2 5 := fun t => c768 h _x9 h8 t h3 h4 h7
  have h10 : p true 2 5 := Classical.byContradiction (fun t => c14 h h9 t)
  have h11 : ¬ p false 2 4 := fun t => c9840 h t _x9 _x3 _x1 _x39 _x26 _x29
  have h12 : p true 2 4 := Classical.byContradiction (fun t => c13 h h11 t)
  have h13 : ¬ p true 2 3 := fun t => c35 h _x26 h2 _x29 t h12 h5
  have h14 : ¬ p true 1 2 := fun t => c107 h _x26 h1 _x29 t h12 h5
  have h15 : ¬ p true 3 4 := fun t => c39 h _x26 h2 _x29 t h12 h10
  have h16 : ¬ p true 1 4 := fun t => c111 h _x26 h1 _x29 t h12 h10
  have h17 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h13)
  have h18 : ¬ p false 5 6 := fun t => c748 h _x9 h8 h17 h3 t h7
  have h19 : p true 5 6 := Classical.byContradiction (fun t => c21 h h18 t)
  have h20 : ¬ p false 0 4 := fun t => c9841 h t h19 h17 h10 h8 _x9 h0 h1 h2 h4 _x26 _x29
  have h21 : p true 0 4 := Classical.byContradiction (fun t => c4 h h20 t)
  have h22 : ¬ p true 1 5 := fun t => c113 h h21 h1 _x29 t h10 h12
  have h23 : ¬ p true 1 6 := fun t => c427 h h21 h2 t h19 h10 h12
  have h24 : ¬ p true 3 5 := fun t => c43 h h21 h2 _x29 t h10 h12
  exact c1237 h h14 h16 h22 h23 h13 h15 h24 _x39
theorem c9843 (_x14 : ¬ p false 2 5) (_x7 : ¬ p false 1 2) (_x3 : ¬ p false 0 3) (_x1 : ¬ p false 0 1) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h0)
  have h2 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c9831 h t _x3 _x1 _x39 _x26 _x29)
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c9809 h t _x39 _x26 _x29)
  have h5 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h6 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h8 : ¬ p true 2 4 := fun t => c107 h _x26 h6 _x29 h7 t h5
  have h9 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h8)
  have h10 : ¬ p false 0 5 := fun t => c642 h t h3 h9 h1 h2 h4
  have h11 : ¬ p false 1 4 := fun t => c9842 h t _x3 _x1 _x39 _x26 _x29
  have h12 : p true 1 4 := Classical.byContradiction (fun t => c9 h h11 t)
  have h13 : ¬ p true 2 3 := fun t => c115 h _x26 h6 t h7 h12 h5
  have h14 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h13)
  have h15 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h16 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h17 : ¬ p false 5 6 := fun t => c9832 h _x14 t h10 _x7 h3 _x3 _x1 h4 _x26 _x29
  have h18 : ¬ p true 3 4 := fun t => c33 h h6 h15 h7 h16 h5 t
  have h19 : ¬ p true 0 4 := fun t => c109 h t h6 _x29 h7 h16 h5
  have h20 : p true 5 6 := Classical.byContradiction (fun t => c21 h h17 t)
  have h21 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h18)
  have h22 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h19)
  have h23 : ¬ p true 0 6 := fun t => c551 h t h6 _x29 h12 h5 h20
  have h24 : ¬ p true 2 6 := fun t => c349 h _x26 h6 _x29 h7 t h20
  have h25 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h23)
  have h26 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h24)
  have h27 : ¬ p false 4 5 := fun t => c638 h h25 h3 h9 t h4 h2
  have h28 : p false 1 3 := Classical.byContradiction (fun t => c5364 h _x14 t _x1 h27 h11 h9 h1 h25 h17 _x7 h14)
  exact c6893 h h22 _x7 _x14 h11 h28 h27 h4 h10 h26 h3 _x1 h21
theorem c9844 (_x42 : ¬ p true 5 6) (_x23 : ¬ p true 0 2) (_x37 : p true 3 4) (_x35 : ¬ p true 2 5) (_x33 : ¬ p true 2 3) (_x34 : ¬ p true 2 4) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h1 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h2 : p true 1 6 := Classical.byContradiction (fun t => c1592 h _x23 _x33 _x34 _x35 t _x39 h1 _x42)
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c1593 h _x23 _x33 _x34 _x35 t _x39 h1 _x42)
  exact c621 h h3 _x26 h0 _x37 _x29 h2
theorem c9845 (_x37 : p true 3 4) (_x25 : p true 0 4) (_x28 : p true 1 2) (_x30 : p true 1 4) (_x24 : p true 0 3) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h1 : ¬ p true 2 5 := fun t => c109 h _x25 _x24 _x29 _x28 t h0
  have h2 : ¬ p true 2 3 := fun t => c115 h _x26 _x24 t _x28 _x30 h0
  have h3 : ¬ p true 2 4 := fun t => c107 h _x26 _x24 _x29 _x28 t h0
  have h4 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h5 : ¬ p true 0 2 := fun t => c71 h _x26 t _x28 _x29 _x37 h0
  have h6 : p true 5 6 := Classical.byContradiction (fun t => c9844 h t h5 _x37 h1 h2 h3 _x39 _x26 _x29)
  have h7 : ¬ p true 0 6 := fun t => c551 h t _x24 _x29 _x30 h0 h6
  have h8 : ¬ p true 1 6 := fun t => c561 h _x25 _x24 _x29 t h6 h0
  exact c1596 h h5 h2 h3 h1 h7 h8 _x39 h4
theorem c9846 (_x7 : ¬ p false 1 2) (_x3 : ¬ p false 0 3) (_x1 : ¬ p false 0 1) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 1 4 := fun t => c9842 h t _x3 _x1 _x39 _x26 _x29
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c9 h h0 t)
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c9831 h t _x3 _x1 _x39 _x26 _x29)
  have h3 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c9809 h t _x39 _x26 _x29)
  have h5 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h6 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h7 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h8 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h7)
  have h9 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h10 : ¬ p true 2 4 := fun t => c107 h _x26 h3 _x29 h9 t h6
  have h11 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h10)
  have h12 : ¬ p false 0 5 := fun t => c642 h t h2 h11 h8 h5 h4
  have h13 : p false 2 5 := Classical.byContradiction (fun t => c9843 h t _x7 _x3 _x1 _x39 _x26 _x29)
  have h14 : ¬ p false 0 4 := fun t => c648 h t h2 h13 h4 h5 h8
  have h15 : p true 0 4 := Classical.byContradiction (fun t => c4 h h14 t)
  have h16 : ¬ p true 3 4 := fun t => c9845 h t h15 h9 h1 h3 _x39 _x26 _x29
  have h17 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h16)
  have h18 : ¬ p false 0 6 := fun t => c646 h t h2 h13 h4 h17 h8
  have h19 : p true 0 6 := Classical.byContradiction (fun t => c6 h h18 t)
  have h20 : ¬ p true 2 6 := fun t => c499 h h19 _x26 h6 h1 h9 t
  have h21 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h20)
  have h22 : p false 1 6 := Classical.byContradiction (fun t => c9528 h t h14 h12 _x3 h5 h21 h17 h11 h4 h18 _x7 h13 h8)
  have h23 : ¬ p false 1 3 := fun t => c810 h h22 t h4 h13 h11 h8
  have h24 : ¬ p false 1 5 := fun t => c852 h h22 t h13 h11 h17 h5
  exact c866 h _x3 h14 h12 h18 _x7 h23 h0 h24
theorem c9847 (_x4 : p false 0 4) (_x14 : ¬ p false 2 5) (_x3 : ¬ p false 0 3) (_x1 : ¬ p false 0 1) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h0)
  have h2 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c9831 h t _x3 _x1 _x39 _x26 _x29)
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c9809 h t _x39 _x26 _x29)
  have h5 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h6 : ¬ p false 1 4 := fun t => c9842 h t _x3 _x1 _x39 _x26 _x29
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c9 h h6 t)
  have h8 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h9 : ¬ p true 2 4 := fun t => c111 h _x26 h5 _x29 h7 t h8
  have h10 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h9)
  have h11 : ¬ p false 0 5 := fun t => c642 h t h3 h10 h1 h2 h4
  have h12 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h13 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h14 : ¬ p true 2 3 := fun t => c55 h h5 h12 h7 h13 h8 t
  have h15 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h14)
  have h16 : ¬ p true 0 2 := fun t => c105 h h5 t h8 h13 h7 _x29
  have h17 : p false 1 2 := Classical.byContradiction (fun t => c9846 h t _x3 _x1 _x39 _x26 _x29)
  have h18 : ¬ p false 5 6 := fun t => c628 h _x4 h3 h15 h4 t h1
  have h19 : p true 5 6 := Classical.byContradiction (fun t => c21 h h18 t)
  have h20 : ¬ p true 0 6 := fun t => c551 h t h5 _x29 h7 h13 h19
  have h21 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h20)
  have h22 : ¬ p false 4 5 := fun t => c638 h h21 h3 h10 t h4 h2
  have h23 : p false 1 6 := Classical.byContradiction (fun t => c8278 h t h6 _x14 h11 h18 h10 h21 _x1 h2 h22 _x4)
  have h24 : ¬ p false 3 4 := fun t => c198 h _x4 h3 h17 h23 h2 t
  have h25 : p true 3 4 := Classical.byContradiction (fun t => c16 h h24 t)
  have h26 : ¬ p true 1 2 := fun t => c33 h h5 h12 t h8 h13 h25
  have h27 : ¬ p true 1 6 := fun t => c565 h _x26 h5 h25 h7 t h19
  exact c1611 h h16 h26 h14 h9 h20 h27 _x39 h0
theorem c9848 (_x42 : p true 5 6) (_x28 : ¬ p true 1 2) (_x25 : p true 0 4) (_x34 : ¬ p true 2 4) (_x33 : ¬ p true 2 3) (_x23 : ¬ p true 0 2) (_x30 : p true 1 4) (_x24 : p true 0 3) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h1 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h2 : ¬ p true 0 6 := fun t => c551 h t _x24 _x29 _x30 h0 _x42
  have h3 : ¬ p true 1 6 := fun t => c561 h _x25 _x24 _x29 t _x42 h0
  exact c1611 h _x23 _x28 _x33 _x34 h2 h3 _x39 h1
theorem c9849 (_x21 : p false 5 6) (_x16 : p false 3 4) (_x4 : ¬ p false 0 4) (_x10 : ¬ p false 1 5) (_x5 : ¬ p false 0 5) (_x13 : p false 2 4) (_x7 : p false 1 2) (_x9 : ¬ p false 1 4) (_x2 : p false 0 2) (_x3 : ¬ p false 0 3) (_x17 : p false 3 5) (_x20 : p false 4 6) : False := by
  have h0 : ¬ p false 1 3 := fun t => c764 h t _x7 _x13 _x20 _x21 _x17
  have h1 : ¬ p false 0 6 := fun t => c634 h t _x2 _x13 _x16 _x17 _x21
  have h2 : ¬ p false 1 6 := fun t => c754 h t _x7 _x13 _x16 _x17 _x21
  exact c862 h _x3 _x4 _x5 h1 h0 _x9 _x10 h2
theorem c9850 (_x14 : ¬ p false 2 5) (_x3 : ¬ p false 0 3) (_x1 : ¬ p false 0 1) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c9846 h t _x3 _x1 _x39 _x26 _x29)
  have h1 : ¬ p false 1 4 := fun t => c9842 h t _x3 _x1 _x39 _x26 _x29
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c9 h h1 t)
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c9831 h t _x3 _x1 _x39 _x26 _x29)
  have h4 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h6 : p false 3 5 := Classical.byContradiction (fun t => c9809 h t _x39 _x26 _x29)
  have h7 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h8 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h9 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h10 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h9)
  have h11 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h12 : ¬ p true 0 2 := fun t => c105 h h4 t h11 h8 h2 _x29
  have h13 : ¬ p true 2 3 := fun t => c55 h h4 h5 h2 h8 h11 t
  have h14 : ¬ p true 2 4 := fun t => c111 h _x26 h4 _x29 h2 t h11
  have h15 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h14)
  have h16 : ¬ p false 0 5 := fun t => c642 h t h3 h15 h10 h7 h6
  have h17 : ¬ p false 1 5 := fun t => c762 h t h0 h15 h10 h7 h6
  have h18 : ¬ p false 0 4 := fun t => c9847 h t _x14 _x3 _x1 _x39 _x26 _x29
  have h19 : p true 0 4 := Classical.byContradiction (fun t => c4 h h18 t)
  have h20 : ¬ p true 1 2 := fun t => c109 h h19 h4 _x29 t h11 h8
  have h21 : ¬ p true 5 6 := fun t => c9848 h t h20 h19 h14 h13 h12 h2 h4 _x39 _x26 _x29
  have h22 : ¬ p true 3 4 := fun t => c9746 h h21 h13 h14 t h20 h12 _x39 _x26 _x29
  have h23 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h22)
  have h24 : ¬ p false 5 6 := fun t => c9849 h t h23 h18 h17 h16 h15 h0 h1 h3 _x3 h6 h10
  exact c21 h h24 h21
theorem c9851 (_x35 : p true 2 5) (_x4 : ¬ p false 0 4) (_x7 : p false 1 2) (_x9 : ¬ p false 1 4) (_x2 : p false 0 2) (_x3 : ¬ p false 0 3) (_x22 : p true 0 1) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h2 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c9809 h t _x39 _x26 _x29)
  have h4 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h5 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h6 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h6)
  have h8 : ¬ p true 0 2 := fun t => c105 h h2 t _x35 h5 h1 _x29
  have h9 : ¬ p true 2 3 := fun t => c55 h h2 _x22 h1 h5 _x35 t
  have h10 : ¬ p true 2 4 := fun t => c111 h _x26 h2 _x29 h1 t _x35
  have h11 : ¬ p true 1 2 := fun t => c109 h h0 h2 _x29 t _x35 h5
  have h12 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h10)
  have h13 : ¬ p true 5 6 := fun t => c9848 h t h11 h0 h10 h9 h8 h1 h2 _x39 _x26 _x29
  have h14 : ¬ p false 0 5 := fun t => c642 h t _x2 h12 h7 h4 h3
  have h15 : ¬ p false 1 5 := fun t => c762 h t _x7 h12 h7 h4 h3
  have h16 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h13)
  have h17 : ¬ p true 3 4 := fun t => c9746 h h13 h9 h10 t h11 h8 _x39 _x26 _x29
  have h18 : ¬ p false 3 4 := fun t => c9849 h h16 t _x4 h15 h14 h12 _x7 _x9 _x2 _x3 h3 h7
  exact c16 h h18 h17
theorem c9852 (_x37 : p true 3 4) (_x31 : p true 1 5) (_x23 : ¬ p true 0 2) (_x28 : ¬ p true 1 2) (_x34 : ¬ p true 2 4) (_x35 : ¬ p true 2 5) (_x25 : p true 0 4) (_x30 : p true 1 4) (_x24 : p true 0 3) (_x22 : p true 0 1) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h1 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h2 : p true 1 6 := Classical.byContradiction (fun t => c9548 h _x39 t _x37 _x23 _x35 _x34 _x28 _x25 _x31 h1 _x29)
  have h3 : ¬ p true 5 6 := fun t => c2764 h t _x37 _x23 _x28 _x35 _x30 _x34 _x22 h0 _x29 _x24 _x26
  have h4 : ¬ p true 0 6 := fun t => c621 h t _x26 h0 _x37 _x29 h2
  exact c2765 h h4 _x25 h1 h3 _x37 _x31 _x23 _x28 _x35 _x34 _x26
theorem c9853 (_x33 : p true 2 3) (_x14 : p false 2 5) (_x7 : p false 1 2) (_x9 : ¬ p false 1 4) (_x2 : p false 0 2) (_x3 : ¬ p false 0 3) (_x22 : p true 0 1) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 5 := Classical.byContradiction (fun t => c9809 h t _x39 _x26 _x29)
  have h1 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h2 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h2)
  have h4 : ¬ p false 0 4 := fun t => c648 h t _x2 _x14 h0 h1 h3
  have h5 : ¬ p true 2 5 := fun t => c9851 h t h4 _x7 _x9 _x2 _x3 _x22 _x39 _x26 _x29
  have h6 : p true 0 4 := Classical.byContradiction (fun t => c4 h h4 t)
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h8 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h9 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h10 : ¬ p true 2 4 := fun t => c35 h _x26 _x22 _x29 _x33 t h9
  have h11 : ¬ p true 1 2 := fun t => c115 h _x26 h8 _x33 t h7 h9
  have h12 : ¬ p true 0 2 := fun t => c83 h _x26 t _x33 _x29 h7 h9
  have h13 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h10)
  have h14 : ¬ p false 0 5 := fun t => c642 h t _x2 h13 h3 h1 h0
  have h15 : ¬ p false 1 5 := fun t => c762 h t _x7 h13 h3 h1 h0
  have h16 : p true 1 5 := Classical.byContradiction (fun t => c10 h h15 t)
  have h17 : ¬ p true 3 4 := fun t => c9852 h t h16 h12 h11 h10 h5 h6 h7 h8 _x22 _x39 _x26 _x29
  have h18 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h17)
  have h19 : ¬ p false 0 6 := fun t => c646 h t _x2 _x14 h0 h18 h3
  have h20 : ¬ p false 5 6 := fun t => c9849 h t h18 h4 h15 h14 h13 _x7 _x9 _x2 _x3 h0 h3
  have h21 : p true 0 6 := Classical.byContradiction (fun t => c6 h h19 t)
  have h22 : p true 5 6 := Classical.byContradiction (fun t => c21 h h20 t)
  exact c551 h h21 h8 _x29 h7 h9 h22
theorem c9854 (_x16 : p false 3 4) (_x10 : ¬ p false 1 5) (_x5 : ¬ p false 0 5) (_x13 : p false 2 4) (_x4 : ¬ p false 0 4) (_x14 : p false 2 5) (_x7 : p false 1 2) (_x9 : ¬ p false 1 4) (_x2 : p false 0 2) (_x3 : ¬ p false 0 3) (_x17 : p false 3 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h3 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h3)
  have h5 : ¬ p false 0 6 := fun t => c646 h t _x2 _x14 _x17 _x16 h4
  have h6 : ¬ p false 5 6 := fun t => c9849 h t _x16 _x4 _x10 _x5 _x13 _x7 _x9 _x2 _x3 _x17 h4
  have h7 : p true 0 6 := Classical.byContradiction (fun t => c6 h h5 t)
  have h8 : p true 5 6 := Classical.byContradiction (fun t => c21 h h6 t)
  exact c551 h h7 h1 _x29 h0 h2 h8
theorem c9855 (_x34 : ¬ p true 2 4) (_x37 : p true 3 4) (_x33 : ¬ p true 2 3) (_x35 : ¬ p true 2 5) (_x25 : p true 0 4) (_x30 : p true 1 4) (_x24 : p true 0 3) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 1 2 := fun t => c9845 h _x37 _x25 t _x30 _x24 _x39 _x26 _x29
  have h1 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c5598 h t _x39 _x26 _x33 h0 _x35 _x25 _x34 h1 _x37 _x29)
  exact c9827 h h2 h0 _x37 _x34 _x33 _x35 _x30 _x24 _x39 _x26 _x29
theorem c9856 (_x42 : ¬ p true 5 6) (_x23 : ¬ p true 0 2) (_x28 : ¬ p true 1 2) (_x37 : p true 3 4) (_x33 : ¬ p true 2 3) (_x35 : ¬ p true 2 5) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h1 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c1603 h _x23 _x28 _x33 _x35 t _x39 h1 _x42)
  have h3 : p true 1 6 := Classical.byContradiction (fun t => c1602 h _x23 _x28 _x33 _x35 t _x39 h1 _x42)
  exact c621 h h2 _x26 h0 _x37 _x29 h3
theorem c9857 (_x13 : p false 2 4) (_x33 : ¬ p true 2 3) (_x35 : ¬ p true 2 5) (_x14 : p false 2 5) (_x7 : p false 1 2) (_x9 : ¬ p false 1 4) (_x2 : p false 0 2) (_x3 : ¬ p false 0 3) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 5 := Classical.byContradiction (fun t => c9809 h t _x39 _x26 _x29)
  have h1 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h2 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h2)
  have h4 : ¬ p false 0 4 := fun t => c648 h t _x2 _x14 h0 h1 h3
  have h5 : p true 0 4 := Classical.byContradiction (fun t => c4 h h4 t)
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h7 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h8 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h9 : ¬ p false 0 5 := fun t => c642 h t _x2 _x13 h3 h1 h0
  have h10 : ¬ p false 1 5 := fun t => c762 h t _x7 _x13 h3 h1 h0
  have h11 : p true 1 5 := Classical.byContradiction (fun t => c10 h h10 t)
  have h12 : ¬ p false 3 4 := fun t => c9854 h t h10 h9 _x13 h4 _x14 _x7 _x9 _x2 _x3 h0 _x26 _x29
  have h13 : p true 3 4 := Classical.byContradiction (fun t => c16 h h12 t)
  have h14 : ¬ p true 1 2 := fun t => c9845 h h13 h5 t h6 h7 _x39 _x26 _x29
  have h15 : p true 2 4 := Classical.byContradiction (fun t => c9855 h t h13 _x33 _x35 h5 h6 h7 _x39 _x26 _x29)
  have h16 : ¬ p true 0 2 := fun t => c97 h h7 t h15 h8 h11 _x29
  have h17 : p true 5 6 := Classical.byContradiction (fun t => c9856 h t h16 h14 h13 _x33 _x35 _x39 _x26 _x29)
  have h18 : ¬ p true 0 6 := fun t => c551 h t h7 _x29 h6 h8 h17
  have h19 : ¬ p true 1 6 := fun t => c561 h h5 h7 _x29 t h17 h8
  exact c1606 h h16 h14 _x33 _x35 h18 h19 _x39 h2
theorem c9858 (_x16 : p false 3 4) (_x12 : p false 2 3) (_x4 : ¬ p false 0 4) (_x14 : p false 2 5) (_x7 : p false 1 2) (_x9 : ¬ p false 1 4) (_x2 : p false 0 2) (_x3 : ¬ p false 0 3) (_x17 : p false 3 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h3 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h3)
  have h5 : ¬ p false 0 6 := fun t => c646 h t _x2 _x14 _x17 _x16 h4
  have h6 : ¬ p false 1 6 := fun t => c766 h t _x7 _x14 _x17 _x16 h4
  have h7 : p true 0 6 := Classical.byContradiction (fun t => c6 h h5 t)
  have h8 : ¬ p true 5 6 := fun t => c551 h h7 h1 _x29 h0 h2 t
  have h9 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h8)
  have h10 : ¬ p false 0 5 := fun t => c624 h t _x2 _x12 _x16 h4 h9
  have h11 : ¬ p false 1 3 := fun t => c776 h t _x7 _x14 h9 h4 _x16
  have h12 : ¬ p false 1 5 := fun t => c744 h t _x7 _x12 _x16 h4 h9
  exact c862 h _x3 _x4 h10 h5 h11 _x9 h12 h6
theorem c9859 (_x42 : ¬ p true 5 6) (_x37 : p true 3 4) (_x13 : ¬ p false 2 4) (_x33 : ¬ p true 2 3) (_x35 : ¬ p true 2 5) (_x14 : p false 2 5) (_x7 : p false 1 2) (_x2 : p false 0 2) (_x24 : p true 0 3) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h2 : ¬ p true 1 2 := fun t => c107 h _x26 _x24 _x29 t h1 h0
  have h3 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c9809 h t _x39 _x26 _x29)
  have h5 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h6 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h7 : p true 0 2 := Classical.byContradiction (fun t => c9856 h _x42 t h2 _x37 _x33 _x35 _x39 _x26 _x29)
  have h8 : ¬ p true 1 5 := fun t => c97 h _x24 h7 h1 h0 t _x29
  have h9 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h8)
  have h10 : ¬ p false 0 6 := fun t => c314 h t _x2 _x7 h9 h4 h5
  have h11 : ¬ p false 1 6 := fun t => c8818 h _x14 h5 h9 _x13 t h4 _x7 h6 h3
  have h12 : p true 0 6 := Classical.byContradiction (fun t => c6 h h10 t)
  have h13 : p true 1 6 := Classical.byContradiction (fun t => c11 h h11 t)
  exact c621 h h12 _x26 h0 _x37 _x29 h13
theorem c9860 (_x3 : ¬ p false 0 3) (_x1 : ¬ p false 0 1) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c9809 h t _x39 _x26 _x29)
  have h2 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h4 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h4)
  have h6 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h7 : p false 0 2 := Classical.byContradiction (fun t => c9831 h t _x3 _x1 _x39 _x26 _x29)
  have h8 : ¬ p false 1 4 := fun t => c9842 h t _x3 _x1 _x39 _x26 _x29
  have h9 : p true 1 4 := Classical.byContradiction (fun t => c9 h h8 t)
  have h10 : p false 1 2 := Classical.byContradiction (fun t => c9846 h t _x3 _x1 _x39 _x26 _x29)
  have h11 : p false 2 5 := Classical.byContradiction (fun t => c9850 h t _x3 _x1 _x39 _x26 _x29)
  have h12 : ¬ p false 0 4 := fun t => c648 h t h7 h11 h1 h2 h5
  have h13 : p true 0 4 := Classical.byContradiction (fun t => c4 h h12 t)
  have h14 : ¬ p true 2 5 := fun t => c9851 h t h12 h10 h8 h7 _x3 h0 _x39 _x26 _x29
  have h15 : ¬ p true 2 3 := fun t => c9853 h t h11 h10 h8 h7 _x3 h0 _x39 _x26 _x29
  have h16 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h15)
  have h17 : ¬ p false 2 4 := fun t => c9857 h t h15 h14 h11 h10 h8 h7 _x3 _x39 _x26 _x29
  have h18 : p true 2 4 := Classical.byContradiction (fun t => c13 h h17 t)
  have h19 : ¬ p true 1 2 := fun t => c107 h _x26 h6 _x29 t h18 h3
  have h20 : ¬ p false 3 4 := fun t => c9858 h t h16 h12 h11 h10 h8 h7 _x3 h1 _x26 _x29
  have h21 : p true 3 4 := Classical.byContradiction (fun t => c16 h h20 t)
  have h22 : p true 5 6 := Classical.byContradiction (fun t => c9859 h t h21 h17 h15 h14 h11 h10 h7 h6 _x39 _x26 _x29)
  have h23 : ¬ p true 0 6 := fun t => c551 h t h6 _x29 h9 h3 h22
  have h24 : ¬ p true 1 6 := fun t => c561 h h13 h6 _x29 t h22 h3
  have h25 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h23)
  have h26 : p true 0 2 := Classical.byContradiction (fun t => c1606 h t h19 h15 h14 h23 h24 _x39 h4)
  have h27 : ¬ p false 1 5 := fun t => c314 h h25 h7 h10 t h1 h2
  have h28 : ¬ p true 1 5 := fun t => c97 h h6 h26 h18 h3 t _x29
  exact c10 h h27 h28
theorem c9861 (_x36 : p true 2 6) (_x24 : p true 0 3) (_x4 : p false 0 4) (_x35 : p true 2 5) (_x28 : p true 1 2) (_x9 : p false 1 4) (_x3 : p false 0 3) (_x17 : p false 3 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 1 6 := fun t => c353 h _x26 _x24 _x29 t _x36 _x35
  have h1 : ¬ p true 5 6 := fun t => c349 h _x26 _x24 _x29 _x28 _x36 t
  have h2 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h0)
  have h3 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h1)
  exact c576 h _x4 _x3 _x17 h3 h2 _x9
theorem c9862 (_x24 : p true 0 3) (_x4 : p false 0 4) (_x35 : p true 2 5) (_x28 : p true 1 2) (_x23 : p true 0 2) (_x9 : p false 1 4) (_x3 : p false 0 3) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h1 : ¬ p true 3 4 := fun t => c71 h _x26 _x23 _x28 _x29 t h0
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c9809 h t _x39 _x26 _x29)
  have h3 : ¬ p true 2 4 := fun t => c107 h _x26 _x24 _x29 _x28 t h0
  have h4 : ¬ p true 1 4 := fun t => c105 h _x24 _x23 _x35 h0 t _x29
  have h5 : ¬ p true 0 4 := fun t => c109 h t _x24 _x29 _x28 _x35 h0
  have h6 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h3)
  have h7 : ¬ p true 2 6 := fun t => c9861 h t _x24 _x4 _x35 _x28 _x9 _x3 h2 _x26 _x29
  have h8 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h7)
  have h9 : p true 1 6 := Classical.byContradiction (fun t => c9676 h h7 _x24 t h3 h5 h1 _x28 _x35 h4 _x39 _x29)
  have h10 : ¬ p false 5 6 := fun t => c696 h _x4 _x3 h2 t h8 h6
  have h11 : ¬ p true 5 6 := fun t => c337 h _x24 _x23 _x35 t h9 _x29
  exact c21 h h10 h11
theorem c9863 (_x33 : p true 2 3) (_x10 : ¬ p false 1 5) (_x21 : p false 5 6) (_x4 : p false 0 4) (_x14 : ¬ p false 2 5) (_x2 : ¬ p false 0 2) (_x9 : p false 1 4) (_x3 : p false 0 3) (_x1 : ¬ p false 0 1) (_x17 : p false 3 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 1 6 := fun t => c576 h _x4 _x3 _x17 _x21 t _x9
  have h1 : p true 1 6 := Classical.byContradiction (fun t => c11 h h0 t)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h4 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h5 : ¬ p true 2 4 := fun t => c35 h _x26 h3 _x29 _x33 t h4
  have h6 : ¬ p true 0 6 := fun t => c377 h t _x26 h2 _x33 _x29 h1
  have h7 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h5)
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h6)
  have h9 : ¬ p false 2 6 := fun t => c696 h _x4 _x3 _x17 _x21 t h7
  have h10 : ¬ p false 2 3 := fun t => c706 h h8 _x4 h7 t _x17 _x21
  have h11 : ¬ p false 1 3 := fun t => c586 h h8 _x4 _x9 t _x17 _x21
  exact c1174 h _x1 h11 _x10 h0 _x2 h10 _x14 h9
theorem c9864 (_x36 : p true 2 6) (_x33 : ¬ p true 2 3) (_x31 : p true 1 5) (_x32 : p true 1 6) (_x24 : ¬ p true 0 3) (_x38 : ¬ p true 3 5) (_x23 : p true 0 2) (_x22 : p true 0 1) (_x39 : ¬ p true 3 6) (_x40 : p true 4 5) (_x41 : ¬ p true 4 6) (_x26 : p true 0 5) : False := by
  have h0 : ¬ p true 1 4 := fun t => c459 h _x26 _x23 _x36 _x32 t _x40
  have h1 : ¬ p true 0 4 := fun t => c461 h t _x23 _x36 _x32 _x31 _x40
  have h2 : ¬ p true 2 4 := fun t => c419 h _x26 _x22 _x32 _x36 t _x40
  exact c1645 h _x24 _x33 _x38 _x39 h1 h0 h2 _x41
theorem c9865 (_x42 : ¬ p true 5 6) (_x4 : p false 0 4) (_x14 : ¬ p false 2 5) (_x28 : p true 1 2) (_x2 : ¬ p false 0 2) (_x9 : p false 1 4) (_x1 : ¬ p false 0 1) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 3 := Classical.byContradiction (fun t => c9860 h t _x1 _x39 _x26 _x29)
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : ¬ p true 0 3 := fun t => c9862 h t _x4 h2 _x28 h1 _x9 h0 _x39 _x26 _x29
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h5 : ¬ p true 3 5 := fun t => c9684 h h4 h2 h1 t _x39 _x26 _x29
  have h6 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h7 : ¬ p true 3 4 := fun t => c71 h _x26 h1 _x28 _x29 t h6
  have h8 : p false 3 5 := Classical.byContradiction (fun t => c9809 h t _x39 _x26 _x29)
  have h9 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h10 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h11 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h12 : ¬ p false 1 6 := fun t => c576 h _x4 h0 h8 h11 t _x9
  have h13 : ¬ p false 1 5 := fun t => c584 h _x4 h0 h9 h11 t _x9
  have h14 : p true 1 6 := Classical.byContradiction (fun t => c11 h h12 t)
  have h15 : p true 1 5 := Classical.byContradiction (fun t => c10 h h13 t)
  have h16 : ¬ p true 2 3 := fun t => c9863 h t h13 h11 _x4 _x14 _x2 _x9 h0 _x1 h8 _x26 _x29
  have h17 : ¬ p true 2 6 := fun t => c9864 h t h16 h15 h14 h3 h5 h1 h4 _x39 h6 h10 _x26
  have h18 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h17)
  have h19 : p true 0 6 := Classical.byContradiction (fun t => c1743 h h3 h16 h7 h5 t h17 h10 _x42)
  have h20 : ¬ p false 2 4 := fun t => c696 h _x4 h0 h8 h11 h18 t
  have h21 : ¬ p true 2 4 := fun t => c501 h h19 _x26 h6 t _x28 h14
  exact c13 h h20 h21
theorem c9866 (_x33 : p true 2 3) (_x42 : p true 5 6) (_x35 : p true 2 5) (_x37 : ¬ p true 3 4) (_x23 : p true 0 2) (_x22 : p true 0 1) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h1 : ¬ p true 2 4 := fun t => c35 h _x26 _x22 _x29 _x33 t h0
  have h2 : ¬ p true 0 4 := fun t => c37 h t _x22 _x29 _x33 _x35 h0
  have h3 : ¬ p true 1 4 := fun t => c83 h _x26 _x23 _x33 _x29 t h0
  have h4 : ¬ p true 2 6 := fun t => c277 h _x26 _x22 _x29 _x33 t _x42
  have h5 : ¬ p true 1 6 := fun t => c325 h _x26 _x23 _x33 _x29 t _x42
  exact c9683 h h4 h5 _x37 h2 h1 _x22 _x35 _x33 h3 _x39 _x29
theorem c9867 (_x21 : p false 5 6) (_x13 : p false 2 4) (_x33 : ¬ p true 2 3) (_x24 : ¬ p true 0 3) (_x4 : p false 0 4) (_x38 : ¬ p true 3 5) (_x23 : p true 0 2) (_x9 : p false 1 4) (_x3 : p false 0 3) (_x22 : p true 0 1) (_x17 : p false 3 5) (_x39 : ¬ p true 3 6) (_x40 : p true 4 5) (_x41 : ¬ p true 4 6) (_x26 : p true 0 5) : False := by
  have h0 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h1 : ¬ p false 1 6 := fun t => c576 h _x4 _x3 _x17 _x21 t _x9
  have h2 : ¬ p false 1 5 := fun t => c584 h _x4 _x3 h0 _x21 t _x9
  have h3 : ¬ p false 2 6 := fun t => c696 h _x4 _x3 _x17 _x21 t _x13
  have h4 : p true 1 6 := Classical.byContradiction (fun t => c11 h h1 t)
  have h5 : p true 1 5 := Classical.byContradiction (fun t => c10 h h2 t)
  have h6 : p true 2 6 := Classical.byContradiction (fun t => c15 h h3 t)
  exact c9864 h h6 _x33 h5 h4 _x24 _x38 _x23 _x22 _x39 _x40 _x41 _x26
theorem c9868 (_x32 : p true 1 6) (_x34 : ¬ p true 2 4) (_x4 : p false 0 4) (_x14 : ¬ p false 2 5) (_x7 : ¬ p false 1 2) (_x2 : ¬ p false 0 2) (_x9 : p false 1 4) (_x1 : ¬ p false 0 1) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c9809 h t _x39 _x26 _x29)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h4 : p false 0 3 := Classical.byContradiction (fun t => c9860 h t _x1 _x39 _x26 _x29)
  have h5 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h6 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h7 : ¬ p true 3 5 := fun t => c9684 h h3 h6 h5 t _x39 _x26 _x29
  have h8 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h9 : ¬ p true 0 3 := fun t => c9862 h t _x4 h6 h8 h5 _x9 h4 _x39 _x26 _x29
  have h10 : ¬ p true 3 4 := fun t => c71 h _x26 h5 h8 _x29 t h1
  have h11 : p true 5 6 := Classical.byContradiction (fun t => c9865 h t _x4 _x14 h8 _x2 _x9 _x1 _x39 _x26 _x29)
  have h12 : ¬ p true 2 3 := fun t => c9866 h t h11 h6 h10 h5 h3 _x39 _x26 _x29
  have h13 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h14 : ¬ p false 5 6 := fun t => c9867 h t h13 h12 h9 _x4 h7 h5 _x9 h4 h3 h2 _x39 h1 h0 _x26
  have h15 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h12)
  have h16 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h17 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h0)
  have h18 : ¬ p true 0 4 := fun t => c441 h t h5 h8 _x32 h11 h1
  have h19 : p true 1 4 := Classical.byContradiction (fun t => c1645 h h9 h12 h7 _x39 h18 t _x34 h0)
  have h20 : ¬ p true 0 6 := fun t => c455 h t h5 h6 h1 h19 _x32
  have h21 : ¬ p true 2 6 := fun t => c459 h _x26 h5 t _x32 h19 h1
  have h22 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h20)
  have h23 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h21)
  have h24 : ¬ p false 1 5 := fun t => c590 h h22 _x4 _x9 t h2 h16
  have h25 : ¬ p false 1 6 := fun t => c238 h h22 h4 h15 h13 _x9 t
  have h26 : ¬ p false 4 5 := fun t => c9252 h _x4 h4 _x2 h23 _x32 h2 h24 h22 _x14 _x1 t _x26 _x29
  have h27 : ¬ p false 1 3 := fun t => c230 h h22 h4 t _x9 h13 h23
  exact c5359 h _x14 h27 h26 _x1 h25 _x4 h23 h17 h14 _x7 h15
theorem c9869 (_x34 : ¬ p true 2 4) (_x4 : p false 0 4) (_x14 : ¬ p false 2 5) (_x7 : ¬ p false 1 2) (_x2 : ¬ p false 0 2) (_x9 : p false 1 4) (_x1 : ¬ p false 0 1) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : ¬ p true 3 4 := fun t => c71 h _x26 h1 h3 _x29 t h2
  have h5 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h6 : p true 5 6 := Classical.byContradiction (fun t => c9865 h t _x4 _x14 h3 _x2 _x9 _x1 _x39 _x26 _x29)
  have h7 : ¬ p true 2 3 := fun t => c9866 h t h6 h5 h4 h1 h0 _x39 _x26 _x29
  have h8 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h7)
  have h9 : p false 0 3 := Classical.byContradiction (fun t => c9860 h t _x1 _x39 _x26 _x29)
  have h10 : ¬ p true 0 3 := fun t => c9862 h t _x4 h5 h3 h1 _x9 h9 _x39 _x26 _x29
  have h11 : ¬ p true 3 5 := fun t => c9684 h h0 h5 h1 t _x39 _x26 _x29
  have h12 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h13 : ¬ p true 1 6 := fun t => c9868 h t _x34 _x4 _x14 _x7 _x2 _x9 _x1 _x39 _x26 _x29
  have h14 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h13)
  have h15 : ¬ p false 2 6 := fun t => c240 h _x4 h9 h8 t h14 _x9
  have h16 : p true 2 6 := Classical.byContradiction (fun t => c15 h h15 t)
  have h17 : ¬ p true 0 4 := fun t => c393 h t h0 h3 h16 h6 h2
  have h18 : ¬ p true 1 4 := fun t => c401 h h1 h0 t h2 h6 h16
  exact c1645 h h10 h7 h11 _x39 h17 h18 _x34 h12
theorem c9870 (_x4 : p false 0 4) (_x14 : ¬ p false 2 5) (_x7 : ¬ p false 1 2) (_x2 : ¬ p false 0 2) (_x9 : p false 1 4) (_x1 : ¬ p false 0 1) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : ¬ p true 3 4 := fun t => c71 h _x26 h1 h3 _x29 t h2
  have h5 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h4)
  have h6 : p false 0 3 := Classical.byContradiction (fun t => c9860 h t _x1 _x39 _x26 _x29)
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h8 : p false 3 5 := Classical.byContradiction (fun t => c9809 h t _x39 _x26 _x29)
  have h9 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h10 : p true 5 6 := Classical.byContradiction (fun t => c9865 h t _x4 _x14 h3 _x2 _x9 _x1 _x39 _x26 _x29)
  have h11 : ¬ p true 2 3 := fun t => c9866 h t h10 h0 h4 h1 h7 _x39 _x26 _x29
  have h12 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h11)
  have h13 : p true 2 4 := Classical.byContradiction (fun t => c9869 h t _x4 _x14 _x7 _x2 _x9 _x1 _x39 _x26 _x29)
  have h14 : ¬ p true 0 6 := fun t => c383 h t h7 h3 h13 h2 h10
  have h15 : ¬ p true 1 6 := fun t => c429 h h1 h7 t h10 h2 h13
  have h16 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h14)
  have h17 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h15)
  have h18 : ¬ p false 1 5 := fun t => c590 h h16 _x4 _x9 t h8 h9
  have h19 : ¬ p false 4 5 := fun t => c574 h h16 h6 h8 t _x9 h17
  have h20 : ¬ p false 0 5 := fun t => c616 h h16 t h8 h5 _x9 h17
  have h21 : ¬ p false 5 6 := fun t => c576 h _x4 h6 h8 t h17 _x9
  have h22 : ¬ p false 2 6 := fun t => c240 h _x4 h6 h12 t h17 _x9
  have h23 : ¬ p false 2 4 := fun t => c238 h h16 h6 h12 t _x9 h17
  exact c1524 h _x2 _x7 h23 h22 h20 h18 h19 h21
theorem c9871 (_x13 : p false 2 4) (_x42 : ¬ p true 5 6) (_x33 : ¬ p true 2 3) (_x24 : ¬ p true 0 3) (_x25 : p true 0 4) (_x38 : ¬ p true 3 5) (_x35 : p true 2 5) (_x37 : ¬ p true 3 4) (_x28 : p true 1 2) (_x23 : p true 0 2) (_x9 : p false 1 4) (_x22 : p true 0 1) (_x17 : p false 3 5) (_x39 : ¬ p true 3 6) (_x40 : p true 4 5) (_x41 : ¬ p true 4 6) (_x26 : p true 0 5) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h1 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h2 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h3 : ¬ p false 1 5 := fun t => c828 h t _x9 _x13 h1 h2 h0
  have h4 : ¬ p false 1 6 := fun t => c826 h t _x9 _x13 h1 _x17 h0
  have h5 : p true 1 5 := Classical.byContradiction (fun t => c10 h h3 t)
  have h6 : p true 1 6 := Classical.byContradiction (fun t => c11 h h4 t)
  have h7 : ¬ p true 2 6 := fun t => c9864 h t _x33 h5 h6 _x24 _x38 _x23 _x22 _x39 _x40 _x41 _x26
  have h8 : ¬ p true 0 6 := fun t => c485 h t _x25 _x40 _x35 _x28 h6
  exact c1743 h _x24 _x33 _x37 _x38 h8 h7 _x41 _x42
theorem c9872 (_x32 : p true 1 6) (_x34 : p true 2 4) (_x42 : ¬ p true 5 6) (_x33 : ¬ p true 2 3) (_x24 : ¬ p true 0 3) (_x25 : p true 0 4) (_x38 : ¬ p true 3 5) (_x35 : p true 2 5) (_x37 : ¬ p true 3 4) (_x28 : p true 1 2) (_x22 : p true 0 1) (_x40 : p true 4 5) (_x41 : ¬ p true 4 6) (_x26 : p true 0 5) : False := by
  have h0 : ¬ p true 2 6 := fun t => c419 h _x26 _x22 _x32 t _x34 _x40
  have h1 : ¬ p true 0 6 := fun t => c485 h t _x25 _x40 _x35 _x28 _x32
  exact c1743 h _x24 _x33 _x37 _x38 h1 h0 _x41 _x42
theorem c9873 (_x42 : ¬ p true 5 6) (_x33 : ¬ p true 2 3) (_x24 : ¬ p true 0 3) (_x4 : ¬ p false 0 4) (_x38 : ¬ p true 3 5) (_x14 : ¬ p false 2 5) (_x37 : ¬ p true 3 4) (_x7 : ¬ p false 1 2) (_x23 : p true 0 2) (_x9 : p false 1 4) (_x3 : p false 0 3) (_x1 : ¬ p false 0 1) (_x17 : p false 3 5) (_x39 : ¬ p true 3 6) (_x40 : p true 4 5) (_x41 : ¬ p true 4 6) (_x26 : p true 0 5) : False := by
  have h0 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h7 : ¬ p false 2 4 := fun t => c9871 h t _x42 _x33 _x24 h1 _x38 h2 _x37 h4 _x23 _x9 h5 _x17 _x39 _x40 _x41 _x26
  have h8 : p true 2 4 := Classical.byContradiction (fun t => c13 h h7 t)
  have h9 : ¬ p true 1 6 := fun t => c9872 h t h8 _x42 _x33 _x24 h1 _x38 h2 _x37 h4 h5 _x40 _x41 _x26
  have h10 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h9)
  have h11 : p true 2 6 := Classical.byContradiction (fun t => c1742 h _x24 _x33 _x37 _x38 h9 t _x41 _x42)
  have h12 : p true 0 6 := Classical.byContradiction (fun t => c1744 h _x24 _x33 _x37 _x38 t h9 _x41 _x42)
  have h13 : ¬ p true 1 5 := fun t => c411 h h12 h5 t _x40 h8 h11
  have h14 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h13)
  have h15 : ¬ p false 0 6 := fun t => c570 h t _x3 _x17 h14 _x9 h6
  have h16 : ¬ p false 2 6 := fun t => c846 h h14 _x9 h6 t h0 _x17
  exact c9126 h _x7 _x4 h7 h3 h15 _x1 _x14 h16 h10 h14 h6
theorem c9874 (_x14 : ¬ p false 2 5) (_x7 : ¬ p false 1 2) (_x2 : ¬ p false 0 2) (_x9 : p false 1 4) (_x1 : ¬ p false 0 1) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : ¬ p true 3 4 := fun t => c71 h _x26 h0 h2 _x29 t h1
  have h4 : p false 0 3 := Classical.byContradiction (fun t => c9860 h t _x1 _x39 _x26 _x29)
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h6 : p false 3 5 := Classical.byContradiction (fun t => c9809 h t _x39 _x26 _x29)
  have h7 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h8 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h7)
  have h9 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h10 : ¬ p true 3 5 := fun t => c9684 h h5 h9 h0 t _x39 _x26 _x29
  have h11 : ¬ p false 0 4 := fun t => c9870 h t _x14 _x7 _x2 _x9 _x1 _x39 _x26 _x29
  have h12 : p true 0 4 := Classical.byContradiction (fun t => c4 h h11 t)
  have h13 : ¬ p true 0 3 := fun t => c109 h h12 t _x29 h2 h9 h1
  have h14 : ¬ p true 2 3 := fun t => c37 h h12 h5 _x29 t h9 h1
  have h15 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h14)
  have h16 : p true 5 6 := Classical.byContradiction (fun t => c9873 h t h14 h13 h11 h10 _x14 h3 _x7 h0 _x9 h4 _x1 h6 _x39 h1 h7 _x26)
  have h17 : ¬ p true 2 6 := fun t => c393 h h12 h5 h2 t h16 h1
  have h18 : ¬ p true 1 6 := fun t => c441 h h12 h0 h2 t h16 h1
  have h19 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h17)
  have h20 : p true 0 6 := Classical.byContradiction (fun t => c1746 h h13 h14 h3 h10 t h18 h17 h7)
  have h21 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h18)
  have h22 : ¬ p false 1 5 := fun t => c846 h t _x9 h8 h19 h15 h6
  have h23 : ¬ p false 4 5 := fun t => c844 h h21 _x9 t h6 h15 h19
  have h24 : ¬ p true 2 4 := fun t => c383 h h20 h5 h2 t h1 h16
  have h25 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h24)
  have h26 : ¬ p false 5 6 := fun t => c826 h h21 _x9 h25 h15 h6 t
  have h27 : ¬ p false 0 6 := fun t => c238 h t h4 h15 h25 _x9 h21
  exact c1074 h _x1 _x2 h11 h27 h22 _x14 h23 h26
theorem c9875 (_x33 : p true 2 3) (_x36 : p true 2 6) (_x4 : p false 0 4) (_x14 : p false 2 5) (_x3 : p false 0 3) (_x22 : p true 0 1) (_x18 : p false 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h1 : ¬ p true 2 4 := fun t => c35 h _x26 _x22 _x29 _x33 t h0
  have h2 : ¬ p true 5 6 := fun t => c277 h _x26 _x22 _x29 _x33 _x36 t
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h1)
  have h4 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h2)
  exact c704 h _x4 _x3 _x18 h4 _x14 h3
theorem c9876 (_x4 : p false 0 4) (_x7 : ¬ p false 1 2) (_x2 : ¬ p false 0 2) (_x9 : p false 1 4) (_x1 : ¬ p false 0 1) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : p false 0 3 := Classical.byContradiction (fun t => c9860 h t _x1 _x39 _x26 _x29)
  have h4 : p false 2 5 := Classical.byContradiction (fun t => c9874 h t _x7 _x2 _x9 _x1 _x39 _x26 _x29)
  have h5 : ¬ p true 3 5 := fun t => c9723 h h2 h0 h3 h4 h1 t _x39 _x26 _x29
  have h6 : p false 3 5 := Classical.byContradiction (fun t => c9809 h t _x39 _x26 _x29)
  have h7 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h8 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h9 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h10 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h9)
  have h11 : ¬ p false 2 6 := fun t => c692 h _x4 h3 h6 h4 t h10
  have h12 : p true 2 6 := Classical.byContradiction (fun t => c15 h h11 t)
  have h13 : ¬ p true 2 3 := fun t => c9875 h t h12 _x4 h4 h3 h2 h7 _x26 _x29
  have h14 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h13)
  have h15 : ¬ p false 1 5 := fun t => c120 h _x4 h3 h14 h4 t _x9
  have h16 : ¬ p false 5 6 := fun t => c676 h _x4 h3 h14 h4 t h10
  have h17 : ¬ p false 0 5 := fun t => c728 h t _x4 h10 h7 h14 h4
  have h18 : p true 1 5 := Classical.byContradiction (fun t => c10 h h15 t)
  have h19 : p true 5 6 := Classical.byContradiction (fun t => c21 h h16 t)
  have h20 : ¬ p true 0 3 := fun t => c349 h _x26 t _x29 h0 h12 h19
  have h21 : ¬ p true 1 6 := fun t => c9864 h h12 h13 h18 t h20 h5 h1 h2 _x39 h8 h9 _x26
  have h22 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h21)
  have h23 : ¬ p false 2 4 := fun t => c830 h h22 _x9 t h4 h6 h7
  have h24 : ¬ p false 4 5 := fun t => c842 h h22 _x9 t h4 h14 h7
  exact c1524 h _x2 _x7 h23 h11 h17 h15 h24 h16
theorem c9877 (_x33 : p true 2 3) (_x25 : p true 0 4) (_x38 : ¬ p true 3 5) (_x14 : p false 2 5) (_x28 : p true 1 2) (_x23 : p true 0 2) (_x9 : p false 1 4) (_x22 : p true 0 1) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h1 : ¬ p true 3 4 := fun t => c71 h _x26 _x23 _x28 _x29 t h0
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c9809 h t _x39 _x26 _x29)
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h4 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h5 : ¬ p true 2 4 := fun t => c35 h _x26 _x22 _x29 _x33 t h0
  have h6 : ¬ p true 1 4 := fun t => c83 h _x26 _x23 _x33 _x29 t h0
  have h7 : ¬ p true 2 5 := fun t => c37 h _x25 _x22 _x29 _x33 t h0
  have h8 : ¬ p true 1 5 := fun t => c85 h _x25 _x23 _x33 _x29 t h0
  have h9 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h5)
  have h10 : p true 5 6 := Classical.byContradiction (fun t => c1787 h h6 h5 h1 h4 h8 h7 _x38 t)
  have h11 : ¬ p false 1 6 := fun t => c830 h t _x9 h9 _x14 h2 h3
  have h12 : ¬ p true 1 6 := fun t => c441 h _x25 _x23 _x28 t h10 h0
  exact c11 h h11 h12
theorem c9878 (_x42 : ¬ p true 5 6) (_x10 : ¬ p false 1 5) (_x33 : ¬ p true 2 3) (_x4 : ¬ p false 0 4) (_x38 : ¬ p true 3 5) (_x14 : p false 2 5) (_x16 : p false 3 4) (_x7 : ¬ p false 1 2) (_x2 : ¬ p false 0 2) (_x9 : p false 1 4) (_x3 : p false 0 3) (_x40 : p true 4 5) (_x41 : ¬ p true 4 6) (_x26 : p true 0 5) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h1 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h6 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h7 : ¬ p false 1 6 := fun t => c834 h t _x9 _x16 h1 _x14 h6
  have h8 : ¬ p false 1 3 := fun t => c796 h _x9 t h1 _x14 h6 h5
  have h9 : p true 1 6 := Classical.byContradiction (fun t => c11 h h7 t)
  have h10 : ¬ p true 2 6 := fun t => c461 h h2 h4 t h9 h0 _x40
  have h11 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h10)
  have h12 : ¬ p false 0 5 := fun t => c688 h t _x3 _x16 h5 h11 _x14
  have h13 : p false 0 6 := Classical.byContradiction (fun t => c869 h _x2 _x4 h12 t _x7 h8 _x10 h7)
  have h14 : ¬ p false 2 4 := fun t => c682 h h13 _x3 _x16 t _x14 h6
  have h15 : p true 2 4 := Classical.byContradiction (fun t => c13 h h14 t)
  have h16 : ¬ p true 0 6 := fun t => c447 h t h4 h15 _x40 h0 h9
  exact c5048 h _x33 _x38 _x41 h16 _x42 _x26 h4 h15 _x40 h0 h3 h10
theorem c9879 (_x7 : ¬ p false 1 2) (_x2 : ¬ p false 0 2) (_x9 : p false 1 4) (_x1 : ¬ p false 0 1) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h1 : p false 0 3 := Classical.byContradiction (fun t => c9860 h t _x1 _x39 _x26 _x29)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c9809 h t _x39 _x26 _x29)
  have h4 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h5 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h6 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h6)
  have h8 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h9 : ¬ p true 3 4 := fun t => c71 h _x26 h0 h8 _x29 t h5
  have h10 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h9)
  have h11 : p false 2 5 := Classical.byContradiction (fun t => c9874 h t _x7 _x2 _x9 _x1 _x39 _x26 _x29)
  have h12 : ¬ p true 3 5 := fun t => c9723 h h2 h8 h1 h11 h0 t _x39 _x26 _x29
  have h13 : ¬ p false 0 4 := fun t => c9876 h t _x7 _x2 _x9 _x1 _x39 _x26 _x29
  have h14 : p true 0 4 := Classical.byContradiction (fun t => c4 h h13 t)
  have h15 : ¬ p true 2 3 := fun t => c9877 h t h14 h12 h11 h8 h0 _x9 h2 _x39 _x26 _x29
  have h16 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h15)
  have h17 : ¬ p false 1 5 := fun t => c848 h t _x9 h7 h4 h16 h11
  have h18 : p true 5 6 := Classical.byContradiction (fun t => c9878 h t h17 h15 h13 h12 h11 h10 _x7 _x2 _x9 h1 h5 h6 _x26)
  have h19 : ¬ p true 2 6 := fun t => c393 h h14 h2 h8 t h18 h5
  have h20 : ¬ p true 1 6 := fun t => c441 h h14 h0 h8 t h18 h5
  have h21 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h19)
  have h22 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h20)
  exact c838 h h22 _x9 h10 h3 h11 h21
theorem c9880 (_x33 : p true 2 3) (_x4 : p false 0 4) (_x2 : ¬ p false 0 2) (_x9 : p false 1 4) (_x1 : ¬ p false 0 1) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c9809 h t _x39 _x26 _x29)
  have h4 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h4)
  have h6 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h7 : p false 1 2 := Classical.byContradiction (fun t => c9879 h t _x2 _x9 _x1 _x39 _x26 _x29)
  have h8 : ¬ p false 2 5 := fun t => c768 h _x9 h7 t h3 h6 h5
  have h9 : p true 2 5 := Classical.byContradiction (fun t => c14 h h8 t)
  have h10 : ¬ p true 3 4 := fun t => c41 h h1 h2 _x29 t h0 h9
  have h11 : p false 0 3 := Classical.byContradiction (fun t => c9860 h t _x1 _x39 _x26 _x29)
  have h12 : ¬ p true 2 4 := fun t => c35 h _x26 h2 _x29 _x33 t h0
  have h13 : ¬ p true 5 6 := fun t => c9866 h _x33 t h9 h10 h1 h2 _x39 _x26 _x29
  have h14 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h12)
  have h15 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h13)
  have h16 : ¬ p false 1 5 := fun t => c762 h t h7 h14 h5 h6 h3
  exact c9863 h _x33 h16 h15 _x4 h8 _x2 _x9 h11 _x1 h3 _x26 _x29
theorem c9881 (_x4 : p false 0 4) (_x2 : ¬ p false 0 2) (_x9 : p false 1 4) (_x1 : ¬ p false 0 1) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c9809 h t _x39 _x26 _x29)
  have h3 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h3)
  have h5 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h6 : p false 1 2 := Classical.byContradiction (fun t => c9879 h t _x2 _x9 _x1 _x39 _x26 _x29)
  have h7 : ¬ p false 2 5 := fun t => c768 h _x9 h6 t h2 h5 h4
  have h8 : p true 2 5 := Classical.byContradiction (fun t => c14 h h7 t)
  have h9 : ¬ p true 3 5 := fun t => c9684 h h1 h8 h0 t _x39 _x26 _x29
  have h10 : p false 0 3 := Classical.byContradiction (fun t => c9860 h t _x1 _x39 _x26 _x29)
  have h11 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h12 : ¬ p false 2 6 := fun t => c248 h _x4 h10 h5 t h6 _x9
  have h13 : p true 2 6 := Classical.byContradiction (fun t => c15 h h12 t)
  have h14 : ¬ p true 2 3 := fun t => c9880 h t _x4 _x2 _x9 _x1 _x39 _x26 _x29
  have h15 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h14)
  have h16 : ¬ p false 0 6 := fun t => c234 h t h10 h15 h6 _x9 h4
  have h17 : ¬ p false 1 6 := fun t => c236 h _x4 h10 h15 h6 t h4
  have h18 : ¬ p false 5 6 := fun t => c748 h _x9 h6 h15 h2 t h4
  have h19 : p true 0 6 := Classical.byContradiction (fun t => c6 h h16 t)
  have h20 : p true 1 6 := Classical.byContradiction (fun t => c11 h h17 t)
  have h21 : p true 5 6 := Classical.byContradiction (fun t => c21 h h18 t)
  have h22 : ¬ p true 1 4 := fun t => c399 h h19 h1 t h11 h8 h13
  have h23 : ¬ p true 0 3 := fun t => c337 h t h0 h8 h21 h20 _x29
  have h24 : ¬ p true 2 4 := fun t => c429 h h0 h1 h20 h21 h11 t
  have h25 : ¬ p true 0 4 := fun t => c421 h t h1 h20 h13 h8 h11
  exact c1645 h h23 h14 h9 _x39 h25 h22 h24 h3
theorem c9882 (_x13 : p false 2 4) (_x21 : ¬ p false 5 6) (_x6 : ¬ p false 0 6) (_x4 : ¬ p false 0 4) (_x7 : p false 1 2) (_x2 : ¬ p false 0 2) (_x9 : p false 1 4) (_x1 : ¬ p false 0 1) (_x17 : p false 3 5) (_x18 : p false 3 6) (_x40 : p true 4 5) (_x20 : p false 4 6) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h1 : ¬ p false 2 5 := fun t => c768 h _x9 _x7 t _x17 _x18 _x20
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h h1 t)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h4 : ¬ p false 1 5 := fun t => c762 h t _x7 _x13 _x20 _x18 _x17
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c1074 h _x1 _x2 _x4 _x6 h4 h1 t _x21)
  have h6 : ¬ p false 2 6 := fun t => c780 h _x9 _x7 t _x18 _x17 h5
  have h7 : ¬ p false 1 6 := fun t => c758 h t _x7 _x13 h5 _x17 _x18
  have h8 : p true 2 6 := Classical.byContradiction (fun t => c15 h h6 t)
  have h9 : p true 1 6 := Classical.byContradiction (fun t => c11 h h7 t)
  exact c421 h h0 h3 h9 h8 h2 _x40
theorem c9883 (_x2 : ¬ p false 0 2) (_x9 : p false 1 4) (_x1 : ¬ p false 0 1) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 3 := Classical.byContradiction (fun t => c9860 h t _x1 _x39 _x26 _x29)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c9809 h t _x39 _x26 _x29)
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h4 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h5 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h5)
  have h7 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h8 : p false 1 2 := Classical.byContradiction (fun t => c9879 h t _x2 _x9 _x1 _x39 _x26 _x29)
  have h9 : ¬ p false 2 5 := fun t => c768 h _x9 h8 t h2 h3 h6
  have h10 : p true 2 5 := Classical.byContradiction (fun t => c14 h h9 t)
  have h11 : ¬ p true 3 5 := fun t => c9684 h h1 h10 h7 t _x39 _x26 _x29
  have h12 : ¬ p true 3 4 := fun t => c41 h h7 h1 _x29 t h4 h10
  have h13 : ¬ p false 0 4 := fun t => c9881 h t _x2 _x9 _x1 _x39 _x26 _x29
  have h14 : p true 0 4 := Classical.byContradiction (fun t => c4 h h13 t)
  have h15 : ¬ p true 2 3 := fun t => c37 h h14 h1 _x29 t h10 h4
  have h16 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h15)
  have h17 : ¬ p false 0 6 := fun t => c234 h t h0 h16 h8 _x9 h6
  have h18 : ¬ p false 5 6 := fun t => c748 h _x9 h8 h16 h2 t h6
  have h19 : p true 0 6 := Classical.byContradiction (fun t => c6 h h17 t)
  have h20 : p true 5 6 := Classical.byContradiction (fun t => c21 h h18 t)
  have h21 : ¬ p false 2 4 := fun t => c9882 h t h18 h17 h13 h8 _x2 _x9 _x1 h2 h3 h4 h6
  have h22 : p true 2 4 := Classical.byContradiction (fun t => c13 h h21 t)
  have h23 : ¬ p true 1 2 := fun t => c383 h h19 h1 t h22 h4 h20
  have h24 : ¬ p true 1 4 := fun t => c395 h h19 h1 t h22 h10 h20
  have h25 : ¬ p true 1 6 := fun t => c429 h h7 h1 t h20 h4 h22
  have h26 : p true 1 5 := Classical.byContradiction (fun t => c1237 h h23 h24 t h25 h15 h12 h11 _x39)
  have h27 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h25)
  have h28 : ¬ p true 2 6 := fun t => c411 h h19 h1 h26 h4 h22 t
  have h29 : ¬ p false 4 5 := fun t => c746 h h27 h8 h16 h2 t h6
  have h30 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h28)
  have h31 : p false 1 5 := Classical.byContradiction (fun t => c1074 h _x1 _x2 h13 h17 t h9 h29 h18)
  exact c846 h h31 _x9 h6 h30 h16 h2
theorem c9884 (_x33 : p true 2 3) (_x14 : ¬ p false 2 5) (_x9 : p false 1 4) (_x1 : ¬ p false 0 1) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h2 : p false 0 3 := Classical.byContradiction (fun t => c9860 h t _x1 _x39 _x26 _x29)
  have h3 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h3)
  have h5 : p false 0 2 := Classical.byContradiction (fun t => c9883 h t _x9 _x1 _x39 _x26 _x29)
  have h6 : ¬ p false 1 2 := fun t => c196 h h2 h5 t _x9 h4 h1
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h8 : p false 3 5 := Classical.byContradiction (fun t => c9809 h t _x39 _x26 _x29)
  have h9 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h10 : ¬ p true 2 4 := fun t => c35 h _x26 h7 _x29 _x33 t h9
  have h11 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h10)
  have h12 : ¬ p false 0 5 := fun t => c642 h t h5 h11 h4 h1 h8
  have h13 : ¬ p false 1 6 := fun t => c212 h h2 h5 h11 _x9 t h1
  have h14 : ¬ p false 5 6 := fun t => c644 h h2 h5 h11 h4 t h8
  have h15 : p true 1 6 := Classical.byContradiction (fun t => c11 h h13 t)
  have h16 : ¬ p true 0 6 := fun t => c377 h t _x26 h0 _x33 _x29 h15
  have h17 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h16)
  have h18 : ¬ p false 4 5 := fun t => c638 h h17 h5 h11 t h8 h1
  have h19 : ¬ p false 1 3 := fun t => c210 h h17 h5 h11 _x9 t h1
  exact c1329 h _x1 h6 h19 h13 h12 _x14 h18 h14
theorem c9885 (_x15 : p false 2 6) (_x5 : ¬ p false 0 5) (_x12 : p false 2 3) (_x4 : p false 0 4) (_x2 : p false 0 2) (_x9 : p false 1 4) (_x3 : p false 0 3) (_x17 : p false 3 5) (_x18 : p false 3 6) (_x20 : p false 4 6) : False := by
  have h0 : ¬ p false 5 6 := fun t => c628 h _x4 _x2 _x12 _x17 t _x20
  have h1 : ¬ p false 2 5 := fun t => c648 h _x4 _x2 t _x17 _x18 _x20
  have h2 : ¬ p false 4 5 := fun t => c664 h _x3 _x2 _x15 _x20 t _x17
  exact c8277 h _x9 h1 _x5 h0 _x12 _x3 _x2 _x15 _x18 h2 _x4
theorem c9887 (_x6 : p false 0 6) (_x5 : ¬ p false 0 5) (_x13 : p false 2 4) (_x11 : ¬ p false 1 6) (_x21 : ¬ p false 5 6) (_x14 : ¬ p false 2 5) (_x7 : ¬ p false 1 2) (_x2 : p false 0 2) (_x9 : p false 1 4) (_x1 : ¬ p false 0 1) (_x17 : p false 3 5) (_x18 : p false 3 6) : False := by
  have h0 : ¬ p false 4 5 := fun t => c638 h _x6 _x2 _x13 t _x17 _x18
  have h1 : ¬ p false 1 3 := fun t => c210 h _x6 _x2 _x13 _x9 t _x18
  exact c1329 h _x1 _x7 h1 _x11 _x5 _x14 h0 _x21
theorem c9888 (_x34 : ¬ p true 2 4) (_x4 : p false 0 4) (_x9 : p false 1 4) (_x1 : ¬ p false 0 1) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 5 := Classical.byContradiction (fun t => c9809 h t _x39 _x26 _x29)
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c9883 h t _x9 _x1 _x39 _x26 _x29)
  have h2 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h2)
  have h4 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h5 : ¬ p false 2 5 := fun t => c648 h _x4 h1 t h0 h4 h3
  have h6 : ¬ p true 2 3 := fun t => c9884 h t h5 _x9 _x1 _x39 _x26 _x29
  have h7 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h6)
  have h8 : ¬ p false 5 6 := fun t => c628 h _x4 h1 h7 h0 t h3
  have h9 : p true 5 6 := Classical.byContradiction (fun t => c21 h h8 t)
  have h10 : ¬ p false 1 6 := fun t => c208 h _x4 h1 h7 h4 t _x9
  have h11 : p true 2 5 := Classical.byContradiction (fun t => c14 h h5 t)
  have h12 : p false 0 3 := Classical.byContradiction (fun t => c9860 h t _x1 _x39 _x26 _x29)
  have h13 : ¬ p false 1 2 := fun t => c196 h h12 h1 t _x9 h3 h4
  have h14 : p true 1 2 := Classical.byContradiction (fun t => c7 h h13 t)
  have h15 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h16 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h17 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h18 : ¬ p false 0 5 := fun t => c642 h t h1 h17 h3 h4 h0
  have h19 : ¬ p false 2 6 := fun t => c9885 h t h18 h7 _x4 h1 _x9 h12 h0 h4 h3
  have h20 : p true 2 6 := Classical.byContradiction (fun t => c15 h h19 t)
  have h21 : ¬ p true 0 4 := fun t => c393 h t h15 h14 h20 h9 h16
  have h22 : ¬ p true 0 3 := fun t => c349 h _x26 t _x29 h14 h20 h9
  have h23 : ¬ p false 0 6 := fun t => c9887 h t h18 h17 h10 h8 h5 h13 h1 _x9 _x1 h0 h4
  have h24 : p true 0 6 := Classical.byContradiction (fun t => c6 h h23 t)
  have h25 : ¬ p true 3 5 := fun t => c379 h h24 _x26 t _x29 h14 h20
  have h26 : ¬ p true 1 4 := fun t => c399 h h24 h15 t h16 h11 h20
  exact c1645 h h22 h6 h25 _x39 h21 h26 _x34 h2
theorem c9889 (_x4 : p false 0 4) (_x9 : p false 1 4) (_x1 : ¬ p false 0 1) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h1 : p false 0 3 := Classical.byContradiction (fun t => c9860 h t _x1 _x39 _x26 _x29)
  have h2 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h2)
  have h4 : p false 0 2 := Classical.byContradiction (fun t => c9883 h t _x9 _x1 _x39 _x26 _x29)
  have h5 : ¬ p false 1 2 := fun t => c196 h h1 h4 t _x9 h3 h0
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h h5 t)
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h8 : p false 3 5 := Classical.byContradiction (fun t => c9809 h t _x39 _x26 _x29)
  have h9 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h10 : ¬ p false 2 5 := fun t => c648 h _x4 h4 t h8 h0 h3
  have h11 : p true 2 5 := Classical.byContradiction (fun t => c14 h h10 t)
  have h12 : ¬ p true 2 3 := fun t => c9884 h t h10 _x9 _x1 _x39 _x26 _x29
  have h13 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h12)
  have h14 : ¬ p false 5 6 := fun t => c628 h _x4 h4 h13 h8 t h3
  have h15 : ¬ p false 1 6 := fun t => c208 h _x4 h4 h13 h0 t _x9
  have h16 : p true 5 6 := Classical.byContradiction (fun t => c21 h h14 t)
  have h17 : p true 1 6 := Classical.byContradiction (fun t => c11 h h15 t)
  have h18 : p true 2 4 := Classical.byContradiction (fun t => c9888 h t _x4 _x9 _x1 _x39 _x26 _x29)
  have h19 : ¬ p true 3 4 := fun t => c39 h _x26 h7 _x29 t h18 h11
  have h20 : ¬ p true 0 6 := fun t => c383 h t h7 h6 h18 h9 h16
  have h21 : ¬ p true 2 6 := fun t => c419 h _x26 h7 h17 t h18 h9
  have h22 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h19)
  have h23 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h20)
  have h24 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h21)
  have h25 : ¬ p false 4 5 := fun t => c626 h h23 h4 h13 h8 t h3
  have h26 : ¬ p false 0 5 := fun t => c662 h t h4 h24 h3 h22 h8
  exact c8277 h _x9 h10 h26 h14 h13 h1 h4 h24 h0 h25 _x4
theorem c9890 (_x33 : p true 2 3) (_x9 : p false 1 4) (_x1 : ¬ p false 0 1) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 0 4 := fun t => c9889 h t _x9 _x1 _x39 _x26 _x29
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c4 h h0 t)
  have h2 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h3 : p false 0 3 := Classical.byContradiction (fun t => c9860 h t _x1 _x39 _x26 _x29)
  have h4 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h4)
  have h6 : p false 0 2 := Classical.byContradiction (fun t => c9883 h t _x9 _x1 _x39 _x26 _x29)
  have h7 : ¬ p false 1 2 := fun t => c196 h h3 h6 t _x9 h5 h2
  have h8 : p true 1 2 := Classical.byContradiction (fun t => c7 h h7 t)
  have h9 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h10 : p false 3 5 := Classical.byContradiction (fun t => c9809 h t _x39 _x26 _x29)
  have h11 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h12 : ¬ p true 2 4 := fun t => c35 h _x26 h9 _x29 _x33 t h11
  have h13 : ¬ p true 3 4 := fun t => c23 h _x26 h9 h8 _x33 t h11
  have h14 : ¬ p true 2 5 := fun t => c37 h h1 h9 _x29 _x33 t h11
  have h15 : p false 2 5 := Classical.byContradiction (fun t => c9884 h _x33 t _x9 _x1 _x39 _x26 _x29)
  have h16 : ¬ p true 3 5 := fun t => c25 h h1 h9 h8 _x33 t h11
  have h17 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h13)
  have h18 : ¬ p false 0 6 := fun t => c646 h t h6 h15 h10 h17 h5
  have h19 : ¬ p false 5 6 := fun t => c656 h h3 h6 h15 t h5 h17
  have h20 : ¬ p false 1 5 := fun t => c100 h h3 h6 h15 t _x9 h17
  have h21 : ¬ p true 0 2 := fun t => c9877 h _x33 h1 h16 h15 h8 t _x9 h9 _x39 _x26 _x29
  have h22 : p true 0 6 := Classical.byContradiction (fun t => c6 h h18 t)
  have h23 : p true 5 6 := Classical.byContradiction (fun t => c21 h h19 t)
  have h24 : p true 1 5 := Classical.byContradiction (fun t => c10 h h20 t)
  have h25 : ¬ p true 0 3 := fun t => c355 h h22 t _x33 h8 h24 h23
  have h26 : ¬ p true 2 6 := fun t => c483 h h22 h1 h11 h24 h8 t
  exact c1443 h h21 h12 h14 h26 h25 h13 h16 _x39
theorem c9891 (_x13 : p false 2 4) (_x14 : ¬ p false 2 5) (_x25 : p true 0 4) (_x2 : p false 0 2) (_x9 : p false 1 4) (_x3 : p false 0 3) (_x1 : ¬ p false 0 1) (_x17 : p false 3 5) (_x18 : p false 3 6) (_x40 : p true 4 5) (_x20 : p false 4 6) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : ¬ p false 1 2 := fun t => c196 h _x3 _x2 t _x9 _x20 _x18
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h h1 t)
  have h3 : ¬ p false 0 5 := fun t => c642 h t _x2 _x13 _x20 _x18 _x17
  have h4 : ¬ p false 1 6 := fun t => c212 h _x3 _x2 _x13 _x9 t _x18
  have h5 : ¬ p false 5 6 := fun t => c644 h _x3 _x2 _x13 _x20 t _x17
  have h6 : ¬ p false 0 6 := fun t => c9887 h t h3 _x13 h4 h5 _x14 h1 _x2 _x9 _x1 _x17 _x18
  have h7 : p true 1 6 := Classical.byContradiction (fun t => c11 h h4 t)
  have h8 : p true 0 6 := Classical.byContradiction (fun t => c6 h h6 t)
  exact c485 h h8 _x25 _x40 h0 h2 h7
theorem c9893 (_x32 : p true 1 6) (_x38 : ¬ p true 3 5) (_x34 : p true 2 4) (_x37 : ¬ p true 3 4) (_x24 : ¬ p true 0 3) (_x35 : p true 2 5) (_x33 : ¬ p true 2 3) (_x25 : p true 0 4) (_x28 : p true 1 2) (_x22 : p true 0 1) (_x40 : p true 4 5) (_x41 : ¬ p true 4 6) (_x26 : p true 0 5) : False := by
  have h0 : ¬ p true 5 6 := fun t => c477 h _x26 _x25 _x34 _x28 _x32 t
  exact c9872 h _x32 _x34 h0 _x33 _x24 _x25 _x38 _x35 _x37 _x28 _x22 _x40 _x41 _x26
theorem c9894 (_x14 : ¬ p false 2 5) (_x9 : p false 1 4) (_x1 : ¬ p false 0 1) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 2 3 := fun t => c9890 h t _x9 _x1 _x39 _x26 _x29
  have h1 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h0)
  have h2 : ¬ p false 0 4 := fun t => c9889 h t _x9 _x1 _x39 _x26 _x29
  have h3 : p true 0 4 := Classical.byContradiction (fun t => c4 h h2 t)
  have h4 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h5 : p false 0 3 := Classical.byContradiction (fun t => c9860 h t _x1 _x39 _x26 _x29)
  have h6 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h6)
  have h8 : p false 0 2 := Classical.byContradiction (fun t => c9883 h t _x9 _x1 _x39 _x26 _x29)
  have h9 : ¬ p false 1 2 := fun t => c196 h h5 h8 t _x9 h7 h4
  have h10 : p true 1 2 := Classical.byContradiction (fun t => c7 h h9 t)
  have h11 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h12 : p false 3 5 := Classical.byContradiction (fun t => c9809 h t _x39 _x26 _x29)
  have h13 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h14 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h15 : ¬ p true 0 3 := fun t => c109 h h3 t _x29 h10 h14 h13
  have h16 : ¬ p true 3 4 := fun t => c139 h _x26 h3 t _x29 h10 h14
  have h17 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h16)
  have h18 : ¬ p false 2 4 := fun t => c9891 h t _x14 h3 h8 _x9 h5 _x1 h12 h4 h13 h7
  have h19 : p true 2 4 := Classical.byContradiction (fun t => c13 h h18 t)
  have h20 : ¬ p true 3 5 := fun t => c135 h _x26 h3 h19 h10 _x29 t
  have h21 : ¬ p true 1 6 := fun t => c9893 h t h20 h19 h16 h15 h14 h0 h3 h10 h11 h13 h6 _x26
  have h22 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h21)
  have h23 : ¬ p false 2 6 := fun t => c220 h h5 h8 t h22 _x9 h17
  have h24 : ¬ p false 0 6 := fun t => c206 h t h8 h1 h17 _x9 h22
  have h25 : p true 2 6 := Classical.byContradiction (fun t => c15 h h23 t)
  have h26 : ¬ p false 1 5 := fun t => c9126 h h9 h2 h18 h17 h24 _x1 _x14 h23 h22 t h7
  have h27 : p true 0 6 := Classical.byContradiction (fun t => c6 h h24 t)
  have h28 : ¬ p true 1 5 := fun t => c411 h h27 h11 t h13 h19 h25
  exact c10 h h26 h28
theorem c9895 (_x34 : ¬ p true 2 4) (_x31 : p true 1 5) (_x14 : p false 2 5) (_x25 : p true 0 4) (_x2 : p false 0 2) (_x9 : p false 1 4) (_x3 : p false 0 3) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h1 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h1)
  have h3 : ¬ p false 1 2 := fun t => c196 h _x3 _x2 t _x9 h2 h0
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h h3 t)
  have h5 : p false 3 5 := Classical.byContradiction (fun t => c9809 h t _x39 _x26 _x29)
  have h6 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h7 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h8 : ¬ p false 0 6 := fun t => c690 h t _x3 h5 _x14 h7 h2
  have h9 : ¬ p false 1 6 := fun t => c212 h _x3 _x2 h7 _x9 t h0
  have h10 : ¬ p false 5 6 := fun t => c644 h _x3 _x2 h7 h2 t h5
  have h11 : p true 0 6 := Classical.byContradiction (fun t => c6 h h8 t)
  have h12 : p true 1 6 := Classical.byContradiction (fun t => c11 h h9 t)
  have h13 : p true 5 6 := Classical.byContradiction (fun t => c21 h h10 t)
  have h14 : ¬ p true 3 4 := fun t => c621 h h11 _x26 h6 t _x29 h12
  have h15 : ¬ p true 3 5 := fun t => c605 h h11 _x25 h6 t _x29 h12
  have h16 : ¬ p true 2 6 := fun t => c483 h h11 _x25 h6 _x31 h4 t
  have h17 : ¬ p true 2 5 := fun t => c485 h h11 _x25 h6 t h4 h12
  have h18 : ¬ p true 0 3 := fun t => c561 h _x25 t _x29 h12 h13 h6
  have h19 : ¬ p true 0 2 := fun t => c441 h _x25 t h4 h12 h13 h6
  exact c1443 h h19 _x34 h17 h16 h18 h14 h15 _x39
theorem c9896 (_x16 : p false 3 4) (_x34 : p true 2 4) (_x14 : p false 2 5) (_x28 : p true 1 2) (_x2 : p false 0 2) (_x3 : p false 0 3) (_x22 : p true 0 1) (_x17 : p false 3 5) (_x40 : p true 4 5) (_x20 : p false 4 6) : False := by
  have h0 : ¬ p false 0 6 := fun t => c646 h t _x2 _x14 _x17 _x16 _x20
  have h1 : ¬ p false 5 6 := fun t => c656 h _x3 _x2 _x14 t _x20 _x16
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c6 h h0 t)
  have h3 : p true 5 6 := Classical.byContradiction (fun t => c21 h h1 t)
  exact c383 h h2 _x22 _x28 _x34 _x40 h3
theorem c9897 (_x21 : p false 5 6) (_x16 : ¬ p false 3 4) (_x10 : ¬ p false 1 5) (_x19 : ¬ p false 4 5) (_x14 : p false 2 5) (_x12 : p false 2 3) (_x4 : ¬ p false 0 4) (_x7 : ¬ p false 1 2) (_x2 : p false 0 2) (_x9 : p false 1 4) (_x3 : p false 0 3) (_x1 : ¬ p false 0 1) (_x17 : p false 3 5) (_x20 : p false 4 6) : False := by
  have h0 : ¬ p false 2 4 := fun t => c644 h _x3 _x2 t _x20 _x21 _x17
  have h1 : ¬ p false 1 3 := fun t => c796 h _x9 t _x12 _x14 _x21 _x20
  exact c1286 h _x1 _x7 h1 _x10 _x4 h0 _x16 _x19
theorem c9898 (_x9 : p false 1 4) (_x1 : ¬ p false 0 1) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 3 := Classical.byContradiction (fun t => c9860 h t _x1 _x39 _x26 _x29)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c9809 h t _x39 _x26 _x29)
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h4 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h5 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h5)
  have h7 : p false 0 2 := Classical.byContradiction (fun t => c9883 h t _x9 _x1 _x39 _x26 _x29)
  have h8 : ¬ p false 1 2 := fun t => c196 h h0 h7 t _x9 h6 h3
  have h9 : p true 1 2 := Classical.byContradiction (fun t => c7 h h8 t)
  have h10 : ¬ p false 0 4 := fun t => c9889 h t _x9 _x1 _x39 _x26 _x29
  have h11 : p true 0 4 := Classical.byContradiction (fun t => c4 h h10 t)
  have h12 : ¬ p true 2 3 := fun t => c9890 h t _x9 _x1 _x39 _x26 _x29
  have h13 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h12)
  have h14 : p false 2 5 := Classical.byContradiction (fun t => c9894 h t _x9 _x1 _x39 _x26 _x29)
  have h15 : ¬ p false 4 5 := fun t => c652 h h0 h7 h14 t h6 h3
  have h16 : ¬ p false 1 5 := fun t => c848 h t _x9 h6 h3 h13 h14
  have h17 : p true 1 5 := Classical.byContradiction (fun t => c10 h h16 t)
  have h18 : p true 2 4 := Classical.byContradiction (fun t => c9895 h t h17 h14 h11 h7 _x9 h0 _x39 _x26 _x29)
  have h19 : ¬ p false 3 4 := fun t => c9896 h t h18 h14 h9 h7 h0 h1 h2 h4 h6
  have h20 : ¬ p false 5 6 := fun t => c9897 h t h19 h16 h15 h14 h13 h10 h8 h7 _x9 h0 _x1 h2 h6
  have h21 : p true 5 6 := Classical.byContradiction (fun t => c21 h h20 t)
  have h22 : ¬ p true 2 6 := fun t => c393 h h11 h1 h9 t h21 h4
  have h23 : ¬ p true 0 6 := fun t => c383 h t h1 h9 h18 h4 h21
  have h24 : ¬ p true 1 6 := fun t => c477 h _x26 h11 h18 h9 t h21
  have h25 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h22)
  have h26 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h23)
  have h27 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h24)
  have h28 : ¬ p false 1 3 := fun t => c224 h h0 h7 h25 h6 _x9 t
  have h29 : ¬ p false 2 4 := fun t => c238 h h26 h0 h13 t _x9 h27
  exact c1286 h _x1 h8 h28 h16 h10 h29 h19 h15
theorem c9899 (_x21 : p false 5 6) (_x13 : p false 2 4) (_x4 : p false 0 4) (_x35 : p true 2 5) (_x12 : p false 2 3) (_x30 : p true 1 4) (_x3 : p false 0 3) (_x22 : p true 0 1) (_x17 : p false 3 5) (_x40 : p true 4 5) : False := by
  have h0 : ¬ p false 0 6 := fun t => c706 h t _x4 _x13 _x12 _x17 _x21
  have h1 : ¬ p false 2 6 := fun t => c696 h _x4 _x3 _x17 _x21 t _x13
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c6 h h0 t)
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c15 h h1 t)
  exact c399 h h2 _x22 _x30 _x40 _x35 h3
theorem c9900 (_x7 : ¬ p false 1 2) (_x15 : p false 2 6) (_x21 : ¬ p false 5 6) (_x13 : p false 2 4) (_x4 : p false 0 4) (_x12 : p false 2 3) (_x23 : p true 0 2) (_x9 : ¬ p false 1 4) (_x3 : p false 0 3) (_x18 : p false 3 6) (_x40 : p true 4 5) (_x20 : p false 4 6) : False := by
  have h0 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : ¬ p true 0 6 := fun t => c431 h t _x23 h2 h1 _x40 h0
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h3)
  exact c5367 h _x9 _x18 _x12 _x7 _x21 _x4 _x3 _x15 _x13 _x20 h4
theorem c9901 (_x13 : p false 2 4) (_x4 : p false 0 4) (_x16 : p false 3 4) (_x14 : ¬ p false 2 5) (_x12 : p false 2 3) (_x2 : ¬ p false 0 2) (_x9 : ¬ p false 1 4) (_x3 : p false 0 3) (_x1 : ¬ p false 0 1) (_x17 : p false 3 5) (_x18 : p false 3 6) (_x40 : p true 4 5) (_x20 : p false 4 6) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h4 : ¬ p false 5 6 := fun t => c9899 h t _x13 _x4 h0 _x12 h2 _x3 h3 _x17 _x40
  have h5 : p true 5 6 := Classical.byContradiction (fun t => c21 h h4 t)
  have h6 : ¬ p true 2 6 := fun t => c401 h h1 h3 h2 _x40 h5 t
  have h7 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h6)
  have h8 : p false 1 2 := Classical.byContradiction (fun t => c9900 h t h7 h4 _x13 _x4 _x12 h1 _x9 _x3 _x18 _x40 _x20)
  have h9 : ¬ p false 1 5 := fun t => c782 h t h8 h7 _x20 _x16 _x17
  have h10 : ¬ p false 0 5 := fun t => c726 h t _x4 _x20 h7 _x12 _x17
  have h11 : ¬ p false 1 3 := fun t => c228 h _x4 _x3 t h8 h7 _x20
  have h12 : ¬ p false 1 6 := fun t => c236 h _x4 _x3 _x12 h8 t _x20
  have h13 : p true 1 6 := Classical.byContradiction (fun t => c11 h h12 t)
  have h14 : p false 4 5 := Classical.byContradiction (fun t => c1319 h _x1 h11 _x9 h12 h10 _x14 t h4)
  have h15 : ¬ p true 0 6 := fun t => c455 h t h1 h0 _x40 h2 h13
  have h16 : ¬ p false 0 6 := fun t => c9274 h h7 _x2 h11 _x4 _x9 _x3 _x17 h9 t _x14 _x1 h14
  exact c6 h h16 h15
theorem c9902 (_x27 : ¬ p true 0 6) (_x42 : ¬ p true 5 6) (_x34 : p true 2 4) (_x24 : ¬ p true 0 3) (_x37 : ¬ p true 3 4) (_x38 : ¬ p true 3 5) (_x33 : ¬ p true 2 3) (_x22 : p true 0 1) (_x40 : p true 4 5) (_x41 : ¬ p true 4 6) (_x26 : p true 0 5) : False := by
  have h0 : p true 1 6 := Classical.byContradiction (fun t => c1744 h _x24 _x33 _x37 _x38 _x27 t _x41 _x42)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c1743 h _x24 _x33 _x37 _x38 _x27 t _x41 _x42)
  exact c419 h _x26 _x22 h0 h1 _x34 _x40
theorem c9903 (_x42 : ¬ p true 5 6) (_x28 : p true 1 2) (_x34 : p true 2 4) (_x24 : ¬ p true 0 3) (_x37 : ¬ p true 3 4) (_x35 : p true 2 5) (_x38 : ¬ p true 3 5) (_x33 : ¬ p true 2 3) (_x30 : p true 1 4) (_x22 : p true 0 1) (_x40 : p true 4 5) (_x41 : ¬ p true 4 6) (_x26 : p true 0 5) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c9902 h t _x42 _x34 _x24 _x37 _x38 _x33 _x22 _x40 _x41 _x26)
  have h1 : ¬ p true 1 6 := fun t => c501 h h0 _x26 _x40 _x34 _x28 t
  have h2 : ¬ p true 2 6 := fun t => c399 h h0 _x22 _x30 _x40 _x35 t
  exact c1742 h _x24 _x33 _x37 _x38 h1 h2 _x41 _x42
theorem c9904 (_x28 : p true 1 2) (_x34 : p true 2 4) (_x24 : ¬ p true 0 3) (_x37 : ¬ p true 3 4) (_x35 : p true 2 5) (_x38 : ¬ p true 3 5) (_x33 : ¬ p true 2 3) (_x23 : p true 0 2) (_x30 : p true 1 4) (_x22 : p true 0 1) (_x40 : p true 4 5) (_x41 : ¬ p true 4 6) (_x26 : p true 0 5) : False := by
  have h0 : p true 5 6 := Classical.byContradiction (fun t => c9903 h t _x28 _x34 _x24 _x37 _x35 _x38 _x33 _x30 _x22 _x40 _x41 _x26)
  have h1 : ¬ p true 0 6 := fun t => c383 h t _x22 _x28 _x34 _x40 h0
  have h2 : ¬ p true 2 6 := fun t => c397 h _x26 _x22 _x30 _x34 t h0
  have h3 : ¬ p true 1 6 := fun t => c445 h _x26 _x23 _x34 _x30 t h0
  exact c1746 h _x24 _x33 _x37 _x38 h1 h3 h2 _x41
theorem c9905 (_x4 : p false 0 4) (_x24 : ¬ p true 0 3) (_x37 : ¬ p true 3 4) (_x14 : ¬ p false 2 5) (_x38 : ¬ p true 3 5) (_x33 : ¬ p true 2 3) (_x2 : ¬ p false 0 2) (_x9 : ¬ p false 1 4) (_x3 : p false 0 3) (_x1 : ¬ p false 0 1) (_x17 : p false 3 5) (_x18 : p false 3 6) (_x40 : p true 4 5) (_x41 : ¬ p true 4 6) (_x26 : p true 0 5) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h4 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h7 : ¬ p false 2 4 := fun t => c9901 h t _x4 h0 _x14 h2 _x2 _x9 _x3 _x1 _x17 _x18 _x40 h6
  have h8 : p true 2 4 := Classical.byContradiction (fun t => c13 h h7 t)
  have h9 : ¬ p true 1 2 := fun t => c9904 h t h8 _x24 _x37 h1 _x38 _x33 h3 h4 h5 _x40 _x41 _x26
  have h10 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h9)
  have h11 : ¬ p false 1 6 := fun t => c236 h _x4 _x3 h2 h10 t h6
  have h12 : p true 1 6 := Classical.byContradiction (fun t => c11 h h11 t)
  have h13 : ¬ p true 5 6 := fun t => c429 h h3 h5 h12 t _x40 h8
  have h14 : ¬ p true 0 6 := fun t => c455 h t h3 h1 _x40 h4 h12
  exact c9902 h h14 h13 h8 _x24 _x37 _x38 _x33 h5 _x40 _x41 _x26
theorem c9906 (_x27 : ¬ p true 0 6) (_x42 : ¬ p true 5 6) (_x25 : p true 0 4) (_x24 : ¬ p true 0 3) (_x37 : ¬ p true 3 4) (_x35 : p true 2 5) (_x38 : ¬ p true 3 5) (_x33 : ¬ p true 2 3) (_x30 : p true 1 4) (_x41 : ¬ p true 4 6) (_x26 : p true 0 5) : False := by
  have h0 : p true 1 6 := Classical.byContradiction (fun t => c1744 h _x24 _x33 _x37 _x38 _x27 t _x41 _x42)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c1743 h _x24 _x33 _x37 _x38 _x27 t _x41 _x42)
  exact c473 h _x26 _x25 _x30 h0 h1 _x35
theorem c9907 (_x42 : ¬ p true 5 6) (_x28 : p true 1 2) (_x25 : p true 0 4) (_x24 : ¬ p true 0 3) (_x37 : ¬ p true 3 4) (_x35 : p true 2 5) (_x38 : ¬ p true 3 5) (_x33 : ¬ p true 2 3) (_x30 : p true 1 4) (_x22 : p true 0 1) (_x40 : p true 4 5) (_x41 : ¬ p true 4 6) (_x26 : p true 0 5) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c9906 h t _x42 _x25 _x24 _x37 _x35 _x38 _x33 _x30 _x41 _x26)
  have h1 : ¬ p true 2 6 := fun t => c399 h h0 _x22 _x30 _x40 _x35 t
  have h2 : ¬ p true 1 6 := fun t => c485 h h0 _x25 _x40 _x35 _x28 t
  exact c1742 h _x24 _x33 _x37 _x38 h2 h1 _x41 _x42
theorem c9908 (_x28 : p true 1 2) (_x25 : p true 0 4) (_x24 : ¬ p true 0 3) (_x37 : ¬ p true 3 4) (_x35 : p true 2 5) (_x38 : ¬ p true 3 5) (_x33 : ¬ p true 2 3) (_x23 : p true 0 2) (_x30 : p true 1 4) (_x22 : p true 0 1) (_x40 : p true 4 5) (_x41 : ¬ p true 4 6) (_x26 : p true 0 5) : False := by
  have h0 : p true 5 6 := Classical.byContradiction (fun t => c9907 h t _x28 _x25 _x24 _x37 _x35 _x38 _x33 _x30 _x22 _x40 _x41 _x26)
  have h1 : ¬ p true 2 6 := fun t => c401 h _x23 _x22 _x30 _x40 h0 t
  have h2 : ¬ p true 0 6 := fun t => c431 h t _x23 _x28 _x30 _x40 h0
  have h3 : ¬ p true 1 6 := fun t => c441 h _x25 _x23 _x28 t h0 _x40
  exact c1746 h _x24 _x33 _x37 _x38 h2 h3 h1 _x41
theorem c9909 (_x42 : ¬ p true 5 6) (_x31 : p true 1 5) (_x25 : p true 0 4) (_x24 : ¬ p true 0 3) (_x37 : ¬ p true 3 4) (_x35 : p true 2 5) (_x38 : ¬ p true 3 5) (_x33 : ¬ p true 2 3) (_x23 : p true 0 2) (_x30 : p true 1 4) (_x40 : p true 4 5) (_x41 : ¬ p true 4 6) (_x26 : p true 0 5) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c9906 h t _x42 _x25 _x24 _x37 _x35 _x38 _x33 _x30 _x41 _x26)
  have h1 : p true 1 6 := Classical.byContradiction (fun t => c9277 h _x42 _x24 _x38 _x33 _x37 _x25 _x30 t _x35 _x31 _x41)
  exact c455 h h0 _x23 _x35 _x40 _x30 h1
theorem c9910 (_x13 : p false 2 4) (_x4 : ¬ p false 0 4) (_x24 : ¬ p true 0 3) (_x37 : ¬ p true 3 4) (_x14 : ¬ p false 2 5) (_x38 : ¬ p true 3 5) (_x33 : ¬ p true 2 3) (_x2 : ¬ p false 0 2) (_x30 : p true 1 4) (_x3 : p false 0 3) (_x1 : ¬ p false 0 1) (_x17 : p false 3 5) (_x18 : p false 3 6) (_x40 : p true 4 5) (_x41 : ¬ p true 4 6) (_x26 : p true 0 5) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h4 : ¬ p true 1 2 := fun t => c9908 h t h3 _x24 _x37 h2 _x38 _x33 h1 _x30 h0 _x40 _x41 _x26
  have h5 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h4)
  have h6 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h8 : ¬ p false 1 5 := fun t => c762 h t h5 _x13 h7 _x18 _x17
  have h9 : p true 1 5 := Classical.byContradiction (fun t => c10 h h8 t)
  have h10 : p true 5 6 := Classical.byContradiction (fun t => c9909 h t h9 h3 _x24 _x37 h2 _x38 _x33 h1 _x30 _x40 _x41 _x26)
  have h11 : ¬ p true 1 6 := fun t => c457 h h3 h1 h2 h10 t _x30
  have h12 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h11)
  have h13 : ¬ p false 5 6 := fun t => c754 h h12 h5 _x13 h6 _x17 t
  have h14 : ¬ p false 0 6 := fun t => c244 h t _x3 h6 _x13 h5 h12
  have h15 : ¬ p false 4 5 := fun t => c758 h h12 h5 _x13 t _x17 _x18
  exact c1074 h _x1 _x2 _x4 h14 h8 _x14 h15 h13
theorem c9911 (_x42 : ¬ p true 5 6) (_x7 : p false 1 2) (_x25 : p true 0 4) (_x24 : ¬ p true 0 3) (_x37 : ¬ p true 3 4) (_x35 : p true 2 5) (_x38 : ¬ p true 3 5) (_x33 : ¬ p true 2 3) (_x23 : p true 0 2) (_x30 : p true 1 4) (_x40 : p true 4 5) (_x41 : ¬ p true 4 6) (_x26 : p true 0 5) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h1 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h3 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h4 : ¬ p true 1 5 := fun t => c9909 h _x42 t _x25 _x24 _x37 _x35 _x38 _x33 _x23 _x30 _x40 _x41 _x26
  have h5 : ¬ p false 1 5 := fun t => c744 h t _x7 h1 h0 h2 h3
  exact c10 h h5 h4
theorem c9912 (_x14 : ¬ p false 2 5) (_x2 : ¬ p false 0 2) (_x1 : ¬ p false 0 1) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 1 4 := fun t => c9898 h t _x1 _x39 _x26 _x29
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c9 h h0 t)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h4 : ¬ p true 3 5 := fun t => c7804 h h3 h2 _x26 _x29 h1 t
  have h5 : ¬ p true 2 3 := fun t => c83 h _x26 h3 t _x29 h1 h2
  have h6 : p false 0 3 := Classical.byContradiction (fun t => c9860 h t _x1 _x39 _x26 _x29)
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h8 : p false 3 5 := Classical.byContradiction (fun t => c9809 h t _x39 _x26 _x29)
  have h9 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h10 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h11 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h12 : ¬ p true 3 4 := fun t => c41 h h3 h7 _x29 t h2 h11
  have h13 : ¬ p true 0 3 := fun t => c105 h t h3 h11 h2 h1 _x29
  have h14 : ¬ p false 0 4 := fun t => c9905 h t h13 h12 _x14 h4 h5 _x2 h0 h6 _x1 h8 h9 h2 h10 _x26
  have h15 : p true 0 4 := Classical.byContradiction (fun t => c4 h h14 t)
  have h16 : ¬ p true 1 2 := fun t => c9908 h t h15 h13 h12 h11 h4 h5 h3 h1 h7 h2 h10 _x26
  have h17 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h16)
  have h18 : ¬ p false 2 4 := fun t => c9910 h t h14 h13 h12 _x14 h4 h5 _x2 h1 h6 _x1 h8 h9 h2 h10 _x26
  have h19 : p true 2 4 := Classical.byContradiction (fun t => c13 h h18 t)
  have h20 : p true 5 6 := Classical.byContradiction (fun t => c9911 h t h17 h15 h13 h12 h11 h4 h5 h3 h1 h2 h10 _x26)
  have h21 : ¬ p true 2 6 := fun t => c397 h _x26 h7 h1 h19 t h20
  have h22 : ¬ p true 1 6 := fun t => c445 h _x26 h3 h19 h1 t h20
  have h23 : ¬ p true 0 6 := fun t => c395 h t h7 h1 h19 h11 h20
  exact c1746 h h13 h5 h12 h4 h23 h22 h21 h10
theorem c9913 (_x4 : p false 0 4) (_x14 : p false 2 5) (_x12 : p false 2 3) (_x23 : p true 0 2) (_x30 : p true 1 4) (_x3 : p false 0 3) (_x22 : p true 0 1) (_x17 : p false 3 5) (_x40 : p true 4 5) (_x20 : p false 4 6) : False := by
  have h0 : ¬ p false 2 6 := fun t => c692 h _x4 _x3 _x17 _x14 t _x20
  have h1 : ¬ p false 5 6 := fun t => c676 h _x4 _x3 _x12 _x14 t _x20
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h h0 t)
  have h3 : p true 5 6 := Classical.byContradiction (fun t => c21 h h1 t)
  exact c401 h _x23 _x22 _x30 _x40 h3 h2
theorem c9914 (_x35 : p true 2 5) (_x42 : ¬ p true 5 6) (_x25 : p true 0 4) (_x23 : p true 0 2) (_x30 : p true 1 4) (_x22 : p true 0 1) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h1 : ¬ p true 3 5 := fun t => c7804 h _x23 h0 _x26 _x29 _x30 t
  have h2 : ¬ p true 2 3 := fun t => c83 h _x26 _x23 t _x29 _x30 h0
  have h3 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h4 : ¬ p true 3 4 := fun t => c41 h _x23 _x22 _x29 t h0 _x35
  have h5 : ¬ p true 0 3 := fun t => c105 h t _x23 _x35 h0 _x30 _x29
  have h6 : ¬ p true 1 2 := fun t => c9908 h t _x25 h5 h4 _x35 h1 h2 _x23 _x30 _x22 h0 h3 _x26
  have h7 : ¬ p false 1 2 := fun t => c9911 h _x42 t _x25 h5 h4 _x35 h1 h2 _x23 _x30 h0 h3 _x26
  exact c7 h h7 h6
theorem c9915 (_x13 : p false 2 4) (_x5 : ¬ p false 0 5) (_x16 : p false 3 4) (_x7 : ¬ p false 1 2) (_x21 : p false 5 6) (_x4 : ¬ p false 0 4) (_x14 : p false 2 5) (_x12 : p false 2 3) (_x2 : ¬ p false 0 2) (_x9 : ¬ p false 1 4) (_x3 : p false 0 3) (_x17 : p false 3 5) (_x18 : p false 3 6) (_x20 : p false 4 6) : False := by
  have h0 : ¬ p false 0 6 := fun t => c690 h t _x3 _x17 _x14 _x13 _x20
  have h1 : p false 1 6 := Classical.byContradiction (fun t => c9503 h _x21 _x5 _x20 _x13 t _x12 h0 _x4 _x18 _x7 _x2 _x14)
  have h2 : ¬ p false 1 5 := fun t => c852 h h1 t _x14 _x13 _x16 _x18
  have h3 : ¬ p false 1 3 := fun t => c810 h h1 t _x17 _x14 _x13 _x20
  exact c871 h _x2 _x4 _x5 h0 _x7 h3 _x9 h2
theorem c9916 (_x32 : p true 1 6) (_x7 : ¬ p false 1 2) (_x42 : ¬ p true 5 6) (_x2 : ¬ p false 0 2) (_x1 : ¬ p false 0 1) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : ¬ p true 3 4 := fun t => c71 h _x26 h0 h2 _x29 t h1
  have h4 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h3)
  have h5 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h6 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h6)
  have h8 : p false 3 5 := Classical.byContradiction (fun t => c9809 h t _x39 _x26 _x29)
  have h9 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h10 : p false 0 3 := Classical.byContradiction (fun t => c9860 h t _x1 _x39 _x26 _x29)
  have h11 : ¬ p false 1 4 := fun t => c9898 h t _x1 _x39 _x26 _x29
  have h12 : p true 1 4 := Classical.byContradiction (fun t => c9 h h11 t)
  have h13 : ¬ p true 2 3 := fun t => c83 h _x26 h0 t _x29 h12 h1
  have h14 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h13)
  have h15 : p false 2 5 := Classical.byContradiction (fun t => c9912 h t _x2 _x1 _x39 _x26 _x29)
  have h16 : ¬ p false 0 4 := fun t => c9913 h t h15 h14 h0 h12 h10 h9 h8 h1 h7
  have h17 : ¬ p true 3 5 := fun t => c7804 h h0 h1 _x26 _x29 h12 t
  have h18 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h19 : ¬ p true 2 6 := fun t => c459 h _x26 h0 t _x32 h12 h1
  have h20 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h19)
  have h21 : ¬ p false 0 5 := fun t => c688 h t h10 h4 h7 h20 h15
  have h22 : ¬ p false 2 4 := fun t => c9915 h t h21 h4 _x7 h5 h16 h15 h14 _x2 h11 h10 h8 h18 h7
  have h23 : p true 2 4 := Classical.byContradiction (fun t => c13 h h22 t)
  have h24 : ¬ p true 0 3 := fun t => c107 h _x26 t _x29 h2 h23 h1
  have h25 : p true 0 6 := Classical.byContradiction (fun t => c9902 h t _x42 h23 h24 h3 h17 h13 h9 h1 h6 _x26)
  exact c501 h h25 _x26 h1 h23 h2 _x32
theorem c9917 (_x13 : p false 2 4) (_x16 : p false 3 4) (_x7 : ¬ p false 1 2) (_x21 : p false 5 6) (_x4 : ¬ p false 0 4) (_x14 : p false 2 5) (_x12 : p false 2 3) (_x2 : ¬ p false 0 2) (_x9 : ¬ p false 1 4) (_x3 : p false 0 3) (_x17 : p false 3 5) (_x18 : p false 3 6) (_x20 : p false 4 6) : False := by
  have h0 : ¬ p false 0 5 := fun t => c702 h t _x3 _x18 _x20 _x13 _x14
  exact c9915 h _x13 h0 _x16 _x7 _x21 _x4 _x14 _x12 _x2 _x9 _x3 _x17 _x18 _x20
theorem c9918 (_x7 : ¬ p false 1 2) (_x42 : ¬ p true 5 6) (_x2 : ¬ p false 0 2) (_x1 : ¬ p false 0 1) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h1 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h1)
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c9809 h t _x39 _x26 _x29)
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h6 : p false 0 3 := Classical.byContradiction (fun t => c9860 h t _x1 _x39 _x26 _x29)
  have h7 : ¬ p false 1 4 := fun t => c9898 h t _x1 _x39 _x26 _x29
  have h8 : p true 1 4 := Classical.byContradiction (fun t => c9 h h7 t)
  have h9 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h10 : ¬ p true 2 3 := fun t => c83 h _x26 h9 t _x29 h8 h3
  have h11 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h10)
  have h12 : p false 2 5 := Classical.byContradiction (fun t => c9912 h t _x2 _x1 _x39 _x26 _x29)
  have h13 : ¬ p false 0 4 := fun t => c9913 h t h12 h11 h9 h8 h6 h5 h4 h3 h2
  have h14 : ¬ p true 3 5 := fun t => c7804 h h9 h3 _x26 _x29 h8 t
  have h15 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h16 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h17 : ¬ p true 3 4 := fun t => c71 h _x26 h9 h16 _x29 t h3
  have h18 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h17)
  have h19 : ¬ p true 1 6 := fun t => c9916 h t _x7 _x42 _x2 _x1 _x39 _x26 _x29
  have h20 : ¬ p false 2 4 := fun t => c9917 h t h18 _x7 h0 h13 h12 h11 _x2 h7 h6 h4 h15 h2
  have h21 : p true 2 4 := Classical.byContradiction (fun t => c13 h h20 t)
  have h22 : ¬ p true 0 3 := fun t => c107 h _x26 t _x29 h16 h21 h3
  have h23 : p true 0 6 := Classical.byContradiction (fun t => c9902 h t _x42 h21 h22 h17 h14 h10 h5 h3 h1 _x26)
  have h24 : p true 2 6 := Classical.byContradiction (fun t => c1742 h h22 h10 h17 h14 h19 t h1 _x42)
  exact c499 h h23 _x26 h3 h8 h16 h24
theorem c9919 (_x37 : ¬ p true 3 4) (_x7 : p false 1 2) (_x42 : ¬ p true 5 6) (_x14 : p false 2 5) (_x2 : ¬ p false 0 2) (_x9 : ¬ p false 1 4) (_x3 : p false 0 3) (_x22 : p true 0 1) (_x17 : p false 3 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h1 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h1)
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h4 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h5 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h6 : ¬ p true 2 3 := fun t => c83 h _x26 h5 t _x29 h4 h3
  have h7 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h6)
  have h8 : ¬ p false 0 4 := fun t => c9913 h t _x14 h7 h5 h4 _x3 _x22 _x17 h3 h2
  have h9 : ¬ p true 3 5 := fun t => c7804 h h5 h3 _x26 _x29 h4 t
  have h10 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h11 : ¬ p false 1 3 := fun t => c776 h t _x7 _x14 h0 h2 h10
  have h12 : ¬ p false 1 6 := fun t => c766 h t _x7 _x14 _x17 h10 h2
  have h13 : ¬ p false 1 5 := fun t => c744 h t _x7 h7 h10 h2 h0
  have h14 : p true 1 6 := Classical.byContradiction (fun t => c11 h h12 t)
  have h15 : p true 1 5 := Classical.byContradiction (fun t => c10 h h13 t)
  have h16 : ¬ p true 2 6 := fun t => c459 h _x26 h5 t h14 h4 h3
  have h17 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h16)
  have h18 : ¬ p false 0 5 := fun t => c688 h t _x3 h10 h2 h17 _x14
  have h19 : p false 0 6 := Classical.byContradiction (fun t => c867 h _x2 h8 h18 t h11 _x9 h13 h12)
  have h20 : ¬ p false 2 4 := fun t => c682 h h19 _x3 h10 t _x14 h0
  have h21 : p true 2 4 := Classical.byContradiction (fun t => c13 h h20 t)
  have h22 : ¬ p true 0 3 := fun t => c97 h t h5 h21 h3 h15 _x29
  have h23 : p true 0 6 := Classical.byContradiction (fun t => c9902 h t _x42 h21 h22 _x37 h9 h6 _x22 h3 h1 _x26)
  exact c447 h h23 h5 h21 h3 h15 h14
theorem c9920 (_x10 : p false 1 5) (_x37 : p true 3 4) (_x7 : p false 1 2) (_x21 : p false 5 6) (_x14 : p false 2 5) (_x12 : p false 2 3) (_x3 : p false 0 3) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 5 := Classical.byContradiction (fun t => c9809 h t _x39 _x26 _x29)
  have h1 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h3 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h3)
  have h5 : ¬ p false 0 6 := fun t => c354 h t _x3 _x12 _x7 _x10 _x21
  have h6 : ¬ p false 2 4 := fun t => c762 h _x10 _x7 t h4 h1 h0
  have h7 : p true 0 6 := Classical.byContradiction (fun t => c6 h h5 t)
  have h8 : ¬ p false 1 6 := fun t => c8818 h _x14 h1 _x10 h6 t h0 _x7 _x21 _x12
  have h9 : ¬ p true 1 6 := fun t => c621 h h7 _x26 h2 _x37 _x29 t
  exact c11 h h8 h9
theorem c9921 (_x42 : ¬ p true 5 6) (_x2 : ¬ p false 0 2) (_x1 : ¬ p false 0 1) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h0)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c9809 h t _x39 _x26 _x29)
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h5 : p false 0 3 := Classical.byContradiction (fun t => c9860 h t _x1 _x39 _x26 _x29)
  have h6 : ¬ p false 1 4 := fun t => c9898 h t _x1 _x39 _x26 _x29
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c9 h h6 t)
  have h8 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h9 : ¬ p true 2 3 := fun t => c83 h _x26 h8 t _x29 h7 h2
  have h10 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h9)
  have h11 : p false 2 5 := Classical.byContradiction (fun t => c9912 h t _x2 _x1 _x39 _x26 _x29)
  have h12 : ¬ p false 0 4 := fun t => c9913 h t h11 h10 h8 h7 h5 h4 h3 h2 h1
  have h13 : p true 0 4 := Classical.byContradiction (fun t => c4 h h12 t)
  have h14 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h15 : ¬ p true 2 5 := fun t => c9914 h t _x42 h13 h8 h7 h4 _x26 _x29
  have h16 : p false 1 2 := Classical.byContradiction (fun t => c9918 h t _x42 _x2 _x1 _x39 _x26 _x29)
  have h17 : p true 3 4 := Classical.byContradiction (fun t => c9919 h t h16 _x42 h11 _x2 h6 h5 h4 h3 _x26 _x29)
  have h18 : ¬ p true 1 2 := fun t => c71 h _x26 h8 t _x29 h17 h2
  have h19 : ¬ p false 1 5 := fun t => c9920 h t h17 h16 h14 h11 h10 h5 _x39 _x26 _x29
  have h20 : p true 1 5 := Classical.byContradiction (fun t => c10 h h19 t)
  have h21 : ¬ p true 2 4 := fun t => c95 h _x26 h8 t h17 _x29 h20
  have h22 : p true 0 6 := Classical.byContradiction (fun t => c1588 h h18 h9 h21 h15 t _x39 h0 _x42)
  have h23 : p true 1 6 := Classical.byContradiction (fun t => c1587 h h18 h9 h21 h15 t _x39 h0 _x42)
  exact c621 h h22 _x26 h2 h17 _x29 h23
theorem c9922 (_x28 : p true 1 2) (_x36 : ¬ p true 2 6) (_x42 : p true 5 6) (_x25 : p true 0 4) (_x14 : p false 2 5) (_x23 : p true 0 2) (_x30 : p true 1 4) (_x3 : p false 0 3) (_x17 : p false 3 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h1 : ¬ p true 3 5 := fun t => c7804 h _x23 h0 _x26 _x29 _x30 t
  have h2 : ¬ p true 2 3 := fun t => c83 h _x26 _x23 t _x29 _x30 h0
  have h3 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h3)
  have h5 : ¬ p true 3 4 := fun t => c71 h _x26 _x23 _x28 _x29 t h0
  have h6 : ¬ p true 0 6 := fun t => c431 h t _x23 _x28 _x30 h0 _x42
  have h7 : ¬ p true 1 6 := fun t => c441 h _x25 _x23 _x28 t _x42 h0
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h6)
  have h9 : p true 0 3 := Classical.byContradiction (fun t => c1746 h t h2 h5 h1 h6 h7 _x36 h3)
  have h10 : ¬ p false 2 4 := fun t => c690 h h8 _x3 _x17 _x14 t h4
  have h11 : ¬ p true 2 4 := fun t => c107 h _x26 h9 _x29 _x28 t h0
  exact c13 h h10 h11
theorem c9923 (_x37 : ¬ p true 3 4) (_x2 : ¬ p false 0 2) (_x1 : ¬ p false 0 1) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 5 := Classical.byContradiction (fun t => c9809 h t _x39 _x26 _x29)
  have h1 : p false 0 3 := Classical.byContradiction (fun t => c9860 h t _x1 _x39 _x26 _x29)
  have h2 : ¬ p false 1 4 := fun t => c9898 h t _x1 _x39 _x26 _x29
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c9 h h2 t)
  have h4 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h5 : p false 2 5 := Classical.byContradiction (fun t => c9912 h t _x2 _x1 _x39 _x26 _x29)
  have h6 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h6)
  have h8 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h9 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h10 : ¬ p true 2 3 := fun t => c83 h _x26 h4 t _x29 h3 h8
  have h11 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h10)
  have h12 : ¬ p false 0 4 := fun t => c9913 h t h5 h11 h4 h3 h1 h9 h0 h8 h7
  have h13 : p true 0 4 := Classical.byContradiction (fun t => c4 h h12 t)
  have h14 : p true 5 6 := Classical.byContradiction (fun t => c9921 h t _x2 _x1 _x39 _x26 _x29)
  have h15 : ¬ p true 2 6 := fun t => c401 h h4 h9 h3 h8 h14 t
  have h16 : ¬ p true 1 2 := fun t => c9922 h t h15 h14 h13 h5 h4 h3 h1 h0 _x26 _x29
  have h17 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h16)
  have h18 : ¬ p true 3 5 := fun t => c7804 h h4 h8 _x26 _x29 h3 t
  have h19 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h20 : ¬ p false 1 6 := fun t => c766 h t h17 h5 h0 h19 h7
  have h21 : p true 1 6 := Classical.byContradiction (fun t => c11 h h20 t)
  have h22 : ¬ p true 0 3 := fun t => c561 h h13 t _x29 h21 h14 h8
  have h23 : ¬ p true 2 4 := fun t => c429 h h4 h9 h21 h14 h8 t
  have h24 : ¬ p true 2 5 := fun t => c457 h h13 h4 t h14 h21 h3
  exact c1438 h h16 h23 h24 h15 h22 _x37 h18 _x39
theorem c9924 (_x2 : ¬ p false 0 2) (_x1 : ¬ p false 0 1) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 1 4 := fun t => c9898 h t _x1 _x39 _x26 _x29
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c9 h h0 t)
  have h2 : p false 0 3 := Classical.byContradiction (fun t => c9860 h t _x1 _x39 _x26 _x29)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c9809 h t _x39 _x26 _x29)
  have h5 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h6 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h6)
  have h8 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h9 : ¬ p true 2 3 := fun t => c83 h _x26 h8 t _x29 h1 h5
  have h10 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h9)
  have h11 : p false 2 5 := Classical.byContradiction (fun t => c9912 h t _x2 _x1 _x39 _x26 _x29)
  have h12 : ¬ p false 0 4 := fun t => c9913 h t h11 h10 h8 h1 h2 h3 h4 h5 h7
  have h13 : p true 0 4 := Classical.byContradiction (fun t => c4 h h12 t)
  have h14 : p true 5 6 := Classical.byContradiction (fun t => c9921 h t _x2 _x1 _x39 _x26 _x29)
  have h15 : ¬ p true 2 6 := fun t => c401 h h8 h3 h1 h5 h14 t
  have h16 : ¬ p true 1 2 := fun t => c9922 h t h15 h14 h13 h11 h8 h1 h2 h4 _x26 _x29
  have h17 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h16)
  have h18 : p true 3 4 := Classical.byContradiction (fun t => c9923 h t _x2 _x1 _x39 _x26 _x29)
  have h19 : ¬ p true 0 6 := fun t => c503 h t h3 _x29 h18 h5 h14
  have h20 : ¬ p true 1 6 := fun t => c597 h _x26 h13 h18 _x29 t h14
  have h21 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h19)
  have h22 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h20)
  exact c364 h h21 h2 h4 h11 h17 h22
theorem c9925 (_x42 : ¬ p true 5 6) (_x35 : p true 2 5) (_x2 : p false 0 2) (_x30 : p true 1 4) (_x3 : p false 0 3) (_x22 : p true 0 1) (_x17 : p false 3 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h1 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h1)
  have h3 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h4 : ¬ p false 2 4 := fun t => c644 h _x3 _x2 t h2 h3 _x17
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c13 h h4 t)
  have h6 : ¬ p true 2 3 := fun t => c35 h _x26 _x22 _x29 t h5 h0
  have h7 : ¬ p true 0 3 := fun t => c111 h _x26 t _x29 _x30 h5 _x35
  have h8 : ¬ p true 3 4 := fun t => c39 h _x26 _x22 _x29 t h5 _x35
  have h9 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h6)
  have h10 : ¬ p false 0 4 := fun t => c628 h t _x2 h9 _x17 h3 h2
  have h11 : p true 0 4 := Classical.byContradiction (fun t => c4 h h10 t)
  have h12 : ¬ p true 3 5 := fun t => c43 h h11 _x22 _x29 t _x35 h5
  have h13 : p true 0 6 := Classical.byContradiction (fun t => c9906 h t _x42 h11 h7 h8 _x35 h12 h6 _x30 h1 _x26)
  have h14 : ¬ p true 2 6 := fun t => c399 h h13 _x22 _x30 h0 _x35 t
  have h15 : ¬ p true 1 6 := fun t => c497 h h13 _x26 _x35 h5 _x30 t
  exact c1742 h h7 h6 h8 h12 h15 h14 h1 _x42
theorem c9926 (_x33 : p true 2 3) (_x14 : ¬ p false 2 5) (_x1 : ¬ p false 0 1) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 5 := Classical.byContradiction (fun t => c9809 h t _x39 _x26 _x29)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p false 0 3 := Classical.byContradiction (fun t => c9860 h t _x1 _x39 _x26 _x29)
  have h3 : ¬ p false 1 4 := fun t => c9898 h t _x1 _x39 _x26 _x29
  have h4 : p true 1 4 := Classical.byContradiction (fun t => c9 h h3 t)
  have h5 : p false 0 2 := Classical.byContradiction (fun t => c9924 h t _x1 _x39 _x26 _x29)
  have h6 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h7 : p true 5 6 := Classical.byContradiction (fun t => c9925 h t h6 h5 h4 h2 h1 h0 _x26 _x29)
  have h8 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h9 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h10 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h11 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h10)
  have h12 : ¬ p true 2 4 := fun t => c35 h _x26 h1 _x29 _x33 t h9
  have h13 : ¬ p true 0 4 := fun t => c37 h t h1 _x29 _x33 h6 h9
  have h14 : ¬ p true 2 6 := fun t => c801 h h4 _x29 _x33 t h7 h9
  have h15 : ¬ p true 3 4 := fun t => c51 h _x26 h1 h4 t _x33 h6
  have h16 : ¬ p true 0 6 := fun t => c275 h t h1 _x29 _x33 h6 h7
  have h17 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h12)
  have h18 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h13)
  have h19 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h14)
  have h20 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h15)
  have h21 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h16)
  have h22 : ¬ p false 0 5 := fun t => c642 h t h5 h17 h11 h8 h0
  have h23 : ¬ p false 5 6 := fun t => c644 h h2 h5 h17 h11 t h0
  have h24 : ¬ p false 4 5 := fun t => c664 h h2 h5 h19 h11 t h0
  have h25 : p false 1 6 := Classical.byContradiction (fun t => c8278 h t h3 _x14 h22 h23 h17 h21 _x1 h8 h24 h18)
  have h26 : ¬ p false 1 2 := fun t => c200 h h2 h5 t h25 h11 h20
  have h27 : ¬ p true 1 2 := fun t => c8281 h h17 h25 h21 h2 h5 h19 h8 h24 t h18 _x29
  exact c7 h h26 h27
theorem c9928 (_x6 : p false 0 6) (_x13 : p false 2 4) (_x7 : ¬ p false 1 2) (_x4 : p false 0 4) (_x12 : p false 2 3) (_x14 : ¬ p false 2 5) (_x2 : p false 0 2) (_x9 : ¬ p false 1 4) (_x1 : ¬ p false 0 1) (_x17 : p false 3 5) (_x18 : p false 3 6) (_x20 : p false 4 6) : False := by
  have h0 : ¬ p false 0 5 := fun t => c642 h t _x2 _x13 _x20 _x18 _x17
  have h1 : ¬ p false 5 6 := fun t => c628 h _x4 _x2 _x12 _x17 t _x20
  have h2 : ¬ p false 4 5 := fun t => c626 h _x6 _x2 _x12 _x17 t _x20
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c5364 h _x14 t _x1 h2 _x9 _x13 _x20 _x6 h1 _x7 _x12)
  have h4 : p false 1 6 := Classical.byContradiction (fun t => c8278 h t _x9 _x14 h0 h1 _x13 _x6 _x1 _x18 h2 _x4)
  exact c204 h _x4 _x2 _x12 h3 h4 _x20
theorem c9929 (_x13 : p false 2 4) (_x7 : ¬ p false 1 2) (_x16 : p false 3 4) (_x4 : p false 0 4) (_x12 : p false 2 3) (_x14 : ¬ p false 2 5) (_x2 : p false 0 2) (_x9 : ¬ p false 1 4) (_x3 : p false 0 3) (_x1 : ¬ p false 0 1) (_x17 : p false 3 5) (_x18 : p false 3 6) (_x40 : p true 4 5) (_x20 : p false 4 6) : False := by
  have h0 : ¬ p false 5 6 := fun t => c628 h _x4 _x2 _x12 _x17 t _x20
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h4 : ¬ p false 0 5 := fun t => c642 h t _x2 _x13 _x20 _x18 _x17
  have h5 : ¬ p false 0 6 := fun t => c9928 h t _x13 _x7 _x4 _x12 _x14 _x2 _x9 _x1 _x17 _x18 _x20
  have h6 : p true 0 6 := Classical.byContradiction (fun t => c6 h h5 t)
  have h7 : ¬ p true 2 6 := fun t => c399 h h6 h3 h2 _x40 h1 t
  have h8 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h7)
  have h9 : ¬ p false 4 5 := fun t => c664 h _x3 _x2 h8 _x20 t _x17
  have h10 : ¬ p false 1 3 := fun t => c6893 h _x4 _x7 _x14 _x9 t h9 _x17 h4 h8 _x2 _x1 _x16
  exact c1334 h _x1 _x7 h10 _x9 h4 _x14 h9 h0
theorem c9930 (_x7 : ¬ p false 1 2) (_x16 : p false 3 4) (_x4 : p false 0 4) (_x12 : p false 2 3) (_x42 : p true 5 6) (_x14 : ¬ p false 2 5) (_x2 : p false 0 2) (_x9 : ¬ p false 1 4) (_x3 : p false 0 3) (_x1 : ¬ p false 0 1) (_x17 : p false 3 5) (_x18 : p false 3 6) (_x40 : p true 4 5) (_x20 : p false 4 6) (_x26 : p true 0 5) : False := by
  have h0 : ¬ p false 5 6 := fun t => c628 h _x4 _x2 _x12 _x17 t _x20
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : ¬ p false 2 4 := fun t => c9929 h t _x7 _x16 _x4 _x12 _x14 _x2 _x9 _x3 _x1 _x17 _x18 _x40 _x20
  have h4 : p true 2 4 := Classical.byContradiction (fun t => c13 h h3 t)
  have h5 : ¬ p true 2 6 := fun t => c397 h _x26 h2 h1 h4 t _x42
  have h6 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h5)
  have h7 : ¬ p false 4 5 := fun t => c664 h _x3 _x2 h6 _x20 t _x17
  have h8 : ¬ p false 0 5 := fun t => c662 h t _x2 h6 _x20 _x16 _x17
  have h9 : ¬ p false 1 3 := fun t => c6893 h _x4 _x7 _x14 _x9 t h7 _x17 h8 h6 _x2 _x1 _x16
  exact c1334 h _x1 _x7 h9 _x9 h8 _x14 h7 h0
end A5.SevenCert
