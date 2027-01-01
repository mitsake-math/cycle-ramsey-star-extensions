import A5Seven058
namespace A5.SevenCert
variable {p : Coloring} (h : Bad p)
include h
theorem c12783 (_x32 : p true 1 6) (_x1 : ¬ p false 0 1) (_x25 : ¬ p true 0 4) (_x21 : p false 5 6) (_x19 : ¬ p false 4 5) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x2 : p false 0 2) (_x16 : p false 3 4) (_x20 : p false 4 6) (_x7 : ¬ p false 1 2) (_x8 : p false 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h3 : ¬ p false 1 5 := fun t => c594 h h1 h2 _x16 _x8 t _x21
  have h4 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h5 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h6 : ¬ p true 1 4 := fun t => c12781 h t _x32 _x1 _x25 _x21 _x19 _x12 _x14 _x2 _x16 _x20 _x7 _x8 _x27
  have h7 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h6)
  have h8 : ¬ p false 3 5 := fun t => c586 h h1 h2 h7 _x8 t _x21
  have h9 : p true 3 5 := Classical.byContradiction (fun t => c17 h h8 t)
  have h10 : ¬ p false 2 6 := fun t => c12782 h t h8 h7 _x1 h3 h2 _x12 _x2 _x16 _x20 _x7 _x8
  have h11 : p true 2 6 := Classical.byContradiction (fun t => c15 h h10 t)
  have h12 : ¬ p true 0 3 := fun t => c301 h t h0 _x32 h11 h5 h9
  have h13 : ¬ p true 0 5 := fun t => c299 h t h0 _x32 h11 h4 h9
  have h14 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h12)
  have h15 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h13)
  exact c552 h h15 h14 _x8 h7 _x20 _x21
theorem c12784 (_x1 : ¬ p false 0 1) (_x19 : ¬ p false 4 5) (_x2 : p false 0 2) (_x37 : ¬ p true 3 4) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c12770 h t _x19 _x2 _x37 _x7 _x29 _x27)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : ¬ p true 0 4 := fun t => c12779 h t _x19 _x2 _x37 _x7 _x29 _x27
  have h5 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h4)
  have h6 : ¬ p false 1 5 := fun t => c594 h h1 h5 h2 h3 t h0
  have h7 : p true 1 5 := Classical.byContradiction (fun t => c10 h h6 t)
  have h8 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h9 : ¬ p false 2 3 := fun t => c12753 h t _x2 _x37 _x7 _x29 _x27
  have h10 : p true 2 3 := Classical.byContradiction (fun t => c12 h h9 t)
  have h11 : ¬ p false 2 5 := fun t => c12720 h t _x2 _x37 _x7 _x29 _x27
  have h12 : p true 2 5 := Classical.byContradiction (fun t => c14 h h11 t)
  have h13 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 _x27)
  have h14 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h15 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h16 : ¬ p true 1 6 := fun t => c12783 h t _x1 h4 h0 _x19 h9 h11 _x2 h2 h13 _x7 h3 _x27
  have h17 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h16)
  have h18 : ¬ p false 2 4 := fun t => c214 h h1 _x2 t h2 h3 h17
  have h19 : ¬ p false 2 6 := fun t => c218 h h5 _x2 t h17 h3 h2
  have h20 : ¬ p false 0 5 := fun t => c596 h t h5 h2 h3 h17 h0
  have h21 : p true 2 4 := Classical.byContradiction (fun t => c13 h h18 t)
  have h22 : p true 2 6 := Classical.byContradiction (fun t => c15 h h19 t)
  have h23 : p true 0 5 := Classical.byContradiction (fun t => c5 h h20 t)
  have h24 : p false 3 5 := Classical.byContradiction (fun t => c1516 h _x7 h9 h18 h19 h20 h6 t _x19)
  have h25 : ¬ p true 0 3 := fun t => c67 h t h15 h7 h8 h21 h10
  have h26 : ¬ p true 4 6 := fun t => c12095 h h17 h12 h5 h23 h10 h24 h7 h15 t h14 _x29 _x27
  have h27 : ¬ p false 1 4 := fun t => c586 h h1 h5 t h3 h24 h0
  have h28 : p true 1 4 := Classical.byContradiction (fun t => c9 h h27 t)
  have h29 : ¬ p true 3 5 := fun t => c47 h h23 h15 h28 h21 h10 t
  have h30 : ¬ p true 5 6 := fun t => c397 h h23 h15 h28 h21 h22 t
  exact c1749 h h25 _x29 _x37 h29 _x27 h16 h26 h30
theorem c12785 (_x19 : ¬ p false 4 5) (_x2 : p false 0 2) (_x37 : ¬ p true 3 4) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : ¬ p false 2 3 := fun t => c12753 h t _x2 _x37 _x7 _x29 _x27
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c12 h h0 t)
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 _x27)
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h6 : p false 5 6 := Classical.byContradiction (fun t => c12770 h t _x19 _x2 _x37 _x7 _x29 _x27)
  have h7 : ¬ p true 0 4 := fun t => c12779 h t _x19 _x2 _x37 _x7 _x29 _x27
  have h8 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h7)
  have h9 : ¬ p false 1 5 := fun t => c594 h h5 h8 h2 h4 t h6
  have h10 : p true 1 5 := Classical.byContradiction (fun t => c10 h h9 t)
  have h11 : p false 0 1 := Classical.byContradiction (fun t => c12784 h t _x19 _x2 _x37 _x7 _x29 _x27)
  have h12 : ¬ p false 2 6 := fun t => c160 h _x2 h11 h4 h2 h3 t
  have h13 : ¬ p false 0 5 := fun t => c504 h t h11 h4 h2 h3 h6
  have h14 : ¬ p false 0 3 := fun t => c4881 h h8 t h11 _x2
  have h15 : ¬ p false 3 5 := fun t => c508 h h8 h11 h4 t h6 h3
  have h16 : p true 2 6 := Classical.byContradiction (fun t => c15 h h12 t)
  have h17 : p true 0 5 := Classical.byContradiction (fun t => c5 h h13 t)
  have h18 : p true 0 3 := Classical.byContradiction (fun t => c3 h h14 t)
  have h19 : p false 2 4 := Classical.byContradiction (fun t => c1516 h _x7 h0 t h12 h13 h9 h15 _x19)
  have h20 : ¬ p true 1 6 := fun t => c361 h h17 h18 h1 h16 t h10
  have h21 : ¬ p false 1 6 := fun t => c214 h h5 _x2 h19 h2 h4 t
  exact c11 h h21 h20
theorem c12786 (_x15 : p false 2 6) (_x3 : p false 0 3) (_x32 : p true 1 6) (_x1 : ¬ p false 0 1) (_x25 : p true 0 4) (_x21 : ¬ p false 5 6) (_x19 : p false 4 5) (_x14 : ¬ p false 2 5) (_x2 : p false 0 2) (_x37 : ¬ p true 3 4) (_x20 : p false 4 6) (_x7 : ¬ p false 1 2) (_x8 : p false 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h2 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h5 : ¬ p true 2 4 := fun t => c427 h _x25 h3 _x32 h2 h4 t
  have h6 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h5)
  have h7 : ¬ p false 1 6 := fun t => c214 h h0 _x2 h6 h1 _x8 t
  have h8 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h9 : ¬ p false 1 4 := fun t => c224 h _x3 _x2 _x15 _x20 t _x8
  have h10 : ¬ p false 3 5 := fun t => c694 h h0 _x3 t _x19 h6 _x15
  have h11 : p true 1 4 := Classical.byContradiction (fun t => c9 h h9 t)
  have h12 : p false 0 5 := Classical.byContradiction (fun t => c1325 h _x1 _x7 h9 h7 t _x14 h10 _x21)
  have h13 : p true 3 5 := Classical.byContradiction (fun t => c17 h h10 t)
  have h14 : ¬ p false 3 6 := fun t => c658 h h12 _x2 _x15 t h1 _x19
  have h15 : ¬ p true 3 6 := fun t => c12737 h _x32 h2 h13 h3 t _x25 h11 h4 _x37 h8 _x27
  exact c18 h h14 h15
theorem c12787 (_x30 : p true 1 4) (_x40 : ¬ p true 4 5) (_x36 : p true 2 6) (_x24 : ¬ p true 0 3) (_x34 : ¬ p true 2 4) (_x32 : p true 1 6) (_x41 : ¬ p true 4 6) (_x25 : p true 0 4) (_x42 : p true 5 6) (_x35 : p true 2 5) (_x37 : ¬ p true 3 4) (_x27 : ¬ p true 0 6) : False := by
  have h0 : ¬ p true 0 2 := fun t => c457 h _x25 t _x35 _x42 _x32 _x30
  have h1 : ¬ p true 0 5 := fun t => c473 h t _x25 _x30 _x32 _x36 _x35
  exact c1037 h h0 _x24 h1 _x27 _x34 _x37 _x40 _x41
theorem c12788 (_x32 : p true 1 6) (_x1 : ¬ p false 0 1) (_x25 : p true 0 4) (_x21 : ¬ p false 5 6) (_x19 : p false 4 5) (_x33 : p true 2 3) (_x14 : ¬ p false 2 5) (_x2 : p false 0 2) (_x37 : ¬ p true 3 4) (_x20 : p false 4 6) (_x7 : ¬ p false 1 2) (_x8 : p false 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h4 : ¬ p true 4 6 := fun t => c389 h _x25 h3 h2 h1 h0 t
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h6 : ¬ p true 2 4 := fun t => c427 h _x25 h3 _x32 h0 h1 t
  have h7 : ¬ p true 0 3 := fun t => c307 h t h3 _x32 h0 h1 _x33
  have h8 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h6)
  have h9 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h7)
  have h10 : ¬ p false 1 5 := fun t => c96 h h9 _x2 h8 _x19 t _x8
  have h11 : p true 1 5 := Classical.byContradiction (fun t => c10 h h10 t)
  have h12 : ¬ p false 2 6 := fun t => c12786 h t h9 _x32 _x1 _x25 _x21 _x19 _x14 _x2 _x37 _x20 _x7 _x8 _x27
  have h13 : p true 2 6 := Classical.byContradiction (fun t => c15 h h12 t)
  have h14 : ¬ p true 4 5 := fun t => c393 h _x25 h3 h2 h13 h0 t
  have h15 : ¬ p true 1 4 := fun t => c12787 h t h14 h13 h7 h6 _x32 h4 _x25 h0 h1 _x37 _x27
  have h16 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h15)
  have h17 : ¬ p false 3 6 := fun t => c210 h h5 _x2 h8 h16 _x8 t
  have h18 : p true 3 6 := Classical.byContradiction (fun t => c18 h h17 t)
  have h19 : ¬ p true 0 5 := fun t => c265 h t h3 h2 _x33 h18 h0
  have h20 : ¬ p true 0 2 := fun t => c297 h t h3 h11 h0 h18 _x33
  exact c1037 h h20 h7 h19 _x27 h6 _x37 h14 h4
theorem c12789 (_x15 : p false 2 6) (_x11 : p false 1 6) (_x1 : ¬ p false 0 1) (_x25 : p true 0 4) (_x19 : p false 4 5) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x2 : p false 0 2) (_x16 : p false 3 4) (_x20 : p false 4 6) (_x7 : ¬ p false 1 2) (_x8 : p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p false 2 4 := fun t => c214 h _x6 _x2 t _x16 _x8 _x11
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c13 h h0 t)
  have h2 : ¬ p false 0 5 := fun t => c620 h _x6 t _x19 _x16 _x8 _x11
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h4 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h5 : ¬ p false 0 4 := fun t => c218 h t _x2 _x15 _x11 _x8 _x16
  have h6 : p false 0 3 := Classical.byContradiction (fun t => c936 h _x1 t h5 h2 _x7 _x12 h0 _x14)
  have h7 : ¬ p false 1 5 := fun t => c566 h _x6 h6 _x16 _x19 t _x11
  have h8 : ¬ p false 3 5 := fun t => c664 h h6 _x2 _x15 _x20 _x19 t
  have h9 : p true 1 5 := Classical.byContradiction (fun t => c10 h h7 t)
  have h10 : p true 3 5 := Classical.byContradiction (fun t => c17 h h8 t)
  exact c63 h _x25 h3 h9 h10 h4 h1
theorem c12790 (_x1 : ¬ p false 0 1) (_x25 : p true 0 4) (_x21 : ¬ p false 5 6) (_x19 : p false 4 5) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x2 : p false 0 2) (_x37 : ¬ p true 3 4) (_x20 : p false 4 6) (_x7 : ¬ p false 1 2) (_x8 : p false 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h5 : ¬ p true 1 6 := fun t => c12788 h t _x1 _x25 _x21 _x19 h1 _x14 _x2 _x37 _x20 _x7 _x8 _x27
  have h6 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h5)
  have h7 : ¬ p false 2 4 := fun t => c214 h h3 _x2 t h2 _x8 h6
  have h8 : ¬ p false 0 5 := fun t => c620 h h3 t _x19 h2 _x8 h6
  have h9 : p true 2 4 := Classical.byContradiction (fun t => c13 h h7 t)
  have h10 : p true 0 5 := Classical.byContradiction (fun t => c5 h h8 t)
  have h11 : ¬ p true 3 6 := fun t => c709 h h10 _x25 h9 h1 t h0
  have h12 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h11)
  have h13 : ¬ p false 2 6 := fun t => c12789 h t h6 _x1 _x25 _x19 _x12 _x14 _x2 h2 _x20 _x7 _x8 h3
  have h14 : p true 2 6 := Classical.byContradiction (fun t => c15 h h13 t)
  have h15 : ¬ p true 1 5 := fun t => c415 h _x25 h4 t h0 h14 h9
  have h16 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h15)
  have h17 : ¬ p false 0 3 := fun t => c554 h h3 t _x8 h16 _x19 _x20
  have h18 : ¬ p false 0 4 := fun t => c602 h h3 t _x19 h16 _x8 h12
  exact c934 h _x1 h17 h18 h8 _x7 _x12 _x14 h13
theorem c12791 (_x22 : p true 0 1) (_x32 : p true 1 6) (_x38 : p true 3 5) (_x36 : p true 2 6) (_x25 : p true 0 4) (_x42 : p true 5 6) (_x33 : p true 2 3) (_x35 : p true 2 5) (_x37 : ¬ p true 3 4) (_x28 : p true 1 2) (_x27 : ¬ p true 0 6) : False := by
  have h0 : ¬ p true 4 6 := fun t => c389 h _x25 _x22 _x28 _x35 _x42 t
  have h1 : ¬ p true 4 5 := fun t => c393 h _x25 _x22 _x28 _x36 _x42 t
  have h2 : ¬ p true 0 3 := fun t => c273 h t _x22 _x28 _x36 _x42 _x38
  have h3 : ¬ p true 2 4 := fun t => c427 h _x25 _x22 _x32 _x42 _x35 t
  have h4 : ¬ p true 0 5 := fun t => c299 h t _x22 _x32 _x36 _x33 _x38
  have h5 : ¬ p true 0 2 := fun t => c309 h t _x22 _x32 _x42 _x38 _x33
  exact c1037 h h5 h2 h4 _x27 h3 _x37 h1 h0
theorem c12792 (_x30 : p true 1 4) (_x32 : p true 1 6) (_x38 : p true 3 5) (_x36 : p true 2 6) (_x25 : p true 0 4) (_x42 : p true 5 6) (_x33 : p true 2 3) (_x35 : p true 2 5) (_x37 : ¬ p true 3 4) (_x28 : p true 1 2) (_x27 : ¬ p true 0 6) : False := by
  have h0 : ¬ p true 0 1 := fun t => c12791 h t _x32 _x38 _x36 _x25 _x42 _x33 _x35 _x37 _x28 _x27
  have h1 : ¬ p true 0 3 := fun t => c241 h _x25 t _x33 _x36 _x32 _x30
  have h2 : ¬ p true 0 2 := fun t => c457 h _x25 t _x35 _x42 _x32 _x30
  have h3 : ¬ p true 4 5 := fun t => c845 h _x32 _x30 t _x38 _x33 _x36
  have h4 : ¬ p true 4 6 := fun t => c749 h _x30 _x28 _x33 _x38 _x42 t
  have h5 : ¬ p true 2 4 := fun t => c827 h _x32 _x30 t _x33 _x38 _x42
  exact c1052 h h0 h2 h1 _x27 h5 _x37 h3 h4
theorem c12793 (_x26 : p true 0 5) (_x31 : p true 1 5) (_x24 : ¬ p true 0 3) (_x30 : ¬ p true 1 4) (_x22 : ¬ p true 0 1) (_x32 : p true 1 6) (_x38 : p true 3 5) (_x1 : p false 0 1) (_x25 : p true 0 4) (_x42 : p true 5 6) (_x35 : p true 2 5) (_x2 : p false 0 2) (_x37 : ¬ p true 3 4) (_x20 : p false 4 6) (_x28 : p true 1 2) (_x8 : p false 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h1 : ¬ p false 2 6 := fun t => c160 h _x2 _x1 _x8 h0 _x20 t
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h h1 t)
  have h3 : ¬ p true 2 4 := fun t => c481 h _x26 _x25 t h2 _x32 _x31
  have h4 : p true 0 2 := Classical.byContradiction (fun t => c12765 h _x26 _x30 t _x32 _x24 _x22 _x25 _x42 _x35 _x37 _x28 _x27)
  have h5 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h3)
  have h6 : ¬ p true 3 6 := fun t => c319 h _x26 h4 _x28 _x32 t _x38
  have h7 : ¬ p false 3 6 := fun t => c164 h _x2 _x1 _x8 t _x20 h5
  exact c18 h h7 h6
theorem c12794 (_x34 : ¬ p true 2 4) (_x26 : ¬ p true 0 5) (_x24 : ¬ p true 0 3) (_x30 : ¬ p true 1 4) (_x22 : ¬ p true 0 1) (_x32 : p true 1 6) (_x38 : p true 3 5) (_x33 : p true 2 3) (_x37 : ¬ p true 3 4) (_x28 : p true 1 2) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 4 6 := Classical.byContradiction (fun t => c1045 h _x22 _x24 _x26 _x27 _x30 _x34 _x37 t)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c1046 h _x22 _x24 _x26 _x27 _x30 _x34 _x37 t)
  exact c747 h _x32 _x28 _x33 _x38 h1 h0
theorem c12795 (_x24 : ¬ p true 0 3) (_x32 : p true 1 6) (_x1 : p false 0 1) (_x25 : p true 0 4) (_x42 : p true 5 6) (_x19 : p false 4 5) (_x33 : p true 2 3) (_x35 : p true 2 5) (_x2 : p false 0 2) (_x37 : ¬ p true 3 4) (_x20 : p false 4 6) (_x28 : p true 1 2) (_x8 : p false 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h1 : ¬ p false 2 6 := fun t => c160 h _x2 _x1 _x8 h0 _x20 t
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h h1 t)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h4 : ¬ p false 3 5 := fun t => c506 h h3 _x1 _x8 t _x19 _x20
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17 h h4 t)
  have h6 : ¬ p true 1 4 := fun t => c12792 h t _x32 h5 h2 _x25 _x42 _x33 _x35 _x37 _x28 _x27
  have h7 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h6)
  have h8 : ¬ p true 0 1 := fun t => c12791 h t _x32 h5 h2 _x25 _x42 _x33 _x35 _x37 _x28 _x27
  have h9 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h10 : ¬ p false 1 5 := fun t => c554 h h3 h9 _x8 t _x19 _x20
  have h11 : p true 1 5 := Classical.byContradiction (fun t => c10 h h10 t)
  have h12 : ¬ p true 0 5 := fun t => c12793 h t h11 _x24 h6 h8 _x32 h5 _x1 _x25 _x42 _x35 _x2 _x37 _x20 _x28 _x8 _x27
  have h13 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h12)
  have h14 : ¬ p false 3 6 := fun t => c618 h h3 h13 _x19 h7 _x8 t
  have h15 : p true 3 6 := Classical.byContradiction (fun t => c18 h h14 t)
  have h16 : p true 2 4 := Classical.byContradiction (fun t => c12794 h t h12 _x24 h6 h8 _x32 h5 _x33 _x37 _x28 _x27)
  have h17 : ¬ p true 4 5 := fun t => c859 h _x32 h11 t h16 _x33 h15
  have h18 : ¬ p true 4 6 := fun t => c855 h _x32 h11 h5 _x33 h16 t
  exact c1043 h h8 _x24 h12 _x27 h6 _x37 h17 h18
theorem c12796 (_x32 : p true 1 6) (_x1 : p false 0 1) (_x25 : p true 0 4) (_x42 : p true 5 6) (_x19 : p false 4 5) (_x33 : p true 2 3) (_x35 : p true 2 5) (_x2 : p false 0 2) (_x37 : ¬ p true 3 4) (_x20 : p false 4 6) (_x28 : p true 1 2) (_x8 : p false 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h1 : ¬ p false 3 5 := fun t => c506 h h0 _x1 _x8 t _x19 _x20
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h h1 t)
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h4 : ¬ p false 2 6 := fun t => c160 h _x2 _x1 _x8 h3 _x20 t
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c15 h h4 t)
  have h6 : ¬ p true 1 4 := fun t => c12792 h t _x32 h2 h5 _x25 _x42 _x33 _x35 _x37 _x28 _x27
  have h7 : p true 0 3 := Classical.byContradiction (fun t => c12795 h t _x32 _x1 _x25 _x42 _x19 _x33 _x35 _x2 _x37 _x20 _x28 _x8 _x27)
  have h8 : ¬ p true 4 6 := fun t => c677 h _x25 h7 _x33 _x35 _x42 t
  have h9 : ¬ p true 4 5 := fun t => c681 h _x25 h7 _x33 h5 _x42 t
  have h10 : ¬ p true 0 5 := fun t => c357 h t h7 _x33 _x28 _x32 _x42
  have h11 : ¬ p true 0 2 := fun t => c321 h h7 t _x28 _x32 _x42 h2
  exact c11077 h _x37 h9 h6 h8 _x42 h11 h2 h5 _x28 _x27 h10
theorem c12797 (_x25 : p true 0 4) (_x21 : ¬ p false 5 6) (_x19 : p false 4 5) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x2 : p false 0 2) (_x37 : ¬ p true 3 4) (_x20 : p false 4 6) (_x7 : ¬ p false 1 2) (_x8 : p false 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h6 : p false 0 1 := Classical.byContradiction (fun t => c12790 h t _x25 _x21 _x19 _x12 _x14 _x2 _x37 _x20 _x7 _x8 _x27)
  have h7 : ¬ p false 2 6 := fun t => c160 h _x2 h6 _x8 h3 _x20 t
  have h8 : ¬ p false 3 5 := fun t => c506 h h5 h6 _x8 t _x19 _x20
  have h9 : ¬ p true 1 6 := fun t => c12796 h t h6 _x25 h0 _x19 h1 h2 _x2 _x37 _x20 h4 _x8 _x27
  have h10 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h9)
  have h11 : ¬ p false 2 4 := fun t => c214 h h5 _x2 t h3 _x8 h10
  have h12 : ¬ p false 0 5 := fun t => c620 h h5 t _x19 h3 _x8 h10
  have h13 : p true 2 4 := Classical.byContradiction (fun t => c13 h h11 t)
  have h14 : p true 0 5 := Classical.byContradiction (fun t => c5 h h12 t)
  have h15 : p false 1 5 := Classical.byContradiction (fun t => c1515 h _x7 _x12 h11 h7 h12 t h8 _x21)
  have h16 : ¬ p true 3 6 := fun t => c709 h h14 _x25 h13 h1 t h0
  have h17 : ¬ p false 3 6 := fun t => c530 h h5 h6 h15 _x19 h3 t
  exact c18 h h17 h16
theorem c12798 (_x15 : p false 2 6) (_x32 : p true 1 6) (_x1 : ¬ p false 0 1) (_x21 : ¬ p false 5 6) (_x19 : p false 4 5) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x2 : p false 0 2) (_x37 : ¬ p true 3 4) (_x20 : p false 4 6) (_x7 : ¬ p false 1 2) (_x8 : p false 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h5 : ¬ p true 0 3 := fun t => c307 h t h1 _x32 h2 h4 h3
  have h6 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h5)
  have h7 : ¬ p false 1 5 := fun t => c554 h h0 h6 _x8 t _x19 _x20
  have h8 : ¬ p true 0 4 := fun t => c12797 h t _x21 _x19 _x12 _x14 _x2 _x37 _x20 _x7 _x8 _x27
  have h9 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h8)
  have h10 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h11 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h12 : ¬ p false 1 6 := fun t => c218 h h9 _x2 _x15 t _x8 h10
  have h13 : ¬ p false 1 4 := fun t => c224 h h6 _x2 _x15 _x20 t _x8
  have h14 : ¬ p false 3 5 := fun t => c664 h h6 _x2 _x15 _x20 _x19 t
  have h15 : p true 1 4 := Classical.byContradiction (fun t => c9 h h13 t)
  have h16 : p false 0 5 := Classical.byContradiction (fun t => c1325 h _x1 _x7 h13 h12 t _x14 h14 _x21)
  have h17 : p true 3 5 := Classical.byContradiction (fun t => c17 h h14 t)
  have h18 : ¬ p true 4 6 := fun t => c12084 h h4 _x12 h9 h14 h7 _x1 t _x7 _x8 _x27
  have h19 : ¬ p true 2 4 := fun t => c827 h _x32 h15 t h3 h17 h2
  have h20 : ¬ p false 3 6 := fun t => c658 h h16 _x2 _x15 t h10 _x19
  have h21 : ¬ p true 0 2 := fun t => c309 h t h1 _x32 h2 h17 h3
  have h22 : p true 3 6 := Classical.byContradiction (fun t => c18 h h20 t)
  have h23 : ¬ p true 4 5 := fun t => c843 h _x32 h15 t h4 h3 h22
  have h24 : ¬ p true 0 5 := fun t => c265 h t h1 h11 h3 h22 h2
  exact c1037 h h21 h5 h24 _x27 h19 _x37 h23 h18
theorem c12799 (_x26 : p true 0 5) (_x15 : ¬ p false 2 6) (_x32 : p true 1 6) (_x1 : ¬ p false 0 1) (_x25 : ¬ p true 0 4) (_x42 : p true 5 6) (_x19 : p false 4 5) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x2 : p false 0 2) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 _x27)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h5 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h6 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h7 : ¬ p true 0 3 := fun t => c307 h t h4 _x32 _x42 h6 h5
  have h8 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h7)
  have h9 : ¬ p false 1 5 := fun t => c554 h h1 h8 h3 t _x19 h2
  have h10 : p true 1 5 := Classical.byContradiction (fun t => c10 h h9 t)
  have h11 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h12 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h13 : ¬ p true 3 6 := fun t => c265 h _x26 h4 h12 h5 t _x42
  have h14 : ¬ p true 3 5 := fun t => c299 h _x26 h4 _x32 h0 h5 t
  have h15 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h13)
  have h16 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h14)
  have h17 : ¬ p false 2 4 := fun t => c638 h h1 _x2 t _x19 h16 h15
  have h18 : ¬ p false 1 6 := fun t => c604 h h1 h11 _x19 h16 h3 t
  have h19 : ¬ p false 0 5 := fun t => c11949 h h18 h9 _x12 h2 _x15 _x1 _x14 h16 h17 h1 t
  have h20 : p true 2 4 := Classical.byContradiction (fun t => c13 h h17 t)
  have h21 : ¬ p true 4 6 := fun t => c12103 h h11 h19 h5 h16 h10 _x1 t _x7 _x29 _x27
  have h22 : ¬ p true 4 5 := fun t => c419 h _x26 h4 _x32 h0 h20 t
  have h23 : ¬ p true 1 4 := fun t => c397 h _x26 h4 t h20 h0 _x42
  exact c1649 h h7 _x29 h14 h13 _x25 h23 h22 h21
theorem c12800 (_x39 : p true 3 6) (_x30 : p true 1 4) (_x26 : ¬ p true 0 5) (_x31 : p true 1 5) (_x32 : p true 1 6) (_x22 : p true 0 1) (_x42 : p true 5 6) (_x33 : p true 2 3) (_x35 : p true 2 5) (_x37 : ¬ p true 3 4) (_x27 : ¬ p true 0 6) : False := by
  have h0 : ¬ p true 0 3 := fun t => c307 h t _x22 _x32 _x42 _x35 _x33
  have h1 : ¬ p true 2 4 := fun t => c829 h _x31 _x30 t _x33 _x39 _x42
  have h2 : ¬ p true 4 5 := fun t => c843 h _x32 _x30 t _x35 _x33 _x39
  have h3 : ¬ p true 4 6 := fun t => c849 h _x31 _x30 t _x39 _x33 _x35
  have h4 : ¬ p true 0 2 := fun t => c297 h t _x22 _x31 _x42 _x39 _x33
  exact c1037 h h4 h0 _x26 _x27 h1 _x37 h2 h3
theorem c12801 (_x30 : p true 1 4) (_x26 : ¬ p true 0 5) (_x32 : p true 1 6) (_x1 : ¬ p false 0 1) (_x21 : ¬ p false 5 6) (_x19 : p false 4 5) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x2 : p false 0 2) (_x37 : ¬ p true 3 4) (_x20 : p false 4 6) (_x7 : ¬ p false 1 2) (_x8 : p false 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h3 : ¬ p false 1 6 := fun t => c620 h h1 h2 _x19 h0 _x8 t
  have h4 : ¬ p false 2 6 := fun t => c12798 h t _x32 _x1 _x21 _x19 _x12 _x14 _x2 _x37 _x20 _x7 _x8 _x27
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c15 h h4 t)
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h7 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h8 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h9 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h10 : ¬ p true 0 3 := fun t => c307 h t h6 _x32 h7 h9 h8
  have h11 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h10)
  have h12 : ¬ p false 1 5 := fun t => c554 h h1 h11 _x8 t _x19 _x20
  have h13 : p true 1 5 := Classical.byContradiction (fun t => c10 h h12 t)
  have h14 : ¬ p true 0 4 := fun t => c12797 h t _x21 _x19 _x12 _x14 _x2 _x37 _x20 _x7 _x8 _x27
  have h15 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h14)
  have h16 : ¬ p true 3 6 := fun t => c12800 h t _x30 _x26 h13 _x32 h6 h7 h8 h9 _x37 _x27
  have h17 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h16)
  have h18 : ¬ p false 1 4 := fun t => c618 h h1 h2 _x19 t _x8 h17
  have h19 : p false 2 4 := Classical.byContradiction (fun t => c11630 h h3 h18 _x14 _x1 h4 _x12 _x20 h11 _x19 t h1)
  have h20 : ¬ p false 3 5 := fun t => c638 h h1 _x2 h19 _x19 t h17
  have h21 : p true 3 5 := Classical.byContradiction (fun t => c17 h h20 t)
  have h22 : ¬ p true 4 6 := fun t => c12084 h h9 _x12 h15 h20 h12 _x1 t _x7 _x8 _x27
  have h23 : ¬ p true 0 2 := fun t => c309 h t h6 _x32 h7 h21 h8
  have h24 : ¬ p true 2 4 := fun t => c827 h _x32 _x30 t h8 h21 h7
  have h25 : ¬ p true 4 5 := fun t => c845 h _x32 _x30 t h21 h8 h5
  exact c1037 h h23 h10 _x26 _x27 h24 _x37 h25 h22
theorem c12802 (_x32 : p true 1 6) (_x1 : ¬ p false 0 1) (_x21 : ¬ p false 5 6) (_x2 : p false 0 2) (_x37 : ¬ p true 3 4) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 _x27)
  have h3 : ¬ p false 2 5 := fun t => c12720 h t _x2 _x37 _x7 _x29 _x27
  have h4 : ¬ p false 2 3 := fun t => c12753 h t _x2 _x37 _x7 _x29 _x27
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c12785 h t _x2 _x37 _x7 _x29 _x27)
  have h6 : ¬ p true 0 4 := fun t => c12797 h t _x21 h5 h4 h3 _x2 _x37 h2 _x7 h1 _x27
  have h7 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h6)
  have h8 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h9 : p true 2 3 := Classical.byContradiction (fun t => c12 h h4 t)
  have h10 : p true 2 5 := Classical.byContradiction (fun t => c14 h h3 t)
  have h11 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h12 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h13 : ¬ p true 0 3 := fun t => c307 h t h0 _x32 h8 h10 h9
  have h14 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h13)
  have h15 : ¬ p false 1 5 := fun t => c554 h h12 h14 h1 t h5 h2
  have h16 : p true 1 5 := Classical.byContradiction (fun t => c10 h h15 t)
  have h17 : ¬ p false 2 6 := fun t => c12798 h t _x32 _x1 _x21 h5 h4 h3 _x2 _x37 h2 _x7 h1 _x27
  have h18 : p true 2 6 := Classical.byContradiction (fun t => c15 h h17 t)
  have h19 : ¬ p true 0 5 := fun t => c12799 h t h17 _x32 _x1 h6 h8 h5 h4 h3 _x2 _x7 _x29 _x27
  have h20 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h19)
  have h21 : ¬ p true 1 4 := fun t => c12801 h t h19 _x32 _x1 _x21 h5 h4 h3 _x2 _x37 h2 _x7 h1 _x27
  have h22 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h21)
  have h23 : ¬ p false 3 6 := fun t => c618 h h12 h20 h5 h22 h1 t
  have h24 : ¬ p false 3 5 := fun t => c614 h h12 h20 t h1 h22 h2
  have h25 : p true 3 6 := Classical.byContradiction (fun t => c18 h h23 t)
  have h26 : p true 3 5 := Classical.byContradiction (fun t => c17 h h24 t)
  have h27 : ¬ p true 4 6 := fun t => c12084 h h10 h4 h7 h24 h15 _x1 t _x7 h1 _x27
  have h28 : ¬ p true 0 2 := fun t => c297 h t h0 h16 h8 h25 h9
  have h29 : p true 4 5 := Classical.byContradiction (fun t => c11077 h _x37 t h21 h27 h8 h28 h26 h18 h11 _x27 h19)
  have h30 : p true 2 4 := Classical.byContradiction (fun t => c1040 h h28 h13 h19 _x27 h21 t _x37 h27)
  exact c859 h _x32 h16 h29 h30 h9 h25
theorem c12803 (_x1 : ¬ p false 0 1) (_x21 : ¬ p false 5 6) (_x2 : p false 0 2) (_x37 : ¬ p true 3 4) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 _x27)
  have h2 : ¬ p false 2 5 := fun t => c12720 h t _x2 _x37 _x7 _x29 _x27
  have h3 : ¬ p false 2 3 := fun t => c12753 h t _x2 _x37 _x7 _x29 _x27
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c12785 h t _x2 _x37 _x7 _x29 _x27)
  have h5 : ¬ p true 0 4 := fun t => c12797 h t _x21 h4 h3 h2 _x2 _x37 h1 _x7 h0 _x27
  have h6 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h5)
  have h7 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h8 : p true 2 3 := Classical.byContradiction (fun t => c12 h h3 t)
  have h9 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h10 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h11 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h12 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h13 : ¬ p true 1 6 := fun t => c12802 h t _x1 _x21 _x2 _x37 _x7 _x29 _x27
  have h14 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h13)
  have h15 : ¬ p false 2 4 := fun t => c214 h h11 _x2 t h9 h0 h14
  have h16 : ¬ p false 0 5 := fun t => c620 h h11 t h4 h9 h0 h14
  have h17 : ¬ p false 3 5 := fun t => c604 h h11 h6 h4 t h0 h14
  have h18 : ¬ p false 2 6 := fun t => c218 h h6 _x2 t h14 h0 h9
  have h19 : p true 0 5 := Classical.byContradiction (fun t => c5 h h16 t)
  have h20 : p false 1 5 := Classical.byContradiction (fun t => c1515 h _x7 h3 h15 h18 h16 t h17 _x21)
  have h21 : ¬ p true 3 6 := fun t => c265 h h19 h12 h10 h8 t h7
  have h22 : ¬ p false 3 6 := fun t => c602 h h11 h6 h4 h20 h0 t
  exact c18 h h22 h21
theorem c12804 (_x30 : p true 1 4) (_x31 : p true 1 5) (_x23 : ¬ p true 0 2) (_x26 : ¬ p true 0 5) (_x32 : p true 1 6) (_x22 : ¬ p true 0 1) (_x38 : p true 3 5) (_x36 : p true 2 6) (_x25 : ¬ p true 0 4) (_x42 : p true 5 6) (_x33 : p true 2 3) (_x35 : p true 2 5) (_x37 : ¬ p true 3 4) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : ¬ p true 4 5 := fun t => c12769 h _x30 _x26 _x22 _x25 _x32 _x36 t _x33 _x35 _x37 _x29 _x27
  have h1 : ¬ p true 2 4 := fun t => c827 h _x32 _x30 t _x33 _x38 _x42
  have h2 : ¬ p true 4 6 := fun t => c749 h _x30 _x28 _x33 _x38 _x42 t
  exact c4068 h h0 _x23 _x26 _x32 _x22 _x31 _x36 _x28 h1 _x38 _x33 _x35 h2
theorem c12805 (_x34 : ¬ p true 2 4) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x31 : p true 1 5) (_x23 : ¬ p true 0 2) (_x26 : ¬ p true 0 5) (_x32 : p true 1 6) (_x22 : ¬ p true 0 1) (_x38 : p true 3 5) (_x36 : p true 2 6) (_x33 : p true 2 3) (_x35 : p true 2 5) (_x37 : ¬ p true 3 4) (_x28 : p true 1 2) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 4 6 := Classical.byContradiction (fun t => c1050 h _x22 _x23 _x26 _x27 _x30 _x34 _x37 t)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c10543 h _x37 _x22 t _x31 _x36 _x23 _x39 _x38 _x28 _x35 _x34 _x27 _x26)
  exact c747 h _x32 _x28 _x33 _x38 h1 h0
theorem c12806 (_x32 : p true 1 6) (_x21 : ¬ p false 5 6) (_x2 : p false 0 2) (_x37 : ¬ p true 3 4) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 _x27)
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h5 : p false 0 1 := Classical.byContradiction (fun t => c12803 h t _x21 _x2 _x37 _x7 _x29 _x27)
  have h6 : ¬ p false 2 6 := fun t => c160 h _x2 h5 h4 h2 h3 t
  have h7 : p true 2 6 := Classical.byContradiction (fun t => c15 h h6 t)
  have h8 : p false 4 5 := Classical.byContradiction (fun t => c12785 h t _x2 _x37 _x7 _x29 _x27)
  have h9 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h10 : ¬ p false 3 5 := fun t => c506 h h9 h5 h4 t h8 h3
  have h11 : p true 3 5 := Classical.byContradiction (fun t => c17 h h10 t)
  have h12 : ¬ p false 2 5 := fun t => c12720 h t _x2 _x37 _x7 _x29 _x27
  have h13 : ¬ p false 2 3 := fun t => c12753 h t _x2 _x37 _x7 _x29 _x27
  have h14 : ¬ p true 0 4 := fun t => c12797 h t _x21 h8 h13 h12 _x2 _x37 h3 _x7 h4 _x27
  have h15 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h14)
  have h16 : ¬ p false 0 3 := fun t => c4881 h h15 t h5 _x2
  have h17 : p true 0 3 := Classical.byContradiction (fun t => c3 h h16 t)
  have h18 : ¬ p true 0 1 := fun t => c273 h h17 t h0 h7 h1 h11
  have h19 : p true 2 3 := Classical.byContradiction (fun t => c12 h h13 t)
  have h20 : p true 2 5 := Classical.byContradiction (fun t => c14 h h12 t)
  have h21 : ¬ p true 0 5 := fun t => c357 h t h17 h19 h0 _x32 h1
  have h22 : ¬ p true 0 2 := fun t => c321 h h17 t h0 _x32 h1 h11
  have h23 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h21)
  have h24 : ¬ p false 1 5 := fun t => c610 h h9 h23 t h4 h2 h3
  have h25 : ¬ p false 3 6 := fun t => c510 h h23 h5 h4 t h3 h8
  have h26 : p true 1 5 := Classical.byContradiction (fun t => c10 h h24 t)
  have h27 : p true 3 6 := Classical.byContradiction (fun t => c18 h h25 t)
  have h28 : ¬ p true 1 4 := fun t => c12804 h t h26 h22 h21 _x32 h18 h11 h7 h14 h1 h19 h20 _x37 h0 _x29 _x27
  have h29 : p true 2 4 := Classical.byContradiction (fun t => c12805 h t h28 h27 h26 h22 h21 _x32 h18 h11 h7 h19 h20 _x37 h0 _x27)
  have h30 : ¬ p true 4 6 := fun t => c855 h _x32 h26 h11 h19 h29 t
  have h31 : ¬ p true 4 5 := fun t => c859 h _x32 h26 t h29 h19 h27
  exact c11077 h _x37 h31 h28 h30 h1 h22 h11 h7 h0 _x27 h21
theorem c12807 (_x21 : ¬ p false 5 6) (_x2 : p false 0 2) (_x37 : ¬ p true 3 4) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c12785 h t _x2 _x37 _x7 _x29 _x27)
  have h1 : ¬ p false 2 3 := fun t => c12753 h t _x2 _x37 _x7 _x29 _x27
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c12 h h1 t)
  have h3 : ¬ p false 2 5 := fun t => c12720 h t _x2 _x37 _x7 _x29 _x27
  have h4 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 _x27)
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h9 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h10 : ¬ p true 0 4 := fun t => c12797 h t _x21 h0 h1 h3 _x2 _x37 h5 _x7 h7 _x27
  have h11 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h10)
  have h12 : p false 0 1 := Classical.byContradiction (fun t => c12803 h t _x21 _x2 _x37 _x7 _x29 _x27)
  have h13 : ¬ p false 2 6 := fun t => c160 h _x2 h12 h7 h4 h5 t
  have h14 : ¬ p false 3 5 := fun t => c506 h h8 h12 h7 t h0 h5
  have h15 : ¬ p false 0 3 := fun t => c4881 h h11 t h12 _x2
  have h16 : p true 2 6 := Classical.byContradiction (fun t => c15 h h13 t)
  have h17 : p true 3 5 := Classical.byContradiction (fun t => c17 h h14 t)
  have h18 : p true 0 3 := Classical.byContradiction (fun t => c3 h h15 t)
  have h19 : ¬ p true 0 1 := fun t => c273 h h18 t h6 h16 h9 h17
  have h20 : ¬ p true 1 6 := fun t => c12806 h t _x21 _x2 _x37 _x7 _x29 _x27
  have h21 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h20)
  have h22 : ¬ p false 2 4 := fun t => c214 h h8 _x2 t h4 h7 h21
  have h23 : ¬ p false 0 5 := fun t => c620 h h8 t h0 h4 h7 h21
  have h24 : p true 2 4 := Classical.byContradiction (fun t => c13 h h22 t)
  have h25 : p true 0 5 := Classical.byContradiction (fun t => c5 h h23 t)
  have h26 : p false 1 5 := Classical.byContradiction (fun t => c1515 h _x7 h1 h22 h13 h23 t h14 _x21)
  have h27 : ¬ p true 4 6 := fun t => c673 h h25 h18 h2 h24 t h9
  have h28 : ¬ p false 3 6 := fun t => c530 h h8 h12 h26 h0 h4 t
  have h29 : p true 3 6 := Classical.byContradiction (fun t => c18 h h28 t)
  have h30 : ¬ p true 4 5 := fun t => c699 h h25 h18 h29 h16 h24 t
  have h31 : ¬ p true 1 5 := fun t => c369 h h25 h18 h29 h16 h6 t
  exact c1293 h h19 _x29 h31 h20 h10 _x37 h30 h27
theorem c12808 (_x42 : p true 5 6) (_x25 : p true 0 4) (_x32 : p true 1 6) (_x21 : p false 5 6) (_x19 : p false 4 5) (_x33 : p true 2 3) (_x35 : p true 2 5) (_x2 : p false 0 2) (_x37 : ¬ p true 3 4) (_x28 : p true 1 2) (_x8 : p false 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h2 : ¬ p false 0 1 := fun t => c502 h h1 t _x8 h0 _x19 _x21
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h h2 t)
  have h4 : ¬ p true 0 3 := fun t => c307 h t h3 _x32 _x42 _x35 _x33
  have h5 : ¬ p true 2 4 := fun t => c427 h _x25 h3 _x32 _x42 _x35 t
  have h6 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h4)
  have h7 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h5)
  have h8 : ¬ p false 1 4 := fun t => c550 h h1 h6 _x8 t _x19 _x21
  have h9 : ¬ p false 3 5 := fun t => c634 h h1 _x2 h7 h0 t _x21
  have h10 : ¬ p false 3 6 := fun t => c640 h h6 _x2 h7 _x19 _x21 t
  have h11 : p true 1 4 := Classical.byContradiction (fun t => c9 h h8 t)
  have h12 : p true 3 5 := Classical.byContradiction (fun t => c17 h h9 t)
  have h13 : p true 3 6 := Classical.byContradiction (fun t => c18 h h10 t)
  exact c12737 h _x32 _x42 h12 h3 h13 _x25 h11 _x35 _x37 _x28 _x27
theorem c12809 (_x3 : p false 0 3) (_x26 : p true 0 5) (_x25 : p true 0 4) (_x32 : p true 1 6) (_x21 : p false 5 6) (_x19 : p false 4 5) (_x35 : p true 2 5) (_x2 : p false 0 2) (_x16 : p false 3 4) (_x8 : p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p false 1 4 := fun t => c550 h _x6 _x3 _x8 t _x19 _x21
  have h1 : ¬ p false 2 6 := fun t => c668 h _x3 _x2 t _x21 _x19 _x16
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c9 h h0 t)
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c15 h h1 t)
  exact c473 h _x26 _x25 h2 _x32 h3 _x35
theorem c12810 (_x17 : p false 3 5) (_x5 : ¬ p false 0 5) (_x15 : p false 2 6) (_x3 : ¬ p false 0 3) (_x1 : ¬ p false 0 1) (_x21 : p false 5 6) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x2 : p false 0 2) (_x16 : p false 3 4) (_x7 : ¬ p false 1 2) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p false 2 4 := fun t => c634 h _x6 _x2 t _x16 _x17 _x21
  have h1 : ¬ p false 0 4 := fun t => c666 h t _x2 _x15 _x21 _x17 _x16
  exact c936 h _x1 _x3 h1 _x5 _x7 _x12 h0 _x14
theorem c12811 (_x15 : p false 2 6) (_x3 : ¬ p false 0 3) (_x26 : p true 0 5) (_x42 : ¬ p true 5 6) (_x25 : p true 0 4) (_x32 : p true 1 6) (_x1 : ¬ p false 0 1) (_x21 : p false 5 6) (_x19 : p false 4 5) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x2 : p false 0 2) (_x37 : ¬ p true 3 4) (_x7 : ¬ p false 1 2) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h4 : ¬ p true 3 6 := fun t => c303 h _x26 h1 _x32 t h3 h2
  have h5 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h4)
  have h6 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h9 : ¬ p false 0 5 := fun t => c658 h t _x2 _x15 h5 h6 _x19
  have h10 : ¬ p false 3 5 := fun t => c12810 h t h9 _x15 _x3 _x1 _x21 _x12 _x14 _x2 h6 _x7 h8
  have h11 : p true 3 5 := Classical.byContradiction (fun t => c17 h h10 t)
  have h12 : ¬ p true 4 5 := fun t => c25 h _x25 h1 h7 h3 h11 t
  have h13 : ¬ p true 2 6 := fun t => c301 h h0 h1 _x32 t h2 h11
  have h14 : ¬ p true 1 4 := fun t => c131 h _x26 _x25 t h7 h3 h11
  have h15 : p true 2 4 := Classical.byContradiction (fun t => c1838 h h14 t _x37 h12 _x27 h13 h4 _x42)
  have h16 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h14)
  have h17 : ¬ p true 1 5 := fun t => c63 h _x25 h1 t h11 h3 h15
  have h18 : ¬ p false 1 5 := fun t => c8866 h _x21 h9 _x15 h6 _x1 _x3 _x14 h16 _x7 h8 _x2 t
  exact c10 h h18 h17
theorem c12812 (_x26 : p true 0 5) (_x25 : p true 0 4) (_x32 : p true 1 6) (_x21 : p false 5 6) (_x19 : p false 4 5) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x2 : p false 0 2) (_x37 : ¬ p true 3 4) (_x7 : ¬ p false 1 2) (_x8 : p false 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h3 : ¬ p true 5 6 := fun t => c12808 h t _x25 _x32 _x21 _x19 h2 h1 _x2 _x37 h0 _x8 _x27
  have h4 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h6 : ¬ p false 0 1 := fun t => c502 h h5 t _x8 h4 _x19 _x21
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c1 h h6 t)
  have h8 : ¬ p true 3 6 := fun t => c303 h _x26 h7 _x32 t h2 h1
  have h9 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h8)
  have h10 : ¬ p false 0 3 := fun t => c12809 h t _x26 _x25 _x32 _x21 _x19 h1 _x2 h4 _x8 h5
  have h11 : p true 0 3 := Classical.byContradiction (fun t => c3 h h10 t)
  have h12 : ¬ p false 2 6 := fun t => c12811 h t h10 _x26 h3 _x25 _x32 h6 _x21 _x19 _x12 _x14 _x2 _x37 _x7 _x27
  have h13 : p true 2 6 := Classical.byContradiction (fun t => c15 h h12 t)
  have h14 : ¬ p true 3 5 := fun t => c299 h _x26 h7 _x32 h13 h2 t
  have h15 : ¬ p true 1 4 := fun t => c473 h _x26 _x25 t _x32 h13 h1
  have h16 : ¬ p true 1 5 := fun t => c361 h _x26 h11 h2 h13 _x32 t
  have h17 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h14)
  have h18 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h15)
  have h19 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h16)
  have h20 : ¬ p false 2 4 := fun t => c634 h h5 _x2 t h4 h17 _x21
  have h21 : ¬ p false 0 4 := fun t => c586 h h5 t h18 _x8 h17 _x21
  have h22 : ¬ p false 0 5 := fun t => c618 h h5 t _x19 h18 _x8 h9
  exact c6900 h _x7 h10 h22 h18 h19 h20 _x21 _x14 h21 h6 h4
theorem c12813 (_x3 : p false 0 3) (_x26 : ¬ p true 0 5) (_x25 : p true 0 4) (_x32 : p true 1 6) (_x21 : p false 5 6) (_x19 : p false 4 5) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x2 : p false 0 2) (_x16 : p false 3 4) (_x20 : p false 4 6) (_x28 : p true 1 2) (_x8 : p false 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h2 : ¬ p false 1 5 := fun t => c610 h h0 h1 t _x8 _x16 _x20
  have h3 : p true 1 5 := Classical.byContradiction (fun t => c10 h h2 t)
  have h4 : ¬ p false 1 6 := fun t => c620 h h0 h1 _x19 _x16 _x8 t
  have h5 : ¬ p false 0 1 := fun t => c502 h h0 t _x8 _x16 _x19 _x21
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h h5 t)
  have h7 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h8 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h9 : ¬ p false 1 4 := fun t => c550 h h0 _x3 _x8 t _x19 _x21
  have h10 : ¬ p false 2 6 := fun t => c668 h _x3 _x2 t _x21 _x19 _x16
  have h11 : p true 1 4 := Classical.byContradiction (fun t => c9 h h9 t)
  have h12 : p false 2 4 := Classical.byContradiction (fun t => c11630 h h4 h9 _x14 h5 h10 _x12 _x20 _x3 _x19 t h0)
  have h13 : p true 2 6 := Classical.byContradiction (fun t => c15 h h10 t)
  have h14 : ¬ p false 3 5 := fun t => c634 h h0 _x2 h12 _x16 t _x21
  have h15 : ¬ p false 3 6 := fun t => c640 h _x3 _x2 h12 _x19 _x21 t
  have h16 : ¬ p true 4 6 := fun t => c409 h _x25 h6 h3 h8 h13 t
  have h17 : ¬ p true 4 5 := fun t => c421 h _x25 h6 _x32 h13 h8 t
  have h18 : p true 3 5 := Classical.byContradiction (fun t => c17 h h14 t)
  have h19 : p true 3 6 := Classical.byContradiction (fun t => c18 h h15 t)
  have h20 : ¬ p true 2 4 := fun t => c63 h _x25 h6 h3 h18 h7 t
  have h21 : ¬ p true 0 2 := fun t => c89 h _x25 t h7 h18 h3 h11
  exact c7911 h h13 h21 _x27 _x26 _x25 h16 h6 h17 h19 h20 _x28 h11
theorem c12814 (_x25 : p true 0 4) (_x32 : p true 1 6) (_x21 : p false 5 6) (_x19 : p false 4 5) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x2 : p false 0 2) (_x37 : ¬ p true 3 4) (_x20 : p false 4 6) (_x7 : ¬ p false 1 2) (_x8 : p false 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h2 : ¬ p false 0 1 := fun t => c502 h h1 t _x8 h0 _x19 _x21
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h6 : ¬ p true 0 5 := fun t => c12812 h t _x25 _x32 _x21 _x19 _x12 _x14 _x2 _x37 _x7 _x8 _x27
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h6)
  have h8 : ¬ p false 1 5 := fun t => c610 h h1 h7 t _x8 h0 _x20
  have h9 : ¬ p false 1 6 := fun t => c620 h h1 h7 _x19 h0 _x8 t
  have h10 : p true 1 5 := Classical.byContradiction (fun t => c10 h h8 t)
  have h11 : ¬ p false 0 3 := fun t => c12813 h t h6 _x25 _x32 _x21 _x19 _x12 _x14 _x2 h0 _x20 h5 _x8 _x27
  have h12 : p true 0 3 := Classical.byContradiction (fun t => c3 h h11 t)
  have h13 : ¬ p true 1 4 := fun t => c121 h _x25 h12 h3 h4 h10 t
  have h14 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h13)
  have h15 : ¬ p false 3 6 := fun t => c618 h h1 h7 _x19 h14 _x8 t
  have h16 : ¬ p false 3 5 := fun t => c614 h h1 h7 t _x8 h14 _x20
  exact c1224 h h2 _x7 h8 h9 h11 _x12 h16 h15
theorem c12815 (_x3 : p false 0 3) (_x18 : p false 3 6) (_x4 : p false 0 4) (_x21 : p false 5 6) (_x19 : p false 4 5) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x2 : p false 0 2) (_x16 : p false 3 4) (_x20 : p false 4 6) (_x8 : p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p false 0 1 := fun t => c502 h _x6 t _x8 _x16 _x19 _x21
  have h1 : ¬ p false 1 4 := fun t => c550 h _x6 _x3 _x8 t _x19 _x21
  have h2 : ¬ p false 2 6 := fun t => c668 h _x3 _x2 t _x21 _x19 _x16
  have h3 : ¬ p false 1 6 := fun t => c560 h _x4 _x3 _x8 t _x21 _x19
  have h4 : ¬ p false 2 4 := fun t => c640 h _x3 _x2 t _x19 _x21 _x18
  exact c11630 h h3 h1 _x14 h0 h2 _x12 _x20 _x3 _x19 h4 _x6
theorem c12816 (_x26 : p true 0 5) (_x25 : ¬ p true 0 4) (_x32 : p true 1 6) (_x21 : p false 5 6) (_x19 : p false 4 5) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x2 : p false 0 2) (_x37 : ¬ p true 3 4) (_x20 : p false 4 6) (_x28 : p true 1 2) (_x8 : p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h2 : ¬ p false 1 5 := fun t => c594 h _x6 h1 h0 _x8 t _x21
  have h3 : p true 1 5 := Classical.byContradiction (fun t => c10 h h2 t)
  have h4 : ¬ p false 0 1 := fun t => c502 h _x6 t _x8 h0 _x19 _x21
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h h4 t)
  have h6 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h7 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h8 : ¬ p true 3 6 := fun t => c303 h _x26 h5 _x32 t h6 h7
  have h9 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h8)
  have h10 : ¬ p false 0 3 := fun t => c12815 h t h9 h1 _x21 _x19 _x12 _x14 _x2 h0 _x20 _x8 _x6
  have h11 : p true 0 3 := Classical.byContradiction (fun t => c3 h h10 t)
  have h12 : ¬ p true 5 6 := fun t => c307 h h11 h5 _x32 t h7 h6
  have h13 : ¬ p true 2 6 := fun t => c361 h _x26 h11 h6 t _x32 h3
  have h14 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h13)
  have h15 : ¬ p false 1 4 := fun t => c222 h h1 _x2 h14 h9 _x8 t
  have h16 : ¬ p false 3 5 := fun t => c666 h h1 _x2 h14 _x21 t h0
  have h17 : p true 1 4 := Classical.byContradiction (fun t => c9 h h15 t)
  have h18 : p true 3 5 := Classical.byContradiction (fun t => c17 h h16 t)
  have h19 : ¬ p true 4 5 := fun t => c55 h h11 h5 h17 t h7 h6
  have h20 : ¬ p true 2 4 := fun t => c119 h _x26 h11 h6 t h17 h3
  exact c7788 h h13 h12 h8 h19 _x37 _x25 h7 h11 h20 _x28 h18
theorem c12817 (_x24 : ¬ p true 0 3) (_x26 : ¬ p true 0 5) (_x4 : p false 0 4) (_x32 : p true 1 6) (_x21 : p false 5 6) (_x19 : p false 4 5) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x2 : p false 0 2) (_x37 : ¬ p true 3 4) (_x20 : p false 4 6) (_x8 : p false 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h3 : ¬ p false 1 6 := fun t => c620 h h1 h2 _x19 h0 _x8 t
  have h4 : ¬ p false 1 5 := fun t => c594 h h1 _x4 h0 _x8 t _x21
  have h5 : p true 1 5 := Classical.byContradiction (fun t => c10 h h4 t)
  have h6 : ¬ p false 0 1 := fun t => c502 h h1 t _x8 h0 _x19 _x21
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c1 h h6 t)
  have h8 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h9 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h10 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h11 : ¬ p false 1 4 := fun t => c550 h h1 h10 _x8 t _x19 _x21
  have h12 : ¬ p false 2 6 := fun t => c668 h h10 _x2 t _x21 _x19 h0
  have h13 : ¬ p false 3 6 := fun t => c12815 h h10 t _x4 _x21 _x19 _x12 _x14 _x2 h0 _x20 _x8 h1
  have h14 : p true 1 4 := Classical.byContradiction (fun t => c9 h h11 t)
  have h15 : p false 2 4 := Classical.byContradiction (fun t => c11630 h h3 h11 _x14 h6 h12 _x12 _x20 h10 _x19 t h1)
  have h16 : p true 2 6 := Classical.byContradiction (fun t => c15 h h12 t)
  have h17 : p true 3 6 := Classical.byContradiction (fun t => c18 h h13 t)
  have h18 : ¬ p false 3 5 := fun t => c634 h h1 _x2 h15 h0 t _x21
  have h19 : ¬ p true 4 5 := fun t => c843 h _x32 h14 t h9 h8 h17
  have h20 : ¬ p true 4 6 := fun t => c849 h h5 h14 t h17 h8 h9
  have h21 : p true 3 5 := Classical.byContradiction (fun t => c17 h h18 t)
  have h22 : ¬ p true 2 4 := fun t => c833 h h5 h14 t h16 h17 h21
  have h23 : ¬ p true 0 2 := fun t => c293 h t h7 h5 h21 h17 h16
  exact c1037 h h23 _x24 _x26 _x27 h22 _x37 h19 h20
theorem c12818 (_x15 : p false 2 6) (_x11 : ¬ p false 1 6) (_x5 : p false 0 5) (_x10 : ¬ p false 1 5) (_x1 : ¬ p false 0 1) (_x21 : p false 5 6) (_x19 : p false 4 5) (_x12 : ¬ p false 2 3) (_x2 : p false 0 2) (_x16 : p false 3 4) (_x20 : p false 4 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 0 3 := fun t => c668 h t _x2 _x15 _x21 _x19 _x16
  have h1 : ¬ p false 3 6 := fun t => c658 h _x5 _x2 _x15 t _x16 _x19
  have h2 : ¬ p false 3 5 := fun t => c662 h _x5 _x2 _x15 _x20 _x16 t
  exact c1224 h _x1 _x7 _x10 _x11 h0 _x12 h2 h1
theorem c12819 (_x32 : p true 1 6) (_x21 : p false 5 6) (_x19 : p false 4 5) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x2 : p false 0 2) (_x37 : ¬ p true 3 4) (_x20 : p false 4 6) (_x7 : ¬ p false 1 2) (_x8 : p false 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h2 : ¬ p false 0 1 := fun t => c502 h h1 t _x8 h0 _x19 _x21
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h h2 t)
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h6 : ¬ p true 0 4 := fun t => c12814 h t _x32 _x21 _x19 _x12 _x14 _x2 _x37 _x20 _x7 _x8 _x27
  have h7 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h6)
  have h8 : ¬ p false 1 5 := fun t => c594 h h1 h7 h0 _x8 t _x21
  have h9 : ¬ p true 0 5 := fun t => c12816 h t h6 _x32 _x21 _x19 _x12 _x14 _x2 _x37 _x20 h5 _x8 h1
  have h10 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h9)
  have h11 : ¬ p false 1 6 := fun t => c620 h h1 h10 _x19 h0 _x8 t
  have h12 : p true 0 3 := Classical.byContradiction (fun t => c12817 h t h9 h7 _x32 _x21 _x19 _x12 _x14 _x2 _x37 _x20 _x8 _x27)
  have h13 : ¬ p false 2 6 := fun t => c12818 h t h11 h10 h8 h2 _x21 _x19 _x12 _x2 h0 _x20 _x7
  have h14 : p true 2 6 := Classical.byContradiction (fun t => c15 h h13 t)
  have h15 : ¬ p true 3 5 := fun t => c301 h h12 h3 _x32 h14 h4 t
  have h16 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h15)
  have h17 : ¬ p false 2 4 := fun t => c634 h h1 _x2 t h0 h16 _x21
  exact c11949 h h11 h8 _x12 _x20 h13 h2 _x14 h16 h17 h1 h10
theorem c12820 (_x24 : ¬ p true 0 3) (_x36 : p true 2 6) (_x25 : p true 0 4) (_x34 : p true 2 4) (_x32 : ¬ p true 1 6) (_x21 : p false 5 6) (_x19 : p false 4 5) (_x33 : p true 2 3) (_x37 : ¬ p true 3 4) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h4 : ¬ p false 0 5 := fun t => c620 h h1 t _x19 h0 h2 h3
  have h5 : p true 0 5 := Classical.byContradiction (fun t => c5 h h4 t)
  have h6 : ¬ p false 0 1 := fun t => c502 h h1 t h2 h0 _x19 _x21
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c1 h h6 t)
  have h8 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h9 : ¬ p false 1 4 := fun t => c550 h h1 h8 h2 t _x19 _x21
  have h10 : p true 1 4 := Classical.byContradiction (fun t => c9 h h9 t)
  have h11 : ¬ p true 3 5 := fun t => c131 h h5 _x25 h10 _x28 _x33 t
  have h12 : ¬ p true 4 6 := fun t => c12310 h h5 h10 _x25 _x37 _x36 h7 t _x28 _x29
  have h13 : ¬ p true 5 6 := fun t => c397 h h5 h7 h10 _x34 _x36 t
  exact c1749 h _x24 _x29 _x37 h11 _x27 _x32 h12 h13
theorem c12821 (_x3 : p false 0 3) (_x24 : p true 0 3) (_x25 : p true 0 4) (_x21 : p false 5 6) (_x19 : p false 4 5) (_x33 : p true 2 3) (_x35 : p true 2 5) (_x20 : p false 4 6) (_x8 : p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p false 1 4 := fun t => c550 h _x6 _x3 _x8 t _x19 _x21
  have h1 : ¬ p false 1 5 := fun t => c554 h _x6 _x3 _x8 t _x19 _x20
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c9 h h0 t)
  have h3 : p true 1 5 := Classical.byContradiction (fun t => c10 h h1 t)
  exact c121 h _x25 _x24 _x33 _x35 h3 h2
theorem c12822 (_x25 : p true 0 4) (_x2 : p false 0 2) (_x37 : ¬ p true 3 4) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 _x27)
  have h4 : ¬ p false 2 5 := fun t => c12720 h t _x2 _x37 _x7 _x29 _x27
  have h5 : ¬ p false 2 3 := fun t => c12753 h t _x2 _x37 _x7 _x29 _x27
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c12785 h t _x2 _x37 _x7 _x29 _x27)
  have h7 : p false 5 6 := Classical.byContradiction (fun t => c12807 h t _x2 _x37 _x7 _x29 _x27)
  have h8 : ¬ p true 1 6 := fun t => c12819 h t h7 h6 h5 h4 _x2 _x37 h3 _x7 h0 _x27
  have h9 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h8)
  have h10 : ¬ p false 2 4 := fun t => c214 h h1 _x2 t h2 h0 h9
  have h11 : p true 2 4 := Classical.byContradiction (fun t => c13 h h10 t)
  have h12 : ¬ p false 0 5 := fun t => c620 h h1 t h6 h2 h0 h9
  have h13 : ¬ p false 0 1 := fun t => c502 h h1 t h0 h2 h6 h7
  have h14 : p true 0 1 := Classical.byContradiction (fun t => c1 h h13 t)
  have h15 : p true 2 3 := Classical.byContradiction (fun t => c12 h h5 t)
  have h16 : p true 2 5 := Classical.byContradiction (fun t => c14 h h4 t)
  have h17 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h18 : ¬ p false 2 6 := fun t => c12789 h t h9 h13 _x25 h6 h5 h4 _x2 h2 h3 _x7 h0 h1
  have h19 : p true 2 6 := Classical.byContradiction (fun t => c15 h h18 t)
  have h20 : p true 0 3 := Classical.byContradiction (fun t => c12820 h t h19 _x25 h11 h8 h7 h6 h15 _x37 h17 _x29 _x27)
  have h21 : ¬ p false 0 3 := fun t => c12821 h t h20 _x25 h7 h6 h15 h16 h3 h0 h1
  have h22 : p false 0 4 := Classical.byContradiction (fun t => c936 h h13 h21 t h12 _x7 h5 h10 h4)
  have h23 : ¬ p false 1 5 := fun t => c594 h h1 h22 h2 h0 t h7
  have h24 : ¬ p false 3 5 := fun t => c604 h h1 h22 h6 t h0 h9
  have h25 : p true 1 5 := Classical.byContradiction (fun t => c10 h h23 t)
  have h26 : p true 3 5 := Classical.byContradiction (fun t => c17 h h24 t)
  exact c63 h _x25 h14 h25 h26 h15 h11
theorem c12823 (_x2 : p false 0 2) (_x37 : ¬ p true 3 4) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 _x27)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h5 : ¬ p false 2 5 := fun t => c12720 h t _x2 _x37 _x7 _x29 _x27
  have h6 : p true 2 5 := Classical.byContradiction (fun t => c14 h h5 t)
  have h7 : ¬ p false 2 3 := fun t => c12753 h t _x2 _x37 _x7 _x29 _x27
  have h8 : p true 2 3 := Classical.byContradiction (fun t => c12 h h7 t)
  have h9 : p false 4 5 := Classical.byContradiction (fun t => c12785 h t _x2 _x37 _x7 _x29 _x27)
  have h10 : p false 5 6 := Classical.byContradiction (fun t => c12807 h t _x2 _x37 _x7 _x29 _x27)
  have h11 : ¬ p false 0 1 := fun t => c502 h h4 t h3 h0 h9 h10
  have h12 : p true 0 1 := Classical.byContradiction (fun t => c1 h h11 t)
  have h13 : ¬ p true 1 6 := fun t => c12819 h t h10 h9 h7 h5 _x2 _x37 h1 _x7 h3 _x27
  have h14 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h13)
  have h15 : ¬ p false 2 4 := fun t => c214 h h4 _x2 t h0 h3 h14
  have h16 : p true 2 4 := Classical.byContradiction (fun t => c13 h h15 t)
  have h17 : ¬ p true 0 4 := fun t => c12822 h t _x2 _x37 _x7 _x29 _x27
  have h18 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h17)
  have h19 : ¬ p false 1 5 := fun t => c594 h h4 h18 h0 h3 t h10
  have h20 : ¬ p false 3 5 := fun t => c604 h h4 h18 h9 t h3 h14
  have h21 : ¬ p false 2 6 := fun t => c218 h h18 _x2 t h14 h3 h0
  have h22 : ¬ p false 0 3 := fun t => c560 h h18 t h3 h14 h10 h9
  have h23 : p true 1 5 := Classical.byContradiction (fun t => c10 h h19 t)
  have h24 : p true 3 5 := Classical.byContradiction (fun t => c17 h h20 t)
  have h25 : p true 2 6 := Classical.byContradiction (fun t => c15 h h21 t)
  have h26 : p true 0 3 := Classical.byContradiction (fun t => c3 h h22 t)
  have h27 : ¬ p true 4 5 := fun t => c67 h h26 h12 h23 t h16 h8
  exact c11379 h h26 h17 h23 h6 h27 _x27 h24 h12 h25 h2 h16
theorem c12824 (_x24 : ¬ p true 0 3) (_x5 : ¬ p false 0 5) (_x14 : p false 2 5) (_x1 : ¬ p false 0 1) (_x12 : p false 2 3) (_x32 : p true 1 6) (_x21 : ¬ p false 5 6) (_x19 : ¬ p false 4 5) (_x23 : p true 0 2) (_x20 : p false 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h3 : ¬ p true 4 6 := fun t => c439 h h2 _x23 h1 _x32 t h0
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h5 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h6 : ¬ p true 0 4 := fun t => c441 h t _x23 h1 _x32 h5 h0
  have h7 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h6)
  have h8 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h9 : ¬ p true 2 4 := fun t => c429 h _x23 h8 _x32 h5 h0 t
  have h10 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h9)
  have h11 : ¬ p false 1 6 := fun t => c256 h _x6 h7 h10 _x12 h4 t
  have h12 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h13 : ¬ p false 3 5 := fun t => c690 h _x6 h12 t _x14 h10 _x20
  have h14 : p true 3 5 := Classical.byContradiction (fun t => c17 h h13 t)
  have h15 : p false 1 4 := Classical.byContradiction (fun t => c1323 h _x1 _x7 t h11 _x5 h13 _x19 _x21)
  have h16 : ¬ p true 2 3 := fun t => c309 h _x23 h8 _x32 h5 h14 t
  have h17 : ¬ p true 3 6 := fun t => c319 h h2 _x23 h1 _x32 t h14
  have h18 : ¬ p false 2 6 := fun t => c252 h _x6 h7 h15 h4 _x12 t
  have h19 : p true 1 4 := Classical.byContradiction (fun t => c1655 h _x24 _x29 h16 h17 h6 t h9 h3)
  have h20 : p true 2 6 := Classical.byContradiction (fun t => c15 h h18 t)
  exact c459 h h2 _x23 h20 _x32 h19 h0
theorem c12825 (_x14 : p false 2 5) (_x1 : ¬ p false 0 1) (_x12 : p false 2 3) (_x32 : p true 1 6) (_x21 : ¬ p false 5 6) (_x19 : ¬ p false 4 5) (_x2 : ¬ p false 0 2) (_x16 : p false 3 4) (_x20 : p false 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h4 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h5 : ¬ p true 0 4 := fun t => c441 h t h3 h1 _x32 h4 h2
  have h6 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h5)
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h8 : ¬ p true 2 4 := fun t => c429 h h3 h7 _x32 h4 h2 t
  have h9 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h8)
  have h10 : ¬ p false 1 6 := fun t => c256 h _x6 h6 h9 _x12 h0 t
  have h11 : ¬ p false 0 5 := fun t => c730 h _x6 t _x14 _x12 _x16 _x20
  have h12 : p true 0 3 := Classical.byContradiction (fun t => c12824 h t h11 _x14 _x1 _x12 _x32 _x21 _x19 h3 _x20 _x7 _x29 _x6)
  have h13 : ¬ p true 3 5 := fun t => c321 h h12 h3 h1 _x32 h4 t
  have h14 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h13)
  have h15 : ¬ p false 2 6 := fun t => c718 h _x6 h6 _x16 h14 _x14 t
  have h16 : ¬ p false 3 6 := fun t => c710 h _x6 h6 h9 _x14 h14 t
  have h17 : ¬ p false 0 3 := fun t => c690 h _x6 t h14 _x14 h9 _x20
  exact c1130 h _x1 _x2 h17 h11 h10 h15 h16 _x21
theorem c12826 (_x15 : p false 2 6) (_x3 : p false 0 3) (_x14 : ¬ p false 2 5) (_x13 : p false 2 4) (_x1 : ¬ p false 0 1) (_x12 : p false 2 3) (_x4 : p false 0 4) (_x21 : ¬ p false 5 6) (_x19 : ¬ p false 4 5) (_x16 : p false 3 4) (_x20 : p false 4 6) (_x7 : ¬ p false 1 2) (_x8 : p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p false 1 6 := fun t => c256 h _x6 _x4 _x13 _x12 _x8 t
  have h1 : ¬ p false 1 4 := fun t => c252 h _x6 _x4 t _x8 _x12 _x15
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c12267 h _x3 _x13 _x21 _x4 _x16 t _x14 _x15 _x1 _x7 _x8 _x6)
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c1322 h _x1 _x7 h1 h0 _x14 t _x19 _x21)
  exact c726 h h2 _x4 _x20 _x15 _x12 h3
theorem c12827 (_x33 : ¬ p true 2 3) (_x26 : p true 0 5) (_x30 : ¬ p true 1 4) (_x36 : p true 2 6) (_x24 : ¬ p true 0 3) (_x41 : ¬ p true 4 6) (_x34 : ¬ p true 2 4) (_x22 : p true 0 1) (_x25 : ¬ p true 0 4) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) : False := by
  have h0 : p true 3 6 := Classical.byContradiction (fun t => c1655 h _x24 _x29 _x33 t _x25 _x30 _x34 _x41)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c1660 h _x24 _x29 _x33 t _x25 _x30 _x34 _x41)
  exact c271 h _x26 _x22 _x28 _x36 h0 h1
theorem c12828 (_x17 : p false 3 5) (_x30 : ¬ p true 1 4) (_x36 : p true 2 6) (_x24 : ¬ p true 0 3) (_x41 : ¬ p true 4 6) (_x34 : ¬ p true 2 4) (_x22 : p true 0 1) (_x25 : ¬ p true 0 4) (_x32 : p true 1 6) (_x42 : p true 5 6) (_x23 : p true 0 2) (_x20 : p false 4 6) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h1 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : ¬ p false 0 5 := fun t => c614 h _x6 t _x17 h2 h0 _x20
  have h4 : ¬ p false 1 5 := fun t => c570 h _x6 h1 _x17 t h0 _x20
  have h5 : p true 0 5 := Classical.byContradiction (fun t => c5 h h3 t)
  have h6 : p true 1 5 := Classical.byContradiction (fun t => c10 h h4 t)
  have h7 : p true 2 3 := Classical.byContradiction (fun t => c12827 h t h5 _x30 _x36 _x24 _x41 _x34 _x22 _x25 _x28 _x29)
  have h8 : ¬ p true 3 6 := fun t => c297 h _x23 _x22 h6 _x42 t h7
  have h9 : ¬ p true 3 5 := fun t => c309 h _x23 _x22 _x32 _x42 t h7
  exact c1650 h _x24 _x29 h9 h8 _x25 _x30 _x34 _x41
theorem c12829 (_x24 : ¬ p true 0 3) (_x14 : ¬ p false 2 5) (_x1 : ¬ p false 0 1) (_x12 : p false 2 3) (_x32 : p true 1 6) (_x21 : ¬ p false 5 6) (_x19 : ¬ p false 4 5) (_x23 : p true 0 2) (_x16 : p false 3 4) (_x20 : p false 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : ¬ p true 4 6 := fun t => c425 h _x23 h1 _x32 t h0 h2
  have h4 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h5 : ¬ p true 2 4 := fun t => c429 h _x23 h1 _x32 h4 h0 t
  have h6 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h5)
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h8 : ¬ p true 0 4 := fun t => c441 h t _x23 h7 _x32 h4 h0
  have h9 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h8)
  have h10 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h11 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h12 : ¬ p false 2 6 := fun t => c12826 h t h11 _x14 h6 _x1 _x12 h9 _x21 _x19 _x16 _x20 _x7 h10 _x6
  have h13 : p true 2 6 := Classical.byContradiction (fun t => c15 h h12 t)
  have h14 : ¬ p true 1 4 := fun t => c401 h _x23 h1 t h0 h4 h13
  have h15 : ¬ p false 3 5 := fun t => c12828 h t h14 h13 _x24 h3 h5 h1 h8 _x32 h4 _x23 _x20 h7 _x29 _x6
  have h16 : p true 3 5 := Classical.byContradiction (fun t => c17 h h15 t)
  have h17 : ¬ p true 2 3 := fun t => c309 h _x23 h1 _x32 h4 h16 t
  have h18 : ¬ p true 3 6 := fun t => c305 h _x23 h1 _x32 t h16 h2
  exact c1655 h _x24 _x29 h17 h18 h8 h14 h5 h3
theorem c12830 (_x1 : ¬ p false 0 1) (_x12 : p false 2 3) (_x32 : p true 1 6) (_x21 : ¬ p false 5 6) (_x19 : ¬ p false 4 5) (_x2 : ¬ p false 0 2) (_x16 : p false 3 4) (_x20 : p false 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h3 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h4 : ¬ p true 0 4 := fun t => c441 h t h2 h0 _x32 h3 h1
  have h5 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h4)
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h8 : ¬ p true 2 4 := fun t => c429 h h2 h7 _x32 h3 h1 t
  have h9 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h8)
  have h10 : ¬ p false 1 6 := fun t => c256 h _x6 h5 h9 _x12 h6 t
  have h11 : ¬ p false 2 5 := fun t => c12825 h t _x1 _x12 _x32 _x21 _x19 _x2 _x16 _x20 _x7 _x29 _x6
  have h12 : p true 2 5 := Classical.byContradiction (fun t => c14 h h11 t)
  have h13 : ¬ p true 4 6 := fun t => c425 h h2 h7 _x32 t h1 h12
  have h14 : p true 0 3 := Classical.byContradiction (fun t => c12829 h t h11 _x1 _x12 _x32 _x21 _x19 h2 _x16 _x20 _x7 _x29 _x6)
  have h15 : ¬ p true 3 5 := fun t => c321 h h14 h2 h0 _x32 h3 t
  have h16 : ¬ p true 2 3 := fun t => c307 h h14 h7 _x32 h3 h12 t
  have h17 : ¬ p true 3 6 := fun t => c269 h h14 h7 h0 h12 h3 t
  have h18 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h15)
  have h19 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h17)
  have h20 : p true 1 4 := Classical.byContradiction (fun t => c1640 h _x29 h16 h15 h17 h4 t h8 h13)
  have h21 : ¬ p false 0 5 := fun t => c734 h _x6 t h18 _x12 h9 _x20
  have h22 : p false 1 4 := Classical.byContradiction (fun t => c8278 h h10 t h11 h21 _x21 h9 _x6 _x1 h19 _x19 h5)
  have h23 : ¬ p true 2 6 := fun t => c401 h h2 h7 h20 h1 h3 t
  have h24 : ¬ p false 2 6 := fun t => c252 h _x6 h5 h22 h6 _x12 t
  exact c15 h h24 h23
theorem c12831 (_x14 : p false 2 5) (_x15 : ¬ p false 2 6) (_x13 : ¬ p false 2 4) (_x1 : p false 0 1) (_x12 : p false 2 3) (_x4 : p false 0 4) (_x21 : ¬ p false 5 6) (_x19 : ¬ p false 4 5) (_x2 : ¬ p false 0 2) (_x16 : p false 3 4) (_x20 : p false 4 6) (_x7 : ¬ p false 1 2) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p false 0 5 := fun t => c730 h _x6 t _x14 _x12 _x16 _x20
  have h1 : ¬ p false 1 5 := fun t => c58 h _x4 _x1 t _x14 _x12 _x16
  exact c1524 h _x2 _x7 _x13 _x15 h0 h1 _x19 _x21
theorem c12832 (_x17 : p false 3 5) (_x12 : p false 2 3) (_x32 : p true 1 6) (_x21 : ¬ p false 5 6) (_x19 : ¬ p false 4 5) (_x37 : ¬ p true 3 4) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 _x27)
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h3 : ¬ p false 0 2 := fun t => c12823 h t _x37 _x7 _x29 _x27
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h6 : p true 0 2 := Classical.byContradiction (fun t => c2 h h3 t)
  have h7 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h8 : ¬ p true 0 4 := fun t => c441 h t h6 h4 _x32 h7 h5
  have h9 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h8)
  have h10 : p false 0 1 := Classical.byContradiction (fun t => c12830 h t _x12 _x32 _x21 _x19 h3 h2 h1 _x7 _x29 h0)
  have h11 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h12 : ¬ p false 2 4 := fun t => c154 h h0 h10 h11 _x12 t h1
  have h13 : ¬ p false 2 6 := fun t => c156 h h9 h10 h11 _x12 t h1
  have h14 : ¬ p false 2 5 := fun t => c12831 h t h13 h12 h10 _x12 h9 _x21 _x19 h3 h2 h1 _x7 h0
  have h15 : p true 2 5 := Classical.byContradiction (fun t => c14 h h14 t)
  have h16 : p true 2 4 := Classical.byContradiction (fun t => c13 h h12 t)
  have h17 : ¬ p true 0 1 := fun t => c429 h h6 t _x32 h7 h5 h16
  have h18 : p true 2 6 := Classical.byContradiction (fun t => c15 h h13 t)
  have h19 : ¬ p false 1 5 := fun t => c526 h h0 h10 t _x17 h2 h1
  have h20 : p true 1 5 := Classical.byContradiction (fun t => c10 h h19 t)
  have h21 : p false 0 5 := Classical.byContradiction (fun t => c1524 h h3 _x7 h12 h13 t h19 _x19 _x21)
  have h22 : ¬ p false 1 4 := fun t => c614 h h0 h21 _x17 h11 t h1
  have h23 : p true 1 4 := Classical.byContradiction (fun t => c9 h h22 t)
  have h24 : ¬ p true 0 5 := fun t => c445 h t h6 h16 h23 _x32 h7
  have h25 : ¬ p true 2 3 := fun t => c12769 h h23 h24 h17 h8 _x32 h18 h5 t h15 _x37 _x29 _x27
  have h26 : p true 3 5 := Classical.byContradiction (fun t => c996 h h17 h8 h24 _x27 _x29 h25 _x37 t)
  have h27 : p true 3 6 := Classical.byContradiction (fun t => c3887 h h18 _x37 h4 _x29 h16 h20 h5 t h25 h23 _x32 h7)
  exact c833 h h20 h23 h16 h18 h27 h26
theorem c12833 (_x12 : p false 2 3) (_x32 : p true 1 6) (_x21 : ¬ p false 5 6) (_x19 : ¬ p false 4 5) (_x37 : ¬ p true 3 4) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h2 : ¬ p false 0 2 := fun t => c12823 h t _x37 _x7 _x29 _x27
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c2 h h2 t)
  have h4 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h5 : ¬ p true 0 4 := fun t => c441 h t h3 h0 _x32 h4 h1
  have h6 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h5)
  have h7 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h8 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 _x27)
  have h9 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h10 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h11 : p false 0 1 := Classical.byContradiction (fun t => c12830 h t _x12 _x32 _x21 _x19 h2 h7 h8 _x7 _x29 h10)
  have h12 : ¬ p false 2 4 := fun t => c154 h h10 h11 h9 _x12 t h8
  have h13 : ¬ p false 2 6 := fun t => c156 h h6 h11 h9 _x12 t h8
  have h14 : ¬ p false 3 5 := fun t => c12832 h t _x12 _x32 _x21 _x19 _x37 _x7 _x29 _x27
  have h15 : p false 1 5 := Classical.byContradiction (fun t => c1522 h h2 _x7 h12 h13 t h14 _x19 _x21)
  have h16 : p false 0 5 := Classical.byContradiction (fun t => c1523 h h2 _x7 h12 h13 t h14 _x19 _x21)
  exact c610 h h10 h16 h15 h9 h7 h8
theorem c12834 (_x15 : p false 2 6) (_x17 : p false 3 5) (_x13 : p false 2 4) (_x1 : ¬ p false 0 1) (_x33 : p true 2 3) (_x4 : p false 0 4) (_x32 : p true 1 6) (_x21 : ¬ p false 5 6) (_x16 : p false 3 4) (_x7 : ¬ p false 1 2) (_x8 : p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h2 : ¬ p false 2 5 := fun t => c718 h _x6 _x4 _x16 _x17 t _x15
  have h3 : ¬ p false 0 5 := fun t => c736 h _x6 t _x17 _x16 _x13 _x15
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c14 h h2 t)
  have h5 : ¬ p false 0 3 := fun t => c12267 h t _x13 _x21 _x4 _x16 h3 h2 _x15 _x1 _x7 _x8 _x6
  have h6 : ¬ p true 0 3 := fun t => c307 h t h0 _x32 h1 h4 _x33
  exact c3 h h5 h6
theorem c12835 (_x1 : ¬ p false 0 1) (_x33 : p true 2 3) (_x32 : p true 1 6) (_x21 : ¬ p false 5 6) (_x40 : p true 4 5) (_x23 : p true 0 2) (_x16 : p false 3 4) (_x20 : p false 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h2 : ¬ p true 0 4 := fun t => c441 h t _x23 h0 _x32 h1 _x40
  have h3 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h2)
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h6 : ¬ p true 2 4 := fun t => c429 h _x23 h5 _x32 h1 _x40 t
  have h7 : ¬ p true 3 5 := fun t => c309 h _x23 h5 _x32 h1 t _x33
  have h8 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h6)
  have h9 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h7)
  have h10 : ¬ p false 2 6 := fun t => c12834 h t h9 h8 _x1 _x33 h3 _x32 _x21 _x16 _x7 h4 _x6
  have h11 : p true 2 6 := Classical.byContradiction (fun t => c15 h h10 t)
  have h12 : ¬ p true 1 4 := fun t => c401 h _x23 h5 t _x40 h1 h11
  have h13 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h12)
  have h14 : ¬ p false 0 5 := fun t => c614 h _x6 t h9 h4 h13 _x20
  have h15 : p true 0 5 := Classical.byContradiction (fun t => c5 h h14 t)
  have h16 : ¬ p true 4 6 := fun t => c439 h h15 _x23 h0 _x32 t _x40
  have h17 : ¬ p true 0 3 := fun t => c357 h h15 t _x33 h0 _x32 h1
  exact c12828 h h9 h12 h11 h17 h16 h6 h5 h2 _x32 h1 _x23 _x20 h0 _x29 _x6
theorem c12836 (_x17 : p false 3 5) (_x13 : ¬ p false 2 4) (_x32 : p true 1 6) (_x21 : ¬ p false 5 6) (_x19 : ¬ p false 4 5) (_x37 : ¬ p true 3 4) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h2 : ¬ p false 0 2 := fun t => c12823 h t _x37 _x7 _x29 _x27
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c2 h h2 t)
  have h4 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h5 : ¬ p true 0 1 := fun t => c429 h h3 t _x32 h0 h1 h4
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 _x27)
  have h8 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h9 : ¬ p false 2 3 := fun t => c12833 h t _x32 _x21 _x19 _x37 _x7 _x29 _x27
  have h10 : p true 2 3 := Classical.byContradiction (fun t => c12 h h9 t)
  have h11 : p false 0 1 := Classical.byContradiction (fun t => c12835 h t h10 _x32 _x21 h1 h3 h8 h7 _x7 _x29 h6)
  have h12 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h13 : ¬ p true 0 4 := fun t => c441 h t h3 h12 _x32 h0 h1
  have h14 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h15 : ¬ p false 1 5 := fun t => c526 h h6 h11 t _x17 h8 h7
  have h16 : p true 1 5 := Classical.byContradiction (fun t => c10 h h15 t)
  have h17 : p false 0 5 := Classical.byContradiction (fun t => c1534 h h2 _x7 h9 _x13 t h15 _x19 _x21)
  have h18 : ¬ p true 3 6 := fun t => c859 h _x32 h16 h1 h4 h10 t
  have h19 : ¬ p false 1 4 := fun t => c614 h h6 h17 _x17 h14 t h7
  have h20 : p true 1 4 := Classical.byContradiction (fun t => c9 h h19 t)
  have h21 : ¬ p true 0 5 := fun t => c445 h t h3 h4 h20 _x32 h0
  have h22 : ¬ p true 3 5 := fun t => c827 h _x32 h20 h4 h10 t h0
  exact c993 h h5 h13 h21 _x27 _x29 _x37 h22 h18
theorem c12837 (_x13 : ¬ p false 2 4) (_x32 : p true 1 6) (_x21 : ¬ p false 5 6) (_x19 : ¬ p false 4 5) (_x37 : ¬ p true 3 4) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : ¬ p false 2 3 := fun t => c12833 h t _x32 _x21 _x19 _x37 _x7 _x29 _x27
  have h1 : ¬ p false 0 2 := fun t => c12823 h t _x37 _x7 _x29 _x27
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 _x27)
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h6 : ¬ p false 3 5 := fun t => c12836 h t _x13 _x32 _x21 _x19 _x37 _x7 _x29 _x27
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c1533 h h1 _x7 h0 _x13 t h6 _x19 _x21)
  have h8 : p false 1 5 := Classical.byContradiction (fun t => c1532 h h1 _x7 h0 _x13 t h6 _x19 _x21)
  exact c610 h h5 h7 h8 h4 h2 h3
theorem c12838 (_x17 : p false 3 5) (_x32 : p true 1 6) (_x21 : ¬ p false 5 6) (_x19 : ¬ p false 4 5) (_x37 : ¬ p true 3 4) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 _x27)
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h3 : ¬ p false 0 2 := fun t => c12823 h t _x37 _x7 _x29 _x27
  have h4 : p true 0 2 := Classical.byContradiction (fun t => c2 h h3 t)
  have h5 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h6 : ¬ p false 2 3 := fun t => c12833 h t _x32 _x21 _x19 _x37 _x7 _x29 _x27
  have h7 : p true 2 3 := Classical.byContradiction (fun t => c12 h h6 t)
  have h8 : p false 0 1 := Classical.byContradiction (fun t => c12835 h t h7 _x32 _x21 h5 h4 h2 h1 _x7 _x29 h0)
  have h9 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h10 : p false 2 4 := Classical.byContradiction (fun t => c12837 h t _x32 _x21 _x19 _x37 _x7 _x29 _x27)
  have h11 : ¬ p false 2 6 := fun t => c158 h h0 h8 h9 h2 h10 t
  have h12 : p true 2 6 := Classical.byContradiction (fun t => c15 h h11 t)
  have h13 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h14 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h15 : ¬ p true 0 4 := fun t => c441 h t h4 h13 _x32 h14 h5
  have h16 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h15)
  have h17 : ¬ p false 1 5 := fun t => c526 h h0 h8 t _x17 h2 h1
  have h18 : ¬ p false 2 5 := fun t => c42 h h16 h8 h9 _x17 t h10
  have h19 : p false 0 5 := Classical.byContradiction (fun t => c1529 h h3 _x7 h6 h11 t h17 _x19 _x21)
  have h20 : p true 2 5 := Classical.byContradiction (fun t => c14 h h18 t)
  have h21 : ¬ p false 1 4 := fun t => c614 h h0 h19 _x17 h9 t h1
  have h22 : p true 1 4 := Classical.byContradiction (fun t => c9 h h21 t)
  have h23 : ¬ p true 0 1 := fun t => c401 h h4 t h22 h5 h14 h12
  have h24 : ¬ p true 0 5 := fun t => c459 h t h4 h12 _x32 h22 h5
  exact c12769 h h22 h24 h23 h15 _x32 h12 h5 h7 h20 _x37 _x29 _x27
theorem c12839 (_x32 : p true 1 6) (_x21 : ¬ p false 5 6) (_x19 : ¬ p false 4 5) (_x37 : ¬ p true 3 4) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h1 : ¬ p false 0 2 := fun t => c12823 h t _x37 _x7 _x29 _x27
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h h1 t)
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 _x27)
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h7 : ¬ p false 2 3 := fun t => c12833 h t _x32 _x21 _x19 _x37 _x7 _x29 _x27
  have h8 : p true 2 3 := Classical.byContradiction (fun t => c12 h h7 t)
  have h9 : p false 0 1 := Classical.byContradiction (fun t => c12835 h t h8 _x32 _x21 h0 h2 h3 h4 _x7 _x29 h6)
  have h10 : p false 2 4 := Classical.byContradiction (fun t => c12837 h t _x32 _x21 _x19 _x37 _x7 _x29 _x27)
  have h11 : ¬ p false 2 6 := fun t => c158 h h6 h9 h5 h3 h10 t
  have h12 : ¬ p false 3 5 := fun t => c12838 h t _x32 _x21 _x19 _x37 _x7 _x29 _x27
  have h13 : p false 0 5 := Classical.byContradiction (fun t => c1528 h h1 _x7 h7 h11 t h12 _x19 _x21)
  have h14 : p false 1 5 := Classical.byContradiction (fun t => c1527 h h1 _x7 h7 h11 t h12 _x19 _x21)
  exact c610 h h6 h13 h14 h5 h3 h4
theorem c12840 (_x33 : ¬ p true 2 3) (_x30 : p true 1 4) (_x36 : ¬ p true 2 6) (_x41 : ¬ p true 4 6) (_x35 : p true 2 5) (_x25 : p true 0 4) (_x32 : ¬ p true 1 6) (_x37 : ¬ p true 3 4) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 0 3 := Classical.byContradiction (fun t => c1761 h t _x29 _x33 _x37 _x27 _x32 _x36 _x41)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c1741 h _x29 _x33 _x37 t _x27 _x32 _x36 _x41)
  exact c129 h _x25 h0 h1 _x35 _x28 _x30
theorem c12841 (_x13 : p false 2 4) (_x17 : p false 3 5) (_x1 : ¬ p false 0 1) (_x12 : p false 2 3) (_x21 : ¬ p false 5 6) (_x19 : ¬ p false 4 5) (_x37 : ¬ p true 3 4) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : ¬ p true 1 6 := fun t => c12839 h t _x21 _x19 _x37 _x7 _x29 _x27
  have h2 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h1)
  have h3 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h4 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h5 : ¬ p false 0 2 := fun t => c12823 h t _x37 _x7 _x29 _x27
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 _x27)
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h9 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h10 : ¬ p false 0 4 := fun t => c256 h h9 t _x13 _x12 h8 h2
  have h11 : ¬ p false 1 5 := fun t => c854 h h2 t _x17 _x12 _x13 h6
  have h12 : ¬ p false 2 5 := fun t => c810 h h2 h8 _x17 t _x13 h6
  have h13 : p true 0 4 := Classical.byContradiction (fun t => c4 h h10 t)
  have h14 : p true 1 5 := Classical.byContradiction (fun t => c10 h h11 t)
  have h15 : p false 0 3 := Classical.byContradiction (fun t => c1084 h _x1 h5 t h10 h11 h12 _x19 _x21)
  have h16 : p true 2 5 := Classical.byContradiction (fun t => c14 h h12 t)
  have h17 : ¬ p true 4 6 := fun t => c389 h h13 h0 h7 h16 h3 t
  have h18 : ¬ p true 2 6 := fun t => c393 h h13 h0 h7 t h3 h4
  have h19 : ¬ p false 1 4 := fun t => c238 h h9 h15 _x12 _x13 t h2
  have h20 : p true 1 4 := Classical.byContradiction (fun t => c9 h h19 t)
  have h21 : p true 2 3 := Classical.byContradiction (fun t => c12840 h t h20 h18 h17 h16 h13 h1 _x37 h7 _x29 _x27)
  have h22 : ¬ p true 3 5 := fun t => c25 h h13 h0 h7 h21 t h4
  have h23 : ¬ p true 0 3 := fun t => c117 h h13 t h21 h7 h14 h4
  exact c1751 h h23 _x29 _x37 h22 _x27 h1 h18 h17
theorem c12842 (_x41 : ¬ p true 4 6) (_x33 : ¬ p true 2 3) (_x36 : ¬ p true 2 6) (_x34 : p true 2 4) (_x22 : p true 0 1) (_x32 : ¬ p true 1 6) (_x40 : p true 4 5) (_x37 : ¬ p true 3 4) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 0 3 := Classical.byContradiction (fun t => c1761 h t _x29 _x33 _x37 _x27 _x32 _x36 _x41)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c1741 h _x29 _x33 _x37 t _x27 _x32 _x36 _x41)
  exact c29 h h0 _x22 _x28 _x34 _x40 h1
theorem c12843 (_x41 : p true 4 6) (_x25 : p true 0 4) (_x15 : p false 2 6) (_x22 : p true 0 1) (_x42 : p true 5 6) (_x23 : p true 0 2) (_x16 : p false 3 4) (_x20 : p false 4 6) (_x28 : p true 1 2) (_x8 : p false 1 3) : False := by
  have h0 : ¬ p true 1 5 := fun t => c437 h _x25 _x23 _x28 t _x42 _x41
  have h1 : ¬ p true 2 5 := fun t => c389 h _x25 _x22 _x28 t _x42 _x41
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h0)
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h1)
  exact c808 h h2 _x8 _x16 _x20 _x15 h3
theorem c12844 (_x25 : p true 0 4) (_x34 : p true 2 4) (_x17 : p false 3 5) (_x15 : p false 2 6) (_x22 : p true 0 1) (_x12 : p false 2 3) (_x32 : ¬ p true 1 6) (_x42 : p true 5 6) (_x40 : p true 4 5) (_x37 : ¬ p true 3 4) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : ¬ p false 0 2 := fun t => c12823 h t _x37 _x7 _x29 _x27
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c2 h h0 t)
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 _x27)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h6 : ¬ p true 2 6 := fun t => c393 h _x25 _x22 h4 t _x42 _x40
  have h7 : ¬ p true 4 6 := fun t => c12843 h t _x25 _x15 _x22 _x42 h1 h2 h3 h4 h5
  have h8 : p true 2 3 := Classical.byContradiction (fun t => c12842 h h7 t h6 _x34 _x22 _x32 _x40 _x37 h4 _x29 _x27)
  have h9 : ¬ p true 3 5 := fun t => c25 h _x25 _x22 h4 h8 t _x40
  have h10 : p true 0 3 := Classical.byContradiction (fun t => c1751 h t _x29 _x37 h9 _x27 _x32 h6 h7)
  have h11 : ¬ p true 1 5 := fun t => c67 h h10 _x22 t _x40 _x34 h8
  have h12 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h11)
  have h13 : ¬ p false 1 4 := fun t => c846 h h12 t h3 _x15 _x12 _x17
  have h14 : ¬ p false 2 5 := fun t => c808 h h12 h5 h2 h3 _x15 t
  have h15 : p true 1 4 := Classical.byContradiction (fun t => c9 h h13 t)
  have h16 : p true 2 5 := Classical.byContradiction (fun t => c14 h h14 t)
  exact c55 h h10 _x22 h15 _x40 h16 h8
theorem c12845 (_x17 : p false 3 5) (_x15 : p false 2 6) (_x1 : ¬ p false 0 1) (_x12 : p false 2 3) (_x21 : ¬ p false 5 6) (_x19 : ¬ p false 4 5) (_x37 : ¬ p true 3 4) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : ¬ p true 1 6 := fun t => c12839 h t _x21 _x19 _x37 _x7 _x29 _x27
  have h2 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h1)
  have h3 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h4 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h5 : ¬ p false 0 2 := fun t => c12823 h t _x37 _x7 _x29 _x27
  have h6 : p true 0 2 := Classical.byContradiction (fun t => c2 h h5 t)
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 _x27)
  have h8 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h9 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h10 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h11 : ¬ p false 2 4 := fun t => c12841 h t _x17 _x1 _x12 _x21 _x19 _x37 _x7 _x29 _x27
  have h12 : p true 2 4 := Classical.byContradiction (fun t => c13 h h11 t)
  have h13 : ¬ p true 0 4 := fun t => c12844 h t h12 _x17 _x15 h0 _x12 h1 h3 h4 _x37 _x7 _x29 _x27
  have h14 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h13)
  have h15 : ¬ p false 0 5 := fun t => c606 h t h14 h7 h2 h9 _x17
  have h16 : ¬ p false 1 4 := fun t => c252 h h10 h14 t h9 _x12 _x15
  have h17 : p true 0 5 := Classical.byContradiction (fun t => c5 h h15 t)
  have h18 : p true 1 4 := Classical.byContradiction (fun t => c9 h h16 t)
  have h19 : ¬ p true 4 6 := fun t => c433 h h17 h6 h8 h18 t h3
  have h20 : ¬ p true 2 6 := fun t => c401 h h6 h0 h18 h4 h3 t
  have h21 : p true 2 3 := Classical.byContradiction (fun t => c12842 h h19 t h20 h12 h0 h1 h4 _x37 h8 _x29 _x27)
  have h22 : ¬ p true 3 5 := fun t => c57 h h6 h0 h18 h4 t h21
  have h23 : ¬ p true 0 3 := fun t => c115 h h17 t h21 h8 h18 h4
  exact c1751 h h23 _x29 _x37 h22 _x27 h1 h20 h19
theorem c12846 (_x13 : p false 2 4) (_x15 : p false 2 6) (_x1 : ¬ p false 0 1) (_x12 : p false 2 3) (_x21 : ¬ p false 5 6) (_x19 : ¬ p false 4 5) (_x37 : ¬ p true 3 4) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : ¬ p false 3 5 := fun t => c12845 h t _x15 _x1 _x12 _x21 _x19 _x37 _x7 _x29 _x27
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h h0 t)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : ¬ p true 1 6 := fun t => c12839 h t _x21 _x19 _x37 _x7 _x29 _x27
  have h4 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h3)
  have h5 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h6 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h7 : ¬ p false 0 2 := fun t => c12823 h t _x37 _x7 _x29 _x27
  have h8 : p true 0 2 := Classical.byContradiction (fun t => c2 h h7 t)
  have h9 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h10 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 _x27)
  have h11 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h12 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h13 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h14 : ¬ p false 0 4 := fun t => c256 h h13 t _x13 _x12 h12 h4
  have h15 : p true 0 4 := Classical.byContradiction (fun t => c4 h h14 t)
  have h16 : ¬ p true 2 6 := fun t => c393 h h15 h2 h11 t h5 h6
  have h17 : ¬ p true 4 6 := fun t => c12843 h t h15 _x15 h2 h5 h8 h9 h10 h11 h12
  have h18 : ¬ p true 2 3 := fun t => c25 h h15 h2 h11 t h1 h6
  have h19 : p true 0 3 := Classical.byContradiction (fun t => c1761 h t _x29 h18 _x37 _x27 h3 h16 h17)
  have h20 : ¬ p true 1 4 := fun t => c77 h h19 h8 h11 t h6 h1
  have h21 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h20)
  have h22 : ¬ p false 0 3 := fun t => c230 h h13 t h12 h21 _x13 _x15
  have h23 : p false 1 5 := Classical.byContradiction (fun t => c1083 h _x1 h7 h22 h14 t h0 _x19 _x21)
  have h24 : p false 2 5 := Classical.byContradiction (fun t => c1082 h _x1 h7 h22 h14 t h0 _x19 _x21)
  exact c808 h h23 h12 h9 h10 _x15 h24
theorem c12847 (_x25 : p true 0 4) (_x34 : p true 2 4) (_x38 : p true 3 5) (_x15 : p false 2 6) (_x22 : p true 0 1) (_x32 : ¬ p true 1 6) (_x42 : p true 5 6) (_x40 : p true 4 5) (_x37 : ¬ p true 3 4) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : ¬ p false 0 2 := fun t => c12823 h t _x37 _x7 _x29 _x27
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c2 h h0 t)
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 _x27)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h6 : ¬ p true 2 6 := fun t => c393 h _x25 _x22 h4 t _x42 _x40
  have h7 : ¬ p true 4 6 := fun t => c12843 h t _x25 _x15 _x22 _x42 h1 h2 h3 h4 h5
  have h8 : ¬ p true 2 3 := fun t => c25 h _x25 _x22 h4 t _x38 _x40
  exact c12842 h h7 h8 h6 _x34 _x22 _x32 _x40 _x37 h4 _x29 _x27
theorem c12848 (_x15 : p false 2 6) (_x1 : ¬ p false 0 1) (_x12 : p false 2 3) (_x21 : ¬ p false 5 6) (_x19 : ¬ p false 4 5) (_x37 : ¬ p true 3 4) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : ¬ p true 1 6 := fun t => c12839 h t _x21 _x19 _x37 _x7 _x29 _x27
  have h2 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h1)
  have h3 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h4 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h5 : ¬ p false 0 2 := fun t => c12823 h t _x37 _x7 _x29 _x27
  have h6 : p true 0 2 := Classical.byContradiction (fun t => c2 h h5 t)
  have h7 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h8 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h9 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h10 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h11 : ¬ p false 3 5 := fun t => c12845 h t _x15 _x1 _x12 _x21 _x19 _x37 _x7 _x29 _x27
  have h12 : p true 3 5 := Classical.byContradiction (fun t => c17 h h11 t)
  have h13 : ¬ p false 2 4 := fun t => c12846 h t _x15 _x1 _x12 _x21 _x19 _x37 _x7 _x29 _x27
  have h14 : p true 2 4 := Classical.byContradiction (fun t => c13 h h13 t)
  have h15 : ¬ p true 0 4 := fun t => c12847 h t h14 h12 _x15 h0 h1 h3 h4 _x37 _x7 _x29 _x27
  have h16 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h15)
  have h17 : ¬ p false 1 4 := fun t => c252 h h10 h16 t h9 _x12 _x15
  have h18 : p true 1 4 := Classical.byContradiction (fun t => c9 h h17 t)
  have h19 : ¬ p true 2 6 := fun t => c401 h h6 h0 h18 h4 h3 t
  have h20 : ¬ p true 2 3 := fun t => c57 h h6 h0 h18 h4 h12 t
  have h21 : p true 4 6 := Classical.byContradiction (fun t => c12842 h t h20 h19 h14 h0 h1 h4 _x37 h8 _x29 _x27)
  have h22 : p false 0 5 := Classical.byContradiction (fun t => c12057 h _x15 _x21 h7 t _x12 h16 h11 _x1 h21 _x7 h9 h10)
  have h23 : ¬ p false 2 5 := fun t => c376 h h10 h22 t _x12 h9 h2
  exact c12050 h _x15 h7 h22 h23 _x12 h16 h11 _x1 h21 _x7 h9 h10
theorem c12849 (_x17 : p false 3 5) (_x13 : ¬ p false 2 4) (_x4 : p false 0 4) (_x15 : ¬ p false 2 6) (_x11 : p false 1 6) (_x21 : ¬ p false 5 6) (_x19 : ¬ p false 4 5) (_x2 : ¬ p false 0 2) (_x16 : p false 3 4) (_x20 : p false 4 6) (_x7 : ¬ p false 1 2) (_x8 : p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p false 0 5 := fun t => c606 h t _x4 _x20 _x11 _x8 _x17
  have h1 : ¬ p false 1 5 := fun t => c598 h _x6 _x4 _x16 _x17 t _x11
  exact c1524 h _x2 _x7 _x13 _x15 h0 h1 _x19 _x21
theorem c12850 (_x13 : ¬ p false 2 4) (_x4 : p false 0 4) (_x6 : p false 0 6) (_x15 : ¬ p false 2 6) (_x11 : p false 1 6) (_x21 : ¬ p false 5 6) (_x19 : ¬ p false 4 5) (_x2 : ¬ p false 0 2) (_x16 : p false 3 4) (_x20 : p false 4 6) (_x7 : ¬ p false 1 2) (_x8 : p false 1 3) : False := by
  have h0 : ¬ p false 3 5 := fun t => c12849 h t _x13 _x4 _x15 _x11 _x21 _x19 _x2 _x16 _x20 _x7 _x8 _x6
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c1522 h _x2 _x7 _x13 _x15 t h0 _x19 _x21)
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c1523 h _x2 _x7 _x13 _x15 t h0 _x19 _x21)
  exact c610 h _x6 h2 h1 _x8 _x16 _x20
theorem c12851 (_x1 : ¬ p false 0 1) (_x12 : p false 2 3) (_x21 : ¬ p false 5 6) (_x19 : ¬ p false 4 5) (_x37 : ¬ p true 3 4) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : ¬ p true 1 6 := fun t => c12839 h t _x21 _x19 _x37 _x7 _x29 _x27
  have h1 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h0)
  have h2 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h4 : ¬ p false 0 2 := fun t => c12823 h t _x37 _x7 _x29 _x27
  have h5 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 _x27)
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h9 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h10 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h11 : ¬ p false 2 6 := fun t => c12848 h t _x1 _x12 _x21 _x19 _x37 _x7 _x29 _x27
  have h12 : p true 2 6 := Classical.byContradiction (fun t => c15 h h11 t)
  have h13 : ¬ p true 0 4 := fun t => c393 h t h10 h7 h12 h2 h3
  have h14 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h13)
  have h15 : ¬ p false 2 4 := fun t => c256 h h9 h14 t _x12 h8 h1
  exact c12850 h h15 h14 h9 h11 h1 _x21 _x19 h4 h5 h6 _x7 h8
theorem c12852 (_x17 : p false 3 5) (_x15 : p false 2 6) (_x1 : p false 0 1) (_x12 : p false 2 3) (_x32 : ¬ p true 1 6) (_x42 : p true 5 6) (_x23 : p true 0 2) (_x37 : ¬ p true 3 4) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h1 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h2 : ¬ p false 0 4 := fun t => c178 h t _x1 h1 _x15 _x12 h0
  have h3 : p true 0 4 := Classical.byContradiction (fun t => c4 h h2 t)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h5 : ¬ p false 1 4 := fun t => c170 h h4 _x1 t h0 _x12 _x15
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c9 h h5 t)
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h8 : ¬ p false 1 5 := fun t => c290 h h4 _x1 t _x17 _x12 _x15
  have h9 : ¬ p false 2 5 := fun t => c278 h h4 _x1 h7 _x17 t _x15
  have h10 : ¬ p false 0 5 := fun t => c298 h t _x1 h1 _x15 _x12 _x17
  have h11 : p true 1 5 := Classical.byContradiction (fun t => c10 h h8 t)
  have h12 : p true 2 5 := Classical.byContradiction (fun t => c14 h h9 t)
  have h13 : p true 0 5 := Classical.byContradiction (fun t => c5 h h10 t)
  have h14 : ¬ p true 2 6 := fun t => c465 h h3 _x23 t _x42 h11 h6
  have h15 : ¬ p true 4 6 := fun t => c437 h h3 _x23 _x28 h11 _x42 t
  have h16 : p true 2 3 := Classical.byContradiction (fun t => c12840 h t h6 h14 h15 h12 h3 _x32 _x37 _x28 _x29 _x27)
  have h17 : ¬ p true 3 5 := fun t => c131 h h13 h3 h6 _x28 h16 t
  have h18 : ¬ p true 0 3 := fun t => c121 h h3 t h16 h12 h11 h6
  exact c1751 h h18 _x29 _x37 h17 _x27 _x32 h14 h15
theorem c12853 (_x41 : p true 4 6) (_x25 : p true 0 4) (_x30 : p true 1 4) (_x42 : p true 5 6) (_x23 : p true 0 2) (_x16 : p false 3 4) (_x20 : p false 4 6) (_x28 : p true 1 2) (_x8 : p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p true 1 5 := fun t => c437 h _x25 _x23 _x28 t _x42 _x41
  have h1 : ¬ p true 0 5 := fun t => c433 h t _x23 _x28 _x30 _x41 _x42
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h0)
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  exact c610 h _x6 h3 h2 _x8 _x16 _x20
theorem c12854 (_x36 : p true 2 6) (_x25 : p true 0 4) (_x30 : p true 1 4) (_x42 : p true 5 6) (_x23 : p true 0 2) (_x16 : p false 3 4) (_x20 : p false 4 6) (_x28 : p true 1 2) (_x8 : p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p true 0 5 := fun t => c469 h t _x25 _x30 _x28 _x36 _x42
  have h1 : ¬ p true 1 5 := fun t => c465 h _x25 _x23 _x36 _x42 t _x30
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h0)
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h1)
  exact c610 h _x6 h2 h3 _x8 _x16 _x20
theorem c12855 (_x15 : p false 2 6) (_x1 : p false 0 1) (_x12 : p false 2 3) (_x32 : ¬ p true 1 6) (_x42 : p true 5 6) (_x40 : p true 4 5) (_x37 : ¬ p true 3 4) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h1 : ¬ p false 0 2 := fun t => c12823 h t _x37 _x7 _x29 _x27
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h h1 t)
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 _x27)
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h8 : ¬ p false 1 4 := fun t => c170 h h7 _x1 t h3 _x12 _x15
  have h9 : ¬ p false 0 4 := fun t => c178 h t _x1 h0 _x15 _x12 h3
  have h10 : p true 1 4 := Classical.byContradiction (fun t => c9 h h8 t)
  have h11 : p true 0 4 := Classical.byContradiction (fun t => c4 h h9 t)
  have h12 : ¬ p false 3 5 := fun t => c12852 h t _x15 _x1 _x12 _x32 _x42 h2 _x37 h5 _x29 _x27
  have h13 : p true 3 5 := Classical.byContradiction (fun t => c17 h h12 t)
  have h14 : ¬ p true 0 3 := fun t => c77 h t h2 h5 h10 _x40 h13
  have h15 : ¬ p true 4 6 := fun t => c12853 h t h11 h10 _x42 h2 h3 h4 h5 h6 h7
  have h16 : ¬ p true 2 6 := fun t => c12854 h t h11 h10 _x42 h2 h3 h4 h5 h6 h7
  have h17 : p true 2 3 := Classical.byContradiction (fun t => c1761 h h14 _x29 t _x37 _x27 _x32 h16 h15)
  have h18 : ¬ p true 0 5 := fun t => c131 h t h11 h10 h5 h17 h13
  have h19 : ¬ p true 1 5 := fun t => c89 h h11 h2 h17 h13 t h10
  have h20 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h18)
  have h21 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h19)
  exact c610 h h7 h20 h21 h6 h3 h4
theorem c12856 (_x17 : p false 3 5) (_x9 : p false 1 4) (_x15 : ¬ p false 2 6) (_x13 : ¬ p false 2 4) (_x1 : p false 0 1) (_x21 : ¬ p false 5 6) (_x19 : ¬ p false 4 5) (_x2 : ¬ p false 0 2) (_x16 : p false 3 4) (_x20 : p false 4 6) (_x7 : ¬ p false 1 2) (_x8 : p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p false 1 5 := fun t => c526 h _x6 _x1 t _x17 _x16 _x20
  have h1 : ¬ p false 0 5 := fun t => c614 h _x6 t _x17 _x8 _x9 _x20
  exact c1524 h _x2 _x7 _x13 _x15 h1 h0 _x19 _x21
theorem c12857 (_x9 : p false 1 4) (_x15 : ¬ p false 2 6) (_x6 : p false 0 6) (_x13 : ¬ p false 2 4) (_x1 : p false 0 1) (_x21 : ¬ p false 5 6) (_x19 : ¬ p false 4 5) (_x2 : ¬ p false 0 2) (_x16 : p false 3 4) (_x20 : p false 4 6) (_x7 : ¬ p false 1 2) (_x8 : p false 1 3) : False := by
  have h0 : ¬ p false 3 5 := fun t => c12856 h t _x9 _x15 _x13 _x1 _x21 _x19 _x2 _x16 _x20 _x7 _x8 _x6
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c1522 h _x2 _x7 _x13 _x15 t h0 _x19 _x21)
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c1523 h _x2 _x7 _x13 _x15 t h0 _x19 _x21)
  exact c610 h _x6 h2 h1 _x8 _x16 _x20
theorem c12858 (_x12 : p false 2 3) (_x21 : ¬ p false 5 6) (_x19 : ¬ p false 4 5) (_x37 : ¬ p true 3 4) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : ¬ p true 1 6 := fun t => c12839 h t _x21 _x19 _x37 _x7 _x29 _x27
  have h1 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h0)
  have h2 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h4 : ¬ p false 0 2 := fun t => c12823 h t _x37 _x7 _x29 _x27
  have h5 : p true 0 2 := Classical.byContradiction (fun t => c2 h h4 t)
  have h6 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 _x27)
  have h8 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h9 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h10 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h11 : p false 0 1 := Classical.byContradiction (fun t => c12851 h t _x12 _x21 _x19 _x37 _x7 _x29 _x27)
  have h12 : ¬ p false 2 4 := fun t => c154 h h10 h11 h9 _x12 t h7
  have h13 : ¬ p false 2 6 := fun t => c12855 h t h11 _x12 h0 h2 h3 _x37 _x7 _x29 _x27
  have h14 : p true 2 6 := Classical.byContradiction (fun t => c15 h h13 t)
  have h15 : ¬ p false 0 4 := fun t => c12850 h h12 t h10 h13 h1 _x21 _x19 h4 h6 h7 _x7 h9
  have h16 : p true 0 4 := Classical.byContradiction (fun t => c4 h h15 t)
  have h17 : ¬ p true 1 4 := fun t => c12854 h h14 h16 t h2 h5 h6 h7 h8 h9 h10
  have h18 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h17)
  exact c12857 h h18 h13 h10 h12 h11 _x21 _x19 h4 h6 h7 _x7 h9
theorem c12859 (_x25 : p true 0 4) (_x15 : p false 2 6) (_x1 : ¬ p false 0 1) (_x12 : ¬ p false 2 3) (_x32 : ¬ p true 1 6) (_x42 : p true 5 6) (_x40 : p true 4 5) (_x37 : ¬ p true 3 4) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h2 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h3 : ¬ p false 0 2 := fun t => c12823 h t _x37 _x7 _x29 _x27
  have h4 : p true 0 2 := Classical.byContradiction (fun t => c2 h h3 t)
  have h5 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 _x27)
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h9 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h10 : ¬ p true 2 6 := fun t => c393 h _x25 h0 h7 t _x42 _x40
  have h11 : ¬ p true 4 6 := fun t => c12843 h t _x25 _x15 h0 _x42 h4 h5 h6 h7 h8
  have h12 : ¬ p true 3 5 := fun t => c25 h _x25 h0 h7 h1 t _x40
  have h13 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h12)
  have h14 : p true 0 3 := Classical.byContradiction (fun t => c1751 h t _x29 _x37 h12 _x27 _x32 h10 h11)
  have h15 : ¬ p true 1 5 := fun t => c117 h _x25 h14 h1 h7 t _x40
  have h16 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h15)
  have h17 : ¬ p false 2 5 := fun t => c808 h h16 h8 h5 h6 _x15 t
  have h18 : ¬ p false 0 5 := fun t => c610 h h9 t h16 h8 h5 h6
  have h19 : ¬ p false 0 4 := fun t => c598 h h9 t h5 h13 h16 h2
  have h20 : ¬ p false 2 4 := fun t => c856 h h2 h16 h13 h5 t _x15
  have h21 : p true 2 5 := Classical.byContradiction (fun t => c14 h h17 t)
  have h22 : p false 0 3 := Classical.byContradiction (fun t => c936 h _x1 t h19 h18 _x7 _x12 h20 h17)
  have h23 : ¬ p true 1 4 := fun t => c55 h h14 h0 t _x40 h21 h1
  have h24 : ¬ p false 1 4 := fun t => c570 h h9 h22 h13 h16 t h6
  exact c9 h h24 h23
theorem c12860 (_x17 : p false 3 5) (_x24 : p true 0 3) (_x25 : ¬ p true 0 4) (_x22 : p true 0 1) (_x33 : p true 2 3) (_x32 : ¬ p true 1 6) (_x42 : p true 5 6) (_x40 : p true 4 5) (_x16 : p false 3 4) (_x20 : p false 4 6) (_x28 : p true 1 2) (_x8 : p false 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h1 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h3 : ¬ p false 0 5 := fun t => c606 h t h0 _x20 h1 _x8 _x17
  have h4 : ¬ p false 1 5 := fun t => c598 h h2 h0 _x16 _x17 t h1
  have h5 : p true 0 5 := Classical.byContradiction (fun t => c5 h h3 t)
  have h6 : p true 1 5 := Classical.byContradiction (fun t => c10 h h4 t)
  have h7 : ¬ p true 3 6 := fun t => c265 h h5 _x22 _x28 _x33 t _x42
  have h8 : ¬ p true 1 4 := fun t => c115 h h5 _x24 _x33 _x28 t _x40
  have h9 : ¬ p true 2 4 := fun t => c67 h _x24 _x22 h6 _x40 t _x33
  have h10 : ¬ p true 2 6 := fun t => c295 h _x24 _x22 h6 _x42 t _x33
  exact c8241 h _x32 h8 _x27 _x33 h9 _x22 h7 h10 _x28 _x25 h5
theorem c12861 (_x24 : p true 0 3) (_x25 : ¬ p true 0 4) (_x15 : p false 2 6) (_x22 : p true 0 1) (_x33 : p true 2 3) (_x32 : ¬ p true 1 6) (_x42 : p true 5 6) (_x40 : p true 4 5) (_x23 : p true 0 2) (_x37 : ¬ p true 3 4) (_x20 : p false 4 6) (_x28 : p true 1 2) (_x8 : p false 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h1 : ¬ p false 3 5 := fun t => c12860 h t _x24 _x25 _x22 _x33 _x32 _x42 _x40 h0 _x20 _x28 _x8 _x27
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h h1 t)
  have h3 : ¬ p true 1 4 := fun t => c77 h _x24 _x23 _x28 t _x40 h2
  have h4 : ¬ p true 2 6 := fun t => c273 h _x24 _x22 _x28 t _x42 h2
  have h5 : ¬ p true 2 4 := fun t => c29 h _x24 _x22 _x28 t _x40 h2
  have h6 : p true 3 6 := Classical.byContradiction (fun t => c1861 h _x25 h3 h5 _x37 _x27 _x32 h4 t)
  have h7 : ¬ p true 2 5 := fun t => c269 h _x24 _x22 _x28 t _x42 h6
  have h8 : ¬ p true 1 5 := fun t => c317 h _x24 _x23 _x28 t _x42 h6
  have h9 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h7)
  have h10 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h8)
  exact c808 h h10 _x8 h0 _x20 _x15 h9
theorem c12862 (_x17 : p false 3 5) (_x13 : ¬ p false 2 4) (_x4 : p false 0 4) (_x12 : ¬ p false 2 3) (_x11 : p false 1 6) (_x21 : ¬ p false 5 6) (_x19 : ¬ p false 4 5) (_x2 : ¬ p false 0 2) (_x16 : p false 3 4) (_x20 : p false 4 6) (_x7 : ¬ p false 1 2) (_x8 : p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p false 0 5 := fun t => c606 h t _x4 _x20 _x11 _x8 _x17
  have h1 : ¬ p false 1 5 := fun t => c598 h _x6 _x4 _x16 _x17 t _x11
  exact c1534 h _x2 _x7 _x12 _x13 h0 h1 _x19 _x21
theorem c12863 (_x13 : ¬ p false 2 4) (_x4 : p false 0 4) (_x6 : p false 0 6) (_x12 : ¬ p false 2 3) (_x11 : p false 1 6) (_x21 : ¬ p false 5 6) (_x19 : ¬ p false 4 5) (_x2 : ¬ p false 0 2) (_x16 : p false 3 4) (_x20 : p false 4 6) (_x7 : ¬ p false 1 2) (_x8 : p false 1 3) : False := by
  have h0 : ¬ p false 3 5 := fun t => c12862 h t _x13 _x4 _x12 _x11 _x21 _x19 _x2 _x16 _x20 _x7 _x8 _x6
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c1532 h _x2 _x7 _x12 _x13 t h0 _x19 _x21)
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c1533 h _x2 _x7 _x12 _x13 t h0 _x19 _x21)
  exact c610 h _x6 h2 h1 _x8 _x16 _x20
theorem c12864 (_x15 : p false 2 6) (_x1 : ¬ p false 0 1) (_x21 : ¬ p false 5 6) (_x19 : ¬ p false 4 5) (_x37 : ¬ p true 3 4) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : ¬ p false 2 3 := fun t => c12858 h t _x21 _x19 _x37 _x7 _x29 _x27
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c12 h h1 t)
  have h3 : ¬ p true 1 6 := fun t => c12839 h t _x21 _x19 _x37 _x7 _x29 _x27
  have h4 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h3)
  have h5 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h6 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h7 : ¬ p false 0 2 := fun t => c12823 h t _x37 _x7 _x29 _x27
  have h8 : p true 0 2 := Classical.byContradiction (fun t => c2 h h7 t)
  have h9 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h10 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 _x27)
  have h11 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h12 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h13 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h14 : ¬ p true 0 4 := fun t => c12859 h t _x15 _x1 h1 h3 h5 h6 _x37 _x7 _x29 _x27
  have h15 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h14)
  have h16 : ¬ p true 0 3 := fun t => c12861 h t h14 _x15 h0 h2 h3 h5 h6 h8 _x37 h10 h11 h12 _x27
  have h17 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h16)
  have h18 : ¬ p false 2 4 := fun t => c232 h h15 h17 h12 h4 _x15 t
  exact c12863 h h18 h15 h13 h1 h4 _x21 _x19 h7 h9 h10 _x7 h12
theorem c12865 (_x17 : p false 3 5) (_x4 : p false 0 4) (_x15 : ¬ p false 2 6) (_x12 : ¬ p false 2 3) (_x11 : p false 1 6) (_x21 : ¬ p false 5 6) (_x19 : ¬ p false 4 5) (_x2 : ¬ p false 0 2) (_x16 : p false 3 4) (_x20 : p false 4 6) (_x7 : ¬ p false 1 2) (_x8 : p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p false 0 5 := fun t => c606 h t _x4 _x20 _x11 _x8 _x17
  have h1 : ¬ p false 1 5 := fun t => c598 h _x6 _x4 _x16 _x17 t _x11
  exact c1529 h _x2 _x7 _x12 _x15 h0 h1 _x19 _x21
theorem c12866 (_x4 : p false 0 4) (_x15 : ¬ p false 2 6) (_x6 : p false 0 6) (_x12 : ¬ p false 2 3) (_x11 : p false 1 6) (_x21 : ¬ p false 5 6) (_x19 : ¬ p false 4 5) (_x2 : ¬ p false 0 2) (_x16 : p false 3 4) (_x20 : p false 4 6) (_x7 : ¬ p false 1 2) (_x8 : p false 1 3) : False := by
  have h0 : ¬ p false 3 5 := fun t => c12865 h t _x4 _x15 _x12 _x11 _x21 _x19 _x2 _x16 _x20 _x7 _x8 _x6
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c1528 h _x2 _x7 _x12 _x15 t h0 _x19 _x21)
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c1527 h _x2 _x7 _x12 _x15 t h0 _x19 _x21)
  exact c610 h _x6 h1 h2 _x8 _x16 _x20
theorem c12867 (_x1 : ¬ p false 0 1) (_x21 : ¬ p false 5 6) (_x19 : ¬ p false 4 5) (_x37 : ¬ p true 3 4) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : ¬ p false 2 3 := fun t => c12858 h t _x21 _x19 _x37 _x7 _x29 _x27
  have h1 : ¬ p true 1 6 := fun t => c12839 h t _x21 _x19 _x37 _x7 _x29 _x27
  have h2 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h1)
  have h3 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h4 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h5 : ¬ p false 0 2 := fun t => c12823 h t _x37 _x7 _x29 _x27
  have h6 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 _x27)
  have h8 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h9 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h10 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h11 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h12 : ¬ p false 2 6 := fun t => c12864 h t _x1 _x21 _x19 _x37 _x7 _x29 _x27
  have h13 : p true 2 6 := Classical.byContradiction (fun t => c15 h h12 t)
  have h14 : ¬ p true 0 4 := fun t => c393 h t h11 h8 h13 h3 h4
  have h15 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h14)
  exact c12866 h h15 h12 h10 h0 h2 _x21 _x19 h5 h6 h7 _x7 h9
theorem c12868 (_x17 : p false 3 5) (_x13 : ¬ p false 2 4) (_x1 : p false 0 1) (_x12 : ¬ p false 2 3) (_x11 : p false 1 6) (_x21 : ¬ p false 5 6) (_x19 : ¬ p false 4 5) (_x2 : ¬ p false 0 2) (_x16 : p false 3 4) (_x20 : p false 4 6) (_x7 : ¬ p false 1 2) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p false 1 5 := fun t => c526 h _x6 _x1 t _x17 _x16 _x20
  have h1 : ¬ p false 0 5 := fun t => c542 h t _x1 _x11 _x20 _x16 _x17
  exact c1534 h _x2 _x7 _x12 _x13 h1 h0 _x19 _x21
theorem c12869 (_x13 : ¬ p false 2 4) (_x1 : p false 0 1) (_x12 : ¬ p false 2 3) (_x11 : p false 1 6) (_x21 : ¬ p false 5 6) (_x19 : ¬ p false 4 5) (_x2 : ¬ p false 0 2) (_x16 : p false 3 4) (_x20 : p false 4 6) (_x7 : ¬ p false 1 2) (_x8 : p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p false 3 5 := fun t => c12868 h t _x13 _x1 _x12 _x11 _x21 _x19 _x2 _x16 _x20 _x7 _x6
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c1532 h _x2 _x7 _x12 _x13 t h0 _x19 _x21)
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c1533 h _x2 _x7 _x12 _x13 t h0 _x19 _x21)
  exact c610 h _x6 h2 h1 _x8 _x16 _x20
theorem c12870 (_x17 : p false 3 5) (_x15 : ¬ p false 2 6) (_x1 : p false 0 1) (_x12 : ¬ p false 2 3) (_x11 : p false 1 6) (_x21 : ¬ p false 5 6) (_x19 : ¬ p false 4 5) (_x2 : ¬ p false 0 2) (_x16 : p false 3 4) (_x20 : p false 4 6) (_x7 : ¬ p false 1 2) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p false 1 5 := fun t => c526 h _x6 _x1 t _x17 _x16 _x20
  have h1 : ¬ p false 0 5 := fun t => c542 h t _x1 _x11 _x20 _x16 _x17
  exact c1529 h _x2 _x7 _x12 _x15 h1 h0 _x19 _x21
theorem c12871 (_x1 : p false 0 1) (_x12 : ¬ p false 2 3) (_x6 : p false 0 6) (_x11 : p false 1 6) (_x21 : ¬ p false 5 6) (_x19 : ¬ p false 4 5) (_x2 : ¬ p false 0 2) (_x16 : p false 3 4) (_x20 : p false 4 6) (_x7 : ¬ p false 1 2) (_x8 : p false 1 3) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c12869 h t _x1 _x12 _x11 _x21 _x19 _x2 _x16 _x20 _x7 _x8 _x6)
  have h1 : ¬ p false 2 6 := fun t => c158 h _x6 _x1 _x8 _x16 h0 t
  have h2 : ¬ p false 3 5 := fun t => c12870 h t h1 _x1 _x12 _x11 _x21 _x19 _x2 _x16 _x20 _x7 _x6
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c1528 h _x2 _x7 _x12 h1 t h2 _x19 _x21)
  have h4 : p false 1 5 := Classical.byContradiction (fun t => c1527 h _x2 _x7 _x12 h1 t h2 _x19 _x21)
  exact c610 h _x6 h3 h4 _x8 _x16 _x20
theorem c12872 (_x21 : ¬ p false 5 6) (_x19 : ¬ p false 4 5) (_x37 : ¬ p true 3 4) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : ¬ p false 0 2 := fun t => c12823 h t _x37 _x7 _x29 _x27
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 _x27)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h5 : ¬ p true 1 6 := fun t => c12839 h t _x21 _x19 _x37 _x7 _x29 _x27
  have h6 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h5)
  have h7 : ¬ p false 2 3 := fun t => c12858 h t _x21 _x19 _x37 _x7 _x29 _x27
  have h8 : p false 0 1 := Classical.byContradiction (fun t => c12867 h t _x21 _x19 _x37 _x7 _x29 _x27)
  exact c12871 h h8 h7 h4 h6 _x21 _x19 h0 h1 h2 _x7 h3
theorem c12873 (_x33 : ¬ p true 2 3) (_x41 : ¬ p true 4 6) (_x36 : ¬ p true 2 6) (_x42 : ¬ p true 5 6) (_x30 : p true 1 4) (_x40 : p true 4 5) (_x23 : p true 0 2) (_x37 : ¬ p true 3 4) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 0 3 := Classical.byContradiction (fun t => c1758 h t _x29 _x33 _x37 _x27 _x36 _x41 _x42)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c1738 h _x29 _x33 _x37 t _x27 _x36 _x41 _x42)
  exact c77 h h0 _x23 _x28 _x30 _x40 h1
theorem c12874 (_x13 : p false 2 4) (_x17 : p false 3 5) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x22 : p true 0 1) (_x12 : p false 2 3) (_x19 : ¬ p false 4 5) (_x37 : ¬ p true 3 4) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c12872 h t _x19 _x37 _x7 _x29 _x27)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h2 : ¬ p false 0 2 := fun t => c12823 h t _x37 _x7 _x29 _x27
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c2 h h2 t)
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 _x27)
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h8 : ¬ p false 1 5 := fun t => c792 h t h6 _x12 _x13 h4 h0
  have h9 : ¬ p false 0 4 := fun t => c706 h h7 t _x13 _x12 _x17 h0
  have h10 : ¬ p false 1 4 := fun t => c816 h t h6 _x17 h0 _x15 _x13
  have h11 : ¬ p false 0 5 := fun t => c734 h h7 t _x17 _x12 _x13 h4
  have h12 : p true 1 5 := Classical.byContradiction (fun t => c10 h h8 t)
  have h13 : p true 0 4 := Classical.byContradiction (fun t => c4 h h9 t)
  have h14 : p true 1 4 := Classical.byContradiction (fun t => c9 h h10 t)
  have h15 : p true 0 5 := Classical.byContradiction (fun t => c5 h h11 t)
  have h16 : ¬ p true 5 6 := fun t => c441 h h13 h3 h5 _x32 t h1
  have h17 : ¬ p true 2 6 := fun t => c461 h h13 h3 t _x32 h12 h1
  have h18 : ¬ p true 4 6 := fun t => c439 h h15 h3 h5 _x32 t h1
  have h19 : p true 2 3 := Classical.byContradiction (fun t => c12873 h t h18 h17 h16 h14 h1 h3 _x37 h5 _x29 _x27)
  have h20 : ¬ p true 0 3 := fun t => c117 h h13 t h19 h5 h12 h1
  have h21 : ¬ p true 3 5 := fun t => c25 h h13 _x22 h5 h19 t h1
  exact c1748 h h20 _x29 _x37 h21 _x27 h17 h18 h16
theorem c12875 (_x33 : ¬ p true 2 3) (_x36 : ¬ p true 2 6) (_x41 : ¬ p true 4 6) (_x42 : ¬ p true 5 6) (_x34 : p true 2 4) (_x22 : p true 0 1) (_x40 : p true 4 5) (_x37 : ¬ p true 3 4) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 0 3 := Classical.byContradiction (fun t => c1758 h t _x29 _x33 _x37 _x27 _x36 _x41 _x42)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c1738 h _x29 _x33 _x37 t _x27 _x36 _x41 _x42)
  exact c29 h h0 _x22 _x28 _x34 _x40 h1
theorem c12876 (_x25 : p true 0 4) (_x33 : p true 2 3) (_x36 : ¬ p true 2 6) (_x41 : ¬ p true 4 6) (_x31 : p true 1 5) (_x42 : ¬ p true 5 6) (_x22 : p true 0 1) (_x40 : p true 4 5) (_x37 : ¬ p true 3 4) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : ¬ p true 0 3 := fun t => c117 h _x25 t _x33 _x28 _x31 _x40
  have h1 : ¬ p true 3 5 := fun t => c25 h _x25 _x22 _x28 _x33 t _x40
  exact c1748 h h0 _x29 _x37 h1 _x27 _x36 _x41 _x42
theorem c12877 (_x26 : p true 0 5) (_x31 : p true 1 5) (_x34 : p true 2 4) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x22 : p true 0 1) (_x12 : p false 2 3) (_x40 : p true 4 5) (_x23 : p true 0 2) (_x37 : ¬ p true 3 4) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : ¬ p true 5 6 := fun t => c429 h _x23 _x22 _x32 t _x40 _x34
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h3 : ¬ p true 4 6 := fun t => c439 h _x26 _x23 _x28 _x32 t _x40
  have h4 : ¬ p true 2 6 := fun t => c419 h _x26 _x22 _x32 t _x34 _x40
  have h5 : p true 2 3 := Classical.byContradiction (fun t => c12875 h t h4 h3 h0 _x34 _x22 _x40 _x37 _x28 _x29 _x27)
  have h6 : ¬ p true 0 4 := fun t => c12876 h t h5 h4 h3 _x31 h0 _x22 _x40 _x37 _x28 _x29 _x27
  have h7 : ¬ p true 0 3 := fun t => c67 h t _x22 _x31 _x40 _x34 h5
  have h8 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h6)
  have h9 : p true 3 5 := Classical.byContradiction (fun t => c1748 h h7 _x29 _x37 t _x27 h4 h3 h0)
  have h10 : ¬ p false 1 4 := fun t => c252 h h2 h8 t h1 _x12 _x15
  have h11 : ¬ p true 1 4 := fun t => c57 h _x23 _x22 t _x40 h9 h5
  exact c9 h h10 h11
theorem c12878 (_x31 : p true 1 5) (_x17 : p false 3 5) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x22 : p true 0 1) (_x12 : p false 2 3) (_x19 : ¬ p false 4 5) (_x37 : ¬ p true 3 4) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h1 : ¬ p false 0 2 := fun t => c12823 h t _x37 _x7 _x29 _x27
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h h1 t)
  have h3 : ¬ p false 2 4 := fun t => c12874 h t _x17 _x32 _x15 _x22 _x12 _x19 _x37 _x7 _x29 _x27
  have h4 : p true 2 4 := Classical.byContradiction (fun t => c13 h h3 t)
  have h5 : ¬ p true 5 6 := fun t => c429 h h2 _x22 _x32 t h0 h4
  have h6 : p false 5 6 := Classical.byContradiction (fun t => c12872 h t _x19 _x37 _x7 _x29 _x27)
  have h7 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h8 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 _x27)
  have h9 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h10 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h11 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h12 : ¬ p true 0 5 := fun t => c12877 h t _x31 h4 _x32 _x15 _x22 _x12 h0 h2 _x37 h9 _x29 _x27
  have h13 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h12)
  have h14 : ¬ p false 2 5 := fun t => c730 h h11 h13 t _x12 h7 h8
  have h15 : ¬ p false 0 4 := fun t => c716 h h13 t h7 _x12 _x15 h6
  have h16 : ¬ p false 1 4 := fun t => c614 h h11 h13 _x17 h10 t h8
  have h17 : p true 2 5 := Classical.byContradiction (fun t => c14 h h14 t)
  have h18 : p true 0 4 := Classical.byContradiction (fun t => c4 h h15 t)
  have h19 : p true 1 4 := Classical.byContradiction (fun t => c9 h h16 t)
  have h20 : ¬ p true 2 6 := fun t => c421 h h18 _x22 _x32 t h17 h0
  have h21 : ¬ p true 4 6 := fun t => c425 h h2 _x22 _x32 t h0 h17
  have h22 : ¬ p true 2 3 := fun t => c12876 h h18 t h20 h21 _x31 h5 _x22 h0 _x37 h9 _x29 _x27
  exact c12873 h h22 h21 h20 h5 h19 h0 h2 _x37 h9 _x29 _x27
theorem c12879 (_x17 : p false 3 5) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x22 : p true 0 1) (_x12 : p false 2 3) (_x19 : ¬ p false 4 5) (_x37 : ¬ p true 3 4) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c12872 h t _x19 _x37 _x7 _x29 _x27)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h2 : ¬ p false 0 2 := fun t => c12823 h t _x37 _x7 _x29 _x27
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c2 h h2 t)
  have h4 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 _x27)
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h9 : ¬ p false 2 4 := fun t => c12874 h t _x17 _x32 _x15 _x22 _x12 _x19 _x37 _x7 _x29 _x27
  have h10 : p true 2 4 := Classical.byContradiction (fun t => c13 h h9 t)
  have h11 : ¬ p true 5 6 := fun t => c429 h h3 _x22 _x32 t h1 h10
  have h12 : ¬ p true 1 5 := fun t => c12878 h t _x17 _x32 _x15 _x22 _x12 _x19 _x37 _x7 _x29 _x27
  have h13 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h12)
  have h14 : ¬ p false 1 4 := fun t => c846 h h13 t h5 _x15 _x12 _x17
  have h15 : ¬ p false 2 5 := fun t => c808 h h13 h7 h4 h5 _x15 t
  have h16 : ¬ p false 0 4 := fun t => c594 h h8 t h4 h7 h13 h0
  have h17 : p true 1 4 := Classical.byContradiction (fun t => c9 h h14 t)
  have h18 : p true 2 5 := Classical.byContradiction (fun t => c14 h h15 t)
  have h19 : p true 0 4 := Classical.byContradiction (fun t => c4 h h16 t)
  have h20 : ¬ p true 2 6 := fun t => c421 h h19 _x22 _x32 t h18 h1
  have h21 : ¬ p true 4 6 := fun t => c425 h h3 _x22 _x32 t h1 h18
  have h22 : p true 2 3 := Classical.byContradiction (fun t => c12875 h t h20 h21 h11 h10 _x22 h1 _x37 h6 _x29 _x27)
  have h23 : ¬ p true 3 5 := fun t => c25 h h19 _x22 h6 h22 t h1
  have h24 : ¬ p true 0 3 := fun t => c55 h t _x22 h17 h1 h18 h22
  exact c1748 h h24 _x29 _x37 h23 _x27 h20 h21 h11
theorem c12880 (_x4 : p false 0 4) (_x5 : ¬ p false 0 5) (_x11 : ¬ p false 1 6) (_x17 : ¬ p false 3 5) (_x15 : p false 2 6) (_x1 : ¬ p false 0 1) (_x12 : p false 2 3) (_x21 : p false 5 6) (_x19 : ¬ p false 4 5) (_x16 : p false 3 4) (_x7 : ¬ p false 1 2) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p false 2 5 := fun t => c714 h _x6 _x4 _x16 _x12 t _x21
  exact c5120 h _x11 _x15 _x1 _x17 h0 _x6 _x5 _x19 _x4 _x7 _x12
theorem c12881 (_x5 : ¬ p false 0 5) (_x13 : p false 2 4) (_x11 : ¬ p false 1 6) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x1 : ¬ p false 0 1) (_x12 : p false 2 3) (_x19 : ¬ p false 4 5) (_x37 : ¬ p true 3 4) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 _x27)
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c12872 h t _x19 _x37 _x7 _x29 _x27)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : ¬ p false 1 5 := fun t => c792 h t h2 _x12 _x13 h0 h1
  have h4 : p true 1 5 := Classical.byContradiction (fun t => c10 h h3 t)
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h6 : ¬ p false 3 5 := fun t => c12879 h t _x32 _x15 h5 _x12 _x19 _x37 _x7 _x29 _x27
  have h7 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h8 : ¬ p false 0 2 := fun t => c12823 h t _x37 _x7 _x29 _x27
  have h9 : p true 0 2 := Classical.byContradiction (fun t => c2 h h8 t)
  have h10 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h11 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h12 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h13 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h14 : ¬ p true 4 6 := fun t => c439 h h13 h9 h11 _x32 t h7
  have h15 : ¬ p false 0 4 := fun t => c12880 h t _x5 _x11 h6 _x15 _x1 _x12 h1 _x19 h10 _x7 h12
  have h16 : p true 0 4 := Classical.byContradiction (fun t => c4 h h15 t)
  have h17 : ¬ p true 5 6 := fun t => c441 h h16 h9 h11 _x32 t h7
  have h18 : ¬ p true 2 6 := fun t => c461 h h16 h9 t _x32 h4 h7
  have h19 : ¬ p true 2 3 := fun t => c12876 h h16 t h18 h14 h4 h17 h5 h7 _x37 h11 _x29 _x27
  have h20 : ¬ p true 1 4 := fun t => c12873 h h19 h14 h18 h17 t h7 h9 _x37 h11 _x29 _x27
  have h21 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h20)
  have h22 : ¬ p false 2 5 := fun t => c796 h h21 h2 _x12 t h1 h0
  have h23 : ¬ p false 0 3 := fun t => c230 h h12 t h2 h21 _x13 _x15
  exact c1086 h _x1 h8 h23 h15 h3 h22 h6 _x19
theorem c12882 (_x13 : p false 2 4) (_x11 : ¬ p false 1 6) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x1 : ¬ p false 0 1) (_x12 : p false 2 3) (_x19 : ¬ p false 4 5) (_x37 : ¬ p true 3 4) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : ¬ p false 3 5 := fun t => c12879 h t _x32 _x15 h0 _x12 _x19 _x37 _x7 _x29 _x27
  have h2 : p false 5 6 := Classical.byContradiction (fun t => c12872 h t _x19 _x37 _x7 _x29 _x27)
  have h3 : ¬ p false 0 2 := fun t => c12823 h t _x37 _x7 _x29 _x27
  have h4 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 _x27)
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h8 : ¬ p false 1 5 := fun t => c792 h t h6 _x12 _x13 h5 h2
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c12881 h t _x13 _x11 _x32 _x15 _x1 _x12 _x19 _x37 _x7 _x29 _x27)
  have h10 : ¬ p false 2 5 := fun t => c730 h h7 h9 t _x12 h4 h5
  have h11 : ¬ p false 0 4 := fun t => c716 h h9 t h4 _x12 _x15 h2
  have h12 : ¬ p false 0 3 := fun t => c672 h h9 t _x12 _x13 h5 h2
  exact c1086 h _x1 h3 h12 h11 h8 h10 h1 _x19
theorem c12883 (_x5 : ¬ p false 0 5) (_x11 : ¬ p false 1 6) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x1 : ¬ p false 0 1) (_x12 : p false 2 3) (_x19 : ¬ p false 4 5) (_x37 : ¬ p true 3 4) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : ¬ p false 3 5 := fun t => c12879 h t _x32 _x15 h0 _x12 _x19 _x37 _x7 _x29 _x27
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h h1 t)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h5 : ¬ p false 2 4 := fun t => c12882 h t _x11 _x32 _x15 _x1 _x12 _x19 _x37 _x7 _x29 _x27
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c13 h h5 t)
  have h7 : ¬ p true 0 3 := fun t => c29 h t h0 h3 h6 h4 h2
  have h8 : ¬ p false 0 2 := fun t => c12823 h t _x37 _x7 _x29 _x27
  have h9 : p true 0 2 := Classical.byContradiction (fun t => c2 h h8 t)
  have h10 : ¬ p true 5 6 := fun t => c429 h h9 h0 _x32 t h4 h6
  have h11 : p false 5 6 := Classical.byContradiction (fun t => c12872 h t _x19 _x37 _x7 _x29 _x27)
  have h12 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h13 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h14 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h15 : ¬ p false 0 4 := fun t => c12880 h t _x5 _x11 h1 _x15 _x1 _x12 h11 _x19 h12 _x7 h13
  have h16 : ¬ p true 4 6 := fun t => c439 h h14 h9 h3 _x32 t h4
  have h17 : ¬ p true 2 6 := fun t => c419 h h14 h0 _x32 t h6 h4
  have h18 : p true 0 4 := Classical.byContradiction (fun t => c4 h h15 t)
  have h19 : p true 2 3 := Classical.byContradiction (fun t => c1758 h h7 _x29 t _x37 _x27 h17 h16 h10)
  exact c25 h h18 h0 h3 h19 h2 h4
theorem c12884 (_x11 : ¬ p false 1 6) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x1 : ¬ p false 0 1) (_x12 : p false 2 3) (_x19 : ¬ p false 4 5) (_x37 : ¬ p true 3 4) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : ¬ p false 3 5 := fun t => c12879 h t _x32 _x15 h0 _x12 _x19 _x37 _x7 _x29 _x27
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h h1 t)
  have h3 : p false 5 6 := Classical.byContradiction (fun t => c12872 h t _x19 _x37 _x7 _x29 _x27)
  have h4 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h5 : ¬ p false 0 2 := fun t => c12823 h t _x37 _x7 _x29 _x27
  have h6 : p true 0 2 := Classical.byContradiction (fun t => c2 h h5 t)
  have h7 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h8 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 _x27)
  have h9 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h10 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h11 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h12 : ¬ p false 2 4 := fun t => c12882 h t _x11 _x32 _x15 _x1 _x12 _x19 _x37 _x7 _x29 _x27
  have h13 : p true 2 4 := Classical.byContradiction (fun t => c13 h h12 t)
  have h14 : ¬ p true 5 6 := fun t => c429 h h6 h0 _x32 t h4 h13
  have h15 : ¬ p true 0 3 := fun t => c29 h t h0 h9 h13 h4 h2
  have h16 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h15)
  have h17 : p false 0 5 := Classical.byContradiction (fun t => c12883 h t _x11 _x32 _x15 _x1 _x12 _x19 _x37 _x7 _x29 _x27)
  have h18 : ¬ p false 1 5 := fun t => c610 h h11 h17 t h10 h7 h8
  have h19 : ¬ p false 2 5 := fun t => c730 h h11 h17 t _x12 h7 h8
  have h20 : ¬ p false 0 4 := fun t => c716 h h17 t h7 _x12 _x15 h3
  have h21 : ¬ p false 1 4 := fun t => c552 h h17 h16 h10 t h8 h3
  have h22 : p true 1 5 := Classical.byContradiction (fun t => c10 h h18 t)
  have h23 : p true 2 5 := Classical.byContradiction (fun t => c14 h h19 t)
  have h24 : p true 0 4 := Classical.byContradiction (fun t => c4 h h20 t)
  have h25 : p true 1 4 := Classical.byContradiction (fun t => c9 h h21 t)
  have h26 : ¬ p true 2 6 := fun t => c421 h h24 h0 _x32 t h23 h4
  have h27 : ¬ p true 4 6 := fun t => c425 h h6 h0 _x32 t h4 h23
  have h28 : ¬ p true 2 3 := fun t => c12876 h h24 t h26 h27 h22 h14 h0 h4 _x37 h9 _x29 _x27
  exact c12873 h h28 h27 h26 h14 h25 h4 h6 _x37 h9 _x29 _x27
theorem c12885 (_x42 : p true 5 6) (_x11 : p false 1 6) (_x32 : p true 1 6) (_x22 : p true 0 1) (_x12 : p false 2 3) (_x40 : p true 4 5) (_x23 : p true 0 2) (_x28 : p true 1 2) (_x8 : p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p true 0 4 := fun t => c441 h t _x23 _x28 _x32 _x42 _x40
  have h1 : ¬ p true 2 4 := fun t => c429 h _x23 _x22 _x32 _x42 _x40 t
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h0)
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h1)
  exact c256 h _x6 h2 h3 _x12 _x8 _x11
theorem c12886 (_x13 : p false 2 4) (_x41 : ¬ p true 4 6) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x1 : ¬ p false 0 1) (_x12 : p false 2 3) (_x19 : ¬ p false 4 5) (_x37 : ¬ p true 3 4) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : ¬ p false 0 2 := fun t => c12823 h t _x37 _x7 _x29 _x27
  have h4 : p true 0 2 := Classical.byContradiction (fun t => c2 h h3 t)
  have h5 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h7 : p false 1 6 := Classical.byContradiction (fun t => c12884 h t _x32 _x15 _x1 _x12 _x19 _x37 _x7 _x29 _x27)
  have h8 : ¬ p true 5 6 := fun t => c12885 h t h7 _x32 h6 _x12 h5 h4 h2 h1 h0
  have h9 : ¬ p false 3 5 := fun t => c12879 h t _x32 _x15 h6 _x12 _x19 _x37 _x7 _x29 _x27
  have h10 : p false 5 6 := Classical.byContradiction (fun t => c12872 h t _x19 _x37 _x7 _x29 _x27)
  have h11 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h12 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 _x27)
  have h13 : ¬ p false 1 5 := fun t => c792 h t h1 _x12 _x13 h12 h10
  have h14 : ¬ p false 0 4 := fun t => c256 h h0 t _x13 _x12 h1 h7
  have h15 : ¬ p false 2 5 := fun t => c802 h h7 h1 h11 _x13 t h10
  have h16 : p true 1 5 := Classical.byContradiction (fun t => c10 h h13 t)
  have h17 : p true 0 4 := Classical.byContradiction (fun t => c4 h h14 t)
  have h18 : p false 0 3 := Classical.byContradiction (fun t => c1086 h _x1 h3 t h14 h13 h15 h9 _x19)
  have h19 : ¬ p true 2 6 := fun t => c461 h h17 h4 t _x32 h16 h5
  have h20 : ¬ p true 2 3 := fun t => c12876 h h17 t h19 _x41 h16 h8 h6 h5 _x37 h2 _x29 _x27
  have h21 : ¬ p false 1 4 := fun t => c230 h h0 h18 h1 t _x13 _x15
  have h22 : ¬ p true 1 4 := fun t => c12873 h h20 _x41 h19 h8 t h5 h4 _x37 h2 _x29 _x27
  exact c9 h h21 h22
theorem c12887 (_x26 : p true 0 5) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x1 : ¬ p false 0 1) (_x12 : p false 2 3) (_x19 : ¬ p false 4 5) (_x37 : ¬ p true 3 4) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : ¬ p false 0 2 := fun t => c12823 h t _x37 _x7 _x29 _x27
  have h4 : p true 0 2 := Classical.byContradiction (fun t => c2 h h3 t)
  have h5 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h7 : p false 1 6 := Classical.byContradiction (fun t => c12884 h t _x32 _x15 _x1 _x12 _x19 _x37 _x7 _x29 _x27)
  have h8 : ¬ p true 5 6 := fun t => c12885 h t h7 _x32 h6 _x12 h5 h4 h2 h1 h0
  have h9 : ¬ p false 3 5 := fun t => c12879 h t _x32 _x15 h6 _x12 _x19 _x37 _x7 _x29 _x27
  have h10 : p true 3 5 := Classical.byContradiction (fun t => c17 h h9 t)
  have h11 : p false 5 6 := Classical.byContradiction (fun t => c12872 h t _x19 _x37 _x7 _x29 _x27)
  have h12 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h13 : ¬ p true 4 6 := fun t => c439 h _x26 h4 h2 _x32 t h5
  have h14 : ¬ p false 2 4 := fun t => c12886 h t h13 _x32 _x15 _x1 _x12 _x19 _x37 _x7 _x29 _x27
  have h15 : p true 2 4 := Classical.byContradiction (fun t => c13 h h14 t)
  have h16 : ¬ p true 0 3 := fun t => c29 h t h6 h2 h15 h5 h10
  have h17 : ¬ p true 1 5 := fun t => c12877 h _x26 t h15 _x32 _x15 h6 _x12 h5 h4 _x37 h2 _x29 _x27
  have h18 : ¬ p true 2 6 := fun t => c419 h _x26 h6 _x32 t h15 h5
  have h19 : p true 2 3 := Classical.byContradiction (fun t => c1758 h h16 _x29 t _x37 _x27 h18 h13 h8)
  have h20 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h17)
  have h21 : ¬ p true 0 4 := fun t => c25 h t h6 h2 h19 h10 h5
  have h22 : ¬ p false 0 4 := fun t => c594 h h0 t h12 h1 h20 h11
  exact c4 h h22 h21
theorem c12888 (_x32 : p true 1 6) (_x15 : p false 2 6) (_x1 : ¬ p false 0 1) (_x12 : p false 2 3) (_x19 : ¬ p false 4 5) (_x37 : ¬ p true 3 4) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c12872 h t _x19 _x37 _x7 _x29 _x27)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h3 : ¬ p false 0 2 := fun t => c12823 h t _x37 _x7 _x29 _x27
  have h4 : p true 0 2 := Classical.byContradiction (fun t => c2 h h3 t)
  have h5 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 _x27)
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h9 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h10 : ¬ p false 3 5 := fun t => c12879 h t _x32 _x15 h0 _x12 _x19 _x37 _x7 _x29 _x27
  have h11 : p false 1 6 := Classical.byContradiction (fun t => c12884 h t _x32 _x15 _x1 _x12 _x19 _x37 _x7 _x29 _x27)
  have h12 : ¬ p true 5 6 := fun t => c12885 h t h11 _x32 h0 _x12 h2 h4 h7 h8 h9
  have h13 : ¬ p true 0 5 := fun t => c12887 h t _x32 _x15 _x1 _x12 _x19 _x37 _x7 _x29 _x27
  have h14 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h13)
  have h15 : ¬ p false 1 5 := fun t => c610 h h9 h14 t h8 h5 h6
  have h16 : ¬ p false 2 5 := fun t => c376 h h9 h14 t _x12 h8 h11
  have h17 : ¬ p false 0 4 := fun t => c716 h h14 t h5 _x12 _x15 h1
  have h18 : p true 1 5 := Classical.byContradiction (fun t => c10 h h15 t)
  have h19 : p true 2 5 := Classical.byContradiction (fun t => c14 h h16 t)
  have h20 : p false 0 3 := Classical.byContradiction (fun t => c1086 h _x1 h3 t h17 h15 h16 h10 _x19)
  have h21 : p true 0 4 := Classical.byContradiction (fun t => c4 h h17 t)
  have h22 : ¬ p true 2 6 := fun t => c421 h h21 h0 _x32 t h19 h2
  have h23 : ¬ p true 4 6 := fun t => c425 h h4 h0 _x32 t h2 h19
  have h24 : ¬ p false 1 4 := fun t => c564 h h14 h20 h5 t h11 h1
  have h25 : ¬ p true 2 3 := fun t => c12876 h h21 t h22 h23 h18 h12 h0 h2 _x37 h7 _x29 _x27
  have h26 : ¬ p true 1 4 := fun t => c12873 h h25 h23 h22 h12 t h2 h4 _x37 h7 _x29 _x27
  exact c9 h h24 h26
theorem c12889 (_x17 : p false 3 5) (_x25 : p true 0 4) (_x42 : p true 5 6) (_x32 : ¬ p true 1 6) (_x15 : p false 2 6) (_x22 : p true 0 1) (_x12 : p false 2 3) (_x19 : ¬ p false 4 5) (_x37 : ¬ p true 3 4) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 _x27)
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h4 : ¬ p false 0 2 := fun t => c12823 h t _x37 _x7 _x29 _x27
  have h5 : p true 0 2 := Classical.byContradiction (fun t => c2 h h4 t)
  have h6 : ¬ p true 4 6 := fun t => c12843 h t _x25 _x15 _x22 _x42 h5 h3 h2 h1 h0
  have h7 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h8 : ¬ p true 2 6 := fun t => c393 h _x25 _x22 h1 t _x42 h7
  have h9 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h10 : p false 5 6 := Classical.byContradiction (fun t => c12872 h t _x19 _x37 _x7 _x29 _x27)
  have h11 : ¬ p true 2 4 := fun t => c12844 h _x25 t _x17 _x15 _x22 _x12 _x32 _x42 h7 _x37 _x7 _x29 _x27
  have h12 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h11)
  have h13 : ¬ p false 1 5 := fun t => c792 h t h0 _x12 h12 h2 h10
  have h14 : ¬ p false 1 4 := fun t => c826 h h9 t h12 _x12 _x17 h10
  have h15 : ¬ p false 2 5 := fun t => c802 h h9 h0 h3 h12 t h10
  have h16 : p true 1 5 := Classical.byContradiction (fun t => c10 h h13 t)
  have h17 : p true 1 4 := Classical.byContradiction (fun t => c9 h h14 t)
  have h18 : p true 2 5 := Classical.byContradiction (fun t => c14 h h15 t)
  have h19 : p true 2 3 := Classical.byContradiction (fun t => c12840 h t h17 h8 h6 h18 _x25 _x32 _x37 h1 _x29 _x27)
  have h20 : ¬ p true 0 3 := fun t => c117 h _x25 t h19 h1 h16 h7
  have h21 : ¬ p true 3 5 := fun t => c25 h _x25 _x22 h1 h19 t h7
  exact c1751 h h20 _x29 _x37 h21 _x27 _x32 h8 h6
theorem c12890 (_x25 : p true 0 4) (_x42 : p true 5 6) (_x15 : p false 2 6) (_x1 : ¬ p false 0 1) (_x12 : p false 2 3) (_x19 : ¬ p false 4 5) (_x37 : ¬ p true 3 4) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : ¬ p true 1 6 := fun t => c12888 h t _x15 _x1 _x12 _x19 _x37 _x7 _x29 _x27
  have h1 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h0)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : p false 5 6 := Classical.byContradiction (fun t => c12872 h t _x19 _x37 _x7 _x29 _x27)
  have h4 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h5 : ¬ p false 0 2 := fun t => c12823 h t _x37 _x7 _x29 _x27
  have h6 : p true 0 2 := Classical.byContradiction (fun t => c2 h h5 t)
  have h7 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h8 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 _x27)
  have h9 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h10 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h11 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h12 : ¬ p true 2 6 := fun t => c393 h _x25 h2 h9 t _x42 h4
  have h13 : ¬ p true 4 6 := fun t => c12843 h t _x25 _x15 h2 _x42 h6 h7 h8 h9 h10
  have h14 : ¬ p false 3 5 := fun t => c12889 h t _x25 _x42 h0 _x15 h2 _x12 _x19 _x37 _x7 _x29 _x27
  have h15 : p true 3 5 := Classical.byContradiction (fun t => c17 h h14 t)
  have h16 : ¬ p true 2 4 := fun t => c12847 h _x25 t h15 _x15 h2 h0 _x42 h4 _x37 _x7 _x29 _x27
  have h17 : ¬ p true 2 3 := fun t => c25 h _x25 h2 h9 t h15 h4
  have h18 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h16)
  have h19 : p true 0 3 := Classical.byContradiction (fun t => c1761 h t _x29 h17 _x37 _x27 h0 h12 h13)
  have h20 : ¬ p false 1 5 := fun t => c792 h t h10 _x12 h18 h8 h3
  have h21 : ¬ p false 2 5 := fun t => c802 h h1 h10 h7 h18 t h3
  have h22 : ¬ p true 1 4 := fun t => c77 h h19 h6 h9 t h4 h15
  have h23 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h22)
  have h24 : ¬ p false 0 3 := fun t => c230 h h11 t h10 h23 h18 _x15
  have h25 : ¬ p false 0 4 := fun t => c256 h h11 t h18 _x12 h10 h1
  exact c1086 h _x1 h5 h24 h25 h20 h21 h14 _x19
theorem c12891 (_x42 : p true 5 6) (_x15 : p false 2 6) (_x1 : ¬ p false 0 1) (_x12 : p false 2 3) (_x19 : ¬ p false 4 5) (_x37 : ¬ p true 3 4) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : ¬ p true 1 6 := fun t => c12888 h t _x15 _x1 _x12 _x19 _x37 _x7 _x29 _x27
  have h1 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h0)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : p false 5 6 := Classical.byContradiction (fun t => c12872 h t _x19 _x37 _x7 _x29 _x27)
  have h4 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h5 : ¬ p false 0 2 := fun t => c12823 h t _x37 _x7 _x29 _x27
  have h6 : p true 0 2 := Classical.byContradiction (fun t => c2 h h5 t)
  have h7 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h8 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h9 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h10 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h11 : ¬ p true 0 4 := fun t => c12890 h t _x42 _x15 _x1 _x12 _x19 _x37 _x7 _x29 _x27
  have h12 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h11)
  have h13 : ¬ p false 2 5 := fun t => c714 h h10 h12 h7 _x12 t h3
  have h14 : ¬ p false 1 5 := fun t => c594 h h10 h12 h7 h9 t h3
  have h15 : ¬ p false 2 4 := fun t => c256 h h10 h12 t _x12 h9 h1
  have h16 : ¬ p false 1 4 := fun t => c252 h h10 h12 t h9 _x12 _x15
  have h17 : p true 2 5 := Classical.byContradiction (fun t => c14 h h13 t)
  have h18 : p true 1 5 := Classical.byContradiction (fun t => c10 h h14 t)
  have h19 : p true 2 4 := Classical.byContradiction (fun t => c13 h h15 t)
  have h20 : p true 1 4 := Classical.byContradiction (fun t => c9 h h16 t)
  have h21 : ¬ p true 4 6 := fun t => c405 h h6 h2 h20 t _x42 h17
  have h22 : ¬ p true 2 6 := fun t => c401 h h6 h2 h20 h4 _x42 t
  have h23 : p true 2 3 := Classical.byContradiction (fun t => c12842 h h21 t h22 h19 h2 h0 h4 _x37 h8 _x29 _x27)
  have h24 : ¬ p true 0 3 := fun t => c67 h t h2 h18 h4 h19 h23
  have h25 : ¬ p true 3 5 := fun t => c57 h h6 h2 h20 h4 t h23
  exact c1751 h h24 _x29 _x37 h25 _x27 h0 h22 h21
theorem c12892 (_x36 : ¬ p true 2 6) (_x30 : p true 1 4) (_x17 : p false 3 5) (_x35 : p true 2 5) (_x31 : p true 1 5) (_x25 : p true 0 4) (_x42 : ¬ p true 5 6) (_x32 : ¬ p true 1 6) (_x22 : p true 0 1) (_x12 : p false 2 3) (_x40 : p true 4 5) (_x23 : p true 0 2) (_x37 : ¬ p true 3 4) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 2 3 := Classical.byContradiction (fun t => c12171 h _x32 _x40 t _x42 _x36 _x25 _x35 _x12 _x17 _x22 _x28 _x29 _x27)
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c12381 h t _x30 _x42 _x23 _x32 _x25 _x36 _x37 _x31 _x29 _x27)
  exact c117 h _x25 h1 h0 _x28 _x31 _x40
theorem c12893 (_x33 : ¬ p true 2 3) (_x41 : ¬ p true 4 6) (_x30 : p true 1 4) (_x42 : ¬ p true 5 6) (_x32 : ¬ p true 1 6) (_x40 : p true 4 5) (_x23 : p true 0 2) (_x37 : ¬ p true 3 4) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c1739 h _x29 _x33 _x37 t _x27 _x32 _x41 _x42)
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c1759 h t _x29 _x33 _x37 _x27 _x32 _x41 _x42)
  exact c77 h h1 _x23 _x28 _x30 _x40 h0
theorem c12894 (_x30 : p true 1 4) (_x17 : p false 3 5) (_x27 : ¬ p true 0 6) (_x35 : p true 2 5) (_x31 : p true 1 5) (_x25 : p true 0 4) (_x42 : ¬ p true 5 6) (_x32 : ¬ p true 1 6) (_x22 : p true 0 1) (_x12 : p false 2 3) (_x40 : p true 4 5) (_x23 : p true 0 2) (_x37 : ¬ p true 3 4) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c12892 h t _x30 _x17 _x35 _x31 _x25 _x42 _x32 _x22 _x12 _x40 _x23 _x37 _x28 _x29 _x27)
  have h1 : ¬ p true 4 6 := fun t => c409 h _x25 _x22 _x31 _x35 h0 t
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c12893 h t h1 _x30 _x42 _x32 _x40 _x23 _x37 _x28 _x29 _x27)
  have h3 : ¬ p true 0 3 := fun t => c117 h _x25 t h2 _x28 _x31 _x40
  have h4 : ¬ p true 3 5 := fun t => c25 h _x25 _x22 _x28 h2 t _x40
  exact c1749 h h3 _x29 _x37 h4 _x27 _x32 h1 _x42
theorem c12895 (_x17 : p false 3 5) (_x31 : p true 1 5) (_x13 : p false 2 4) (_x25 : p true 0 4) (_x42 : ¬ p true 5 6) (_x32 : ¬ p true 1 6) (_x22 : p true 0 1) (_x12 : p false 2 3) (_x21 : p false 5 6) (_x40 : p true 4 5) (_x23 : p true 0 2) (_x37 : ¬ p true 3 4) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h3 : ¬ p false 2 5 := fun t => c802 h h1 h0 h2 _x13 t _x21
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c14 h h3 t)
  have h5 : ¬ p false 1 4 := fun t => c826 h h1 t _x13 _x12 _x17 _x21
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c9 h h5 t)
  exact c12894 h h6 _x17 _x27 h4 _x31 _x25 _x42 _x32 _x22 _x12 _x40 _x23 _x37 _x28 _x29
theorem c12896 (_x13 : p false 2 4) (_x25 : p true 0 4) (_x15 : p false 2 6) (_x1 : ¬ p false 0 1) (_x12 : p false 2 3) (_x19 : ¬ p false 4 5) (_x37 : ¬ p true 3 4) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : ¬ p true 5 6 := fun t => c12891 h t _x15 _x1 _x12 _x19 _x37 _x7 _x29 _x27
  have h1 : ¬ p true 1 6 := fun t => c12888 h t _x15 _x1 _x12 _x19 _x37 _x7 _x29 _x27
  have h2 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h1)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h4 : p false 5 6 := Classical.byContradiction (fun t => c12872 h t _x19 _x37 _x7 _x29 _x27)
  have h5 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h6 : ¬ p false 0 2 := fun t => c12823 h t _x37 _x7 _x29 _x27
  have h7 : p true 0 2 := Classical.byContradiction (fun t => c2 h h6 t)
  have h8 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h9 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 _x27)
  have h10 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h11 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h12 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h13 : ¬ p false 1 5 := fun t => c792 h t h11 _x12 _x13 h9 h4
  have h14 : ¬ p false 0 4 := fun t => c256 h h12 t _x13 _x12 h11 h2
  have h15 : ¬ p false 2 5 := fun t => c802 h h2 h11 h8 _x13 t h4
  have h16 : p true 1 5 := Classical.byContradiction (fun t => c10 h h13 t)
  have h17 : p true 2 5 := Classical.byContradiction (fun t => c14 h h15 t)
  have h18 : ¬ p false 3 5 := fun t => c12895 h t h16 _x13 _x25 h0 h1 h3 _x12 h4 h5 h7 _x37 h10 _x29 _x27
  have h19 : p true 3 5 := Classical.byContradiction (fun t => c17 h h18 t)
  have h20 : p false 0 3 := Classical.byContradiction (fun t => c1086 h _x1 h6 t h14 h13 h15 h18 _x19)
  have h21 : ¬ p true 2 3 := fun t => c25 h _x25 h3 h10 t h19 h5
  have h22 : ¬ p false 1 4 := fun t => c230 h h12 h20 h11 t _x13 _x15
  have h23 : p true 2 6 := Classical.byContradiction (fun t => c12043 h _x13 h20 h1 _x12 h0 h17 t _x25 h19 h3 h10 _x29 _x27)
  have h24 : p true 1 4 := Classical.byContradiction (fun t => c9 h h22 t)
  have h25 : ¬ p true 4 6 := fun t => c409 h _x25 h3 h16 h17 h23 t
  exact c12893 h h21 h25 h24 h0 h1 h5 h7 _x37 h10 _x29 _x27
theorem c12897 (_x33 : ¬ p true 2 3) (_x36 : ¬ p true 2 6) (_x34 : p true 2 4) (_x42 : ¬ p true 5 6) (_x32 : ¬ p true 1 6) (_x22 : p true 0 1) (_x40 : p true 4 5) (_x37 : ¬ p true 3 4) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 0 3 := Classical.byContradiction (fun t => c1760 h t _x29 _x33 _x37 _x27 _x32 _x36 _x42)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c1740 h _x29 _x33 _x37 t _x27 _x32 _x36 _x42)
  exact c29 h h0 _x22 _x28 _x34 _x40 h1
theorem c12898 (_x36 : ¬ p true 2 6) (_x31 : p true 1 5) (_x34 : p true 2 4) (_x25 : p true 0 4) (_x42 : ¬ p true 5 6) (_x32 : ¬ p true 1 6) (_x22 : p true 0 1) (_x40 : p true 4 5) (_x37 : ¬ p true 3 4) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 2 3 := Classical.byContradiction (fun t => c12897 h t _x36 _x34 _x42 _x32 _x22 _x40 _x37 _x28 _x29 _x27)
  have h1 : ¬ p true 0 3 := fun t => c117 h _x25 t h0 _x28 _x31 _x40
  have h2 : ¬ p true 3 5 := fun t => c25 h _x25 _x22 _x28 h0 t _x40
  exact c1750 h h1 _x29 _x37 h2 _x27 _x32 _x36 _x42
theorem c12899 (_x33 : ¬ p true 2 3) (_x41 : ¬ p true 4 6) (_x31 : p true 1 5) (_x34 : p true 2 4) (_x25 : p true 0 4) (_x42 : ¬ p true 5 6) (_x32 : ¬ p true 1 6) (_x37 : ¬ p true 3 4) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c1739 h _x29 _x33 _x37 t _x27 _x32 _x41 _x42)
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c1759 h t _x29 _x33 _x37 _x27 _x32 _x41 _x42)
  exact c127 h _x25 h1 h0 _x31 _x28 _x34
theorem c12900 (_x31 : p true 1 5) (_x34 : p true 2 4) (_x25 : p true 0 4) (_x42 : ¬ p true 5 6) (_x32 : ¬ p true 1 6) (_x22 : p true 0 1) (_x40 : p true 4 5) (_x23 : p true 0 2) (_x37 : ¬ p true 3 4) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c12898 h t _x31 _x34 _x25 _x42 _x32 _x22 _x40 _x37 _x28 _x29 _x27)
  have h1 : ¬ p true 4 6 := fun t => c413 h _x23 _x22 _x31 _x40 t h0
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c12899 h t h1 _x31 _x34 _x25 _x42 _x32 _x37 _x28 _x29 _x27)
  have h3 : ¬ p true 0 3 := fun t => c117 h _x25 t h2 _x28 _x31 _x40
  have h4 : ¬ p true 3 5 := fun t => c25 h _x25 _x22 _x28 h2 t _x40
  exact c1749 h h3 _x29 _x37 h4 _x27 _x32 h1 _x42
theorem c12901 (_x36 : ¬ p true 2 6) (_x10 : p false 1 5) (_x34 : p true 2 4) (_x25 : p true 0 4) (_x26 : p true 0 5) (_x42 : ¬ p true 5 6) (_x32 : ¬ p true 1 6) (_x15 : p false 2 6) (_x22 : p true 0 1) (_x12 : p false 2 3) (_x21 : p false 5 6) (_x40 : p true 4 5) (_x37 : ¬ p true 3 4) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h2 : p true 0 3 := Classical.byContradiction (fun t => c12263 h t _x32 _x42 _x25 _x37 _x26 _x36 _x10 _x28 _x29 _x27)
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c12897 h t _x36 _x34 _x42 _x32 _x22 _x40 _x37 _x28 _x29 _x27)
  exact c12265 h _x12 h3 h2 h0 _x21 h1 _x26 _x15 _x10 _x28
theorem c12902 (_x30 : p true 1 4) (_x41 : ¬ p true 4 6) (_x35 : p true 2 5) (_x25 : p true 0 4) (_x42 : ¬ p true 5 6) (_x32 : ¬ p true 1 6) (_x22 : p true 0 1) (_x40 : p true 4 5) (_x23 : p true 0 2) (_x37 : ¬ p true 3 4) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 2 3 := Classical.byContradiction (fun t => c12893 h t _x41 _x30 _x42 _x32 _x40 _x23 _x37 _x28 _x29 _x27)
  have h1 : ¬ p true 3 5 := fun t => c25 h _x25 _x22 _x28 h0 t _x40
  have h2 : ¬ p true 0 3 := fun t => c55 h t _x22 _x30 _x40 _x35 h0
  exact c1749 h h2 _x29 _x37 h1 _x27 _x32 _x41 _x42
theorem c12903 (_x25 : p true 0 4) (_x5 : ¬ p false 0 5) (_x15 : p false 2 6) (_x1 : ¬ p false 0 1) (_x12 : p false 2 3) (_x19 : ¬ p false 4 5) (_x37 : ¬ p true 3 4) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h1 : ¬ p true 5 6 := fun t => c12891 h t _x15 _x1 _x12 _x19 _x37 _x7 _x29 _x27
  have h2 : ¬ p true 1 6 := fun t => c12888 h t _x15 _x1 _x12 _x19 _x37 _x7 _x29 _x27
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h4 : p false 5 6 := Classical.byContradiction (fun t => c12872 h t _x19 _x37 _x7 _x29 _x27)
  have h5 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h6 : ¬ p false 0 2 := fun t => c12823 h t _x37 _x7 _x29 _x27
  have h7 : p true 0 2 := Classical.byContradiction (fun t => c2 h h6 t)
  have h8 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h9 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 _x27)
  have h10 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h11 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h12 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h13 : ¬ p false 2 4 := fun t => c12896 h t _x25 _x15 _x1 _x12 _x19 _x37 _x7 _x29 _x27
  have h14 : p true 2 4 := Classical.byContradiction (fun t => c13 h h13 t)
  have h15 : ¬ p true 1 5 := fun t => c12900 h t h14 _x25 h1 h2 h3 h5 h7 _x37 h10 _x29 _x27
  have h16 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h15)
  have h17 : ¬ p false 2 5 := fun t => c808 h h16 h11 h8 h9 _x15 t
  have h18 : p true 2 5 := Classical.byContradiction (fun t => c14 h h17 t)
  have h19 : p true 2 6 := Classical.byContradiction (fun t => c12901 h t h16 h14 _x25 h0 h1 h2 _x15 h3 _x12 h4 h5 _x37 h10 _x29 _x27)
  have h20 : ¬ p true 4 6 := fun t => c12308 h h8 h17 _x5 h19 h16 _x1 t _x7 _x29 h12
  have h21 : ¬ p true 1 4 := fun t => c12902 h t h20 h18 _x25 h1 h2 h3 h5 h7 _x37 h10 _x29 _x27
  have h22 : ¬ p false 1 4 := fun t => c836 h h16 t h8 _x12 _x15 h4
  exact c9 h h22 h21
theorem c12904 (_x36 : ¬ p true 2 6) (_x30 : p true 1 4) (_x34 : p true 2 4) (_x31 : p true 1 5) (_x42 : ¬ p true 5 6) (_x32 : ¬ p true 1 6) (_x22 : p true 0 1) (_x40 : p true 4 5) (_x23 : p true 0 2) (_x37 : ¬ p true 3 4) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 2 3 := Classical.byContradiction (fun t => c12897 h t _x36 _x34 _x42 _x32 _x22 _x40 _x37 _x28 _x29 _x27)
  have h1 : ¬ p true 0 3 := fun t => c67 h t _x22 _x31 _x40 _x34 h0
  have h2 : ¬ p true 3 5 := fun t => c57 h _x23 _x22 _x30 _x40 t h0
  exact c1750 h h1 _x29 _x37 h2 _x27 _x32 _x36 _x42
theorem c12905 (_x30 : p true 1 4) (_x34 : p true 2 4) (_x27 : ¬ p true 0 6) (_x31 : p true 1 5) (_x42 : ¬ p true 5 6) (_x32 : ¬ p true 1 6) (_x22 : p true 0 1) (_x40 : p true 4 5) (_x23 : p true 0 2) (_x37 : ¬ p true 3 4) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c12904 h t _x30 _x34 _x31 _x42 _x32 _x22 _x40 _x23 _x37 _x28 _x29 _x27)
  have h1 : ¬ p true 4 6 := fun t => c413 h _x23 _x22 _x31 _x40 t h0
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c12893 h t h1 _x30 _x42 _x32 _x40 _x23 _x37 _x28 _x29 _x27)
  have h3 : ¬ p true 0 3 := fun t => c67 h t _x22 _x31 _x40 _x34 h2
  have h4 : ¬ p true 3 5 := fun t => c57 h _x23 _x22 _x30 _x40 t h2
  exact c1749 h h3 _x29 _x37 h4 _x27 _x32 h1 _x42
theorem c12906 (_x4 : p false 0 4) (_x42 : ¬ p true 5 6) (_x32 : ¬ p true 1 6) (_x15 : p false 2 6) (_x22 : p true 0 1) (_x12 : p false 2 3) (_x21 : p false 5 6) (_x40 : p true 4 5) (_x23 : p true 0 2) (_x37 : ¬ p true 3 4) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h4 : ¬ p false 1 5 := fun t => c594 h h3 _x4 h1 h2 t _x21
  have h5 : ¬ p false 2 4 := fun t => c256 h h3 _x4 t _x12 h2 h0
  have h6 : ¬ p false 1 4 := fun t => c252 h h3 _x4 t h2 _x12 _x15
  have h7 : p true 1 5 := Classical.byContradiction (fun t => c10 h h4 t)
  have h8 : p true 2 4 := Classical.byContradiction (fun t => c13 h h5 t)
  have h9 : p true 1 4 := Classical.byContradiction (fun t => c9 h h6 t)
  exact c12905 h h9 h8 _x27 h7 _x42 _x32 _x22 _x40 _x23 _x37 _x28 _x29
theorem c12907 (_x15 : p false 2 6) (_x1 : ¬ p false 0 1) (_x12 : p false 2 3) (_x19 : ¬ p false 4 5) (_x37 : ¬ p true 3 4) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c12872 h t _x19 _x37 _x7 _x29 _x27)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h3 : ¬ p false 0 2 := fun t => c12823 h t _x37 _x7 _x29 _x27
  have h4 : p true 0 2 := Classical.byContradiction (fun t => c2 h h3 t)
  have h5 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 _x27)
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h9 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h10 : ¬ p true 1 6 := fun t => c12888 h t _x15 _x1 _x12 _x19 _x37 _x7 _x29 _x27
  have h11 : ¬ p true 5 6 := fun t => c12891 h t _x15 _x1 _x12 _x19 _x37 _x7 _x29 _x27
  have h12 : ¬ p false 0 4 := fun t => c12906 h t h11 h10 _x15 h0 _x12 h1 h2 h4 _x37 h7 _x29 _x27
  have h13 : p true 0 4 := Classical.byContradiction (fun t => c4 h h12 t)
  have h14 : ¬ p false 2 4 := fun t => c12896 h t h13 _x15 _x1 _x12 _x19 _x37 _x7 _x29 _x27
  have h15 : p false 0 5 := Classical.byContradiction (fun t => c12903 h h13 t _x15 _x1 _x12 _x19 _x37 _x7 _x29 _x27)
  have h16 : p true 2 4 := Classical.byContradiction (fun t => c13 h h14 t)
  have h17 : ¬ p false 1 5 := fun t => c610 h h9 h15 t h8 h5 h6
  have h18 : ¬ p true 1 5 := fun t => c12900 h t h16 h13 h11 h10 h0 h2 h4 _x37 h7 _x29 _x27
  exact c10 h h17 h18
theorem c12909 (_x10 : p false 1 5) (_x32 : p true 1 6) (_x36 : p true 2 6) (_x22 : p true 0 1) (_x12 : p false 2 3) (_x21 : p false 5 6) (_x40 : p true 4 5) (_x16 : p false 3 4) (_x20 : p false 4 6) (_x8 : p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p false 0 5 := fun t => c610 h _x6 t _x10 _x8 _x16 _x20
  have h1 : ¬ p false 2 4 := fun t => c792 h _x10 _x8 _x12 t _x20 _x21
  have h2 : p true 0 5 := Classical.byContradiction (fun t => c5 h h0 t)
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c13 h h1 t)
  exact c419 h h2 _x22 _x32 _x36 h3 _x40
theorem c12910 (_x13 : p false 2 4) (_x35 : p true 2 5) (_x31 : p true 1 5) (_x32 : p true 1 6) (_x36 : p true 2 6) (_x22 : p true 0 1) (_x12 : p false 2 3) (_x21 : p false 5 6) (_x40 : p true 4 5) (_x23 : p true 0 2) (_x29 : ¬ p true 1 3) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p true 0 4 := fun t => c461 h t _x23 _x36 _x32 _x31 _x40
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h0)
  have h2 : ¬ p true 4 6 := fun t => c413 h _x23 _x22 _x31 _x40 t _x36
  have h3 : ¬ p false 3 5 := fun t => c706 h _x6 h1 _x13 _x12 t _x21
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h h3 t)
  have h5 : ¬ p true 3 6 := fun t => c305 h _x23 _x22 _x32 t h4 _x35
  have h6 : ¬ p true 0 3 := fun t => c341 h t _x23 _x36 _x32 _x31 h4
  have h7 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h5)
  have h8 : ¬ p false 0 5 := fun t => c708 h t h1 _x13 _x12 h7 _x21
  have h9 : p true 0 5 := Classical.byContradiction (fun t => c5 h h8 t)
  have h10 : ¬ p true 2 4 := fun t => c419 h h9 _x22 _x32 _x36 t _x40
  have h11 : ¬ p true 1 4 := fun t => c459 h h9 _x23 _x36 _x32 t _x40
  have h12 : ¬ p true 2 3 := fun t => c299 h h9 _x22 _x32 _x36 t h4
  exact c1655 h h6 _x29 h12 h5 h0 h11 h10 h2
theorem c12911 (_x32 : p true 1 6) (_x15 : ¬ p false 2 6) (_x1 : ¬ p false 0 1) (_x12 : p false 2 3) (_x21 : p false 5 6) (_x40 : p true 4 5) (_x2 : ¬ p false 0 2) (_x16 : p false 3 4) (_x20 : p false 4 6) (_x29 : ¬ p true 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : ¬ p false 1 5 := fun t => c12909 h t _x32 h0 h1 _x12 _x21 _x40 _x16 _x20 h3 _x6
  have h5 : p true 1 5 := Classical.byContradiction (fun t => c10 h h4 t)
  have h6 : ¬ p true 0 4 := fun t => c461 h t h2 h0 _x32 h5 _x40
  have h7 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h6)
  have h8 : ¬ p false 2 5 := fun t => c714 h _x6 h7 _x16 _x12 t _x21
  have h9 : p true 2 5 := Classical.byContradiction (fun t => c14 h h8 t)
  have h10 : ¬ p false 2 4 := fun t => c12910 h t h9 h5 _x32 h0 h1 _x12 _x21 _x40 h2 _x29 _x6
  have h11 : p true 2 4 := Classical.byContradiction (fun t => c13 h h10 t)
  have h12 : ¬ p true 0 5 := fun t => c419 h t h1 _x32 h0 h11 _x40
  have h13 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h12)
  have h14 : ¬ p false 1 6 := fun t => c596 h h13 h7 _x16 h3 t _x21
  have h15 : ¬ p false 3 5 := fun t => c9256 h h14 h10 _x21 h7 _x2 _x15 t h4 _x6 h8 _x1
  have h16 : p false 1 4 := Classical.byContradiction (fun t => c1168 h _x1 t h4 h14 _x2 h10 h8 _x15)
  have h17 : p true 3 5 := Classical.byContradiction (fun t => c17 h h15 t)
  have h18 : ¬ p false 3 6 := fun t => c588 h h13 h7 h16 h3 t _x21
  have h19 : ¬ p true 3 6 := fun t => c305 h h2 h1 _x32 t h17 h9
  exact c18 h h18 h19
theorem c12912 (_x13 : p false 2 4) (_x25 : p true 0 4) (_x1 : ¬ p false 0 1) (_x12 : p false 2 3) (_x19 : ¬ p false 4 5) (_x37 : ¬ p true 3 4) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : ¬ p false 2 6 := fun t => c12907 h t _x1 _x12 _x19 _x37 _x7 _x29 _x27
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h h1 t)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h5 : ¬ p true 5 6 := fun t => c393 h _x25 h0 h3 h2 t h4
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 _x27)
  have h8 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h9 : ¬ p false 0 2 := fun t => c12823 h t _x37 _x7 _x29 _x27
  have h10 : p false 5 6 := Classical.byContradiction (fun t => c12872 h t _x19 _x37 _x7 _x29 _x27)
  have h11 : ¬ p true 1 6 := fun t => c12911 h t h1 _x1 _x12 h10 h4 h9 h8 h7 _x29 h6
  have h12 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h11)
  have h13 : p true 0 2 := Classical.byContradiction (fun t => c2 h h9 t)
  have h14 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h15 : ¬ p false 1 5 := fun t => c792 h t h14 _x12 _x13 h7 h10
  have h16 : ¬ p false 0 4 := fun t => c256 h h6 t _x13 _x12 h14 h12
  have h17 : ¬ p false 2 5 := fun t => c802 h h12 h14 h8 _x13 t h10
  have h18 : p true 1 5 := Classical.byContradiction (fun t => c10 h h15 t)
  have h19 : p true 2 5 := Classical.byContradiction (fun t => c14 h h17 t)
  have h20 : ¬ p true 4 6 := fun t => c413 h h13 h0 h18 h4 t h2
  have h21 : ¬ p false 3 5 := fun t => c12895 h t h18 _x13 _x25 h5 h11 h0 _x12 h10 h4 h13 _x37 h3 _x29 _x27
  have h22 : ¬ p true 1 4 := fun t => c12902 h t h20 h19 _x25 h5 h11 h0 h4 h13 _x37 h3 _x29 _x27
  have h23 : p false 0 3 := Classical.byContradiction (fun t => c1086 h _x1 h9 t h16 h15 h17 h21 _x19)
  have h24 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h22)
  exact c238 h h6 h23 _x12 _x13 h24 h12
theorem c12913 (_x25 : p true 0 4) (_x1 : ¬ p false 0 1) (_x12 : p false 2 3) (_x19 : ¬ p false 4 5) (_x37 : ¬ p true 3 4) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 _x27)
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h3 : ¬ p false 0 2 := fun t => c12823 h t _x37 _x7 _x29 _x27
  have h4 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h5 : p false 5 6 := Classical.byContradiction (fun t => c12872 h t _x19 _x37 _x7 _x29 _x27)
  have h6 : ¬ p false 2 6 := fun t => c12907 h t _x1 _x12 _x19 _x37 _x7 _x29 _x27
  have h7 : ¬ p true 1 6 := fun t => c12911 h t h6 _x1 _x12 h5 h4 h3 h2 h1 _x29 h0
  have h8 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h7)
  have h9 : p true 2 6 := Classical.byContradiction (fun t => c15 h h6 t)
  have h10 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h11 : p true 0 2 := Classical.byContradiction (fun t => c2 h h3 t)
  have h12 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h13 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h14 : ¬ p true 5 6 := fun t => c393 h _x25 h10 h12 h9 t h4
  have h15 : ¬ p false 2 4 := fun t => c12912 h t _x25 _x1 _x12 _x19 _x37 _x7 _x29 _x27
  have h16 : p true 2 4 := Classical.byContradiction (fun t => c13 h h15 t)
  have h17 : ¬ p true 1 5 := fun t => c12900 h t h16 _x25 h14 h7 h10 h4 h11 _x37 h12 _x29 _x27
  have h18 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h17)
  have h19 : ¬ p false 0 5 := fun t => c610 h h0 t h18 h13 h2 h1
  have h20 : ¬ p false 0 4 := fun t => c594 h h0 t h2 h13 h18 h5
  have h21 : ¬ p false 2 5 := fun t => c850 h h8 h18 t _x12 h2 h1
  have h22 : ¬ p true 4 6 := fun t => c12308 h h2 h21 h19 h9 h18 _x1 t _x7 _x29 h0
  have h23 : p false 0 3 := Classical.byContradiction (fun t => c933 h _x1 t h20 h19 _x7 h15 h21 h6)
  have h24 : p true 2 5 := Classical.byContradiction (fun t => c14 h h21 t)
  have h25 : ¬ p true 1 4 := fun t => c12902 h t h22 h24 _x25 h14 h7 h10 h4 h11 _x37 h12 _x29 _x27
  have h26 : ¬ p false 1 4 := fun t => c562 h h0 h23 h2 t h18 h5
  exact c9 h h26 h25
theorem c12914 (_x1 : ¬ p false 0 1) (_x12 : p false 2 3) (_x19 : ¬ p false 4 5) (_x37 : ¬ p true 3 4) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c12872 h t _x19 _x37 _x7 _x29 _x27)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h2 : ¬ p false 0 2 := fun t => c12823 h t _x37 _x7 _x29 _x27
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c2 h h2 t)
  have h4 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 _x27)
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h9 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h10 : ¬ p false 2 6 := fun t => c12907 h t _x1 _x12 _x19 _x37 _x7 _x29 _x27
  have h11 : p true 2 6 := Classical.byContradiction (fun t => c15 h h10 t)
  have h12 : ¬ p true 1 6 := fun t => c12911 h t h10 _x1 _x12 h0 h1 h2 h4 h5 _x29 h8
  have h13 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h12)
  have h14 : ¬ p true 0 4 := fun t => c12913 h t _x1 _x12 _x19 _x37 _x7 _x29 _x27
  have h15 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h14)
  have h16 : ¬ p false 1 5 := fun t => c594 h h8 h15 h4 h7 t h0
  have h17 : ¬ p false 2 4 := fun t => c256 h h8 h15 t _x12 h7 h13
  have h18 : ¬ p false 0 5 := fun t => c596 h t h15 h4 h7 h13 h0
  have h19 : p true 1 5 := Classical.byContradiction (fun t => c10 h h16 t)
  have h20 : p true 2 4 := Classical.byContradiction (fun t => c13 h h17 t)
  have h21 : p false 3 5 := Classical.byContradiction (fun t => c1526 h h2 _x7 h17 h10 h18 h16 t _x19)
  have h22 : ¬ p false 1 4 := fun t => c586 h h8 h15 t h7 h21 h0
  have h23 : p true 1 4 := Classical.byContradiction (fun t => c9 h h22 t)
  have h24 : ¬ p true 5 6 := fun t => c401 h h3 h9 h23 h1 t h11
  exact c12905 h h23 h20 _x27 h19 h24 h12 h9 h1 h3 _x37 h6 _x29
theorem c12915 (_x15 : p false 2 6) (_x32 : p true 1 6) (_x26 : p true 0 5) (_x35 : p true 2 5) (_x1 : p false 0 1) (_x12 : p false 2 3) (_x40 : p true 4 5) (_x37 : ¬ p true 3 4) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : ¬ p false 0 2 := fun t => c12823 h t _x37 _x7 _x29 _x27
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h h1 t)
  have h3 : ¬ p true 4 6 := fun t => c439 h _x26 h2 h0 _x32 t _x40
  have h4 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 _x27)
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h8 : ¬ p false 1 4 := fun t => c170 h h7 _x1 t h4 _x12 _x15
  have h9 : ¬ p false 0 4 := fun t => c156 h t _x1 h6 _x12 _x15 h5
  have h10 : p true 1 4 := Classical.byContradiction (fun t => c9 h h8 t)
  have h11 : p true 0 4 := Classical.byContradiction (fun t => c4 h h9 t)
  have h12 : ¬ p true 5 6 := fun t => c457 h h11 h2 _x35 t _x32 h10
  have h13 : ¬ p true 2 6 := fun t => c459 h _x26 h2 t _x32 h10 _x40
  have h14 : p true 2 3 := Classical.byContradiction (fun t => c12873 h t h3 h13 h12 h10 _x40 h2 _x37 h0 _x29 _x27)
  have h15 : ¬ p true 3 5 := fun t => c131 h _x26 h11 h10 h0 h14 t
  have h16 : ¬ p true 0 3 := fun t => c115 h _x26 t h14 h0 h10 _x40
  exact c1748 h h16 _x29 _x37 h15 _x27 h13 h3 h12
theorem c12916 (_x32 : p true 1 6) (_x12 : p false 2 3) (_x19 : ¬ p false 4 5) (_x37 : ¬ p true 3 4) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 _x27)
  have h2 : p false 5 6 := Classical.byContradiction (fun t => c12872 h t _x19 _x37 _x7 _x29 _x27)
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h4 : p false 0 1 := Classical.byContradiction (fun t => c12914 h t _x12 _x19 _x37 _x7 _x29 _x27)
  have h5 : ¬ p false 0 5 := fun t => c504 h t h4 h0 h3 h1 h2
  have h6 : p true 0 5 := Classical.byContradiction (fun t => c5 h h5 t)
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h8 : ¬ p false 2 5 := fun t => c274 h h7 h4 h0 _x12 t h2
  have h9 : p true 2 5 := Classical.byContradiction (fun t => c14 h h8 t)
  have h10 : ¬ p false 2 4 := fun t => c154 h h7 h4 h0 _x12 t h1
  have h11 : p true 2 4 := Classical.byContradiction (fun t => c13 h h10 t)
  have h12 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h13 : ¬ p false 0 2 := fun t => c12823 h t _x37 _x7 _x29 _x27
  have h14 : p true 0 2 := Classical.byContradiction (fun t => c2 h h13 t)
  have h15 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h16 : ¬ p true 4 6 := fun t => c439 h h6 h14 h15 _x32 t h12
  have h17 : ¬ p false 2 6 := fun t => c12915 h t _x32 h6 h9 h4 _x12 h12 _x37 _x7 _x29 _x27
  have h18 : p true 2 6 := Classical.byContradiction (fun t => c15 h h17 t)
  have h19 : ¬ p true 0 1 := fun t => c419 h h6 t _x32 h18 h11 h12
  have h20 : ¬ p true 1 4 := fun t => c459 h h6 h14 h18 _x32 t h12
  have h21 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h20)
  have h22 : ¬ p false 3 5 := fun t => c514 h h7 h4 h21 h3 t h2
  have h23 : p true 3 5 := Classical.byContradiction (fun t => c17 h h22 t)
  have h24 : p false 1 5 := Classical.byContradiction (fun t => c1526 h h13 _x7 h10 h17 h5 t h22 _x19)
  have h25 : ¬ p true 3 6 := fun t => c759 h _x32 h15 h11 h12 h23 t
  have h26 : ¬ p false 0 4 := fun t => c594 h h7 t h3 h0 h24 h2
  have h27 : p true 0 4 := Classical.byContradiction (fun t => c4 h h26 t)
  have h28 : ¬ p true 5 6 := fun t => c441 h h27 h14 h15 _x32 t h12
  have h29 : ¬ p true 1 5 := fun t => c461 h h27 h14 h18 _x32 t h12
  exact c1393 h h19 _x29 h20 h29 _x27 h25 h16 h28
theorem c12918 (_x31 : p true 1 5) (_x36 : ¬ p true 2 6) (_x25 : p true 0 4) (_x30 : p true 1 4) (_x42 : ¬ p true 5 6) (_x32 : ¬ p true 1 6) (_x40 : p true 4 5) (_x23 : p true 0 2) (_x37 : ¬ p true 3 4) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 0 3 := Classical.byContradiction (fun t => c12381 h t _x30 _x42 _x23 _x32 _x25 _x36 _x37 _x31 _x29 _x27)
  have h1 : ¬ p true 2 3 := fun t => c117 h _x25 h0 t _x28 _x31 _x40
  have h2 : ¬ p true 3 5 := fun t => c77 h h0 _x23 _x28 _x30 _x40 t
  exact c1740 h _x29 h1 _x37 h2 _x27 _x32 _x36 _x42
theorem c12919 (_x36 : ¬ p true 2 6) (_x25 : p true 0 4) (_x30 : p true 1 4) (_x42 : ¬ p true 5 6) (_x32 : ¬ p true 1 6) (_x26 : p true 0 5) (_x1 : p false 0 1) (_x40 : p true 4 5) (_x37 : ¬ p true 3 4) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : ¬ p false 0 2 := fun t => c12823 h t _x37 _x7 _x29 _x27
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c2 h h0 t)
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 _x27)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h6 : ¬ p true 1 5 := fun t => c12918 h t _x36 _x25 _x30 _x42 _x32 _x40 h1 _x37 h4 _x29 _x27
  have h7 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h6)
  have h8 : ¬ p false 3 5 := fun t => c526 h h5 _x1 h7 t h2 h3
  have h9 : p true 0 3 := Classical.byContradiction (fun t => c12263 h t _x32 _x42 _x25 _x37 _x26 _x36 h7 h4 _x29 _x27)
  have h10 : p true 3 5 := Classical.byContradiction (fun t => c17 h h8 t)
  exact c77 h h9 h1 h4 _x30 _x40 h10
theorem c12920 (_x15 : p false 2 6) (_x12 : p false 2 3) (_x19 : ¬ p false 4 5) (_x37 : ¬ p true 3 4) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : ¬ p true 1 6 := fun t => c12916 h t _x12 _x19 _x37 _x7 _x29 _x27
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 _x27)
  have h3 : p false 5 6 := Classical.byContradiction (fun t => c12872 h t _x19 _x37 _x7 _x29 _x27)
  have h4 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h5 : p false 0 1 := Classical.byContradiction (fun t => c12914 h t _x12 _x19 _x37 _x7 _x29 _x27)
  have h6 : ¬ p false 0 5 := fun t => c504 h t h5 h1 h4 h2 h3
  have h7 : p true 0 5 := Classical.byContradiction (fun t => c5 h h6 t)
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h9 : ¬ p false 2 5 := fun t => c274 h h8 h5 h1 _x12 t h3
  have h10 : p true 2 5 := Classical.byContradiction (fun t => c14 h h9 t)
  have h11 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h12 : ¬ p false 0 2 := fun t => c12823 h t _x37 _x7 _x29 _x27
  have h13 : p true 0 2 := Classical.byContradiction (fun t => c2 h h12 t)
  have h14 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h15 : ¬ p false 1 4 := fun t => c170 h h8 h5 t h4 _x12 _x15
  have h16 : ¬ p false 0 4 := fun t => c156 h t h5 h1 _x12 _x15 h2
  have h17 : ¬ p true 5 6 := fun t => c12855 h _x15 h5 _x12 h0 t h11 _x37 _x7 _x29 _x27
  have h18 : p true 1 4 := Classical.byContradiction (fun t => c9 h h15 t)
  have h19 : p true 0 4 := Classical.byContradiction (fun t => c4 h h16 t)
  have h20 : p true 2 6 := Classical.byContradiction (fun t => c12919 h t h19 h18 h17 h0 h7 h5 h11 _x37 _x7 _x29 _x27)
  have h21 : ¬ p true 2 3 := fun t => c12778 h h18 h0 h20 h5 h19 h3 h11 t _x37 _x7 _x29 _x27
  have h22 : p true 4 6 := Classical.byContradiction (fun t => c12893 h h21 t h18 h17 h0 h11 h13 _x37 h14 _x29 _x27)
  have h23 : ¬ p true 1 5 := fun t => c489 h h7 h19 h22 h20 h14 t
  have h24 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h23)
  have h25 : ¬ p false 3 5 := fun t => c526 h h8 h5 h24 t h4 h2
  have h26 : ¬ p false 0 3 := fun t => c536 h t h5 h24 h3 h2 h4
  have h27 : p true 3 5 := Classical.byContradiction (fun t => c17 h h25 t)
  have h28 : p true 0 3 := Classical.byContradiction (fun t => c3 h h26 t)
  exact c693 h h19 h28 h27 h10 h20 h22
theorem c12921 (_x42 : p true 5 6) (_x25 : p true 0 4) (_x15 : ¬ p false 2 6) (_x5 : ¬ p false 0 5) (_x13 : ¬ p false 2 4) (_x1 : p false 0 1) (_x21 : p false 5 6) (_x19 : ¬ p false 4 5) (_x2 : ¬ p false 0 2) (_x16 : p false 3 4) (_x20 : p false 4 6) (_x7 : ¬ p false 1 2) (_x6 : p false 0 6) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : ¬ p true 1 4 := fun t => c469 h h1 _x25 t h3 h0 _x42
  have h5 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h4)
  have h6 : ¬ p false 3 5 := fun t => c514 h _x6 _x1 h5 _x16 t _x21
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c17 h h6 t)
  have h8 : p false 1 5 := Classical.byContradiction (fun t => c1526 h _x2 _x7 _x13 _x15 _x5 t h6 _x19)
  have h9 : ¬ p true 0 3 := fun t => c697 h _x25 t h7 _x42 h0 h2
  have h10 : ¬ p false 0 3 := fun t => c536 h t _x1 h8 _x21 _x20 _x16
  exact c3 h h10 h9
theorem c12922 (_x10 : ¬ p false 1 5) (_x25 : p true 0 4) (_x12 : p false 2 3) (_x19 : ¬ p false 4 5) (_x37 : ¬ p true 3 4) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 _x27)
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h3 : ¬ p false 0 2 := fun t => c12823 h t _x37 _x7 _x29 _x27
  have h4 : p false 5 6 := Classical.byContradiction (fun t => c12872 h t _x19 _x37 _x7 _x29 _x27)
  have h5 : p false 0 1 := Classical.byContradiction (fun t => c12914 h t _x12 _x19 _x37 _x7 _x29 _x27)
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h7 : ¬ p false 2 4 := fun t => c154 h h0 h5 h6 _x12 t h1
  have h8 : ¬ p false 0 5 := fun t => c504 h t h5 h6 h2 h1 h4
  have h9 : ¬ p false 2 6 := fun t => c12920 h t _x12 _x19 _x37 _x7 _x29 _x27
  have h10 : ¬ p true 5 6 := fun t => c12921 h t _x25 h9 h8 h7 h5 h4 _x19 h3 h2 h1 _x7 h0
  have h11 : p true 2 6 := Classical.byContradiction (fun t => c15 h h9 t)
  have h12 : ¬ p true 1 6 := fun t => c12916 h t _x12 _x19 _x37 _x7 _x29 _x27
  have h13 : p true 0 5 := Classical.byContradiction (fun t => c5 h h8 t)
  have h14 : p true 2 4 := Classical.byContradiction (fun t => c13 h h7 t)
  have h15 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h16 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h17 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h18 : p false 3 5 := Classical.byContradiction (fun t => c1526 h h3 _x7 h7 h9 h8 _x10 t _x19)
  have h19 : ¬ p true 4 6 := fun t => c489 h h13 _x25 t h11 h16 h17
  have h20 : ¬ p false 1 4 := fun t => c514 h h0 h5 t h2 h18 h4
  have h21 : p true 2 3 := Classical.byContradiction (fun t => c12899 h t h19 h17 h14 _x25 h10 h12 _x37 h16 _x29 _x27)
  have h22 : p true 1 4 := Classical.byContradiction (fun t => c9 h h20 t)
  exact c12778 h h22 h12 h11 h5 _x25 h4 h15 h21 _x37 _x7 _x29 _x27
theorem c12923 (_x25 : p true 0 4) (_x12 : p false 2 3) (_x19 : ¬ p false 4 5) (_x37 : ¬ p true 3 4) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : ¬ p false 2 6 := fun t => c12920 h t _x12 _x19 _x37 _x7 _x29 _x27
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c15 h h0 t)
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 _x27)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h5 : p false 0 1 := Classical.byContradiction (fun t => c12914 h t _x12 _x19 _x37 _x7 _x29 _x27)
  have h6 : ¬ p false 2 4 := fun t => c154 h h4 h5 h3 _x12 t h2
  have h7 : p true 2 4 := Classical.byContradiction (fun t => c13 h h6 t)
  have h8 : p false 5 6 := Classical.byContradiction (fun t => c12872 h t _x19 _x37 _x7 _x29 _x27)
  have h9 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h10 : ¬ p false 0 5 := fun t => c504 h t h5 h3 h9 h2 h8
  have h11 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h12 : ¬ p false 0 2 := fun t => c12823 h t _x37 _x7 _x29 _x27
  have h13 : p true 0 2 := Classical.byContradiction (fun t => c2 h h12 t)
  have h14 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h15 : ¬ p true 5 6 := fun t => c12921 h t _x25 h0 h10 h6 h5 h8 _x19 h12 h9 h2 _x7 h4
  have h16 : p false 1 5 := Classical.byContradiction (fun t => c12922 h t _x25 _x12 _x19 _x37 _x7 _x29 _x27)
  have h17 : ¬ p false 3 5 := fun t => c526 h h4 h5 h16 t h9 h2
  have h18 : ¬ p false 0 3 := fun t => c536 h t h5 h16 h8 h2 h9
  have h19 : p true 3 5 := Classical.byContradiction (fun t => c17 h h17 t)
  have h20 : p true 0 3 := Classical.byContradiction (fun t => c3 h h18 t)
  have h21 : ¬ p true 3 6 := fun t => c661 h _x25 h13 h1 t h19 h11
  have h22 : ¬ p true 0 1 := fun t => c29 h h20 t h14 h7 h11 h19
  have h23 : ¬ p true 1 4 := fun t => c77 h h20 h13 h14 t h11 h19
  have h24 : ¬ p true 1 5 := fun t => c127 h _x25 h20 h19 t h14 h7
  have h25 : ¬ p true 4 6 := fun t => c665 h h20 h13 h1 t h11 h19
  exact c1393 h h22 _x29 h23 h24 _x27 h21 h25 h15
theorem c12924 (_x12 : p false 2 3) (_x19 : ¬ p false 4 5) (_x37 : ¬ p true 3 4) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c12872 h t _x19 _x37 _x7 _x29 _x27)
  have h1 : ¬ p false 0 2 := fun t => c12823 h t _x37 _x7 _x29 _x27
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 _x27)
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h6 : p false 0 1 := Classical.byContradiction (fun t => c12914 h t _x12 _x19 _x37 _x7 _x29 _x27)
  have h7 : ¬ p false 2 4 := fun t => c154 h h5 h6 h4 _x12 t h3
  have h8 : ¬ p false 0 5 := fun t => c504 h t h6 h4 h2 h3 h0
  have h9 : ¬ p true 1 6 := fun t => c12916 h t _x12 _x19 _x37 _x7 _x29 _x27
  have h10 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h9)
  have h11 : ¬ p false 2 6 := fun t => c12920 h t _x12 _x19 _x37 _x7 _x29 _x27
  have h12 : ¬ p true 0 4 := fun t => c12923 h t _x12 _x19 _x37 _x7 _x29 _x27
  have h13 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h12)
  have h14 : ¬ p false 1 5 := fun t => c594 h h5 h13 h2 h4 t h0
  have h15 : ¬ p false 3 5 := fun t => c546 h h13 h6 h10 h0 t h2
  exact c1526 h h1 _x7 h7 h11 h8 h14 h15 _x19
theorem c12925 (_x31 : p true 1 5) (_x32 : p true 1 6) (_x25 : p true 0 4) (_x15 : p false 2 6) (_x22 : p true 0 1) (_x19 : ¬ p false 4 5) (_x37 : ¬ p true 3 4) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h2 : ¬ p false 0 2 := fun t => c12823 h t _x37 _x7 _x29 _x27
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c2 h h2 t)
  have h4 : ¬ p true 5 6 := fun t => c441 h _x25 h3 h0 _x32 t h1
  have h5 : ¬ p false 2 3 := fun t => c12924 h t _x19 _x37 _x7 _x29 _x27
  have h6 : p true 2 3 := Classical.byContradiction (fun t => c12 h h5 t)
  have h7 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h8 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 _x27)
  have h9 : ¬ p true 2 6 := fun t => c461 h _x25 h3 t _x32 _x31 h1
  have h10 : ¬ p true 0 3 := fun t => c117 h _x25 t h6 h0 _x31 h1
  have h11 : p true 4 6 := Classical.byContradiction (fun t => c12876 h _x25 h6 h9 t _x31 h4 _x22 h1 _x37 h0 _x29 _x27)
  have h12 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h10)
  have h13 : ¬ p true 2 5 := fun t => c425 h h3 _x22 _x32 h11 h1 t
  have h14 : ¬ p true 0 5 := fun t => c439 h t h3 h0 _x32 h11 h1
  have h15 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h13)
  have h16 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h14)
  exact c688 h h16 h12 h7 h8 _x15 h15
theorem c12926 (_x32 : p true 1 6) (_x25 : p true 0 4) (_x15 : p false 2 6) (_x1 : ¬ p false 0 1) (_x19 : ¬ p false 4 5) (_x37 : ¬ p true 3 4) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : ¬ p false 2 3 := fun t => c12924 h t _x19 _x37 _x7 _x29 _x27
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c12 h h1 t)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h4 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h5 : ¬ p true 3 5 := fun t => c25 h _x25 h3 h0 h2 t h4
  have h6 : p false 5 6 := Classical.byContradiction (fun t => c12872 h t _x19 _x37 _x7 _x29 _x27)
  have h7 : ¬ p false 0 2 := fun t => c12823 h t _x37 _x7 _x29 _x27
  have h8 : p true 0 2 := Classical.byContradiction (fun t => c2 h h7 t)
  have h9 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h10 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 _x27)
  have h11 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h12 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h13 : ¬ p true 5 6 := fun t => c441 h _x25 h8 h0 _x32 t h4
  have h14 : ¬ p true 1 5 := fun t => c12925 h t _x32 _x25 _x15 h3 _x19 _x37 _x7 _x29 _x27
  have h15 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h14)
  have h16 : ¬ p false 2 5 := fun t => c808 h h15 h11 h9 h10 _x15 t
  have h17 : ¬ p false 0 5 := fun t => c610 h h12 t h15 h11 h9 h10
  have h18 : ¬ p false 0 4 := fun t => c594 h h12 t h9 h11 h15 h6
  have h19 : ¬ p false 2 4 := fun t => c804 h h15 h11 h9 t _x15 h6
  have h20 : p true 2 5 := Classical.byContradiction (fun t => c14 h h16 t)
  have h21 : p false 0 3 := Classical.byContradiction (fun t => c936 h _x1 t h18 h17 _x7 h1 h19 h16)
  have h22 : p true 0 5 := Classical.byContradiction (fun t => c5 h h17 t)
  have h23 : ¬ p true 2 6 := fun t => c421 h _x25 h3 _x32 t h20 h4
  have h24 : ¬ p true 4 6 := fun t => c425 h h8 h3 _x32 t h4 h20
  have h25 : ¬ p false 1 4 := fun t => c562 h h12 h21 h9 t h15 h6
  have h26 : p true 0 3 := Classical.byContradiction (fun t => c1748 h t _x29 _x37 h5 _x27 h23 h24 h13)
  have h27 : p true 1 4 := Classical.byContradiction (fun t => c9 h h25 t)
  exact c115 h h22 h26 h2 h0 h27 h4
theorem c12927 (_x31 : p true 1 5) (_x42 : ¬ p true 5 6) (_x32 : ¬ p true 1 6) (_x25 : p true 0 4) (_x22 : p true 0 1) (_x33 : p true 2 3) (_x40 : p true 4 5) (_x23 : p true 0 2) (_x37 : ¬ p true 3 4) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : ¬ p true 3 5 := fun t => c25 h _x25 _x22 _x28 _x33 t _x40
  have h1 : ¬ p true 0 3 := fun t => c117 h _x25 t _x33 _x28 _x31 _x40
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c1750 h h1 _x29 _x37 h0 _x27 _x32 t _x42)
  have h3 : p true 4 6 := Classical.byContradiction (fun t => c1749 h h1 _x29 _x37 h0 _x27 _x32 t _x42)
  exact c413 h _x23 _x22 _x31 _x40 h3 h2
theorem c12928 (_x25 : p true 0 4) (_x15 : p false 2 6) (_x1 : ¬ p false 0 1) (_x19 : ¬ p false 4 5) (_x37 : ¬ p true 3 4) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : ¬ p false 2 3 := fun t => c12924 h t _x19 _x37 _x7 _x29 _x27
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c12 h h1 t)
  have h3 : p false 5 6 := Classical.byContradiction (fun t => c12872 h t _x19 _x37 _x7 _x29 _x27)
  have h4 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h5 : ¬ p false 0 2 := fun t => c12823 h t _x37 _x7 _x29 _x27
  have h6 : p true 0 2 := Classical.byContradiction (fun t => c2 h h5 t)
  have h7 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h8 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 _x27)
  have h9 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h10 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h11 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h12 : ¬ p true 1 6 := fun t => c12926 h t _x25 _x15 _x1 _x19 _x37 _x7 _x29 _x27
  have h13 : ¬ p true 5 6 := fun t => c12859 h _x25 _x15 _x1 h1 h12 t h4 _x37 _x7 _x29 _x27
  have h14 : ¬ p true 1 5 := fun t => c12927 h t h13 h12 _x25 h0 h2 h4 h6 _x37 h9 _x29 _x27
  have h15 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h14)
  have h16 : ¬ p false 2 5 := fun t => c808 h h15 h10 h7 h8 _x15 t
  have h17 : ¬ p false 0 5 := fun t => c610 h h11 t h15 h10 h7 h8
  have h18 : ¬ p false 0 4 := fun t => c594 h h11 t h7 h10 h15 h3
  have h19 : ¬ p false 2 4 := fun t => c804 h h15 h10 h7 t _x15 h3
  have h20 : p true 2 5 := Classical.byContradiction (fun t => c14 h h16 t)
  have h21 : p false 0 3 := Classical.byContradiction (fun t => c936 h _x1 t h18 h17 _x7 h1 h19 h16)
  have h22 : p true 0 5 := Classical.byContradiction (fun t => c5 h h17 t)
  have h23 : ¬ p false 1 4 := fun t => c562 h h11 h21 h7 t h15 h3
  have h24 : p true 1 4 := Classical.byContradiction (fun t => c9 h h23 t)
  have h25 : ¬ p true 0 3 := fun t => c115 h h22 t h2 h9 h24 h4
  have h26 : p true 4 6 := Classical.byContradiction (fun t => c12902 h h24 t h20 _x25 h13 h12 h0 h4 h6 _x37 h9 _x29 _x27)
  have h27 : p true 2 6 := Classical.byContradiction (fun t => c12263 h h25 h12 h13 _x25 _x37 h22 t h15 h9 _x29 _x27)
  exact c12310 h h22 h24 _x25 _x37 h27 h0 h26 h9 _x29
theorem c12929 (_x42 : p true 5 6) (_x32 : p true 1 6) (_x4 : p false 0 4) (_x15 : p false 2 6) (_x22 : p true 0 1) (_x33 : p true 2 3) (_x21 : p false 5 6) (_x40 : p true 4 5) (_x23 : p true 0 2) (_x16 : p false 3 4) (_x28 : p true 1 2) (_x8 : p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p true 2 4 := fun t => c429 h _x23 _x22 _x32 _x42 _x40 t
  have h1 : ¬ p true 3 5 := fun t => c309 h _x23 _x22 _x32 _x42 t _x33
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h0)
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h1)
  have h4 : ¬ p false 1 4 := fun t => c816 h t _x8 h3 _x21 _x15 h2
  have h5 : ¬ p false 0 3 := fun t => c696 h _x4 t h3 _x21 _x15 h2
  have h6 : ¬ p false 0 5 := fun t => c736 h _x6 t h3 _x16 h2 _x15
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c9 h h4 t)
  have h8 : p true 0 3 := Classical.byContradiction (fun t => c3 h h5 t)
  have h9 : p true 0 5 := Classical.byContradiction (fun t => c5 h h6 t)
  exact c115 h h9 h8 _x33 _x28 h7 _x40
theorem c12930 (_x30 : p true 1 4) (_x13 : p false 2 4) (_x4 : p false 0 4) (_x15 : p false 2 6) (_x22 : p true 0 1) (_x33 : p true 2 3) (_x21 : p false 5 6) (_x40 : p true 4 5) (_x23 : p true 0 2) (_x16 : p false 3 4) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p true 3 5 := fun t => c57 h _x23 _x22 _x30 _x40 t _x33
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h0)
  have h2 : ¬ p false 2 5 := fun t => c718 h _x6 _x4 _x16 h1 t _x15
  have h3 : ¬ p false 0 3 := fun t => c696 h _x4 t h1 _x21 _x15 _x13
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c14 h h2 t)
  have h5 : p true 0 3 := Classical.byContradiction (fun t => c3 h h3 t)
  exact c55 h h5 _x22 _x30 _x40 h4 _x33
theorem c12931 (_x13 : p false 2 4) (_x36 : ¬ p true 2 6) (_x32 : p true 1 6) (_x25 : ¬ p true 0 4) (_x15 : p false 2 6) (_x1 : ¬ p false 0 1) (_x12 : ¬ p false 2 3) (_x21 : p false 5 6) (_x40 : p true 4 5) (_x23 : p true 0 2) (_x37 : ¬ p true 3 4) (_x20 : p false 4 6) (_x28 : p true 1 2) (_x8 : p false 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h4 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h5 : ¬ p true 5 6 := fun t => c12929 h t _x32 h4 _x15 h3 h2 _x21 _x40 _x23 h1 _x28 _x8 h0
  have h6 : ¬ p false 1 5 := fun t => c594 h h0 h4 h1 _x8 t _x21
  have h7 : p true 1 5 := Classical.byContradiction (fun t => c10 h h6 t)
  have h8 : ¬ p true 1 4 := fun t => c12930 h t _x13 h4 _x15 h3 h2 _x21 _x40 _x23 h1 h0
  have h9 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h8)
  have h10 : ¬ p false 3 5 := fun t => c586 h h0 h4 h9 _x8 t _x21
  have h11 : ¬ p false 0 3 := fun t => c230 h h0 t _x8 h9 _x13 _x15
  have h12 : p true 3 5 := Classical.byContradiction (fun t => c17 h h10 t)
  have h13 : p true 0 3 := Classical.byContradiction (fun t => c3 h h11 t)
  have h14 : ¬ p true 2 4 := fun t => c29 h h13 h3 _x28 t _x40 h12
  have h15 : p true 3 6 := Classical.byContradiction (fun t => c1858 h _x25 h8 h14 _x37 _x27 _x36 t h5)
  have h16 : ¬ p true 0 5 := fun t => c319 h t _x23 _x28 _x32 h15 h12
  have h17 : ¬ p true 2 5 := fun t => c333 h h13 _x23 t h7 _x32 h15
  have h18 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h16)
  have h19 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h17)
  have h20 : ¬ p false 3 6 := fun t => c588 h h18 h4 h9 _x8 t _x21
  exact c10645 h _x15 _x20 h9 _x1 _x12 h20 h10 h19 _x13 h0 h18
theorem c12932 (_x38 : ¬ p true 3 5) (_x18 : p false 3 6) (_x24 : ¬ p true 0 3) (_x13 : ¬ p false 2 4) (_x36 : ¬ p true 2 6) (_x42 : ¬ p true 5 6) (_x10 : ¬ p false 1 5) (_x4 : p false 0 4) (_x15 : p false 2 6) (_x1 : ¬ p false 0 1) (_x12 : ¬ p false 2 3) (_x37 : ¬ p true 3 4) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h1 : ¬ p false 0 2 := fun t => c12823 h t _x37 _x7 _x29 _x27
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 _x27)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h5 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h6 : p true 4 6 := Classical.byContradiction (fun t => c1748 h _x24 _x29 _x37 _x38 _x27 _x36 t _x42)
  have h7 : ¬ p false 2 5 := fun t => c718 h h4 _x4 h2 h5 t _x15
  have h8 : ¬ p false 0 5 := fun t => c11934 h h1 _x10 t _x12 h3 _x18 _x4 _x1 h7 h5 _x13 h4
  exact c12105 h h7 h8 _x12 h5 h0 _x1 h6 _x7 _x29 _x27
theorem c12933 (_x36 : ¬ p true 2 6) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x1 : ¬ p false 0 1) (_x19 : ¬ p false 4 5) (_x37 : ¬ p true 3 4) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h4 : ¬ p false 0 2 := fun t => c12823 h t _x37 _x7 _x29 _x27
  have h5 : p true 0 2 := Classical.byContradiction (fun t => c2 h h4 t)
  have h6 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h7 : p false 5 6 := Classical.byContradiction (fun t => c12872 h t _x19 _x37 _x7 _x29 _x27)
  have h8 : ¬ p false 2 3 := fun t => c12924 h t _x19 _x37 _x7 _x29 _x27
  have h9 : p true 2 3 := Classical.byContradiction (fun t => c12 h h8 t)
  have h10 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h11 : ¬ p true 0 4 := fun t => c12928 h t _x15 _x1 _x19 _x37 _x7 _x29 _x27
  have h12 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h11)
  have h13 : ¬ p true 5 6 := fun t => c12929 h t _x32 h12 _x15 h10 h9 h7 h6 h5 h3 h2 h1 h0
  have h14 : ¬ p false 1 5 := fun t => c594 h h0 h12 h3 h1 t h7
  have h15 : p true 1 5 := Classical.byContradiction (fun t => c10 h h14 t)
  have h16 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 _x27)
  have h17 : ¬ p false 2 4 := fun t => c12931 h t _x36 _x32 h11 _x15 _x1 h8 h7 h6 h5 _x37 h16 h2 h1 _x27
  have h18 : p true 2 4 := Classical.byContradiction (fun t => c13 h h17 t)
  have h19 : ¬ p true 3 6 := fun t => c859 h _x32 h15 h6 h18 h9 t
  have h20 : ¬ p true 0 3 := fun t => c67 h t h10 h15 h6 h18 h9
  have h21 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h19)
  have h22 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h20)
  have h23 : p true 3 5 := Classical.byContradiction (fun t => c12932 h t h21 h20 h17 _x36 h13 h14 h12 _x15 _x1 h8 _x37 _x7 _x29 _x27)
  have h24 : ¬ p true 1 4 := fun t => c57 h h5 h10 t h6 h23 h9
  have h25 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h24)
  have h26 : ¬ p false 3 5 := fun t => c586 h h0 h12 h25 h1 t h7
  have h27 : ¬ p false 0 5 := fun t => c552 h t h22 h1 h25 h16 h7
  exact c1536 h h4 _x7 h8 h17 h27 h14 h26 _x19
theorem c12934 (_x13 : p false 2 4) (_x36 : p true 2 6) (_x32 : p true 1 6) (_x4 : p false 0 4) (_x15 : p false 2 6) (_x22 : p true 0 1) (_x33 : p true 2 3) (_x21 : p false 5 6) (_x40 : p true 4 5) (_x23 : p true 0 2) (_x16 : p false 3 4) (_x8 : p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p false 1 5 := fun t => c594 h _x6 _x4 _x16 _x8 t _x21
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h h0 t)
  have h2 : ¬ p true 1 4 := fun t => c12930 h t _x13 _x4 _x15 _x22 _x33 _x21 _x40 _x23 _x16 _x6
  have h3 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h2)
  have h4 : ¬ p false 3 5 := fun t => c586 h _x6 _x4 h3 _x8 t _x21
  have h5 : ¬ p false 0 3 := fun t => c230 h _x6 t _x8 h3 _x13 _x15
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h h4 t)
  have h7 : p true 0 3 := Classical.byContradiction (fun t => c3 h h5 t)
  exact c341 h h7 _x23 _x36 _x32 h1 h6
theorem c12935 (_x32 : p true 1 6) (_x15 : p false 2 6) (_x1 : ¬ p false 0 1) (_x19 : ¬ p false 4 5) (_x37 : ¬ p true 3 4) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c12872 h t _x19 _x37 _x7 _x29 _x27)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : ¬ p true 0 4 := fun t => c12928 h t _x15 _x1 _x19 _x37 _x7 _x29 _x27
  have h5 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h4)
  have h6 : ¬ p false 1 5 := fun t => c594 h h1 h5 h2 h3 t h0
  have h7 : p true 1 5 := Classical.byContradiction (fun t => c10 h h6 t)
  have h8 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h9 : ¬ p false 2 3 := fun t => c12924 h t _x19 _x37 _x7 _x29 _x27
  have h10 : p true 2 3 := Classical.byContradiction (fun t => c12 h h9 t)
  have h11 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h12 : ¬ p false 0 2 := fun t => c12823 h t _x37 _x7 _x29 _x27
  have h13 : p true 0 2 := Classical.byContradiction (fun t => c2 h h12 t)
  have h14 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 _x27)
  have h15 : p true 2 6 := Classical.byContradiction (fun t => c12933 h t _x32 _x15 _x1 _x19 _x37 _x7 _x29 _x27)
  have h16 : ¬ p false 2 4 := fun t => c12934 h t h15 _x32 h5 _x15 h8 h10 h0 h11 h13 h2 h3 h1
  have h17 : p true 2 4 := Classical.byContradiction (fun t => c13 h h16 t)
  have h18 : ¬ p true 0 5 := fun t => c419 h t h8 _x32 h15 h17 h11
  have h19 : ¬ p true 0 3 := fun t => c67 h t h8 h7 h11 h17 h10
  have h20 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h18)
  have h21 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h19)
  have h22 : ¬ p false 1 6 := fun t => c596 h h20 h5 h2 h3 t h0
  have h23 : ¬ p false 2 5 := fun t => c688 h h20 h21 h2 h14 _x15 t
  have h24 : ¬ p false 1 4 := fun t => c552 h h20 h21 h3 t h14 h0
  exact c1171 h _x1 h24 h6 h22 h12 h9 h16 h23
theorem c12936 (_x13 : p false 2 4) (_x36 : ¬ p true 2 6) (_x32 : ¬ p true 1 6) (_x25 : ¬ p true 0 4) (_x15 : p false 2 6) (_x22 : p true 0 1) (_x33 : p true 2 3) (_x21 : p false 5 6) (_x40 : p true 4 5) (_x23 : p true 0 2) (_x37 : ¬ p true 3 4) (_x20 : p false 4 6) (_x28 : p true 1 2) (_x8 : p false 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h3 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h4 : ¬ p false 1 5 := fun t => c594 h h1 h3 h2 _x8 t _x21
  have h5 : p true 1 5 := Classical.byContradiction (fun t => c10 h h4 t)
  have h6 : ¬ p true 1 4 := fun t => c12930 h t _x13 h3 _x15 _x22 _x33 _x21 _x40 _x23 h2 h1
  have h7 : ¬ p false 0 3 := fun t => c232 h h3 t _x8 h0 _x15 _x13
  have h8 : p true 0 3 := Classical.byContradiction (fun t => c3 h h7 t)
  have h9 : ¬ p true 5 6 := fun t => c12861 h h8 _x25 _x15 _x22 _x33 _x32 t _x40 _x23 _x37 _x20 _x28 _x8 _x27
  have h10 : ¬ p true 2 4 := fun t => c67 h h8 _x22 h5 _x40 t _x33
  exact c1860 h _x25 h6 h10 _x37 _x27 _x32 _x36 h9
theorem c12937 (_x36 : ¬ p true 2 6) (_x15 : p false 2 6) (_x1 : ¬ p false 0 1) (_x19 : ¬ p false 4 5) (_x37 : ¬ p true 3 4) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c12872 h t _x19 _x37 _x7 _x29 _x27)
  have h1 : ¬ p true 0 4 := fun t => c12928 h t _x15 _x1 _x19 _x37 _x7 _x29 _x27
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h1)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h5 : ¬ p true 1 6 := fun t => c12935 h t _x15 _x1 _x19 _x37 _x7 _x29 _x27
  have h6 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h5)
  have h7 : ¬ p false 0 5 := fun t => c596 h t h2 h4 h3 h6 h0
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h9 : ¬ p false 1 5 := fun t => c594 h h8 h2 h4 h3 t h0
  have h10 : p true 1 5 := Classical.byContradiction (fun t => c10 h h9 t)
  have h11 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h12 : ¬ p false 2 3 := fun t => c12924 h t _x19 _x37 _x7 _x29 _x27
  have h13 : p true 2 3 := Classical.byContradiction (fun t => c12 h h12 t)
  have h14 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h15 : ¬ p false 0 2 := fun t => c12823 h t _x37 _x7 _x29 _x27
  have h16 : p true 0 2 := Classical.byContradiction (fun t => c2 h h15 t)
  have h17 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 _x27)
  have h18 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h19 : ¬ p false 2 4 := fun t => c12936 h t _x36 h5 h1 _x15 h11 h13 h0 h14 h16 _x37 h17 h18 h3 _x27
  have h20 : p true 2 4 := Classical.byContradiction (fun t => c13 h h19 t)
  have h21 : p false 3 5 := Classical.byContradiction (fun t => c1536 h h15 _x7 h12 h19 h7 h9 t _x19)
  have h22 : ¬ p true 0 3 := fun t => c67 h t h11 h10 h14 h20 h13
  have h23 : ¬ p false 1 4 := fun t => c586 h h8 h2 t h3 h21 h0
  have h24 : ¬ p true 4 6 := fun t => c12103 h h2 h7 h13 h21 h10 _x1 t _x7 _x29 _x27
  have h25 : p true 1 4 := Classical.byContradiction (fun t => c9 h h23 t)
  have h26 : p true 3 5 := Classical.byContradiction (fun t => c1751 h h22 _x29 _x37 t _x27 h5 _x36 h24)
  exact c57 h h16 h11 h25 h14 h26 h13
theorem c12938 (_x13 : p false 2 4) (_x36 : p true 2 6) (_x32 : ¬ p true 1 6) (_x25 : ¬ p true 0 4) (_x15 : p false 2 6) (_x22 : p true 0 1) (_x33 : p true 2 3) (_x21 : p false 5 6) (_x40 : p true 4 5) (_x23 : p true 0 2) (_x37 : ¬ p true 3 4) (_x20 : p false 4 6) (_x28 : p true 1 2) (_x8 : p false 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h2 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h3 : ¬ p false 0 5 := fun t => c596 h t h0 h1 _x8 h2 _x21
  have h4 : p true 0 5 := Classical.byContradiction (fun t => c5 h h3 t)
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h6 : ¬ p false 1 5 := fun t => c594 h h5 h0 h1 _x8 t _x21
  have h7 : p true 1 5 := Classical.byContradiction (fun t => c10 h h6 t)
  have h8 : ¬ p true 1 4 := fun t => c12930 h t _x13 h0 _x15 _x22 _x33 _x21 _x40 _x23 h1 h5
  have h9 : ¬ p false 0 3 := fun t => c232 h h0 t _x8 h2 _x15 _x13
  have h10 : p true 0 3 := Classical.byContradiction (fun t => c3 h h9 t)
  have h11 : ¬ p true 5 6 := fun t => c12861 h h10 _x25 _x15 _x22 _x33 _x32 t _x40 _x23 _x37 _x20 _x28 _x8 _x27
  have h12 : ¬ p true 3 6 := fun t => c369 h h4 h10 t _x36 _x28 h7
  have h13 : ¬ p true 2 4 := fun t => c67 h h10 _x22 h7 _x40 t _x33
  exact c1859 h _x25 h8 h13 _x37 _x27 _x32 h12 h11
theorem c12939 (_x15 : p false 2 6) (_x1 : ¬ p false 0 1) (_x19 : ¬ p false 4 5) (_x37 : ¬ p true 3 4) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : ¬ p false 2 3 := fun t => c12924 h t _x19 _x37 _x7 _x29 _x27
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c12 h h1 t)
  have h3 : p false 5 6 := Classical.byContradiction (fun t => c12872 h t _x19 _x37 _x7 _x29 _x27)
  have h4 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h5 : ¬ p false 0 2 := fun t => c12823 h t _x37 _x7 _x29 _x27
  have h6 : p true 0 2 := Classical.byContradiction (fun t => c2 h h5 t)
  have h7 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h8 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 _x27)
  have h9 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h10 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h11 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h12 : ¬ p true 0 4 := fun t => c12928 h t _x15 _x1 _x19 _x37 _x7 _x29 _x27
  have h13 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h12)
  have h14 : ¬ p false 1 5 := fun t => c594 h h11 h13 h7 h10 t h3
  have h15 : p true 1 5 := Classical.byContradiction (fun t => c10 h h14 t)
  have h16 : ¬ p true 1 6 := fun t => c12935 h t _x15 _x1 _x19 _x37 _x7 _x29 _x27
  have h17 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h16)
  have h18 : ¬ p false 0 5 := fun t => c596 h t h13 h7 h10 h17 h3
  have h19 : p true 2 6 := Classical.byContradiction (fun t => c12937 h t _x15 _x1 _x19 _x37 _x7 _x29 _x27)
  have h20 : ¬ p false 2 4 := fun t => c12938 h t h19 h16 h12 _x15 h0 h2 h3 h4 h6 _x37 h8 h9 h10 _x27
  have h21 : p true 2 4 := Classical.byContradiction (fun t => c13 h h20 t)
  have h22 : p false 3 5 := Classical.byContradiction (fun t => c1536 h h5 _x7 h1 h20 h18 h14 t _x19)
  have h23 : ¬ p false 1 4 := fun t => c586 h h11 h13 t h10 h22 h3
  have h24 : p true 1 4 := Classical.byContradiction (fun t => c9 h h23 t)
  have h25 : ¬ p true 5 6 := fun t => c401 h h6 h0 h24 h4 t h19
  exact c12905 h h24 h21 _x27 h15 h25 h16 h0 h4 h6 _x37 h9 _x29
theorem c12940 (_x32 : p true 1 6) (_x38 : ¬ p true 3 5) (_x25 : p true 0 4) (_x36 : p true 2 6) (_x22 : p true 0 1) (_x40 : p true 4 5) (_x23 : p true 0 2) (_x37 : ¬ p true 3 4) (_x20 : p false 4 6) (_x28 : p true 1 2) (_x8 : p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p true 5 6 := fun t => c393 h _x25 _x22 _x28 _x36 t _x40
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h2 : ¬ p true 1 5 := fun t => c461 h _x25 _x23 _x36 _x32 t _x40
  have h3 : ¬ p true 2 5 := fun t => c421 h _x25 _x22 _x32 _x36 t _x40
  have h4 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h2)
  have h5 : ¬ p false 0 5 := fun t => c610 h _x6 t h4 _x8 h1 _x20
  have h6 : p true 0 5 := Classical.byContradiction (fun t => c5 h h5 t)
  have h7 : ¬ p true 4 6 := fun t => c439 h h6 _x23 _x28 _x32 t _x40
  have h8 : ¬ p true 2 4 := fun t => c419 h h6 _x22 _x32 _x36 t _x40
  have h9 : ¬ p true 1 4 := fun t => c459 h h6 _x23 _x36 _x32 t _x40
  exact c1787 h h9 h8 _x37 h7 h2 h3 _x38 h0
theorem c12941 (_x25 : p true 0 4) (_x1 : ¬ p false 0 1) (_x19 : ¬ p false 4 5) (_x37 : ¬ p true 3 4) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : ¬ p false 2 6 := fun t => c12939 h t _x1 _x19 _x37 _x7 _x29 _x27
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c15 h h0 t)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : ¬ p false 2 3 := fun t => c12924 h t _x19 _x37 _x7 _x29 _x27
  have h4 : p true 2 3 := Classical.byContradiction (fun t => c12 h h3 t)
  have h5 : p false 5 6 := Classical.byContradiction (fun t => c12872 h t _x19 _x37 _x7 _x29 _x27)
  have h6 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h7 : ¬ p false 0 2 := fun t => c12823 h t _x37 _x7 _x29 _x27
  have h8 : p true 0 2 := Classical.byContradiction (fun t => c2 h h7 t)
  have h9 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h10 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 _x27)
  have h11 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h12 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h13 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h14 : ¬ p true 3 5 := fun t => c25 h _x25 h2 h11 h4 t h6
  have h15 : ¬ p true 5 6 := fun t => c393 h _x25 h2 h11 h1 t h6
  have h16 : ¬ p true 1 6 := fun t => c12940 h t h14 _x25 h1 h2 h6 h8 _x37 h10 h11 h12 h13
  have h17 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h16)
  have h18 : ¬ p true 1 5 := fun t => c12927 h t h15 h16 _x25 h2 h4 h6 h8 _x37 h11 _x29 _x27
  have h19 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h18)
  have h20 : ¬ p false 0 5 := fun t => c610 h h13 t h19 h12 h9 h10
  have h21 : ¬ p false 0 4 := fun t => c594 h h13 t h9 h12 h19 h5
  have h22 : p true 0 5 := Classical.byContradiction (fun t => c5 h h20 t)
  have h23 : ¬ p true 4 6 := fun t => c391 h h22 h2 h11 h1 t h6
  have h24 : p true 0 3 := Classical.byContradiction (fun t => c1749 h t _x29 _x37 h14 _x27 h16 h23 h15)
  have h25 : ¬ p true 1 4 := fun t => c115 h h22 h24 h4 h11 t h6
  have h26 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h25)
  have h27 : ¬ p false 0 3 := fun t => c562 h h13 t h9 h26 h19 h5
  have h28 : p false 2 4 := Classical.byContradiction (fun t => c935 h _x1 h27 h21 h20 _x7 h3 t h0)
  have h29 : p false 2 5 := Classical.byContradiction (fun t => c934 h _x1 h27 h21 h20 _x7 h3 t h0)
  exact c802 h h17 h12 h9 h28 h29 h5
theorem c12942 (_x30 : p true 1 4) (_x13 : p false 2 4) (_x32 : p true 1 6) (_x25 : ¬ p true 0 4) (_x15 : ¬ p false 2 6) (_x1 : ¬ p false 0 1) (_x12 : ¬ p false 2 3) (_x21 : p false 5 6) (_x40 : p true 4 5) (_x2 : ¬ p false 0 2) (_x16 : p false 3 4) (_x20 : p false 4 6) (_x8 : p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h3 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h4 : ¬ p false 1 5 := fun t => c594 h _x6 h3 _x16 _x8 t _x21
  have h5 : p true 1 5 := Classical.byContradiction (fun t => c10 h h4 t)
  have h6 : ¬ p true 4 6 := fun t => c413 h h1 h0 h5 _x40 t h2
  have h7 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h8 : ¬ p true 5 6 := fun t => c401 h h1 h0 _x30 _x40 t h2
  have h9 : ¬ p true 0 5 := fun t => c459 h t h1 h2 _x32 _x30 _x40
  have h10 : ¬ p true 3 5 := fun t => c57 h h1 h0 _x30 _x40 t h7
  have h11 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h9)
  have h12 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h10)
  have h13 : ¬ p false 1 6 := fun t => c596 h h11 h3 _x16 _x8 t _x21
  have h14 : ¬ p false 1 4 := fun t => c614 h _x6 h11 h12 _x8 t _x20
  have h15 : p false 2 5 := Classical.byContradiction (fun t => c1169 h _x1 h14 h4 h13 _x2 _x12 t _x15)
  have h16 : ¬ p false 3 6 := fun t => c732 h _x6 h11 h15 _x13 _x16 t
  have h17 : ¬ p false 0 3 := fun t => c682 h _x6 t _x16 _x13 h15 _x21
  have h18 : p true 3 6 := Classical.byContradiction (fun t => c18 h h16 t)
  have h19 : p true 0 3 := Classical.byContradiction (fun t => c3 h h17 t)
  have h20 : ¬ p true 2 4 := fun t => c169 h h19 h0 _x30 t h2 h18
  have h21 : ¬ p true 2 5 := fun t => c333 h h19 h1 t h5 _x32 h18
  exact c10696 h _x25 h21 h10 h1 h8 h2 h18 h6 h0 h20 h9
theorem c12943 (_x9 : p false 1 4) (_x10 : ¬ p false 1 5) (_x4 : p false 0 4) (_x15 : ¬ p false 2 6) (_x22 : p true 0 1) (_x12 : ¬ p false 2 3) (_x21 : p false 5 6) (_x19 : ¬ p false 4 5) (_x2 : ¬ p false 0 2) (_x7 : ¬ p false 1 2) (_x8 : p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h3 : ¬ p false 3 5 := fun t => c586 h _x6 _x4 _x9 _x8 t _x21
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h h3 t)
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c1531 h _x2 _x7 _x12 _x15 t _x10 h3 _x19)
  have h6 : ¬ p true 3 6 := fun t => c293 h h2 _x22 h0 h4 t h1
  have h7 : ¬ p false 3 6 := fun t => c588 h h5 _x4 _x9 _x8 t _x21
  exact c18 h h7 h6
theorem c12944 (_x32 : p true 1 6) (_x9 : ¬ p false 1 4) (_x25 : ¬ p true 0 4) (_x15 : ¬ p false 2 6) (_x1 : ¬ p false 0 1) (_x12 : ¬ p false 2 3) (_x21 : p false 5 6) (_x40 : p true 4 5) (_x2 : ¬ p false 0 2) (_x16 : p false 3 4) (_x20 : p false 4 6) (_x8 : p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h2 : ¬ p false 1 5 := fun t => c594 h _x6 h1 _x16 _x8 t _x21
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h4 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h5 : ¬ p true 0 5 := fun t => c459 h t h4 h3 _x32 h0 _x40
  have h6 : ¬ p false 2 4 := fun t => c12942 h h0 t _x32 _x25 _x15 _x1 _x12 _x21 _x40 _x2 _x16 _x20 _x8 _x6
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h5)
  have h8 : p false 1 6 := Classical.byContradiction (fun t => c1170 h _x1 _x9 h2 t _x2 _x12 h6 _x15)
  exact c596 h h7 h1 _x16 _x8 h8 _x21
theorem c12945 (_x1 : ¬ p false 0 1) (_x19 : ¬ p false 4 5) (_x37 : ¬ p true 3 4) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : ¬ p false 2 3 := fun t => c12924 h t _x19 _x37 _x7 _x29 _x27
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c12 h h0 t)
  have h2 : p false 5 6 := Classical.byContradiction (fun t => c12872 h t _x19 _x37 _x7 _x29 _x27)
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h4 : ¬ p false 0 2 := fun t => c12823 h t _x37 _x7 _x29 _x27
  have h5 : p true 0 2 := Classical.byContradiction (fun t => c2 h h4 t)
  have h6 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 _x27)
  have h8 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h9 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h10 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h11 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h12 : ¬ p false 2 6 := fun t => c12939 h t _x1 _x19 _x37 _x7 _x29 _x27
  have h13 : p true 2 6 := Classical.byContradiction (fun t => c15 h h12 t)
  have h14 : ¬ p true 0 4 := fun t => c12941 h t _x1 _x19 _x37 _x7 _x29 _x27
  have h15 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h14)
  have h16 : ¬ p false 1 5 := fun t => c594 h h10 h15 h6 h9 t h2
  have h17 : p true 1 5 := Classical.byContradiction (fun t => c10 h h16 t)
  have h18 : ¬ p true 4 6 := fun t => c413 h h5 h11 h17 h3 t h13
  have h19 : ¬ p false 1 4 := fun t => c12943 h t h16 h15 h12 h11 h0 h2 _x19 h4 _x7 h9 h10
  have h20 : p true 1 4 := Classical.byContradiction (fun t => c9 h h19 t)
  have h21 : ¬ p true 5 6 := fun t => c401 h h5 h11 h20 h3 t h13
  have h22 : ¬ p true 3 5 := fun t => c57 h h5 h11 h20 h3 t h1
  have h23 : ¬ p true 1 6 := fun t => c12944 h t h19 h14 h12 _x1 h0 h2 h3 h4 h6 h7 h9 h10
  have h24 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h23)
  have h25 : p true 0 3 := Classical.byContradiction (fun t => c1749 h t _x29 _x37 h22 _x27 h23 h18 h21)
  have h26 : ¬ p false 0 5 := fun t => c596 h t h15 h6 h9 h24 h2
  have h27 : ¬ p true 0 5 := fun t => c115 h t h25 h1 h8 h20 h3
  exact c5 h h26 h27
theorem c12946 (_x22 : p true 0 1) (_x32 : p true 1 6) (_x25 : p true 0 4) (_x15 : p false 2 6) (_x19 : ¬ p false 4 5) (_x37 : ¬ p true 3 4) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c12945 h t _x19 _x37 _x7 _x29 _x27)
  have h1 : ¬ p false 2 3 := fun t => c12924 h t _x19 _x37 _x7 _x29 _x27
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c12 h h1 t)
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h4 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 _x27)
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h8 : ¬ p true 3 5 := fun t => c25 h _x25 _x22 h6 h2 t h3
  have h9 : ¬ p true 1 5 := fun t => c12925 h t _x32 _x25 _x15 _x22 _x19 _x37 _x7 _x29 _x27
  have h10 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h8)
  have h11 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h9)
  exact c526 h h7 h0 h11 h10 h4 h5
theorem c12947 (_x31 : p true 1 5) (_x36 : ¬ p true 2 6) (_x32 : p true 1 6) (_x25 : p true 0 4) (_x13 : ¬ p false 2 4) (_x19 : ¬ p false 4 5) (_x37 : ¬ p true 3 4) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 _x27)
  have h3 : p false 5 6 := Classical.byContradiction (fun t => c12872 h t _x19 _x37 _x7 _x29 _x27)
  have h4 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h5 : p false 0 1 := Classical.byContradiction (fun t => c12945 h t _x19 _x37 _x7 _x29 _x27)
  have h6 : ¬ p false 0 5 := fun t => c504 h t h5 h1 h4 h2 h3
  have h7 : p true 0 5 := Classical.byContradiction (fun t => c5 h h6 t)
  have h8 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h9 : ¬ p false 0 2 := fun t => c12823 h t _x37 _x7 _x29 _x27
  have h10 : p true 0 2 := Classical.byContradiction (fun t => c2 h h9 t)
  have h11 : ¬ p true 4 6 := fun t => c439 h h7 h10 h8 _x32 t h0
  have h12 : ¬ p true 5 6 := fun t => c441 h _x25 h10 h8 _x32 t h0
  have h13 : ¬ p false 2 3 := fun t => c12924 h t _x19 _x37 _x7 _x29 _x27
  have h14 : p true 2 3 := Classical.byContradiction (fun t => c12 h h13 t)
  have h15 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h16 : ¬ p true 0 3 := fun t => c117 h _x25 t h14 h8 _x31 h0
  have h17 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h16)
  have h18 : p true 3 5 := Classical.byContradiction (fun t => c1748 h h16 _x29 _x37 t _x27 _x36 h11 h12)
  have h19 : ¬ p false 1 5 := fun t => c536 h h17 h5 t h3 h2 h4
  have h20 : ¬ p true 1 4 := fun t => c89 h _x25 h10 h14 h18 _x31 t
  have h21 : p false 3 5 := Classical.byContradiction (fun t => c1536 h h9 _x7 h13 _x13 h6 h19 t _x19)
  have h22 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h20)
  exact c514 h h15 h5 h22 h4 h21 h3
theorem c12948 (_x36 : ¬ p true 2 6) (_x22 : ¬ p true 0 1) (_x32 : p true 1 6) (_x25 : p true 0 4) (_x13 : ¬ p false 2 4) (_x19 : ¬ p false 4 5) (_x37 : ¬ p true 3 4) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 _x27)
  have h3 : p false 5 6 := Classical.byContradiction (fun t => c12872 h t _x19 _x37 _x7 _x29 _x27)
  have h4 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h5 : p false 0 1 := Classical.byContradiction (fun t => c12945 h t _x19 _x37 _x7 _x29 _x27)
  have h6 : ¬ p false 0 5 := fun t => c504 h t h5 h1 h4 h2 h3
  have h7 : p true 0 5 := Classical.byContradiction (fun t => c5 h h6 t)
  have h8 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h9 : ¬ p false 0 2 := fun t => c12823 h t _x37 _x7 _x29 _x27
  have h10 : p true 0 2 := Classical.byContradiction (fun t => c2 h h9 t)
  have h11 : ¬ p true 4 6 := fun t => c439 h h7 h10 h8 _x32 t h0
  have h12 : ¬ p true 5 6 := fun t => c441 h _x25 h10 h8 _x32 t h0
  have h13 : ¬ p false 2 3 := fun t => c12924 h t _x19 _x37 _x7 _x29 _x27
  have h14 : p true 2 3 := Classical.byContradiction (fun t => c12 h h13 t)
  have h15 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h16 : ¬ p true 1 5 := fun t => c12947 h t _x36 _x32 _x25 _x13 _x19 _x37 _x7 _x29 _x27
  have h17 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h16)
  have h18 : p true 1 4 := Classical.byContradiction (fun t => c1394 h _x22 _x29 t h16 _x27 _x36 h11 h12)
  have h19 : ¬ p false 3 5 := fun t => c526 h h15 h5 h17 t h4 h2
  have h20 : ¬ p true 3 5 := fun t => c131 h h7 _x25 h18 h8 h14 t
  exact c17 h h19 h20
theorem c12949 (_x32 : p true 1 6) (_x25 : p true 0 4) (_x15 : p false 2 6) (_x19 : ¬ p false 4 5) (_x37 : ¬ p true 3 4) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c12945 h t _x19 _x37 _x7 _x29 _x27)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h4 : ¬ p false 2 4 := fun t => c158 h h3 h0 h2 h1 t _x15
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c13 h h4 t)
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 _x27)
  have h7 : p false 5 6 := Classical.byContradiction (fun t => c12872 h t _x19 _x37 _x7 _x29 _x27)
  have h8 : ¬ p false 0 5 := fun t => c504 h t h0 h2 h1 h6 h7
  have h9 : p true 0 5 := Classical.byContradiction (fun t => c5 h h8 t)
  have h10 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h11 : ¬ p false 0 2 := fun t => c12823 h t _x37 _x7 _x29 _x27
  have h12 : p true 0 2 := Classical.byContradiction (fun t => c2 h h11 t)
  have h13 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h14 : ¬ p true 5 6 := fun t => c441 h _x25 h12 h13 _x32 t h10
  have h15 : ¬ p true 4 6 := fun t => c439 h h9 h12 h13 _x32 t h10
  have h16 : ¬ p true 0 1 := fun t => c12946 h t _x32 _x25 _x15 _x19 _x37 _x7 _x29 _x27
  have h17 : p true 2 6 := Classical.byContradiction (fun t => c12948 h t h16 _x32 _x25 h4 _x19 _x37 _x7 _x29 _x27)
  have h18 : ¬ p true 1 5 := fun t => c481 h h9 _x25 h5 h17 _x32 t
  have h19 : ¬ p true 1 4 := fun t => c459 h h9 h12 h17 _x32 t h10
  have h20 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h18)
  have h21 : p true 3 6 := Classical.byContradiction (fun t => c1393 h h16 _x29 h19 h18 _x27 t h15 h14)
  have h22 : ¬ p false 3 5 := fun t => c526 h h3 h0 h20 t h1 h6
  have h23 : ¬ p true 3 5 := fun t => c713 h h9 _x25 h5 h17 h21 t
  exact c17 h h22 h23
theorem c12950 (_x22 : p true 0 1) (_x36 : ¬ p true 2 6) (_x32 : ¬ p true 1 6) (_x25 : p true 0 4) (_x34 : p true 2 4) (_x19 : ¬ p false 4 5) (_x37 : ¬ p true 3 4) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c12945 h t _x19 _x37 _x7 _x29 _x27)
  have h1 : ¬ p false 2 3 := fun t => c12924 h t _x19 _x37 _x7 _x29 _x27
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c12 h h1 t)
  have h3 : p false 5 6 := Classical.byContradiction (fun t => c12872 h t _x19 _x37 _x7 _x29 _x27)
  have h4 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h5 : ¬ p false 0 2 := fun t => c12823 h t _x37 _x7 _x29 _x27
  have h6 : p true 0 2 := Classical.byContradiction (fun t => c2 h h5 t)
  have h7 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h8 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 _x27)
  have h9 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h10 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h11 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h12 : ¬ p true 3 5 := fun t => c25 h _x25 _x22 h9 h2 t h4
  have h13 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h12)
  have h14 : ¬ p false 1 5 := fun t => c526 h h11 h0 t h13 h7 h8
  have h15 : ¬ p false 1 4 := fun t => c514 h h11 h0 t h7 h13 h3
  have h16 : p true 1 5 := Classical.byContradiction (fun t => c10 h h14 t)
  have h17 : p true 1 4 := Classical.byContradiction (fun t => c9 h h15 t)
  have h18 : ¬ p true 0 3 := fun t => c117 h _x25 t h2 h9 h16 h4
  have h19 : p true 5 6 := Classical.byContradiction (fun t => c12900 h h16 _x34 _x25 t _x32 _x22 h4 h6 _x37 h9 _x29 _x27)
  have h20 : ¬ p true 4 6 := fun t => c12853 h t _x25 h17 h19 h6 h7 h8 h9 h10 h11
  exact c1751 h h18 _x29 _x37 h12 _x27 _x32 _x36 h20
theorem c12951 (_x31 : p true 1 5) (_x36 : ¬ p true 2 6) (_x32 : ¬ p true 1 6) (_x25 : p true 0 4) (_x13 : ¬ p false 2 4) (_x19 : ¬ p false 4 5) (_x37 : ¬ p true 3 4) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 _x27)
  have h2 : p false 5 6 := Classical.byContradiction (fun t => c12872 h t _x19 _x37 _x7 _x29 _x27)
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h4 : p false 0 1 := Classical.byContradiction (fun t => c12945 h t _x19 _x37 _x7 _x29 _x27)
  have h5 : ¬ p false 0 5 := fun t => c504 h t h4 h0 h3 h1 h2
  have h6 : p true 0 5 := Classical.byContradiction (fun t => c5 h h5 t)
  have h7 : ¬ p false 2 3 := fun t => c12924 h t _x19 _x37 _x7 _x29 _x27
  have h8 : p true 2 3 := Classical.byContradiction (fun t => c12 h h7 t)
  have h9 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h10 : ¬ p false 0 2 := fun t => c12823 h t _x37 _x7 _x29 _x27
  have h11 : p true 0 2 := Classical.byContradiction (fun t => c2 h h10 t)
  have h12 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h13 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h14 : ¬ p true 0 3 := fun t => c117 h _x25 t h8 h12 _x31 h9
  have h15 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h14)
  have h16 : ¬ p false 1 5 := fun t => c536 h h15 h4 t h2 h1 h3
  have h17 : p false 3 5 := Classical.byContradiction (fun t => c1536 h h10 _x7 h7 _x13 h5 h16 t _x19)
  have h18 : ¬ p false 1 4 := fun t => c514 h h13 h4 t h3 h17 h2
  have h19 : p true 1 4 := Classical.byContradiction (fun t => c9 h h18 t)
  have h20 : ¬ p true 3 5 := fun t => c89 h _x25 h11 h8 t _x31 h19
  have h21 : p true 5 6 := Classical.byContradiction (fun t => c12919 h _x36 _x25 h19 t _x32 h6 h4 h9 _x37 _x7 _x29 _x27)
  have h22 : p true 4 6 := Classical.byContradiction (fun t => c1751 h h14 _x29 _x37 h20 _x27 _x32 _x36 t)
  exact c437 h _x25 h11 h12 _x31 h21 h22
theorem c12952 (_x42 : p true 5 6) (_x30 : ¬ p true 1 4) (_x35 : p true 2 5) (_x31 : ¬ p true 1 5) (_x22 : ¬ p true 0 1) (_x36 : ¬ p true 2 6) (_x32 : ¬ p true 1 6) (_x25 : p true 0 4) (_x34 : p true 2 4) (_x26 : p true 0 5) (_x33 : p true 2 3) (_x40 : p true 4 5) (_x23 : p true 0 2) (_x37 : ¬ p true 3 4) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : ¬ p true 3 6 := fun t => c633 h _x25 _x23 _x33 t _x42 _x40
  have h1 : ¬ p true 4 6 := fun t => c12637 h _x42 _x32 _x26 _x34 _x35 _x37 _x33 _x25 _x23 t _x28
  exact c1396 h _x22 _x29 _x30 _x31 _x27 _x36 h0 h1
theorem c12953 (_x30 : ¬ p true 1 4) (_x35 : p true 2 5) (_x27 : ¬ p true 0 6) (_x31 : ¬ p true 1 5) (_x22 : ¬ p true 0 1) (_x36 : ¬ p true 2 6) (_x32 : ¬ p true 1 6) (_x25 : p true 0 4) (_x34 : p true 2 4) (_x26 : p true 0 5) (_x33 : p true 2 3) (_x40 : p true 4 5) (_x23 : p true 0 2) (_x37 : ¬ p true 3 4) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) : False := by
  have h0 : ¬ p true 5 6 := fun t => c12952 h t _x30 _x35 _x31 _x22 _x36 _x32 _x25 _x34 _x26 _x33 _x40 _x23 _x37 _x28 _x29 _x27
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c1394 h _x22 _x29 _x30 _x31 _x27 _x36 t h0)
  have h2 : p true 3 6 := Classical.byContradiction (fun t => c1395 h _x22 _x29 _x30 _x31 _x27 _x36 t h0)
  exact c631 h _x26 _x23 _x33 h2 h1 _x40
theorem c12954 (_x36 : ¬ p true 2 6) (_x25 : p true 0 4) (_x15 : p false 2 6) (_x19 : ¬ p false 4 5) (_x37 : ¬ p true 3 4) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : ¬ p true 1 6 := fun t => c12949 h t _x25 _x15 _x19 _x37 _x7 _x29 _x27
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c12945 h t _x19 _x37 _x7 _x29 _x27)
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h5 : ¬ p false 2 4 := fun t => c158 h h4 h1 h3 h2 t _x15
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c13 h h5 t)
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 _x27)
  have h8 : p false 5 6 := Classical.byContradiction (fun t => c12872 h t _x19 _x37 _x7 _x29 _x27)
  have h9 : ¬ p false 0 5 := fun t => c504 h t h1 h3 h2 h7 h8
  have h10 : p true 0 5 := Classical.byContradiction (fun t => c5 h h9 t)
  have h11 : ¬ p false 2 3 := fun t => c12924 h t _x19 _x37 _x7 _x29 _x27
  have h12 : p true 2 3 := Classical.byContradiction (fun t => c12 h h11 t)
  have h13 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h14 : ¬ p false 0 2 := fun t => c12823 h t _x37 _x7 _x29 _x27
  have h15 : p true 0 2 := Classical.byContradiction (fun t => c2 h h14 t)
  have h16 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h17 : ¬ p true 0 1 := fun t => c12950 h t _x36 h0 _x25 h6 _x19 _x37 _x7 _x29 _x27
  have h18 : ¬ p true 1 5 := fun t => c12951 h t _x36 h0 _x25 h5 _x19 _x37 _x7 _x29 _x27
  have h19 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h18)
  have h20 : ¬ p false 3 5 := fun t => c526 h h4 h1 h19 t h2 h7
  have h21 : ¬ p false 2 5 := fun t => c808 h h19 h3 h2 h7 _x15 t
  have h22 : p true 3 5 := Classical.byContradiction (fun t => c17 h h20 t)
  have h23 : p true 2 5 := Classical.byContradiction (fun t => c14 h h21 t)
  have h24 : ¬ p true 1 4 := fun t => c131 h h10 _x25 t h16 h12 h22
  exact c12953 h h24 h23 _x27 h18 h17 _x36 h0 _x25 h6 h10 h12 h13 h15 _x37 h16 _x29
theorem c12955 (_x25 : p true 0 4) (_x15 : p false 2 6) (_x19 : ¬ p false 4 5) (_x37 : ¬ p true 3 4) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c12945 h t _x19 _x37 _x7 _x29 _x27)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h4 : ¬ p false 2 4 := fun t => c158 h h3 h0 h2 h1 t _x15
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c13 h h4 t)
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 _x27)
  have h7 : p false 5 6 := Classical.byContradiction (fun t => c12872 h t _x19 _x37 _x7 _x29 _x27)
  have h8 : ¬ p false 0 5 := fun t => c504 h t h0 h2 h1 h6 h7
  have h9 : p true 0 5 := Classical.byContradiction (fun t => c5 h h8 t)
  have h10 : ¬ p false 2 3 := fun t => c12924 h t _x19 _x37 _x7 _x29 _x27
  have h11 : p true 2 3 := Classical.byContradiction (fun t => c12 h h10 t)
  have h12 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h13 : ¬ p false 0 2 := fun t => c12823 h t _x37 _x7 _x29 _x27
  have h14 : p true 0 2 := Classical.byContradiction (fun t => c2 h h13 t)
  have h15 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h16 : ¬ p true 1 6 := fun t => c12949 h t _x25 _x15 _x19 _x37 _x7 _x29 _x27
  have h17 : p true 2 6 := Classical.byContradiction (fun t => c12954 h t _x25 _x15 _x19 _x37 _x7 _x29 _x27)
  have h18 : ¬ p true 1 4 := fun t => c12778 h t h16 h17 h0 _x25 h7 h12 h11 _x37 _x7 _x29 _x27
  have h19 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h18)
  have h20 : ¬ p false 3 5 := fun t => c514 h h3 h0 h19 h1 t h7
  have h21 : p true 3 5 := Classical.byContradiction (fun t => c17 h h20 t)
  have h22 : p false 1 5 := Classical.byContradiction (fun t => c1536 h h13 _x7 h10 h4 h8 t h20 _x19)
  have h23 : ¬ p true 3 6 := fun t => c661 h _x25 h14 h17 t h21 h12
  have h24 : ¬ p true 0 1 := fun t => c25 h _x25 t h15 h11 h21 h12
  have h25 : ¬ p true 4 6 := fun t => c727 h h9 _x25 t h17 h11 h21
  have h26 : ¬ p false 0 3 := fun t => c536 h t h0 h22 h7 h6 h1
  have h27 : p true 0 3 := Classical.byContradiction (fun t => c3 h h26 t)
  have h28 : ¬ p true 5 6 := fun t => c681 h _x25 h27 h11 h17 t h12
  have h29 : ¬ p true 1 5 := fun t => c127 h _x25 h27 h21 t h15 h5
  exact c1393 h h24 _x29 h18 h29 _x27 h23 h25 h28
theorem c12956 (_x15 : p false 2 6) (_x19 : ¬ p false 4 5) (_x37 : ¬ p true 3 4) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 _x27)
  have h2 : p false 5 6 := Classical.byContradiction (fun t => c12872 h t _x19 _x37 _x7 _x29 _x27)
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h4 : p false 0 1 := Classical.byContradiction (fun t => c12945 h t _x19 _x37 _x7 _x29 _x27)
  have h5 : ¬ p false 0 5 := fun t => c504 h t h4 h0 h3 h1 h2
  have h6 : ¬ p false 2 3 := fun t => c12924 h t _x19 _x37 _x7 _x29 _x27
  have h7 : ¬ p false 0 2 := fun t => c12823 h t _x37 _x7 _x29 _x27
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h9 : ¬ p false 2 4 := fun t => c158 h h8 h4 h0 h3 t _x15
  have h10 : ¬ p true 0 4 := fun t => c12955 h t _x15 _x19 _x37 _x7 _x29 _x27
  have h11 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h10)
  have h12 : ¬ p false 1 5 := fun t => c594 h h8 h11 h3 h0 t h2
  have h13 : ¬ p false 3 5 := fun t => c508 h h11 h4 h0 t h2 h1
  exact c1536 h h7 _x7 h6 h9 h5 h12 h13 _x19
theorem c12957 (_x32 : p true 1 6) (_x25 : p true 0 4) (_x19 : ¬ p false 4 5) (_x37 : ¬ p true 3 4) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : ¬ p false 2 6 := fun t => c12956 h t _x19 _x37 _x7 _x29 _x27
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c15 h h0 t)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 _x27)
  have h4 : p false 5 6 := Classical.byContradiction (fun t => c12872 h t _x19 _x37 _x7 _x29 _x27)
  have h5 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h6 : p false 0 1 := Classical.byContradiction (fun t => c12945 h t _x19 _x37 _x7 _x29 _x27)
  have h7 : ¬ p false 0 5 := fun t => c504 h t h6 h2 h5 h3 h4
  have h8 : p true 0 5 := Classical.byContradiction (fun t => c5 h h7 t)
  have h9 : ¬ p false 2 3 := fun t => c12924 h t _x19 _x37 _x7 _x29 _x27
  have h10 : p true 2 3 := Classical.byContradiction (fun t => c12 h h9 t)
  have h11 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h12 : ¬ p false 0 2 := fun t => c12823 h t _x37 _x7 _x29 _x27
  have h13 : p true 0 2 := Classical.byContradiction (fun t => c2 h h12 t)
  have h14 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h15 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h16 : ¬ p true 5 6 := fun t => c441 h _x25 h13 h14 _x32 t h11
  have h17 : ¬ p true 4 6 := fun t => c439 h h8 h13 h14 _x32 t h11
  have h18 : ¬ p true 1 5 := fun t => c461 h _x25 h13 h1 _x32 t h11
  have h19 : ¬ p true 1 4 := fun t => c459 h h8 h13 h1 _x32 t h11
  have h20 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h18)
  have h21 : ¬ p false 3 5 := fun t => c526 h h15 h6 h20 t h5 h3
  have h22 : p true 3 5 := Classical.byContradiction (fun t => c17 h h21 t)
  have h23 : ¬ p true 3 6 := fun t => c661 h _x25 h13 h1 t h22 h11
  have h24 : ¬ p true 0 1 := fun t => c25 h _x25 t h14 h10 h22 h11
  exact c1393 h h24 _x29 h19 h18 _x27 h23 h17 h16
theorem c12958 (_x25 : p true 0 4) (_x19 : ¬ p false 4 5) (_x37 : ¬ p true 3 4) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : ¬ p false 2 6 := fun t => c12956 h t _x19 _x37 _x7 _x29 _x27
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c15 h h0 t)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 _x27)
  have h4 : p false 5 6 := Classical.byContradiction (fun t => c12872 h t _x19 _x37 _x7 _x29 _x27)
  have h5 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h6 : p false 0 1 := Classical.byContradiction (fun t => c12945 h t _x19 _x37 _x7 _x29 _x27)
  have h7 : ¬ p false 0 5 := fun t => c504 h t h6 h2 h5 h3 h4
  have h8 : p true 0 5 := Classical.byContradiction (fun t => c5 h h7 t)
  have h9 : ¬ p false 2 3 := fun t => c12924 h t _x19 _x37 _x7 _x29 _x27
  have h10 : p true 2 3 := Classical.byContradiction (fun t => c12 h h9 t)
  have h11 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h12 : ¬ p false 0 2 := fun t => c12823 h t _x37 _x7 _x29 _x27
  have h13 : p true 0 2 := Classical.byContradiction (fun t => c2 h h12 t)
  have h14 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h15 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h16 : ¬ p true 1 6 := fun t => c12957 h t _x25 _x19 _x37 _x7 _x29 _x27
  have h17 : ¬ p true 1 4 := fun t => c12778 h t h16 h1 h6 _x25 h4 h11 h10 _x37 _x7 _x29 _x27
  have h18 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h17)
  have h19 : ¬ p false 3 5 := fun t => c514 h h15 h6 h18 h5 t h4
  have h20 : p true 3 5 := Classical.byContradiction (fun t => c17 h h19 t)
  have h21 : p false 1 5 := Classical.byContradiction (fun t => c1531 h h12 _x7 h9 h0 h7 t h19 _x19)
  have h22 : ¬ p true 3 6 := fun t => c661 h _x25 h13 h1 t h20 h11
  have h23 : ¬ p true 0 1 := fun t => c25 h _x25 t h14 h10 h20 h11
  have h24 : ¬ p true 4 6 := fun t => c727 h h8 _x25 t h1 h10 h20
  have h25 : ¬ p false 0 3 := fun t => c536 h t h6 h21 h4 h3 h5
  have h26 : p true 0 3 := Classical.byContradiction (fun t => c3 h h25 t)
  have h27 : ¬ p true 5 6 := fun t => c681 h _x25 h26 h10 h1 t h11
  have h28 : ¬ p true 1 5 := fun t => c117 h _x25 h26 h10 h14 t h11
  exact c1393 h h23 _x29 h17 h28 _x27 h22 h24 h27
theorem c12959 (_x19 : ¬ p false 4 5) (_x37 : ¬ p true 3 4) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : ¬ p false 0 2 := fun t => c12823 h t _x37 _x7 _x29 _x27
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 _x27)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h5 : p false 5 6 := Classical.byContradiction (fun t => c12872 h t _x19 _x37 _x7 _x29 _x27)
  have h6 : ¬ p false 2 3 := fun t => c12924 h t _x19 _x37 _x7 _x29 _x27
  have h7 : p false 0 1 := Classical.byContradiction (fun t => c12945 h t _x19 _x37 _x7 _x29 _x27)
  have h8 : ¬ p false 0 5 := fun t => c504 h t h7 h3 h1 h2 h5
  have h9 : ¬ p false 2 6 := fun t => c12956 h t _x19 _x37 _x7 _x29 _x27
  have h10 : ¬ p true 0 4 := fun t => c12958 h t _x19 _x37 _x7 _x29 _x27
  have h11 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h10)
  have h12 : ¬ p false 1 5 := fun t => c594 h h4 h11 h1 h3 t h5
  have h13 : ¬ p false 3 5 := fun t => c508 h h11 h7 h3 t h5 h2
  exact c1531 h h0 _x7 h6 h9 h8 h12 h13 _x19
theorem c12960 (_x41 : ¬ p true 4 6) (_x30 : p true 1 4) (_x36 : ¬ p true 2 6) (_x42 : ¬ p true 5 6) (_x40 : p true 4 5) (_x31 : p true 1 5) (_x25 : p true 0 4) (_x22 : p true 0 1) (_x23 : p true 0 2) (_x37 : ¬ p true 3 4) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 2 3 := Classical.byContradiction (fun t => c12873 h t _x41 _x36 _x42 _x30 _x40 _x23 _x37 _x28 _x29 _x27)
  exact c12876 h _x25 h0 _x36 _x41 _x31 _x42 _x22 _x40 _x37 _x28 _x29 _x27
theorem c12961 (_x41 : p true 4 6) (_x40 : p true 4 5) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x25 : p true 0 4) (_x22 : p true 0 1) (_x19 : p false 4 5) (_x23 : p true 0 2) (_x16 : p false 3 4) (_x20 : p false 4 6) (_x28 : p true 1 2) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p true 2 5 := fun t => c425 h _x23 _x22 _x32 _x41 _x40 t
  have h1 : ¬ p true 0 5 := fun t => c439 h t _x23 _x28 _x32 _x41 _x40
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h0)
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h4 : ¬ p false 0 3 := fun t => c688 h h3 t _x16 _x20 _x15 h2
  have h5 : ¬ p false 2 3 := fun t => c740 h _x6 h3 _x19 _x16 t _x15
  have h6 : p true 0 3 := Classical.byContradiction (fun t => c3 h h4 t)
  have h7 : p true 2 3 := Classical.byContradiction (fun t => c12 h h5 t)
  exact c237 h _x25 h6 h7 _x28 _x32 _x41
theorem c12962 (_x40 : p true 4 5) (_x31 : p true 1 5) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x25 : p true 0 4) (_x22 : p true 0 1) (_x37 : ¬ p true 3 4) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c12959 h t _x37 _x7 _x29 _x27)
  have h1 : ¬ p false 0 2 := fun t => c12823 h t _x37 _x7 _x29 _x27
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h h1 t)
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 _x27)
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h8 : ¬ p true 5 6 := fun t => c441 h _x25 h2 h5 _x32 t _x40
  have h9 : ¬ p true 2 6 := fun t => c461 h _x25 h2 t _x32 _x31 _x40
  have h10 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h8)
  have h11 : ¬ p true 4 6 := fun t => c12961 h t _x40 _x32 _x15 _x25 _x22 h0 h2 h3 h4 h5 h7
  have h12 : ¬ p true 2 3 := fun t => c12876 h _x25 t h9 h11 _x31 h8 _x22 _x40 _x37 h5 _x29 _x27
  have h13 : ¬ p true 1 4 := fun t => c12960 h h11 t h9 h8 _x40 _x31 _x25 _x22 h2 _x37 h5 _x29 _x27
  have h14 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h12)
  have h15 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h13)
  exact c800 h h15 h6 h14 _x15 h10 h0
theorem c12963 (_x42 : p true 5 6) (_x12 : p false 2 3) (_x30 : p true 1 4) (_x10 : ¬ p false 1 5) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x25 : p true 0 4) (_x19 : p false 4 5) (_x2 : ¬ p false 0 2) (_x16 : p false 3 4) (_x20 : p false 4 6) (_x7 : ¬ p false 1 2) (_x8 : p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p false 0 5 := fun t => c740 h _x6 t _x19 _x16 _x12 _x15
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h2 : ¬ p true 2 5 := fun t => c457 h _x25 h1 t _x42 _x32 _x30
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h2)
  have h4 : ¬ p false 1 6 := fun t => c806 h t _x8 _x16 _x19 h3 _x15
  have h5 : ¬ p false 0 3 := fun t => c674 h _x6 t _x12 h3 _x19 _x20
  have h6 : p true 0 3 := Classical.byContradiction (fun t => c3 h h5 t)
  have h7 : ¬ p true 3 5 := fun t => c577 h _x25 h6 t _x42 _x32 _x30
  have h8 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h7)
  have h9 : ¬ p false 0 4 := fun t => c724 h _x6 t _x19 h8 _x12 _x15
  have h10 : ¬ p false 1 4 := fun t => c812 h t _x8 h8 h3 _x15 _x20
  exact c883 h _x2 h5 h9 h0 _x7 h10 _x10 h4
theorem c12964 (_x14 : p false 2 5) (_x4 : ¬ p false 0 4) (_x9 : ¬ p false 1 4) (_x12 : p false 2 3) (_x10 : ¬ p false 1 5) (_x15 : p false 2 6) (_x19 : p false 4 5) (_x2 : ¬ p false 0 2) (_x16 : p false 3 4) (_x20 : p false 4 6) (_x7 : ¬ p false 1 2) (_x8 : p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p false 0 5 := fun t => c740 h _x6 t _x19 _x16 _x12 _x15
  have h1 : ¬ p false 1 6 := fun t => c806 h t _x8 _x16 _x19 _x14 _x15
  have h2 : ¬ p false 0 3 := fun t => c674 h _x6 t _x12 _x14 _x19 _x20
  exact c883 h _x2 h2 _x4 h0 _x7 _x9 _x10 h1
theorem c12965 (_x35 : p true 2 5) (_x42 : ¬ p true 5 6) (_x26 : p true 0 5) (_x33 : ¬ p true 2 3) (_x30 : p true 1 4) (_x36 : ¬ p true 2 6) (_x32 : p true 1 6) (_x25 : p true 0 4) (_x37 : ¬ p true 3 4) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : ¬ p true 4 6 := fun t => c487 h _x26 _x25 t _x32 _x28 _x35
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c1738 h _x29 _x33 _x37 t _x27 _x36 h0 _x42)
  have h2 : p true 0 3 := Classical.byContradiction (fun t => c1758 h t _x29 _x33 _x37 _x27 _x36 h0 _x42)
  exact c129 h _x25 h2 h1 _x35 _x28 _x30
theorem c12966 (_x33 : ¬ p true 2 3) (_x30 : p true 1 4) (_x36 : ¬ p true 2 6) (_x10 : ¬ p false 1 5) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x25 : p true 0 4) (_x37 : ¬ p true 3 4) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c12959 h t _x37 _x7 _x29 _x27)
  have h1 : ¬ p false 0 2 := fun t => c12823 h t _x37 _x7 _x29 _x27
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 _x27)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h7 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h8 : ¬ p false 0 5 := fun t => c740 h h6 t h0 h2 h7 _x15
  have h9 : p true 0 5 := Classical.byContradiction (fun t => c5 h h8 t)
  have h10 : ¬ p true 5 6 := fun t => c12963 h t h7 _x30 _x10 _x32 _x15 _x25 h0 h1 h2 h3 _x7 h5 h6
  have h11 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h10)
  have h12 : ¬ p false 1 4 := fun t => c800 h t h5 h7 _x15 h11 h0
  have h13 : ¬ p true 2 5 := fun t => c12965 h t h10 h9 _x33 _x30 _x36 _x32 _x25 _x37 h4 _x29 _x27
  have h14 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h13)
  have h15 : ¬ p false 0 4 := fun t => c714 h h6 t h2 h7 h14 h11
  exact c12964 h h14 h15 h12 h7 _x10 _x15 h0 h1 h2 h3 _x7 h5 h6
theorem c12967 (_x12 : p false 2 3) (_x30 : p true 1 4) (_x36 : ¬ p true 2 6) (_x10 : ¬ p false 1 5) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x25 : p true 0 4) (_x37 : ¬ p true 3 4) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h1 : ¬ p false 0 2 := fun t => c12823 h t _x37 _x7 _x29 _x27
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h h1 t)
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c12966 h t _x30 _x36 _x10 _x32 _x15 _x25 _x37 _x7 _x29 _x27)
  have h4 : ¬ p true 3 5 := fun t => c89 h _x25 h2 h3 t h0 _x30
  have h5 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h4)
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c12959 h t _x37 _x7 _x29 _x27)
  have h7 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h8 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 _x27)
  have h9 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h10 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h11 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h12 : ¬ p false 0 5 := fun t => c740 h h11 t h6 h7 _x12 _x15
  have h13 : ¬ p true 5 6 := fun t => c12963 h t _x12 _x30 _x10 _x32 _x15 _x25 h6 h1 h7 h8 _x7 h10 h11
  have h14 : ¬ p false 0 4 := fun t => c724 h h11 t h6 h5 _x12 _x15
  have h15 : p true 0 5 := Classical.byContradiction (fun t => c5 h h12 t)
  have h16 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h13)
  have h17 : ¬ p false 1 4 := fun t => c800 h t h10 _x12 _x15 h16 h6
  have h18 : ¬ p false 2 5 := fun t => c12964 h t h14 h17 _x12 _x10 _x15 h6 h1 h7 h8 _x7 h10 h11
  have h19 : p true 2 5 := Classical.byContradiction (fun t => c14 h h18 t)
  have h20 : ¬ p true 4 6 := fun t => c487 h h15 _x25 t _x32 h9 h19
  have h21 : ¬ p true 0 3 := fun t => c121 h _x25 t h3 h19 h0 _x30
  exact c1748 h h21 _x29 _x37 h4 _x27 _x36 h20 h13
theorem c12968 (_x42 : p true 5 6) (_x38 : ¬ p true 3 5) (_x33 : p true 2 3) (_x30 : p true 1 4) (_x36 : ¬ p true 2 6) (_x40 : ¬ p true 4 5) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x25 : p true 0 4) (_x22 : p true 0 1) (_x19 : p false 4 5) (_x23 : p true 0 2) (_x16 : p false 3 4) (_x20 : p false 4 6) (_x28 : p true 1 2) (_x8 : p false 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : ¬ p true 3 6 := fun t => c209 h _x25 _x23 _x33 t _x32 _x30
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h2 : ¬ p true 4 6 := fun t => c12843 h t _x25 _x15 _x22 _x42 _x23 _x16 _x20 _x28 _x8
  have h3 : ¬ p true 2 5 := fun t => c457 h _x25 _x23 t _x42 _x32 _x30
  have h4 : p true 0 5 := Classical.byContradiction (fun t => c1893 h t h3 _x38 _x40 _x27 _x36 h0 h2)
  have h5 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h3)
  have h6 : ¬ p true 0 3 := fun t => c357 h h4 t _x33 _x28 _x32 _x42
  have h7 : ¬ p false 0 3 := fun t => c686 h h1 t _x16 _x19 h5 _x15
  exact c3 h h7 h6
theorem c12969 (_x41 : p true 4 6) (_x5 : ¬ p false 0 5) (_x12 : ¬ p false 2 3) (_x17 : p false 3 5) (_x33 : p true 2 3) (_x31 : p true 1 5) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x25 : p true 0 4) (_x1 : ¬ p false 0 1) (_x37 : ¬ p true 3 4) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c12959 h t _x37 _x7 _x29 _x27)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h4 : p false 2 5 := Classical.byContradiction (fun t => c12105 h t _x5 _x12 _x17 _x31 _x1 _x41 _x7 _x29 _x27)
  have h5 : ¬ p true 0 3 := fun t => c237 h _x25 t _x33 h2 _x32 _x41
  have h6 : ¬ p false 0 3 := fun t => c686 h h3 t h1 h0 h4 _x15
  exact c3 h h6 h5
theorem c12970 (_x5 : ¬ p false 0 5) (_x30 : p true 1 4) (_x36 : ¬ p true 2 6) (_x10 : ¬ p false 1 5) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x25 : p true 0 4) (_x1 : ¬ p false 0 1) (_x37 : ¬ p true 3 4) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 _x27)
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h4 : ¬ p false 0 2 := fun t => c12823 h t _x37 _x7 _x29 _x27
  have h5 : p true 0 2 := Classical.byContradiction (fun t => c2 h h4 t)
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c12959 h t _x37 _x7 _x29 _x27)
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h8 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h9 : ¬ p true 4 5 := fun t => c12962 h t h8 _x32 _x15 _x25 h7 _x37 _x7 _x29 _x27
  have h10 : p true 2 3 := Classical.byContradiction (fun t => c12966 h t _x30 _x36 _x10 _x32 _x15 _x25 _x37 _x7 _x29 _x27)
  have h11 : ¬ p true 3 5 := fun t => c89 h _x25 h5 h10 t h8 _x30
  have h12 : ¬ p true 5 6 := fun t => c12968 h t h11 h10 _x30 _x36 h9 _x32 _x15 _x25 h7 h6 h5 h3 h2 h1 h0 _x27
  have h13 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h12)
  have h14 : ¬ p false 2 3 := fun t => c12967 h t _x30 _x36 _x10 _x32 _x15 _x25 _x37 _x7 _x29 _x27
  have h15 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h11)
  have h16 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h17 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h18 : ¬ p true 4 6 := fun t => c12969 h t _x5 h14 h15 h10 h8 _x32 _x15 _x25 _x1 _x37 _x7 _x29 _x27
  have h19 : p true 0 3 := Classical.byContradiction (fun t => c1748 h t _x29 _x37 h11 _x27 _x36 h18 h12)
  have h20 : ¬ p true 2 4 := fun t => c119 h h17 h19 h10 t _x30 h8
  have h21 : ¬ p true 2 5 := fun t => c121 h _x25 h19 h10 t h8 _x30
  have h22 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h20)
  have h23 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h21)
  have h24 : ¬ p false 0 3 := fun t => c694 h h16 t h15 h6 h22 _x15
  have h25 : ¬ p false 1 6 := fun t => c814 h t h0 h15 h6 h22 _x15
  have h26 : ¬ p false 1 4 := fun t => c816 h t h0 h15 h13 _x15 h22
  have h27 : ¬ p false 0 4 := fun t => c718 h h16 t h3 h15 h23 _x15
  exact c883 h h4 h24 h27 _x5 _x7 h26 _x10 h25
theorem c12971 (_x30 : p true 1 4) (_x36 : ¬ p true 2 6) (_x10 : ¬ p false 1 5) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x25 : p true 0 4) (_x1 : ¬ p false 0 1) (_x37 : ¬ p true 3 4) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h2 : ¬ p true 4 5 := fun t => c12962 h t h1 _x32 _x15 _x25 h0 _x37 _x7 _x29 _x27
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c12959 h t _x37 _x7 _x29 _x27)
  have h4 : ¬ p false 0 2 := fun t => c12823 h t _x37 _x7 _x29 _x27
  have h5 : p true 0 2 := Classical.byContradiction (fun t => c2 h h4 t)
  have h6 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 _x27)
  have h8 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h9 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h10 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h11 : p true 2 3 := Classical.byContradiction (fun t => c12966 h t _x30 _x36 _x10 _x32 _x15 _x25 _x37 _x7 _x29 _x27)
  have h12 : ¬ p true 3 5 := fun t => c89 h _x25 h5 h11 t h1 _x30
  have h13 : ¬ p true 3 6 := fun t => c209 h _x25 h5 h11 t _x32 _x30
  have h14 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h12)
  have h15 : p false 0 5 := Classical.byContradiction (fun t => c12970 h t _x30 _x36 _x10 _x32 _x15 _x25 _x1 _x37 _x7 _x29 _x27)
  have h16 : ¬ p false 1 6 := fun t => c620 h h10 h15 h3 h6 h9 t
  have h17 : ¬ p false 2 4 := fun t => c736 h h10 h15 h14 h6 t _x15
  have h18 : ¬ p false 1 4 := fun t => c614 h h10 h15 h14 h9 t h7
  have h19 : p true 2 4 := Classical.byContradiction (fun t => c13 h h17 t)
  have h20 : p false 2 5 := Classical.byContradiction (fun t => c11479 h h16 _x10 _x1 h6 t h18 h4 h3 h17 h10 h15)
  have h21 : ¬ p false 0 3 := fun t => c686 h h10 t h6 h3 h20 _x15
  have h22 : p true 0 3 := Classical.byContradiction (fun t => c3 h h21 t)
  have h23 : ¬ p true 4 6 := fun t => c237 h _x25 h22 h11 h8 _x32 t
  have h24 : ¬ p true 0 5 := fun t => c119 h t h22 h11 h19 _x30 h1
  have h25 : ¬ p true 2 5 := fun t => c121 h _x25 h22 h11 t h1 _x30
  exact c1893 h h24 h25 h12 h2 _x27 _x36 h13 h23
theorem c12972 (_x33 : ¬ p true 2 3) (_x30 : ¬ p true 1 4) (_x40 : ¬ p true 4 5) (_x31 : p true 1 5) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x25 : p true 0 4) (_x22 : p true 0 1) (_x19 : p false 4 5) (_x23 : p true 0 2) (_x16 : p false 3 4) (_x20 : p false 4 6) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h3 : ¬ p false 0 5 := fun t => c740 h _x6 t _x19 _x16 h2 _x15
  have h4 : ¬ p false 5 6 := fun t => c800 h h0 h1 h2 _x15 t _x19
  have h5 : p true 0 5 := Classical.byContradiction (fun t => c5 h h3 t)
  have h6 : p true 5 6 := Classical.byContradiction (fun t => c21 h h4 t)
  have h7 : ¬ p true 2 4 := fun t => c477 h h5 _x25 t _x28 _x32 h6
  have h8 : ¬ p true 4 6 := fun t => c12843 h t _x25 _x15 _x22 h6 _x23 _x16 _x20 _x28 h1
  have h9 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h7)
  have h10 : ¬ p false 0 3 := fun t => c230 h _x6 t h1 h0 h9 _x15
  have h11 : p true 0 3 := Classical.byContradiction (fun t => c3 h h10 t)
  have h12 : ¬ p true 3 5 := fun t => c321 h h11 _x23 _x28 _x32 h6 t
  have h13 : ¬ p true 3 6 := fun t => c317 h h11 _x23 _x28 _x31 h6 t
  exact c1637 h _x29 _x33 h12 h13 _x30 h7 _x40 h8
theorem c12973 (_x12 : p false 2 3) (_x30 : ¬ p true 1 4) (_x40 : ¬ p true 4 5) (_x31 : p true 1 5) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x25 : p true 0 4) (_x22 : p true 0 1) (_x19 : p false 4 5) (_x23 : p true 0 2) (_x16 : p false 3 4) (_x20 : p false 4 6) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p true 2 3 := Classical.byContradiction (fun t => c12972 h t _x30 _x40 _x31 _x32 _x15 _x25 _x22 _x19 _x23 _x16 _x20 _x28 _x29 _x6)
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : ¬ p false 0 5 := fun t => c740 h _x6 t _x19 _x16 _x12 _x15
  have h4 : ¬ p false 5 6 := fun t => c800 h h1 h2 _x12 _x15 t _x19
  have h5 : p true 0 5 := Classical.byContradiction (fun t => c5 h h3 t)
  have h6 : p true 5 6 := Classical.byContradiction (fun t => c21 h h4 t)
  have h7 : ¬ p true 2 4 := fun t => c477 h h5 _x25 t _x28 _x32 h6
  have h8 : ¬ p true 0 3 := fun t => c357 h h5 t h0 _x28 _x32 h6
  have h9 : ¬ p true 3 6 := fun t => c329 h h5 _x23 h0 t _x32 _x31
  have h10 : ¬ p true 4 6 := fun t => c12843 h t _x25 _x15 _x22 h6 _x23 _x16 _x20 _x28 h2
  have h11 : ¬ p true 3 5 := fun t => c309 h _x23 _x22 _x32 h6 t h0
  exact c1647 h h8 _x29 h11 h9 _x30 h7 _x40 h10
theorem c12974 (_x42 : p true 5 6) (_x41 : ¬ p true 4 6) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x33 : p true 2 3) (_x30 : ¬ p true 1 4) (_x40 : ¬ p true 4 5) (_x32 : p true 1 6) (_x25 : p true 0 4) (_x22 : p true 0 1) (_x23 : p true 0 2) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) : False := by
  have h0 : ¬ p true 3 5 := fun t => c309 h _x23 _x22 _x32 _x42 t _x33
  have h1 : ¬ p true 2 4 := fun t => c477 h _x26 _x25 t _x28 _x32 _x42
  have h2 : ¬ p true 0 3 := fun t => c357 h _x26 t _x33 _x28 _x32 _x42
  exact c1647 h h2 _x29 h0 _x39 _x30 h1 _x40 _x41
theorem c12975 (_x5 : ¬ p false 0 5) (_x30 : ¬ p true 1 4) (_x36 : ¬ p true 2 6) (_x31 : p true 1 5) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x25 : p true 0 4) (_x1 : ¬ p false 0 1) (_x37 : ¬ p true 3 4) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 _x27)
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h4 : ¬ p false 0 2 := fun t => c12823 h t _x37 _x7 _x29 _x27
  have h5 : p true 0 2 := Classical.byContradiction (fun t => c2 h h4 t)
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c12959 h t _x37 _x7 _x29 _x27)
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h8 : ¬ p true 4 5 := fun t => c12962 h t _x31 _x32 _x15 _x25 h7 _x37 _x7 _x29 _x27
  have h9 : ¬ p false 2 3 := fun t => c12973 h t _x30 h8 _x31 _x32 _x15 _x25 h7 h6 h5 h3 h2 h1 _x29 h0
  have h10 : p true 2 3 := Classical.byContradiction (fun t => c12972 h t _x30 h8 _x31 _x32 _x15 _x25 h7 h6 h5 h3 h2 h1 _x29 h0)
  have h11 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h12 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h13 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h14 : ¬ p true 3 6 := fun t => c329 h h13 h5 h10 t _x32 _x31
  have h15 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h14)
  have h16 : ¬ p false 2 5 := fun t => c820 h h11 h12 h15 _x15 t h6
  have h17 : p true 2 5 := Classical.byContradiction (fun t => c14 h h16 t)
  have h18 : ¬ p true 4 6 := fun t => c487 h h13 _x25 t _x32 h1 h17
  have h19 : ¬ p true 5 6 := fun t => c12974 h t h18 h14 h13 h10 _x30 h8 _x32 _x25 h7 h5 h1 _x29
  have h20 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h19)
  have h21 : p true 2 4 := Classical.byContradiction (fun t => c1838 h _x30 t _x37 h8 _x27 _x36 h14 h19)
  have h22 : ¬ p false 0 3 := fun t => c550 h h0 t h12 h11 h6 h20
  have h23 : ¬ p true 3 5 := fun t => c63 h _x25 h7 _x31 t h10 h21
  have h24 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h23)
  have h25 : ¬ p false 0 4 := fun t => c586 h h0 t h11 h12 h24 h20
  have h26 : ¬ p false 2 4 := fun t => c816 h h11 h12 h24 h20 _x15 t
  exact c936 h _x1 h22 h25 _x5 _x7 h9 h26 h16
theorem c12976 (_x36 : ¬ p true 2 6) (_x10 : ¬ p false 1 5) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x25 : p true 0 4) (_x1 : ¬ p false 0 1) (_x37 : ¬ p true 3 4) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h2 : ¬ p true 4 5 := fun t => c12962 h t h1 _x32 _x15 _x25 h0 _x37 _x7 _x29 _x27
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c12959 h t _x37 _x7 _x29 _x27)
  have h4 : ¬ p false 0 2 := fun t => c12823 h t _x37 _x7 _x29 _x27
  have h5 : p true 0 2 := Classical.byContradiction (fun t => c2 h h4 t)
  have h6 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 _x27)
  have h8 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h9 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h10 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h11 : ¬ p true 1 4 := fun t => c12971 h t _x36 _x10 _x32 _x15 _x25 _x1 _x37 _x7 _x29 _x27
  have h12 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h11)
  have h13 : p true 2 3 := Classical.byContradiction (fun t => c12972 h t h11 h2 h1 _x32 _x15 _x25 h0 h3 h5 h6 h7 h8 _x29 h10)
  have h14 : ¬ p false 2 3 := fun t => c12973 h t h11 h2 h1 _x32 _x15 _x25 h0 h3 h5 h6 h7 h8 _x29 h10
  have h15 : p false 0 5 := Classical.byContradiction (fun t => c12975 h t h11 _x36 h1 _x32 _x15 _x25 _x1 _x37 _x7 _x29 _x27)
  have h16 : ¬ p false 1 6 := fun t => c620 h h10 h15 h3 h6 h9 t
  have h17 : ¬ p false 3 5 := fun t => c614 h h10 h15 t h9 h12 h7
  have h18 : ¬ p false 2 4 := fun t => c12082 h h12 _x15 h3 t h16 h15 h14 h17 _x10 _x1 _x7 h9 h10
  have h19 : p true 3 5 := Classical.byContradiction (fun t => c17 h h17 t)
  have h20 : p true 2 4 := Classical.byContradiction (fun t => c13 h h18 t)
  exact c63 h _x25 h0 h1 h19 h13 h20
theorem c12977 (_x33 : ¬ p true 2 3) (_x36 : p true 2 6) (_x40 : ¬ p true 4 5) (_x10 : ¬ p false 1 5) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x25 : p true 0 4) (_x22 : p true 0 1) (_x19 : p false 4 5) (_x2 : ¬ p false 0 2) (_x16 : p false 3 4) (_x20 : p false 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c12972 h _x33 t _x40 h0 _x32 _x15 _x25 _x22 _x19 h1 _x16 _x20 h2 _x29 _x6)
  have h6 : ¬ p false 0 5 := fun t => c740 h _x6 t _x19 _x16 h4 _x15
  have h7 : ¬ p true 5 6 := fun t => c12963 h t h4 h5 _x10 _x32 _x15 _x25 _x19 _x2 _x16 _x20 _x7 h3 _x6
  have h8 : p true 0 5 := Classical.byContradiction (fun t => c5 h h6 t)
  have h9 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h7)
  have h10 : ¬ p true 2 5 := fun t => c473 h h8 _x25 h5 _x32 _x36 t
  have h11 : ¬ p false 1 4 := fun t => c800 h t h3 h4 _x15 h9 _x19
  have h12 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h10)
  have h13 : p false 0 4 := Classical.byContradiction (fun t => c12964 h h12 t h11 h4 _x10 _x15 _x19 _x2 _x16 _x20 _x7 h3 _x6)
  exact c714 h _x6 h13 _x16 h4 h12 h9
theorem c12978 (_x30 : p true 1 4) (_x33 : p true 2 3) (_x36 : p true 2 6) (_x31 : p true 1 5) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x25 : p true 0 4) (_x19 : p false 4 5) (_x2 : ¬ p false 0 2) (_x16 : p false 3 4) (_x20 : p false 4 6) (_x8 : p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h1 : ¬ p true 5 6 := fun t => c465 h _x25 h0 _x36 t _x31 _x30
  have h2 : ¬ p true 0 3 := fun t => c241 h _x25 t _x33 _x36 _x32 _x30
  have h3 : ¬ p true 3 5 := fun t => c89 h _x25 h0 _x33 t _x31 _x30
  have h4 : ¬ p true 3 6 := fun t => c209 h _x25 h0 _x33 t _x32 _x30
  have h5 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h1)
  have h6 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h2)
  have h7 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h3)
  have h8 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h4)
  have h9 : ¬ p false 2 5 := fun t => c686 h _x6 h6 _x16 _x19 t _x15
  have h10 : ¬ p false 1 4 := fun t => c550 h _x6 h6 _x8 t _x19 h5
  have h11 : ¬ p false 2 4 := fun t => c694 h _x6 h6 h7 _x19 t _x15
  have h12 : p true 2 5 := Classical.byContradiction (fun t => c14 h h9 t)
  have h13 : ¬ p false 0 5 := fun t => c11481 h _x16 _x20 h8 h6 h9 h10 _x2 _x19 h11 _x6 t
  have h14 : ¬ p true 0 5 := fun t => c473 h t _x25 _x30 _x32 _x36 h12
  exact c5 h h13 h14
theorem c12979 (_x26 : p true 0 5) (_x30 : ¬ p true 1 4) (_x33 : p true 2 3) (_x36 : p true 2 6) (_x40 : ¬ p true 4 5) (_x31 : p true 1 5) (_x32 : p true 1 6) (_x25 : p true 0 4) (_x22 : p true 0 1) (_x23 : p true 0 2) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) : False := by
  have h0 : ¬ p true 0 3 := fun t => c361 h _x26 t _x33 _x36 _x32 _x31
  have h1 : ¬ p true 3 6 := fun t => c329 h _x26 _x23 _x33 t _x32 _x31
  have h2 : ¬ p true 3 5 := fun t => c299 h _x26 _x22 _x32 _x36 _x33 t
  have h3 : ¬ p true 2 4 := fun t => c481 h _x26 _x25 t _x36 _x32 _x31
  have h4 : ¬ p true 4 6 := fun t => c489 h _x26 _x25 t _x36 _x28 _x31
  exact c1647 h h0 _x29 h2 h1 _x30 h3 _x40 h4
theorem c12980 (_x10 : ¬ p false 1 5) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x25 : p true 0 4) (_x1 : ¬ p false 0 1) (_x37 : ¬ p true 3 4) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c12959 h t _x37 _x7 _x29 _x27)
  have h2 : ¬ p false 0 2 := fun t => c12823 h t _x37 _x7 _x29 _x27
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c2 h h2 t)
  have h4 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 _x27)
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h9 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h10 : ¬ p true 4 5 := fun t => c12962 h t h9 _x32 _x15 _x25 h0 _x37 _x7 _x29 _x27
  have h11 : p true 2 6 := Classical.byContradiction (fun t => c12976 h t _x10 _x32 _x15 _x25 _x1 _x37 _x7 _x29 _x27)
  have h12 : p true 2 3 := Classical.byContradiction (fun t => c12977 h t h11 h10 _x10 _x32 _x15 _x25 h0 h1 h2 h4 h5 _x7 _x29 h8)
  have h13 : ¬ p true 1 4 := fun t => c12978 h t h12 h11 h9 _x32 _x15 _x25 h1 h2 h4 h5 h7 h8
  have h14 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h13)
  have h15 : ¬ p true 0 5 := fun t => c12979 h t h13 h12 h11 h10 h9 _x32 _x25 h0 h3 h6 _x29
  have h16 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h15)
  have h17 : ¬ p false 3 5 := fun t => c614 h h8 h16 t h7 h14 h5
  have h18 : ¬ p false 3 6 := fun t => c618 h h8 h16 h1 h14 h7 t
  have h19 : p true 3 5 := Classical.byContradiction (fun t => c17 h h17 t)
  have h20 : p true 3 6 := Classical.byContradiction (fun t => c18 h h18 t)
  exact c293 h h3 h0 h9 h19 h20 h11
theorem c12981 (_x32 : p true 1 6) (_x15 : p false 2 6) (_x25 : p true 0 4) (_x1 : ¬ p false 0 1) (_x37 : ¬ p true 3 4) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c12959 h t _x37 _x7 _x29 _x27)
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 _x27)
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h6 : p false 1 5 := Classical.byContradiction (fun t => c12980 h t _x32 _x15 _x25 _x1 _x37 _x7 _x29 _x27)
  have h7 : ¬ p false 2 5 := fun t => c808 h h6 h4 h2 h3 _x15 t
  have h8 : ¬ p false 0 5 := fun t => c610 h h5 t h6 h4 h2 h3
  have h9 : ¬ p false 0 3 := fun t => c554 h h5 t h4 h6 h1 h3
  have h10 : ¬ p false 2 3 := fun t => c798 h h6 h4 t _x15 h3 h1
  have h11 : p true 2 5 := Classical.byContradiction (fun t => c14 h h7 t)
  have h12 : p true 0 5 := Classical.byContradiction (fun t => c5 h h8 t)
  have h13 : p true 2 3 := Classical.byContradiction (fun t => c12 h h10 t)
  have h14 : ¬ p true 3 6 := fun t => c303 h h12 h0 _x32 t h13 h11
  have h15 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h14)
  have h16 : ¬ p false 0 4 := fun t => c602 h h5 t h1 h6 h4 h15
  have h17 : ¬ p false 2 4 := fun t => c818 h h6 h4 h15 _x15 t h1
  exact c936 h _x1 h9 h16 h8 _x7 h10 h17 h7
theorem c12982 (_x36 : ¬ p true 2 6) (_x30 : p true 1 4) (_x33 : ¬ p true 2 3) (_x31 : p true 1 5) (_x35 : p true 2 5) (_x32 : ¬ p true 1 6) (_x25 : p true 0 4) (_x22 : p true 0 1) (_x19 : p false 4 5) (_x23 : p true 0 2) (_x37 : ¬ p true 3 4) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h5 : ¬ p false 0 5 := fun t => c620 h h2 t _x19 h1 h3 h4
  have h6 : p true 0 5 := Classical.byContradiction (fun t => c5 h h5 t)
  have h7 : p true 4 6 := Classical.byContradiction (fun t => c12840 h _x33 _x30 _x36 t _x35 _x25 _x32 _x37 _x28 _x29 _x27)
  have h8 : ¬ p true 5 6 := fun t => c437 h _x25 _x23 _x28 _x31 t h7
  have h9 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h8)
  have h10 : ¬ p true 2 4 := fun t => c12168 h t _x32 _x27 h6 _x30 _x33 h8 _x36 _x35 _x22 _x28 _x29
  have h11 : ¬ p false 2 4 := fun t => c790 h h4 h3 h0 t _x19 h9
  exact c13 h h11 h10
theorem c12983 (_x30 : p true 1 4) (_x33 : ¬ p true 2 3) (_x31 : p true 1 5) (_x35 : p true 2 5) (_x32 : ¬ p true 1 6) (_x25 : p true 0 4) (_x22 : p true 0 1) (_x19 : p false 4 5) (_x23 : p true 0 2) (_x37 : ¬ p true 3 4) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h4 : ¬ p false 0 5 := fun t => c620 h h1 t _x19 h0 h2 h3
  have h5 : p true 0 5 := Classical.byContradiction (fun t => c5 h h4 t)
  have h6 : p true 2 6 := Classical.byContradiction (fun t => c12982 h t _x30 _x33 _x31 _x35 _x32 _x25 _x22 _x19 _x23 _x37 _x28 _x29 _x27)
  have h7 : ¬ p true 4 6 := fun t => c403 h h5 _x22 _x30 t h6 _x35
  have h8 : ¬ p true 5 6 := fun t => c465 h _x25 _x23 h6 t _x31 _x30
  have h9 : p true 0 3 := Classical.byContradiction (fun t => c1759 h t _x29 _x33 _x37 _x27 _x32 h7 h8)
  have h10 : p true 3 5 := Classical.byContradiction (fun t => c1739 h _x29 _x33 _x37 t _x27 _x32 h7 h8)
  exact c129 h _x25 h9 h10 _x35 _x28 _x30
theorem c12984 (_x33 : ¬ p true 2 3) (_x10 : ¬ p false 1 5) (_x15 : p false 2 6) (_x25 : p true 0 4) (_x1 : ¬ p false 0 1) (_x37 : ¬ p true 3 4) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c12959 h t _x37 _x7 _x29 _x27)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h4 : ¬ p true 1 6 := fun t => c12981 h t _x15 _x25 _x1 _x37 _x7 _x29 _x27
  have h5 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h4)
  have h6 : ¬ p false 2 5 := fun t => c806 h h5 h2 h3 h1 t _x15
  have h7 : p true 2 5 := Classical.byContradiction (fun t => c14 h h6 t)
  have h8 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h9 : ¬ p false 0 2 := fun t => c12823 h t _x37 _x7 _x29 _x27
  have h10 : p true 0 2 := Classical.byContradiction (fun t => c2 h h9 t)
  have h11 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 _x27)
  have h12 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h13 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h14 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h15 : ¬ p true 1 4 := fun t => c12983 h t _x33 h0 h7 h4 _x25 h8 h1 h10 _x37 h12 _x29 _x27
  have h16 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h15)
  have h17 : ¬ p false 0 4 := fun t => c252 h h13 t h16 h2 h14 _x15
  have h18 : ¬ p false 5 6 := fun t => c800 h h16 h2 h14 _x15 t h1
  have h19 : ¬ p false 3 5 := fun t => c844 h h5 h16 h1 t h14 _x15
  have h20 : p false 0 3 := Classical.byContradiction (fun t => c1085 h _x1 h9 t h17 _x10 h6 h19 h18)
  have h21 : p true 5 6 := Classical.byContradiction (fun t => c21 h h18 t)
  have h22 : p true 3 5 := Classical.byContradiction (fun t => c17 h h19 t)
  have h23 : ¬ p false 2 4 := fun t => c230 h h13 h20 h2 h16 t _x15
  have h24 : ¬ p true 4 6 := fun t => c12843 h t _x25 _x15 h8 h21 h10 h3 h11 h12 h2
  have h25 : p true 2 4 := Classical.byContradiction (fun t => c13 h h23 t)
  have h26 : ¬ p true 2 6 := fun t => c415 h _x25 h8 h0 h21 t h25
  have h27 : ¬ p true 0 3 := fun t => c127 h _x25 t h22 h0 h12 h25
  exact c1761 h h27 _x29 _x33 _x37 _x27 h4 h26 h24
end A5.SevenCert
