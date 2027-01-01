import A5Seven057
namespace A5.SevenCert
variable {p : Coloring} (h : Bad p)
include h
theorem c12583 (_x37 : ¬ p true 3 4) (_x25 : ¬ p true 0 4) (_x35 : p true 2 5) (_x23 : ¬ p true 0 2) (_x22 : ¬ p true 0 1) (_x38 : p true 3 5) (_x9 : p false 1 4) (_x40 : p true 4 5) (_x12 : p false 2 3) (_x24 : p true 0 3) (_x2 : p false 0 2) (_x10 : p false 1 5) (_x41 : p true 4 6) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h2 : ¬ p false 1 6 := fun t => c206 h h0 _x2 _x12 h1 _x9 t
  have h3 : ¬ p false 0 5 := fun t => c86 h t _x2 _x12 h1 _x9 _x10
  have h4 : p true 1 6 := Classical.byContradiction (fun t => c11 h h2 t)
  have h5 : p true 0 5 := Classical.byContradiction (fun t => c5 h h3 t)
  have h6 : ¬ p true 2 3 := fun t => c747 h h4 _x28 t _x38 _x40 _x41
  have h7 : ¬ p true 3 6 := fun t => c367 h h5 _x24 t h4 _x28 _x35
  exact c1005 h _x22 _x23 _x25 _x27 _x29 h6 _x37 h7
theorem c12584 (_x12 : p false 2 3) (_x4 : p false 0 4) (_x2 : p false 0 2) (_x10 : p false 1 5) (_x1 : p false 0 1) (_x20 : ¬ p false 4 6) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : ¬ p false 0 3 := fun t => c4881 h _x4 t _x1 _x2
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c3 h h0 t)
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h5 : ¬ p false 5 6 := fun t => c322 h h4 _x2 _x12 h3 _x10 t
  have h6 : ¬ p false 4 5 := fun t => c84 h _x4 _x2 _x12 h3 _x10 t
  have h7 : p true 5 6 := Classical.byContradiction (fun t => c21 h h5 t)
  have h8 : p true 4 5 := Classical.byContradiction (fun t => c19 h h6 t)
  have h9 : p false 1 4 := Classical.byContradiction (fun t => c12581 h t _x12 _x4 _x2 _x10 _x1 _x20 _x28 _x29 _x27)
  have h10 : ¬ p false 3 5 := fun t => c88 h _x4 _x2 _x12 t _x10 h9
  have h11 : ¬ p false 2 6 := fun t => c252 h h4 _x4 h9 h3 _x12 t
  have h12 : p true 3 5 := Classical.byContradiction (fun t => c17 h h10 t)
  have h13 : p true 2 6 := Classical.byContradiction (fun t => c15 h h11 t)
  have h14 : ¬ p true 0 1 := fun t => c273 h h1 t _x28 h13 h7 h12
  have h15 : ¬ p true 0 2 := fun t => c665 h h1 t h13 h2 h8 h12
  have h16 : ¬ p false 2 5 := fun t => c12582 h t h12 _x12 _x4 _x2 _x10 _x1 h2 h3 _x27
  have h17 : p true 2 5 := Classical.byContradiction (fun t => c14 h h16 t)
  have h18 : ¬ p true 0 4 := fun t => c12544 h h12 h16 h11 t _x2 _x1 _x20
  have h19 : p true 3 4 := Classical.byContradiction (fun t => c12583 h t h18 h17 h15 h14 h12 h9 h8 _x12 h1 _x2 _x10 h2 _x28 _x29 _x27)
  have h20 : ¬ p true 1 5 := fun t => c783 h t _x28 h13 h2 h19 h12
  have h21 : ¬ p true 1 6 := fun t => c767 h t _x28 h17 h12 h19 h2
  have h22 : ¬ p true 1 4 := fun t => c787 h t _x28 h13 h7 h12 h19
  have h23 : ¬ p true 0 5 := fun t => c689 h t h1 h19 h2 h13 h17
  exact c892 h h15 h18 h23 _x27 _x29 h22 h20 h21
theorem c12585 (_x15 : p false 2 6) (_x38 : p true 3 5) (_x14 : p false 2 5) (_x9 : ¬ p false 1 4) (_x12 : ¬ p false 2 3) (_x4 : p false 0 4) (_x2 : p false 0 2) (_x10 : p false 1 5) (_x1 : p false 0 1) (_x20 : ¬ p false 4 6) (_x28 : p true 1 2) (_x8 : p false 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h3 : ¬ p true 5 6 := fun t => c749 h h2 _x28 h0 _x38 t h1
  have h4 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h3)
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h6 : ¬ p false 3 6 := fun t => c330 h h5 _x2 _x14 _x10 _x8 t
  have h7 : p true 3 6 := Classical.byContradiction (fun t => c18 h h6 t)
  have h8 : ¬ p true 2 5 := fun t => c769 h h2 _x28 t _x38 h7 h1
  have h9 : ¬ p false 0 3 := fun t => c4881 h _x4 t _x1 _x2
  have h10 : p true 0 3 := Classical.byContradiction (fun t => c3 h h9 t)
  have h11 : ¬ p true 0 2 := fun t => c197 h h10 t _x28 h2 h1 h7
  have h12 : ¬ p false 3 4 := fun t => c98 h _x4 _x2 _x14 _x10 _x8 t
  have h13 : p true 3 4 := Classical.byContradiction (fun t => c16 h h12 t)
  have h14 : ¬ p false 3 5 := fun t => c278 h h5 _x1 _x8 t _x14 _x15
  have h15 : ¬ p false 2 4 := fun t => c414 h _x4 _x1 _x10 h4 _x15 t
  have h16 : p true 2 4 := Classical.byContradiction (fun t => c13 h h15 t)
  have h17 : p false 4 5 := Classical.byContradiction (fun t => c1617 h h9 _x12 h14 h6 _x9 h15 t _x20)
  have h18 : ¬ p true 1 5 := fun t => c763 h t _x28 h16 h1 h7 _x38
  have h19 : ¬ p true 0 1 := fun t => c149 h h10 t _x28 h16 h1 h7
  have h20 : ¬ p false 1 6 := fun t => c460 h _x4 _x2 _x15 t _x10 h17
  have h21 : p true 1 6 := Classical.byContradiction (fun t => c11 h h20 t)
  have h22 : ¬ p true 4 5 := fun t => c747 h h21 _x28 h0 _x38 t h1
  have h23 : ¬ p true 0 4 := fun t => c237 h t h10 h0 _x28 h21 h1
  exact c11600 h h18 h8 h19 h11 h23 h7 h13 h21 _x28 h22 h16 _x27
theorem c12586 (_x38 : p true 3 5) (_x14 : p false 2 5) (_x9 : ¬ p false 1 4) (_x12 : ¬ p false 2 3) (_x4 : p false 0 4) (_x2 : p false 0 2) (_x10 : p false 1 5) (_x1 : p false 0 1) (_x20 : ¬ p false 4 6) (_x28 : p true 1 2) (_x8 : p false 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : ¬ p false 0 3 := fun t => c4881 h _x4 t _x1 _x2
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c3 h h0 t)
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h5 : ¬ p false 3 6 := fun t => c330 h h4 _x2 _x14 _x10 _x8 t
  have h6 : p true 3 6 := Classical.byContradiction (fun t => c18 h h5 t)
  have h7 : ¬ p true 0 2 := fun t => c197 h h1 t _x28 h3 h2 h6
  have h8 : ¬ p false 3 4 := fun t => c98 h _x4 _x2 _x14 _x10 _x8 t
  have h9 : p true 3 4 := Classical.byContradiction (fun t => c16 h h8 t)
  have h10 : ¬ p true 2 5 := fun t => c769 h h3 _x28 t _x38 h6 h2
  have h11 : ¬ p false 2 6 := fun t => c12585 h t _x38 _x14 _x9 _x12 _x4 _x2 _x10 _x1 _x20 _x28 _x8 _x27
  have h12 : p true 2 6 := Classical.byContradiction (fun t => c15 h h11 t)
  have h13 : ¬ p true 4 5 := fun t => c781 h h3 _x28 h12 h6 _x38 t
  have h14 : ¬ p true 0 4 := fun t => c249 h t h1 h6 h12 _x28 h3
  exact c7714 h h9 h2 h10 h7 h12 h13 h14 h1 _x28 h3 _x38
theorem c12587 (_x40 : p true 4 5) (_x34 : p true 2 4) (_x32 : p true 1 6) (_x36 : p true 2 6) (_x38 : ¬ p true 3 5) (_x39 : p true 3 6) (_x37 : p true 3 4) (_x30 : p true 1 4) (_x33 : p true 2 3) (_x41 : p true 4 6) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 5 6 := fun t => c753 h _x30 _x28 _x33 _x39 t _x40
  have h1 : ¬ p true 1 5 := fun t => c751 h t _x28 _x33 _x39 _x41 _x40
  have h2 : ¬ p true 2 5 := fun t => c771 h _x32 _x28 t _x40 _x37 _x39
  exact c3783 h h1 _x38 _x28 _x37 _x34 _x36 _x30 _x39 _x33 _x32 h0 h2
theorem c12588 (_x40 : ¬ p true 4 5) (_x32 : p true 1 6) (_x27 : ¬ p true 0 6) (_x38 : ¬ p true 3 5) (_x23 : ¬ p true 0 2) (_x36 : p true 2 6) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x22 : ¬ p true 0 1) (_x30 : p true 1 4) (_x37 : p true 3 4) (_x33 : p true 2 3) (_x41 : p true 4 6) (_x28 : p true 1 2) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c12562 h t _x34 _x40 _x38 _x23 _x32 _x22 _x39 _x36 _x30 _x37 _x33 _x41 _x28 _x27)
  have h1 : ¬ p true 5 6 := fun t => c775 h _x30 _x28 h0 t _x39 _x37
  have h2 : ¬ p true 1 5 := fun t => c849 h t _x30 _x41 _x39 _x33 h0
  exact c3581 h _x27 _x23 _x22 _x40 _x32 _x30 h2 _x33 h1 _x38 _x36
theorem c12589 (_x14 : p false 2 5) (_x9 : ¬ p false 1 4) (_x12 : ¬ p false 2 3) (_x4 : p false 0 4) (_x2 : p false 0 2) (_x10 : p false 1 5) (_x1 : p false 0 1) (_x20 : ¬ p false 4 6) (_x28 : p true 1 2) (_x8 : p false 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h2 : ¬ p false 0 3 := fun t => c4881 h _x4 t _x1 _x2
  have h3 : p true 0 3 := Classical.byContradiction (fun t => c3 h h2 t)
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h6 : ¬ p false 3 4 := fun t => c98 h _x4 _x2 _x14 _x10 _x8 t
  have h7 : ¬ p false 3 6 := fun t => c330 h h5 _x2 _x14 _x10 _x8 t
  have h8 : p true 3 4 := Classical.byContradiction (fun t => c16 h h6 t)
  have h9 : p true 3 6 := Classical.byContradiction (fun t => c18 h h7 t)
  have h10 : ¬ p true 0 2 := fun t => c197 h h3 t _x28 h0 h4 h9
  have h11 : ¬ p true 3 5 := fun t => c12586 h t _x14 _x9 _x12 _x4 _x2 _x10 _x1 _x20 _x28 _x8 _x27
  have h12 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h11)
  have h13 : ¬ p false 2 6 := fun t => c278 h h5 _x1 _x8 h12 _x14 t
  have h14 : ¬ p false 1 6 := fun t => c334 h h5 _x2 _x14 h12 _x8 t
  have h15 : ¬ p false 2 4 := fun t => c42 h _x4 _x1 _x8 h12 _x14 t
  have h16 : p true 2 6 := Classical.byContradiction (fun t => c15 h h13 t)
  have h17 : p true 1 6 := Classical.byContradiction (fun t => c11 h h14 t)
  have h18 : p true 2 4 := Classical.byContradiction (fun t => c13 h h15 t)
  have h19 : ¬ p true 0 1 := fun t => c153 h h3 t _x28 h16 h4 h8
  have h20 : ¬ p true 4 5 := fun t => c12587 h t h18 h17 h16 h11 h9 h8 h0 h1 h4 _x28
  exact c12588 h h20 h17 _x27 h11 h10 h16 h18 h9 h19 h0 h8 h1 h4 _x28
theorem c12590 (_x37 : ¬ p true 3 4) (_x9 : ¬ p false 1 4) (_x2 : p false 0 2) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c12373 h t _x20 _x7 _x29 _x27)
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c12529 h t _x20 _x7 _x29 _x27)
  have h4 : p false 0 4 := Classical.byContradiction (fun t => c12573 h t _x2 _x20 _x7 _x29 _x27)
  have h5 : ¬ p false 2 3 := fun t => c12584 h t h4 _x2 h3 h2 _x20 h1 _x29 _x27
  have h6 : ¬ p false 2 5 := fun t => c12589 h t _x9 h5 h4 _x2 h3 h2 _x20 h1 h0 _x27
  have h7 : p true 2 5 := Classical.byContradiction (fun t => c14 h h6 t)
  have h8 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h9 : p true 2 3 := Classical.byContradiction (fun t => c12 h h5 t)
  have h10 : ¬ p false 0 3 := fun t => c4881 h h4 t h2 _x2
  have h11 : p true 0 3 := Classical.byContradiction (fun t => c3 h h10 t)
  have h12 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h13 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h14 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h15 : ¬ p false 5 6 := fun t => c594 h h13 h4 h14 h0 h3 t
  have h16 : p true 5 6 := Classical.byContradiction (fun t => c21 h h15 t)
  have h17 : ¬ p true 3 5 := fun t => c749 h h8 h1 h9 t h16 h12
  have h18 : ¬ p true 0 4 := fun t => c677 h t h11 h9 h7 h16 h12
  have h19 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h17)
  have h20 : ¬ p false 1 6 := fun t => c598 h h13 h4 h14 h19 h3 t
  have h21 : ¬ p false 2 4 := fun t => c64 h _x2 h2 h3 h19 h14 t
  have h22 : p true 1 6 := Classical.byContradiction (fun t => c11 h h20 t)
  have h23 : ¬ p false 4 5 := fun t => c4720 h h13 h20 h5 h21 h3 _x7 _x20 h6 t h0 h14 h4
  have h24 : p true 2 4 := Classical.byContradiction (fun t => c13 h h21 t)
  have h25 : ¬ p true 0 1 := fun t => c187 h h11 t h22 h12 h24 h9
  have h26 : ¬ p true 0 5 := fun t => c357 h t h11 h9 h1 h22 h16
  have h27 : p true 4 5 := Classical.byContradiction (fun t => c19 h h23 t)
  have h28 : p true 3 6 := Classical.byContradiction (fun t => c993 h h25 h18 h26 _x27 _x29 _x37 h17 t)
  exact c753 h h8 h1 h9 h28 h16 h27
theorem c12591 (_x38 : p true 3 5) (_x5 : p false 0 5) (_x14 : ¬ p false 2 5) (_x9 : ¬ p false 1 4) (_x12 : ¬ p false 2 3) (_x4 : p false 0 4) (_x2 : p false 0 2) (_x10 : p false 1 5) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x8 : p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h3 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : ¬ p true 5 6 := fun t => c749 h h1 h4 h2 _x38 t h3
  have h6 : ¬ p true 3 6 := fun t => c769 h h1 h4 h0 _x38 t h3
  have h7 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h5)
  have h8 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h6)
  have h9 : ¬ p false 3 4 := fun t => c594 h _x6 _x4 t _x8 _x10 h7
  have h10 : ¬ p false 4 5 := fun t => c602 h _x6 _x4 t _x10 _x8 h8
  have h11 : ¬ p false 2 6 := fun t => c342 h _x5 _x2 t h8 _x8 _x10
  exact c1462 h _x7 _x12 _x14 h11 _x9 h9 h10 _x20
theorem c12592 (_x16 : p false 3 4) (_x17 : p false 3 5) (_x37 : p true 3 4) (_x35 : p true 2 5) (_x30 : p true 1 4) (_x33 : p true 2 3) (_x4 : p false 0 4) (_x10 : p false 1 5) (_x8 : p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p false 5 6 := fun t => c594 h _x6 _x4 _x16 _x8 _x10 t
  have h1 : ¬ p false 1 6 := fun t => c598 h _x6 _x4 _x16 _x17 _x10 t
  have h2 : p true 5 6 := Classical.byContradiction (fun t => c21 h h0 t)
  have h3 : p true 1 6 := Classical.byContradiction (fun t => c11 h h1 t)
  exact c835 h h3 _x30 _x37 _x33 _x35 h2
theorem c12593 (_x15 : p false 2 6) (_x5 : p false 0 5) (_x14 : ¬ p false 2 5) (_x9 : ¬ p false 1 4) (_x12 : ¬ p false 2 3) (_x4 : p false 0 4) (_x2 : p false 0 2) (_x10 : p false 1 5) (_x1 : p false 0 1) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x8 : p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p true 3 5 := fun t => c12591 h t _x5 _x14 _x9 _x12 _x4 _x2 _x10 _x20 _x7 _x8 _x6
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h0)
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : ¬ p false 5 6 := fun t => c280 h _x2 _x1 _x8 h1 t _x15
  have h5 : ¬ p false 3 6 := fun t => c292 h _x2 _x1 _x10 h1 t _x15
  have h6 : ¬ p false 1 6 := fun t => c338 h _x5 _x2 _x15 t _x8 h1
  have h7 : p false 2 4 := Classical.byContradiction (fun t => c1562 h _x7 _x12 t _x14 h6 h5 _x20 h4)
  exact c10782 h _x4 _x9 h5 h3 _x15 h2 _x1 _x12 h1 h7 _x6 _x5
theorem c12594 (_x9 : ¬ p false 1 4) (_x2 : p false 0 2) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c12373 h t _x20 _x7 _x29 _x27)
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c12529 h t _x20 _x7 _x29 _x27)
  have h3 : p false 0 4 := Classical.byContradiction (fun t => c12573 h t _x2 _x20 _x7 _x29 _x27)
  have h4 : ¬ p false 2 3 := fun t => c12584 h t h3 _x2 h2 h1 _x20 h0 _x29 _x27
  have h5 : p true 2 3 := Classical.byContradiction (fun t => c12 h h4 t)
  have h6 : ¬ p false 0 3 := fun t => c4881 h h3 t h1 _x2
  have h7 : p true 0 3 := Classical.byContradiction (fun t => c3 h h6 t)
  have h8 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h9 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h10 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h11 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h12 : ¬ p false 2 5 := fun t => c12589 h t _x9 h4 h3 _x2 h2 h1 _x20 h0 h9 _x27
  have h13 : p true 2 5 := Classical.byContradiction (fun t => c14 h h12 t)
  have h14 : p true 3 4 := Classical.byContradiction (fun t => c12590 h t _x9 _x2 _x20 _x7 _x29 _x27)
  have h15 : ¬ p true 0 5 := fun t => c123 h t h7 h14 h11 h0 h13
  have h16 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h15)
  have h17 : ¬ p true 3 5 := fun t => c12591 h t h16 h12 _x9 h4 h3 _x2 h2 _x20 _x7 h9 h10
  have h18 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h17)
  have h19 : ¬ p false 3 4 := fun t => c12592 h t h18 h14 h13 h11 h5 h3 h2 h9 h10
  have h20 : ¬ p false 2 6 := fun t => c12593 h t h16 h12 _x9 h4 h3 _x2 h2 h1 _x20 _x7 h9 h10
  have h21 : p true 2 6 := Classical.byContradiction (fun t => c15 h h20 t)
  have h22 : p false 4 5 := Classical.byContradiction (fun t => c1462 h _x7 h4 h12 h20 _x9 h19 t _x20)
  have h23 : ¬ p true 0 1 := fun t => c153 h h7 t h0 h21 h8 h14
  have h24 : ¬ p false 3 6 := fun t => c602 h h10 h3 h22 h2 h9 t
  have h25 : ¬ p false 2 4 := fun t => c44 h _x2 h1 h9 h18 h22 t
  have h26 : ¬ p false 1 6 := fun t => c604 h h10 h3 h22 h18 h9 t
  have h27 : p true 3 6 := Classical.byContradiction (fun t => c18 h h24 t)
  have h28 : p true 2 4 := Classical.byContradiction (fun t => c13 h h25 t)
  have h29 : p true 1 6 := Classical.byContradiction (fun t => c11 h h26 t)
  have h30 : ¬ p true 0 2 := fun t => c197 h h7 t h0 h11 h8 h27
  have h31 : ¬ p true 4 5 := fun t => c843 h h29 h11 t h13 h5 h27
  exact c12588 h h31 h29 _x27 h17 h30 h21 h28 h27 h23 h11 h14 h5 h8 h0
theorem c12595 (_x15 : p false 2 6) (_x21 : ¬ p false 5 6) (_x14 : ¬ p false 2 5) (_x16 : p false 3 4) (_x9 : p false 1 4) (_x12 : ¬ p false 2 3) (_x4 : p false 0 4) (_x2 : p false 0 2) (_x1 : p false 0 1) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x8 : p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p false 1 6 := fun t => c218 h _x4 _x2 _x15 t _x8 _x16
  have h1 : ¬ p false 2 4 := fun t => c158 h _x6 _x1 _x8 _x16 t _x15
  have h2 : ¬ p false 3 6 := fun t => c172 h _x2 _x1 _x9 _x16 t _x15
  exact c1562 h _x7 _x12 h1 _x14 h0 h2 _x20 _x21
theorem c12596 (_x18 : p false 3 6) (_x15 : ¬ p false 2 6) (_x16 : p false 3 4) (_x9 : p false 1 4) (_x12 : ¬ p false 2 3) (_x4 : p false 0 4) (_x2 : p false 0 2) (_x10 : p false 1 5) (_x7 : ¬ p false 1 2) (_x8 : p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p false 5 6 := fun t => c594 h _x6 _x4 _x16 _x8 _x10 t
  have h1 : ¬ p false 4 5 := fun t => c602 h _x6 _x4 t _x10 _x8 _x18
  have h2 : ¬ p false 2 4 := fun t => c210 h _x6 _x2 t _x9 _x8 _x18
  have h3 : ¬ p false 0 5 := fun t => c612 h _x6 t _x10 _x9 _x16 _x18
  have h4 : ¬ p false 3 5 := fun t => c590 h _x6 _x4 _x9 _x10 t _x18
  exact c1513 h _x7 _x12 h2 _x15 h3 h4 h1 h0
theorem c12597 (_x17 : p false 3 5) (_x18 : ¬ p false 3 6) (_x21 : ¬ p false 5 6) (_x14 : ¬ p false 2 5) (_x16 : p false 3 4) (_x12 : ¬ p false 2 3) (_x4 : p false 0 4) (_x2 : p false 0 2) (_x10 : p false 1 5) (_x1 : p false 0 1) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p false 1 6 := fun t => c598 h _x6 _x4 _x16 _x17 _x10 t
  have h1 : ¬ p false 2 4 := fun t => c64 h _x2 _x1 _x10 _x17 _x16 t
  exact c1562 h _x7 _x12 h1 _x14 h0 _x18 _x20 _x21
theorem c12598 (_x11 : ¬ p false 1 6) (_x18 : ¬ p false 3 6) (_x21 : ¬ p false 5 6) (_x14 : ¬ p false 2 5) (_x16 : p false 3 4) (_x12 : ¬ p false 2 3) (_x24 : p true 0 3) (_x2 : p false 0 2) (_x10 : p false 1 5) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x8 : p false 1 3) : False := by
  have h0 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c1562 h _x7 _x12 t _x14 _x11 _x18 _x20 _x21)
  have h5 : ¬ p true 0 5 := fun t => c357 h t _x24 h1 h2 h3 h0
  have h6 : ¬ p false 0 5 := fun t => c94 h t _x2 h4 _x16 _x8 _x10
  exact c5 h h6 h5
theorem c12599 (_x16 : p false 3 4) (_x9 : p false 1 4) (_x12 : ¬ p false 2 3) (_x4 : p false 0 4) (_x2 : p false 0 2) (_x10 : p false 1 5) (_x1 : p false 0 1) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x8 : p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h1 : ¬ p false 0 3 := fun t => c4881 h _x4 t _x1 _x2
  have h2 : p true 0 3 := Classical.byContradiction (fun t => c3 h h1 t)
  have h3 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h4 : ¬ p false 2 5 := fun t => c98 h _x4 _x2 t _x10 _x8 _x16
  have h5 : ¬ p false 5 6 := fun t => c594 h _x6 _x4 _x16 _x8 _x10 t
  have h6 : p true 2 5 := Classical.byContradiction (fun t => c14 h h4 t)
  have h7 : p true 5 6 := Classical.byContradiction (fun t => c21 h h5 t)
  have h8 : ¬ p false 2 6 := fun t => c12595 h t h5 h4 _x16 _x9 _x12 _x4 _x2 _x1 _x20 _x7 _x8 _x6
  have h9 : p true 2 6 := Classical.byContradiction (fun t => c15 h h8 t)
  have h10 : ¬ p false 3 6 := fun t => c12596 h t h8 _x16 _x9 _x12 _x4 _x2 _x10 _x7 _x8 _x6
  have h11 : p true 3 6 := Classical.byContradiction (fun t => c18 h h10 t)
  have h12 : ¬ p false 3 5 := fun t => c12597 h t h10 h5 h4 _x16 _x12 _x4 _x2 _x10 _x1 _x20 _x7 _x6
  have h13 : p false 1 6 := Classical.byContradiction (fun t => c12598 h t h10 h5 h4 _x16 _x12 h2 _x2 _x10 _x20 _x7 _x8)
  have h14 : ¬ p false 2 4 := fun t => c214 h _x6 _x2 t _x16 _x8 h13
  have h15 : p true 2 4 := Classical.byContradiction (fun t => c13 h h14 t)
  have h16 : ¬ p true 0 5 := fun t => c703 h t h2 h11 h3 h15 h6
  have h17 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h16)
  have h18 : ¬ p false 4 5 := fun t => c11393 h h13 h1 _x16 _x7 t h10 _x2 h8 _x9 h12 h14 _x6 h17
  have h19 : p true 3 5 := Classical.byContradiction (fun t => c17 h h12 t)
  have h20 : ¬ p true 4 5 := fun t => c3017 h h2 h19 h7 h15 h11 h9 h3 t h6 h0
  exact c19 h h18 h20
theorem c12600 (_x21 : ¬ p false 5 6) (_x39 : p true 3 6) (_x17 : ¬ p false 3 5) (_x15 : ¬ p false 2 6) (_x14 : p false 2 5) (_x16 : ¬ p false 3 4) (_x9 : p false 1 4) (_x12 : ¬ p false 2 3) (_x3 : ¬ p false 0 3) (_x2 : p false 0 2) (_x20 : ¬ p false 4 6) (_x6 : p false 0 6) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h3 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h4 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h5 : p false 1 6 := Classical.byContradiction (fun t => c1717 h _x3 _x12 _x16 _x17 t _x15 _x20 _x21)
  have h6 : ¬ p true 4 5 := fun t => c2326 h h2 h1 h0 _x39 t h3 h4
  have h7 : ¬ p false 4 5 := fun t => c454 h _x6 _x2 _x14 t _x9 h5
  exact c19 h h7 h6
theorem c12601 (_x14 : p false 2 5) (_x16 : ¬ p false 3 4) (_x9 : p false 1 4) (_x12 : ¬ p false 2 3) (_x4 : p false 0 4) (_x2 : p false 0 2) (_x10 : p false 1 5) (_x1 : p false 0 1) (_x20 : ¬ p false 4 6) (_x28 : p true 1 2) (_x8 : p false 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h2 : ¬ p false 0 3 := fun t => c4881 h _x4 t _x1 _x2
  have h3 : p true 0 3 := Classical.byContradiction (fun t => c3 h h2 t)
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h6 : ¬ p false 2 6 := fun t => c470 h h5 _x4 _x9 _x10 _x14 t
  have h7 : ¬ p false 3 5 := fun t => c102 h _x4 _x2 _x14 t _x8 _x9
  have h8 : ¬ p false 3 6 := fun t => c330 h h5 _x2 _x14 _x10 _x8 t
  have h9 : p true 2 6 := Classical.byContradiction (fun t => c15 h h6 t)
  have h10 : p true 3 5 := Classical.byContradiction (fun t => c17 h h7 t)
  have h11 : p true 3 6 := Classical.byContradiction (fun t => c18 h h8 t)
  have h12 : ¬ p true 0 1 := fun t => c153 h h3 t _x28 h9 h4 h0
  have h13 : ¬ p true 1 5 := fun t => c783 h t _x28 h9 h4 h0 h10
  have h14 : p false 5 6 := Classical.byContradiction (fun t => c12600 h t h11 h7 h6 _x14 _x16 _x9 _x12 h2 _x2 _x20 h5)
  have h15 : ¬ p false 2 4 := fun t => c394 h h5 _x1 _x9 t _x14 h14
  have h16 : ¬ p false 1 6 := fun t => c456 h _x4 _x2 _x14 h14 t _x9
  have h17 : p true 2 4 := Classical.byContradiction (fun t => c13 h h15 t)
  have h18 : p true 1 6 := Classical.byContradiction (fun t => c11 h h16 t)
  have h19 : ¬ p true 0 2 := fun t => c201 h h3 t _x28 h18 h4 h0
  have h20 : ¬ p true 2 5 := fun t => c767 h h18 _x28 t h10 h0 h4
  have h21 : ¬ p true 4 5 := fun t => c747 h h18 _x28 h1 h10 t h4
  have h22 : ¬ p true 0 4 := fun t => c237 h t h3 h1 _x28 h18 h4
  exact c11600 h h13 h20 h12 h19 h22 h11 h0 h18 _x28 h21 h17 _x27
theorem c12602 (_x38 : p true 3 5) (_x39 : p true 3 6) (_x42 : p true 5 6) (_x15 : p false 2 6) (_x35 : p true 2 5) (_x37 : p true 3 4) (_x33 : p true 2 3) (_x4 : p false 0 4) (_x2 : p false 0 2) (_x10 : p false 1 5) (_x41 : p true 4 6) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 1 6 := fun t => c767 h t _x28 _x35 _x38 _x37 _x41
  have h1 : ¬ p true 4 5 := fun t => c2326 h _x33 _x37 _x38 _x39 t _x41 _x42
  have h2 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h0)
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h1)
  exact c460 h _x4 _x2 _x15 h2 _x10 h3
theorem c12603 (_x13 : p false 2 4) (_x18 : ¬ p false 3 6) (_x21 : ¬ p false 5 6) (_x15 : p false 2 6) (_x16 : ¬ p false 3 4) (_x9 : p false 1 4) (_x12 : ¬ p false 2 3) (_x3 : ¬ p false 0 3) (_x4 : p false 0 4) (_x10 : p false 1 5) (_x1 : p false 0 1) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p false 4 5 := fun t => c410 h _x6 _x1 _x10 t _x13 _x15
  exact c8207 h _x10 _x16 _x21 _x12 _x6 _x9 _x3 h0 _x15 _x18 _x13 _x4
theorem c12604 (_x15 : p false 2 6) (_x14 : ¬ p false 2 5) (_x9 : p false 1 4) (_x12 : ¬ p false 2 3) (_x4 : p false 0 4) (_x2 : p false 0 2) (_x10 : p false 1 5) (_x1 : p false 0 1) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x8 : p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : ¬ p false 3 4 := fun t => c12599 h t _x9 _x12 _x4 _x2 _x10 _x1 _x20 _x7 _x8 _x6
  have h2 : p true 3 4 := Classical.byContradiction (fun t => c16 h h1 t)
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h4 : ¬ p false 0 3 := fun t => c4881 h _x4 t _x1 _x2
  have h5 : p true 0 3 := Classical.byContradiction (fun t => c3 h h4 t)
  have h6 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h8 : ¬ p false 5 6 := fun t => c464 h _x4 _x2 _x15 t _x10 _x9
  have h9 : ¬ p false 3 6 := fun t => c222 h _x4 _x2 _x15 t _x8 _x9
  have h10 : p true 5 6 := Classical.byContradiction (fun t => c21 h h8 t)
  have h11 : p true 3 6 := Classical.byContradiction (fun t => c18 h h9 t)
  have h12 : ¬ p true 3 5 := fun t => c12602 h t h11 h10 _x15 h0 h2 h3 _x4 _x2 _x10 h6 h7
  have h13 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h12)
  have h14 : ¬ p false 2 4 := fun t => c12603 h t h9 h8 _x15 h1 _x9 _x12 h4 _x4 _x10 _x1 _x6
  have h15 : p true 2 4 := Classical.byContradiction (fun t => c13 h h14 t)
  have h16 : p false 1 6 := Classical.byContradiction (fun t => c1562 h _x7 _x12 h14 _x14 t h9 _x20 h8)
  have h17 : ¬ p true 0 5 := fun t => c8515 h _x9 _x6 _x15 _x4 h13 h5 h15 _x10 h6 t
  have h18 : ¬ p false 0 5 := fun t => c338 h t _x2 _x15 h16 _x8 h13
  exact c5 h h18 h17
theorem c12605 (_x18 : p false 3 6) (_x5 : p false 0 5) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x37 : p true 3 4) (_x9 : p false 1 4) (_x33 : p true 2 3) (_x4 : p false 0 4) (_x2 : p false 0 2) (_x10 : p false 1 5) (_x41 : p true 4 6) (_x8 : p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p false 4 5 := fun t => c602 h _x6 _x4 t _x10 _x8 _x18
  have h1 : ¬ p false 5 6 := fun t => c588 h _x5 _x4 _x9 _x8 _x18 t
  have h2 : ¬ p false 2 4 := fun t => c210 h _x6 _x2 t _x9 _x8 _x18
  have h3 : ¬ p false 3 5 := fun t => c590 h _x6 _x4 _x9 _x10 t _x18
  have h4 : p true 4 5 := Classical.byContradiction (fun t => c19 h h0 t)
  have h5 : p true 5 6 := Classical.byContradiction (fun t => c21 h h1 t)
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c13 h h2 t)
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c17 h h3 t)
  exact c3002 h h5 _x41 _x33 _x36 h4 h6 h7 _x37 _x35
theorem c12606 (_x38 : p true 3 5) (_x15 : ¬ p false 2 6) (_x16 : ¬ p false 3 4) (_x9 : p false 1 4) (_x4 : p false 0 4) (_x2 : p false 0 2) (_x10 : p false 1 5) (_x1 : p false 0 1) (_x20 : ¬ p false 4 6) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h3 : ¬ p false 2 3 := fun t => c12584 h t _x4 _x2 _x10 _x1 _x20 _x28 _x29 _x27
  have h4 : p true 2 3 := Classical.byContradiction (fun t => c12 h h3 t)
  have h5 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h6 : ¬ p false 2 5 := fun t => c12601 h t _x16 _x9 h3 _x4 _x2 _x10 _x1 _x20 _x28 h1 _x27
  have h7 : p true 2 5 := Classical.byContradiction (fun t => c14 h h6 t)
  have h8 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h9 : ¬ p false 0 3 := fun t => c4881 h _x4 t _x1 _x2
  have h10 : p true 0 3 := Classical.byContradiction (fun t => c3 h h9 t)
  have h11 : ¬ p true 0 5 := fun t => c689 h t h10 h5 h2 h8 h7
  have h12 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h11)
  have h13 : ¬ p false 3 6 := fun t => c12605 h t h12 h8 h7 h5 _x9 h4 _x4 _x2 _x10 h2 h1 h0
  have h14 : p true 3 6 := Classical.byContradiction (fun t => c18 h h13 t)
  have h15 : ¬ p true 0 4 := fun t => c12544 h _x38 h6 _x15 t _x2 _x1 _x20
  have h16 : ¬ p true 1 4 := fun t => c769 h t _x28 h7 _x38 h14 h2
  have h17 : ¬ p true 1 6 := fun t => c767 h t _x28 h7 _x38 h5 h2
  have h18 : ¬ p true 1 5 := fun t => c783 h t _x28 h8 h2 h5 _x38
  have h19 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h17)
  have h20 : p true 0 2 := Classical.byContradiction (fun t => c892 h t h15 h11 _x27 _x29 h16 h18 h17)
  have h21 : ¬ p true 4 5 := fun t => c665 h h10 h20 h8 h2 t _x38
  have h22 : ¬ p true 5 6 := fun t => c657 h h10 h20 h7 t h2 h5
  have h23 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h21)
  have h24 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h22)
  have h25 : ¬ p false 3 5 := fun t => c604 h h0 _x4 h23 t h1 h19
  have h26 : p false 2 4 := Classical.byContradiction (fun t => c2661 h _x15 _x9 h24 _x16 h6 h13 h25 h0 h23 t h9)
  exact c446 h h0 _x2 h26 h23 _x10 h19
theorem c12607 (_x2 : p false 0 2) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c12529 h t _x20 _x7 _x29 _x27)
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c12373 h t _x20 _x7 _x29 _x27)
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h6 : p false 0 4 := Classical.byContradiction (fun t => c12573 h t _x2 _x20 _x7 _x29 _x27)
  have h7 : ¬ p false 0 3 := fun t => c4881 h h6 t h1 _x2
  have h8 : p true 0 3 := Classical.byContradiction (fun t => c3 h h7 t)
  have h9 : ¬ p false 2 3 := fun t => c12584 h t h6 _x2 h0 h1 _x20 h3 _x29 _x27
  have h10 : p true 2 3 := Classical.byContradiction (fun t => c12 h h9 t)
  have h11 : p false 1 4 := Classical.byContradiction (fun t => c12594 h t _x2 _x20 _x7 _x29 _x27)
  have h12 : ¬ p false 3 4 := fun t => c12599 h t h11 h9 h6 _x2 h0 h1 _x20 _x7 h4 h5
  have h13 : p true 3 4 := Classical.byContradiction (fun t => c16 h h12 t)
  have h14 : ¬ p false 2 5 := fun t => c12601 h t h12 h11 h9 h6 _x2 h0 h1 _x20 h3 h4 _x27
  have h15 : p true 2 5 := Classical.byContradiction (fun t => c14 h h14 t)
  have h16 : ¬ p false 2 6 := fun t => c12604 h t h14 h11 h9 h6 _x2 h0 h1 _x20 _x7 h4 h5
  have h17 : p true 2 6 := Classical.byContradiction (fun t => c15 h h16 t)
  have h18 : ¬ p true 0 5 := fun t => c689 h t h8 h13 h2 h17 h15
  have h19 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h18)
  have h20 : ¬ p false 3 6 := fun t => c12605 h t h19 h17 h15 h13 h11 h10 h6 _x2 h0 h2 h4 h5
  have h21 : p true 3 6 := Classical.byContradiction (fun t => c18 h h20 t)
  have h22 : ¬ p true 3 5 := fun t => c12606 h t h16 h12 h11 h6 _x2 h0 h1 _x20 h3 _x29 _x27
  have h23 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h22)
  have h24 : ¬ p false 5 6 := fun t => c586 h h5 h6 h11 h4 h23 t
  have h25 : ¬ p false 2 4 := fun t => c90 h h19 _x2 t h11 h4 h23
  have h26 : p true 5 6 := Classical.byContradiction (fun t => c21 h h24 t)
  have h27 : p true 2 4 := Classical.byContradiction (fun t => c13 h h25 t)
  have h28 : p false 1 6 := Classical.byContradiction (fun t => c1562 h _x7 h9 h25 h14 t h20 _x20 h24)
  have h29 : ¬ p true 4 5 := fun t => c3012 h h21 h13 h10 h15 h26 h27 h17 h2 t
  have h30 : ¬ p false 4 5 := fun t => c604 h h5 h6 t h23 h4 h28
  exact c19 h h30 h29
theorem c12608 (_x14 : p false 2 5) (_x37 : ¬ p true 3 4) (_x30 : p true 1 4) (_x12 : p false 2 3) (_x25 : p true 0 4) (_x23 : p true 0 2) (_x10 : p false 1 5) (_x1 : p false 0 1) (_x41 : p true 4 6) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : ¬ p false 5 6 := fun t => c274 h _x6 _x1 h0 _x12 _x14 t
  have h2 : ¬ p false 3 6 := fun t => c286 h _x6 _x1 _x10 _x14 _x12 t
  have h3 : p true 5 6 := Classical.byContradiction (fun t => c21 h h1 t)
  have h4 : p true 3 6 := Classical.byContradiction (fun t => c18 h h2 t)
  have h5 : ¬ p true 1 5 := fun t => c437 h _x25 _x23 _x28 t h3 _x41
  have h6 : ¬ p true 0 5 := fun t => c433 h t _x23 _x28 _x30 _x41 h3
  have h7 : ¬ p true 0 3 := fun t => c197 h t _x23 _x28 _x30 _x41 h4
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h6)
  have h9 : ¬ p false 1 6 := fun t => c376 h _x6 h8 _x14 _x12 h0 t
  have h10 : p true 1 6 := Classical.byContradiction (fun t => c11 h h9 t)
  have h11 : ¬ p true 2 3 := fun t => c209 h _x25 _x23 t h4 h10 _x30
  have h12 : ¬ p true 4 5 := fun t => c441 h _x25 _x23 _x28 h10 h3 t
  have h13 : ¬ p true 2 5 := fun t => c457 h _x25 _x23 t h3 h10 _x30
  exact c1711 h h7 _x29 h11 _x37 h6 h5 h13 h12
theorem c12609 (_x15 : p false 2 6) (_x14 : ¬ p false 2 5) (_x16 : p false 3 4) (_x9 : ¬ p false 1 4) (_x12 : p false 2 3) (_x4 : ¬ p false 0 4) (_x10 : p false 1 5) (_x1 : p false 0 1) (_x20 : ¬ p false 4 6) (_x28 : p true 1 2) (_x8 : p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h3 : ¬ p false 3 5 := fun t => c290 h _x6 _x1 _x10 t _x12 _x15
  have h4 : ¬ p false 0 5 := fun t => c372 h _x6 t _x10 _x8 _x12 _x15
  have h5 : ¬ p false 2 4 := fun t => c158 h _x6 _x1 _x8 _x16 t _x15
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h h3 t)
  have h7 : p false 5 6 := Classical.byContradiction (fun t => c1778 h _x4 _x9 h5 _x20 h4 _x14 h3 t)
  have h8 : ¬ p true 0 3 := fun t => c129 h h2 t h6 h0 _x28 h1
  have h9 : ¬ p false 0 3 := fun t => c294 h t _x1 _x10 h7 _x15 _x12
  exact c3 h h9 h8
theorem c12610 (_x37 : ¬ p true 3 4) (_x9 : ¬ p false 1 4) (_x12 : p false 2 3) (_x4 : ¬ p false 0 4) (_x2 : ¬ p false 0 2) (_x10 : p false 1 5) (_x1 : p false 0 1) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h3 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h6 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h7 : ¬ p false 2 5 := fun t => c12608 h t _x37 h0 _x12 h1 h2 _x10 _x1 h3 h4 _x29 _x6
  have h8 : p true 2 5 := Classical.byContradiction (fun t => c14 h h7 t)
  have h9 : ¬ p false 2 6 := fun t => c12609 h t h7 h6 _x9 _x12 _x4 _x10 _x1 _x20 h4 h5 _x6
  have h10 : p false 4 5 := Classical.byContradiction (fun t => c1474 h _x2 _x7 h7 h9 _x4 _x9 t _x20)
  have h11 : ¬ p false 5 6 := fun t => c12521 h _x9 h9 h7 _x4 t _x2 _x1 _x20 _x7 h5 _x6
  have h12 : p true 5 6 := Classical.byContradiction (fun t => c21 h h11 t)
  have h13 : ¬ p true 0 5 := fun t => c433 h t h2 h4 h0 h3 h12
  have h14 : ¬ p true 1 6 := fun t => c457 h h1 h2 h8 h12 t h0
  have h15 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h13)
  have h16 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h14)
  exact c620 h _x6 h15 h10 h6 h5 h16
theorem c12611 (_x14 : p false 2 5) (_x37 : p true 3 4) (_x30 : p true 1 4) (_x12 : p false 2 3) (_x25 : p true 0 4) (_x23 : p true 0 2) (_x10 : p false 1 5) (_x1 : p false 0 1) (_x41 : p true 4 6) (_x28 : p true 1 2) (_x8 : p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p false 5 6 := fun t => c274 h _x6 _x1 _x8 _x12 _x14 t
  have h1 : ¬ p false 3 6 := fun t => c286 h _x6 _x1 _x10 _x14 _x12 t
  have h2 : p true 5 6 := Classical.byContradiction (fun t => c21 h h0 t)
  have h3 : p true 3 6 := Classical.byContradiction (fun t => c18 h h1 t)
  have h4 : ¬ p true 0 5 := fun t => c433 h t _x23 _x28 _x30 _x41 h2
  have h5 : ¬ p true 1 6 := fun t => c199 h _x25 _x23 _x28 t h3 _x37
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h4)
  have h7 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h5)
  exact c376 h _x6 h6 _x14 _x12 _x8 h7
theorem c12612 (_x15 : p false 2 6) (_x37 : p true 3 4) (_x30 : p true 1 4) (_x12 : p false 2 3) (_x23 : p true 0 2) (_x10 : p false 1 5) (_x1 : p false 0 1) (_x28 : p true 1 2) (_x8 : p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p false 3 5 := fun t => c290 h _x6 _x1 _x10 t _x12 _x15
  have h1 : ¬ p false 0 5 := fun t => c372 h _x6 t _x10 _x8 _x12 _x15
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h h0 t)
  have h3 : p true 0 5 := Classical.byContradiction (fun t => c5 h h1 t)
  exact c75 h h3 _x23 _x28 _x30 _x37 h2
theorem c12613 (_x9 : ¬ p false 1 4) (_x12 : p false 2 3) (_x4 : ¬ p false 0 4) (_x2 : ¬ p false 0 2) (_x10 : p false 1 5) (_x1 : p false 0 1) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h6 : p true 3 4 := Classical.byContradiction (fun t => c12610 h t _x9 _x12 _x4 _x2 _x10 _x1 _x20 _x7 _x29 _x6)
  have h7 : ¬ p false 2 5 := fun t => c12611 h t h6 h5 _x12 h0 h1 _x10 _x1 h2 h3 h4 _x6
  have h8 : p true 2 5 := Classical.byContradiction (fun t => c14 h h7 t)
  have h9 : ¬ p false 2 6 := fun t => c12612 h t h6 h5 _x12 h1 _x10 _x1 h3 h4 _x6
  have h10 : p false 4 5 := Classical.byContradiction (fun t => c1474 h _x2 _x7 h7 h9 _x4 _x9 t _x20)
  have h11 : p false 3 4 := Classical.byContradiction (fun t => c1475 h _x2 _x7 h7 h9 _x4 _x9 t _x20)
  have h12 : ¬ p false 5 6 := fun t => c12521 h _x9 h9 h7 _x4 t _x2 _x1 _x20 _x7 h4 _x6
  have h13 : ¬ p false 3 6 := fun t => c530 h _x6 _x1 _x10 h10 h11 t
  have h14 : p true 5 6 := Classical.byContradiction (fun t => c21 h h12 t)
  have h15 : p true 3 6 := Classical.byContradiction (fun t => c18 h h13 t)
  exact c775 h h5 h3 h8 h14 h15 h6
theorem c12614 (_x14 : p false 2 5) (_x16 : p false 3 4) (_x9 : p false 1 4) (_x12 : p false 2 3) (_x4 : ¬ p false 0 4) (_x2 : ¬ p false 0 2) (_x10 : p false 1 5) (_x1 : p false 0 1) (_x20 : ¬ p false 4 6) (_x28 : p true 1 2) (_x8 : p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p false 2 6 := fun t => c170 h _x6 _x1 _x9 _x16 _x12 t
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h3 : ¬ p false 5 6 := fun t => c274 h _x6 _x1 _x8 _x12 _x14 t
  have h4 : ¬ p false 3 6 := fun t => c286 h _x6 _x1 _x10 _x14 _x12 t
  have h5 : ¬ p false 0 5 := fun t => c50 h t _x1 _x9 _x16 _x12 _x14
  have h6 : p true 5 6 := Classical.byContradiction (fun t => c21 h h3 t)
  have h7 : p false 0 3 := Classical.byContradiction (fun t => c1112 h _x2 t _x4 h5 h0 h4 _x20 h3)
  have h8 : ¬ p false 1 6 := fun t => c358 h _x6 h7 _x12 _x14 _x10 t
  have h9 : ¬ p false 4 5 := fun t => c54 h h7 _x1 _x9 t _x14 _x12
  have h10 : p true 1 6 := Classical.byContradiction (fun t => c11 h h8 t)
  have h11 : p true 4 5 := Classical.byContradiction (fun t => c19 h h9 t)
  exact c441 h h1 h2 _x28 h10 h6 h11
theorem c12615 (_x38 : p true 3 5) (_x30 : ¬ p true 1 4) (_x32 : ¬ p true 1 6) (_x40 : p true 4 5) (_x22 : ¬ p true 0 1) (_x31 : ¬ p true 1 5) (_x42 : p true 5 6) (_x35 : p true 2 5) (_x36 : p true 2 6) (_x37 : ¬ p true 3 4) (_x25 : p true 0 4) (_x23 : p true 0 2) (_x41 : p true 4 6) : False := by
  have h0 : ¬ p true 0 3 := fun t => c693 h _x25 t _x38 _x35 _x36 _x41
  have h1 : ¬ p true 3 6 := fun t => c661 h _x25 _x23 _x36 t _x38 _x40
  have h2 : ¬ p true 2 3 := fun t => c629 h _x25 _x23 t _x38 _x42 _x41
  exact c1245 h _x22 _x30 _x31 _x32 h0 h2 _x37 h1
theorem c12616 (_x39 : ¬ p true 3 6) (_x38 : ¬ p true 3 5) (_x30 : ¬ p true 1 4) (_x32 : ¬ p true 1 6) (_x22 : ¬ p true 0 1) (_x31 : ¬ p true 1 5) (_x42 : p true 5 6) (_x35 : p true 2 5) (_x37 : ¬ p true 3 4) (_x25 : p true 0 4) (_x41 : p true 4 6) : False := by
  have h0 : p true 0 3 := Classical.byContradiction (fun t => c1243 h _x22 _x30 _x31 _x32 t _x37 _x38 _x39)
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c1242 h _x22 _x30 _x31 _x32 t _x37 _x38 _x39)
  exact c677 h _x25 h0 h1 _x35 _x42 _x41
theorem c12617 (_x18 : p false 3 6) (_x42 : p true 5 6) (_x35 : p true 2 5) (_x37 : ¬ p true 3 4) (_x9 : p false 1 4) (_x12 : p false 2 3) (_x25 : p true 0 4) (_x23 : p true 0 2) (_x10 : p false 1 5) (_x1 : p false 0 1) (_x41 : p true 4 6) (_x28 : p true 1 2) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p true 0 1 := fun t => c389 h _x25 t _x28 _x35 _x42 _x41
  have h1 : ¬ p true 1 5 := fun t => c437 h _x25 _x23 _x28 t _x42 _x41
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h3 : ¬ p false 2 6 := fun t => c170 h _x6 _x1 _x9 h2 _x12 t
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c15 h h3 t)
  have h5 : ¬ p false 2 4 := fun t => c166 h _x6 _x1 _x9 t _x12 _x18
  have h6 : ¬ p false 4 5 := fun t => c530 h _x6 _x1 _x10 t h2 _x18
  have h7 : ¬ p false 0 5 := fun t => c612 h _x6 t _x10 _x9 h2 _x18
  have h8 : p true 2 4 := Classical.byContradiction (fun t => c13 h h5 t)
  have h9 : p true 4 5 := Classical.byContradiction (fun t => c19 h h6 t)
  have h10 : p true 0 5 := Classical.byContradiction (fun t => c5 h h7 t)
  have h11 : ¬ p true 1 6 := fun t => c477 h h10 _x25 h8 _x28 t _x42
  have h12 : ¬ p true 1 4 := fun t => c433 h h10 _x23 _x28 t _x41 _x42
  have h13 : ¬ p true 3 5 := fun t => c12615 h t h12 h11 h9 h0 h1 _x42 _x35 h4 _x37 _x25 _x23 _x41
  have h14 : p true 3 6 := Classical.byContradiction (fun t => c12616 h t h13 h12 h11 h0 h1 _x42 _x35 _x37 _x25 _x41)
  have h15 : ¬ p true 0 3 := fun t => c703 h h10 t h14 _x41 h8 _x35
  have h16 : ¬ p true 2 3 := fun t => c709 h h10 _x25 h8 t h14 _x42
  exact c1246 h h0 h12 h1 h11 h15 h16 _x37 h13
theorem c12618 (_x40 : p true 4 5) (_x39 : p true 3 6) (_x42 : p true 5 6) (_x35 : p true 2 5) (_x37 : ¬ p true 3 4) (_x9 : p false 1 4) (_x25 : p true 0 4) (_x23 : p true 0 2) (_x41 : p true 4 6) (_x28 : p true 1 2) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p true 3 5 := fun t => c649 h _x25 _x23 _x35 t _x39 _x41
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h0)
  have h2 : ¬ p true 0 1 := fun t => c389 h _x25 t _x28 _x35 _x42 _x41
  have h3 : ¬ p true 1 5 := fun t => c437 h _x25 _x23 _x28 t _x42 _x41
  have h4 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h5 : ¬ p true 1 6 := fun t => c441 h _x25 _x23 _x28 t _x42 _x40
  have h6 : ¬ p true 0 3 := fun t => c653 h t _x23 _x35 _x40 _x41 _x39
  have h7 : ¬ p true 2 3 := fun t => c633 h _x25 _x23 t _x39 _x42 _x40
  have h8 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h5)
  have h9 : p true 1 4 := Classical.byContradiction (fun t => c1246 h h2 t h3 h5 h6 h7 _x37 h0)
  have h10 : ¬ p false 0 5 := fun t => c616 h _x6 t h1 h4 _x9 h8
  have h11 : ¬ p true 0 5 := fun t => c433 h t _x23 _x28 h9 _x41 _x42
  exact c5 h h10 h11
theorem c12619 (_x5 : ¬ p false 0 5) (_x19 : p false 4 5) (_x18 : ¬ p false 3 6) (_x21 : ¬ p false 5 6) (_x35 : p true 2 5) (_x15 : ¬ p false 2 6) (_x9 : p false 1 4) (_x4 : ¬ p false 0 4) (_x2 : ¬ p false 0 2) (_x20 : ¬ p false 4 6) (_x28 : p true 1 2) (_x6 : p false 0 6) : False := by
  have h0 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h3 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h4 : ¬ p true 3 5 := fun t => c649 h h1 h2 _x35 t h3 h0
  have h5 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h4)
  have h6 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h7 : p false 0 3 := Classical.byContradiction (fun t => c1112 h _x2 t _x4 _x5 _x15 _x18 _x20 _x21)
  have h8 : ¬ p true 1 6 := fun t => c487 h h6 h1 h0 t _x28 _x35
  have h9 : ¬ p false 1 6 := fun t => c574 h _x6 h7 h5 _x19 _x9 t
  exact c11 h h9 h8
theorem c12620 (_x21 : ¬ p false 5 6) (_x37 : ¬ p true 3 4) (_x9 : p false 1 4) (_x12 : p false 2 3) (_x4 : ¬ p false 0 4) (_x2 : ¬ p false 0 2) (_x10 : p false 1 5) (_x1 : p false 0 1) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x8 : p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h2 : ¬ p false 2 5 := fun t => c12614 h t h1 _x9 _x12 _x4 _x2 _x10 _x1 _x20 h0 _x8 _x6
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h h2 t)
  have h4 : ¬ p false 2 6 := fun t => c170 h _x6 _x1 _x9 h1 _x12 t
  have h5 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h6 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h7 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h8 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h9 : ¬ p false 3 6 := fun t => c12617 h t h8 h3 _x37 _x9 _x12 h5 h6 _x10 _x1 h7 h0 _x6
  have h10 : p true 3 6 := Classical.byContradiction (fun t => c18 h h9 t)
  have h11 : ¬ p true 4 5 := fun t => c12618 h t h10 h8 h3 _x37 _x9 h5 h6 h7 h0 _x6
  have h12 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h11)
  have h13 : p false 0 5 := Classical.byContradiction (fun t => c12619 h t h12 h9 _x21 h3 h4 _x9 _x4 _x2 _x20 h0 _x6)
  have h14 : ¬ p false 1 6 := fun t => c620 h _x6 h13 h12 h1 _x8 t
  have h15 : ¬ p false 2 4 := fun t => c34 h h13 _x1 _x8 _x12 t h12
  exact c1572 h _x2 _x7 h15 h2 h14 h9 _x20 _x21
theorem c12621 (_x37 : ¬ p true 3 4) (_x9 : p false 1 4) (_x12 : p false 2 3) (_x4 : ¬ p false 0 4) (_x2 : ¬ p false 0 2) (_x10 : p false 1 5) (_x1 : p false 0 1) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x8 : p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h4 : ¬ p false 2 6 := fun t => c170 h _x6 _x1 _x9 h3 _x12 t
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c15 h h4 t)
  have h6 : ¬ p false 2 5 := fun t => c12614 h t h3 _x9 _x12 _x4 _x2 _x10 _x1 _x20 h2 _x8 _x6
  have h7 : p true 2 5 := Classical.byContradiction (fun t => c14 h h6 t)
  have h8 : p false 5 6 := Classical.byContradiction (fun t => c12620 h t _x37 _x9 _x12 _x4 _x2 _x10 _x1 _x20 _x7 _x8 _x6)
  have h9 : ¬ p false 0 3 := fun t => c562 h _x6 t h3 _x9 _x10 h8
  have h10 : ¬ p false 3 5 := fun t => c514 h _x6 _x1 _x9 h3 t h8
  have h11 : p true 0 3 := Classical.byContradiction (fun t => c3 h h9 t)
  have h12 : p true 3 5 := Classical.byContradiction (fun t => c17 h h10 t)
  exact c693 h h0 h11 h12 h7 h5 h1
theorem c12622 (_x14 : p false 2 5) (_x37 : p true 3 4) (_x9 : p false 1 4) (_x12 : p false 2 3) (_x4 : ¬ p false 0 4) (_x2 : ¬ p false 0 2) (_x10 : p false 1 5) (_x1 : p false 0 1) (_x20 : ¬ p false 4 6) (_x28 : p true 1 2) (_x8 : p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h3 : ¬ p false 5 6 := fun t => c274 h _x6 _x1 _x8 _x12 _x14 t
  have h4 : ¬ p false 3 6 := fun t => c286 h _x6 _x1 _x10 _x14 _x12 t
  have h5 : p true 5 6 := Classical.byContradiction (fun t => c21 h h3 t)
  have h6 : p true 3 6 := Classical.byContradiction (fun t => c18 h h4 t)
  have h7 : ¬ p true 1 6 := fun t => c199 h h0 h1 _x28 t h6 _x37
  have h8 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h7)
  have h9 : ¬ p false 0 3 := fun t => c358 h _x6 t _x12 _x14 _x10 h8
  have h10 : ¬ p false 0 5 := fun t => c376 h _x6 t _x14 _x12 _x8 h8
  have h11 : p true 0 5 := Classical.byContradiction (fun t => c5 h h10 t)
  have h12 : p false 2 6 := Classical.byContradiction (fun t => c1112 h _x2 h9 _x4 h10 t h4 _x20 h3)
  have h13 : ¬ p true 2 4 := fun t => c637 h h11 h1 t _x37 h6 h5
  have h14 : ¬ p false 3 5 := fun t => c290 h _x6 _x1 _x10 t _x12 h12
  have h15 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h13)
  have h16 : p true 3 5 := Classical.byContradiction (fun t => c17 h h14 t)
  exact c8645 h h12 _x6 h16 _x1 _x9 h15 h5 _x12 _x10 h2
theorem c12623 (_x15 : p false 2 6) (_x13 : ¬ p false 2 4) (_x21 : ¬ p false 5 6) (_x14 : ¬ p false 2 5) (_x9 : p false 1 4) (_x12 : p false 2 3) (_x4 : ¬ p false 0 4) (_x10 : p false 1 5) (_x1 : p false 0 1) (_x20 : ¬ p false 4 6) (_x8 : p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p false 3 5 := fun t => c290 h _x6 _x1 _x10 t _x12 _x15
  have h1 : ¬ p false 0 5 := fun t => c372 h _x6 t _x10 _x8 _x12 _x15
  have h2 : ¬ p false 3 4 := fun t => c170 h _x6 _x1 _x9 t _x12 _x15
  exact c1768 h _x4 _x13 h2 _x20 h1 _x14 h0 _x21
theorem c12624 (_x21 : ¬ p false 5 6) (_x9 : p false 1 4) (_x12 : p false 2 3) (_x4 : ¬ p false 0 4) (_x2 : ¬ p false 0 2) (_x10 : p false 1 5) (_x1 : p false 0 1) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x8 : p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c12621 h t _x9 _x12 _x4 _x2 _x10 _x1 _x20 _x7 _x8 _x6)
  have h2 : ¬ p false 2 5 := fun t => c12622 h t h1 _x9 _x12 _x4 _x2 _x10 _x1 _x20 h0 _x8 _x6
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h h2 t)
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h5 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h6 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h7 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h8 : ¬ p true 1 5 := fun t => c437 h h4 h5 h0 t h7 h6
  have h9 : ¬ p true 3 6 := fun t => c655 h h4 h5 h3 h7 t h1
  have h10 : ¬ p true 0 3 := fun t => c657 h t h5 h3 h7 h6 h1
  have h11 : ¬ p true 0 1 := fun t => c389 h h4 t h0 h3 h7 h6
  have h12 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h9)
  have h13 : ¬ p false 2 4 := fun t => c166 h _x6 _x1 _x9 t _x12 h12
  have h14 : p true 2 4 := Classical.byContradiction (fun t => c13 h h13 t)
  have h15 : ¬ p false 2 6 := fun t => c12623 h t h13 _x21 h2 _x9 _x12 _x4 _x10 _x1 _x20 _x8 _x6
  have h16 : p true 2 6 := Classical.byContradiction (fun t => c15 h h15 t)
  have h17 : ¬ p true 3 5 := fun t => c667 h h4 h5 h16 h7 t h1
  have h18 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h17)
  have h19 : ¬ p false 4 5 := fun t => c518 h _x6 _x1 _x9 t h18 h12
  have h20 : p true 4 5 := Classical.byContradiction (fun t => c19 h h19 t)
  have h21 : p false 3 4 := Classical.byContradiction (fun t => c1473 h _x2 _x7 h2 h15 _x4 t h19 _x20)
  have h22 : ¬ p true 1 6 := fun t => c441 h h4 h5 h0 t h7 h20
  have h23 : ¬ p false 0 5 := fun t => c612 h _x6 t _x10 _x9 h21 h12
  have h24 : ¬ p true 2 3 := fun t => c7038 h _x9 h9 h5 h12 h14 h0 h10 t _x10 h21 h6 _x1 h17 _x6
  have h25 : p true 0 5 := Classical.byContradiction (fun t => c5 h h23 t)
  have h26 : p true 1 4 := Classical.byContradiction (fun t => c1244 h h11 t h8 h22 h10 h24 h17 h9)
  exact c433 h h25 h5 h0 h26 h6 h7
theorem c12625 (_x15 : p false 2 6) (_x21 : p false 5 6) (_x35 : p true 2 5) (_x37 : p true 3 4) (_x12 : p false 2 3) (_x25 : p true 0 4) (_x23 : p true 0 2) (_x10 : p false 1 5) (_x1 : p false 0 1) (_x41 : p true 4 6) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h2 : ¬ p false 3 5 := fun t => c290 h h1 _x1 _x10 t _x12 _x15
  have h3 : ¬ p true 1 4 := fun t => c12612 h _x15 _x37 t _x12 _x23 _x10 _x1 _x28 h0 h1
  have h4 : ¬ p false 0 3 := fun t => c294 h t _x1 _x10 _x21 _x15 _x12
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17 h h2 t)
  have h6 : p true 0 3 := Classical.byContradiction (fun t => c3 h h4 t)
  have h7 : ¬ p true 2 6 := fun t => c693 h _x25 h6 h5 _x35 t _x41
  have h8 : ¬ p true 1 5 := fun t => c79 h _x25 _x23 _x28 t h5 _x37
  have h9 : ¬ p true 0 1 := fun t => c31 h _x25 t _x28 _x35 h5 _x37
  have h10 : ¬ p true 3 6 := fun t => c649 h _x25 _x23 _x35 h5 t _x41
  have h11 : ¬ p true 5 6 := fun t => c657 h h6 _x23 _x35 t _x41 _x37
  exact c1395 h h9 _x29 h3 h8 _x27 h7 h10 h11
theorem c12626 (_x16 : p false 3 4) (_x36 : p true 2 6) (_x21 : p false 5 6) (_x35 : p true 2 5) (_x9 : p false 1 4) (_x25 : p true 0 4) (_x10 : p false 1 5) (_x1 : p false 0 1) (_x41 : p true 4 6) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p false 0 3 := fun t => c562 h _x6 t _x16 _x9 _x10 _x21
  have h1 : ¬ p false 3 5 := fun t => c514 h _x6 _x1 _x9 _x16 t _x21
  have h2 : p true 0 3 := Classical.byContradiction (fun t => c3 h h0 t)
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h h1 t)
  exact c693 h _x25 h2 h3 _x35 _x36 _x41
theorem c12627 (_x12 : p false 2 3) (_x4 : ¬ p false 0 4) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h1 : ¬ p false 0 2 := fun t => c12607 h t _x20 _x7 _x29 _x27
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h h1 t)
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c12529 h t _x20 _x7 _x29 _x27)
  have h4 : p false 0 1 := Classical.byContradiction (fun t => c12373 h t _x20 _x7 _x29 _x27)
  have h5 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h9 : p false 1 4 := Classical.byContradiction (fun t => c12613 h t _x12 _x4 h1 h3 h4 _x20 _x7 _x29 h8)
  have h10 : p true 3 4 := Classical.byContradiction (fun t => c12621 h t h9 _x12 _x4 h1 h3 h4 _x20 _x7 h7 h8)
  have h11 : ¬ p false 2 5 := fun t => c12622 h t h10 h9 _x12 _x4 h1 h3 h4 _x20 h6 h7 h8
  have h12 : p true 2 5 := Classical.byContradiction (fun t => c14 h h11 t)
  have h13 : p false 5 6 := Classical.byContradiction (fun t => c12624 h t h9 _x12 _x4 h1 h3 h4 _x20 _x7 h7 h8)
  have h14 : ¬ p false 2 6 := fun t => c12625 h t h13 h12 h10 _x12 h0 h2 h3 h4 h5 h6 _x29 _x27
  have h15 : p true 2 6 := Classical.byContradiction (fun t => c15 h h14 t)
  have h16 : ¬ p false 3 4 := fun t => c12626 h t h15 h13 h12 h9 h0 h3 h4 h5 h8
  have h17 : p false 4 5 := Classical.byContradiction (fun t => c1473 h h1 _x7 h11 h14 _x4 h16 t _x20)
  have h18 : ¬ p false 0 3 := fun t => c550 h h8 t h7 h9 h17 h13
  have h19 : p true 0 3 := Classical.byContradiction (fun t => c3 h h18 t)
  have h20 : ¬ p true 5 6 := fun t => c657 h h19 h2 h12 t h5 h10
  have h21 : ¬ p true 0 5 := fun t => c689 h t h19 h10 h5 h15 h12
  have h22 : ¬ p true 1 6 := fun t => c201 h h19 h2 h6 t h5 h10
  have h23 : ¬ p true 3 5 := fun t => c693 h h0 h19 t h12 h15 h5
  have h24 : ¬ p true 0 1 := fun t => c153 h h19 t h6 h15 h5 h10
  have h25 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h21)
  have h26 : ¬ p false 3 6 := fun t => c618 h h8 h25 h17 h9 h7 t
  have h27 : p true 3 6 := Classical.byContradiction (fun t => c18 h h26 t)
  have h28 : ¬ p true 1 4 := fun t => c197 h h19 h2 h6 t h5 h27
  have h29 : ¬ p true 4 5 := fun t => c701 h h0 h19 h27 h15 h12 t
  exact c1343 h h24 _x29 h28 h22 h21 h23 h29 h20
theorem c12628 (_x15 : ¬ p false 2 6) (_x16 : p false 3 4) (_x9 : ¬ p false 1 4) (_x12 : ¬ p false 2 3) (_x4 : ¬ p false 0 4) (_x2 : ¬ p false 0 2) (_x10 : p false 1 5) (_x1 : p false 0 1) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x6 : p false 0 6) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c1479 h _x2 _x7 _x12 _x15 _x4 _x9 t _x20)
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c12550 h t h1 _x9 _x16 _x12 h0 _x10 _x1 _x20 _x7 _x6)
  exact c530 h _x6 _x1 _x10 h2 _x16 h3
theorem c12629 (_x14 : p false 2 5) (_x15 : p false 2 6) (_x16 : p false 3 4) (_x9 : ¬ p false 1 4) (_x12 : ¬ p false 2 3) (_x4 : ¬ p false 0 4) (_x23 : p true 0 2) (_x10 : p false 1 5) (_x1 : p false 0 1) (_x20 : ¬ p false 4 6) (_x28 : p true 1 2) (_x8 : p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p false 2 4 := fun t => c158 h _x6 _x1 _x8 _x16 t _x15
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h2 : ¬ p false 3 5 := fun t => c278 h _x6 _x1 _x8 t _x14 _x15
  have h3 : ¬ p false 0 3 := fun t => c350 h _x6 t _x8 _x10 _x14 _x15
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h h2 t)
  have h5 : p true 0 3 := Classical.byContradiction (fun t => c3 h h3 t)
  have h6 : p false 3 6 := Classical.byContradiction (fun t => c1620 h h3 _x12 h2 t _x4 _x9 h0 _x20)
  have h7 : ¬ p true 4 5 := fun t => c77 h h5 _x23 _x28 h1 t h4
  have h8 : ¬ p false 4 5 := fun t => c530 h _x6 _x1 _x10 t _x16 h6
  exact c19 h h8 h7
theorem c12630 (_x16 : p false 3 4) (_x9 : ¬ p false 1 4) (_x12 : ¬ p false 2 3) (_x4 : ¬ p false 0 4) (_x2 : ¬ p false 0 2) (_x10 : p false 1 5) (_x1 : p false 0 1) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x8 : p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h3 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c12628 h t _x16 _x9 _x12 _x4 _x2 _x10 _x1 _x20 _x7 _x6)
  have h6 : ¬ p false 2 5 := fun t => c12629 h t h5 _x16 _x9 _x12 _x4 h2 _x10 _x1 _x20 h4 _x8 _x6
  have h7 : p true 2 5 := Classical.byContradiction (fun t => c14 h h6 t)
  have h8 : ¬ p false 5 6 := fun t => c12512 h _x9 _x12 h6 _x4 t _x2 _x1 _x20 _x7 _x8 _x6
  have h9 : p false 4 5 := Classical.byContradiction (fun t => c1484 h _x2 _x7 _x12 h6 _x4 _x9 t _x20)
  have h10 : p true 5 6 := Classical.byContradiction (fun t => c21 h h8 t)
  have h11 : ¬ p false 3 6 := fun t => c530 h _x6 _x1 _x10 h9 _x16 t
  have h12 : ¬ p true 0 3 := fun t => c677 h h1 t h0 h7 h10 h3
  exact c7057 h _x12 _x9 _x7 h11 _x6 h12 _x10 _x16 _x20 _x1
theorem c12631 (_x9 : ¬ p false 1 4) (_x12 : ¬ p false 2 3) (_x4 : ¬ p false 0 4) (_x2 : ¬ p false 0 2) (_x10 : p false 1 5) (_x1 : p false 0 1) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x8 : p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h4 : ¬ p false 3 4 := fun t => c12630 h t _x9 _x12 _x4 _x2 _x10 _x1 _x20 _x7 _x8 _x6
  have h5 : p true 3 4 := Classical.byContradiction (fun t => c16 h h4 t)
  have h6 : p false 2 6 := Classical.byContradiction (fun t => c1480 h _x2 _x7 _x12 t _x4 _x9 h4 _x20)
  have h7 : p false 2 5 := Classical.byContradiction (fun t => c1485 h _x2 _x7 _x12 t _x4 _x9 h4 _x20)
  have h8 : ¬ p false 3 5 := fun t => c278 h _x6 _x1 _x8 t h7 h6
  have h9 : ¬ p false 0 3 := fun t => c350 h _x6 t _x8 _x10 h7 h6
  have h10 : p true 3 5 := Classical.byContradiction (fun t => c17 h h8 t)
  have h11 : p true 0 3 := Classical.byContradiction (fun t => c3 h h9 t)
  have h12 : ¬ p true 0 5 := fun t => c75 h t h0 h2 h3 h5 h10
  have h13 : ¬ p true 3 6 := fun t => c197 h h11 h0 h2 h3 h1 t
  have h14 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h12)
  have h15 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h13)
  exact c282 h h14 _x1 _x8 h15 h6 h7
theorem c12632 (_x15 : p false 2 6) (_x14 : p false 2 5) (_x16 : p false 3 4) (_x9 : p false 1 4) (_x12 : ¬ p false 2 3) (_x4 : ¬ p false 0 4) (_x10 : p false 1 5) (_x1 : p false 0 1) (_x20 : ¬ p false 4 6) (_x8 : p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p false 3 5 := fun t => c278 h _x6 _x1 _x8 t _x14 _x15
  have h1 : ¬ p false 4 5 := fun t => c398 h _x6 _x1 _x9 t _x14 _x15
  have h2 : ¬ p false 0 3 := fun t => c350 h _x6 t _x8 _x10 _x14 _x15
  have h3 : ¬ p false 2 4 := fun t => c158 h _x6 _x1 _x8 _x16 t _x15
  have h4 : ¬ p false 3 6 := fun t => c840 h _x10 _x9 _x16 t _x15 _x14
  exact c1618 h h2 _x12 h0 h4 _x4 h3 h1 _x20
theorem c12633 (_x18 : p false 3 6) (_x36 : p true 2 6) (_x14 : p false 2 5) (_x16 : p false 3 4) (_x9 : p false 1 4) (_x33 : p true 2 3) (_x25 : p true 0 4) (_x23 : p true 0 2) (_x10 : p false 1 5) (_x1 : p false 0 1) (_x41 : p true 4 6) (_x28 : p true 1 2) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p false 4 5 := fun t => c530 h _x6 _x1 _x10 t _x16 _x18
  have h1 : ¬ p false 0 5 := fun t => c612 h _x6 t _x10 _x9 _x16 _x18
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c19 h h0 t)
  have h3 : p true 0 5 := Classical.byContradiction (fun t => c5 h h1 t)
  have h4 : ¬ p true 1 6 := fun t => c439 h h3 _x23 _x28 t _x41 h2
  have h5 : ¬ p true 3 6 := fun t => c631 h h3 _x23 _x33 t _x41 h2
  have h6 : ¬ p true 3 5 := fun t => c727 h h3 _x25 _x41 _x36 _x33 t
  have h7 : ¬ p true 0 3 := fun t => c679 h h3 t _x33 _x36 _x41 h2
  have h8 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h4)
  have h9 : ¬ p true 2 4 := fun t => c7038 h _x9 h5 _x23 _x18 t _x28 h7 _x33 _x10 _x16 _x41 _x1 h6 _x6
  have h10 : ¬ p false 2 4 := fun t => c852 h h8 _x10 _x14 t _x16 _x18
  exact c13 h h10 h9
theorem c12634 (_x3 : p false 0 3) (_x19 : p false 4 5) (_x17 : p false 3 5) (_x21 : ¬ p false 5 6) (_x18 : ¬ p false 3 6) (_x14 : p false 2 5) (_x16 : p false 3 4) (_x9 : p false 1 4) (_x12 : ¬ p false 2 3) (_x2 : ¬ p false 0 2) (_x10 : p false 1 5) (_x1 : p false 0 1) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p false 2 4 := fun t => c60 h _x3 _x1 _x10 _x14 t _x16
  have h1 : ¬ p false 1 6 := fun t => c574 h _x6 _x3 _x17 _x19 _x9 t
  exact c1582 h _x2 _x7 _x12 h0 h1 _x18 _x20 _x21
theorem c12635 (_x21 : ¬ p false 5 6) (_x15 : ¬ p false 2 6) (_x14 : p false 2 5) (_x16 : p false 3 4) (_x9 : p false 1 4) (_x12 : ¬ p false 2 3) (_x4 : ¬ p false 0 4) (_x2 : ¬ p false 0 2) (_x10 : p false 1 5) (_x1 : p false 0 1) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x6 : p false 0 6) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h3 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h4 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h6 : ¬ p false 3 6 := fun t => c12633 h t h5 _x14 _x16 _x9 h4 h3 h2 _x10 _x1 h1 h0 _x6
  have h7 : p true 3 6 := Classical.byContradiction (fun t => c18 h h6 t)
  have h8 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h9 : ¬ p true 3 5 := fun t => c629 h h3 h2 h4 t h8 h1
  have h10 : ¬ p true 4 5 := fun t => c633 h h3 h2 h4 h7 h8 t
  have h11 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h9)
  have h12 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h10)
  have h13 : ¬ p false 0 3 := fun t => c12634 h t h12 h11 _x21 h6 _x14 _x16 _x9 _x12 _x2 _x10 _x1 _x20 _x7 _x6
  have h14 : p true 0 3 := Classical.byContradiction (fun t => c3 h h13 t)
  have h15 : p false 0 5 := Classical.byContradiction (fun t => c1112 h _x2 h13 _x4 t _x15 h6 _x20 _x21)
  have h16 : ¬ p true 1 6 := fun t => c237 h h3 h14 h4 h0 t h1
  have h17 : ¬ p false 1 6 := fun t => c616 h _x6 h15 h11 _x16 _x9 t
  exact c11 h h17 h16
theorem c12636 (_x14 : p false 2 5) (_x16 : p false 3 4) (_x12 : ¬ p false 2 3) (_x4 : ¬ p false 0 4) (_x2 : ¬ p false 0 2) (_x10 : p false 1 5) (_x1 : p false 0 1) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x8 : p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p false 1 4 := Classical.byContradiction (fun t => c12631 h t _x12 _x4 _x2 _x10 _x1 _x20 _x7 _x8 _x6)
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h6 : ¬ p false 2 6 := fun t => c12632 h t _x14 _x16 h0 _x12 _x4 _x10 _x1 _x20 _x8 _x6
  have h7 : p true 2 6 := Classical.byContradiction (fun t => c15 h h6 t)
  have h8 : ¬ p false 3 6 := fun t => c12633 h t h7 _x14 _x16 h0 h1 h2 h3 _x10 _x1 h4 h5 _x6
  have h9 : p false 5 6 := Classical.byContradiction (fun t => c12635 h t h6 _x14 _x16 h0 _x12 _x4 _x2 _x10 _x1 _x20 _x7 _x6)
  have h10 : ¬ p false 2 4 := fun t => c394 h _x6 _x1 h0 t _x14 h9
  have h11 : ¬ p false 0 3 := fun t => c562 h _x6 t _x16 h0 _x10 h9
  have h12 : ¬ p false 4 5 := fun t => c502 h _x6 _x1 _x8 _x16 t h9
  have h13 : ¬ p false 3 5 := fun t => c514 h _x6 _x1 h0 _x16 t h9
  exact c1618 h h11 _x12 h13 h8 _x4 h10 h12 _x20
theorem c12637 (_x42 : p true 5 6) (_x32 : ¬ p true 1 6) (_x26 : p true 0 5) (_x34 : p true 2 4) (_x35 : p true 2 5) (_x37 : ¬ p true 3 4) (_x33 : p true 2 3) (_x25 : p true 0 4) (_x23 : p true 0 2) (_x41 : p true 4 6) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 3 6 := fun t => c729 h _x26 _x25 _x41 t _x33 _x35
  have h1 : ¬ p true 1 5 := fun t => c437 h _x25 _x23 _x28 t _x42 _x41
  have h2 : ¬ p true 3 5 := fun t => c629 h _x25 _x23 _x33 t _x42 _x41
  have h3 : ¬ p true 0 1 := fun t => c385 h _x26 t _x28 _x34 _x41 _x42
  have h4 : ¬ p true 1 4 := fun t => c433 h _x26 _x23 _x28 t _x41 _x42
  exact c12616 h h0 h2 h4 _x32 h3 h1 _x42 _x35 _x37 _x25 _x41
theorem c12638 (_x18 : p false 3 6) (_x34 : p true 2 4) (_x35 : p true 2 5) (_x37 : ¬ p true 3 4) (_x9 : p false 1 4) (_x33 : p true 2 3) (_x25 : p true 0 4) (_x23 : p true 0 2) (_x10 : p false 1 5) (_x1 : p false 0 1) (_x41 : p true 4 6) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h2 : ¬ p false 4 5 := fun t => c530 h h1 _x1 _x10 t h0 _x18
  have h3 : ¬ p false 0 5 := fun t => c612 h h1 t _x10 _x9 h0 _x18
  have h4 : p true 4 5 := Classical.byContradiction (fun t => c19 h h2 t)
  have h5 : p true 0 5 := Classical.byContradiction (fun t => c5 h h3 t)
  have h6 : ¬ p true 1 6 := fun t => c439 h h5 _x23 _x28 t _x41 h4
  have h7 : ¬ p true 3 6 := fun t => c729 h h5 _x25 _x41 t _x33 _x35
  have h8 : ¬ p true 5 6 := fun t => c12637 h t h6 h5 _x34 _x35 _x37 _x33 _x25 _x23 _x41 _x28
  have h9 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h8)
  have h10 : ¬ p false 0 3 := fun t => c562 h h1 t h0 _x9 _x10 h9
  have h11 : ¬ p false 3 5 := fun t => c514 h h1 _x1 _x9 h0 t h9
  have h12 : ¬ p true 2 6 := fun t => c12626 h h0 t h9 _x35 _x9 _x25 _x10 _x1 _x41 h1
  have h13 : p true 0 3 := Classical.byContradiction (fun t => c3 h h10 t)
  have h14 : p true 3 5 := Classical.byContradiction (fun t => c17 h h11 t)
  have h15 : ¬ p true 1 5 := fun t => c127 h _x25 h13 h14 t _x28 _x34
  have h16 : ¬ p true 1 4 := fun t => c115 h h5 h13 _x33 _x28 t h4
  have h17 : ¬ p true 0 1 := fun t => c25 h _x25 t _x28 _x33 h14 h4
  exact c1395 h h17 _x29 h16 h15 _x27 h12 h7 h8
theorem c12639 (_x18 : ¬ p false 3 6) (_x14 : ¬ p false 2 5) (_x16 : p false 3 4) (_x9 : p false 1 4) (_x12 : ¬ p false 2 3) (_x25 : p true 0 4) (_x2 : ¬ p false 0 2) (_x1 : p false 0 1) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x6 : p false 0 6) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h3 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h4 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h5 : ¬ p true 3 5 := fun t => c649 h _x25 h2 h0 t h4 h3
  have h6 : ¬ p true 0 5 := fun t => c729 h t _x25 h3 h4 h1 h0
  have h7 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h5)
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h6)
  have h9 : ¬ p false 5 6 := fun t => c514 h _x6 _x1 _x9 _x16 h7 t
  have h10 : ¬ p false 1 6 := fun t => c616 h _x6 h8 h7 _x16 _x9 t
  exact c1577 h _x2 _x7 _x12 _x14 h10 _x18 _x20 h9
theorem c12640 (_x37 : ¬ p true 3 4) (_x4 : ¬ p false 0 4) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c12373 h t _x20 _x7 _x29 _x27)
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c12529 h t _x20 _x7 _x29 _x27)
  have h4 : ¬ p false 0 2 := fun t => c12607 h t _x20 _x7 _x29 _x27
  have h5 : ¬ p false 2 3 := fun t => c12627 h t _x4 _x20 _x7 _x29 _x27
  have h6 : p false 1 4 := Classical.byContradiction (fun t => c12631 h t h5 _x4 h4 h3 h2 _x20 _x7 h1 h0)
  have h7 : p true 2 3 := Classical.byContradiction (fun t => c12 h h5 t)
  have h8 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h9 : p true 0 2 := Classical.byContradiction (fun t => c2 h h4 t)
  have h10 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h11 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h12 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h13 : ¬ p false 2 5 := fun t => c12636 h t h12 h5 _x4 h4 h3 h2 _x20 _x7 h1 h0
  have h14 : p true 2 5 := Classical.byContradiction (fun t => c14 h h13 t)
  have h15 : p false 3 6 := Classical.byContradiction (fun t => c12639 h t h13 h12 h6 h5 h8 h4 h2 _x20 _x7 h0)
  have h16 : ¬ p false 4 5 := fun t => c530 h h0 h2 h3 t h12 h15
  have h17 : ¬ p false 0 5 := fun t => c612 h h0 t h3 h6 h12 h15
  have h18 : ¬ p true 2 4 := fun t => c12638 h h15 t h14 _x37 h6 h7 h8 h9 h3 h2 h10 h11 _x29 _x27
  have h19 : p true 4 5 := Classical.byContradiction (fun t => c19 h h16 t)
  have h20 : p true 0 5 := Classical.byContradiction (fun t => c5 h h17 t)
  have h21 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h18)
  have h22 : ¬ p true 1 6 := fun t => c439 h h20 h9 h11 t h10 h19
  have h23 : ¬ p true 3 6 := fun t => c729 h h20 h8 h10 t h7 h14
  have h24 : ¬ p false 2 6 := fun t => c158 h h0 h2 h1 h12 h21 t
  have h25 : p true 2 6 := Classical.byContradiction (fun t => c15 h h24 t)
  have h26 : ¬ p false 5 6 := fun t => c12626 h h12 h25 t h14 h6 h8 h3 h2 h10 h0
  have h27 : ¬ p true 0 1 := fun t => c391 h h20 t h11 h25 h10 h19
  have h28 : ¬ p true 1 5 := fun t => c489 h h20 h8 h10 h25 h11 t
  have h29 : ¬ p true 3 5 := fun t => c727 h h20 h8 h10 h25 h7 t
  have h30 : ¬ p true 0 3 := fun t => c679 h h20 t h7 h25 h10 h19
  have h31 : p true 5 6 := Classical.byContradiction (fun t => c21 h h26 t)
  have h32 : p true 1 4 := Classical.byContradiction (fun t => c1243 h h27 t h28 h22 h30 _x37 h29 h23)
  exact c433 h h20 h9 h11 h32 h10 h31
theorem c12641 (_x15 : p false 2 6) (_x14 : p false 2 5) (_x37 : p true 3 4) (_x9 : p false 1 4) (_x33 : p true 2 3) (_x4 : ¬ p false 0 4) (_x23 : p true 0 2) (_x10 : p false 1 5) (_x1 : p false 0 1) (_x20 : ¬ p false 4 6) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h4 : ¬ p false 3 5 := fun t => c278 h h3 _x1 h2 t _x14 _x15
  have h5 : ¬ p false 4 5 := fun t => c398 h h3 _x1 _x9 t _x14 _x15
  have h6 : ¬ p false 0 3 := fun t => c350 h h3 t h2 _x10 _x14 _x15
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c17 h h4 t)
  have h8 : p true 4 5 := Classical.byContradiction (fun t => c19 h h5 t)
  have h9 : p true 0 3 := Classical.byContradiction (fun t => c3 h h6 t)
  have h10 : ¬ p true 1 5 := fun t => c79 h h0 _x23 _x28 t h7 _x37
  have h11 : ¬ p true 1 4 := fun t => c77 h h9 _x23 _x28 t h8 h7
  have h12 : ¬ p true 5 6 := fun t => c629 h h0 _x23 _x33 h7 t h1
  have h13 : ¬ p true 0 1 := fun t => c25 h h0 t _x28 _x33 h7 h8
  have h14 : ¬ p true 2 6 := fun t => c665 h h9 _x23 t h1 h8 h7
  have h15 : p true 3 6 := Classical.byContradiction (fun t => c1395 h h13 _x29 h11 h10 _x27 h14 t h12)
  have h16 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h12)
  have h17 : ¬ p true 0 5 := fun t => c631 h t _x23 _x33 h15 h1 h8
  have h18 : ¬ p false 2 4 := fun t => c394 h h3 _x1 _x9 t _x14 h16
  have h19 : p false 3 6 := Classical.byContradiction (fun t => c8537 h t _x4 h18 _x20 h5 _x14 h4 h3 _x1 h16 h6)
  have h20 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h17)
  exact c282 h h20 _x1 h2 h19 _x15 _x14
theorem c12642 (_x18 : p false 3 6) (_x19 : p false 4 5) (_x36 : p true 2 6) (_x37 : p true 3 4) (_x9 : p false 1 4) (_x23 : p true 0 2) (_x1 : p false 0 1) (_x41 : p true 4 6) (_x8 : p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p false 0 5 := fun t => c618 h _x6 t _x19 _x9 _x8 _x18
  have h1 : ¬ p false 3 5 := fun t => c518 h _x6 _x1 _x9 _x19 t _x18
  have h2 : p true 0 5 := Classical.byContradiction (fun t => c5 h h0 t)
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h h1 t)
  exact c663 h h2 _x23 _x36 _x41 _x37 h3
theorem c12643 (_x38 : p true 3 5) (_x22 : ¬ p true 0 1) (_x32 : ¬ p true 1 6) (_x39 : p true 3 6) (_x19 : p false 4 5) (_x36 : p true 2 6) (_x9 : p false 1 4) (_x33 : p true 2 3) (_x25 : p true 0 4) (_x23 : p true 0 2) (_x41 : p true 4 6) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : ¬ p true 5 6 := fun t => c629 h _x25 _x23 _x33 _x38 t _x41
  have h2 : ¬ p true 0 5 := fun t => c727 h t _x25 _x41 _x36 _x33 _x38
  have h3 : ¬ p true 4 5 := fun t => c661 h _x25 _x23 _x36 _x39 _x38 t
  have h4 : ¬ p true 2 5 := fun t => c649 h _x25 _x23 t _x38 _x39 _x41
  have h5 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h1)
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c1344 h _x22 _x29 t _x32 h2 h4 h3 h1)
  have h7 : ¬ p false 0 3 := fun t => c550 h _x6 t h0 _x9 _x19 h5
  have h8 : ¬ p true 0 3 := fun t => c197 h t _x23 _x28 h6 _x41 _x39
  exact c3 h h7 h8
theorem c12644 (_x42 : p true 5 6) (_x30 : ¬ p true 1 4) (_x38 : ¬ p true 3 5) (_x22 : ¬ p true 0 1) (_x32 : ¬ p true 1 6) (_x39 : p true 3 6) (_x37 : p true 3 4) (_x33 : p true 2 3) (_x25 : p true 0 4) (_x23 : p true 0 2) (_x41 : p true 4 6) (_x29 : ¬ p true 1 3) : False := by
  have h0 : ¬ p true 0 5 := fun t => c625 h t _x23 _x33 _x37 _x41 _x42
  have h1 : ¬ p true 2 5 := fun t => c655 h _x25 _x23 t _x42 _x39 _x37
  have h2 : ¬ p true 4 5 := fun t => c633 h _x25 _x23 _x33 _x39 _x42 t
  exact c1346 h _x22 _x29 _x30 _x32 h0 h1 _x38 h2
theorem c12645 (_x26 : p true 0 5) (_x34 : p true 2 4) (_x42 : ¬ p true 5 6) (_x30 : ¬ p true 1 4) (_x24 : p true 0 3) (_x38 : ¬ p true 3 5) (_x22 : ¬ p true 0 1) (_x32 : ¬ p true 1 6) (_x39 : p true 3 6) (_x33 : p true 2 3) (_x23 : p true 0 2) (_x41 : p true 4 6) (_x29 : ¬ p true 1 3) : False := by
  have h0 : ¬ p true 2 5 := fun t => c703 h _x26 _x24 _x39 _x41 _x34 t
  have h1 : ¬ p true 4 5 := fun t => c631 h _x26 _x23 _x33 _x39 _x41 t
  exact c1342 h _x22 _x29 _x30 _x32 h0 _x38 h1 _x42
theorem c12646 (_x34 : p true 2 4) (_x42 : ¬ p true 5 6) (_x29 : ¬ p true 1 3) (_x30 : ¬ p true 1 4) (_x24 : p true 0 3) (_x38 : ¬ p true 3 5) (_x22 : ¬ p true 0 1) (_x32 : ¬ p true 1 6) (_x39 : p true 3 6) (_x33 : p true 2 3) (_x23 : p true 0 2) (_x41 : p true 4 6) : False := by
  have h0 : ¬ p true 0 5 := fun t => c12645 h t _x34 _x42 _x30 _x24 _x38 _x22 _x32 _x39 _x33 _x23 _x41 _x29
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c1345 h _x22 _x29 _x30 _x32 h0 t _x38 _x42)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c1343 h _x22 _x29 _x30 _x32 h0 _x38 t _x42)
  exact c653 h _x24 _x23 h1 h2 _x41 _x39
theorem c12647 (_x14 : p false 2 5) (_x4 : ¬ p false 0 4) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 3 4 := Classical.byContradiction (fun t => c12640 h t _x4 _x20 _x7 _x29 _x27)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c12373 h t _x20 _x7 _x29 _x27)
  have h4 : p false 1 5 := Classical.byContradiction (fun t => c12529 h t _x20 _x7 _x29 _x27)
  have h5 : ¬ p false 0 2 := fun t => c12607 h t _x20 _x7 _x29 _x27
  have h6 : ¬ p false 2 3 := fun t => c12627 h t _x4 _x20 _x7 _x29 _x27
  have h7 : p false 1 4 := Classical.byContradiction (fun t => c12631 h t h6 _x4 h5 h4 h3 _x20 _x7 h2 h1)
  have h8 : p true 2 3 := Classical.byContradiction (fun t => c12 h h6 t)
  have h9 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h10 : p true 0 2 := Classical.byContradiction (fun t => c2 h h5 t)
  have h11 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h12 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h13 : ¬ p false 3 4 := fun t => c12636 h _x14 t h6 _x4 h5 h4 h3 _x20 _x7 h2 h1
  have h14 : ¬ p false 2 6 := fun t => c12641 h t _x14 h0 h7 h8 _x4 h10 h4 h3 _x20 h12 _x29 _x27
  have h15 : p true 2 6 := Classical.byContradiction (fun t => c15 h h14 t)
  have h16 : p false 4 5 := Classical.byContradiction (fun t => c1478 h h5 _x7 h6 h14 _x4 h13 t _x20)
  have h17 : ¬ p false 3 6 := fun t => c12642 h t h16 h15 h0 h7 h10 h3 h11 h2 h1
  have h18 : p true 3 6 := Classical.byContradiction (fun t => c18 h h17 t)
  have h19 : ¬ p true 1 6 := fun t => c199 h h9 h10 h12 t h18 h0
  have h20 : ¬ p true 0 1 := fun t => c151 h h9 t h12 h15 h18 h0
  have h21 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h19)
  have h22 : ¬ p true 3 5 := fun t => c12643 h t h20 h19 h18 h16 h15 h7 h8 h9 h10 h11 h12 _x29 h1
  have h23 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h22)
  have h24 : ¬ p false 0 3 := fun t => c574 h h1 t h23 h16 h7 h21
  have h25 : p true 0 3 := Classical.byContradiction (fun t => c3 h h24 t)
  have h26 : ¬ p true 1 4 := fun t => c197 h h25 h10 h12 t h11 h18
  have h27 : ¬ p true 5 6 := fun t => c12644 h t h26 h22 h20 h19 h18 h0 h8 h9 h10 h11 _x29
  have h28 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h27)
  have h29 : ¬ p false 2 4 := fun t => c394 h h1 h3 h7 t _x14 h28
  have h30 : p true 2 4 := Classical.byContradiction (fun t => c13 h h29 t)
  exact c12646 h h30 h27 _x29 h26 h25 h22 h20 h19 h18 h8 h10 h11
theorem c12648 (_x38 : p true 3 5) (_x18 : p false 3 6) (_x4 : ¬ p false 0 4) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : ¬ p false 2 5 := fun t => c12647 h t _x4 _x20 _x7 _x29 _x27
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h h0 t)
  have h2 : p true 3 4 := Classical.byContradiction (fun t => c12640 h t _x4 _x20 _x7 _x29 _x27)
  have h3 : ¬ p false 2 3 := fun t => c12627 h t _x4 _x20 _x7 _x29 _x27
  have h4 : p true 2 3 := Classical.byContradiction (fun t => c12 h h3 t)
  have h5 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h6 : ¬ p false 0 2 := fun t => c12607 h t _x20 _x7 _x29 _x27
  have h7 : p true 0 2 := Classical.byContradiction (fun t => c2 h h6 t)
  have h8 : p false 1 5 := Classical.byContradiction (fun t => c12529 h t _x20 _x7 _x29 _x27)
  have h9 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h10 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h11 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h12 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h13 : ¬ p true 1 5 := fun t => c79 h h5 h7 h10 t _x38 h2
  have h14 : ¬ p true 5 6 := fun t => c629 h h5 h7 h4 _x38 t h9
  have h15 : ¬ p true 1 6 := fun t => c767 h t h10 h1 _x38 h2 h9
  have h16 : ¬ p true 0 1 := fun t => c31 h h5 t h10 h1 _x38 h2
  have h17 : ¬ p true 3 6 := fun t => c649 h h5 h7 h1 _x38 t h9
  have h18 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h15)
  have h19 : ¬ p false 0 5 := fun t => c12282 h h18 h6 h12 _x18 _x4 h3 t h0 h8 _x20 _x7 h11
  have h20 : p true 0 5 := Classical.byContradiction (fun t => c5 h h19 t)
  have h21 : ¬ p true 1 4 := fun t => c75 h h20 h7 h10 t h2 _x38
  have h22 : ¬ p true 2 6 := fun t => c663 h h20 h7 t h9 h2 _x38
  exact c1395 h h16 _x29 h21 h13 _x27 h22 h17 h14
theorem c12649 (_x18 : p false 3 6) (_x4 : ¬ p false 0 4) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : ¬ p false 2 5 := fun t => c12647 h t _x4 _x20 _x7 _x29 _x27
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c12640 h t _x4 _x20 _x7 _x29 _x27)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : p false 0 1 := Classical.byContradiction (fun t => c12373 h t _x20 _x7 _x29 _x27)
  have h5 : p false 1 5 := Classical.byContradiction (fun t => c12529 h t _x20 _x7 _x29 _x27)
  have h6 : ¬ p false 0 2 := fun t => c12607 h t _x20 _x7 _x29 _x27
  have h7 : ¬ p false 2 3 := fun t => c12627 h t _x4 _x20 _x7 _x29 _x27
  have h8 : p false 1 4 := Classical.byContradiction (fun t => c12631 h t h7 _x4 h6 h5 h4 _x20 _x7 h3 h2)
  have h9 : p true 2 3 := Classical.byContradiction (fun t => c12 h h7 t)
  have h10 : p true 0 2 := Classical.byContradiction (fun t => c2 h h6 t)
  have h11 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h12 : ¬ p true 3 5 := fun t => c12648 h t _x18 _x4 _x20 _x7 _x29 _x27
  have h13 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h12)
  have h14 : ¬ p false 4 5 := fun t => c518 h h2 h4 h8 t h13 _x18
  have h15 : p false 3 4 := Classical.byContradiction (fun t => c1483 h h6 _x7 h7 h0 _x4 t h14 _x20)
  have h16 : ¬ p false 0 5 := fun t => c612 h h2 t h5 h8 h15 _x18
  have h17 : ¬ p false 5 6 := fun t => c514 h h2 h4 h8 h15 h13 t
  have h18 : p true 0 5 := Classical.byContradiction (fun t => c5 h h16 t)
  have h19 : p true 5 6 := Classical.byContradiction (fun t => c21 h h17 t)
  exact c625 h h18 h10 h9 h1 h11 h19
theorem c12650 (_x4 : ¬ p false 0 4) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : ¬ p false 0 2 := fun t => c12607 h t _x20 _x7 _x29 _x27
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c2 h h0 t)
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c12529 h t _x20 _x7 _x29 _x27)
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c12373 h t _x20 _x7 _x29 _x27)
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h8 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h9 : ¬ p false 2 3 := fun t => c12627 h t _x4 _x20 _x7 _x29 _x27
  have h10 : p true 2 3 := Classical.byContradiction (fun t => c12 h h9 t)
  have h11 : p false 1 4 := Classical.byContradiction (fun t => c12631 h t h9 _x4 h0 h2 h3 _x20 _x7 h6 h7)
  have h12 : p true 3 4 := Classical.byContradiction (fun t => c12640 h t _x4 _x20 _x7 _x29 _x27)
  have h13 : ¬ p false 2 5 := fun t => c12647 h t _x4 _x20 _x7 _x29 _x27
  have h14 : p true 2 5 := Classical.byContradiction (fun t => c14 h h13 t)
  have h15 : ¬ p false 3 6 := fun t => c12649 h t _x4 _x20 _x7 _x29 _x27
  have h16 : p true 3 6 := Classical.byContradiction (fun t => c18 h h15 t)
  have h17 : ¬ p false 3 4 := fun t => c12639 h h15 h13 t h11 h9 h8 h0 h3 _x20 _x7 h7
  have h18 : ¬ p true 1 6 := fun t => c199 h h8 h1 h5 t h16 h12
  have h19 : ¬ p true 0 1 := fun t => c145 h h8 t h5 h10 h16 h4
  have h20 : ¬ p true 3 5 := fun t => c649 h h8 h1 h14 t h16 h4
  have h21 : ¬ p true 0 5 := fun t => c729 h t h8 h4 h16 h10 h14
  have h22 : ¬ p true 5 6 := fun t => c655 h h8 h1 h14 t h16 h12
  have h23 : p false 4 5 := Classical.byContradiction (fun t => c1483 h h0 _x7 h9 h13 _x4 h17 t _x20)
  have h24 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h22)
  have h25 : ¬ p false 0 3 := fun t => c550 h h7 t h6 h11 h23 h24
  have h26 : p true 0 3 := Classical.byContradiction (fun t => c3 h h25 t)
  have h27 : ¬ p true 1 4 := fun t => c197 h h26 h1 h5 t h4 h16
  have h28 : ¬ p true 4 5 := fun t => c653 h h26 h1 h14 t h4 h16
  exact c1343 h h19 _x29 h27 h18 h21 h20 h28 h22
theorem c12651 (_x38 : p true 3 5) (_x25 : ¬ p true 0 4) (_x32 : p true 1 6) (_x34 : p true 2 4) (_x22 : ¬ p true 0 1) (_x26 : ¬ p true 0 5) (_x30 : p true 1 4) (_x42 : p true 5 6) (_x35 : p true 2 5) (_x37 : ¬ p true 3 4) (_x41 : p true 4 6) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : ¬ p true 2 3 := fun t => c827 h _x32 _x30 _x34 t _x38 _x42
  have h1 : ¬ p true 3 6 := fun t => c769 h _x30 _x28 _x35 _x38 t _x41
  exact c995 h _x22 _x25 _x26 _x27 _x29 h0 _x37 h1
theorem c12652 (_x18 : p false 3 6) (_x34 : p true 2 4) (_x30 : p true 1 4) (_x35 : p true 2 5) (_x37 : ¬ p true 3 4) (_x4 : p false 0 4) (_x23 : p true 0 2) (_x10 : p false 1 5) (_x41 : p true 4 6) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h3 : ¬ p false 5 6 := fun t => c594 h h0 _x4 h2 h1 _x10 t
  have h4 : p true 5 6 := Classical.byContradiction (fun t => c21 h h3 t)
  have h5 : ¬ p true 0 5 := fun t => c433 h t _x23 _x28 _x30 _x41 h4
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h5)
  have h7 : ¬ p true 0 1 := fun t => c405 h _x23 t _x30 _x41 h4 _x35
  have h8 : ¬ p false 4 5 := fun t => c602 h h0 _x4 t _x10 h1 _x18
  have h9 : ¬ p false 1 6 := fun t => c600 h h6 _x4 h2 _x18 t _x10
  have h10 : p true 4 5 := Classical.byContradiction (fun t => c19 h h8 t)
  have h11 : p true 1 6 := Classical.byContradiction (fun t => c11 h h9 t)
  have h12 : ¬ p true 0 4 := fun t => c441 h t _x23 _x28 h11 h4 h10
  have h13 : ¬ p true 3 5 := fun t => c12651 h t h12 h11 _x34 h7 h5 _x30 h4 _x35 _x37 _x41 _x28 _x29 _x27
  have h14 : p true 3 6 := Classical.byContradiction (fun t => c993 h h7 h12 h5 _x27 _x29 _x37 h13 t)
  have h15 : p true 2 3 := Classical.byContradiction (fun t => c996 h h7 h12 h5 _x27 _x29 t _x37 h13)
  exact c753 h _x30 _x28 h15 h14 h4 h10
theorem c12653 (_x30 : p true 1 4) (_x37 : ¬ p true 3 4) (_x12 : p false 2 3) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c12529 h t _x20 _x7 _x29 _x27)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c12650 h t _x20 _x7 _x29 _x27)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h5 : ¬ p false 5 6 := fun t => c594 h h1 h2 h4 h3 h0 t
  have h6 : p true 5 6 := Classical.byContradiction (fun t => c21 h h5 t)
  have h7 : p false 0 1 := Classical.byContradiction (fun t => c12373 h t _x20 _x7 _x29 _x27)
  have h8 : ¬ p false 2 5 := fun t => c58 h h2 h7 h0 t _x12 h4
  have h9 : p true 2 5 := Classical.byContradiction (fun t => c14 h h8 t)
  have h10 : ¬ p false 0 2 := fun t => c12607 h t _x20 _x7 _x29 _x27
  have h11 : p true 0 2 := Classical.byContradiction (fun t => c2 h h10 t)
  have h12 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h13 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h14 : ¬ p true 0 5 := fun t => c433 h t h11 h13 _x30 h12 h6
  have h15 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h14)
  have h16 : ¬ p false 2 4 := fun t => c136 h h15 h2 t _x12 h3 h0
  have h17 : p true 2 4 := Classical.byContradiction (fun t => c13 h h16 t)
  have h18 : ¬ p false 3 6 := fun t => c12652 h t h17 _x30 h9 _x37 h2 h11 h0 h12 h13 _x29 _x27
  have h19 : p true 3 6 := Classical.byContradiction (fun t => c18 h h18 t)
  have h20 : p false 1 6 := Classical.byContradiction (fun t => c1572 h h10 _x7 h16 h8 t h18 _x20 h5)
  have h21 : ¬ p true 3 5 := fun t => c769 h _x30 h13 h9 t h19 h12
  have h22 : ¬ p false 3 5 := fun t => c598 h h1 h2 h4 t h0 h20
  exact c17 h h22 h21
theorem c12654 (_x18 : p false 3 6) (_x9 : p false 1 4) (_x16 : p false 3 4) (_x12 : p false 2 3) (_x4 : p false 0 4) (_x2 : ¬ p false 0 2) (_x10 : p false 1 5) (_x1 : p false 0 1) (_x7 : ¬ p false 1 2) (_x8 : p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p false 2 6 := fun t => c252 h _x6 _x4 _x9 _x8 _x12 t
  have h1 : ¬ p false 5 6 := fun t => c594 h _x6 _x4 _x16 _x8 _x10 t
  have h2 : ¬ p false 4 5 := fun t => c602 h _x6 _x4 t _x10 _x8 _x18
  have h3 : ¬ p false 2 4 := fun t => c166 h _x6 _x1 _x9 t _x12 _x18
  have h4 : ¬ p false 3 5 := fun t => c590 h _x6 _x4 _x9 _x10 t _x18
  have h5 : ¬ p false 0 5 := fun t => c612 h _x6 t _x10 _x9 _x16 _x18
  exact c1523 h _x2 _x7 h3 h0 h5 h4 h2 h1
theorem c12655 (_x13 : p false 2 4) (_x3 : p false 0 3) (_x19 : ¬ p false 4 5) (_x18 : ¬ p false 3 6) (_x9 : p false 1 4) (_x14 : ¬ p false 2 5) (_x12 : p false 2 3) (_x4 : p false 0 4) (_x10 : p false 1 5) (_x1 : p false 0 1) (_x20 : ¬ p false 4 6) (_x8 : p false 1 3) : False := by
  have h0 : ¬ p false 3 5 := fun t => c62 h _x4 _x1 _x10 t _x12 _x13
  have h1 : ¬ p false 0 5 := fun t => c136 h t _x4 _x13 _x12 _x8 _x10
  exact c1949 h _x18 _x20 h1 _x12 _x19 _x14 h0 _x4 _x3 _x9 _x8 _x13
theorem c12656 (_x19 : ¬ p false 4 5) (_x38 : p true 3 5) (_x18 : ¬ p false 3 6) (_x30 : ¬ p true 1 4) (_x14 : ¬ p false 2 5) (_x12 : p false 2 3) (_x4 : p false 0 4) (_x23 : p true 0 2) (_x10 : p false 1 5) (_x1 : p false 0 1) (_x20 : ¬ p false 4 6) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h2 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h3 : ¬ p true 0 4 := fun t => c649 h t _x23 h0 _x38 h2 h1
  have h4 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h6 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h7 : ¬ p true 0 3 := fun t => c653 h t _x23 h0 h6 h1 h2
  have h8 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h7)
  have h9 : ¬ p false 2 4 := fun t => c12655 h t h8 _x19 _x18 h4 _x14 _x12 _x4 _x10 _x1 _x20 h5
  have h10 : p true 2 4 := Classical.byContradiction (fun t => c13 h h9 t)
  have h11 : ¬ p true 0 5 := fun t => c643 h t _x23 h10 h1 h2 _x38
  have h12 : ¬ p true 1 6 := fun t => c759 h t _x28 h10 h6 _x38 h2
  have h13 : ¬ p true 1 5 := fun t => c763 h t _x28 h10 h1 h2 _x38
  exact c887 h h7 h3 h11 _x27 _x29 _x30 h13 h12
theorem c12657 (_x26 : p true 0 5) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x12 : p false 2 3) (_x4 : p false 0 4) (_x23 : p true 0 2) (_x41 : p true 4 6) (_x28 : p true 1 2) (_x8 : p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p true 2 4 := fun t => c643 h _x26 _x23 t _x41 _x39 _x38
  have h1 : ¬ p true 1 6 := fun t => c319 h _x26 _x23 _x28 t _x39 _x38
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h0)
  have h3 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h1)
  exact c256 h _x6 _x4 h2 _x12 _x8 h3
theorem c12658 (_x38 : p true 3 5) (_x37 : ¬ p true 3 4) (_x12 : p false 2 3) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c12373 h t _x20 _x7 _x29 _x27)
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c12529 h t _x20 _x7 _x29 _x27)
  have h4 : ¬ p false 0 2 := fun t => c12607 h t _x20 _x7 _x29 _x27
  have h5 : p false 0 4 := Classical.byContradiction (fun t => c12650 h t _x20 _x7 _x29 _x27)
  have h6 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h7 : ¬ p true 1 4 := fun t => c12653 h t _x37 _x12 _x20 _x7 _x29 _x27
  have h8 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h7)
  have h9 : ¬ p false 3 6 := fun t => c12654 h t h8 h6 _x12 h5 h4 h3 h2 _x7 h1 h0
  have h10 : p true 3 6 := Classical.byContradiction (fun t => c18 h h9 t)
  have h11 : ¬ p false 5 6 := fun t => c594 h h0 h5 h6 h1 h3 t
  have h12 : ¬ p false 2 5 := fun t => c58 h h5 h2 h3 t _x12 h6
  have h13 : p true 0 2 := Classical.byContradiction (fun t => c2 h h4 t)
  have h14 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h15 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h16 : p false 4 5 := Classical.byContradiction (fun t => c12656 h t _x38 h9 h7 h12 _x12 h5 h13 h3 h2 _x20 h15 _x29 _x27)
  have h17 : ¬ p true 0 5 := fun t => c12657 h t _x38 h10 _x12 h5 h13 h14 h15 h1 h0
  have h18 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h17)
  have h19 : p false 1 6 := Classical.byContradiction (fun t => c12333 h _x12 h12 h9 t h16 h11 h5 h18 h3 _x20 _x7 h1)
  exact c620 h h0 h18 h16 h6 h1 h19
theorem c12659 (_x37 : ¬ p true 3 4) (_x12 : p false 2 3) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 0 4 := Classical.byContradiction (fun t => c12650 h t _x20 _x7 _x29 _x27)
  have h1 : ¬ p false 0 2 := fun t => c12607 h t _x20 _x7 _x29 _x27
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c12529 h t _x20 _x7 _x29 _x27)
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c12373 h t _x20 _x7 _x29 _x27)
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h6 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h7 : ¬ p false 2 5 := fun t => c58 h h0 h3 h2 t _x12 h6
  have h8 : ¬ p false 5 6 := fun t => c594 h h5 h0 h6 h4 h2 t
  have h9 : ¬ p true 1 4 := fun t => c12653 h t _x37 _x12 _x20 _x7 _x29 _x27
  have h10 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h9)
  have h11 : ¬ p false 3 6 := fun t => c12654 h t h10 h6 _x12 h0 h1 h2 h3 _x7 h4 h5
  have h12 : ¬ p true 3 5 := fun t => c12658 h t _x37 _x12 _x20 _x7 _x29 _x27
  have h13 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h12)
  have h14 : ¬ p false 2 4 := fun t => c62 h h0 h3 h2 h13 _x12 t
  have h15 : ¬ p false 1 6 := fun t => c598 h h5 h0 h6 h13 h2 t
  exact c1572 h h1 _x7 h14 h7 h15 h11 _x20 h8
theorem c12660 (_x9 : ¬ p false 1 4) (_x18 : p false 3 6) (_x12 : p false 2 3) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c12529 h t _x20 _x7 _x29 _x27)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c12650 h t _x20 _x7 _x29 _x27)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : ¬ p false 4 5 := fun t => c602 h h1 h2 t h0 h3 _x18
  have h5 : p true 4 5 := Classical.byContradiction (fun t => c19 h h4 t)
  have h6 : p false 0 1 := Classical.byContradiction (fun t => c12373 h t _x20 _x7 _x29 _x27)
  have h7 : ¬ p false 2 5 := fun t => c286 h h1 h6 h0 t _x12 _x18
  have h8 : p true 2 5 := Classical.byContradiction (fun t => c14 h h7 t)
  have h9 : p true 3 4 := Classical.byContradiction (fun t => c12659 h t _x12 _x20 _x7 _x29 _x27)
  have h10 : ¬ p false 0 2 := fun t => c12607 h t _x20 _x7 _x29 _x27
  have h11 : p true 0 2 := Classical.byContradiction (fun t => c2 h h10 t)
  have h12 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h13 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h14 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h15 : ¬ p false 2 6 := fun t => c12612 h t h9 h14 _x12 h11 h0 h6 h13 h3 h1
  have h16 : p true 2 6 := Classical.byContradiction (fun t => c15 h h15 t)
  have h17 : p false 3 4 := Classical.byContradiction (fun t => c1472 h h10 _x7 h7 h15 _x9 t h4 _x20)
  have h18 : ¬ p false 5 6 := fun t => c594 h h1 h2 h17 h3 h0 t
  have h19 : p true 5 6 := Classical.byContradiction (fun t => c21 h h18 t)
  have h20 : ¬ p true 3 6 := fun t => c775 h h14 h13 h8 h19 t h9
  have h21 : ¬ p true 0 5 := fun t => c433 h t h11 h13 h14 h12 h19
  have h22 : ¬ p true 0 1 := fun t => c405 h h11 t h14 h12 h19 h8
  have h23 : ¬ p true 3 5 := fun t => c787 h h14 h13 h16 h19 t h9
  have h24 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h21)
  have h25 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h23)
  have h26 : ¬ p false 1 6 := fun t => c600 h h24 h2 h17 _x18 t h0
  have h27 : ¬ p true 2 3 := fun t => c12592 h h17 h25 h9 h8 h14 t h2 h0 h3 h1
  have h28 : p true 1 6 := Classical.byContradiction (fun t => c11 h h26 t)
  have h29 : p true 0 4 := Classical.byContradiction (fun t => c994 h h22 t h21 _x27 _x29 h27 h23 h20)
  exact c441 h h29 h11 h13 h28 h19 h5
theorem c12661 (_x18 : p false 3 6) (_x12 : p false 2 3) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 3 4 := Classical.byContradiction (fun t => c12659 h t _x12 _x20 _x7 _x29 _x27)
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c12650 h t _x20 _x7 _x29 _x27)
  have h2 : ¬ p false 0 2 := fun t => c12607 h t _x20 _x7 _x29 _x27
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c2 h h2 t)
  have h4 : p false 1 5 := Classical.byContradiction (fun t => c12529 h t _x20 _x7 _x29 _x27)
  have h5 : p false 0 1 := Classical.byContradiction (fun t => c12373 h t _x20 _x7 _x29 _x27)
  have h6 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h9 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h10 : ¬ p false 2 5 := fun t => c286 h h9 h5 h4 t _x12 _x18
  have h11 : ¬ p false 4 5 := fun t => c602 h h9 h1 t h4 h8 _x18
  have h12 : p true 2 5 := Classical.byContradiction (fun t => c14 h h10 t)
  have h13 : p true 4 5 := Classical.byContradiction (fun t => c19 h h11 t)
  have h14 : p false 1 4 := Classical.byContradiction (fun t => c12660 h t _x18 _x12 _x20 _x7 _x29 _x27)
  have h15 : ¬ p false 2 6 := fun t => c252 h h9 h1 h14 h8 _x12 t
  have h16 : ¬ p false 3 5 := fun t => c590 h h9 h1 h14 h4 t _x18
  have h17 : p true 2 6 := Classical.byContradiction (fun t => c15 h h15 t)
  have h18 : p true 3 5 := Classical.byContradiction (fun t => c17 h h16 t)
  have h19 : ¬ p true 1 5 := fun t => c783 h t h7 h17 h6 h0 h18
  have h20 : ¬ p true 1 6 := fun t => c767 h t h7 h12 h18 h0 h6
  have h21 : ¬ p true 0 5 := fun t => c663 h t h3 h17 h6 h0 h18
  have h22 : ¬ p true 0 3 := fun t => c665 h t h3 h17 h6 h13 h18
  have h23 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h21)
  have h24 : ¬ p false 5 6 := fun t => c588 h h23 h1 h14 h8 _x18 t
  have h25 : p true 5 6 := Classical.byContradiction (fun t => c21 h h24 t)
  have h26 : ¬ p true 1 4 := fun t => c787 h t h7 h17 h25 h18 h0
  have h27 : ¬ p true 0 4 := fun t => c667 h t h3 h17 h25 h18 h0
  exact c887 h h22 h27 h21 _x27 _x29 h26 h19 h20
theorem c12662 (_x38 : p true 3 5) (_x36 : p true 2 6) (_x30 : p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) (_x12 : p false 2 3) (_x1 : p false 0 1) (_x41 : p true 4 6) (_x28 : p true 1 2) (_x8 : p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p true 2 5 := fun t => c769 h _x30 _x28 t _x38 _x39 _x41
  have h1 : ¬ p true 5 6 := fun t => c787 h _x30 _x28 _x36 t _x38 _x37
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h0)
  have h3 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h1)
  exact c274 h _x6 _x1 _x8 _x12 h2 h3
theorem c12663 (_x14 : p false 2 5) (_x13 : ¬ p false 2 4) (_x3 : p false 0 3) (_x15 : ¬ p false 2 6) (_x9 : ¬ p false 1 4) (_x18 : ¬ p false 3 6) (_x12 : p false 2 3) (_x4 : p false 0 4) (_x10 : p false 1 5) (_x1 : p false 0 1) (_x8 : p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p false 3 4 := fun t => c58 h _x4 _x1 _x10 _x14 _x12 t
  have h1 : ¬ p false 5 6 := fun t => c274 h _x6 _x1 _x8 _x12 _x14 t
  have h2 : ¬ p false 4 5 := fun t => c36 h _x4 _x1 _x8 _x12 _x14 t
  have h3 : ¬ p false 1 6 := fun t => c358 h _x6 _x3 _x12 _x14 _x10 t
  exact c1812 h _x9 _x13 h0 h2 h3 _x15 _x18 h1
theorem c12664 (_x9 : ¬ p false 1 4) (_x18 : ¬ p false 3 6) (_x37 : p true 3 4) (_x12 : p false 2 3) (_x4 : p false 0 4) (_x2 : ¬ p false 0 2) (_x10 : p false 1 5) (_x1 : p false 0 1) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x8 : p false 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h6 : ¬ p false 2 6 := fun t => c12612 h t _x37 h5 _x12 h1 _x10 _x1 h3 _x8 h4
  have h7 : ¬ p true 0 3 := fun t => c197 h t h1 h3 h5 h2 h0
  have h8 : p true 2 6 := Classical.byContradiction (fun t => c15 h h6 t)
  have h9 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h7)
  have h10 : ¬ p true 0 1 := fun t => c173 h h1 t h5 _x37 h0 h8
  have h11 : ¬ p true 3 5 := fun t => c12662 h t h8 h5 h0 _x37 _x12 _x1 h2 h3 _x8 h4
  have h12 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h11)
  have h13 : ¬ p false 2 4 := fun t => c62 h _x4 _x1 _x10 h12 _x12 t
  have h14 : ¬ p false 2 5 := fun t => c12663 h t h13 h9 h6 _x9 _x18 _x12 _x4 _x10 _x1 _x8 h4
  have h15 : p true 2 5 := Classical.byContradiction (fun t => c14 h h14 t)
  have h16 : ¬ p true 1 5 := fun t => c841 h t h5 _x37 h0 h8 h15
  have h17 : ¬ p true 5 6 := fun t => c775 h h5 h3 h15 t h0 _x37
  have h18 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h17)
  have h19 : ¬ p false 3 4 := fun t => c594 h h4 _x4 t _x8 _x10 h18
  have h20 : p false 4 5 := Classical.byContradiction (fun t => c1472 h _x2 _x7 h14 h6 _x9 h19 t _x20)
  have h21 : ¬ p false 1 6 := fun t => c604 h h4 _x4 h20 h12 _x8 t
  have h22 : p true 1 6 := Classical.byContradiction (fun t => c11 h h21 t)
  have h23 : ¬ p true 0 4 := fun t => c199 h t h1 h3 h22 h0 _x37
  have h24 : ¬ p true 4 5 := fun t => c771 h h22 h3 h15 t _x37 h0
  exact c1093 h h10 h7 h23 _x27 h16 h11 h24 h17
theorem c12665 (_x38 : p true 3 5) (_x12 : p false 2 3) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 0 4 := Classical.byContradiction (fun t => c12650 h t _x20 _x7 _x29 _x27)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c12373 h t _x20 _x7 _x29 _x27)
  have h4 : p false 1 5 := Classical.byContradiction (fun t => c12529 h t _x20 _x7 _x29 _x27)
  have h5 : ¬ p false 0 2 := fun t => c12607 h t _x20 _x7 _x29 _x27
  have h6 : p true 3 4 := Classical.byContradiction (fun t => c12659 h t _x12 _x20 _x7 _x29 _x27)
  have h7 : ¬ p false 3 6 := fun t => c12661 h t _x12 _x20 _x7 _x29 _x27
  have h8 : p false 1 4 := Classical.byContradiction (fun t => c12664 h t h7 h6 _x12 h0 h5 h4 h3 _x20 _x7 h1 _x27)
  have h9 : ¬ p false 2 6 := fun t => c252 h h2 h0 h8 h1 _x12 t
  have h10 : p true 2 6 := Classical.byContradiction (fun t => c15 h h9 t)
  have h11 : p true 3 6 := Classical.byContradiction (fun t => c18 h h7 t)
  have h12 : p true 0 2 := Classical.byContradiction (fun t => c2 h h5 t)
  have h13 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h14 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h15 : ¬ p true 1 5 := fun t => c783 h t h14 h10 h13 h6 _x38
  have h16 : ¬ p true 0 5 := fun t => c663 h t h12 h10 h13 h6 _x38
  have h17 : ¬ p true 1 4 := fun t => c12662 h _x38 h10 t h11 h6 _x12 h3 h13 h14 h1 h2
  have h18 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h16)
  have h19 : ¬ p false 2 4 := fun t => c136 h h18 h0 t _x12 h1 h4
  have h20 : ¬ p false 2 5 := fun t => c132 h h18 h0 h8 h1 _x12 t
  have h21 : p true 2 5 := Classical.byContradiction (fun t => c14 h h20 t)
  have h22 : p false 4 5 := Classical.byContradiction (fun t => c12656 h t _x38 h7 h17 h20 _x12 h0 h12 h4 h3 _x20 h14 _x29 _x27)
  have h23 : ¬ p true 1 6 := fun t => c767 h t h14 h21 _x38 h6 h13
  have h24 : ¬ p true 0 4 := fun t => c649 h t h12 h21 _x38 h11 h13
  have h25 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h23)
  have h26 : p true 0 3 := Classical.byContradiction (fun t => c887 h t h24 h16 _x27 _x29 h17 h15 h23)
  have h27 : ¬ p false 3 4 := fun t => c620 h h2 h18 h22 t h1 h25
  have h28 : ¬ p false 3 5 := fun t => c604 h h2 h0 h22 t h1 h25
  have h29 : ¬ p true 5 6 := fun t => c657 h h26 h12 h21 t h13 h6
  have h30 : ¬ p false 5 6 := fun t => c11333 h h27 h22 t h7 _x7 h5 h9 h8 h28 h19 h2
  exact c21 h h30 h29
theorem c12666 (_x12 : p false 2 3) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 0 4 := Classical.byContradiction (fun t => c12650 h t _x20 _x7 _x29 _x27)
  have h1 : ¬ p false 0 2 := fun t => c12607 h t _x20 _x7 _x29 _x27
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h h1 t)
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c12529 h t _x20 _x7 _x29 _x27)
  have h4 : p false 0 1 := Classical.byContradiction (fun t => c12373 h t _x20 _x7 _x29 _x27)
  have h5 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h9 : p true 3 4 := Classical.byContradiction (fun t => c12659 h t _x12 _x20 _x7 _x29 _x27)
  have h10 : ¬ p false 3 6 := fun t => c12661 h t _x12 _x20 _x7 _x29 _x27
  have h11 : p true 3 6 := Classical.byContradiction (fun t => c18 h h10 t)
  have h12 : p false 1 4 := Classical.byContradiction (fun t => c12664 h t h10 h9 _x12 h0 h1 h3 h4 _x20 _x7 h7 _x27)
  have h13 : ¬ p true 3 5 := fun t => c12665 h t _x12 _x20 _x7 _x29 _x27
  have h14 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h13)
  have h15 : ¬ p false 2 4 := fun t => c62 h h0 h4 h3 h14 _x12 t
  have h16 : ¬ p false 5 6 := fun t => c586 h h8 h0 h12 h7 h14 t
  have h17 : p true 2 4 := Classical.byContradiction (fun t => c13 h h15 t)
  have h18 : p true 5 6 := Classical.byContradiction (fun t => c21 h h16 t)
  have h19 : ¬ p true 0 5 := fun t => c637 h t h2 h17 h9 h11 h18
  have h20 : ¬ p true 1 5 := fun t => c757 h t h6 h17 h9 h11 h18
  have h21 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h19)
  have h22 : ¬ p false 2 5 := fun t => c132 h h21 h0 h12 h7 _x12 t
  have h23 : p true 2 5 := Classical.byContradiction (fun t => c14 h h22 t)
  have h24 : p false 1 6 := Classical.byContradiction (fun t => c1572 h h1 _x7 h15 h22 t h10 _x20 h16)
  have h25 : ¬ p true 1 4 := fun t => c775 h t h6 h23 h18 h11 h9
  have h26 : ¬ p true 0 3 := fun t => c657 h t h2 h23 h18 h5 h9
  have h27 : ¬ p true 0 4 := fun t => c655 h t h2 h23 h18 h11 h9
  have h28 : ¬ p false 4 5 := fun t => c604 h h8 h0 t h14 h7 h24
  have h29 : p true 1 6 := Classical.byContradiction (fun t => c887 h h26 h27 h19 _x27 _x29 h25 h20 t)
  have h30 : p true 4 5 := Classical.byContradiction (fun t => c19 h h28 t)
  exact c771 h h29 h6 h23 h30 h9 h11
theorem c12667 (_x9 : ¬ p false 1 4) (_x18 : p false 3 6) (_x37 : ¬ p true 3 4) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c12529 h t _x20 _x7 _x29 _x27)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c12650 h t _x20 _x7 _x29 _x27)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : ¬ p false 4 5 := fun t => c602 h h1 h2 t h0 h3 _x18
  have h5 : p true 4 5 := Classical.byContradiction (fun t => c19 h h4 t)
  have h6 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h7 : ¬ p false 5 6 := fun t => c594 h h1 h2 h6 h3 h0 t
  have h8 : p true 5 6 := Classical.byContradiction (fun t => c21 h h7 t)
  have h9 : ¬ p false 2 3 := fun t => c12666 h t _x20 _x7 _x29 _x27
  have h10 : p true 2 3 := Classical.byContradiction (fun t => c12 h h9 t)
  have h11 : ¬ p false 0 2 := fun t => c12607 h t _x20 _x7 _x29 _x27
  have h12 : p true 0 2 := Classical.byContradiction (fun t => c2 h h11 t)
  have h13 : p false 0 1 := Classical.byContradiction (fun t => c12373 h t _x20 _x7 _x29 _x27)
  have h14 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h15 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h16 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h17 : ¬ p true 0 5 := fun t => c433 h t h12 h15 h16 h14 h8
  have h18 : ¬ p true 3 5 := fun t => c749 h h16 h15 h10 t h8 h14
  have h19 : ¬ p true 3 6 := fun t => c753 h h16 h15 h10 t h8 h5
  have h20 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h17)
  have h21 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h18)
  have h22 : ¬ p false 1 6 := fun t => c600 h h20 h2 h6 _x18 t h0
  have h23 : p false 2 5 := Classical.byContradiction (fun t => c10332 h h0 h18 h6 h11 h13 h21 _x9 _x18 _x7 h9 t _x27)
  have h24 : ¬ p false 2 4 := fun t => c42 h h2 h13 h3 h21 h23 t
  have h25 : p true 1 6 := Classical.byContradiction (fun t => c11 h h22 t)
  have h26 : p true 2 4 := Classical.byContradiction (fun t => c13 h h24 t)
  have h27 : ¬ p true 0 1 := fun t => c429 h h12 t h25 h8 h5 h26
  have h28 : ¬ p true 0 4 := fun t => c441 h t h12 h15 h25 h8 h5
  exact c993 h h27 h28 h17 _x27 _x29 _x37 h18 h19
theorem c12668 (_x18 : p false 3 6) (_x37 : ¬ p true 3 4) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c12529 h t _x20 _x7 _x29 _x27)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c12650 h t _x20 _x7 _x29 _x27)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h5 : ¬ p false 5 6 := fun t => c594 h h1 h2 h4 h3 h0 t
  have h6 : ¬ p false 2 3 := fun t => c12666 h t _x20 _x7 _x29 _x27
  have h7 : ¬ p false 0 2 := fun t => c12607 h t _x20 _x7 _x29 _x27
  have h8 : p false 0 1 := Classical.byContradiction (fun t => c12373 h t _x20 _x7 _x29 _x27)
  have h9 : ¬ p false 4 5 := fun t => c602 h h1 h2 t h0 h3 _x18
  have h10 : p false 1 4 := Classical.byContradiction (fun t => c12667 h t _x18 _x37 _x20 _x7 _x29 _x27)
  have h11 : ¬ p false 3 5 := fun t => c590 h h1 h2 h10 h0 t _x18
  have h12 : ¬ p false 0 5 := fun t => c612 h h1 t h0 h10 h4 _x18
  have h13 : p false 2 6 := Classical.byContradiction (fun t => c1528 h h7 _x7 h6 t h12 h11 h9 h5)
  have h14 : p false 2 4 := Classical.byContradiction (fun t => c1533 h h7 _x7 h6 t h12 h11 h9 h5)
  exact c158 h h1 h8 h3 h4 h14 h13
theorem c12669 (_x9 : ¬ p false 1 4) (_x18 : ¬ p false 3 6) (_x16 : p false 3 4) (_x12 : ¬ p false 2 3) (_x23 : p true 0 2) (_x10 : p false 1 5) (_x1 : p false 0 1) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x6 : p false 0 6) : False := by
  have h0 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h4 : p true 0 3 := Classical.byContradiction (fun t => c7057 h _x12 _x9 _x7 _x18 _x6 t _x10 _x16 _x20 _x1)
  exact c197 h h4 _x23 h2 h3 h1 h0
theorem c12670 (_x40 : p true 4 5) (_x36 : p true 2 6) (_x30 : ¬ p true 1 4) (_x25 : ¬ p true 0 4) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x33 : p true 2 3) (_x23 : p true 0 2) (_x41 : p true 4 6) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : ¬ p true 0 5 := fun t => c631 h t _x23 _x33 _x39 _x41 _x40
  have h1 : ¬ p true 1 6 := fun t => c747 h t _x28 _x33 _x38 _x40 _x41
  have h2 : ¬ p true 0 3 := fun t => c665 h t _x23 _x36 _x41 _x40 _x38
  exact c3021 h h1 _x25 h0 _x27 _x30 _x29 h2 _x39 _x41 _x40 _x33
theorem c12671 (_x26 : p true 0 5) (_x14 : p false 2 5) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x4 : p false 0 4) (_x23 : p true 0 2) (_x10 : p false 1 5) (_x41 : p true 4 6) (_x28 : p true 1 2) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p true 2 4 := fun t => c643 h _x26 _x23 t _x41 _x39 _x38
  have h1 : ¬ p true 1 6 := fun t => c319 h _x26 _x23 _x28 t _x39 _x38
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h0)
  have h3 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h1)
  exact c478 h _x6 _x4 h2 _x14 _x10 h3
theorem c12672 (_x14 : p false 2 5) (_x38 : p true 3 5) (_x37 : ¬ p true 3 4) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : ¬ p false 2 3 := fun t => c12666 h t _x20 _x7 _x29 _x27
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c12 h h0 t)
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : p false 1 5 := Classical.byContradiction (fun t => c12529 h t _x20 _x7 _x29 _x27)
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h6 : p false 0 4 := Classical.byContradiction (fun t => c12650 h t _x20 _x7 _x29 _x27)
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h8 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h9 : ¬ p false 5 6 := fun t => c594 h h5 h6 h8 h7 h4 t
  have h10 : p true 5 6 := Classical.byContradiction (fun t => c21 h h9 t)
  have h11 : ¬ p true 1 4 := fun t => c749 h t h3 h1 _x38 h10 h2
  have h12 : ¬ p false 0 2 := fun t => c12607 h t _x20 _x7 _x29 _x27
  have h13 : p true 0 2 := Classical.byContradiction (fun t => c2 h h12 t)
  have h14 : ¬ p true 0 4 := fun t => c629 h t h13 h1 _x38 h10 h2
  have h15 : p false 0 1 := Classical.byContradiction (fun t => c12373 h t _x20 _x7 _x29 _x27)
  have h16 : ¬ p false 3 6 := fun t => c12668 h t _x37 _x20 _x7 _x29 _x27
  have h17 : p false 1 4 := Classical.byContradiction (fun t => c12669 h t h16 h8 h0 h13 h4 h15 _x20 _x7 h5)
  have h18 : p true 3 6 := Classical.byContradiction (fun t => c18 h h16 t)
  have h19 : ¬ p false 2 6 := fun t => c470 h h5 h6 h17 h4 _x14 t
  have h20 : p true 2 6 := Classical.byContradiction (fun t => c15 h h19 t)
  have h21 : ¬ p true 4 5 := fun t => c12670 h t h20 h11 h14 _x38 h18 h1 h13 h2 h3 _x29 _x27
  have h22 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h21)
  have h23 : ¬ p true 0 5 := fun t => c12671 h t _x14 _x38 h18 h6 h13 h4 h2 h3 h5
  have h24 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h23)
  have h25 : ¬ p false 2 4 := fun t => c38 h h24 h15 h7 h8 t _x14
  have h26 : ¬ p false 1 6 := fun t => c620 h h5 h24 h22 h8 h7 t
  exact c1582 h h12 _x7 h0 h25 h26 h16 _x20 h9
theorem c12673 (_x40 : p true 4 5) (_x35 : p true 2 5) (_x30 : ¬ p true 1 4) (_x25 : ¬ p true 0 4) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x33 : p true 2 3) (_x23 : p true 0 2) (_x41 : p true 4 6) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : ¬ p true 0 5 := fun t => c631 h t _x23 _x33 _x39 _x41 _x40
  have h1 : ¬ p true 1 6 := fun t => c747 h t _x28 _x33 _x38 _x40 _x41
  have h2 : ¬ p true 0 3 := fun t => c653 h t _x23 _x35 _x40 _x41 _x39
  exact c3021 h h1 _x25 h0 _x27 _x30 _x29 h2 _x39 _x41 _x40 _x33
theorem c12674 (_x38 : p true 3 5) (_x37 : ¬ p true 3 4) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : ¬ p false 3 6 := fun t => c12668 h t _x37 _x20 _x7 _x29 _x27
  have h1 : p true 3 6 := Classical.byContradiction (fun t => c18 h h0 t)
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c12529 h t _x20 _x7 _x29 _x27)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h4 : p false 0 4 := Classical.byContradiction (fun t => c12650 h t _x20 _x7 _x29 _x27)
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h6 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h7 : ¬ p false 5 6 := fun t => c594 h h3 h4 h6 h5 h2 t
  have h8 : p true 5 6 := Classical.byContradiction (fun t => c21 h h7 t)
  have h9 : ¬ p false 2 3 := fun t => c12666 h t _x20 _x7 _x29 _x27
  have h10 : p true 2 3 := Classical.byContradiction (fun t => c12 h h9 t)
  have h11 : ¬ p false 0 2 := fun t => c12607 h t _x20 _x7 _x29 _x27
  have h12 : p true 0 2 := Classical.byContradiction (fun t => c2 h h11 t)
  have h13 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h14 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h15 : ¬ p true 0 4 := fun t => c629 h t h12 h10 _x38 h8 h13
  have h16 : ¬ p true 1 4 := fun t => c749 h t h14 h10 _x38 h8 h13
  have h17 : ¬ p false 2 5 := fun t => c12672 h t _x38 _x37 _x20 _x7 _x29 _x27
  have h18 : p true 2 5 := Classical.byContradiction (fun t => c14 h h17 t)
  have h19 : p false 1 6 := Classical.byContradiction (fun t => c1577 h h11 _x7 h9 h17 t h0 _x20 h7)
  have h20 : ¬ p true 4 5 := fun t => c12673 h t h18 h16 h15 _x38 h1 h10 h12 h13 h14 _x29 _x27
  have h21 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h20)
  have h22 : ¬ p false 0 3 := fun t => c566 h h3 t h6 h21 h2 h19
  have h23 : p true 0 3 := Classical.byContradiction (fun t => c3 h h22 t)
  have h24 : ¬ p true 1 6 := fun t => c321 h h23 h12 h14 t h8 _x38
  have h25 : ¬ p true 1 5 := fun t => c317 h h23 h12 h14 t h8 h1
  have h26 : ¬ p true 2 4 := fun t => c645 h h23 h12 t h13 h8 _x38
  have h27 : ¬ p true 0 1 := fun t => c269 h h23 t h14 h18 h8 h1
  exact c1296 h h27 _x29 h25 h24 h15 h26 _x37 h20
theorem c12675 (_x37 : ¬ p true 3 4) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : ¬ p false 2 3 := fun t => c12666 h t _x20 _x7 _x29 _x27
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c12650 h t _x20 _x7 _x29 _x27)
  have h2 : ¬ p false 0 2 := fun t => c12607 h t _x20 _x7 _x29 _x27
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c12529 h t _x20 _x7 _x29 _x27)
  have h4 : p false 0 1 := Classical.byContradiction (fun t => c12373 h t _x20 _x7 _x29 _x27)
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h7 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h8 : ¬ p false 5 6 := fun t => c594 h h6 h1 h7 h5 h3 t
  have h9 : ¬ p false 3 6 := fun t => c12668 h t _x37 _x20 _x7 _x29 _x27
  have h10 : ¬ p true 3 5 := fun t => c12674 h t _x37 _x20 _x7 _x29 _x27
  have h11 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h10)
  have h12 : ¬ p false 1 6 := fun t => c598 h h6 h1 h7 h11 h3 t
  have h13 : p false 2 5 := Classical.byContradiction (fun t => c1577 h h2 _x7 h0 t h12 h9 _x20 h8)
  have h14 : p false 2 4 := Classical.byContradiction (fun t => c1582 h h2 _x7 h0 t h12 h9 _x20 h8)
  exact c42 h h1 h4 h5 h11 h13 h14
theorem c12676 (_x9 : ¬ p false 1 4) (_x14 : p false 2 5) (_x38 : p true 3 5) (_x18 : p false 3 6) (_x37 : p true 3 4) (_x12 : ¬ p false 2 3) (_x4 : p false 0 4) (_x2 : ¬ p false 0 2) (_x10 : p false 1 5) (_x1 : p false 0 1) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x8 : p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p false 4 5 := fun t => c602 h _x6 _x4 t _x10 _x8 _x18
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h3 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h6 : ¬ p true 5 6 := fun t => c749 h h5 h4 h1 _x38 t h3
  have h7 : ¬ p true 0 5 := fun t => c75 h t h2 h4 h5 _x37 _x38
  have h8 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h6)
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h7)
  have h10 : ¬ p false 3 4 := fun t => c594 h _x6 _x4 t _x8 _x10 h8
  have h11 : ¬ p false 2 6 := fun t => c282 h h9 _x1 _x8 _x18 t _x14
  exact c1477 h _x2 _x7 _x12 h11 _x9 h10 h0 _x20
theorem c12677 (_x14 : p false 2 5) (_x38 : p true 3 5) (_x18 : p false 3 6) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c12529 h t _x20 _x7 _x29 _x27)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h4 : p false 0 4 := Classical.byContradiction (fun t => c12650 h t _x20 _x7 _x29 _x27)
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h6 : ¬ p false 4 5 := fun t => c602 h h3 h4 t h2 h5 _x18
  have h7 : p true 4 5 := Classical.byContradiction (fun t => c19 h h6 t)
  have h8 : ¬ p false 2 3 := fun t => c12666 h t _x20 _x7 _x29 _x27
  have h9 : p true 2 3 := Classical.byContradiction (fun t => c12 h h8 t)
  have h10 : ¬ p true 1 6 := fun t => c747 h t h0 h9 _x38 h7 h1
  have h11 : p true 3 4 := Classical.byContradiction (fun t => c12675 h t _x20 _x7 _x29 _x27)
  have h12 : ¬ p false 0 2 := fun t => c12607 h t _x20 _x7 _x29 _x27
  have h13 : p true 0 2 := Classical.byContradiction (fun t => c2 h h12 t)
  have h14 : p false 0 1 := Classical.byContradiction (fun t => c12373 h t _x20 _x7 _x29 _x27)
  have h15 : p false 1 4 := Classical.byContradiction (fun t => c12676 h t _x14 _x38 _x18 h11 h8 h4 h12 h2 h14 _x20 _x7 h5 h3)
  have h16 : ¬ p false 2 6 := fun t => c470 h h3 h4 h15 h2 _x14 t
  have h17 : p true 2 6 := Classical.byContradiction (fun t => c15 h h16 t)
  have h18 : ¬ p true 0 3 := fun t => c665 h t h13 h17 h1 h7 _x38
  have h19 : ¬ p true 1 5 := fun t => c783 h t h0 h17 h1 h11 _x38
  have h20 : ¬ p true 0 5 := fun t => c663 h t h13 h17 h1 h11 _x38
  have h21 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h18)
  have h22 : ¬ p false 5 6 := fun t => c584 h h4 h21 _x18 t h2 h15
  have h23 : p true 5 6 := Classical.byContradiction (fun t => c21 h h22 t)
  have h24 : ¬ p true 0 4 := fun t => c629 h t h13 h9 _x38 h23 h1
  have h25 : ¬ p true 1 4 := fun t => c749 h t h0 h9 _x38 h23 h1
  exact c887 h h18 h24 h20 _x27 _x29 h25 h19 h10
theorem c12678 (_x9 : ¬ p false 1 4) (_x14 : ¬ p false 2 5) (_x38 : p true 3 5) (_x19 : ¬ p false 4 5) (_x12 : ¬ p false 2 3) (_x4 : p false 0 4) (_x2 : ¬ p false 0 2) (_x10 : p false 1 5) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x8 : p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h4 : p false 3 4 := Classical.byContradiction (fun t => c1482 h _x2 _x7 _x12 _x14 _x9 t _x19 _x20)
  have h5 : ¬ p true 5 6 := fun t => c749 h h3 h2 h0 _x38 t h1
  have h6 : ¬ p false 5 6 := fun t => c594 h _x6 _x4 h4 _x8 _x10 t
  exact c21 h h6 h5
theorem c12679 (_x42 : p true 5 6) (_x35 : p true 2 5) (_x32 : ¬ p true 1 6) (_x38 : p true 3 5) (_x37 : p true 3 4) (_x33 : p true 2 3) (_x23 : p true 0 2) (_x41 : p true 4 6) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : ¬ p true 1 5 := fun t => c745 h t _x28 _x33 _x37 _x41 _x42
  have h1 : ¬ p true 0 5 := fun t => c625 h t _x23 _x33 _x37 _x41 _x42
  have h2 : ¬ p true 0 4 := fun t => c629 h t _x23 _x33 _x38 _x42 _x41
  have h3 : ¬ p true 1 4 := fun t => c749 h t _x28 _x33 _x38 _x42 _x41
  have h4 : ¬ p true 0 3 := fun t => c657 h t _x23 _x35 _x42 _x41 _x37
  exact c887 h h4 h2 h1 _x27 _x29 h3 h0 _x32
theorem c12680 (_x38 : p true 3 5) (_x18 : p false 3 6) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c12529 h t _x20 _x7 _x29 _x27)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c12650 h t _x20 _x7 _x29 _x27)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : ¬ p false 4 5 := fun t => c602 h h1 h2 t h0 h3 _x18
  have h5 : p true 4 5 := Classical.byContradiction (fun t => c19 h h4 t)
  have h6 : p true 3 4 := Classical.byContradiction (fun t => c12675 h t _x20 _x7 _x29 _x27)
  have h7 : ¬ p false 2 3 := fun t => c12666 h t _x20 _x7 _x29 _x27
  have h8 : p true 2 3 := Classical.byContradiction (fun t => c12 h h7 t)
  have h9 : ¬ p false 0 2 := fun t => c12607 h t _x20 _x7 _x29 _x27
  have h10 : p true 0 2 := Classical.byContradiction (fun t => c2 h h9 t)
  have h11 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h12 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h13 : ¬ p true 1 6 := fun t => c747 h t h12 h8 _x38 h5 h11
  have h14 : ¬ p false 2 5 := fun t => c12677 h t _x38 _x18 _x20 _x7 _x29 _x27
  have h15 : p true 2 5 := Classical.byContradiction (fun t => c14 h h14 t)
  have h16 : p false 1 4 := Classical.byContradiction (fun t => c12678 h t h14 _x38 h4 h7 h2 h9 h0 _x20 _x7 h3 h1)
  have h17 : ¬ p true 5 6 := fun t => c12679 h t h15 h13 _x38 h6 h8 h10 h11 h12 _x29 _x27
  have h18 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h17)
  have h19 : ¬ p false 0 5 := fun t => c588 h t h2 h16 h3 _x18 h18
  have h20 : ¬ p false 0 3 := fun t => c584 h h2 t _x18 h18 h0 h16
  have h21 : p true 0 5 := Classical.byContradiction (fun t => c5 h h19 t)
  have h22 : p true 0 3 := Classical.byContradiction (fun t => c3 h h20 t)
  have h23 : ¬ p true 1 4 := fun t => c75 h h21 h10 h12 t h6 _x38
  have h24 : ¬ p true 2 6 := fun t => c663 h h21 h10 t h11 h6 _x38
  have h25 : ¬ p true 0 1 := fun t => c23 h h21 t h12 h8 h6 h5
  have h26 : ¬ p true 3 6 := fun t => c631 h h21 h10 h8 t h11 h5
  have h27 : ¬ p true 1 5 := fun t => c81 h h22 h10 h12 t h5 h6
  exact c1395 h h25 _x29 h23 h27 _x27 h24 h26 h17
theorem c12681 (_x16 : p false 3 4) (_x17 : p false 3 5) (_x40 : p true 4 5) (_x37 : p true 3 4) (_x33 : p true 2 3) (_x4 : p false 0 4) (_x10 : p false 1 5) (_x28 : p true 1 2) (_x8 : p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p false 5 6 := fun t => c594 h _x6 _x4 _x16 _x8 _x10 t
  have h1 : ¬ p false 1 6 := fun t => c598 h _x6 _x4 _x16 _x17 _x10 t
  have h2 : p true 5 6 := Classical.byContradiction (fun t => c21 h h0 t)
  have h3 : p true 1 6 := Classical.byContradiction (fun t => c11 h h1 t)
  exact c743 h h3 _x28 _x33 _x37 _x40 h2
theorem c12682 (_x18 : p false 3 6) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 3 4 := Classical.byContradiction (fun t => c12675 h t _x20 _x7 _x29 _x27)
  have h1 : ¬ p false 2 3 := fun t => c12666 h t _x20 _x7 _x29 _x27
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c12 h h1 t)
  have h3 : p false 0 4 := Classical.byContradiction (fun t => c12650 h t _x20 _x7 _x29 _x27)
  have h4 : ¬ p false 0 2 := fun t => c12607 h t _x20 _x7 _x29 _x27
  have h5 : p false 1 5 := Classical.byContradiction (fun t => c12529 h t _x20 _x7 _x29 _x27)
  have h6 : p false 0 1 := Classical.byContradiction (fun t => c12373 h t _x20 _x7 _x29 _x27)
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h9 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h10 : ¬ p false 4 5 := fun t => c602 h h9 h3 t h5 h8 _x18
  have h11 : p true 4 5 := Classical.byContradiction (fun t => c19 h h10 t)
  have h12 : ¬ p true 3 5 := fun t => c12680 h t _x18 _x20 _x7 _x29 _x27
  have h13 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h12)
  have h14 : ¬ p false 1 4 := fun t => c590 h h9 h3 t h5 h13 _x18
  have h15 : ¬ p false 3 4 := fun t => c12681 h t h13 h11 h0 h2 h3 h5 h7 h8 h9
  have h16 : p false 2 5 := Classical.byContradiction (fun t => c1482 h h4 _x7 h1 t h14 h15 h10 _x20)
  have h17 : p false 2 6 := Classical.byContradiction (fun t => c1477 h h4 _x7 h1 t h14 h15 h10 _x20)
  exact c278 h h9 h6 h8 h13 h16 h17
theorem c12683 (_x9 : ¬ p false 1 4) (_x14 : p false 2 5) (_x38 : p true 3 5) (_x18 : ¬ p false 3 6) (_x37 : p true 3 4) (_x12 : ¬ p false 2 3) (_x4 : p false 0 4) (_x2 : ¬ p false 0 2) (_x10 : p false 1 5) (_x1 : p false 0 1) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x8 : p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h3 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h6 : ¬ p false 3 4 := fun t => c12669 h _x9 _x18 t _x12 h2 _x10 _x1 _x20 _x7 _x6
  have h7 : ¬ p true 5 6 := fun t => c749 h h5 h4 h1 _x38 t h3
  have h8 : ¬ p true 2 5 := fun t => c769 h h5 h4 t _x38 h0 h3
  have h9 : ¬ p true 0 3 := fun t => c197 h t h2 h4 h5 h3 h0
  have h10 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h7)
  have h11 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h9)
  have h12 : ¬ p false 2 6 := fun t => c350 h _x6 h11 _x8 _x10 _x14 t
  have h13 : ¬ p false 2 4 := fun t => c112 h _x4 h11 _x8 _x10 _x14 t
  have h14 : p true 2 6 := Classical.byContradiction (fun t => c15 h h12 t)
  have h15 : p false 4 5 := Classical.byContradiction (fun t => c1477 h _x2 _x7 _x12 h12 _x9 h6 t _x20)
  have h16 : p true 2 4 := Classical.byContradiction (fun t => c13 h h13 t)
  have h17 : ¬ p false 1 6 := fun t => c560 h _x4 h11 _x8 t h10 h15
  have h18 : ¬ p true 1 6 := fun t => c3854 h h16 h14 _x38 h0 t _x37 h1 h5 h7 h8 h4
  exact c11 h h17 h18
theorem c12684 (_x16 : p false 3 4) (_x19 : p false 4 5) (_x21 : ¬ p false 5 6) (_x5 : p false 0 5) (_x14 : p false 2 5) (_x18 : ¬ p false 3 6) (_x12 : ¬ p false 2 3) (_x2 : ¬ p false 0 2) (_x1 : p false 0 1) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x8 : p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p false 2 4 := fun t => c38 h _x5 _x1 _x8 _x16 t _x14
  have h1 : ¬ p false 1 6 := fun t => c620 h _x6 _x5 _x19 _x16 _x8 t
  exact c1582 h _x2 _x7 _x12 h0 h1 _x18 _x20 _x21
theorem c12685 (_x32 : p true 1 6) (_x42 : p true 5 6) (_x9 : p false 1 4) (_x5 : p false 0 5) (_x14 : p false 2 5) (_x38 : p true 3 5) (_x37 : p true 3 4) (_x23 : p true 0 2) (_x41 : p true 4 6) (_x28 : p true 1 2) (_x8 : p false 1 3) : False := by
  have h0 : ¬ p true 0 3 := fun t => c201 h t _x23 _x28 _x32 _x41 _x37
  have h1 : ¬ p true 2 4 := fun t => c755 h _x32 _x28 t _x37 _x38 _x42
  have h2 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h0)
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h1)
  exact c110 h _x5 h2 _x8 _x9 h3 _x14
theorem c12686 (_x42 : p true 5 6) (_x9 : p false 1 4) (_x26 : ¬ p true 0 5) (_x14 : p false 2 5) (_x38 : p true 3 5) (_x37 : p true 3 4) (_x33 : p true 2 3) (_x4 : p false 0 4) (_x23 : p true 0 2) (_x10 : p false 1 5) (_x41 : p true 4 6) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h1 : ¬ p false 2 6 := fun t => c470 h h0 _x4 _x9 _x10 _x14 t
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h h1 t)
  have h3 : ¬ p true 1 5 := fun t => c783 h t _x28 h2 _x41 _x37 _x38
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h6 : ¬ p true 0 4 := fun t => c629 h t _x23 _x33 _x38 _x42 _x41
  have h7 : ¬ p true 1 4 := fun t => c749 h t _x28 _x33 _x38 _x42 _x41
  have h8 : ¬ p true 1 6 := fun t => c12685 h t _x42 _x9 h4 _x14 _x38 _x37 _x23 _x41 _x28 h5
  have h9 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h8)
  have h10 : p true 0 3 := Classical.byContradiction (fun t => c887 h t h6 _x26 _x27 _x29 h7 h3 h8)
  have h11 : ¬ p false 2 4 := fun t => c478 h h0 _x4 t _x14 _x10 h9
  have h12 : ¬ p true 2 4 := fun t => c645 h h10 _x23 t _x41 _x42 _x38
  exact c13 h h11 h12
theorem c12687 (_x14 : p false 2 5) (_x38 : p true 3 5) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : ¬ p false 3 6 := fun t => c12682 h t _x20 _x7 _x29 _x27
  have h1 : p true 3 6 := Classical.byContradiction (fun t => c18 h h0 t)
  have h2 : p true 3 4 := Classical.byContradiction (fun t => c12675 h t _x20 _x7 _x29 _x27)
  have h3 : ¬ p false 2 3 := fun t => c12666 h t _x20 _x7 _x29 _x27
  have h4 : p true 2 3 := Classical.byContradiction (fun t => c12 h h3 t)
  have h5 : p false 0 4 := Classical.byContradiction (fun t => c12650 h t _x20 _x7 _x29 _x27)
  have h6 : ¬ p false 0 2 := fun t => c12607 h t _x20 _x7 _x29 _x27
  have h7 : p true 0 2 := Classical.byContradiction (fun t => c2 h h6 t)
  have h8 : p false 1 5 := Classical.byContradiction (fun t => c12529 h t _x20 _x7 _x29 _x27)
  have h9 : p false 0 1 := Classical.byContradiction (fun t => c12373 h t _x20 _x7 _x29 _x27)
  have h10 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h11 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h12 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h13 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h14 : ¬ p true 0 5 := fun t => c12671 h t _x14 _x38 h1 h5 h7 h8 h10 h11 h13
  have h15 : p false 1 4 := Classical.byContradiction (fun t => c12683 h t _x14 _x38 h0 h2 h3 h5 h6 h8 h9 _x20 _x7 h12 h13)
  have h16 : ¬ p false 2 6 := fun t => c470 h h13 h5 h15 h8 _x14 t
  have h17 : p true 2 6 := Classical.byContradiction (fun t => c15 h h16 t)
  have h18 : ¬ p true 1 5 := fun t => c783 h t h11 h17 h10 h2 _x38
  have h19 : ¬ p true 5 6 := fun t => c12686 h t h15 h14 _x14 _x38 h2 h4 h5 h7 h8 h10 h11 _x29 _x27
  have h20 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h19)
  have h21 : ¬ p false 3 4 := fun t => c594 h h13 h5 t h12 h8 h20
  have h22 : ¬ p false 2 4 := fun t => c394 h h13 h9 h15 t _x14 h20
  have h23 : ¬ p false 3 5 := fun t => c586 h h13 h5 h15 h12 t h20
  have h24 : ¬ p false 4 5 := fun t => c11333 h h21 t h20 h0 _x7 h6 h16 h15 h23 h22 h13
  have h25 : p true 4 5 := Classical.byContradiction (fun t => c19 h h24 t)
  have h26 : ¬ p true 1 6 := fun t => c747 h t h11 h4 _x38 h25 h10
  have h27 : ¬ p true 1 4 := fun t => c781 h t h11 h17 h1 _x38 h25
  have h28 : ¬ p true 0 3 := fun t => c665 h t h7 h17 h10 h25 _x38
  have h29 : ¬ p true 0 4 := fun t => c661 h t h7 h17 h1 _x38 h25
  exact c887 h h28 h29 h14 _x27 _x29 h27 h18 h26
theorem c12688 (_x38 : p true 3 5) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : ¬ p false 3 6 := fun t => c12682 h t _x20 _x7 _x29 _x27
  have h1 : p true 3 6 := Classical.byContradiction (fun t => c18 h h0 t)
  have h2 : p true 3 4 := Classical.byContradiction (fun t => c12675 h t _x20 _x7 _x29 _x27)
  have h3 : ¬ p false 2 3 := fun t => c12666 h t _x20 _x7 _x29 _x27
  have h4 : p true 2 3 := Classical.byContradiction (fun t => c12 h h3 t)
  have h5 : p false 0 4 := Classical.byContradiction (fun t => c12650 h t _x20 _x7 _x29 _x27)
  have h6 : ¬ p false 0 2 := fun t => c12607 h t _x20 _x7 _x29 _x27
  have h7 : p true 0 2 := Classical.byContradiction (fun t => c2 h h6 t)
  have h8 : p false 1 5 := Classical.byContradiction (fun t => c12529 h t _x20 _x7 _x29 _x27)
  have h9 : p false 0 1 := Classical.byContradiction (fun t => c12373 h t _x20 _x7 _x29 _x27)
  have h10 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h11 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h12 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h13 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h14 : ¬ p false 2 5 := fun t => c12687 h t _x38 _x20 _x7 _x29 _x27
  have h15 : p true 2 5 := Classical.byContradiction (fun t => c14 h h14 t)
  have h16 : ¬ p true 1 6 := fun t => c767 h t h11 h15 _x38 h2 h10
  have h17 : ¬ p true 1 4 := fun t => c769 h t h11 h15 _x38 h1 h10
  have h18 : ¬ p true 0 4 := fun t => c649 h t h7 h15 _x38 h1 h10
  have h19 : ¬ p true 5 6 := fun t => c12679 h t h15 h16 _x38 h2 h4 h7 h10 h11 _x29 _x27
  have h20 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h17)
  have h21 : ¬ p true 4 5 := fun t => c12673 h t h15 h17 h18 _x38 h1 h4 h7 h10 h11 _x29 _x27
  have h22 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h19)
  have h23 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h21)
  have h24 : ¬ p false 3 4 := fun t => c594 h h13 h5 t h12 h8 h22
  have h25 : ¬ p false 3 5 := fun t => c586 h h13 h5 h20 h12 t h22
  have h26 : ¬ p false 0 3 := fun t => c550 h h13 t h12 h20 h23 h22
  have h27 : p false 2 6 := Classical.byContradiction (fun t => c1423 h h6 _x7 h14 t h26 h24 h25 h0)
  have h28 : p false 2 4 := Classical.byContradiction (fun t => c1433 h h6 _x7 t h14 h26 h24 h25 h0)
  exact c414 h h5 h9 h8 h22 h27 h28
theorem c12689 (_x21 : ¬ p false 5 6) (_x13 : ¬ p false 2 4) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h1 : ¬ p true 3 5 := fun t => c12688 h t _x20 _x7 _x29 _x27
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h1)
  have h3 : ¬ p false 3 6 := fun t => c12682 h t _x20 _x7 _x29 _x27
  have h4 : p true 3 6 := Classical.byContradiction (fun t => c18 h h3 t)
  have h5 : p true 3 4 := Classical.byContradiction (fun t => c12675 h t _x20 _x7 _x29 _x27)
  have h6 : ¬ p false 2 3 := fun t => c12666 h t _x20 _x7 _x29 _x27
  have h7 : p true 2 3 := Classical.byContradiction (fun t => c12 h h6 t)
  have h8 : p false 0 4 := Classical.byContradiction (fun t => c12650 h t _x20 _x7 _x29 _x27)
  have h9 : ¬ p false 0 2 := fun t => c12607 h t _x20 _x7 _x29 _x27
  have h10 : p true 0 2 := Classical.byContradiction (fun t => c2 h h9 t)
  have h11 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h12 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h13 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h14 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h15 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h16 : p false 1 6 := Classical.byContradiction (fun t => c1582 h h9 _x7 h6 _x13 t h3 _x20 _x21)
  have h17 : ¬ p true 1 5 := fun t => c745 h t h12 h7 h5 h11 h15
  have h18 : ¬ p true 0 5 := fun t => c625 h t h10 h7 h5 h11 h15
  have h19 : ¬ p false 4 5 := fun t => c604 h h14 h8 t h2 h13 h16
  have h20 : p true 4 5 := Classical.byContradiction (fun t => c19 h h19 t)
  have h21 : ¬ p true 0 4 := fun t => c633 h t h10 h7 h4 h15 h20
  have h22 : ¬ p true 1 6 := fun t => c743 h t h12 h7 h5 h20 h15
  have h23 : ¬ p true 0 3 := fun t => c641 h t h10 h0 h20 h15 h4
  have h24 : ¬ p true 1 4 := fun t => c753 h t h12 h7 h4 h15 h20
  exact c887 h h23 h21 h18 _x27 _x29 h24 h17 h22
theorem c12690 (_x14 : p false 2 5) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : ¬ p true 3 5 := fun t => c12688 h t _x20 _x7 _x29 _x27
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h0)
  have h2 : ¬ p false 3 6 := fun t => c12682 h t _x20 _x7 _x29 _x27
  have h3 : p true 3 6 := Classical.byContradiction (fun t => c18 h h2 t)
  have h4 : p true 3 4 := Classical.byContradiction (fun t => c12675 h t _x20 _x7 _x29 _x27)
  have h5 : ¬ p false 2 3 := fun t => c12666 h t _x20 _x7 _x29 _x27
  have h6 : p true 2 3 := Classical.byContradiction (fun t => c12 h h5 t)
  have h7 : p false 0 4 := Classical.byContradiction (fun t => c12650 h t _x20 _x7 _x29 _x27)
  have h8 : ¬ p false 0 2 := fun t => c12607 h t _x20 _x7 _x29 _x27
  have h9 : p true 0 2 := Classical.byContradiction (fun t => c2 h h8 t)
  have h10 : p false 1 5 := Classical.byContradiction (fun t => c12529 h t _x20 _x7 _x29 _x27)
  have h11 : p false 0 1 := Classical.byContradiction (fun t => c12373 h t _x20 _x7 _x29 _x27)
  have h12 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h13 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h14 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h15 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h16 : ¬ p false 2 6 := fun t => c278 h h15 h11 h14 h1 _x14 t
  have h17 : ¬ p false 2 4 := fun t => c42 h h7 h11 h14 h1 _x14 t
  have h18 : p true 2 6 := Classical.byContradiction (fun t => c15 h h16 t)
  have h19 : p true 2 4 := Classical.byContradiction (fun t => c13 h h17 t)
  have h20 : p false 5 6 := Classical.byContradiction (fun t => c12689 h t h17 _x20 _x7 _x29 _x27)
  have h21 : ¬ p false 3 4 := fun t => c594 h h15 h7 t h14 h10 h20
  have h22 : ¬ p false 1 4 := fun t => c586 h h15 h7 t h14 h1 h20
  have h23 : p true 1 4 := Classical.byContradiction (fun t => c9 h h22 t)
  have h24 : p false 4 5 := Classical.byContradiction (fun t => c1477 h h8 _x7 h5 h16 h22 h21 t _x20)
  have h25 : ¬ p true 0 3 := fun t => c197 h t h9 h13 h23 h12 h3
  have h26 : ¬ p true 0 1 := fun t => c177 h h9 t h23 h12 h3 h6
  have h27 : ¬ p false 1 6 := fun t => c604 h h15 h7 h24 h1 h14 t
  have h28 : p true 1 6 := Classical.byContradiction (fun t => c11 h h27 t)
  have h29 : ¬ p true 0 4 := fun t => c199 h t h9 h13 h28 h3 h4
  have h30 : ¬ p true 4 5 := fun t => c12587 h t h19 h28 h18 h0 h3 h4 h23 h6 h12 h13
  have h31 : p true 2 5 := Classical.byContradiction (fun t => c11543 h t h26 _x27 h3 h18 h29 h25 h4 h28 h6 h23 h13 h30 h19)
  have h32 : ¬ p true 5 6 := fun t => c835 h h28 h23 h4 h6 h31 t
  have h33 : ¬ p true 1 5 := fun t => c841 h t h23 h4 h3 h18 h31
  exact c10448 h h28 h26 h29 h33 h18 h9 h30 h32 h4 h23 h31 _x27
theorem c12691 (_x21 : ¬ p false 5 6) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : ¬ p false 2 5 := fun t => c12690 h t _x20 _x7 _x29 _x27
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h h0 t)
  have h2 : ¬ p true 3 5 := fun t => c12688 h t _x20 _x7 _x29 _x27
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h2)
  have h4 : ¬ p false 3 6 := fun t => c12682 h t _x20 _x7 _x29 _x27
  have h5 : p true 3 6 := Classical.byContradiction (fun t => c18 h h4 t)
  have h6 : p true 3 4 := Classical.byContradiction (fun t => c12675 h t _x20 _x7 _x29 _x27)
  have h7 : ¬ p false 2 3 := fun t => c12666 h t _x20 _x7 _x29 _x27
  have h8 : p true 2 3 := Classical.byContradiction (fun t => c12 h h7 t)
  have h9 : p false 0 4 := Classical.byContradiction (fun t => c12650 h t _x20 _x7 _x29 _x27)
  have h10 : ¬ p false 0 2 := fun t => c12607 h t _x20 _x7 _x29 _x27
  have h11 : p true 0 2 := Classical.byContradiction (fun t => c2 h h10 t)
  have h12 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h13 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h14 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h15 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h16 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h17 : p false 1 6 := Classical.byContradiction (fun t => c1577 h h10 _x7 h7 h0 t h4 _x20 _x21)
  have h18 : ¬ p true 1 5 := fun t => c745 h t h13 h8 h6 h12 h16
  have h19 : ¬ p true 0 5 := fun t => c625 h t h11 h8 h6 h12 h16
  have h20 : ¬ p true 1 4 := fun t => c775 h t h13 h1 h16 h5 h6
  have h21 : ¬ p true 0 4 := fun t => c655 h t h11 h1 h16 h5 h6
  have h22 : ¬ p true 0 3 := fun t => c657 h t h11 h1 h16 h12 h6
  have h23 : ¬ p false 4 5 := fun t => c604 h h15 h9 t h3 h14 h17
  have h24 : p true 1 6 := Classical.byContradiction (fun t => c887 h h22 h21 h19 _x27 _x29 h20 h18 t)
  have h25 : p true 4 5 := Classical.byContradiction (fun t => c19 h h23 t)
  exact c771 h h24 h13 h1 h25 h6 h5
theorem c12692 (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h3 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h4 : p false 1 5 := Classical.byContradiction (fun t => c12529 h t _x20 _x7 _x29 _x27)
  have h5 : ¬ p false 0 2 := fun t => c12607 h t _x20 _x7 _x29 _x27
  have h6 : p true 0 2 := Classical.byContradiction (fun t => c2 h h5 t)
  have h7 : p false 0 4 := Classical.byContradiction (fun t => c12650 h t _x20 _x7 _x29 _x27)
  have h8 : ¬ p false 2 3 := fun t => c12666 h t _x20 _x7 _x29 _x27
  have h9 : p true 2 3 := Classical.byContradiction (fun t => c12 h h8 t)
  have h10 : p true 3 4 := Classical.byContradiction (fun t => c12675 h t _x20 _x7 _x29 _x27)
  have h11 : ¬ p false 3 6 := fun t => c12682 h t _x20 _x7 _x29 _x27
  have h12 : p true 3 6 := Classical.byContradiction (fun t => c18 h h11 t)
  have h13 : ¬ p true 3 5 := fun t => c12688 h t _x20 _x7 _x29 _x27
  have h14 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h13)
  have h15 : ¬ p false 2 5 := fun t => c12690 h t _x20 _x7 _x29 _x27
  have h16 : p true 2 5 := Classical.byContradiction (fun t => c14 h h15 t)
  have h17 : p false 5 6 := Classical.byContradiction (fun t => c12691 h t _x20 _x7 _x29 _x27)
  have h18 : ¬ p false 3 4 := fun t => c594 h h2 h7 t h1 h4 h17
  have h19 : ¬ p false 1 4 := fun t => c586 h h2 h7 t h1 h14 h17
  have h20 : p true 1 4 := Classical.byContradiction (fun t => c9 h h19 t)
  have h21 : p false 4 5 := Classical.byContradiction (fun t => c1482 h h5 _x7 h8 h15 h19 h18 t _x20)
  have h22 : ¬ p true 0 3 := fun t => c197 h t h6 h0 h20 h3 h12
  have h23 : ¬ p true 0 1 := fun t => c177 h h6 t h20 h3 h12 h9
  have h24 : ¬ p true 5 6 := fun t => c775 h h20 h0 h16 t h12 h10
  have h25 : ¬ p true 1 5 := fun t => c849 h t h20 h3 h12 h9 h16
  have h26 : ¬ p false 1 6 := fun t => c604 h h2 h7 h21 h14 h1 t
  have h27 : p true 1 6 := Classical.byContradiction (fun t => c11 h h26 t)
  have h28 : ¬ p true 0 4 := fun t => c199 h t h6 h0 h27 h12 h10
  have h29 : ¬ p true 4 5 := fun t => c843 h h27 h20 t h16 h9 h12
  exact c1093 h h23 h22 h28 _x27 h25 h13 h29 h24
theorem c12693 (_x42 : p true 5 6) (_x39 : ¬ p true 3 6) (_x22 : p true 0 1) (_x36 : ¬ p true 2 6) (_x41 : p true 4 6) (_x25 : p true 0 4) (_x30 : p true 1 4) (_x26 : p true 0 5) (_x38 : p true 3 5) (_x37 : ¬ p true 3 4) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) : False := by
  have h0 : ¬ p true 0 2 := fun t => c433 h _x26 t _x28 _x30 _x41 _x42
  have h1 : ¬ p true 2 5 := fun t => c389 h _x25 _x22 _x28 t _x42 _x41
  have h2 : ¬ p true 2 4 := fun t => c385 h _x26 _x22 _x28 t _x41 _x42
  have h3 : ¬ p true 0 3 := fun t => c525 h t _x22 _x30 _x41 _x42 _x38
  exact c1445 h h0 h2 h1 _x36 h3 _x29 _x37 _x39
theorem c12694 (_x41 : p true 4 6) (_x25 : p true 0 4) (_x18 : p false 3 6) (_x12 : p false 2 3) (_x14 : p false 2 5) (_x2 : p false 0 2) (_x37 : ¬ p true 3 4) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 _x27)
  have h3 : ¬ p false 1 4 := fun t => c202 h h1 _x2 _x12 h0 t h2
  have h4 : p true 1 4 := Classical.byContradiction (fun t => c9 h h3 t)
  have h5 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h6 : ¬ p false 3 5 := fun t => c646 h h1 _x2 _x14 t h5 h2
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c17 h h6 t)
  have h8 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h9 : ¬ p false 0 5 := fun t => c730 h h1 t _x14 _x12 h5 h2
  have h10 : p true 0 5 := Classical.byContradiction (fun t => c5 h h9 t)
  have h11 : ¬ p true 2 3 := fun t => c131 h h10 _x25 h4 h8 t h7
  have h12 : ¬ p false 4 5 := fun t => c650 h h1 _x2 _x14 t h5 _x18
  have h13 : p true 4 5 := Classical.byContradiction (fun t => c19 h h12 t)
  have h14 : ¬ p false 1 5 := fun t => c330 h h1 _x2 _x14 t h0 _x18
  have h15 : p true 1 5 := Classical.byContradiction (fun t => c10 h h14 t)
  have h16 : ¬ p true 2 6 := fun t => c489 h h10 _x25 _x41 t h8 h15
  have h17 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h16)
  have h18 : ¬ p false 0 1 := fun t => c160 h _x2 t h0 h5 h2 h17
  have h19 : p true 0 1 := Classical.byContradiction (fun t => c1 h h18 t)
  have h20 : ¬ p true 3 6 := fun t => c529 h _x25 h19 h15 h7 t _x41
  have h21 : ¬ p true 5 6 := fun t => c12693 h t h20 h19 h16 _x41 _x25 h4 h10 h7 _x37 h8 _x29
  have h22 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h21)
  have h23 : ¬ p false 0 3 := fun t => c656 h t _x2 _x14 h22 h2 h5
  have h24 : p true 0 3 := Classical.byContradiction (fun t => c3 h h23 t)
  have h25 : ¬ p true 2 5 := fun t => c129 h _x25 h24 h7 t h8 h4
  have h26 : ¬ p true 0 2 := fun t => c77 h h24 t h8 h4 h13 h7
  have h27 : ¬ p true 2 4 := fun t => c127 h _x25 h24 h7 h15 h8 t
  have h28 : ¬ p true 1 6 := fun t => c573 h _x25 h24 h7 h15 t _x41
  exact c1595 h h26 h11 h27 h25 _x27 h28 h20 h21
theorem c12695 (_x21 : ¬ p false 5 6) (_x41 : ¬ p true 4 6) (_x25 : p true 0 4) (_x31 : p true 1 5) (_x19 : ¬ p false 4 5) (_x9 : ¬ p false 1 4) (_x5 : ¬ p false 0 5) (_x17 : ¬ p false 3 5) (_x2 : p false 0 2) (_x37 : ¬ p true 3 4) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h4 : ¬ p true 2 3 := fun t => c131 h h3 _x25 h0 h2 t h1
  have h5 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 _x27)
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h9 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h10 : ¬ p true 2 6 := fun t => c469 h h3 _x25 h0 h2 t h9
  have h11 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h10)
  have h12 : ¬ p false 0 1 := fun t => c160 h _x2 t h7 h5 h6 h11
  have h13 : p false 1 6 := Classical.byContradiction (fun t => c1323 h h12 _x7 _x9 t _x5 _x17 _x19 _x21)
  have h14 : ¬ p false 2 4 := fun t => c214 h h8 _x2 t h5 h7 h13
  have h15 : p true 2 4 := Classical.byContradiction (fun t => c13 h h14 t)
  have h16 : ¬ p true 1 6 := fun t => c477 h h3 _x25 h15 h2 t h9
  have h17 : ¬ p true 0 3 := fun t => c127 h _x25 t h1 _x31 h2 h15
  exact c1761 h h17 _x29 h4 _x37 _x27 h16 h10 _x41
theorem c12696 (_x25 : p true 0 4) (_x18 : p false 3 6) (_x12 : p false 2 3) (_x14 : p false 2 5) (_x2 : p false 0 2) (_x37 : ¬ p true 3 4) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h2 : ¬ p false 4 5 := fun t => c650 h h0 _x2 _x14 t h1 _x18
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c19 h h2 t)
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h5 : ¬ p false 1 5 := fun t => c330 h h0 _x2 _x14 t h4 _x18
  have h6 : p true 1 5 := Classical.byContradiction (fun t => c10 h h5 t)
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 _x27)
  have h8 : ¬ p false 1 4 := fun t => c202 h h0 _x2 _x12 h4 t h7
  have h9 : p true 1 4 := Classical.byContradiction (fun t => c9 h h8 t)
  have h10 : ¬ p false 0 5 := fun t => c730 h h0 t _x14 _x12 h1 h7
  have h11 : p true 0 5 := Classical.byContradiction (fun t => c5 h h10 t)
  have h12 : ¬ p false 3 5 := fun t => c646 h h0 _x2 _x14 t h1 h7
  have h13 : p true 3 5 := Classical.byContradiction (fun t => c17 h h12 t)
  have h14 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h15 : ¬ p true 2 3 := fun t => c131 h h11 _x25 h9 h14 t h13
  have h16 : ¬ p true 4 6 := fun t => c12694 h t _x25 _x18 _x12 _x14 _x2 _x37 _x7 _x29 _x27
  have h17 : p false 5 6 := Classical.byContradiction (fun t => c12695 h t h16 _x25 h6 h2 h8 h10 h12 _x2 _x37 _x7 _x29 _x27)
  have h18 : ¬ p false 0 3 := fun t => c656 h t _x2 _x14 h17 h7 h1
  have h19 : ¬ p false 0 1 := fun t => c284 h _x2 t h4 _x18 h17 _x14
  have h20 : p true 0 3 := Classical.byContradiction (fun t => c3 h h18 t)
  have h21 : p true 0 1 := Classical.byContradiction (fun t => c1 h h19 t)
  have h22 : ¬ p true 2 5 := fun t => c129 h _x25 h20 h13 t h14 h9
  have h23 : ¬ p true 0 2 := fun t => c77 h h20 t h14 h9 h3 h13
  have h24 : ¬ p true 2 4 := fun t => c127 h _x25 h20 h13 h6 h14 t
  have h25 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h24)
  have h26 : ¬ p false 1 6 := fun t => c214 h h0 _x2 h25 h1 h4 t
  have h27 : p true 1 6 := Classical.byContradiction (fun t => c11 h h26 t)
  have h28 : ¬ p true 3 6 := fun t => c541 h _x25 h21 h27 t h13 h3
  have h29 : ¬ p true 5 6 := fun t => c577 h _x25 h20 h13 t h27 h9
  exact c1593 h h23 h15 h24 h22 _x27 h28 h16 h29
theorem c12697 (_x18 : p false 3 6) (_x12 : p false 2 3) (_x14 : p false 2 5) (_x2 : p false 0 2) (_x37 : ¬ p true 3 4) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 _x27)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h3 : ¬ p false 0 5 := fun t => c730 h h2 t _x14 _x12 h0 h1
  have h4 : p true 0 5 := Classical.byContradiction (fun t => c5 h h3 t)
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h6 : ¬ p false 1 4 := fun t => c202 h h2 _x2 _x12 h5 t h1
  have h7 : ¬ p false 3 5 := fun t => c646 h h2 _x2 _x14 t h0 h1
  have h8 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h9 : ¬ p false 1 5 := fun t => c330 h h2 _x2 _x14 t h5 _x18
  have h10 : ¬ p false 4 5 := fun t => c650 h h2 _x2 _x14 t h0 _x18
  have h11 : p true 1 5 := Classical.byContradiction (fun t => c10 h h9 t)
  have h12 : ¬ p true 0 4 := fun t => c12696 h t _x18 _x12 _x14 _x2 _x37 _x7 _x29 _x27
  have h13 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h12)
  have h14 : ¬ p false 1 6 := fun t => c204 h h13 _x2 _x12 h5 t h1
  have h15 : ¬ p false 5 6 := fun t => c714 h h2 h13 h0 _x12 _x14 t
  have h16 : p true 1 6 := Classical.byContradiction (fun t => c11 h h14 t)
  have h17 : p false 0 1 := Classical.byContradiction (fun t => c1323 h t _x7 h6 h14 h3 h7 h10 h15)
  have h18 : ¬ p false 2 6 := fun t => c160 h _x2 h17 h5 h0 h1 t
  have h19 : ¬ p false 0 3 := fun t => c4822 h h10 h13 t _x2 h17
  have h20 : p true 3 6 := Classical.byContradiction (fun t => c4737 h h7 h16 _x7 h9 h1 h15 t _x29 _x37 h3 _x2 h17)
  have h21 : p true 2 6 := Classical.byContradiction (fun t => c15 h h18 t)
  have h22 : p true 0 3 := Classical.byContradiction (fun t => c3 h h19 t)
  exact c369 h h4 h22 h20 h21 h8 h11
theorem c12698 (_x25 : p true 0 4) (_x12 : p false 2 3) (_x14 : p false 2 5) (_x2 : p false 0 2) (_x37 : ¬ p true 3 4) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : ¬ p false 3 6 := fun t => c12697 h t _x12 _x14 _x2 _x37 _x7 _x29 _x27
  have h1 : p true 3 6 := Classical.byContradiction (fun t => c18 h h0 t)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 _x27)
  have h5 : ¬ p false 1 4 := fun t => c202 h h3 _x2 _x12 h2 t h4
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c9 h h5 t)
  have h7 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h8 : ¬ p false 0 5 := fun t => c730 h h3 t _x14 _x12 h7 h4
  have h9 : p true 0 5 := Classical.byContradiction (fun t => c5 h h8 t)
  have h10 : ¬ p false 3 5 := fun t => c646 h h3 _x2 _x14 t h7 h4
  have h11 : p true 3 5 := Classical.byContradiction (fun t => c17 h h10 t)
  have h12 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h13 : ¬ p true 2 3 := fun t => c131 h h9 _x25 h6 h12 t h11
  have h14 : ¬ p true 1 6 := fun t => c593 h h9 _x25 h6 t h1 h11
  have h15 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h14)
  have h16 : ¬ p false 1 5 := fun t => c850 h h15 t _x14 _x12 h7 h4
  have h17 : ¬ p false 0 1 := fun t => c188 h _x2 t h15 h4 h7 _x12
  have h18 : ¬ p false 2 4 := fun t => c214 h h3 _x2 t h7 h2 h15
  have h19 : p true 1 5 := Classical.byContradiction (fun t => c10 h h16 t)
  have h20 : p true 0 1 := Classical.byContradiction (fun t => c1 h h17 t)
  have h21 : p true 2 4 := Classical.byContradiction (fun t => c13 h h18 t)
  have h22 : ¬ p true 4 6 := fun t => c529 h _x25 h20 h19 h11 h1 t
  have h23 : ¬ p true 2 6 := fun t => c271 h h9 h20 h12 t h1 h11
  have h24 : ¬ p true 0 3 := fun t => c127 h _x25 t h11 h19 h12 h21
  exact c1761 h h24 _x29 h13 _x37 _x27 h14 h23 h22
theorem c12699 (_x41 : p true 4 6) (_x12 : p false 2 3) (_x14 : p false 2 5) (_x2 : p false 0 2) (_x37 : ¬ p true 3 4) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h2 : ¬ p true 0 4 := fun t => c12698 h t _x12 _x14 _x2 _x37 _x7 _x29 _x27
  have h3 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h2)
  have h4 : ¬ p false 1 5 := fun t => c98 h h3 _x2 _x14 t h0 h1
  have h5 : p true 1 5 := Classical.byContradiction (fun t => c10 h h4 t)
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 _x27)
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h8 : ¬ p false 0 5 := fun t => c730 h h7 t _x14 _x12 h1 h6
  have h9 : ¬ p false 3 5 := fun t => c646 h h7 _x2 _x14 t h1 h6
  have h10 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h11 : p false 0 1 := Classical.byContradiction (fun t => c12060 h h8 _x14 _x12 h3 h9 t _x41 _x7 h0 h7)
  have h12 : ¬ p true 2 6 := fun t => c12421 h _x12 _x14 _x2 h3 t _x37 h5 h11 _x41 h10 _x29 _x27
  have h13 : ¬ p false 2 6 := fun t => c160 h _x2 h11 h0 h1 h6 t
  exact c15 h h13 h12
theorem c12700 (_x1 : ¬ p false 0 1) (_x41 : ¬ p true 4 6) (_x11 : ¬ p false 1 6) (_x25 : ¬ p true 0 4) (_x39 : p true 3 6) (_x9 : ¬ p false 1 4) (_x12 : p false 2 3) (_x17 : ¬ p false 3 5) (_x14 : p false 2 5) (_x37 : ¬ p true 3 4) (_x20 : p false 4 6) (_x7 : ¬ p false 1 2) (_x6 : p false 0 6) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h1 : ¬ p false 0 5 := fun t => c730 h _x6 t _x14 _x12 h0 _x20
  have h2 : p true 0 5 := Classical.byContradiction (fun t => c5 h h1 t)
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h6 : ¬ p true 0 2 := fun t => c319 h h2 t h4 h5 _x39 h3
  have h7 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h8 : ¬ p false 5 6 := fun t => c714 h _x6 h7 h0 _x12 _x14 t
  have h9 : p true 5 6 := Classical.byContradiction (fun t => c21 h h8 t)
  have h10 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h11 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h12 : p false 4 5 := Classical.byContradiction (fun t => c1323 h _x1 _x7 _x9 _x11 h1 _x17 t h8)
  have h13 : ¬ p true 2 3 := fun t => c265 h h2 h11 h4 t _x39 h9
  have h14 : ¬ p true 2 6 := fun t => c271 h h2 h11 h4 t _x39 h3
  have h15 : ¬ p true 2 5 := fun t => c9379 h _x39 h4 _x6 h5 t _x14 h11 h12 _x20 h2
  have h16 : ¬ p false 0 3 := fun t => c674 h _x6 t _x12 _x14 h12 _x20
  have h17 : p true 4 5 := Classical.byContradiction (fun t => c1493 h h6 h13 h15 h14 _x25 _x37 t _x41)
  have h18 : p true 0 3 := Classical.byContradiction (fun t => c3 h h16 t)
  exact c579 h h2 h18 _x39 h5 h10 h17
theorem c12701 (_x12 : p false 2 3) (_x14 : p false 2 5) (_x2 : p false 0 2) (_x37 : ¬ p true 3 4) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 _x27)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h3 : ¬ p false 3 5 := fun t => c646 h h2 _x2 _x14 t h0 h1
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h h3 t)
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h6 : ¬ p false 1 4 := fun t => c202 h h2 _x2 _x12 h5 t h1
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c9 h h6 t)
  have h8 : ¬ p false 3 6 := fun t => c12697 h t _x12 _x14 _x2 _x37 _x7 _x29 _x27
  have h9 : p true 3 6 := Classical.byContradiction (fun t => c18 h h8 t)
  have h10 : ¬ p true 0 4 := fun t => c12698 h t _x12 _x14 _x2 _x37 _x7 _x29 _x27
  have h11 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h10)
  have h12 : ¬ p false 1 5 := fun t => c98 h h11 _x2 _x14 t h5 h0
  have h13 : ¬ p false 1 6 := fun t => c204 h h11 _x2 _x12 h5 t h1
  have h14 : p true 1 5 := Classical.byContradiction (fun t => c10 h h12 t)
  have h15 : ¬ p true 4 6 := fun t => c12699 h t _x12 _x14 _x2 _x37 _x7 _x29 _x27
  have h16 : p false 0 1 := Classical.byContradiction (fun t => c12700 h t h15 h13 h10 h9 h6 _x12 h3 _x14 _x37 h1 _x7 h2)
  have h17 : ¬ p false 2 6 := fun t => c160 h _x2 h16 h5 h0 h1 t
  have h18 : ¬ p false 2 4 := fun t => c154 h h2 h16 h5 _x12 t h1
  have h19 : p true 2 6 := Classical.byContradiction (fun t => c15 h h17 t)
  have h20 : p true 2 4 := Classical.byContradiction (fun t => c13 h h18 t)
  exact c833 h h14 h7 h20 h19 h9 h4
theorem c12702 (_x18 : p false 3 6) (_x41 : p true 4 6) (_x25 : p true 0 4) (_x12 : ¬ p false 2 3) (_x14 : p false 2 5) (_x2 : p false 0 2) (_x16 : p false 3 4) (_x20 : p false 4 6) (_x7 : ¬ p false 1 2) (_x8 : p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h1 : ¬ p false 3 5 := fun t => c646 h _x6 _x2 _x14 t _x16 _x20
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h h1 t)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : ¬ p false 1 5 := fun t => c330 h _x6 _x2 _x14 t _x8 _x18
  have h5 : ¬ p false 4 5 := fun t => c650 h _x6 _x2 _x14 t _x16 _x18
  have h6 : p true 1 5 := Classical.byContradiction (fun t => c10 h h4 t)
  have h7 : p true 4 5 := Classical.byContradiction (fun t => c19 h h5 t)
  have h8 : ¬ p true 0 3 := fun t => c117 h _x25 t h0 h3 h6 h7
  have h9 : ¬ p true 0 1 := fun t => c25 h _x25 t h3 h0 h2 h7
  have h10 : ¬ p true 1 6 := fun t => c747 h t h3 h0 h2 h7 _x41
  have h11 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h8)
  have h12 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h9)
  have h13 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h10)
  have h14 : ¬ p false 2 4 := fun t => c216 h h11 _x2 t _x20 h13 _x8
  have h15 : ¬ p false 5 6 := fun t => c336 h h11 _x2 _x14 t h13 _x8
  have h16 : ¬ p false 2 6 := fun t => c160 h _x2 h12 _x8 _x16 _x20 t
  exact c1512 h _x7 _x12 h14 h16 h4 h1 h5 h15
theorem c12703 (_x41 : p true 4 6) (_x25 : p true 0 4) (_x12 : ¬ p false 2 3) (_x14 : p false 2 5) (_x2 : p false 0 2) (_x16 : p false 3 4) (_x20 : p false 4 6) (_x7 : ¬ p false 1 2) (_x8 : p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h1 : ¬ p false 3 5 := fun t => c646 h _x6 _x2 _x14 t _x16 _x20
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h h1 t)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : ¬ p false 3 6 := fun t => c12702 h t _x41 _x25 _x12 _x14 _x2 _x16 _x20 _x7 _x8 _x6
  have h5 : p true 3 6 := Classical.byContradiction (fun t => c18 h h4 t)
  have h6 : ¬ p true 0 1 := fun t => c145 h _x25 t h3 h0 h5 _x41
  have h7 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h6)
  have h8 : ¬ p false 2 6 := fun t => c160 h _x2 h7 _x8 _x16 _x20 t
  have h9 : ¬ p false 4 5 := fun t => c40 h _x2 h7 _x8 _x16 t _x14
  have h10 : p true 2 6 := Classical.byContradiction (fun t => c15 h h8 t)
  have h11 : p true 4 5 := Classical.byContradiction (fun t => c19 h h9 t)
  have h12 : ¬ p true 0 5 := fun t => c727 h t _x25 _x41 h10 h0 h2
  have h13 : ¬ p true 1 5 := fun t => c751 h t h3 h0 h5 _x41 h11
  have h14 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h12)
  have h15 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h13)
  exact c610 h _x6 h14 h15 _x8 _x16 _x20
theorem c12704 (_x18 : p false 3 6) (_x25 : p true 0 4) (_x12 : ¬ p false 2 3) (_x14 : p false 2 5) (_x2 : p false 0 2) (_x16 : p false 3 4) (_x20 : p false 4 6) (_x7 : ¬ p false 1 2) (_x8 : p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h1 : ¬ p false 3 5 := fun t => c646 h _x6 _x2 _x14 t _x16 _x20
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h h1 t)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : ¬ p false 1 5 := fun t => c330 h _x6 _x2 _x14 t _x8 _x18
  have h5 : ¬ p false 4 5 := fun t => c650 h _x6 _x2 _x14 t _x16 _x18
  have h6 : p true 1 5 := Classical.byContradiction (fun t => c10 h h4 t)
  have h7 : p true 4 5 := Classical.byContradiction (fun t => c19 h h5 t)
  have h8 : ¬ p true 0 3 := fun t => c117 h _x25 t h0 h3 h6 h7
  have h9 : ¬ p true 0 1 := fun t => c25 h _x25 t h3 h0 h2 h7
  have h10 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h8)
  have h11 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h9)
  have h12 : ¬ p false 5 6 := fun t => c656 h h10 _x2 _x14 t _x20 _x16
  have h13 : ¬ p false 2 4 := fun t => c164 h _x2 h11 _x8 _x18 _x20 t
  have h14 : ¬ p false 2 6 := fun t => c160 h _x2 h11 _x8 _x16 _x20 t
  exact c1512 h _x7 _x12 h13 h14 h4 h1 h5 h12
theorem c12705 (_x10 : ¬ p false 1 5) (_x1 : ¬ p false 0 1) (_x18 : ¬ p false 3 6) (_x41 : ¬ p true 4 6) (_x25 : p true 0 4) (_x12 : ¬ p false 2 3) (_x17 : ¬ p false 3 5) (_x14 : p false 2 5) (_x2 : p false 0 2) (_x16 : p false 3 4) (_x7 : ¬ p false 1 2) (_x8 : p false 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h4 : ¬ p true 4 5 := fun t => c25 h _x25 h3 h0 h2 h1 t
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h4)
  have h6 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h8 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h9 : ¬ p true 2 4 := fun t => c63 h _x25 h3 h8 h1 h2 t
  have h10 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h9)
  have h11 : ¬ p false 1 6 := fun t => c214 h h7 _x2 h10 _x16 _x8 t
  have h12 : p false 0 3 := Classical.byContradiction (fun t => c1224 h _x1 _x7 _x10 h11 t _x12 _x17 _x18)
  have h13 : ¬ p false 1 4 := fun t => c104 h h12 _x2 _x14 h5 t _x8
  have h14 : ¬ p false 2 6 := fun t => c686 h h7 h12 _x16 h5 _x14 t
  have h15 : p true 1 4 := Classical.byContradiction (fun t => c9 h h13 t)
  have h16 : p true 2 6 := Classical.byContradiction (fun t => c15 h h14 t)
  have h17 : ¬ p true 0 5 := fun t => c131 h t _x25 h15 h0 h2 h1
  have h18 : ¬ p true 0 2 := fun t => c89 h _x25 t h2 h1 h8 h15
  exact c7911 h h16 h18 _x27 h17 _x25 _x41 h3 h4 h6 h9 h0 h15
theorem c12706 (_x10 : p false 1 5) (_x25 : p true 0 4) (_x33 : p true 2 3) (_x14 : p false 2 5) (_x2 : p false 0 2) (_x16 : p false 3 4) (_x20 : p false 4 6) (_x28 : p true 1 2) (_x8 : p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p false 3 5 := fun t => c646 h _x6 _x2 _x14 t _x16 _x20
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h h0 t)
  have h2 : ¬ p false 1 4 := fun t => c450 h _x6 _x2 _x14 _x10 t _x20
  have h3 : ¬ p false 0 5 := fun t => c610 h _x6 t _x10 _x8 _x16 _x20
  have h4 : p true 1 4 := Classical.byContradiction (fun t => c9 h h2 t)
  have h5 : p true 0 5 := Classical.byContradiction (fun t => c5 h h3 t)
  exact c131 h h5 _x25 h4 _x28 _x33 h1
theorem c12707 (_x25 : p true 0 4) (_x12 : ¬ p false 2 3) (_x14 : p false 2 5) (_x2 : p false 0 2) (_x37 : ¬ p true 3 4) (_x20 : p false 4 6) (_x7 : ¬ p false 1 2) (_x8 : p false 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h3 : ¬ p false 3 5 := fun t => c646 h h2 _x2 _x14 t h1 _x20
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h h3 t)
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h6 : ¬ p true 4 6 := fun t => c12703 h t _x25 _x12 _x14 _x2 h1 _x20 _x7 _x8 h2
  have h7 : ¬ p false 3 6 := fun t => c12704 h t _x25 _x12 _x14 _x2 h1 _x20 _x7 _x8 h2
  have h8 : p true 3 6 := Classical.byContradiction (fun t => c18 h h7 t)
  have h9 : ¬ p false 1 5 := fun t => c12706 h t _x25 h0 _x14 _x2 h1 _x20 h5 _x8 h2
  have h10 : p true 1 5 := Classical.byContradiction (fun t => c10 h h9 t)
  have h11 : p false 0 1 := Classical.byContradiction (fun t => c12705 h h9 t h7 h6 _x25 _x12 h3 _x14 _x2 h1 _x7 _x8 _x27)
  have h12 : ¬ p false 2 6 := fun t => c160 h _x2 h11 _x8 h1 _x20 t
  have h13 : ¬ p false 4 5 := fun t => c40 h _x2 h11 _x8 h1 t _x14
  have h14 : p true 2 6 := Classical.byContradiction (fun t => c15 h h12 t)
  have h15 : p true 4 5 := Classical.byContradiction (fun t => c19 h h13 t)
  have h16 : ¬ p true 0 2 := fun t => c661 h _x25 t h14 h8 h4 h15
  have h17 : ¬ p true 1 4 := fun t => c781 h t h5 h14 h8 h4 h15
  have h18 : ¬ p true 0 1 := fun t => c25 h _x25 t h5 h0 h4 h15
  have h19 : ¬ p true 0 3 := fun t => c117 h _x25 t h0 h5 h10 h15
  have h20 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h17)
  have h21 : p true 2 4 := Classical.byContradiction (fun t => c1055 h h18 h16 h19 _x27 h17 t _x37 h6)
  have h22 : ¬ p false 5 6 := fun t => c404 h _x2 h11 h20 _x20 t _x14
  have h23 : ¬ p true 1 6 := fun t => c859 h t h10 h15 h21 h0 h8
  have h24 : p false 2 4 := Classical.byContradiction (fun t => c1512 h _x7 _x12 t h12 h9 h3 h13 h22)
  have h25 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h23)
  exact c214 h h2 _x2 h24 h1 _x8 h25
theorem c12708 (_x41 : p true 4 6) (_x1 : ¬ p false 0 1) (_x40 : p true 4 5) (_x10 : ¬ p false 1 5) (_x4 : p false 0 4) (_x12 : ¬ p false 2 3) (_x17 : ¬ p false 3 5) (_x7 : ¬ p false 1 2) (_x8 : p false 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : ¬ p true 1 6 := fun t => c747 h t h2 h0 h1 _x40 _x41
  have h4 : ¬ p false 1 6 := fun t => c12090 h t _x12 _x4 _x17 _x10 _x1 _x41 _x7 _x8 _x27
  exact c11 h h4 h3
theorem c12709 (_x32 : p true 1 6) (_x9 : ¬ p false 1 4) (_x30 : p true 1 4) (_x1 : ¬ p false 0 1) (_x18 : p false 3 6) (_x4 : p false 0 4) (_x33 : p true 2 3) (_x17 : ¬ p false 3 5) (_x14 : p false 2 5) (_x2 : p false 0 2) (_x16 : p false 3 4) (_x8 : p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p false 5 6 := fun t => c654 h _x4 _x2 _x14 t _x18 _x16
  have h1 : p true 5 6 := Classical.byContradiction (fun t => c21 h h0 t)
  have h2 : ¬ p false 4 5 := fun t => c650 h _x6 _x2 _x14 t _x16 _x18
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c19 h h2 t)
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h5 : ¬ p true 2 4 := fun t => c827 h _x32 _x30 t _x33 h4 h1
  have h6 : ¬ p true 2 6 := fun t => c845 h _x32 _x30 h3 h4 _x33 t
  have h7 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h5)
  have h8 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h6)
  have h9 : ¬ p false 0 5 := fun t => c732 h _x6 t _x14 h7 _x16 _x18
  have h10 : ¬ p false 1 6 := fun t => c214 h _x6 _x2 h7 _x16 _x8 t
  exact c7750 h _x1 h10 h2 h0 _x16 _x4 h8 _x14 h9 _x6 _x9 _x17
theorem c12710 (_x11 : p false 1 6) (_x21 : ¬ p false 5 6) (_x19 : ¬ p false 4 5) (_x10 : ¬ p false 1 5) (_x4 : p false 0 4) (_x12 : ¬ p false 2 3) (_x17 : ¬ p false 3 5) (_x2 : p false 0 2) (_x16 : p false 3 4) (_x7 : ¬ p false 1 2) (_x8 : p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p false 2 6 := fun t => c218 h _x4 _x2 t _x11 _x8 _x16
  have h1 : ¬ p false 2 4 := fun t => c214 h _x6 _x2 t _x16 _x8 _x11
  exact c1512 h _x7 _x12 h1 h0 _x10 _x17 _x19 _x21
theorem c12711 (_x30 : p true 1 4) (_x1 : ¬ p false 0 1) (_x32 : p true 1 6) (_x18 : p false 3 6) (_x4 : p false 0 4) (_x33 : p true 2 3) (_x17 : ¬ p false 3 5) (_x14 : p false 2 5) (_x2 : p false 0 2) (_x16 : p false 3 4) (_x8 : p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p false 5 6 := fun t => c654 h _x4 _x2 _x14 t _x18 _x16
  have h1 : p true 5 6 := Classical.byContradiction (fun t => c21 h h0 t)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : ¬ p true 2 4 := fun t => c827 h _x32 _x30 t _x33 h2 h1
  have h4 : p false 1 4 := Classical.byContradiction (fun t => c12709 h _x32 t _x30 _x1 _x18 _x4 _x33 _x17 _x14 _x2 _x16 _x8 _x6)
  have h5 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h3)
  exact c210 h _x6 _x2 h5 h4 _x8 _x18
theorem c12712 (_x9 : p false 1 4) (_x21 : ¬ p false 5 6) (_x19 : ¬ p false 4 5) (_x18 : p false 3 6) (_x10 : ¬ p false 1 5) (_x4 : p false 0 4) (_x12 : ¬ p false 2 3) (_x17 : ¬ p false 3 5) (_x2 : p false 0 2) (_x7 : ¬ p false 1 2) (_x8 : p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p false 2 4 := fun t => c210 h _x6 _x2 t _x9 _x8 _x18
  have h1 : ¬ p false 2 6 := fun t => c222 h _x4 _x2 t _x18 _x8 _x9
  exact c1512 h _x7 _x12 h0 h1 _x10 _x17 _x19 _x21
theorem c12713 (_x18 : p false 3 6) (_x4 : p false 0 4) (_x12 : ¬ p false 2 3) (_x14 : p false 2 5) (_x2 : p false 0 2) (_x16 : p false 3 4) (_x20 : p false 4 6) (_x7 : ¬ p false 1 2) (_x8 : p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p false 1 5 := fun t => c98 h _x4 _x2 _x14 t _x8 _x16
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h2 : ¬ p false 3 5 := fun t => c646 h _x6 _x2 _x14 t _x16 _x20
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h h2 t)
  have h4 : ¬ p false 4 5 := fun t => c650 h _x6 _x2 _x14 t _x16 _x18
  have h5 : ¬ p false 5 6 := fun t => c654 h _x4 _x2 _x14 t _x18 _x16
  have h6 : p true 5 6 := Classical.byContradiction (fun t => c21 h h5 t)
  have h7 : ¬ p false 1 6 := fun t => c12710 h t h5 h4 h0 _x4 _x12 h2 _x2 _x16 _x7 _x8 _x6
  have h8 : p true 1 6 := Classical.byContradiction (fun t => c11 h h7 t)
  have h9 : ¬ p false 1 4 := fun t => c12712 h t h5 h4 _x18 h0 _x4 _x12 h2 _x2 _x7 _x8 _x6
  have h10 : p true 1 4 := Classical.byContradiction (fun t => c9 h h9 t)
  have h11 : ¬ p true 2 4 := fun t => c827 h h8 h10 t h1 h3 h6
  have h12 : p false 0 1 := Classical.byContradiction (fun t => c12711 h h10 t h8 _x18 _x4 h1 h2 _x14 _x2 _x16 _x8 _x6)
  have h13 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h11)
  exact c164 h _x2 h12 _x8 _x18 _x20 h13
theorem c12714 (_x30 : p true 1 4) (_x40 : p true 4 5) (_x1 : ¬ p false 0 1) (_x4 : p false 0 4) (_x12 : ¬ p false 2 3) (_x14 : p false 2 5) (_x2 : p false 0 2) (_x16 : p false 3 4) (_x20 : p false 4 6) (_x7 : ¬ p false 1 2) (_x8 : p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p false 3 6 := fun t => c12713 h t _x4 _x12 _x14 _x2 _x16 _x20 _x7 _x8 _x6
  have h1 : p true 3 6 := Classical.byContradiction (fun t => c18 h h0 t)
  have h2 : ¬ p false 1 5 := fun t => c98 h _x4 _x2 _x14 t _x8 _x16
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h4 : ¬ p false 3 5 := fun t => c646 h _x6 _x2 _x14 t _x16 _x20
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17 h h4 t)
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h7 : ¬ p true 5 6 := fun t => c753 h _x30 h6 h3 h1 t _x40
  have h8 : ¬ p true 2 6 := fun t => c781 h _x30 h6 t h1 h5 _x40
  have h9 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h7)
  have h10 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h8)
  have h11 : ¬ p false 0 3 := fun t => c656 h t _x2 _x14 h9 _x20 _x16
  have h12 : ¬ p false 1 4 := fun t => c10116 h _x4 h11 _x14 h2 t h4 _x16 h9 _x1 _x6 _x2
  have h13 : ¬ p false 1 6 := fun t => c218 h _x4 _x2 h10 t _x8 _x16
  exact c1229 h _x1 _x7 h12 h13 h11 _x12 h4 h0
theorem c12715 (_x21 : ¬ p false 5 6) (_x9 : p false 1 4) (_x19 : ¬ p false 4 5) (_x1 : ¬ p false 0 1) (_x18 : ¬ p false 3 6) (_x4 : p false 0 4) (_x12 : ¬ p false 2 3) (_x17 : ¬ p false 3 5) (_x14 : p false 2 5) (_x2 : p false 0 2) (_x16 : p false 3 4) (_x7 : ¬ p false 1 2) (_x8 : p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h3 : ¬ p false 1 5 := fun t => c98 h _x4 _x2 _x14 t _x8 _x16
  have h4 : p true 1 5 := Classical.byContradiction (fun t => c10 h h3 t)
  have h5 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h7 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h8 : ¬ p false 1 6 := fun t => c12710 h t _x21 _x19 h3 _x4 _x12 _x17 _x2 _x16 _x7 _x8 _x6
  have h9 : ¬ p true 0 5 := fun t => c265 h t h1 h6 h5 h2 h7
  have h10 : p true 1 6 := Classical.byContradiction (fun t => c11 h h8 t)
  have h11 : p false 0 3 := Classical.byContradiction (fun t => c1224 h _x1 _x7 h3 h8 t _x12 _x17 _x18)
  have h12 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h9)
  have h13 : ¬ p true 2 4 := fun t => c859 h h10 h4 h0 t h5 h2
  have h14 : ¬ p false 2 4 := fun t => c110 h h12 h11 _x8 _x9 t _x14
  exact c13 h h14 h13
theorem c12716 (_x19 : ¬ p false 4 5) (_x1 : ¬ p false 0 1) (_x4 : p false 0 4) (_x12 : ¬ p false 2 3) (_x14 : p false 2 5) (_x2 : p false 0 2) (_x16 : p false 3 4) (_x20 : p false 4 6) (_x7 : ¬ p false 1 2) (_x8 : p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p false 3 6 := fun t => c12713 h t _x4 _x12 _x14 _x2 _x16 _x20 _x7 _x8 _x6
  have h1 : ¬ p false 1 5 := fun t => c98 h _x4 _x2 _x14 t _x8 _x16
  have h2 : ¬ p false 3 5 := fun t => c646 h _x6 _x2 _x14 t _x16 _x20
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h4 : ¬ p true 1 4 := fun t => c12714 h t h3 _x1 _x4 _x12 _x14 _x2 _x16 _x20 _x7 _x8 _x6
  have h5 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h4)
  have h6 : p false 5 6 := Classical.byContradiction (fun t => c12715 h t h5 _x19 _x1 h0 _x4 _x12 h2 _x14 _x2 _x16 _x7 _x8 _x6)
  have h7 : ¬ p false 0 3 := fun t => c656 h t _x2 _x14 h6 _x20 _x16
  exact c10116 h _x4 h7 _x14 h1 h5 h2 _x16 h6 _x1 _x6 _x2
theorem c12717 (_x42 : p true 5 6) (_x40 : ¬ p true 4 5) (_x30 : p true 1 4) (_x19 : p false 4 5) (_x1 : ¬ p false 0 1) (_x39 : p true 3 6) (_x10 : ¬ p false 1 5) (_x4 : p false 0 4) (_x12 : ¬ p false 2 3) (_x17 : ¬ p false 3 5) (_x14 : p false 2 5) (_x37 : ¬ p true 3 4) (_x7 : ¬ p false 1 2) (_x8 : p false 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h4 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h7 : ¬ p true 0 5 := fun t => c265 h t h0 h5 h2 _x39 _x42
  have h8 : ¬ p true 0 2 := fun t => c297 h t h0 h1 _x42 _x39 h2
  have h9 : ¬ p true 4 6 := fun t => c749 h _x30 h5 h2 h3 _x42 t
  have h10 : ¬ p true 2 4 := fun t => c829 h h1 _x30 t h2 _x39 _x42
  have h11 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h7)
  have h12 : p true 0 3 := Classical.byContradiction (fun t => c1037 h h8 t h7 _x27 h10 _x37 _x40 h9)
  have h13 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h10)
  have h14 : ¬ p false 1 6 := fun t => c620 h h6 h11 _x19 h4 _x8 t
  have h15 : ¬ p true 2 6 := fun t => c295 h h12 h0 h1 _x42 t h2
  have h16 : ¬ p false 2 6 := fun t => c12091 h t _x19 h13 h14 h11 _x14 _x12 _x4 _x17 _x10 _x1 _x7 _x8 h6
  exact c15 h h16 h15
theorem c12718 (_x21 : p false 5 6) (_x1 : ¬ p false 0 1) (_x18 : ¬ p false 3 6) (_x10 : ¬ p false 1 5) (_x4 : p false 0 4) (_x12 : ¬ p false 2 3) (_x14 : p false 2 5) (_x2 : p false 0 2) (_x16 : p false 3 4) (_x20 : p false 4 6) (_x7 : ¬ p false 1 2) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p false 3 5 := fun t => c646 h _x6 _x2 _x14 t _x16 _x20
  have h1 : ¬ p false 0 3 := fun t => c656 h t _x2 _x14 _x21 _x20 _x16
  have h2 : p false 1 4 := Classical.byContradiction (fun t => c1234 h _x1 _x7 t _x10 h1 _x12 h0 _x18)
  exact c10116 h _x4 h1 _x14 _x10 h2 h0 _x16 _x21 _x1 _x6 _x2
theorem c12719 (_x1 : ¬ p false 0 1) (_x12 : ¬ p false 2 3) (_x14 : p false 2 5) (_x2 : p false 0 2) (_x37 : ¬ p true 3 4) (_x20 : p false 4 6) (_x7 : ¬ p false 1 2) (_x8 : p false 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h2 : ¬ p true 0 4 := fun t => c12707 h t _x12 _x14 _x2 _x37 _x20 _x7 _x8 _x27
  have h3 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h2)
  have h4 : ¬ p false 3 6 := fun t => c12713 h t h3 _x12 _x14 _x2 h1 _x20 _x7 _x8 h0
  have h5 : p true 3 6 := Classical.byContradiction (fun t => c18 h h4 t)
  have h6 : ¬ p false 1 5 := fun t => c98 h h3 _x2 _x14 t _x8 h1
  have h7 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h8 : ¬ p false 3 5 := fun t => c646 h h0 _x2 _x14 t h1 _x20
  have h9 : p true 3 5 := Classical.byContradiction (fun t => c17 h h8 t)
  have h10 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h11 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h12 : p false 4 5 := Classical.byContradiction (fun t => c12716 h t _x1 h3 _x12 _x14 _x2 h1 _x20 _x7 _x8 h0)
  have h13 : ¬ p false 5 6 := fun t => c12718 h t _x1 h4 h6 h3 _x12 _x14 _x2 h1 _x20 _x7 h0
  have h14 : p true 5 6 := Classical.byContradiction (fun t => c21 h h13 t)
  have h15 : ¬ p true 0 5 := fun t => c265 h t h11 h10 h7 h5 h14
  have h16 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h15)
  have h17 : ¬ p false 1 6 := fun t => c620 h h0 h16 h12 h1 _x8 t
  have h18 : p false 0 3 := Classical.byContradiction (fun t => c1224 h _x1 _x7 h6 h17 t _x12 h8 h4)
  have h19 : ¬ p false 2 6 := fun t => c9440 h _x12 t h17 h6 _x7 h4 h0 h8 _x2 h3 _x14 _x1 h12 _x20
  have h20 : ¬ p false 1 4 := fun t => c104 h h18 _x2 _x14 h12 t _x8
  have h21 : p true 2 6 := Classical.byContradiction (fun t => c15 h h19 t)
  have h22 : p true 1 4 := Classical.byContradiction (fun t => c9 h h20 t)
  have h23 : ¬ p true 4 5 := fun t => c781 h h22 h10 h21 h5 h9 t
  exact c12717 h h14 h23 h22 h12 _x1 h5 h6 h3 _x12 h8 _x14 _x37 _x7 _x8 _x27
theorem c12720 (_x14 : p false 2 5) (_x2 : p false 0 2) (_x37 : ¬ p true 3 4) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 _x27)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h5 : ¬ p false 3 5 := fun t => c646 h h4 _x2 _x14 t h0 h1
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h h5 t)
  have h7 : ¬ p false 2 3 := fun t => c12701 h t _x14 _x2 _x37 _x7 _x29 _x27
  have h8 : ¬ p true 0 4 := fun t => c12707 h t h7 _x14 _x2 _x37 h1 _x7 h3 _x27
  have h9 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h8)
  have h10 : ¬ p false 1 5 := fun t => c98 h h9 _x2 _x14 t h3 h0
  have h11 : p true 1 5 := Classical.byContradiction (fun t => c10 h h10 t)
  have h12 : ¬ p false 3 6 := fun t => c12713 h t h9 h7 _x14 _x2 h0 h1 _x7 h3 h4
  have h13 : p true 3 6 := Classical.byContradiction (fun t => c18 h h12 t)
  have h14 : p false 0 1 := Classical.byContradiction (fun t => c12719 h t h7 _x14 _x2 _x37 h1 _x7 h3 _x27)
  have h15 : ¬ p false 2 6 := fun t => c160 h _x2 h14 h3 h0 h1 t
  have h16 : ¬ p false 4 5 := fun t => c40 h _x2 h14 h3 h0 t _x14
  have h17 : ¬ p false 0 3 := fun t => c4822 h h16 h9 t _x2 h14
  have h18 : p true 2 6 := Classical.byContradiction (fun t => c15 h h15 t)
  have h19 : p true 4 5 := Classical.byContradiction (fun t => c19 h h16 t)
  have h20 : p true 0 3 := Classical.byContradiction (fun t => c3 h h17 t)
  have h21 : ¬ p true 1 4 := fun t => c781 h t h2 h18 h13 h6 h19
  have h22 : ¬ p true 0 5 := fun t => c369 h t h20 h13 h18 h2 h11
  have h23 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h21)
  have h24 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h22)
  have h25 : ¬ p false 5 6 := fun t => c404 h _x2 h14 h23 h1 t _x14
  have h26 : ¬ p false 2 4 := fun t => c38 h h24 h14 h3 h0 t _x14
  exact c1512 h _x7 h7 h26 h15 h10 h5 h16 h25
theorem c12721 (_x38 : p true 3 5) (_x32 : ¬ p true 1 6) (_x34 : p true 2 4) (_x41 : ¬ p true 4 6) (_x36 : ¬ p true 2 6) (_x42 : p true 5 6) (_x31 : p true 1 5) (_x22 : p true 0 1) (_x25 : p true 0 4) (_x30 : p true 1 4) (_x35 : p true 2 5) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) : False := by
  have h0 : ¬ p true 2 3 := fun t => c63 h _x25 _x22 _x31 _x38 t _x34
  exact c7163 h _x35 _x41 _x37 _x32 h0 _x36 _x34 _x29 _x42 _x22 _x30 _x38
theorem c12722 (_x21 : ¬ p false 5 6) (_x17 : p false 3 5) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) (_x1 : ¬ p false 0 1) (_x25 : p true 0 4) (_x9 : ¬ p false 1 4) (_x2 : p false 0 2) (_x37 : ¬ p true 3 4) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h3 : ¬ p false 2 5 := fun t => c12720 h t _x2 _x37 _x7 _x29 _x27
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c14 h h3 t)
  have h5 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 _x27)
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h9 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h10 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h11 : ¬ p true 2 6 := fun t => c393 h _x25 h1 h7 t h10 h0
  have h12 : ¬ p true 4 6 := fun t => c389 h _x25 h1 h7 h4 h10 t
  have h13 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h11)
  have h14 : ¬ p false 0 5 := fun t => c662 h t _x2 h13 h6 h5 _x17
  have h15 : p true 0 5 := Classical.byContradiction (fun t => c5 h h14 t)
  have h16 : p false 1 6 := Classical.byContradiction (fun t => c1324 h _x1 _x7 _x9 t h14 h3 _x19 _x21)
  have h17 : ¬ p false 2 4 := fun t => c214 h h9 _x2 t h5 h8 h16
  have h18 : p true 2 4 := Classical.byContradiction (fun t => c13 h h17 t)
  have h19 : ¬ p true 1 6 := fun t => c477 h h15 _x25 h18 h7 t h10
  have h20 : ¬ p true 3 5 := fun t => c12721 h t h19 h18 h12 h11 h10 _x31 h1 _x25 h2 h4 _x37 _x29
  have h21 : p true 2 3 := Classical.byContradiction (fun t => c1741 h _x29 t _x37 h20 _x27 h19 h11 h12)
  have h22 : p true 0 3 := Classical.byContradiction (fun t => c1751 h t _x29 _x37 h20 _x27 h19 h11 h12)
  exact c55 h h22 h1 h2 h0 h4 h21
theorem c12723 (_x32 : p true 1 6) (_x33 : ¬ p true 2 3) (_x24 : ¬ p true 0 3) (_x34 : p true 2 4) (_x26 : p true 0 5) (_x31 : p true 1 5) (_x25 : p true 0 4) (_x35 : p true 2 5) (_x37 : ¬ p true 3 4) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : ¬ p true 5 6 := fun t => c477 h _x26 _x25 _x34 _x28 _x32 t
  have h1 : ¬ p true 2 6 := fun t => c481 h _x26 _x25 _x34 t _x32 _x31
  have h2 : ¬ p true 4 6 := fun t => c487 h _x26 _x25 t _x32 _x28 _x35
  exact c1758 h _x24 _x29 _x33 _x37 _x27 h1 h2 h0
theorem c12724 (_x42 : p true 5 6) (_x32 : ¬ p true 1 6) (_x33 : ¬ p true 2 3) (_x24 : ¬ p true 0 3) (_x40 : p true 4 5) (_x22 : p true 0 1) (_x25 : p true 0 4) (_x35 : p true 2 5) (_x37 : ¬ p true 3 4) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : ¬ p true 2 6 := fun t => c393 h _x25 _x22 _x28 t _x42 _x40
  have h1 : ¬ p true 4 6 := fun t => c389 h _x25 _x22 _x28 _x35 _x42 t
  exact c1761 h _x24 _x29 _x33 _x37 _x27 _x32 h0 h1
theorem c12725 (_x38 : p true 3 5) (_x34 : p true 2 4) (_x26 : p true 0 5) (_x40 : p true 4 5) (_x31 : p true 1 5) (_x22 : p true 0 1) (_x25 : p true 0 4) (_x30 : p true 1 4) (_x35 : p true 2 5) (_x37 : ¬ p true 3 4) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : ¬ p true 0 3 := fun t => c129 h _x25 t _x38 _x35 _x28 _x30
  have h1 : ¬ p true 2 3 := fun t => c63 h _x25 _x22 _x31 _x38 t _x34
  have h2 : ¬ p true 1 6 := fun t => c12723 h t h1 h0 _x34 _x26 _x31 _x25 _x35 _x37 _x28 _x29 _x27
  have h3 : ¬ p true 5 6 := fun t => c12724 h t h2 h1 h0 _x40 _x22 _x25 _x35 _x37 _x28 _x29 _x27
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c1760 h h0 _x29 h1 _x37 _x27 h2 t h3)
  have h5 : p true 4 6 := Classical.byContradiction (fun t => c1759 h h0 _x29 h1 _x37 _x27 h2 t h3)
  exact c12310 h _x26 _x30 _x25 _x37 h4 _x22 h5 _x28 _x29
theorem c12726 (_x42 : p true 5 6) (_x33 : ¬ p true 2 3) (_x38 : ¬ p true 3 5) (_x34 : p true 2 4) (_x26 : p true 0 5) (_x40 : p true 4 5) (_x22 : p true 0 1) (_x25 : p true 0 4) (_x35 : p true 2 5) (_x37 : ¬ p true 3 4) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : ¬ p true 2 6 := fun t => c393 h _x25 _x22 _x28 t _x42 _x40
  have h1 : ¬ p true 4 6 := fun t => c389 h _x25 _x22 _x28 _x35 _x42 t
  have h2 : ¬ p true 1 6 := fun t => c477 h _x26 _x25 _x34 _x28 t _x42
  exact c1741 h _x29 _x33 _x37 _x38 _x27 h2 h0 h1
theorem c12727 (_x32 : p true 1 6) (_x42 : ¬ p true 5 6) (_x33 : ¬ p true 2 3) (_x38 : ¬ p true 3 5) (_x34 : p true 2 4) (_x26 : p true 0 5) (_x31 : p true 1 5) (_x25 : p true 0 4) (_x35 : p true 2 5) (_x37 : ¬ p true 3 4) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : ¬ p true 2 6 := fun t => c481 h _x26 _x25 _x34 t _x32 _x31
  have h1 : ¬ p true 4 6 := fun t => c487 h _x26 _x25 t _x32 _x28 _x35
  exact c1738 h _x29 _x33 _x37 _x38 _x27 h0 h1 _x42
theorem c12728 (_x33 : ¬ p true 2 3) (_x34 : p true 2 4) (_x26 : p true 0 5) (_x40 : p true 4 5) (_x31 : p true 1 5) (_x22 : p true 0 1) (_x25 : p true 0 4) (_x30 : p true 1 4) (_x35 : p true 2 5) (_x37 : ¬ p true 3 4) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : ¬ p true 3 5 := fun t => c12725 h t _x34 _x26 _x40 _x31 _x22 _x25 _x30 _x35 _x37 _x28 _x29 _x27
  have h1 : ¬ p true 5 6 := fun t => c12726 h t _x33 h0 _x34 _x26 _x40 _x22 _x25 _x35 _x37 _x28 _x29 _x27
  have h2 : ¬ p true 1 6 := fun t => c12727 h t h1 _x33 h0 _x34 _x26 _x31 _x25 _x35 _x37 _x28 _x29 _x27
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c1740 h _x29 _x33 _x37 h0 _x27 h2 t h1)
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c1739 h _x29 _x33 _x37 h0 _x27 h2 t h1)
  exact c12310 h _x26 _x30 _x25 _x37 h3 _x22 h4 _x28 _x29
theorem c12729 (_x42 : p true 5 6) (_x41 : ¬ p true 4 6) (_x24 : ¬ p true 0 3) (_x38 : ¬ p true 3 5) (_x34 : p true 2 4) (_x26 : p true 0 5) (_x40 : p true 4 5) (_x22 : p true 0 1) (_x25 : p true 0 4) (_x37 : ¬ p true 3 4) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : ¬ p true 2 6 := fun t => c393 h _x25 _x22 _x28 t _x42 _x40
  have h1 : ¬ p true 1 6 := fun t => c477 h _x26 _x25 _x34 _x28 t _x42
  exact c1751 h _x24 _x29 _x37 _x38 _x27 h1 h0 _x41
theorem c12730 (_x17 : p false 3 5) (_x19 : ¬ p false 4 5) (_x10 : ¬ p false 1 5) (_x1 : ¬ p false 0 1) (_x4 : ¬ p false 0 4) (_x12 : p false 2 3) (_x2 : p false 0 2) (_x37 : ¬ p true 3 4) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 _x27)
  have h7 : ¬ p false 1 4 := fun t => c202 h h5 _x2 _x12 h4 t h6
  have h8 : p true 1 4 := Classical.byContradiction (fun t => c9 h h7 t)
  have h9 : ¬ p false 2 5 := fun t => c12720 h t _x2 _x37 _x7 _x29 _x27
  have h10 : p true 2 5 := Classical.byContradiction (fun t => c14 h h9 t)
  have h11 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h12 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h13 : p false 5 6 := Classical.byContradiction (fun t => c12722 h t _x17 _x19 h1 _x1 h3 h7 _x2 _x37 _x7 _x29 _x27)
  have h14 : ¬ p false 0 5 := fun t => c624 h t _x2 _x12 h11 h6 h13
  have h15 : ¬ p false 2 4 := fun t => c634 h h5 _x2 t h11 _x17 h13
  have h16 : p true 0 5 := Classical.byContradiction (fun t => c5 h h14 t)
  have h17 : p true 2 4 := Classical.byContradiction (fun t => c13 h h15 t)
  have h18 : ¬ p true 3 5 := fun t => c12725 h t h17 h16 h0 h1 h2 h3 h8 h10 _x37 h12 _x29 _x27
  have h19 : p true 2 3 := Classical.byContradiction (fun t => c12728 h t h17 h16 h0 h1 h2 h3 h8 h10 _x37 h12 _x29 _x27)
  have h20 : ¬ p true 0 3 := fun t => c55 h t h2 h8 h0 h10 h19
  have h21 : ¬ p true 4 6 := fun t => c12166 h h19 _x4 h10 _x12 _x17 _x10 h2 t _x7 _x29 _x27
  have h22 : ¬ p true 5 6 := fun t => c12729 h t h21 h20 h18 h17 h16 h0 h2 h3 _x37 h12 _x29 _x27
  have h23 : p true 1 6 := Classical.byContradiction (fun t => c1749 h h20 _x29 _x37 h18 _x27 t h21 h22)
  have h24 : p true 2 6 := Classical.byContradiction (fun t => c1748 h h20 _x29 _x37 h18 _x27 t h21 h22)
  exact c481 h h16 h3 h17 h24 h23 h1
theorem c12731 (_x21 : ¬ p false 5 6) (_x17 : ¬ p false 3 5) (_x19 : ¬ p false 4 5) (_x1 : ¬ p false 0 1) (_x25 : p true 0 4) (_x9 : ¬ p false 1 4) (_x2 : p false 0 2) (_x37 : ¬ p true 3 4) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h4 : ¬ p true 2 3 := fun t => c25 h _x25 h2 h0 t h3 h1
  have h5 : ¬ p false 2 5 := fun t => c12720 h t _x2 _x37 _x7 _x29 _x27
  have h6 : p true 2 5 := Classical.byContradiction (fun t => c14 h h5 t)
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h8 : ¬ p true 0 3 := fun t => c129 h _x25 t h3 h6 h0 h7
  have h9 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h10 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h11 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h12 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h13 : p false 1 6 := Classical.byContradiction (fun t => c1322 h _x1 _x7 _x9 t h5 _x17 _x19 _x21)
  have h14 : p true 1 6 := Classical.byContradiction (fun t => c12724 h h12 t h4 h8 h1 h2 _x25 h6 _x37 h0 _x29 _x27)
  have h15 : ¬ p false 2 4 := fun t => c214 h h11 _x2 t h9 h10 h13
  have h16 : ¬ p true 2 4 := fun t => c427 h _x25 h2 h14 h12 h6 t
  exact c13 h h15 h16
theorem c12732 (_x19 : ¬ p false 4 5) (_x10 : ¬ p false 1 5) (_x1 : ¬ p false 0 1) (_x4 : ¬ p false 0 4) (_x12 : p false 2 3) (_x2 : p false 0 2) (_x37 : ¬ p true 3 4) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 _x27)
  have h6 : ¬ p false 1 4 := fun t => c202 h h4 _x2 _x12 h3 t h5
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c9 h h6 t)
  have h8 : ¬ p false 2 5 := fun t => c12720 h t _x2 _x37 _x7 _x29 _x27
  have h9 : p true 2 5 := Classical.byContradiction (fun t => c14 h h8 t)
  have h10 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h11 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h12 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h13 : ¬ p false 3 5 := fun t => c12730 h t _x19 _x10 _x1 _x4 _x12 _x2 _x37 _x7 _x29 _x27
  have h14 : p true 3 5 := Classical.byContradiction (fun t => c17 h h13 t)
  have h15 : p false 5 6 := Classical.byContradiction (fun t => c12731 h t h13 _x19 _x1 h2 h6 _x2 _x37 _x7 _x29 _x27)
  have h16 : ¬ p false 0 5 := fun t => c624 h t _x2 _x12 h10 h5 h15
  have h17 : p true 0 5 := Classical.byContradiction (fun t => c5 h h16 t)
  have h18 : p false 1 6 := Classical.byContradiction (fun t => c1326 h _x1 _x7 h6 t h16 h8 h13 _x19)
  have h19 : ¬ p true 2 4 := fun t => c12725 h h14 t h17 h12 h0 h1 h2 h7 h9 _x37 h11 _x29 _x27
  have h20 : ¬ p false 2 4 := fun t => c214 h h4 _x2 t h10 h3 h18
  exact c13 h h20 h19
theorem c12733 (_x19 : p false 4 5) (_x1 : ¬ p false 0 1) (_x18 : p false 3 6) (_x25 : p true 0 4) (_x12 : p false 2 3) (_x2 : p false 0 2) (_x37 : ¬ p true 3 4) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 _x27)
  have h4 : ¬ p false 1 4 := fun t => c202 h h2 _x2 _x12 h1 t h3
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c9 h h4 t)
  have h6 : ¬ p false 2 5 := fun t => c12720 h t _x2 _x37 _x7 _x29 _x27
  have h7 : p true 2 5 := Classical.byContradiction (fun t => c14 h h6 t)
  have h8 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h9 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h10 : ¬ p false 3 5 := fun t => c626 h h2 _x2 _x12 t _x19 h3
  have h11 : ¬ p false 0 5 := fun t => c630 h t _x2 _x12 _x18 h3 _x19
  have h12 : ¬ p false 5 6 := fun t => c622 h h2 _x2 _x12 h8 _x19 t
  have h13 : p true 3 5 := Classical.byContradiction (fun t => c17 h h10 t)
  have h14 : p true 0 5 := Classical.byContradiction (fun t => c5 h h11 t)
  have h15 : p true 5 6 := Classical.byContradiction (fun t => c21 h h12 t)
  have h16 : p false 1 6 := Classical.byContradiction (fun t => c1325 h _x1 _x7 h4 t h11 h6 h10 h12)
  have h17 : ¬ p true 0 3 := fun t => c129 h _x25 t h13 h7 h9 h5
  have h18 : ¬ p true 2 3 := fun t => c131 h h14 _x25 h5 h9 t h13
  have h19 : ¬ p true 4 6 := fun t => c389 h _x25 h0 h9 h7 h15 t
  have h20 : ¬ p true 2 6 := fun t => c469 h h14 _x25 h5 h9 t h15
  have h21 : ¬ p false 2 4 := fun t => c214 h h2 _x2 t h8 h1 h16
  have h22 : p true 1 6 := Classical.byContradiction (fun t => c1761 h h17 _x29 h18 _x37 _x27 t h20 h19)
  have h23 : p true 2 4 := Classical.byContradiction (fun t => c13 h h21 t)
  exact c427 h _x25 h0 h22 h15 h7 h23
theorem c12734 (_x1 : ¬ p false 0 1) (_x18 : p false 3 6) (_x4 : ¬ p false 0 4) (_x12 : p false 2 3) (_x2 : p false 0 2) (_x37 : ¬ p true 3 4) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 _x27)
  have h4 : ¬ p false 1 4 := fun t => c202 h h2 _x2 _x12 h1 t h3
  have h5 : ¬ p false 2 5 := fun t => c12720 h t _x2 _x37 _x7 _x29 _x27
  have h6 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h7 : ¬ p false 4 5 := fun t => c12733 h t _x1 _x18 h0 _x12 _x2 _x37 _x7 _x29 _x27
  have h8 : p false 1 5 := Classical.byContradiction (fun t => c12732 h h7 t _x1 _x4 _x12 _x2 _x37 _x7 _x29 _x27)
  have h9 : ¬ p false 0 5 := fun t => c610 h h2 t h8 h1 h6 h3
  have h10 : ¬ p false 5 6 := fun t => c322 h h2 _x2 _x12 h1 h8 t
  have h11 : p false 1 6 := Classical.byContradiction (fun t => c1324 h _x1 _x7 h4 t h9 h5 h7 h10)
  have h12 : p false 3 5 := Classical.byContradiction (fun t => c12731 h h10 t h7 _x1 h0 h4 _x2 _x37 _x7 _x29 _x27)
  exact c326 h h2 _x2 _x12 h12 h8 h11
theorem c12735 (_x38 : p true 3 5) (_x22 : ¬ p true 0 1) (_x23 : ¬ p true 0 2) (_x40 : p true 4 5) (_x31 : p true 1 5) (_x26 : ¬ p true 0 5) (_x32 : p true 1 6) (_x36 : p true 2 6) (_x34 : p true 2 4) (_x30 : p true 1 4) (_x35 : p true 2 5) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) : False := by
  have h0 : ¬ p true 2 3 := fun t => c845 h _x32 _x30 _x40 _x38 t _x36
  have h1 : ¬ p true 3 6 := fun t => c833 h _x31 _x30 _x34 _x36 t _x38
  exact c3513 h _x26 _x23 _x22 h1 _x30 h0 _x31 _x37 _x29 _x36 _x35
theorem c12736 (_x18 : p false 3 6) (_x4 : ¬ p false 0 4) (_x12 : p false 2 3) (_x2 : p false 0 2) (_x37 : ¬ p true 3 4) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 _x27)
  have h4 : ¬ p false 1 4 := fun t => c202 h h2 _x2 _x12 h1 t h3
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c9 h h4 t)
  have h6 : ¬ p false 2 5 := fun t => c12720 h t _x2 _x37 _x7 _x29 _x27
  have h7 : p true 2 5 := Classical.byContradiction (fun t => c14 h h6 t)
  have h8 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h9 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h10 : p false 0 1 := Classical.byContradiction (fun t => c12734 h t _x18 _x4 _x12 _x2 _x37 _x7 _x29 _x27)
  have h11 : ¬ p false 2 4 := fun t => c164 h _x2 h10 h1 _x18 h3 t
  have h12 : ¬ p false 2 6 := fun t => c160 h _x2 h10 h1 h8 h3 t
  have h13 : ¬ p false 1 6 := fun t => c188 h _x2 h10 t h3 h8 _x12
  have h14 : p true 2 4 := Classical.byContradiction (fun t => c13 h h11 t)
  have h15 : p true 2 6 := Classical.byContradiction (fun t => c15 h h12 t)
  have h16 : p true 1 6 := Classical.byContradiction (fun t => c11 h h13 t)
  have h17 : ¬ p true 0 5 := fun t => c473 h t h0 h5 h16 h15 h7
  have h18 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h17)
  have h19 : ¬ p false 1 5 := fun t => c610 h h2 h18 t h1 h8 h3
  have h20 : ¬ p false 5 6 := fun t => c504 h h18 h10 h1 h8 h3 t
  have h21 : ¬ p false 4 5 := fun t => c630 h h18 _x2 _x12 _x18 h3 t
  have h22 : p true 1 5 := Classical.byContradiction (fun t => c10 h h19 t)
  have h23 : p true 5 6 := Classical.byContradiction (fun t => c21 h h20 t)
  have h24 : p true 4 5 := Classical.byContradiction (fun t => c19 h h21 t)
  have h25 : ¬ p true 0 2 := fun t => c461 h h0 t h15 h16 h22 h24
  have h26 : ¬ p true 0 1 := fun t => c12209 h h23 _x18 h18 h15 h0 _x12 h22 t h9 h2
  have h27 : ¬ p true 3 5 := fun t => c12735 h t h26 h25 h24 h22 h17 h16 h15 h14 h5 h7 _x37 _x29
  have h28 : p true 3 6 := Classical.byContradiction (fun t => c998 h h26 h25 h17 _x27 _x29 _x37 h27 t)
  exact c4263 h h28 h25 h5 h17 h26 h9 _x37 h24 h14 h7 h27 h23
theorem c12737 (_x32 : p true 1 6) (_x42 : p true 5 6) (_x38 : p true 3 5) (_x22 : p true 0 1) (_x39 : p true 3 6) (_x25 : p true 0 4) (_x30 : p true 1 4) (_x35 : p true 2 5) (_x37 : ¬ p true 3 4) (_x28 : p true 1 2) (_x27 : ¬ p true 0 6) : False := by
  have h0 : ¬ p true 4 6 := fun t => c769 h _x30 _x28 _x35 _x38 _x39 t
  have h1 : ¬ p true 2 4 := fun t => c831 h _x32 _x30 t _x35 _x38 _x39
  have h2 : ¬ p true 0 5 := fun t => c593 h t _x25 _x30 _x32 _x39 _x38
  have h3 : ¬ p true 0 2 := fun t => c305 h t _x22 _x32 _x39 _x38 _x35
  have h4 : ¬ p true 4 5 := fun t => c541 h _x25 _x22 _x32 _x39 _x38 t
  exact c7923 h _x37 h3 _x27 h2 _x25 h0 _x42 h4 _x39 h1 _x28 _x30 _x38
theorem c12738 (_x10 : ¬ p false 1 5) (_x1 : ¬ p false 0 1) (_x4 : ¬ p false 0 4) (_x12 : p false 2 3) (_x2 : p false 0 2) (_x37 : ¬ p true 3 4) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : ¬ p false 3 6 := fun t => c12736 h t _x4 _x12 _x2 _x37 _x7 _x29 _x27
  have h2 : p true 3 6 := Classical.byContradiction (fun t => c18 h h1 t)
  have h3 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 _x27)
  have h7 : ¬ p false 1 4 := fun t => c202 h h5 _x2 _x12 h4 t h6
  have h8 : p true 1 4 := Classical.byContradiction (fun t => c9 h h7 t)
  have h9 : ¬ p false 2 5 := fun t => c12720 h t _x2 _x37 _x7 _x29 _x27
  have h10 : p true 2 5 := Classical.byContradiction (fun t => c14 h h9 t)
  have h11 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h12 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h13 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h14 : p false 4 5 := Classical.byContradiction (fun t => c12732 h t _x10 _x1 _x4 _x12 _x2 _x37 _x7 _x29 _x27)
  have h15 : ¬ p false 3 5 := fun t => c626 h h5 _x2 _x12 t h14 h6
  have h16 : ¬ p false 5 6 := fun t => c622 h h5 _x2 _x12 h11 h14 t
  have h17 : p true 3 5 := Classical.byContradiction (fun t => c17 h h15 t)
  have h18 : p true 5 6 := Classical.byContradiction (fun t => c21 h h16 t)
  have h19 : ¬ p true 4 6 := fun t => c769 h h8 h12 h10 h17 h2 t
  have h20 : ¬ p true 1 6 := fun t => c12737 h t h18 h17 h0 h2 h3 h8 h10 _x37 h12 _x27
  have h21 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h20)
  have h22 : ¬ p false 2 4 := fun t => c214 h h5 _x2 t h11 h4 h21
  have h23 : p true 2 4 := Classical.byContradiction (fun t => c13 h h22 t)
  have h24 : p true 2 6 := Classical.byContradiction (fun t => c12721 h h17 h20 h23 h19 t h18 h13 h0 h3 h8 h10 _x37 _x29)
  exact c833 h h13 h8 h23 h24 h2 h17
theorem c12739 (_x1 : ¬ p false 0 1) (_x4 : ¬ p false 0 4) (_x12 : p false 2 3) (_x2 : p false 0 2) (_x37 : ¬ p true 3 4) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : ¬ p false 3 6 := fun t => c12736 h t _x4 _x12 _x2 _x37 _x7 _x29 _x27
  have h1 : p true 3 6 := Classical.byContradiction (fun t => c18 h h0 t)
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 _x27)
  have h6 : ¬ p false 1 4 := fun t => c202 h h4 _x2 _x12 h3 t h5
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c9 h h6 t)
  have h8 : ¬ p false 2 5 := fun t => c12720 h t _x2 _x37 _x7 _x29 _x27
  have h9 : p true 2 5 := Classical.byContradiction (fun t => c14 h h8 t)
  have h10 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h11 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h12 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h13 : p false 1 5 := Classical.byContradiction (fun t => c12738 h t _x1 _x4 _x12 _x2 _x37 _x7 _x29 _x27)
  have h14 : ¬ p false 0 5 := fun t => c610 h h4 t h13 h3 h10 h5
  have h15 : ¬ p false 5 6 := fun t => c322 h h4 _x2 _x12 h3 h13 t
  have h16 : p true 0 5 := Classical.byContradiction (fun t => c5 h h14 t)
  have h17 : p true 5 6 := Classical.byContradiction (fun t => c21 h h15 t)
  have h18 : ¬ p true 2 6 := fun t => c469 h h16 h2 h7 h11 t h17
  have h19 : ¬ p true 2 3 := fun t => c265 h h16 h12 h11 t h1 h17
  have h20 : ¬ p true 4 6 := fun t => c389 h h2 h12 h11 h9 h17 t
  have h21 : ¬ p true 0 3 := fun t => c269 h t h12 h11 h9 h17 h1
  have h22 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h18)
  have h23 : p true 1 6 := Classical.byContradiction (fun t => c1761 h h21 _x29 h19 _x37 _x27 t h18 h20)
  have h24 : ¬ p false 4 5 := fun t => c798 h h13 h3 _x12 h22 h5 t
  have h25 : ¬ p true 2 4 := fun t => c427 h h2 h12 h23 h17 h9 t
  have h26 : p false 1 6 := Classical.byContradiction (fun t => c1324 h _x1 _x7 h6 t h14 h8 h24 h15)
  have h27 : p false 3 5 := Classical.byContradiction (fun t => c12731 h h15 t h24 _x1 h2 h6 _x2 _x37 _x7 _x29 _x27)
  have h28 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h25)
  exact c854 h h26 h13 h27 _x12 h28 h5
theorem c12740 (_x4 : ¬ p false 0 4) (_x12 : p false 2 3) (_x2 : p false 0 2) (_x37 : ¬ p true 3 4) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 _x27)
  have h3 : ¬ p false 1 4 := fun t => c202 h h1 _x2 _x12 h0 t h2
  have h4 : p true 1 4 := Classical.byContradiction (fun t => c9 h h3 t)
  have h5 : ¬ p false 2 5 := fun t => c12720 h t _x2 _x37 _x7 _x29 _x27
  have h6 : p true 2 5 := Classical.byContradiction (fun t => c14 h h5 t)
  have h7 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h8 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h9 : ¬ p false 3 6 := fun t => c12736 h t _x4 _x12 _x2 _x37 _x7 _x29 _x27
  have h10 : p true 3 6 := Classical.byContradiction (fun t => c18 h h9 t)
  have h11 : p false 0 1 := Classical.byContradiction (fun t => c12739 h t _x4 _x12 _x2 _x37 _x7 _x29 _x27)
  have h12 : ¬ p false 2 6 := fun t => c160 h _x2 h11 h0 h7 h2 t
  have h13 : ¬ p false 2 4 := fun t => c154 h h1 h11 h0 _x12 t h2
  have h14 : ¬ p false 1 6 := fun t => c188 h _x2 h11 t h2 h7 _x12
  have h15 : p true 2 6 := Classical.byContradiction (fun t => c15 h h12 t)
  have h16 : p true 2 4 := Classical.byContradiction (fun t => c13 h h13 t)
  have h17 : p true 1 6 := Classical.byContradiction (fun t => c11 h h14 t)
  have h18 : ¬ p true 3 5 := fun t => c831 h h17 h4 h16 h6 t h10
  have h19 : ¬ p true 0 5 := fun t => c473 h t h8 h4 h17 h15 h6
  have h20 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h18)
  have h21 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h19)
  have h22 : ¬ p false 4 5 := fun t => c626 h h1 _x2 _x12 h20 t h2
  have h23 : ¬ p false 5 6 := fun t => c504 h h21 h11 h0 h7 h2 t
  exact c1827 h _x4 h3 h13 h22 h14 h12 h9 h23
theorem c12741 (_x21 : ¬ p false 5 6) (_x15 : p false 2 6) (_x19 : ¬ p false 4 5) (_x1 : ¬ p false 0 1) (_x11 : ¬ p false 1 6) (_x9 : ¬ p false 1 4) (_x14 : ¬ p false 2 5) (_x2 : p false 0 2) (_x16 : p false 3 4) (_x20 : p false 4 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 0 5 := Classical.byContradiction (fun t => c1324 h _x1 _x7 _x9 _x11 t _x14 _x19 _x21)
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c1322 h _x1 _x7 _x9 _x11 _x14 t _x19 _x21)
  exact c662 h h0 _x2 _x15 _x20 _x16 h1
theorem c12742 (_x19 : ¬ p false 4 5) (_x25 : p true 0 4) (_x1 : ¬ p false 0 1) (_x11 : ¬ p false 1 6) (_x4 : p false 0 4) (_x9 : ¬ p false 1 4) (_x12 : p false 2 3) (_x14 : ¬ p false 2 5) (_x2 : p false 0 2) (_x16 : p false 3 4) (_x20 : p false 4 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h4 : ¬ p true 2 6 := fun t => c421 h _x25 h0 h1 t h2 h3
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h4)
  have h6 : p false 5 6 := Classical.byContradiction (fun t => c12741 h t h5 _x19 _x1 _x11 _x9 _x14 _x2 _x16 _x20 _x7)
  have h7 : ¬ p false 0 5 := fun t => c624 h t _x2 _x12 _x16 _x20 h6
  have h8 : ¬ p false 3 5 := fun t => c666 h _x4 _x2 h5 h6 t _x16
  exact c1326 h _x1 _x7 _x9 _x11 h7 _x14 h8 _x19
theorem c12743 (_x25 : p true 0 4) (_x1 : ¬ p false 0 1) (_x12 : p false 2 3) (_x2 : p false 0 2) (_x37 : ¬ p true 3 4) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 _x27)
  have h3 : p false 0 4 := Classical.byContradiction (fun t => c12740 h t _x12 _x2 _x37 _x7 _x29 _x27)
  have h4 : ¬ p false 1 6 := fun t => c204 h h3 _x2 _x12 h1 t h2
  have h5 : p true 1 6 := Classical.byContradiction (fun t => c11 h h4 t)
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h7 : ¬ p false 1 4 := fun t => c202 h h6 _x2 _x12 h1 t h2
  have h8 : p true 1 4 := Classical.byContradiction (fun t => c9 h h7 t)
  have h9 : ¬ p false 2 5 := fun t => c12720 h t _x2 _x37 _x7 _x29 _x27
  have h10 : p true 2 5 := Classical.byContradiction (fun t => c14 h h9 t)
  have h11 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h12 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h13 : p false 4 5 := Classical.byContradiction (fun t => c12742 h t _x25 _x1 h4 h3 h7 _x12 h9 _x2 h11 h2 _x7)
  have h14 : ¬ p false 3 5 := fun t => c626 h h6 _x2 _x12 t h13 h2
  have h15 : ¬ p false 5 6 := fun t => c622 h h6 _x2 _x12 h11 h13 t
  have h16 : ¬ p false 3 6 := fun t => c12733 h h13 _x1 t _x25 _x12 _x2 _x37 _x7 _x29 _x27
  have h17 : p true 3 5 := Classical.byContradiction (fun t => c17 h h14 t)
  have h18 : p true 5 6 := Classical.byContradiction (fun t => c21 h h15 t)
  have h19 : p true 3 6 := Classical.byContradiction (fun t => c18 h h16 t)
  exact c12737 h h5 h18 h17 h0 h19 _x25 h8 h10 _x37 h12 _x27
theorem c12744 (_x21 : ¬ p false 5 6) (_x19 : ¬ p false 4 5) (_x1 : ¬ p false 0 1) (_x12 : p false 2 3) (_x2 : p false 0 2) (_x37 : ¬ p true 3 4) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h1 : ¬ p true 0 4 := fun t => c12743 h t _x1 _x12 _x2 _x37 _x7 _x29 _x27
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 _x27)
  have h5 : p false 0 4 := Classical.byContradiction (fun t => c12740 h t _x12 _x2 _x37 _x7 _x29 _x27)
  have h6 : ¬ p false 1 6 := fun t => c204 h h5 _x2 _x12 h3 t h4
  have h7 : p true 1 6 := Classical.byContradiction (fun t => c11 h h6 t)
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h9 : ¬ p false 1 4 := fun t => c202 h h8 _x2 _x12 h3 t h4
  have h10 : p true 1 4 := Classical.byContradiction (fun t => c9 h h9 t)
  have h11 : ¬ p false 2 5 := fun t => c12720 h t _x2 _x37 _x7 _x29 _x27
  have h12 : p true 2 5 := Classical.byContradiction (fun t => c14 h h11 t)
  have h13 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h14 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h15 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h16 : p false 0 5 := Classical.byContradiction (fun t => c1324 h _x1 _x7 h9 h6 t h11 _x19 _x21)
  have h17 : p false 3 5 := Classical.byContradiction (fun t => c1322 h _x1 _x7 h9 h6 h11 t _x19 _x21)
  have h18 : ¬ p false 2 6 := fun t => c12741 h _x21 t _x19 _x1 h6 h9 h11 _x2 h13 h4 _x7
  have h19 : ¬ p false 1 5 := fun t => c610 h h8 h16 t h3 h13 h4
  have h20 : ¬ p false 2 4 := fun t => c734 h h8 h16 h17 _x12 t h4
  have h21 : p true 2 6 := Classical.byContradiction (fun t => c15 h h18 t)
  have h22 : p true 1 5 := Classical.byContradiction (fun t => c10 h h19 t)
  have h23 : p true 2 4 := Classical.byContradiction (fun t => c13 h h20 t)
  have h24 : ¬ p true 0 2 := fun t => c401 h t h2 h10 h0 h15 h21
  have h25 : ¬ p true 0 5 := fun t => c397 h t h2 h10 h23 h21 h15
  have h26 : p true 2 3 := Classical.byContradiction (fun t => c12329 h t h23 h24 h7 h0 h25 h1 _x37 h14 _x29 _x27)
  have h27 : ¬ p true 3 5 := fun t => c827 h h7 h10 h23 h26 t h15
  have h28 : ¬ p true 3 6 := fun t => c859 h h7 h22 h0 h23 h26 t
  exact c3068 h h25 h1 h24 _x29 _x37 h28 h27 h21 h0 h12 h10
theorem c12745 (_x19 : ¬ p false 4 5) (_x1 : ¬ p false 0 1) (_x12 : p false 2 3) (_x2 : p false 0 2) (_x37 : ¬ p true 3 4) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 _x27)
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c12740 h t _x12 _x2 _x37 _x7 _x29 _x27)
  have h3 : ¬ p false 1 6 := fun t => c204 h h2 _x2 _x12 h0 t h1
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h5 : ¬ p false 1 4 := fun t => c202 h h4 _x2 _x12 h0 t h1
  have h6 : ¬ p false 2 5 := fun t => c12720 h t _x2 _x37 _x7 _x29 _x27
  have h7 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h8 : p false 5 6 := Classical.byContradiction (fun t => c12744 h t _x19 _x1 _x12 _x2 _x37 _x7 _x29 _x27)
  have h9 : ¬ p false 0 5 := fun t => c624 h t _x2 _x12 h7 h1 h8
  have h10 : ¬ p false 3 5 := fun t => c628 h h2 _x2 _x12 t h8 h1
  exact c1326 h _x1 _x7 h5 h3 h9 h6 h10 _x19
theorem c12746 (_x1 : ¬ p false 0 1) (_x12 : p false 2 3) (_x2 : p false 0 2) (_x37 : ¬ p true 3 4) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 _x27)
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c12740 h t _x12 _x2 _x37 _x7 _x29 _x27)
  have h3 : ¬ p false 1 6 := fun t => c204 h h2 _x2 _x12 h0 t h1
  have h4 : p true 1 6 := Classical.byContradiction (fun t => c11 h h3 t)
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h6 : ¬ p false 1 4 := fun t => c202 h h5 _x2 _x12 h0 t h1
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c9 h h6 t)
  have h8 : ¬ p false 2 5 := fun t => c12720 h t _x2 _x37 _x7 _x29 _x27
  have h9 : p true 2 5 := Classical.byContradiction (fun t => c14 h h8 t)
  have h10 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h11 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h12 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h13 : p false 4 5 := Classical.byContradiction (fun t => c12745 h t _x1 _x12 _x2 _x37 _x7 _x29 _x27)
  have h14 : ¬ p false 3 5 := fun t => c626 h h5 _x2 _x12 t h13 h1
  have h15 : ¬ p false 1 5 := fun t => c84 h h2 _x2 _x12 h0 t h13
  have h16 : ¬ p false 5 6 := fun t => c622 h h5 _x2 _x12 h10 h13 t
  have h17 : p true 3 5 := Classical.byContradiction (fun t => c17 h h14 t)
  have h18 : p false 0 5 := Classical.byContradiction (fun t => c1325 h _x1 _x7 h6 h3 t h8 h14 h16)
  have h19 : p true 1 5 := Classical.byContradiction (fun t => c10 h h15 t)
  have h20 : ¬ p false 2 6 := fun t => c740 h h5 h18 h13 h10 _x12 t
  have h21 : ¬ p false 3 6 := fun t => c630 h h18 _x2 _x12 t h1 h13
  have h22 : p true 2 6 := Classical.byContradiction (fun t => c15 h h20 t)
  have h23 : p true 3 6 := Classical.byContradiction (fun t => c18 h h21 t)
  have h24 : ¬ p true 0 2 := fun t => c293 h t h12 h19 h17 h23 h22
  have h25 : ¬ p true 0 3 := fun t => c301 h t h12 h4 h22 h9 h17
  have h26 : ¬ p true 0 5 := fun t => c271 h t h12 h11 h22 h23 h17
  have h27 : ¬ p true 4 5 := fun t => c781 h h7 h11 h22 h23 h17 t
  have h28 : ¬ p true 2 4 := fun t => c833 h h19 h7 t h22 h23 h17
  have h29 : ¬ p true 4 6 := fun t => c769 h h7 h11 h9 h17 h23 t
  exact c1037 h h24 h25 h26 _x27 h28 _x37 h27 h29
theorem c12747 (_x25 : p true 0 4) (_x42 : p true 5 6) (_x40 : p true 4 5) (_x24 : p true 0 3) (_x36 : p true 2 6) (_x32 : p true 1 6) (_x30 : p true 1 4) (_x35 : p true 2 5) (_x37 : ¬ p true 3 4) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) : False := by
  have h0 : ¬ p true 0 5 := fun t => c473 h t _x25 _x30 _x32 _x36 _x35
  have h1 : ¬ p true 0 1 := fun t => c421 h _x25 t _x32 _x36 _x35 _x40
  have h2 : ¬ p true 3 5 := fun t => c129 h _x25 _x24 t _x35 _x28 _x30
  have h3 : ¬ p true 2 3 := fun t => c241 h _x25 _x24 t _x36 _x32 _x30
  have h4 : ¬ p true 0 2 := fun t => c457 h _x25 t _x35 _x42 _x32 _x30
  exact c3439 h h0 h4 h1 _x30 h3 _x29 _x37 h2 _x42 _x35 _x28
theorem c12748 (_x22 : p true 0 1) (_x31 : p true 1 5) (_x17 : p false 3 5) (_x25 : ¬ p true 0 4) (_x42 : p true 5 6) (_x40 : p true 4 5) (_x24 : p true 0 3) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x32 : p true 1 6) (_x30 : p true 1 4) (_x35 : p true 2 5) (_x2 : p false 0 2) (_x20 : p false 4 6) (_x27 : ¬ p true 0 6) : False := by
  have h0 : ¬ p true 0 5 := fun t => c397 h t _x22 _x30 _x34 _x36 _x42
  have h1 : ¬ p true 3 6 := fun t => c289 h _x24 _x22 _x31 _x35 _x36 t
  have h2 : ¬ p true 0 2 := fun t => c429 h t _x22 _x32 _x42 _x40 _x34
  exact c11878 h _x22 h2 _x32 _x31 h1 _x25 _x2 _x20 _x24 _x40 _x17 _x34 _x27 h0
theorem c12749 (_x38 : p true 3 5) (_x22 : ¬ p true 0 1) (_x31 : p true 1 5) (_x25 : ¬ p true 0 4) (_x42 : p true 5 6) (_x24 : p true 0 3) (_x34 : p true 2 4) (_x32 : p true 1 6) (_x30 : p true 1 4) (_x35 : p true 2 5) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : ¬ p true 3 6 := fun t => c831 h _x32 _x30 _x34 _x35 _x38 t
  have h1 : ¬ p true 2 3 := fun t => c827 h _x32 _x30 _x34 t _x38 _x42
  have h2 : ¬ p true 0 2 := fun t => c93 h _x24 t _x34 _x30 _x31 _x38
  exact c1005 h _x22 h2 _x25 _x27 _x29 h1 _x37 h0
theorem c12750 (_x17 : p false 3 5) (_x42 : p true 5 6) (_x40 : p true 4 5) (_x12 : p false 2 3) (_x2 : p false 0 2) (_x37 : ¬ p true 3 4) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : ¬ p false 2 5 := fun t => c12720 h t _x2 _x37 _x7 _x29 _x27
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h h1 t)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 _x27)
  have h6 : ¬ p false 1 4 := fun t => c202 h h4 _x2 _x12 h3 t h5
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c9 h h6 t)
  have h8 : p false 0 4 := Classical.byContradiction (fun t => c12740 h t _x12 _x2 _x37 _x7 _x29 _x27)
  have h9 : ¬ p false 1 6 := fun t => c204 h h8 _x2 _x12 h3 t h5
  have h10 : p true 1 6 := Classical.byContradiction (fun t => c11 h h9 t)
  have h11 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h12 : p false 0 1 := Classical.byContradiction (fun t => c12746 h t _x12 _x2 _x37 _x7 _x29 _x27)
  have h13 : ¬ p false 2 6 := fun t => c160 h _x2 h12 h3 h11 h5 t
  have h14 : p true 2 6 := Classical.byContradiction (fun t => c15 h h13 t)
  have h15 : ¬ p false 0 3 := fun t => c4881 h h8 t h12 _x2
  have h16 : p true 0 3 := Classical.byContradiction (fun t => c3 h h15 t)
  have h17 : ¬ p true 0 4 := fun t => c12747 h t _x42 _x40 h16 h14 h10 h7 h2 _x37 h0 _x29
  have h18 : ¬ p false 2 4 := fun t => c4666 h h5 _x12 t h1 h3 h8 _x2 h12
  have h19 : p true 2 4 := Classical.byContradiction (fun t => c13 h h18 t)
  have h20 : ¬ p false 1 5 := fun t => c526 h h4 h12 t _x17 h11 h5
  have h21 : p true 1 5 := Classical.byContradiction (fun t => c10 h h20 t)
  have h22 : ¬ p true 0 1 := fun t => c12748 h t h21 _x17 h17 _x42 _x40 h16 h19 h14 h10 h7 h2 _x2 h5 _x27
  have h23 : ¬ p true 3 5 := fun t => c12749 h t h22 h21 h17 _x42 h16 h19 h10 h7 h2 _x37 _x29 _x27
  have h24 : p true 2 3 := Classical.byContradiction (fun t => c3898 h _x37 h21 h0 t _x40 _x29 h14 h19 h7 h23 h10 _x42)
  have h25 : ¬ p true 0 5 := fun t => c115 h t h16 h24 h0 h7 _x40
  have h26 : ¬ p true 3 6 := fun t => c859 h h10 h21 _x40 h19 h24 t
  exact c993 h h22 h17 h25 _x27 _x29 _x37 h23 h26
theorem c12751 (_x42 : p true 5 6) (_x40 : p true 4 5) (_x12 : p false 2 3) (_x2 : p false 0 2) (_x37 : ¬ p true 3 4) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 0 4 := Classical.byContradiction (fun t => c12740 h t _x12 _x2 _x37 _x7 _x29 _x27)
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c12746 h t _x12 _x2 _x37 _x7 _x29 _x27)
  have h2 : ¬ p false 0 3 := fun t => c4881 h h0 t h1 _x2
  have h3 : p true 0 3 := Classical.byContradiction (fun t => c3 h h2 t)
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 _x27)
  have h5 : ¬ p false 2 5 := fun t => c12720 h t _x2 _x37 _x7 _x29 _x27
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h7 : ¬ p false 2 4 := fun t => c4666 h h4 _x12 t h5 h6 h0 _x2 h1
  have h8 : p true 2 4 := Classical.byContradiction (fun t => c13 h h7 t)
  have h9 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h10 : ¬ p false 2 6 := fun t => c160 h _x2 h1 h6 h9 h4 t
  have h11 : p true 2 6 := Classical.byContradiction (fun t => c15 h h10 t)
  have h12 : ¬ p false 1 6 := fun t => c204 h h0 _x2 _x12 h6 t h4
  have h13 : p true 1 6 := Classical.byContradiction (fun t => c11 h h12 t)
  have h14 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h15 : ¬ p false 1 4 := fun t => c202 h h14 _x2 _x12 h6 t h4
  have h16 : p true 1 4 := Classical.byContradiction (fun t => c9 h h15 t)
  have h17 : p true 2 5 := Classical.byContradiction (fun t => c14 h h5 t)
  have h18 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h19 : ¬ p true 0 4 := fun t => c12747 h t _x42 _x40 h3 h11 h13 h16 h17 _x37 h18 _x29
  have h20 : ¬ p false 3 5 := fun t => c12750 h t _x42 _x40 _x12 _x2 _x37 _x7 _x29 _x27
  have h21 : p true 3 5 := Classical.byContradiction (fun t => c17 h h20 t)
  have h22 : ¬ p true 0 1 := fun t => c301 h h3 t h13 h11 h17 h21
  have h23 : ¬ p true 3 6 := fun t => c831 h h13 h16 h8 h17 h21 t
  have h24 : ¬ p true 2 3 := fun t => c827 h h13 h16 h8 t h21 _x42
  have h25 : ¬ p true 0 2 := fun t => c77 h h3 t h18 h16 _x40 h21
  exact c1005 h h22 h25 h19 _x27 _x29 h24 _x37 h23
theorem c12752 (_x40 : p true 4 5) (_x12 : p false 2 3) (_x2 : p false 0 2) (_x37 : ¬ p true 3 4) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 0 4 := Classical.byContradiction (fun t => c12740 h t _x12 _x2 _x37 _x7 _x29 _x27)
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c12746 h t _x12 _x2 _x37 _x7 _x29 _x27)
  have h2 : ¬ p false 0 3 := fun t => c4881 h h0 t h1 _x2
  have h3 : p true 0 3 := Classical.byContradiction (fun t => c3 h h2 t)
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 _x27)
  have h5 : ¬ p false 2 5 := fun t => c12720 h t _x2 _x37 _x7 _x29 _x27
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h7 : ¬ p false 2 4 := fun t => c4666 h h4 _x12 t h5 h6 h0 _x2 h1
  have h8 : p true 2 4 := Classical.byContradiction (fun t => c13 h h7 t)
  have h9 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h10 : ¬ p false 2 6 := fun t => c160 h _x2 h1 h6 h9 h4 t
  have h11 : p true 2 6 := Classical.byContradiction (fun t => c15 h h10 t)
  have h12 : ¬ p false 1 6 := fun t => c204 h h0 _x2 _x12 h6 t h4
  have h13 : p true 1 6 := Classical.byContradiction (fun t => c11 h h12 t)
  have h14 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h15 : ¬ p false 1 4 := fun t => c202 h h14 _x2 _x12 h6 t h4
  have h16 : p true 1 4 := Classical.byContradiction (fun t => c9 h h15 t)
  have h17 : p true 2 5 := Classical.byContradiction (fun t => c14 h h5 t)
  have h18 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h19 : ¬ p true 5 6 := fun t => c12751 h t _x40 _x12 _x2 _x37 _x7 _x29 _x27
  have h20 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h19)
  have h21 : ¬ p false 3 5 := fun t => c508 h h0 h1 h6 t h20 h4
  have h22 : p true 3 5 := Classical.byContradiction (fun t => c17 h h21 t)
  have h23 : ¬ p true 0 4 := fun t => c129 h t h3 h22 h17 h18 h16
  have h24 : ¬ p true 0 1 := fun t => c301 h h3 t h13 h11 h17 h22
  have h25 : ¬ p true 3 6 := fun t => c831 h h13 h16 h8 h17 h22 t
  have h26 : ¬ p true 2 3 := fun t => c845 h h13 h16 _x40 h22 t h11
  have h27 : ¬ p true 0 2 := fun t => c77 h h3 t h18 h16 _x40 h22
  exact c1005 h h24 h27 h23 _x27 _x29 h26 _x37 h25
theorem c12753 (_x12 : p false 2 3) (_x2 : p false 0 2) (_x37 : ¬ p true 3 4) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : ¬ p false 2 5 := fun t => c12720 h t _x2 _x37 _x7 _x29 _x27
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h h0 t)
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 _x27)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h7 : ¬ p false 1 4 := fun t => c202 h h6 _x2 _x12 h5 t h3
  have h8 : p true 1 4 := Classical.byContradiction (fun t => c9 h h7 t)
  have h9 : p false 0 4 := Classical.byContradiction (fun t => c12740 h t _x12 _x2 _x37 _x7 _x29 _x27)
  have h10 : ¬ p false 1 6 := fun t => c204 h h9 _x2 _x12 h5 t h3
  have h11 : p true 1 6 := Classical.byContradiction (fun t => c11 h h10 t)
  have h12 : p false 0 1 := Classical.byContradiction (fun t => c12746 h t _x12 _x2 _x37 _x7 _x29 _x27)
  have h13 : ¬ p false 2 6 := fun t => c160 h _x2 h12 h5 h2 h3 t
  have h14 : ¬ p false 2 4 := fun t => c4666 h h3 _x12 t h0 h5 h9 _x2 h12
  have h15 : ¬ p false 0 3 := fun t => c4881 h h9 t h12 _x2
  have h16 : p true 2 6 := Classical.byContradiction (fun t => c15 h h13 t)
  have h17 : p true 2 4 := Classical.byContradiction (fun t => c13 h h14 t)
  have h18 : p true 0 3 := Classical.byContradiction (fun t => c3 h h15 t)
  have h19 : ¬ p true 4 5 := fun t => c12752 h t _x12 _x2 _x37 _x7 _x29 _x27
  have h20 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h19)
  have h21 : ¬ p false 1 5 := fun t => c68 h _x2 h12 t h20 h2 _x12
  have h22 : ¬ p false 3 5 := fun t => c506 h h6 h12 h5 t h20 h3
  have h23 : ¬ p false 5 6 := fun t => c502 h h6 h12 h5 h2 h20 t
  have h24 : p true 1 5 := Classical.byContradiction (fun t => c10 h h21 t)
  have h25 : p true 3 5 := Classical.byContradiction (fun t => c17 h h22 t)
  have h26 : p true 5 6 := Classical.byContradiction (fun t => c21 h h23 t)
  have h27 : ¬ p true 0 4 := fun t => c129 h t h18 h25 h1 h4 h8
  have h28 : ¬ p true 0 1 := fun t => c301 h h18 t h11 h16 h1 h25
  exact c12749 h h25 h28 h24 h27 h26 h18 h17 h11 h8 h1 _x37 _x29 _x27
theorem c12754 (_x32 : p true 1 6) (_x25 : p true 0 4) (_x1 : ¬ p false 0 1) (_x21 : ¬ p false 5 6) (_x19 : ¬ p false 4 5) (_x33 : p true 2 3) (_x14 : ¬ p false 2 5) (_x2 : p false 0 2) (_x16 : p false 3 4) (_x20 : p false 4 6) (_x7 : ¬ p false 1 2) (_x8 : p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h1 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h4 : ¬ p true 2 6 := fun t => c393 h _x25 h3 h2 t h1 h0
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h4)
  have h6 : ¬ p true 3 5 := fun t => c25 h _x25 h3 h2 _x33 t h0
  have h7 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h6)
  have h8 : ¬ p false 0 5 := fun t => c662 h t _x2 h5 _x20 _x16 h7
  have h9 : p true 0 5 := Classical.byContradiction (fun t => c5 h h8 t)
  have h10 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h11 : ¬ p true 0 3 := fun t => c357 h h9 t _x33 h2 _x32 h1
  have h12 : ¬ p true 2 4 := fun t => c427 h _x25 h3 _x32 h1 h10 t
  have h13 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h11)
  have h14 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h12)
  have h15 : ¬ p false 1 4 := fun t => c224 h h13 _x2 h5 _x20 t _x8
  have h16 : ¬ p false 1 6 := fun t => c214 h _x6 _x2 h14 _x16 _x8 t
  exact c1324 h _x1 _x7 h15 h16 h8 _x14 _x19 _x21
theorem c12755 (_x25 : p true 0 4) (_x1 : ¬ p false 0 1) (_x21 : ¬ p false 5 6) (_x19 : ¬ p false 4 5) (_x2 : p false 0 2) (_x37 : ¬ p true 3 4) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h3 : ¬ p false 2 3 := fun t => c12753 h t _x2 _x37 _x7 _x29 _x27
  have h4 : p true 2 3 := Classical.byContradiction (fun t => c12 h h3 t)
  have h5 : ¬ p false 2 5 := fun t => c12720 h t _x2 _x37 _x7 _x29 _x27
  have h6 : p true 2 5 := Classical.byContradiction (fun t => c14 h h5 t)
  have h7 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h8 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 _x27)
  have h9 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h10 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h11 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h12 : ¬ p true 2 6 := fun t => c393 h _x25 h0 h9 t h1 h2
  have h13 : ¬ p true 4 6 := fun t => c389 h _x25 h0 h9 h6 h1 t
  have h14 : ¬ p true 3 5 := fun t => c25 h _x25 h0 h9 h4 t h2
  have h15 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h12)
  have h16 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h14)
  have h17 : ¬ p false 0 5 := fun t => c662 h t _x2 h15 h8 h7 h16
  have h18 : ¬ p true 1 6 := fun t => c12754 h t _x25 _x1 _x21 _x19 h4 h5 _x2 h7 h8 _x7 h10 h11
  have h19 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h18)
  have h20 : p true 0 3 := Classical.byContradiction (fun t => c1751 h t _x29 _x37 h14 _x27 h18 h12 h13)
  have h21 : ¬ p false 2 4 := fun t => c214 h h11 _x2 t h7 h10 h19
  have h22 : ¬ p true 1 4 := fun t => c55 h h20 h0 t h2 h6 h4
  have h23 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h22)
  have h24 : ¬ p false 0 3 := fun t => c224 h t _x2 h15 h8 h23 h10
  have h25 : ¬ p false 0 4 := fun t => c218 h t _x2 h15 h19 h10 h7
  exact c936 h _x1 h24 h25 h17 _x7 h3 h21 h5
theorem c12756 (_x15 : p false 2 6) (_x9 : ¬ p false 1 4) (_x4 : p false 0 4) (_x1 : ¬ p false 0 1) (_x21 : ¬ p false 5 6) (_x19 : ¬ p false 4 5) (_x14 : ¬ p false 2 5) (_x2 : p false 0 2) (_x16 : p false 3 4) (_x20 : p false 4 6) (_x7 : ¬ p false 1 2) (_x8 : p false 1 3) : False := by
  have h0 : ¬ p false 1 6 := fun t => c218 h _x4 _x2 _x15 t _x8 _x16
  exact c12741 h _x21 _x15 _x19 _x1 h0 _x9 _x14 _x2 _x16 _x20 _x7
theorem c12757 (_x9 : ¬ p false 1 4) (_x30 : p true 1 4) (_x17 : p false 3 5) (_x32 : p true 1 6) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) (_x21 : ¬ p false 5 6) (_x19 : ¬ p false 4 5) (_x33 : p true 2 3) (_x14 : ¬ p false 2 5) (_x2 : p false 0 2) (_x37 : ¬ p true 3 4) (_x20 : p false 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h2 : ¬ p true 3 6 := fun t => c843 h _x32 _x30 h1 h0 _x33 t
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h2)
  have h4 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h6 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h7 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h9 : ¬ p false 2 6 := fun t => c12756 h t _x9 h4 _x1 _x21 _x19 _x14 _x2 h7 _x20 _x7 h8
  have h10 : p true 2 6 := Classical.byContradiction (fun t => c15 h h9 t)
  have h11 : ¬ p true 3 5 := fun t => c845 h _x32 _x30 h1 t _x33 h10
  have h12 : ¬ p true 0 2 := fun t => c401 h t h5 _x30 h1 h6 h10
  have h13 : p true 0 5 := Classical.byContradiction (fun t => c3068 h t _x25 h12 _x29 _x37 h2 h11 h10 h1 h0 _x30)
  have h14 : ¬ p true 2 4 := fun t => c397 h h13 h5 _x30 t h10 h6
  have h15 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h14)
  have h16 : ¬ p false 1 6 := fun t => c214 h _x6 _x2 h15 h7 h8 t
  have h17 : ¬ p false 0 5 := fun t => c642 h t _x2 h15 _x20 h3 _x17
  exact c8278 h h16 _x9 _x14 h17 _x21 h15 _x6 _x1 h3 _x19 h4
theorem c12758 (_x30 : p true 1 4) (_x17 : p false 3 5) (_x32 : p true 1 6) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) (_x21 : ¬ p false 5 6) (_x19 : ¬ p false 4 5) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x2 : p false 0 2) (_x37 : ¬ p true 3 4) (_x20 : p false 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h4 : ¬ p true 0 3 := fun t => c307 h t h1 _x32 h0 h3 h2
  have h5 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h4)
  have h6 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h7 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h9 : ¬ p true 3 6 := fun t => c843 h _x32 _x30 h7 h3 h2 t
  have h10 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h9)
  have h11 : p false 1 4 := Classical.byContradiction (fun t => c12757 h t _x30 _x17 _x32 _x25 _x1 _x21 _x19 h2 _x14 _x2 _x37 _x20 _x7 _x29 _x6)
  have h12 : ¬ p false 1 5 := fun t => c570 h _x6 h5 _x17 t h11 _x20
  have h13 : ¬ p false 0 5 := fun t => c614 h _x6 t _x17 h8 h11 _x20
  have h14 : ¬ p false 2 4 := fun t => c210 h _x6 _x2 t h11 h8 h10
  have h15 : ¬ p false 2 6 := fun t => c222 h h6 _x2 t h10 h8 h11
  exact c1514 h _x7 _x12 h14 h15 h13 h12 _x19 _x21
theorem c12759 (_x17 : p false 3 5) (_x32 : p true 1 6) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) (_x21 : ¬ p false 5 6) (_x19 : ¬ p false 4 5) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x2 : p false 0 2) (_x37 : ¬ p true 3 4) (_x20 : p false 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h4 : ¬ p true 0 3 := fun t => c307 h t h1 _x32 h0 h3 h2
  have h5 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h4)
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h8 : ¬ p true 1 4 := fun t => c12758 h t _x17 _x32 _x25 _x1 _x21 _x19 _x12 _x14 _x2 _x37 _x20 _x7 _x29 _x6
  have h9 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h8)
  have h10 : ¬ p false 1 5 := fun t => c570 h _x6 h5 _x17 t h9 _x20
  have h11 : ¬ p false 0 5 := fun t => c614 h _x6 t _x17 h7 h9 _x20
  have h12 : ¬ p false 2 6 := fun t => c224 h h5 _x2 t _x20 h9 h7
  have h13 : p true 0 5 := Classical.byContradiction (fun t => c5 h h11 t)
  have h14 : p false 2 4 := Classical.byContradiction (fun t => c1514 h _x7 _x12 t h12 h11 h10 _x19 _x21)
  have h15 : ¬ p true 3 6 := fun t => c265 h h13 h1 h6 h2 t h0
  have h16 : ¬ p false 3 6 := fun t => c210 h _x6 _x2 h14 h9 h7 t
  exact c18 h h16 h15
theorem c12760 (_x9 : ¬ p false 1 4) (_x38 : p true 3 5) (_x32 : p true 1 6) (_x4 : p false 0 4) (_x1 : ¬ p false 0 1) (_x21 : ¬ p false 5 6) (_x19 : ¬ p false 4 5) (_x33 : p true 2 3) (_x14 : ¬ p false 2 5) (_x2 : p false 0 2) (_x16 : p false 3 4) (_x20 : p false 4 6) (_x7 : ¬ p false 1 2) (_x8 : p false 1 3) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h2 : ¬ p false 2 6 := fun t => c12756 h t _x9 _x4 _x1 _x21 _x19 _x14 _x2 _x16 _x20 _x7 _x8
  have h3 : ¬ p true 2 6 := fun t => c845 h _x32 h1 h0 _x38 _x33 t
  exact c15 h h2 h3
theorem c12761 (_x32 : p true 1 6) (_x1 : ¬ p false 0 1) (_x21 : ¬ p false 5 6) (_x19 : ¬ p false 4 5) (_x2 : p false 0 2) (_x37 : ¬ p true 3 4) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : ¬ p true 0 4 := fun t => c12755 h t _x1 _x21 _x19 _x2 _x37 _x7 _x29 _x27
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h0)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h4 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h5 : ¬ p false 2 3 := fun t => c12753 h t _x2 _x37 _x7 _x29 _x27
  have h6 : p true 2 3 := Classical.byContradiction (fun t => c12 h h5 t)
  have h7 : ¬ p false 2 5 := fun t => c12720 h t _x2 _x37 _x7 _x29 _x27
  have h8 : p true 2 5 := Classical.byContradiction (fun t => c14 h h7 t)
  have h9 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h10 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 _x27)
  have h11 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h12 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h13 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h14 : ¬ p true 0 3 := fun t => c307 h t h2 _x32 h3 h8 h6
  have h15 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h14)
  have h16 : ¬ p false 3 5 := fun t => c12759 h t _x32 h0 _x1 _x21 _x19 h5 h7 _x2 _x37 h10 _x7 _x29 h13
  have h17 : p true 3 5 := Classical.byContradiction (fun t => c17 h h16 t)
  have h18 : ¬ p true 0 2 := fun t => c309 h t h2 _x32 h3 h17 h6
  have h19 : ¬ p true 4 6 := fun t => c747 h _x32 h11 h6 h17 h4 t
  have h20 : p false 1 4 := Classical.byContradiction (fun t => c12760 h t h17 _x32 h1 _x1 _x21 _x19 h6 h7 _x2 h9 h10 _x7 h12)
  have h21 : ¬ p false 2 6 := fun t => c224 h h15 _x2 t h10 h20 h12
  have h22 : p true 2 6 := Classical.byContradiction (fun t => c15 h h21 t)
  have h23 : ¬ p true 1 4 := fun t => c845 h _x32 t h4 h17 h6 h22
  have h24 : ¬ p true 0 5 := fun t => c299 h t h2 _x32 h22 h6 h17
  have h25 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h24)
  have h26 : p true 2 4 := Classical.byContradiction (fun t => c1040 h h18 h14 h24 _x27 h23 t _x37 h19)
  have h27 : ¬ p false 1 5 := fun t => c610 h h13 h25 t h12 h9 h10
  have h28 : ¬ p true 3 6 := fun t => c759 h _x32 h11 h26 h4 h17 t
  have h29 : ¬ p false 3 6 := fun t => c12712 h h20 _x21 _x19 t h27 h1 h5 h16 _x2 _x7 h12 h13
  exact c18 h h29 h28
theorem c12762 (_x5 : p false 0 5) (_x11 : p false 1 6) (_x4 : p false 0 4) (_x21 : ¬ p false 5 6) (_x19 : ¬ p false 4 5) (_x12 : ¬ p false 2 3) (_x2 : p false 0 2) (_x16 : p false 3 4) (_x20 : p false 4 6) (_x7 : ¬ p false 1 2) (_x8 : p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p false 3 5 := fun t => c606 h _x5 _x4 _x20 _x11 _x8 t
  have h1 : ¬ p false 1 5 := fun t => c610 h _x6 _x5 t _x8 _x16 _x20
  exact c12710 h _x11 _x21 _x19 h1 _x4 _x12 h0 _x2 _x16 _x7 _x8 _x6
theorem c12763 (_x1 : ¬ p false 0 1) (_x21 : ¬ p false 5 6) (_x19 : ¬ p false 4 5) (_x2 : p false 0 2) (_x37 : ¬ p true 3 4) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : ¬ p false 2 3 := fun t => c12753 h t _x2 _x37 _x7 _x29 _x27
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 _x27)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h5 : ¬ p true 0 4 := fun t => c12755 h t _x1 _x21 _x19 _x2 _x37 _x7 _x29 _x27
  have h6 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h5)
  have h7 : ¬ p true 1 6 := fun t => c12761 h t _x1 _x21 _x19 _x2 _x37 _x7 _x29 _x27
  have h8 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h7)
  have h9 : ¬ p false 2 6 := fun t => c218 h h6 _x2 t h8 h3 h1
  have h10 : ¬ p false 2 4 := fun t => c214 h h4 _x2 t h1 h3 h8
  have h11 : ¬ p false 0 5 := fun t => c12762 h t h8 h6 _x21 _x19 h0 _x2 h1 h2 _x7 h3 h4
  have h12 : p false 1 5 := Classical.byContradiction (fun t => c1514 h _x7 h0 h10 h9 h11 t _x19 _x21)
  have h13 : p false 3 5 := Classical.byContradiction (fun t => c1513 h _x7 h0 h10 h9 h11 t _x19 _x21)
  exact c598 h h4 h6 h1 h13 h12 h8
theorem c12764 (_x30 : p true 1 4) (_x23 : ¬ p true 0 2) (_x32 : p true 1 6) (_x22 : ¬ p true 0 1) (_x36 : p true 2 6) (_x40 : p true 4 5) (_x33 : p true 2 3) (_x35 : p true 2 5) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : ¬ p true 3 6 := fun t => c843 h _x32 _x30 _x40 _x35 _x33 t
  have h1 : ¬ p true 3 5 := fun t => c845 h _x32 _x30 _x40 t _x33 _x36
  exact c3595 h _x27 _x23 _x22 h0 _x32 _x37 _x30 _x29 h1 _x36 _x35
theorem c12765 (_x26 : p true 0 5) (_x30 : ¬ p true 1 4) (_x23 : ¬ p true 0 2) (_x32 : p true 1 6) (_x24 : ¬ p true 0 3) (_x22 : ¬ p true 0 1) (_x25 : p true 0 4) (_x42 : p true 5 6) (_x35 : p true 2 5) (_x37 : ¬ p true 3 4) (_x28 : p true 1 2) (_x27 : ¬ p true 0 6) : False := by
  have h0 : ¬ p true 4 6 := fun t => c487 h _x26 _x25 t _x32 _x28 _x35
  have h1 : ¬ p true 2 4 := fun t => c477 h _x26 _x25 t _x28 _x32 _x42
  exact c1055 h _x22 _x23 _x24 _x27 _x30 h1 _x37 h0
theorem c12766 (_x32 : p true 1 6) (_x25 : p true 0 4) (_x21 : ¬ p false 5 6) (_x19 : ¬ p false 4 5) (_x2 : p false 0 2) (_x37 : ¬ p true 3 4) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 _x27)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : p false 0 1 := Classical.byContradiction (fun t => c12763 h t _x21 _x19 _x2 _x37 _x7 _x29 _x27)
  have h5 : ¬ p false 2 6 := fun t => c160 h _x2 h4 h3 h1 h2 t
  have h6 : p true 2 6 := Classical.byContradiction (fun t => c15 h h5 t)
  have h7 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h8 : ¬ p false 2 3 := fun t => c12753 h t _x2 _x37 _x7 _x29 _x27
  have h9 : p true 2 3 := Classical.byContradiction (fun t => c12 h h8 t)
  have h10 : ¬ p true 0 3 := fun t => c681 h _x25 t h9 h6 h7 h0
  have h11 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h12 : ¬ p true 0 1 := fun t => c393 h _x25 t h11 h6 h7 h0
  have h13 : ¬ p false 2 5 := fun t => c12720 h t _x2 _x37 _x7 _x29 _x27
  have h14 : p true 2 5 := Classical.byContradiction (fun t => c14 h h13 t)
  have h15 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h16 : ¬ p true 0 2 := fun t => c441 h _x25 t h11 _x32 h7 h0
  have h17 : ¬ p true 1 4 := fun t => c12764 h t h16 _x32 h12 h6 h0 h9 h14 _x37 _x29 _x27
  have h18 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h17)
  have h19 : ¬ p true 0 5 := fun t => c12765 h t h17 h16 _x32 h10 h12 _x25 h7 h14 _x37 h11 _x27
  have h20 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h19)
  have h21 : ¬ p false 1 5 := fun t => c610 h h15 h20 t h3 h1 h2
  have h22 : ¬ p false 3 5 := fun t => c614 h h15 h20 t h3 h18 h2
  have h23 : p true 1 5 := Classical.byContradiction (fun t => c10 h h21 t)
  have h24 : p true 3 5 := Classical.byContradiction (fun t => c17 h h22 t)
  have h25 : p false 2 4 := Classical.byContradiction (fun t => c1512 h _x7 h8 t h5 h21 h22 _x19 _x21)
  have h26 : ¬ p true 4 6 := fun t => c747 h _x32 h11 h9 h24 h0 t
  have h27 : p true 2 4 := Classical.byContradiction (fun t => c3546 h h19 h16 h12 h26 h17 _x37 _x32 h24 t h14 h11)
  have h28 : ¬ p false 3 6 := fun t => c164 h _x2 h4 h3 t h2 h25
  have h29 : ¬ p true 3 6 := fun t => c859 h _x32 h23 h0 h27 h9 t
  exact c18 h h28 h29
theorem c12767 (_x17 : p false 3 5) (_x13 : ¬ p false 2 4) (_x11 : p false 1 6) (_x15 : ¬ p false 2 6) (_x1 : p false 0 1) (_x21 : ¬ p false 5 6) (_x19 : ¬ p false 4 5) (_x12 : ¬ p false 2 3) (_x16 : p false 3 4) (_x20 : p false 4 6) (_x7 : ¬ p false 1 2) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p false 1 5 := fun t => c526 h _x6 _x1 t _x17 _x16 _x20
  have h1 : ¬ p false 0 5 := fun t => c542 h t _x1 _x11 _x20 _x16 _x17
  exact c1514 h _x7 _x12 _x13 _x15 h1 h0 _x19 _x21
theorem c12768 (_x11 : p false 1 6) (_x1 : p false 0 1) (_x21 : ¬ p false 5 6) (_x19 : ¬ p false 4 5) (_x12 : ¬ p false 2 3) (_x2 : p false 0 2) (_x16 : p false 3 4) (_x20 : p false 4 6) (_x7 : ¬ p false 1 2) (_x8 : p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p false 2 6 := fun t => c160 h _x2 _x1 _x8 _x16 _x20 t
  have h1 : ¬ p false 2 4 := fun t => c214 h _x6 _x2 t _x16 _x8 _x11
  have h2 : ¬ p false 3 5 := fun t => c12767 h t h1 _x11 h0 _x1 _x21 _x19 _x12 _x16 _x20 _x7 _x6
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c1512 h _x7 _x12 h1 h0 t h2 _x19 _x21)
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c1513 h _x7 _x12 h1 h0 t h2 _x19 _x21)
  exact c610 h _x6 h4 h3 _x8 _x16 _x20
theorem c12769 (_x30 : p true 1 4) (_x26 : ¬ p true 0 5) (_x22 : ¬ p true 0 1) (_x25 : ¬ p true 0 4) (_x32 : p true 1 6) (_x36 : p true 2 6) (_x40 : p true 4 5) (_x33 : p true 2 3) (_x35 : p true 2 5) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : ¬ p true 3 6 := fun t => c843 h _x32 _x30 _x40 _x35 _x33 t
  have h1 : ¬ p true 3 5 := fun t => c845 h _x32 _x30 _x40 t _x33 _x36
  exact c993 h _x22 _x25 _x26 _x27 _x29 _x37 h1 h0
theorem c12770 (_x21 : ¬ p false 5 6) (_x19 : ¬ p false 4 5) (_x2 : p false 0 2) (_x37 : ¬ p true 3 4) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h1 : ¬ p false 2 3 := fun t => c12753 h t _x2 _x37 _x7 _x29 _x27
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c12 h h1 t)
  have h3 : ¬ p false 2 5 := fun t => c12720 h t _x2 _x37 _x7 _x29 _x27
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c14 h h3 t)
  have h5 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 _x27)
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h9 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h10 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h11 : p false 0 1 := Classical.byContradiction (fun t => c12763 h t _x21 _x19 _x2 _x37 _x7 _x29 _x27)
  have h12 : ¬ p false 2 6 := fun t => c160 h _x2 h11 h8 h5 h6 t
  have h13 : p true 2 6 := Classical.byContradiction (fun t => c15 h h12 t)
  have h14 : ¬ p false 1 6 := fun t => c12768 h t h11 _x21 _x19 h1 _x2 h5 h6 _x7 h8 h9
  have h15 : p true 1 6 := Classical.byContradiction (fun t => c11 h h14 t)
  have h16 : ¬ p true 0 4 := fun t => c12766 h h15 t _x21 _x19 _x2 _x37 _x7 _x29 _x27
  have h17 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h16)
  have h18 : ¬ p false 0 3 := fun t => c4881 h h17 t h11 _x2
  have h19 : p true 0 3 := Classical.byContradiction (fun t => c3 h h18 t)
  have h20 : ¬ p true 0 1 := fun t => c307 h h19 t h15 h10 h4 h2
  have h21 : ¬ p true 0 5 := fun t => c357 h t h19 h2 h7 h15 h10
  have h22 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h21)
  have h23 : ¬ p false 1 5 := fun t => c610 h h9 h22 t h8 h5 h6
  have h24 : ¬ p true 1 4 := fun t => c12769 h t h21 h20 h16 h15 h13 h0 h2 h4 _x37 _x29 _x27
  have h25 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h24)
  have h26 : ¬ p false 3 5 := fun t => c614 h h9 h22 t h8 h25 h6
  have h27 : p true 3 5 := Classical.byContradiction (fun t => c17 h h26 t)
  have h28 : ¬ p false 3 6 := fun t => c12712 h h25 _x21 _x19 t h23 h17 h1 h26 _x2 _x7 h8 h9
  have h29 : ¬ p true 0 2 := fun t => c321 h h19 t h7 h15 h10 h27
  have h30 : ¬ p true 4 6 := fun t => c747 h h15 h7 h2 h27 h0 t
  have h31 : p true 2 4 := Classical.byContradiction (fun t => c3546 h h21 h29 h20 h30 h24 _x37 h15 h27 t h4 h7)
  have h32 : ¬ p true 3 6 := fun t => c759 h h15 h7 h31 h0 h27 t
  exact c18 h h28 h32
theorem c12771 (_x32 : p true 1 6) (_x1 : ¬ p false 0 1) (_x25 : p true 0 4) (_x19 : ¬ p false 4 5) (_x2 : p false 0 2) (_x37 : ¬ p true 3 4) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h2 : p false 5 6 := Classical.byContradiction (fun t => c12770 h t _x19 _x2 _x37 _x7 _x29 _x27)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : ¬ p false 2 3 := fun t => c12753 h t _x2 _x37 _x7 _x29 _x27
  have h5 : p true 2 3 := Classical.byContradiction (fun t => c12 h h4 t)
  have h6 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h8 : ¬ p true 3 5 := fun t => c25 h _x25 h7 h3 h5 t h6
  have h9 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h8)
  have h10 : ¬ p false 2 4 := fun t => c634 h h1 _x2 t h0 h9 h2
  have h11 : p true 2 4 := Classical.byContradiction (fun t => c13 h h10 t)
  have h12 : ¬ p false 2 5 := fun t => c12720 h t _x2 _x37 _x7 _x29 _x27
  have h13 : p true 2 5 := Classical.byContradiction (fun t => c14 h h12 t)
  have h14 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 _x27)
  have h15 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h16 : ¬ p true 2 6 := fun t => c421 h _x25 h7 _x32 t h13 h6
  have h17 : ¬ p true 5 6 := fun t => c427 h _x25 h7 _x32 t h13 h11
  have h18 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h16)
  have h19 : ¬ p false 0 4 := fun t => c666 h t _x2 h18 h2 h9 h0
  have h20 : ¬ p false 0 5 := fun t => c662 h t _x2 h18 h14 h0 h9
  have h21 : p false 0 3 := Classical.byContradiction (fun t => c936 h _x1 t h19 h20 _x7 h4 h10 h12)
  have h22 : p true 0 5 := Classical.byContradiction (fun t => c5 h h20 t)
  have h23 : ¬ p false 1 5 := fun t => c344 h h21 _x2 h18 h2 t h15
  have h24 : ¬ p false 1 4 := fun t => c224 h h21 _x2 h18 h14 t h15
  have h25 : ¬ p true 4 6 := fun t => c487 h h22 _x25 t _x32 h3 h13
  have h26 : p true 1 5 := Classical.byContradiction (fun t => c10 h h23 t)
  have h27 : p true 1 4 := Classical.byContradiction (fun t => c9 h h24 t)
  have h28 : p true 0 3 := Classical.byContradiction (fun t => c1748 h t _x29 _x37 h8 _x27 h16 h25 h17)
  exact c121 h _x25 h28 h5 h13 h26 h27
theorem c12772 (_x15 : p false 2 6) (_x24 : ¬ p true 0 3) (_x32 : ¬ p true 1 6) (_x34 : p true 2 4) (_x1 : ¬ p false 0 1) (_x25 : p true 0 4) (_x40 : p true 4 5) (_x2 : p false 0 2) (_x37 : ¬ p true 3 4) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h1 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : ¬ p false 2 3 := fun t => c12753 h t _x2 _x37 _x7 _x29 _x27
  have h4 : p true 2 3 := Classical.byContradiction (fun t => c12 h h3 t)
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h6 : ¬ p true 3 5 := fun t => c25 h _x25 h5 h2 h4 t _x40
  have h7 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h6)
  have h8 : ¬ p false 2 5 := fun t => c12720 h t _x2 _x37 _x7 _x29 _x27
  have h9 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h10 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 _x27)
  have h11 : ¬ p false 0 5 := fun t => c662 h t _x2 _x15 h10 h9 h7
  have h12 : ¬ p false 1 5 := fun t => c340 h h0 _x2 _x15 h1 t h7
  have h13 : p true 0 5 := Classical.byContradiction (fun t => c5 h h11 t)
  have h14 : p true 1 5 := Classical.byContradiction (fun t => c10 h h12 t)
  have h15 : ¬ p true 4 6 := fun t => c12105 h h8 h11 h3 h7 h14 _x1 t _x7 _x29 _x27
  have h16 : ¬ p true 5 6 := fun t => c12729 h t h15 _x24 h6 _x34 h13 _x40 h5 _x25 _x37 h2 _x29 _x27
  exact c1749 h _x24 _x29 _x37 h6 _x27 _x32 h15 h16
theorem c12773 (_x30 : p true 1 4) (_x32 : ¬ p true 1 6) (_x34 : p true 2 4) (_x1 : ¬ p false 0 1) (_x25 : p true 0 4) (_x40 : p true 4 5) (_x2 : p false 0 2) (_x37 : ¬ p true 3 4) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : ¬ p false 2 3 := fun t => c12753 h t _x2 _x37 _x7 _x29 _x27
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c12 h h1 t)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h4 : ¬ p true 3 5 := fun t => c25 h _x25 h3 h0 h2 t _x40
  have h5 : ¬ p false 2 5 := fun t => c12720 h t _x2 _x37 _x7 _x29 _x27
  have h6 : p true 2 5 := Classical.byContradiction (fun t => c14 h h5 t)
  have h7 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h8 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 _x27)
  have h9 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h10 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h11 : ¬ p true 0 3 := fun t => c55 h t h3 _x30 _x40 h6 h2
  have h12 : ¬ p false 2 6 := fun t => c12772 h t h11 _x32 _x34 _x1 _x25 _x40 _x2 _x37 _x7 _x29 _x27
  have h13 : p true 2 6 := Classical.byContradiction (fun t => c15 h h12 t)
  have h14 : ¬ p true 5 6 := fun t => c393 h _x25 h3 h0 h13 t _x40
  have h15 : p true 4 6 := Classical.byContradiction (fun t => c1749 h h11 _x29 _x37 h4 _x27 _x32 t h14)
  have h16 : ¬ p true 0 5 := fun t => c12310 h t _x30 _x25 _x37 h13 h3 h15 h0 _x29
  have h17 : ¬ p true 1 5 := fun t => c409 h _x25 h3 t h6 h13 h15
  have h18 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h16)
  have h19 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h17)
  exact c610 h h10 h18 h19 h9 h7 h8
theorem c12774 (_x1 : ¬ p false 0 1) (_x25 : p true 0 4) (_x19 : ¬ p false 4 5) (_x2 : p false 0 2) (_x37 : ¬ p true 3 4) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c12770 h t _x19 _x2 _x37 _x7 _x29 _x27)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h2 : ¬ p false 2 3 := fun t => c12753 h t _x2 _x37 _x7 _x29 _x27
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c12 h h2 t)
  have h4 : ¬ p false 2 5 := fun t => c12720 h t _x2 _x37 _x7 _x29 _x27
  have h5 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 _x27)
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h9 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h10 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h11 : ¬ p true 3 5 := fun t => c25 h _x25 h10 h7 h3 t h1
  have h12 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h11)
  have h13 : ¬ p false 2 4 := fun t => c634 h h9 _x2 t h5 h12 h0
  have h14 : p true 2 4 := Classical.byContradiction (fun t => c13 h h13 t)
  have h15 : ¬ p true 1 6 := fun t => c12771 h t _x1 _x25 _x19 _x2 _x37 _x7 _x29 _x27
  have h16 : ¬ p true 1 4 := fun t => c12773 h t h15 h14 _x1 _x25 h1 _x2 _x37 _x7 _x29 _x27
  have h17 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h16)
  have h18 : ¬ p false 0 4 := fun t => c586 h h9 t h17 h8 h12 h0
  have h19 : ¬ p false 0 5 := fun t => c614 h h9 t h12 h8 h17 h6
  have h20 : p false 0 3 := Classical.byContradiction (fun t => c936 h _x1 t h18 h19 _x7 h2 h13 h4)
  have h21 : p true 0 5 := Classical.byContradiction (fun t => c5 h h19 t)
  have h22 : ¬ p false 2 6 := fun t => c224 h h20 _x2 t h6 h17 h8
  have h23 : ¬ p false 1 5 := fun t => c570 h h9 h20 h12 t h17 h6
  have h24 : p true 2 6 := Classical.byContradiction (fun t => c15 h h22 t)
  have h25 : p true 1 5 := Classical.byContradiction (fun t => c10 h h23 t)
  have h26 : ¬ p true 5 6 := fun t => c393 h _x25 h10 h7 h24 t h1
  have h27 : ¬ p true 4 6 := fun t => c391 h h21 h10 h7 h24 t h1
  have h28 : ¬ p true 0 3 := fun t => c117 h _x25 t h3 h7 h25 h1
  exact c1749 h h28 _x29 _x37 h11 _x27 h15 h27 h26
theorem c12775 (_x42 : p true 5 6) (_x30 : ¬ p true 1 4) (_x22 : ¬ p true 0 1) (_x32 : p true 1 6) (_x26 : p true 0 5) (_x25 : p true 0 4) (_x40 : p true 4 5) (_x33 : p true 2 3) (_x35 : p true 2 5) (_x37 : ¬ p true 3 4) (_x28 : p true 1 2) (_x27 : ¬ p true 0 6) : False := by
  have h0 : ¬ p true 0 2 := fun t => c441 h _x25 t _x28 _x32 _x42 _x40
  have h1 : ¬ p true 0 3 := fun t => c357 h _x26 t _x33 _x28 _x32 _x42
  exact c12765 h _x26 _x30 h0 _x32 h1 _x22 _x25 _x42 _x35 _x37 _x28 _x27
theorem c12776 (_x31 : p true 1 5) (_x41 : ¬ p true 4 6) (_x30 : ¬ p true 1 4) (_x22 : ¬ p true 0 1) (_x32 : p true 1 6) (_x26 : p true 0 5) (_x36 : p true 2 6) (_x25 : p true 0 4) (_x40 : p true 4 5) (_x33 : p true 2 3) (_x37 : ¬ p true 3 4) (_x28 : p true 1 2) (_x27 : ¬ p true 0 6) : False := by
  have h0 : ¬ p true 0 3 := fun t => c117 h _x25 t _x33 _x28 _x31 _x40
  have h1 : ¬ p true 0 2 := fun t => c461 h _x25 t _x36 _x32 _x31 _x40
  have h2 : ¬ p true 2 4 := fun t => c481 h _x26 _x25 t _x36 _x32 _x31
  exact c1055 h _x22 h1 h0 _x27 _x30 h2 _x37 _x41
theorem c12777 (_x32 : p true 1 6) (_x25 : p true 0 4) (_x19 : ¬ p false 4 5) (_x2 : p false 0 2) (_x37 : ¬ p true 3 4) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 _x27)
  have h2 : p false 5 6 := Classical.byContradiction (fun t => c12770 h t _x19 _x2 _x37 _x7 _x29 _x27)
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h4 : p false 0 1 := Classical.byContradiction (fun t => c12774 h t _x25 _x19 _x2 _x37 _x7 _x29 _x27)
  have h5 : ¬ p false 0 5 := fun t => c504 h t h4 h0 h3 h1 h2
  have h6 : p true 0 5 := Classical.byContradiction (fun t => c5 h h5 t)
  have h7 : ¬ p false 2 6 := fun t => c160 h _x2 h4 h0 h3 h1 t
  have h8 : p true 2 6 := Classical.byContradiction (fun t => c15 h h7 t)
  have h9 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h10 : ¬ p false 2 3 := fun t => c12753 h t _x2 _x37 _x7 _x29 _x27
  have h11 : p true 2 3 := Classical.byContradiction (fun t => c12 h h10 t)
  have h12 : ¬ p false 2 5 := fun t => c12720 h t _x2 _x37 _x7 _x29 _x27
  have h13 : p true 2 5 := Classical.byContradiction (fun t => c14 h h12 t)
  have h14 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h15 : ¬ p true 0 1 := fun t => c421 h _x25 t _x32 h8 h13 h9
  have h16 : ¬ p true 1 4 := fun t => c473 h h6 _x25 t _x32 h8 h13
  have h17 : ¬ p true 4 6 := fun t => c487 h h6 _x25 t _x32 h14 h13
  have h18 : ¬ p true 5 6 := fun t => c12775 h t h16 h15 _x32 h6 _x25 h9 h11 h13 _x37 h14 _x27
  have h19 : ¬ p true 1 5 := fun t => c12776 h t h17 h16 h15 _x32 h6 h8 _x25 h9 h11 _x37 h14 _x27
  have h20 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h19)
  have h21 : p true 3 6 := Classical.byContradiction (fun t => c1393 h h15 _x29 h16 h19 _x27 t h17 h18)
  have h22 : ¬ p false 0 3 := fun t => c536 h t h4 h20 h2 h1 h3
  have h23 : ¬ p true 0 3 := fun t => c367 h h6 t h21 _x32 h14 h13
  exact c3 h h22 h23
theorem c12778 (_x30 : p true 1 4) (_x32 : ¬ p true 1 6) (_x36 : p true 2 6) (_x1 : p false 0 1) (_x25 : p true 0 4) (_x21 : p false 5 6) (_x40 : p true 4 5) (_x33 : p true 2 3) (_x37 : ¬ p true 3 4) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 _x27)
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h3 : ¬ p false 0 5 := fun t => c504 h t _x1 h0 h2 h1 _x21
  have h4 : p true 0 5 := Classical.byContradiction (fun t => c5 h h3 t)
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h6 : ¬ p true 0 3 := fun t => c115 h h4 t _x33 h5 _x30 _x40
  have h7 : ¬ p true 3 5 := fun t => c131 h h4 _x25 _x30 h5 _x33 t
  have h8 : ¬ p true 5 6 := fun t => c469 h h4 _x25 _x30 h5 _x36 t
  have h9 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h6)
  have h10 : p true 4 6 := Classical.byContradiction (fun t => c1749 h h6 _x29 _x37 h7 _x27 _x32 t h8)
  have h11 : ¬ p false 1 5 := fun t => c536 h h9 _x1 t _x21 h1 h2
  have h12 : ¬ p true 1 5 := fun t => c489 h h4 _x25 h10 _x36 h5 t
  exact c10 h h11 h12
theorem c12779 (_x25 : p true 0 4) (_x19 : ¬ p false 4 5) (_x2 : p false 0 2) (_x37 : ¬ p true 3 4) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c12770 h t _x19 _x2 _x37 _x7 _x29 _x27)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h2 : ¬ p false 2 3 := fun t => c12753 h t _x2 _x37 _x7 _x29 _x27
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c12 h h2 t)
  have h4 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 _x27)
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h9 : p false 0 1 := Classical.byContradiction (fun t => c12774 h t _x25 _x19 _x2 _x37 _x7 _x29 _x27)
  have h10 : ¬ p false 2 6 := fun t => c160 h _x2 h9 h7 h4 h5 t
  have h11 : ¬ p false 0 5 := fun t => c504 h t h9 h7 h4 h5 h0
  have h12 : p true 2 6 := Classical.byContradiction (fun t => c15 h h10 t)
  have h13 : p true 0 5 := Classical.byContradiction (fun t => c5 h h11 t)
  have h14 : ¬ p true 1 6 := fun t => c12777 h t _x25 _x19 _x2 _x37 _x7 _x29 _x27
  have h15 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h14)
  have h16 : ¬ p false 2 4 := fun t => c214 h h8 _x2 t h4 h7 h15
  have h17 : p true 2 4 := Classical.byContradiction (fun t => c13 h h16 t)
  have h18 : ¬ p true 1 4 := fun t => c12778 h t h14 h12 h9 _x25 h0 h1 h3 _x37 _x7 _x29 _x27
  have h19 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h18)
  have h20 : ¬ p false 3 5 := fun t => c514 h h8 h9 h19 h4 t h0
  have h21 : p true 3 5 := Classical.byContradiction (fun t => c17 h h20 t)
  have h22 : p false 1 5 := Classical.byContradiction (fun t => c1516 h _x7 h2 h16 h10 h11 t h20 _x19)
  have h23 : ¬ p true 0 1 := fun t => c25 h _x25 t h6 h3 h21 h1
  have h24 : ¬ p true 4 6 := fun t => c727 h h13 _x25 t h12 h3 h21
  have h25 : ¬ p true 3 6 := fun t => c713 h h13 _x25 h17 h12 t h21
  have h26 : ¬ p false 0 3 := fun t => c536 h t h9 h22 h0 h5 h4
  have h27 : p true 0 3 := Classical.byContradiction (fun t => c3 h h26 t)
  have h28 : ¬ p true 5 6 := fun t => c697 h _x25 h27 h21 t h12 h17
  have h29 : ¬ p true 1 5 := fun t => c117 h _x25 h27 h3 h6 t h1
  exact c1393 h h23 _x29 h18 h29 _x27 h25 h24 h28
theorem c12780 (_x15 : p false 2 6) (_x30 : p true 1 4) (_x32 : p true 1 6) (_x1 : ¬ p false 0 1) (_x25 : ¬ p true 0 4) (_x21 : p false 5 6) (_x19 : ¬ p false 4 5) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x2 : p false 0 2) (_x16 : p false 3 4) (_x7 : ¬ p false 1 2) (_x8 : p false 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h3 : ¬ p true 3 6 := fun t => c843 h _x32 _x30 h2 h0 h1 t
  have h4 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h3)
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h6 : ¬ p true 0 3 := fun t => c55 h t h5 _x30 h2 h0 h1
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h8 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h9 : ¬ p false 1 5 := fun t => c594 h h7 h8 _x16 _x8 t _x21
  have h10 : ¬ p false 3 5 := fun t => c666 h h8 _x2 _x15 _x21 t _x16
  have h11 : ¬ p false 1 6 := fun t => c218 h h8 _x2 _x15 t _x8 _x16
  have h12 : p true 3 5 := Classical.byContradiction (fun t => c17 h h10 t)
  have h13 : ¬ p true 4 6 := fun t => c12708 h t _x1 h2 h9 h8 _x12 h10 _x7 _x8 _x27
  have h14 : p false 0 5 := Classical.byContradiction (fun t => c6479 h _x7 h11 t _x14 _x1 h8 _x15 h4 _x19 _x2 h10)
  have h15 : ¬ p true 2 6 := fun t => c845 h _x32 _x30 h2 h12 h1 t
  have h16 : ¬ p true 0 2 := fun t => c57 h t h5 _x30 h2 h12 h1
  have h17 : ¬ p false 2 4 := fun t => c636 h h14 _x2 t _x16 h4 _x21
  have h18 : p true 2 4 := Classical.byContradiction (fun t => c13 h h17 t)
  have h19 : ¬ p true 5 6 := fun t => c827 h _x32 _x30 h18 h1 h12 t
  have h20 : ¬ p true 0 5 := fun t => c47 h t h5 _x30 h18 h1 h12
  exact c1137 h h16 h6 _x25 h20 h15 h3 h13 h19
theorem c12781 (_x30 : p true 1 4) (_x32 : p true 1 6) (_x1 : ¬ p false 0 1) (_x25 : ¬ p true 0 4) (_x21 : p false 5 6) (_x19 : ¬ p false 4 5) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x2 : p false 0 2) (_x16 : p false 3 4) (_x20 : p false 4 6) (_x7 : ¬ p false 1 2) (_x8 : p false 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h6 : ¬ p true 3 6 := fun t => c843 h _x32 _x30 h2 h4 h3 t
  have h7 : ¬ p true 0 3 := fun t => c55 h t h0 _x30 h2 h4 h3
  have h8 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h6)
  have h9 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h7)
  have h10 : ¬ p false 2 6 := fun t => c12780 h t _x30 _x32 _x1 _x25 _x21 _x19 _x12 _x14 _x2 _x16 _x7 _x8 _x27
  have h11 : p true 2 6 := Classical.byContradiction (fun t => c15 h h10 t)
  have h12 : ¬ p true 3 5 := fun t => c845 h _x32 _x30 h2 t h3 h11
  have h13 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h12)
  have h14 : ¬ p false 2 4 := fun t => c634 h h5 _x2 t _x16 h13 _x21
  have h15 : p true 2 4 := Classical.byContradiction (fun t => c13 h h14 t)
  have h16 : ¬ p false 0 5 := fun t => c11950 h _x12 _x20 h10 h8 h1 _x1 _x14 h9 h13 h14 h5 t
  have h17 : ¬ p true 0 5 := fun t => c419 h t h0 _x32 h11 h15 h2
  exact c5 h h16 h17
theorem c12782 (_x15 : p false 2 6) (_x17 : ¬ p false 3 5) (_x9 : p false 1 4) (_x1 : ¬ p false 0 1) (_x10 : ¬ p false 1 5) (_x4 : p false 0 4) (_x12 : ¬ p false 2 3) (_x2 : p false 0 2) (_x16 : p false 3 4) (_x20 : p false 4 6) (_x7 : ¬ p false 1 2) (_x8 : p false 1 3) : False := by
  have h0 : ¬ p false 1 6 := fun t => c218 h _x4 _x2 _x15 t _x8 _x16
  have h1 : ¬ p false 0 3 := fun t => c224 h t _x2 _x15 _x20 _x9 _x8
  have h2 : ¬ p false 3 6 := fun t => c222 h _x4 _x2 _x15 t _x8 _x9
  exact c1224 h _x1 _x7 _x10 h0 h1 _x12 _x17 h2
end A5.SevenCert
