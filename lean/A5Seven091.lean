import A5Seven090
namespace A5.SevenCert
variable {p : Coloring} (h : Bad p)
include h
theorem c19704 (_x21 : ¬ p false 5 6) (_x17 : p false 3 5) (_x12 : p false 2 3) (_x11 : ¬ p false 1 6) (_x19 : p false 4 5) (_x5 : ¬ p false 0 5) (_x1 : ¬ p false 0 1) (_x14 : p false 2 5) (_x8 : p false 1 3) (_x13 : p false 2 4) (_x9 : p false 1 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 4 6 := fun t => c19702 h t _x17 _x12 _x11 _x5 _x1 _x14 _x8 _x13 _x9
  have h2 : ¬ p false 0 4 := fun t => c17144 h t _x8 _x1
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c19703 h t _x21 _x17 _x12 _x11 _x19 _x5 _x1 _x14 _x8 _x13 _x9)
  have h4 : ¬ p false 3 6 := fun t => c832 h h0 _x9 _x13 h3 t _x17
  have h5 : p false 0 3 := Classical.byContradiction (fun t => c1118 h _x1 t h2 _x5 _x11 h4 h1 _x21)
  have h6 : p false 0 2 := Classical.byContradiction (fun t => c1123 h _x1 t h2 _x5 _x11 h4 h1 _x21)
  exact c92 h h5 h6 _x13 _x9 h0 _x17
theorem c19705 (_x11 : ¬ p false 1 6) (_x19 : p false 4 5) (_x5 : ¬ p false 0 5) (_x1 : ¬ p false 0 1) (_x23 : p true 0 2) (_x14 : p false 2 5) (_x8 : p false 1 3) (_x13 : p false 2 4) (_x36 : p true 2 6) (_x9 : p false 1 4) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h2 : ¬ p false 0 4 := fun t => c17144 h t _x8 _x1
  have h3 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h5 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h6 : ¬ p true 2 3 := fun t => c179 h h3 h4 h5 _x36 t _x37
  have h7 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h6)
  have h8 : ¬ p true 3 5 := fun t => c19701 h t h5 h1 h3 h4 _x23 _x14 _x8 _x36 _x9 _x37
  have h9 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h8)
  have h10 : ¬ p false 4 6 := fun t => c19702 h t h9 h7 _x11 _x5 _x1 _x14 _x8 _x13 _x9
  have h11 : p false 5 6 := Classical.byContradiction (fun t => c19704 h t h9 h7 _x11 _x19 _x5 _x1 _x14 _x8 _x13 _x9)
  have h12 : ¬ p false 3 6 := fun t => c18988 h t h11 _x19 _x13 _x8
  have h13 : ¬ p false 2 6 := fun t => c816 h _x9 _x8 h9 h11 t _x13
  have h14 : p false 0 3 := Classical.byContradiction (fun t => c1121 h _x1 t h2 _x5 _x11 h13 h12 h10)
  have h15 : p false 0 2 := Classical.byContradiction (fun t => c1126 h _x1 t h2 _x5 _x11 h13 h12 h10)
  exact c92 h h14 h15 _x13 _x9 h0 h9
theorem c19706 (_x38 : ¬ p true 3 5) (_x11 : p false 1 6) (_x35 : ¬ p true 2 5) (_x40 : ¬ p true 4 5) (_x5 : ¬ p false 0 5) (_x28 : ¬ p true 1 2) (_x1 : ¬ p false 0 1) (_x23 : p true 0 2) (_x14 : p false 2 5) (_x29 : ¬ p true 1 3) (_x13 : p false 2 4) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h2 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : ¬ p false 0 4 := fun t => c17144 h t h3 _x1
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h6 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h7 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h8 : ¬ p false 4 6 := fun t => c810 h _x11 h3 h7 _x14 _x13 t
  have h9 : ¬ p false 2 6 := fun t => c814 h _x11 h3 h7 h1 _x13 t
  have h10 : p true 4 6 := Classical.byContradiction (fun t => c20 h h8 t)
  have h11 : ¬ p true 2 3 := fun t => c16735 h t _x38 _x40 _x30 _x35 _x28 _x37 _x23 h2 h10 _x29 h5
  have h12 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h11)
  have h13 : ¬ p false 5 6 := fun t => c790 h _x11 h3 h12 _x13 h1 t
  have h14 : p false 0 2 := Classical.byContradiction (fun t => c17266 h _x13 h13 t h7 h1 h8 h9 h3 _x1)
  have h15 : p false 0 3 := Classical.byContradiction (fun t => c17253 h _x5 _x13 h13 t h7 h1 h8 h9 h4 _x1)
  exact c92 h h15 h14 _x13 h6 h0 h7
theorem c19707 (_x1 : ¬ p false 0 1) (_x23 : p true 0 2) (_x14 : p false 2 5) (_x36 : p true 2 6) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 3 := fun t => c19690 h t _x36 _x30 _x39 _x37
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h0)
  have h2 : ¬ p true 2 4 := fun t => c19645 h t _x36 _x30 _x39 _x37
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h2)
  have h4 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h6 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h7 : ¬ p false 0 4 := fun t => c17144 h t h1 _x1
  have h8 : ¬ p true 1 2 := fun t => c151 h h6 h5 t _x36 _x39 _x37
  have h9 : ¬ p false 0 5 := fun t => c19700 h t _x1 _x23 _x14 _x36 _x30 _x39 _x37
  have h10 : p true 0 5 := Classical.byContradiction (fun t => c5 h h9 t)
  have h11 : ¬ p true 4 5 := fun t => c659 h h10 _x23 _x36 _x39 _x37 t
  have h12 : ¬ p true 2 5 := fun t => c721 h h10 h6 _x37 _x39 _x36 t
  have h13 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h11)
  have h14 : p false 1 6 := Classical.byContradiction (fun t => c19705 h t h13 h9 _x1 _x23 _x14 h1 h3 _x36 h4 _x37)
  have h15 : p true 3 5 := Classical.byContradiction (fun t => c19706 h t h14 h12 h11 h9 h8 _x1 _x23 _x14 h0 h3 _x30 _x37)
  have h16 : ¬ p true 5 6 := fun t => c667 h h6 _x23 _x36 t h15 _x37
  have h17 : ¬ p true 4 6 := fun t => c663 h h10 _x23 _x36 t _x37 h15
  have h18 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h16)
  have h19 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h17)
  have h20 : ¬ p false 3 4 := fun t => c802 h h14 h1 t h3 _x14 h18
  have h21 : ¬ p false 2 3 := fun t => c790 h h14 h1 t h3 h13 h18
  have h22 : ¬ p false 3 5 := fun t => c810 h h14 h1 t _x14 h3 h19
  exact c13323 h h21 h9 h7 h20 h18 h4 _x1 _x14 h3 h22
theorem c19708 (_x21 : p false 5 6) (_x12 : ¬ p false 2 3) (_x2 : ¬ p false 0 2) (_x5 : ¬ p false 0 5) (_x17 : ¬ p false 3 5) (_x11 : p false 1 6) (_x1 : p false 0 1) (_x14 : p false 2 5) (_x8 : p false 1 3) (_x13 : p false 2 4) (_x9 : p false 1 4) : False := by
  have h0 : ¬ p false 0 4 := fun t => c426 h t _x1 _x11 _x21 _x14 _x13
  have h1 : ¬ p false 3 4 := fun t => c802 h _x11 _x8 t _x13 _x14 _x21
  exact c14703 h _x14 _x2 h0 h1 _x12 _x5 _x1 _x17 _x21 _x13 _x9 _x8
theorem c19709 (_x22 : p true 0 1) (_x24 : p true 0 3) (_x25 : ¬ p true 0 4) (_x42 : p true 5 6) (_x33 : p true 2 3) (_x41 : ¬ p true 4 6) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x38 : p true 3 5) (_x23 : p true 0 2) (_x29 : ¬ p true 1 3) (_x36 : p true 2 6) (_x39 : p true 3 6) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : ¬ p true 1 2 := fun t => c273 h _x24 _x22 t _x36 _x42 _x38
  have h2 : ¬ p true 1 6 := fun t => c309 h _x23 _x22 t _x42 _x38 _x33
  exact c16795 h _x41 _x40 h2 _x42 h1 h0 _x39 _x23 _x26 _x29 _x25
theorem c19710 (_x20 : p false 4 6) (_x38 : p true 3 5) (_x11 : p false 1 6) (_x1 : p false 0 1) (_x23 : p true 0 2) (_x14 : p false 2 5) (_x29 : ¬ p true 1 3) (_x34 : ¬ p true 2 4) (_x36 : p true 2 6) (_x9 : p false 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 1 5 := fun t => c19482 h t
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h4 : ¬ p false 3 5 := fun t => c810 h _x11 h2 t _x14 h3 _x20
  have h5 : ¬ p false 0 5 := fun t => c422 h t _x1 _x11 _x20 h3 _x14
  have h6 : p true 0 5 := Classical.byContradiction (fun t => c5 h h5 t)
  have h7 : ¬ p true 4 5 := fun t => c659 h h6 _x23 _x36 _x39 _x37 t
  have h8 : ¬ p true 4 6 := fun t => c663 h h6 _x23 _x36 t _x37 _x38
  have h9 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h7)
  have h10 : ¬ p false 0 2 := fun t => c424 h t _x1 _x11 _x20 h9 _x14
  have h11 : ¬ p false 2 3 := fun t => c794 h _x11 h2 t _x14 h9 _x20
  have h12 : p true 2 3 := Classical.byContradiction (fun t => c12 h h11 t)
  have h13 : ¬ p false 5 6 := fun t => c19708 h t h11 h10 h5 h4 _x11 _x1 _x14 h2 h3 _x9
  have h14 : p true 5 6 := Classical.byContradiction (fun t => c21 h h13 t)
  have h15 : ¬ p true 0 4 := fun t => c717 h h6 t _x37 h12 _x36 h14
  have h16 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h15)
  have h17 : ¬ p false 0 3 := fun t => c112 h h16 t h2 h0 _x14 h3
  have h18 : p true 0 3 := Classical.byContradiction (fun t => c3 h h17 t)
  have h19 : ¬ p true 0 1 := fun t => c19709 h t h18 h15 h14 h12 h8 h7 h6 _x38 _x23 _x29 _x36 _x39
  have h20 : p true 1 2 := Classical.byContradiction (fun t => c1309 h h19 t _x29 h1 h15 _x34 h7 h8)
  have h21 : p true 1 6 := Classical.byContradiction (fun t => c1294 h h19 _x29 h1 t h15 _x34 h7 h8)
  exact c319 h h6 _x23 h20 h21 _x39 _x38
theorem c19711 (_x38 : p true 3 5) (_x11 : p false 1 6) (_x23 : p true 0 2) (_x14 : p false 2 5) (_x36 : p true 2 6) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c19707 h t _x23 _x14 _x36 _x30 _x39 _x37)
  have h2 : ¬ p true 1 3 := fun t => c19690 h t _x36 _x30 _x39 _x37
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h2)
  have h4 : ¬ p true 2 4 := fun t => c19645 h t _x36 _x30 _x39 _x37
  have h5 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h4)
  have h6 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h7 : ¬ p false 4 6 := fun t => c19710 h t _x38 _x11 h1 _x23 _x14 h2 h4 _x36 h6 _x39 _x37
  have h8 : p true 4 6 := Classical.byContradiction (fun t => c20 h h7 t)
  have h9 : ¬ p true 0 5 := fun t => c663 h t _x23 _x36 h8 _x37 _x38
  have h10 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h9)
  have h11 : ¬ p false 0 3 := fun t => c110 h h10 t h3 h6 h5 _x14
  have h12 : ¬ p false 0 6 := fun t => c496 h t h10 _x14 h5 h6 _x11
  have h13 : p true 0 3 := Classical.byContradiction (fun t => c3 h h11 t)
  have h14 : p true 0 6 := Classical.byContradiction (fun t => c6 h h12 t)
  have h15 : ¬ p true 4 5 := fun t => c665 h h13 _x23 _x36 h8 t _x38
  have h16 : ¬ p true 2 5 := fun t => c647 h h14 _x23 t _x38 _x37 h8
  have h17 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h15)
  have h18 : ¬ p false 2 6 := fun t => c418 h h10 h1 _x11 t h5 h17
  have h19 : ¬ p false 2 3 := fun t => c34 h h10 h1 h3 t h5 h17
  have h20 : ¬ p false 0 4 := fun t => c14560 h h5 h18 h1 h0 h10 _x14 h7 t h6 h3
  have h21 : p true 2 3 := Classical.byContradiction (fun t => c12 h h19 t)
  have h22 : p true 0 4 := Classical.byContradiction (fun t => c4 h h20 t)
  have h23 : p true 0 1 := Classical.byContradiction (fun t => c19623 h h9 h21 _x37 h16 h22 _x23 h14 h2 t _x36 _x30 _x39)
  have h24 : ¬ p true 1 6 := fun t => c179 h h22 h23 t _x36 h21 _x37
  exact c19496 h h22 h9 h15 h16 h2 _x38 h24 _x23 h23 _x36 _x30 _x39 _x37
theorem c19712 (_x26 : ¬ p true 0 5) (_x32 : ¬ p true 1 6) (_x28 : ¬ p true 1 2) (_x40 : ¬ p true 4 5) (_x33 : p true 2 3) (_x25 : p true 0 4) (_x41 : p true 4 6) (_x38 : ¬ p true 3 5) (_x23 : p true 0 2) (_x29 : ¬ p true 1 3) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p true 5 6 := Classical.byContradiction (fun t => c1338 h _x28 _x29 _x30 _x32 _x26 _x38 _x40 t)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c18882 h _x28 _x40 _x29 _x26 _x39 _x33 _x32 t _x38 _x41 _x23)
  exact c655 h _x25 _x23 h1 h0 _x39 _x37
theorem c19713 (_x22 : p true 0 1) (_x40 : ¬ p true 4 5) (_x33 : p true 2 3) (_x24 : p true 0 3) (_x25 : p true 0 4) (_x41 : p true 4 6) (_x38 : ¬ p true 3 5) (_x23 : p true 0 2) (_x36 : p true 2 6) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 3 := fun t => c19690 h t _x36 _x30 _x39 _x37
  have h1 : ¬ p true 1 2 := fun t => c151 h _x25 _x22 t _x36 _x39 _x37
  have h2 : ¬ p true 1 6 := fun t => c179 h _x25 _x22 t _x36 _x33 _x37
  have h3 : p true 0 5 := Classical.byContradiction (fun t => c19712 h t h2 h1 _x40 _x33 _x25 _x41 _x38 _x23 h0 _x30 _x39 _x37)
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c16735 h _x33 _x38 _x40 _x30 t h1 _x37 _x23 h3 _x41 h0 _x22)
  exact c689 h h3 _x24 _x37 _x41 _x36 h4
theorem c19714 (_x26 : p true 0 5) (_x40 : ¬ p true 4 5) (_x33 : p true 2 3) (_x24 : p true 0 3) (_x25 : p true 0 4) (_x41 : p true 4 6) (_x38 : ¬ p true 3 5) (_x23 : p true 0 2) (_x36 : p true 2 6) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 0 1 := fun t => c19713 h t _x40 _x33 _x24 _x25 _x41 _x38 _x23 _x36 _x30 _x39 _x37
  have h1 : ¬ p true 1 3 := fun t => c19690 h t _x36 _x30 _x39 _x37
  have h2 : ¬ p true 2 5 := fun t => c689 h _x26 _x24 _x37 _x41 _x36 t
  have h3 : ¬ p true 5 6 := fun t => c625 h _x26 _x23 _x33 _x37 _x41 t
  have h4 : p true 1 6 := Classical.byContradiction (fun t => c1342 h h0 h1 _x30 t h2 _x38 _x40 h3)
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c1357 h h0 t h1 _x30 h2 _x38 _x40 h3)
  exact c199 h _x25 _x23 h5 h4 _x39 _x37
theorem c19715 (_x40 : ¬ p true 4 5) (_x33 : p true 2 3) (_x27 : p true 0 6) (_x24 : p true 0 3) (_x25 : p true 0 4) (_x41 : p true 4 6) (_x38 : ¬ p true 3 5) (_x23 : p true 0 2) (_x36 : p true 2 6) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 3 := fun t => c19690 h t _x36 _x30 _x39 _x37
  have h1 : ¬ p true 0 1 := fun t => c19713 h t _x40 _x33 _x24 _x25 _x41 _x38 _x23 _x36 _x30 _x39 _x37
  have h2 : ¬ p true 0 5 := fun t => c19714 h t _x40 _x33 _x24 _x25 _x41 _x38 _x23 _x36 _x30 _x39 _x37
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c19564 h h0 _x38 _x41 t _x40 h2 _x23 _x24 h1 _x30 _x37)
  have h4 : p true 5 6 := Classical.byContradiction (fun t => c19581 h _x27 h0 _x40 h2 _x41 h3 t _x23 _x24 h1 _x36 _x30 _x37)
  exact c655 h _x25 _x23 h3 h4 _x39 _x37
theorem c19716 (_x5 : p false 0 5) (_x11 : p false 1 6) (_x23 : p true 0 2) (_x14 : p false 2 5) (_x36 : p true 2 6) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c19707 h t _x23 _x14 _x36 _x30 _x39 _x37)
  have h1 : ¬ p true 2 4 := fun t => c19645 h t _x36 _x30 _x39 _x37
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h1)
  have h3 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h4 : ¬ p true 3 5 := fun t => c19711 h t _x11 _x23 _x14 _x36 _x30 _x39 _x37
  have h5 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h4)
  have h6 : ¬ p false 0 3 := fun t => c48 h t h0 h3 h2 _x14 h5
  have h7 : p true 0 3 := Classical.byContradiction (fun t => c3 h h6 t)
  have h8 : ¬ p true 1 3 := fun t => c19690 h t _x36 _x30 _x39 _x37
  have h9 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h8)
  have h10 : ¬ p false 0 4 := fun t => c42 h t h0 h9 h5 _x14 h2
  have h11 : p true 0 4 := Classical.byContradiction (fun t => c4 h h10 t)
  have h12 : ¬ p false 4 6 := fun t => c810 h _x11 h9 h5 _x14 h2 t
  have h13 : p true 4 6 := Classical.byContradiction (fun t => c20 h h12 t)
  have h14 : ¬ p false 0 6 := fun t => c496 h t _x5 _x14 h2 h3 _x11
  have h15 : ¬ p false 2 3 := fun t => c46 h _x5 h0 h3 h2 t h5
  have h16 : p true 0 6 := Classical.byContradiction (fun t => c6 h h14 t)
  have h17 : p true 2 3 := Classical.byContradiction (fun t => c12 h h15 t)
  have h18 : p true 4 5 := Classical.byContradiction (fun t => c19715 h t h17 h16 h7 h11 h13 h4 _x23 _x36 _x30 _x39 _x37)
  have h19 : ¬ p true 0 5 := fun t => c659 h t _x23 _x36 _x39 _x37 h18
  have h20 : ¬ p true 2 5 := fun t => c651 h h16 _x23 t h18 _x37 _x39
  have h21 : ¬ p true 5 6 := fun t => c633 h h11 _x23 h17 _x39 t h18
  have h22 : p true 0 1 := Classical.byContradiction (fun t => c19623 h h19 h17 _x37 h20 h11 _x23 h16 h8 t _x36 _x30 _x39)
  have h23 : p true 1 6 := Classical.byContradiction (fun t => c19229 h h8 h21 _x30 _x39 h19 h17 h11 t h20 h4 h13)
  exact c179 h h11 h22 h23 _x36 h17 _x37
theorem c19717 (_x11 : p false 1 6) (_x23 : p true 0 2) (_x14 : p false 2 5) (_x36 : p true 2 6) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c19707 h t _x23 _x14 _x36 _x30 _x39 _x37)
  have h1 : ¬ p true 1 3 := fun t => c19690 h t _x36 _x30 _x39 _x37
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h1)
  have h3 : ¬ p true 2 4 := fun t => c19645 h t _x36 _x30 _x39 _x37
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h3)
  have h5 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h6 : ¬ p true 3 5 := fun t => c19711 h t _x11 _x23 _x14 _x36 _x30 _x39 _x37
  have h7 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h6)
  have h8 : ¬ p false 3 6 := fun t => c830 h _x11 h5 h4 _x14 h7 t
  have h9 : ¬ p false 4 6 := fun t => c810 h _x11 h2 h7 _x14 h4 t
  have h10 : ¬ p false 0 4 := fun t => c42 h t h0 h2 h7 _x14 h4
  have h11 : ¬ p false 0 3 := fun t => c48 h t h0 h5 h4 _x14 h7
  have h12 : p true 4 6 := Classical.byContradiction (fun t => c20 h h9 t)
  have h13 : p true 0 4 := Classical.byContradiction (fun t => c4 h h10 t)
  have h14 : p true 0 3 := Classical.byContradiction (fun t => c3 h h11 t)
  have h15 : ¬ p false 0 5 := fun t => c19716 h t _x11 _x23 _x14 _x36 _x30 _x39 _x37
  have h16 : p true 0 5 := Classical.byContradiction (fun t => c5 h h15 t)
  have h17 : ¬ p true 4 5 := fun t => c659 h h16 _x23 _x36 _x39 _x37 t
  have h18 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h17)
  have h19 : ¬ p true 2 3 := fun t => c19714 h h16 h17 t h14 h13 h12 h6 _x23 _x36 _x30 _x39 _x37
  have h20 : ¬ p false 2 6 := fun t => c814 h _x11 h2 h7 h18 h4 t
  have h21 : ¬ p false 0 2 := fun t => c44 h t h0 h2 h7 h18 h4
  have h22 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h19)
  have h23 : p false 5 6 := Classical.byContradiction (fun t => c1112 h h21 h11 h10 h15 h20 h8 h9 t)
  exact c790 h _x11 h2 h22 h4 h18 h23
theorem c19718 (_x15 : ¬ p false 2 6) (_x20 : ¬ p false 4 6) (_x2 : ¬ p false 0 2) (_x19 : p false 4 5) (_x5 : ¬ p false 0 5) (_x3 : ¬ p false 0 3) (_x4 : ¬ p false 0 4) (_x11 : ¬ p false 1 6) (_x8 : p false 1 3) (_x13 : p false 2 4) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c1114 h _x2 _x3 _x4 _x5 _x11 _x15 _x20 t)
  have h1 : p false 3 6 := Classical.byContradiction (fun t => c1116 h _x2 _x3 _x4 _x5 _x11 _x15 t _x20)
  exact c18988 h h1 h0 _x19 _x13 _x8
theorem c19719 (_x20 : ¬ p false 4 6) (_x2 : ¬ p false 0 2) (_x19 : p false 4 5) (_x5 : ¬ p false 0 5) (_x3 : ¬ p false 0 3) (_x4 : ¬ p false 0 4) (_x17 : p false 3 5) (_x11 : ¬ p false 1 6) (_x8 : p false 1 3) (_x13 : p false 2 4) (_x9 : p false 1 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c19718 h t _x20 _x2 _x19 _x5 _x3 _x4 _x11 _x8 _x13)
  have h2 : ¬ p false 5 6 := fun t => c816 h _x9 _x8 _x17 t h1 _x13
  have h3 : ¬ p false 3 6 := fun t => c832 h h0 _x9 _x13 h1 t _x17
  exact c1113 h _x2 _x3 _x4 _x5 _x11 h3 _x20 h2
theorem c19720 (_x17 : p false 3 5) (_x12 : p false 2 3) (_x11 : ¬ p false 1 6) (_x1 : p false 0 1) (_x23 : p true 0 2) (_x14 : p false 2 5) (_x8 : p false 1 3) (_x13 : p false 2 4) (_x36 : p true 2 6) (_x9 : p false 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 0 4 := fun t => c42 h t _x1 _x8 _x17 _x14 _x13
  have h2 : ¬ p false 0 3 := fun t => c48 h t _x1 _x9 _x13 _x14 _x17
  have h3 : ¬ p false 0 5 := fun t => c46 h t _x1 _x9 _x13 _x12 _x17
  have h4 : p true 0 5 := Classical.byContradiction (fun t => c5 h h3 t)
  have h5 : ¬ p true 4 5 := fun t => c659 h h4 _x23 _x36 _x39 _x37 t
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h5)
  have h7 : ¬ p false 0 2 := fun t => c44 h t _x1 _x8 _x17 h6 _x13
  have h8 : p false 4 6 := Classical.byContradiction (fun t => c19719 h t h7 h6 h3 h2 h1 _x17 _x11 _x8 _x13 _x9)
  have h9 : ¬ p false 3 6 := fun t => c19014 h h0 h8 t _x13 _x17
  have h10 : ¬ p false 2 6 := fun t => c812 h _x9 _x8 _x17 _x14 t h8
  have h11 : ¬ p false 5 6 := fun t => c19021 h h8 t _x12 _x17 _x9
  exact c1115 h h7 h2 h1 h3 _x11 h10 h9 h11
theorem c19721 (_x19 : p false 4 5) (_x38 : p true 3 5) (_x12 : p false 2 3) (_x1 : p false 0 1) (_x23 : p true 0 2) (_x14 : p false 2 5) (_x8 : p false 1 3) (_x13 : p false 2 4) (_x36 : p true 2 6) (_x9 : p false 1 4) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p false 0 5 := fun t => c34 h t _x1 _x8 _x12 _x13 _x19
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c18831 h t _x14 _x12 _x8 _x19)
  have h2 : p true 0 5 := Classical.byContradiction (fun t => c5 h h0 t)
  have h3 : ¬ p true 5 6 := fun t => c667 h h1 _x23 _x36 t _x38 _x37
  have h4 : ¬ p true 4 6 := fun t => c663 h h2 _x23 _x36 t _x37 _x38
  have h5 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h3)
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h4)
  exact c796 h _x9 _x8 _x12 _x14 h5 h6
theorem c19722 (_x12 : p false 2 3) (_x11 : ¬ p false 1 6) (_x37 : p true 3 4) (_x1 : p false 0 1) (_x23 : p true 0 2) (_x14 : p false 2 5) (_x8 : p false 1 3) (_x13 : p false 2 4) (_x36 : p true 2 6) (_x9 : p false 1 4) (_x39 : p true 3 6) : False := by
  have h0 : ¬ p false 3 5 := fun t => c19720 h t _x12 _x11 _x1 _x23 _x14 _x8 _x13 _x36 _x9 _x39 _x37
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h h0 t)
  have h2 : ¬ p false 4 5 := fun t => c19721 h t h1 _x12 _x1 _x23 _x14 _x8 _x13 _x36 _x9 _x37
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c19 h h2 t)
  have h4 : ¬ p true 0 5 := fun t => c659 h t _x23 _x36 _x39 _x37 h3
  have h5 : ¬ p true 0 4 := fun t => c661 h t _x23 _x36 _x39 h1 h3
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h4)
  have h7 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h5)
  exact c132 h h6 h7 _x9 _x8 _x12 _x14
theorem c19723 (_x40 : p true 4 5) (_x23 : p true 0 2) (_x14 : p false 2 5) (_x36 : p true 2 6) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h2 : ¬ p true 2 4 := fun t => c19645 h t _x36 _x30 _x39 _x37
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h2)
  have h4 : ¬ p true 1 3 := fun t => c19690 h t _x36 _x30 _x39 _x37
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h4)
  have h6 : p false 0 1 := Classical.byContradiction (fun t => c19707 h t _x23 _x14 _x36 _x30 _x39 _x37)
  have h7 : ¬ p false 1 6 := fun t => c19717 h t _x23 _x14 _x36 _x30 _x39 _x37
  have h8 : ¬ p false 2 3 := fun t => c19722 h t h7 _x37 h6 _x23 _x14 h5 h3 _x36 h1 _x39
  have h9 : p true 2 3 := Classical.byContradiction (fun t => c12 h h8 t)
  have h10 : p true 1 6 := Classical.byContradiction (fun t => c11 h h7 t)
  have h11 : ¬ p true 0 5 := fun t => c659 h t _x23 _x36 _x39 _x37 _x40
  have h12 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h11)
  have h13 : ¬ p false 0 3 := fun t => c110 h h12 t h5 h1 h3 _x14
  have h14 : p true 0 3 := Classical.byContradiction (fun t => c3 h h13 t)
  have h15 : ¬ p true 5 6 := fun t => c669 h h14 _x23 _x36 t _x40 _x37
  have h16 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h15)
  have h17 : ¬ p false 0 6 := fun t => c394 h t h6 h1 h3 _x14 h16
  have h18 : ¬ p false 4 6 := fun t => c18906 h t h16 h12 h3 h6
  have h19 : ¬ p false 2 6 := fun t => c396 h h12 h6 h1 h3 t h16
  have h20 : p true 0 6 := Classical.byContradiction (fun t => c6 h h17 t)
  have h21 : p true 4 6 := Classical.byContradiction (fun t => c20 h h18 t)
  have h22 : ¬ p false 0 4 := fun t => c14560 h h3 h19 h6 h0 h12 _x14 h18 t h1 h5
  have h23 : ¬ p true 2 5 := fun t => c651 h h20 _x23 t _x40 _x37 _x39
  have h24 : ¬ p true 0 1 := fun t => c189 h _x23 t h10 h21 _x37 h9
  have h25 : p true 0 4 := Classical.byContradiction (fun t => c4 h h22 t)
  exact c19623 h h11 h9 _x37 h23 h25 _x23 h20 h4 h24 _x36 _x30 _x39
theorem c19725 (_x42 : p true 5 6) (_x22 : ¬ p true 0 1) (_x28 : ¬ p true 1 2) (_x25 : p true 0 4) (_x26 : ¬ p true 0 5) (_x40 : ¬ p true 4 5) (_x23 : p true 0 2) (_x36 : p true 2 6) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 3 := fun t => c19690 h t _x36 _x30 _x39 _x37
  have h1 : ¬ p true 3 5 := fun t => c667 h _x25 _x23 _x36 _x42 t _x37
  have h2 : ¬ p true 2 5 := fun t => c655 h _x25 _x23 t _x42 _x39 _x37
  exact c1361 h _x22 _x28 h0 _x30 _x26 h2 h1 _x40
theorem c19726 (_x25 : p true 0 4) (_x26 : ¬ p true 0 5) (_x5 : p false 0 5) (_x23 : p true 0 2) (_x14 : p false 2 5) (_x36 : p true 2 6) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 4 5 := fun t => c19723 h t _x23 _x14 _x36 _x30 _x39 _x37
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h2 : ¬ p true 2 4 := fun t => c19645 h t _x36 _x30 _x39 _x37
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h2)
  have h4 : ¬ p true 1 3 := fun t => c19690 h t _x36 _x30 _x39 _x37
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h4)
  have h6 : p false 0 1 := Classical.byContradiction (fun t => c19707 h t _x23 _x14 _x36 _x30 _x39 _x37)
  have h7 : ¬ p false 1 6 := fun t => c19717 h t _x23 _x14 _x36 _x30 _x39 _x37
  have h8 : ¬ p false 2 3 := fun t => c19722 h t h7 _x37 h6 _x23 _x14 h5 h3 _x36 h1 _x39
  have h9 : p true 2 3 := Classical.byContradiction (fun t => c12 h h8 t)
  have h10 : p true 1 6 := Classical.byContradiction (fun t => c11 h h7 t)
  have h11 : ¬ p true 1 2 := fun t => c199 h _x25 _x23 t h10 _x39 _x37
  have h12 : ¬ p true 0 1 := fun t => c179 h _x25 t h10 _x36 h9 _x37
  have h13 : ¬ p true 5 6 := fun t => c19725 h t h12 h11 _x25 _x26 h0 _x23 _x36 _x30 _x39 _x37
  have h14 : p true 2 5 := Classical.byContradiction (fun t => c1359 h h12 h11 h4 _x30 _x26 t h0 h13)
  have h15 : p true 3 5 := Classical.byContradiction (fun t => c1358 h h12 h11 h4 _x30 _x26 t h0 h13)
  exact c19503 h _x25 _x14 _x5 h14 h15 _x23 _x36 h1 _x39 _x37
theorem c19727 (_x21 : p false 5 6) (_x4 : p false 0 4) (_x5 : p false 0 5) (_x1 : p false 0 1) (_x14 : p false 2 5) (_x8 : p false 1 3) (_x13 : p false 2 4) (_x9 : p false 1 4) : False := by
  have h0 : ¬ p false 4 6 := fun t => c18906 h t _x21 _x5 _x13 _x1
  have h1 : ¬ p false 2 6 := fun t => c396 h _x5 _x1 _x9 _x13 t _x21
  exact c14570 h _x13 h1 _x1 _x5 _x21 _x14 h0 _x4 _x9 _x8
theorem c19728 (_x20 : p false 4 6) (_x21 : ¬ p false 5 6) (_x17 : ¬ p false 3 5) (_x16 : ¬ p false 3 4) (_x3 : ¬ p false 0 3) (_x5 : p false 0 5) (_x12 : ¬ p false 2 3) (_x11 : ¬ p false 1 6) (_x1 : p false 0 1) (_x14 : p false 2 5) (_x13 : p false 2 4) (_x9 : p false 1 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 0 6 := fun t => c406 h t _x1 h0 _x14 _x13 _x20
  have h2 : ¬ p false 2 6 := fun t => c402 h _x5 _x1 _x9 _x20 t _x14
  exact c1720 h _x3 _x12 _x16 _x17 h1 _x11 h2 _x21
theorem c19729 (_x4 : p false 0 4) (_x5 : p false 0 5) (_x12 : ¬ p false 2 3) (_x11 : ¬ p false 1 6) (_x1 : p false 0 1) (_x14 : p false 2 5) (_x8 : p false 1 3) (_x13 : p false 2 4) (_x9 : p false 1 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 3 4 := fun t => c38 h _x5 _x1 _x8 t _x13 _x14
  have h2 : ¬ p false 0 3 := fun t => c110 h _x5 t _x8 _x9 _x13 _x14
  have h3 : ¬ p false 3 5 := fun t => c18938 h _x13 _x5 _x8 _x4 t
  have h4 : ¬ p false 5 6 := fun t => c19727 h t _x4 _x5 _x1 _x14 _x8 _x13 _x9
  have h5 : ¬ p false 4 6 := fun t => c19728 h t h4 h3 h1 h2 _x5 _x12 _x11 _x1 _x14 _x13 _x9
  have h6 : p false 2 6 := Classical.byContradiction (fun t => c14560 h _x13 t _x1 h0 _x5 _x14 h5 _x4 _x9 _x8)
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c1719 h h2 _x12 h1 h3 t _x11 h5 h4)
  exact c470 h h7 _x4 _x9 h0 _x14 h6
theorem c19730 (_x5 : p false 0 5) (_x23 : p true 0 2) (_x14 : p false 2 5) (_x36 : p true 2 6) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 4 5 := fun t => c19723 h t _x23 _x14 _x36 _x30 _x39 _x37
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h2 : ¬ p true 2 4 := fun t => c19645 h t _x36 _x30 _x39 _x37
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h2)
  have h4 : ¬ p true 1 3 := fun t => c19690 h t _x36 _x30 _x39 _x37
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h4)
  have h6 : p false 0 1 := Classical.byContradiction (fun t => c19707 h t _x23 _x14 _x36 _x30 _x39 _x37)
  have h7 : ¬ p false 1 6 := fun t => c19717 h t _x23 _x14 _x36 _x30 _x39 _x37
  have h8 : ¬ p false 2 3 := fun t => c19722 h t h7 _x37 h6 _x23 _x14 h5 h3 _x36 h1 _x39
  have h9 : p true 2 3 := Classical.byContradiction (fun t => c12 h h8 t)
  have h10 : p true 1 6 := Classical.byContradiction (fun t => c11 h h7 t)
  have h11 : ¬ p false 0 4 := fun t => c19729 h t _x5 h8 h7 h6 _x14 h5 h3 h1
  have h12 : p true 0 4 := Classical.byContradiction (fun t => c4 h h11 t)
  have h13 : ¬ p true 1 2 := fun t => c199 h h12 _x23 t h10 _x39 _x37
  have h14 : ¬ p true 0 1 := fun t => c179 h h12 t h10 _x36 h9 _x37
  have h15 : p true 0 5 := Classical.byContradiction (fun t => c19726 h h12 t _x5 _x23 _x14 _x36 _x30 _x39 _x37)
  have h16 : ¬ p true 2 5 := fun t => c721 h h15 h12 _x37 _x39 _x36 t
  have h17 : ¬ p true 5 6 := fun t => c717 h h15 h12 _x37 h9 _x36 t
  have h18 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h17)
  have h19 : p true 3 5 := Classical.byContradiction (fun t => c1357 h h14 h13 h4 _x30 h16 t h0 h17)
  have h20 : ¬ p false 4 6 := fun t => c18906 h t h18 _x5 h3 h6
  have h21 : ¬ p true 4 6 := fun t => c663 h h15 _x23 _x36 t _x37 h19
  exact c20 h h20 h21
theorem c19731 (_x41 : p true 4 6) (_x27 : p true 0 6) (_x23 : p true 0 2) (_x14 : p false 2 5) (_x36 : p true 2 6) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p false 0 5 := fun t => c19730 h t _x23 _x14 _x36 _x30 _x39 _x37
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c5 h h0 t)
  have h2 : ¬ p true 4 5 := fun t => c19723 h t _x23 _x14 _x36 _x30 _x39 _x37
  have h3 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h4 : ¬ p true 2 4 := fun t => c19645 h t _x36 _x30 _x39 _x37
  have h5 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h4)
  have h6 : ¬ p true 1 3 := fun t => c19690 h t _x36 _x30 _x39 _x37
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h6)
  have h8 : p false 0 1 := Classical.byContradiction (fun t => c19707 h t _x23 _x14 _x36 _x30 _x39 _x37)
  have h9 : ¬ p false 1 6 := fun t => c19717 h t _x23 _x14 _x36 _x30 _x39 _x37
  have h10 : ¬ p false 2 3 := fun t => c19722 h t h9 _x37 h8 _x23 _x14 h7 h5 _x36 h3 _x39
  have h11 : p true 2 3 := Classical.byContradiction (fun t => c12 h h10 t)
  have h12 : p true 1 6 := Classical.byContradiction (fun t => c11 h h9 t)
  have h13 : ¬ p true 3 5 := fun t => c663 h h1 _x23 _x36 _x41 _x37 t
  have h14 : ¬ p true 0 1 := fun t => c189 h _x23 t h12 _x41 _x37 h11
  have h15 : ¬ p true 5 6 := fun t => c625 h h1 _x23 h11 _x37 _x41 t
  have h16 : ¬ p true 2 5 := fun t => c731 h _x27 h1 t h11 _x37 _x41
  have h17 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h13)
  have h18 : p true 1 2 := Classical.byContradiction (fun t => c1357 h h14 t h6 _x30 h16 h13 h2 h15)
  have h19 : ¬ p false 0 4 := fun t => c42 h t h8 h7 h17 _x14 h5
  have h20 : ¬ p true 0 4 := fun t => c199 h t _x23 h18 h12 _x39 _x37
  exact c4 h h19 h20
theorem c19732 (_x21 : p false 5 6) (_x23 : p true 0 2) (_x14 : p false 2 5) (_x36 : p true 2 6) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p false 0 5 := fun t => c19730 h t _x23 _x14 _x36 _x30 _x39 _x37
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h2 : ¬ p true 2 4 := fun t => c19645 h t _x36 _x30 _x39 _x37
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h2)
  have h4 : ¬ p true 1 3 := fun t => c19690 h t _x36 _x30 _x39 _x37
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h4)
  have h6 : p false 0 1 := Classical.byContradiction (fun t => c19707 h t _x23 _x14 _x36 _x30 _x39 _x37)
  have h7 : ¬ p false 1 6 := fun t => c19717 h t _x23 _x14 _x36 _x30 _x39 _x37
  have h8 : ¬ p false 2 3 := fun t => c19722 h t h7 _x37 h6 _x23 _x14 h5 h3 _x36 h1 _x39
  have h9 : ¬ p false 0 6 := fun t => c394 h t h6 h1 h3 _x14 _x21
  have h10 : ¬ p false 3 6 := fun t => c824 h h1 h5 t _x21 _x14 h3
  have h11 : p true 0 6 := Classical.byContradiction (fun t => c6 h h9 t)
  have h12 : ¬ p true 4 6 := fun t => c19731 h t h11 _x23 _x14 _x36 _x30 _x39 _x37
  have h13 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h12)
  have h14 : ¬ p false 3 5 := fun t => c18980 h h13 _x21 h5 h3 t
  have h15 : ¬ p false 0 2 := fun t => c404 h t h6 h1 h13 _x21 _x14
  have h16 : ¬ p false 0 4 := fun t => c18903 h h13 _x21 h6 t _x14
  have h17 : ¬ p false 3 4 := fun t => c18978 h h13 _x21 h5 t _x14
  exact c962 h h15 h16 h0 h9 h8 h17 h14 h10
theorem c19733 (_x23 : p true 0 2) (_x14 : p false 2 5) (_x36 : p true 2 6) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 1 5 := fun t => c19482 h t
  have h2 : ¬ p true 1 3 := fun t => c19690 h t _x36 _x30 _x39 _x37
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h2)
  have h4 : ¬ p true 2 4 := fun t => c19645 h t _x36 _x30 _x39 _x37
  have h5 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h4)
  have h6 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h7 : p false 0 1 := Classical.byContradiction (fun t => c19707 h t _x23 _x14 _x36 _x30 _x39 _x37)
  have h8 : ¬ p false 1 6 := fun t => c19717 h t _x23 _x14 _x36 _x30 _x39 _x37
  have h9 : p true 1 6 := Classical.byContradiction (fun t => c11 h h8 t)
  have h10 : ¬ p false 2 3 := fun t => c19722 h t h8 _x37 h7 _x23 _x14 h3 h5 _x36 h6 _x39
  have h11 : p true 2 3 := Classical.byContradiction (fun t => c12 h h10 t)
  have h12 : ¬ p true 4 5 := fun t => c19723 h t _x23 _x14 _x36 _x30 _x39 _x37
  have h13 : ¬ p false 0 5 := fun t => c19730 h t _x23 _x14 _x36 _x30 _x39 _x37
  have h14 : p true 0 5 := Classical.byContradiction (fun t => c5 h h13 t)
  have h15 : ¬ p false 5 6 := fun t => c19732 h t _x23 _x14 _x36 _x30 _x39 _x37
  have h16 : p true 5 6 := Classical.byContradiction (fun t => c21 h h15 t)
  have h17 : ¬ p true 0 4 := fun t => c717 h h14 t _x37 h11 _x36 h16
  have h18 : ¬ p true 4 6 := fun t => c625 h h14 _x23 h11 _x37 t h16
  have h19 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h17)
  have h20 : ¬ p false 0 3 := fun t => c112 h h19 t h3 h0 _x14 h5
  have h21 : ¬ p false 3 5 := fun t => c42 h h19 h7 h3 t _x14 h5
  have h22 : p true 0 3 := Classical.byContradiction (fun t => c3 h h20 t)
  have h23 : p true 3 5 := Classical.byContradiction (fun t => c17 h h21 t)
  have h24 : ¬ p true 1 2 := fun t => c357 h h14 h22 h11 t h9 h16
  have h25 : ¬ p true 0 1 := fun t => c299 h h14 t h9 _x36 h11 h23
  exact c1309 h h25 h24 h2 h1 h17 h4 h12 h18
theorem c19734 (_x20 : p false 4 6) (_x4 : p false 0 4) (_x1 : p false 0 1) (_x14 : p false 2 5) (_x36 : p true 2 6) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 1 5 := fun t => c19482 h t
  have h2 : ¬ p true 1 3 := fun t => c19690 h t _x36 _x30 _x39 _x37
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h2)
  have h4 : ¬ p true 0 2 := fun t => c19733 h t _x14 _x36 _x30 _x39 _x37
  have h5 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h4)
  have h6 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h7 : ¬ p false 3 4 := fun t => c98 h _x4 h5 _x14 h0 h3 t
  have h8 : ¬ p false 0 6 := fun t => c16863 h h5 h7 h6 h3 t h0 _x14 _x4
  have h9 : p true 0 6 := Classical.byContradiction (fun t => c6 h h8 t)
  have h10 : ¬ p true 2 4 := fun t => c19645 h t _x36 _x30 _x39 _x37
  have h11 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h10)
  have h12 : ¬ p false 0 3 := fun t => c112 h _x4 t h3 h0 _x14 h11
  have h13 : p true 0 3 := Classical.byContradiction (fun t => c3 h h12 t)
  have h14 : ¬ p false 3 5 := fun t => c42 h _x4 _x1 h3 t _x14 h11
  have h15 : ¬ p false 5 6 := fun t => c404 h h5 _x1 h6 _x20 t _x14
  have h16 : ¬ p false 2 6 := fun t => c408 h _x4 _x1 h0 _x14 t _x20
  have h17 : ¬ p false 1 6 := fun t => c452 h _x4 h5 _x14 h0 t _x20
  have h18 : p true 5 6 := Classical.byContradiction (fun t => c21 h h15 t)
  have h19 : p false 2 3 := Classical.byContradiction (fun t => c1720 h h12 t h7 h14 h8 h17 h16 h15)
  have h20 : ¬ p false 4 5 := fun t => c84 h _x4 h5 h19 h3 h0 t
  have h21 : ¬ p false 0 5 := fun t => c136 h t _x4 h11 h19 h3 h0
  have h22 : p true 4 5 := Classical.byContradiction (fun t => c19 h h20 t)
  have h23 : p true 0 5 := Classical.byContradiction (fun t => c5 h h21 t)
  have h24 : ¬ p true 2 5 := fun t => c687 h h9 h13 _x37 h22 t _x36
  exact c14520 h h22 h24 _x39 h18 h23 h1 _x36 h9 h13 _x30 _x37 h2
theorem c19735 (_x4 : p false 0 4) (_x1 : p false 0 1) (_x14 : p false 2 5) (_x36 : p true 2 6) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 1 5 := fun t => c19482 h t
  have h2 : ¬ p true 0 2 := fun t => c19733 h t _x14 _x36 _x30 _x39 _x37
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h2)
  have h4 : ¬ p true 1 3 := fun t => c19690 h t _x36 _x30 _x39 _x37
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h4)
  have h6 : ¬ p true 2 4 := fun t => c19645 h t _x36 _x30 _x39 _x37
  have h7 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h6)
  have h8 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h9 : ¬ p false 0 3 := fun t => c112 h _x4 t h5 h0 _x14 h7
  have h10 : ¬ p false 3 5 := fun t => c42 h _x4 _x1 h5 t _x14 h7
  have h11 : ¬ p false 3 4 := fun t => c98 h _x4 h3 _x14 h0 h5 t
  have h12 : p true 0 3 := Classical.byContradiction (fun t => c3 h h9 t)
  have h13 : ¬ p false 0 6 := fun t => c16863 h h3 h11 h8 h5 t h0 _x14 _x4
  have h14 : p true 0 6 := Classical.byContradiction (fun t => c6 h h13 t)
  have h15 : ¬ p false 4 6 := fun t => c19734 h t _x4 _x1 _x14 _x36 _x30 _x39 _x37
  have h16 : p true 4 6 := Classical.byContradiction (fun t => c20 h h15 t)
  have h17 : ¬ p false 2 6 := fun t => c16836 h h3 h15 _x39 h9 h13 h8 h11 t h5 h10 h0 _x4
  have h18 : ¬ p false 0 5 := fun t => c14560 h h7 h17 _x1 h0 t _x14 h15 _x4 h8 h5
  have h19 : p true 0 5 := Classical.byContradiction (fun t => c5 h h18 t)
  have h20 : ¬ p true 2 5 := fun t => c689 h h19 h12 _x37 h16 _x36 t
  have h21 : ¬ p true 0 1 := fun t => c16804 h h19 h9 _x39 h3 h11 h8 h13 h17 h4 h10 h14 h0 _x14 _x4 t
  have h22 : p true 2 3 := Classical.byContradiction (fun t => c1211 h h21 h4 _x30 h1 h2 t h6 h20)
  have h23 : ¬ p true 4 5 := fun t => c741 h h14 h19 t _x37 h22 _x36
  have h24 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h23)
  have h25 : ¬ p false 2 3 := fun t => c36 h _x4 _x1 h5 t _x14 h24
  have h26 : ¬ p false 5 6 := fun t => c19539 h t h13 _x4 h11 h25 h24 h10 _x14 h3 h9 _x1 h8
  exact c18726 h h17 h13 h19 h11 h15 h26 _x4 _x1 h10 h9 h24
theorem c19736 (_x26 : p true 0 5) (_x38 : p true 3 5) (_x41 : p true 4 6) (_x25 : p true 0 4) (_x23 : ¬ p true 0 2) (_x36 : p true 2 6) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : ¬ p true 1 3 := fun t => c19690 h t _x36 _x30 _x39 _x37
  have h2 : ¬ p true 2 4 := fun t => c19645 h t _x36 _x30 _x39 _x37
  have h3 : ¬ p true 2 5 := fun t => c721 h _x26 _x25 _x37 _x39 _x36 t
  have h4 : ¬ p true 2 3 := fun t => c727 h _x26 _x25 _x41 _x36 t _x38
  have h5 : p true 1 6 := Classical.byContradiction (fun t => c1191 h h1 _x30 h0 t _x23 h4 h2 h3)
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1211 h t h1 _x30 h0 _x23 h4 h2 h3)
  exact c543 h _x26 h6 h5 _x41 _x37 _x38
theorem c19737 (_x33 : ¬ p true 2 3) (_x35 : ¬ p true 2 5) (_x5 : p false 0 5) (_x38 : p true 3 5) (_x25 : p true 0 4) (_x1 : p false 0 1) (_x23 : ¬ p true 0 2) (_x29 : ¬ p true 1 3) (_x34 : ¬ p true 2 4) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h3 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h4 : p true 1 6 := Classical.byContradiction (fun t => c1191 h _x29 _x30 h0 t _x23 _x33 _x34 _x35)
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1211 h t _x29 _x30 h0 _x23 _x33 _x34 _x35)
  have h6 : ¬ p false 4 5 := fun t => c34 h _x5 _x1 h1 h3 h2 t
  have h7 : ¬ p true 4 5 := fun t => c541 h _x25 h5 h4 _x39 _x38 t
  exact c19 h h6 h7
theorem c19738 (_x11 : p false 1 6) (_x16 : ¬ p false 3 4) (_x3 : ¬ p false 0 3) (_x5 : p false 0 5) (_x17 : ¬ p false 3 5) (_x41 : p true 4 6) (_x1 : p false 0 1) (_x2 : p false 0 2) (_x14 : p false 2 5) (_x13 : p false 2 4) (_x9 : p false 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : ¬ p false 5 6 := fun t => c444 h _x5 _x2 _x13 _x9 _x11 t
  have h2 : ¬ p false 4 6 := fun t => c422 h _x5 _x1 _x11 t _x13 _x14
  have h3 : p true 5 6 := Classical.byContradiction (fun t => c21 h h1 t)
  have h4 : ¬ p false 4 5 := fun t => c18725 h _x5 _x16 h2 h1 _x11 _x1 _x17 _x3 _x13 t
  have h5 : ¬ p true 4 5 := fun t => c2332 h _x37 h0 h3 _x41 t _x39
  exact c19 h h4 h5
theorem c19739 (_x21 : ¬ p false 5 6) (_x12 : ¬ p false 2 3) (_x19 : p false 4 5) (_x11 : ¬ p false 1 6) (_x16 : ¬ p false 3 4) (_x3 : ¬ p false 0 3) (_x5 : p false 0 5) (_x17 : ¬ p false 3 5) (_x1 : p false 0 1) (_x2 : p false 0 2) (_x14 : p false 2 5) (_x13 : p false 2 4) (_x9 : p false 1 4) (_x39 : p true 3 6) : False := by
  have h0 : ¬ p false 4 6 := fun t => c19728 h t _x21 _x17 _x16 _x3 _x5 _x12 _x11 _x1 _x14 _x13 _x9
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c13222 h _x17 _x39 _x21 t _x14 _x16 _x9 _x12 _x3 _x2 h0)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c1719 h _x3 _x12 _x16 _x17 t _x11 h0 _x21)
  exact c18912 h _x9 h2 h1 _x19 _x5
theorem c19740 (_x12 : ¬ p false 2 3) (_x19 : p false 4 5) (_x39 : p true 3 6) (_x11 : ¬ p false 1 6) (_x16 : ¬ p false 3 4) (_x3 : ¬ p false 0 3) (_x5 : p false 0 5) (_x17 : ¬ p false 3 5) (_x1 : p false 0 1) (_x2 : p false 0 2) (_x14 : p false 2 5) (_x13 : p false 2 4) (_x9 : p false 1 4) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c19739 h t _x12 _x19 _x11 _x16 _x3 _x5 _x17 _x1 _x2 _x14 _x13 _x9 _x39)
  have h1 : ¬ p false 0 6 := fun t => c394 h t _x1 _x9 _x13 _x14 h0
  have h2 : ¬ p false 4 6 := fun t => c18906 h t h0 _x5 _x13 _x1
  have h3 : ¬ p false 2 6 := fun t => c396 h _x5 _x1 _x9 _x13 t h0
  exact c1721 h _x3 _x12 _x16 _x17 h1 _x11 h3 h2
theorem c19741 (_x19 : p false 4 5) (_x11 : ¬ p false 1 6) (_x5 : p false 0 5) (_x17 : ¬ p false 3 5) (_x1 : p false 0 1) (_x2 : p false 0 2) (_x14 : p false 2 5) (_x8 : p false 1 3) (_x13 : p false 2 4) (_x9 : p false 1 4) (_x39 : p true 3 6) : False := by
  have h0 : ¬ p false 3 4 := fun t => c38 h _x5 _x1 _x8 t _x13 _x14
  have h1 : ¬ p false 0 3 := fun t => c110 h _x5 t _x8 _x9 _x13 _x14
  have h2 : ¬ p false 2 3 := fun t => c34 h _x5 _x1 _x8 t _x13 _x19
  exact c19740 h h2 _x19 _x39 _x11 h0 h1 _x5 _x17 _x1 _x2 _x14 _x13 _x9
theorem c19742 (_x17 : ¬ p false 3 5) (_x41 : p true 4 6) (_x1 : p false 0 1) (_x14 : p false 2 5) (_x36 : p true 2 6) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p false 0 4 := fun t => c19735 h t _x1 _x14 _x36 _x30 _x39 _x37
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c4 h h0 t)
  have h2 : ¬ p true 0 2 := fun t => c19733 h t _x14 _x36 _x30 _x39 _x37
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h2)
  have h4 : ¬ p true 1 3 := fun t => c19690 h t _x36 _x30 _x39 _x37
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h4)
  have h6 : ¬ p true 2 4 := fun t => c19645 h t _x36 _x30 _x39 _x37
  have h7 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h6)
  have h8 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h9 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h10 : ¬ p true 0 5 := fun t => c19736 h t h9 _x41 h1 h2 _x36 _x30 _x39 _x37
  have h11 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h10)
  have h12 : ¬ p false 0 3 := fun t => c110 h h11 t h5 h8 h7 _x14
  have h13 : ¬ p false 3 4 := fun t => c38 h h11 _x1 h5 t h7 _x14
  have h14 : p true 0 3 := Classical.byContradiction (fun t => c3 h h12 t)
  have h15 : ¬ p true 2 5 := fun t => c693 h h1 h14 h9 t _x36 _x41
  have h16 : p true 2 3 := Classical.byContradiction (fun t => c19737 h t h15 h11 h9 h1 _x1 h2 h4 h6 _x30 _x39)
  have h17 : ¬ p false 1 6 := fun t => c19738 h t h13 h12 h11 _x17 _x41 _x1 h3 _x14 h7 h8 _x39 _x37
  have h18 : ¬ p false 4 5 := fun t => c19741 h t h17 h11 _x17 _x1 h3 _x14 h5 h7 h8 _x39
  have h19 : p true 4 5 := Classical.byContradiction (fun t => c19 h h18 t)
  have h20 : ¬ p true 5 6 := fun t => c2332 h _x37 h9 t _x41 h19 _x39
  have h21 : ¬ p true 0 6 := fun t => c725 h t h1 h19 h9 h16 _x36
  have h22 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h20)
  have h23 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h21)
  exact c394 h h23 _x1 h8 h7 _x14 h22
theorem c19743 (_x41 : p true 4 6) (_x1 : p false 0 1) (_x14 : p false 2 5) (_x36 : p true 2 6) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : ¬ p true 0 2 := fun t => c19733 h t _x14 _x36 _x30 _x39 _x37
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h1)
  have h3 : ¬ p true 1 3 := fun t => c19690 h t _x36 _x30 _x39 _x37
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h3)
  have h5 : ¬ p true 2 4 := fun t => c19645 h t _x36 _x30 _x39 _x37
  have h6 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h5)
  have h7 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h8 : p false 3 5 := Classical.byContradiction (fun t => c19742 h t _x41 _x1 _x14 _x36 _x30 _x39 _x37)
  have h9 : ¬ p false 0 3 := fun t => c48 h t _x1 h7 h6 _x14 h8
  have h10 : ¬ p false 0 5 := fun t => c90 h t h2 h6 h7 h4 h8
  have h11 : ¬ p false 4 5 := fun t => c44 h h2 _x1 h4 h8 t h6
  have h12 : p true 0 3 := Classical.byContradiction (fun t => c3 h h9 t)
  have h13 : p true 0 5 := Classical.byContradiction (fun t => c5 h h10 t)
  have h14 : p true 4 5 := Classical.byContradiction (fun t => c19 h h11 t)
  have h15 : ¬ p true 2 5 := fun t => c689 h h13 h12 _x37 _x41 _x36 t
  have h16 : ¬ p true 2 3 := fun t => c679 h h13 h12 t _x36 _x41 h14
  have h17 : p true 1 6 := Classical.byContradiction (fun t => c1191 h h3 _x30 h0 t h1 h16 h5 h15)
  have h18 : p true 0 1 := Classical.byContradiction (fun t => c1211 h t h3 _x30 h0 h1 h16 h5 h15)
  exact c539 h h13 h18 h17 _x39 _x37 h14
theorem c19744 (_x17 : p false 3 5) (_x1 : p false 0 1) (_x14 : p false 2 5) (_x36 : p true 2 6) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 1 5 := fun t => c19482 h t
  have h2 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h3 : ¬ p true 0 2 := fun t => c19733 h t _x14 _x36 _x30 _x39 _x37
  have h4 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h3)
  have h5 : ¬ p true 4 6 := fun t => c19743 h t _x1 _x14 _x36 _x30 _x39 _x37
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h5)
  have h7 : ¬ p false 5 6 := fun t => c404 h h4 _x1 h2 h6 t _x14
  have h8 : p true 5 6 := Classical.byContradiction (fun t => c21 h h7 t)
  have h9 : ¬ p true 2 4 := fun t => c19645 h t _x36 _x30 _x39 _x37
  have h10 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h9)
  have h11 : ¬ p false 0 6 := fun t => c406 h t _x1 h0 _x14 h10 h6
  have h12 : p true 0 6 := Classical.byContradiction (fun t => c6 h h11 t)
  have h13 : ¬ p false 0 4 := fun t => c19735 h t _x1 _x14 _x36 _x30 _x39 _x37
  have h14 : p true 0 4 := Classical.byContradiction (fun t => c4 h h13 t)
  have h15 : ¬ p true 1 3 := fun t => c19690 h t _x36 _x30 _x39 _x37
  have h16 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h15)
  have h17 : ¬ p false 0 3 := fun t => c48 h t _x1 h2 h10 _x14 _x17
  have h18 : ¬ p false 0 5 := fun t => c90 h t h4 h10 h2 h16 _x17
  have h19 : ¬ p false 4 5 := fun t => c44 h h4 _x1 h16 _x17 t h10
  have h20 : p true 0 3 := Classical.byContradiction (fun t => c3 h h17 t)
  have h21 : p true 0 5 := Classical.byContradiction (fun t => c5 h h18 t)
  have h22 : p true 4 5 := Classical.byContradiction (fun t => c19 h h19 t)
  have h23 : ¬ p true 2 5 := fun t => c721 h h21 h14 _x37 _x39 _x36 t
  exact c14520 h h22 h23 _x39 h8 h21 h1 _x36 h12 h20 _x30 _x37 h15
theorem c19745 (_x33 : ¬ p true 2 3) (_x35 : ¬ p true 2 5) (_x38 : p true 3 5) (_x42 : p true 5 6) (_x25 : p true 0 4) (_x23 : ¬ p true 0 2) (_x29 : ¬ p true 1 3) (_x34 : ¬ p true 2 4) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : p true 1 6 := Classical.byContradiction (fun t => c1191 h _x29 _x30 h0 t _x23 _x33 _x34 _x35)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1211 h t _x29 _x30 h0 _x23 _x33 _x34 _x35)
  exact c547 h _x25 h2 h1 _x42 _x38 _x37
theorem c19746 (_x1 : p false 0 1) (_x14 : p false 2 5) (_x36 : p true 2 6) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 0 2 := fun t => c19733 h t _x14 _x36 _x30 _x39 _x37
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h1)
  have h3 : ¬ p true 1 3 := fun t => c19690 h t _x36 _x30 _x39 _x37
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h3)
  have h5 : ¬ p true 2 4 := fun t => c19645 h t _x36 _x30 _x39 _x37
  have h6 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h5)
  have h7 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h8 : ¬ p false 0 4 := fun t => c19735 h t _x1 _x14 _x36 _x30 _x39 _x37
  have h9 : p true 0 4 := Classical.byContradiction (fun t => c4 h h8 t)
  have h10 : ¬ p true 4 6 := fun t => c19743 h t _x1 _x14 _x36 _x30 _x39 _x37
  have h11 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h10)
  have h12 : ¬ p false 0 6 := fun t => c406 h t _x1 h0 _x14 h6 h11
  have h13 : ¬ p false 5 6 := fun t => c404 h h2 _x1 h7 h11 t _x14
  have h14 : p true 0 6 := Classical.byContradiction (fun t => c6 h h12 t)
  have h15 : p true 5 6 := Classical.byContradiction (fun t => c21 h h13 t)
  have h16 : ¬ p false 3 5 := fun t => c19744 h t _x1 _x14 _x36 _x30 _x39 _x37
  have h17 : p true 3 5 := Classical.byContradiction (fun t => c17 h h16 t)
  have h18 : ¬ p true 2 5 := fun t => c719 h h14 h9 _x37 h17 t _x36
  have h19 : p true 2 3 := Classical.byContradiction (fun t => c19745 h t h18 h17 h15 h9 h1 h3 h5 _x30 _x37)
  have h20 : ¬ p true 0 5 := fun t => c717 h t h9 _x37 h19 _x36 h15
  have h21 : ¬ p true 4 5 := fun t => c725 h h14 h9 t h17 h19 _x36
  have h22 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h20)
  have h23 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h21)
  have h24 : ¬ p false 0 3 := fun t => c110 h h22 t h4 h7 h6 _x14
  have h25 : ¬ p false 3 4 := fun t => c38 h h22 _x1 h4 t h6 _x14
  have h26 : ¬ p false 1 6 := fun t => c422 h h22 _x1 t h11 h6 _x14
  have h27 : ¬ p false 2 3 := fun t => c34 h h22 _x1 h4 t h6 h23
  exact c19740 h h27 h23 _x39 h26 h25 h24 h22 h16 _x1 h2 _x14 h6 h7
theorem c19747 (_x42 : p true 5 6) (_x35 : ¬ p true 2 5) (_x5 : p false 0 5) (_x17 : ¬ p false 3 5) (_x14 : p false 2 5) (_x36 : p true 2 6) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 1 3 := fun t => c19690 h t _x36 _x30 _x39 _x37
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h1)
  have h3 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h4 : ¬ p true 2 4 := fun t => c19645 h t _x36 _x30 _x39 _x37
  have h5 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h4)
  have h6 : ¬ p false 0 3 := fun t => c110 h _x5 t h2 h3 h5 _x14
  have h7 : p true 0 3 := Classical.byContradiction (fun t => c3 h h6 t)
  have h8 : ¬ p true 0 2 := fun t => c19733 h t _x14 _x36 _x30 _x39 _x37
  have h9 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h8)
  have h10 : ¬ p false 3 4 := fun t => c94 h _x5 h9 h5 t h2 h0
  have h11 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h12 : ¬ p false 0 1 := fun t => c19746 h t _x14 _x36 _x30 _x39 _x37
  have h13 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t h12)
  have h14 : p true 0 1 := Classical.byContradiction (fun t => c1 h h12 t)
  have h15 : ¬ p true 1 6 := fun t => c547 h h13 h14 t _x42 h11 _x37
  have h16 : p true 2 3 := Classical.byContradiction (fun t => c19745 h t _x35 h11 _x42 h13 h8 h1 h4 _x30 _x37)
  have h17 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h15)
  have h18 : ¬ p true 4 5 := fun t => c681 h h13 h7 h16 _x36 _x42 t
  have h19 : ¬ p false 5 6 := fun t => c444 h _x5 h9 h5 h3 h17 t
  have h20 : ¬ p false 4 6 := fun t => c448 h _x5 h9 h5 t h17 h0
  have h21 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h18)
  have h22 : ¬ p false 2 3 := fun t => c82 h _x5 h9 t h2 h3 h21
  have h23 : ¬ p false 2 6 := fun t => c458 h _x5 h9 t h17 h3 h21
  exact c13222 h _x17 _x39 h19 h23 _x14 h10 h3 h22 h6 h9 h20
theorem c19748 (_x42 : ¬ p true 5 6) (_x24 : p true 0 3) (_x26 : ¬ p true 0 5) (_x38 : p true 3 5) (_x28 : ¬ p true 1 2) (_x25 : p true 0 4) (_x22 : p true 0 1) (_x23 : ¬ p true 0 2) (_x34 : ¬ p true 2 4) (_x36 : p true 2 6) (_x9 : p false 1 4) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h4 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h5 : ¬ p false 1 6 := fun t => c444 h h1 h2 h3 _x9 t h4
  have h6 : ¬ p false 4 6 := fun t => c18916 h _x9 h1 t h4 h2
  have h7 : p true 1 6 := Classical.byContradiction (fun t => c11 h h5 t)
  have h8 : p true 4 6 := Classical.byContradiction (fun t => c20 h h6 t)
  have h9 : ¬ p true 2 3 := fun t => c179 h _x25 _x22 h7 _x36 t _x37
  have h10 : ¬ p true 4 5 := fun t => c545 h _x24 _x22 h7 h8 t _x38
  exact c1559 h _x23 _x28 h9 _x34 _x26 h0 h10 _x42
theorem c19749 (_x26 : ¬ p true 0 5) (_x17 : ¬ p false 3 5) (_x14 : p false 2 5) (_x36 : p true 2 6) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : ¬ p false 0 1 := fun t => c19746 h t _x14 _x36 _x30 _x39 _x37
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t h1)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h h1 t)
  have h4 : ¬ p true 1 2 := fun t => c151 h h2 h3 t _x36 _x39 _x37
  have h5 : ¬ p true 0 2 := fun t => c19733 h t _x14 _x36 _x30 _x39 _x37
  have h6 : ¬ p true 1 3 := fun t => c19690 h t _x36 _x30 _x39 _x37
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h6)
  have h8 : ¬ p true 2 4 := fun t => c19645 h t _x36 _x30 _x39 _x37
  have h9 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h8)
  have h10 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h11 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h12 : ¬ p false 0 3 := fun t => c110 h h11 t h7 h10 h9 _x14
  have h13 : p true 0 3 := Classical.byContradiction (fun t => c3 h h12 t)
  have h14 : p true 5 6 := Classical.byContradiction (fun t => c19748 h t h13 _x26 h0 h4 h2 h3 h5 h8 _x36 h10 _x37)
  have h15 : ¬ p true 1 6 := fun t => c547 h h2 h3 t h14 h0 _x37
  have h16 : p true 2 5 := Classical.byContradiction (fun t => c19747 h h14 t h11 _x17 _x14 _x36 _x30 _x39 _x37)
  have h17 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h15)
  have h18 : ¬ p true 0 6 := fun t => c719 h t h2 _x37 h0 h16 _x36
  have h19 : ¬ p false 0 6 := fun t => c496 h t h11 _x14 h9 h10 h17
  exact c6 h h19 h18
theorem c19750 (_x17 : ¬ p false 3 5) (_x14 : p false 2 5) (_x36 : p true 2 6) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 1 3 := fun t => c19690 h t _x36 _x30 _x39 _x37
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h1)
  have h3 : ¬ p false 0 1 := fun t => c19746 h t _x14 _x36 _x30 _x39 _x37
  have h4 : ¬ p false 0 4 := fun t => c17144 h t h2 h3
  have h5 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t h3)
  have h6 : ¬ p true 0 2 := fun t => c19733 h t _x14 _x36 _x30 _x39 _x37
  have h7 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h6)
  have h8 : ¬ p true 2 4 := fun t => c19645 h t _x36 _x30 _x39 _x37
  have h9 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h8)
  have h10 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h11 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h12 : p true 0 5 := Classical.byContradiction (fun t => c19749 h t _x17 _x14 _x36 _x30 _x39 _x37)
  have h13 : ¬ p true 2 5 := fun t => c721 h h12 h5 _x37 _x39 _x36 t
  have h14 : ¬ p true 4 6 := fun t => c19736 h h12 h11 t h5 h6 _x36 _x30 _x39 _x37
  have h15 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h14)
  have h16 : ¬ p false 3 6 := fun t => c822 h h0 h2 t h15 h9 _x14
  have h17 : ¬ p false 0 6 := fun t => c450 h t h7 _x14 h0 h10 h15
  have h18 : p false 2 6 := Classical.byContradiction (fun t => c17197 h h7 h15 t h17 h2 h3)
  have h19 : ¬ p false 3 4 := fun t => c808 h h0 h2 t h15 h18 _x14
  have h20 : ¬ p false 0 5 := fun t => c462 h t h7 h18 h15 h10 h0
  have h21 : p false 2 3 := Classical.byContradiction (fun t => c967 h h3 h4 h20 h17 t h19 _x17 h16)
  have h22 : ¬ p false 5 6 := fun t => c796 h h10 h2 h21 _x14 t h15
  have h23 : p true 5 6 := Classical.byContradiction (fun t => c21 h h22 t)
  have h24 : ¬ p true 2 3 := fun t => c717 h h12 h5 _x37 t _x36 h23
  exact c19745 h h24 h13 h11 h23 h5 h6 h1 h8 _x30 _x37
theorem c19751 (_x21 : ¬ p false 5 6) (_x19 : p false 4 5) (_x12 : p false 2 3) (_x3 : ¬ p false 0 3) (_x5 : ¬ p false 0 5) (_x17 : p false 3 5) (_x1 : ¬ p false 0 1) (_x14 : p false 2 5) (_x8 : p false 1 3) (_x13 : p false 2 4) (_x9 : p false 1 4) : False := by
  have h0 : ¬ p false 0 4 := fun t => c17144 h t _x8 _x1
  have h1 : p false 1 6 := Classical.byContradiction (fun t => c19704 h _x21 _x17 _x12 t _x19 _x5 _x1 _x14 _x8 _x13 _x9)
  have h2 : ¬ p false 3 6 := fun t => c830 h h1 _x9 _x13 _x14 _x17 t
  have h3 : ¬ p false 4 6 := fun t => c810 h h1 _x8 _x17 _x14 _x13 t
  have h4 : ¬ p false 2 6 := fun t => c844 h h1 _x9 _x19 _x17 _x12 t
  exact c1117 h _x1 _x3 h0 _x5 h4 h2 h3 _x21
theorem c19752 (_x33 : ¬ p true 2 3) (_x14 : p false 2 5) (_x36 : p true 2 6) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 1 5 := fun t => c19482 h t
  have h2 : ¬ p false 0 1 := fun t => c19746 h t _x14 _x36 _x30 _x39 _x37
  have h3 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t h2)
  have h4 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h5 : ¬ p true 0 2 := fun t => c19733 h t _x14 _x36 _x30 _x39 _x37
  have h6 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h5)
  have h7 : ¬ p true 2 4 := fun t => c19645 h t _x36 _x30 _x39 _x37
  have h8 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h7)
  have h9 : ¬ p true 1 3 := fun t => c19690 h t _x36 _x30 _x39 _x37
  have h10 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h9)
  have h11 : p false 3 5 := Classical.byContradiction (fun t => c19750 h t _x14 _x36 _x30 _x39 _x37)
  have h12 : ¬ p false 0 5 := fun t => c90 h t h6 h8 h4 h10 h11
  have h13 : p true 0 5 := Classical.byContradiction (fun t => c5 h h12 t)
  have h14 : ¬ p true 2 5 := fun t => c721 h h13 h3 _x37 _x39 _x36 t
  have h15 : ¬ p false 0 3 := fun t => c92 h t h6 h8 h4 h0 h11
  have h16 : ¬ p false 0 4 := fun t => c17144 h t h10 h2
  have h17 : p true 0 1 := Classical.byContradiction (fun t => c1 h h2 t)
  have h18 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h19 : p true 1 6 := Classical.byContradiction (fun t => c1191 h h9 _x30 h1 t h5 _x33 h7 h14)
  have h20 : ¬ p true 4 5 := fun t => c539 h h13 h17 h19 _x39 _x37 t
  have h21 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h20)
  have h22 : p false 5 6 := Classical.byContradiction (fun t => c19751 h t h21 h18 h15 h12 h11 h2 _x14 h10 h8 h4)
  have h23 : ¬ p false 3 6 := fun t => c824 h h4 h10 t h22 _x14 h8
  have h24 : ¬ p false 1 6 := fun t => c790 h t h10 h18 h8 h21 h22
  have h25 : ¬ p false 2 6 := fun t => c816 h h4 h10 h11 h22 t h8
  have h26 : ¬ p false 4 6 := fun t => c18980 h t h22 h10 h8 h11
  exact c1121 h h2 h15 h16 h12 h24 h25 h23 h26
theorem c19753 (_x14 : p false 2 5) (_x36 : p true 2 6) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 1 3 := fun t => c19690 h t _x36 _x30 _x39 _x37
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h1)
  have h3 : ¬ p true 2 4 := fun t => c19645 h t _x36 _x30 _x39 _x37
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h3)
  have h5 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h6 : ¬ p true 0 2 := fun t => c19733 h t _x14 _x36 _x30 _x39 _x37
  have h7 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h6)
  have h8 : ¬ p false 0 1 := fun t => c19746 h t _x14 _x36 _x30 _x39 _x37
  have h9 : p true 0 1 := Classical.byContradiction (fun t => c1 h h8 t)
  have h10 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t h8)
  have h11 : ¬ p true 1 2 := fun t => c151 h h10 h9 t _x36 _x39 _x37
  have h12 : p false 3 5 := Classical.byContradiction (fun t => c19750 h t _x14 _x36 _x30 _x39 _x37)
  have h13 : ¬ p false 0 5 := fun t => c90 h t h7 h4 h5 h2 h12
  have h14 : p true 0 5 := Classical.byContradiction (fun t => c5 h h13 t)
  have h15 : ¬ p true 2 5 := fun t => c721 h h14 h10 _x37 _x39 _x36 t
  have h16 : p true 2 3 := Classical.byContradiction (fun t => c19752 h t _x14 _x36 _x30 _x39 _x37)
  have h17 : ¬ p true 5 6 := fun t => c717 h h14 h10 _x37 h16 _x36 t
  have h18 : ¬ p true 1 6 := fun t => c179 h h10 h9 t _x36 h16 _x37
  have h19 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h17)
  have h20 : ¬ p false 0 6 := fun t => c442 h t h7 h4 h5 h0 h19
  have h21 : ¬ p false 2 6 := fun t => c816 h h5 h2 h12 h19 t h4
  have h22 : ¬ p false 4 6 := fun t => c18980 h t h19 h2 h4 h12
  have h23 : ¬ p true 4 5 := fun t => c17382 h t h7 h21 h20 h2 h8
  have h24 : p true 4 6 := Classical.byContradiction (fun t => c20 h h22 t)
  have h25 : p true 3 5 := Classical.byContradiction (fun t => c1337 h h11 h1 _x30 h18 h15 t h23 h17)
  exact c19736 h h14 h25 h24 h10 h6 _x36 _x30 _x39 _x37
theorem c19754 (_x32 : ¬ p true 1 6) (_x40 : ¬ p true 4 5) (_x42 : p true 5 6) (_x41 : ¬ p true 4 6) (_x24 : p true 0 3) (_x25 : ¬ p true 0 4) (_x35 : p true 2 5) (_x29 : ¬ p true 1 3) (_x34 : ¬ p true 2 4) (_x39 : p true 3 6) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c1289 h t _x29 h0 _x32 _x25 _x34 _x40 _x41)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1294 h t _x29 h0 _x32 _x25 _x34 _x40 _x41)
  exact c269 h _x24 h2 h1 _x35 _x42 _x39
theorem c19755 (_x40 : ¬ p true 4 5) (_x42 : p true 5 6) (_x41 : ¬ p true 4 6) (_x33 : p true 2 3) (_x24 : p true 0 3) (_x25 : ¬ p true 0 4) (_x26 : p true 0 5) (_x35 : p true 2 5) (_x29 : ¬ p true 1 3) (_x34 : ¬ p true 2 4) (_x39 : p true 3 6) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : p true 1 6 := Classical.byContradiction (fun t => c19754 h t _x40 _x42 _x41 _x24 _x25 _x35 _x29 _x34 _x39)
  have h2 : ¬ p true 0 1 := fun t => c307 h _x24 t h1 _x42 _x35 _x33
  have h3 : ¬ p true 1 2 := fun t => c367 h _x26 _x24 _x39 h1 t _x35
  exact c1309 h h2 h3 _x29 h0 _x25 _x34 _x40 _x41
theorem c19756 (_x5 : ¬ p false 0 5) (_x17 : p false 3 5) (_x14 : ¬ p false 2 5) (_x29 : ¬ p true 1 3) (_x34 : ¬ p true 2 4) (_x36 : p true 2 6) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h4 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h5 : ¬ p true 0 4 := fun t => c721 h h4 t _x37 _x39 _x36 h1
  have h6 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h5)
  have h7 : p false 0 1 := Classical.byContradiction (fun t => c16879 h h5 t)
  have h8 : ¬ p false 0 3 := fun t => c19003 h h0 t h6 _x17 h3
  have h9 : ¬ p false 2 3 := fun t => c62 h h6 h7 h0 _x17 t h3
  have h10 : p true 0 3 := Classical.byContradiction (fun t => c3 h h8 t)
  have h11 : p true 2 3 := Classical.byContradiction (fun t => c12 h h9 t)
  have h12 : ¬ p true 4 6 := fun t => c689 h h4 h10 _x37 t _x36 h1
  have h13 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h12)
  have h14 : ¬ p false 3 6 := fun t => c528 h h6 h7 h0 _x17 t h13
  have h15 : ¬ p false 5 6 := fun t => c508 h h6 h7 h2 _x17 t h13
  have h16 : p true 5 6 := Classical.byContradiction (fun t => c21 h h15 t)
  have h17 : p true 4 5 := Classical.byContradiction (fun t => c19755 h t h16 h12 h11 h10 h5 h4 h1 _x29 _x34 _x39)
  have h18 : ¬ p true 0 2 := fun t => c659 h h4 t _x36 _x39 _x37 h17
  have h19 : ¬ p true 0 6 := fun t => c687 h t h10 _x37 h17 h1 _x36
  have h20 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h18)
  have h21 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h19)
  exact c16318 h h20 _x5 h8 h15 h14 h9 h13 h21 h0 h2 _x14
theorem c19757 (_x40 : p true 4 5) (_x17 : p false 3 5) (_x36 : p true 2 6) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 2 4 := fun t => c19645 h t _x36 _x30 _x39 _x37
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h0)
  have h2 : ¬ p true 1 3 := fun t => c19690 h t _x36 _x30 _x39 _x37
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h2)
  have h4 : ¬ p false 2 5 := fun t => c19753 h t _x36 _x30 _x39 _x37
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c19756 h t _x17 h4 h2 h0 _x36 _x39 _x37)
  have h6 : ¬ p false 0 4 := fun t => c18938 h h1 h5 h3 t _x17
  have h7 : p true 0 4 := Classical.byContradiction (fun t => c4 h h6 t)
  have h8 : p true 2 5 := Classical.byContradiction (fun t => c14 h h4 t)
  have h9 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h10 : ¬ p false 0 2 := fun t => c90 h h5 t h1 h9 h3 _x17
  have h11 : p true 0 2 := Classical.byContradiction (fun t => c2 h h10 t)
  have h12 : ¬ p true 5 6 := fun t => c655 h h7 h11 h8 t _x39 _x37
  have h13 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h12)
  have h14 : ¬ p false 4 6 := fun t => c18980 h t h13 h3 h1 _x17
  have h15 : p true 4 6 := Classical.byContradiction (fun t => c20 h h14 t)
  have h16 : ¬ p true 0 6 := fun t => c651 h t h11 h8 _x40 _x37 _x39
  have h17 : ¬ p true 0 3 := fun t => c653 h t h11 h8 _x40 h15 _x39
  have h18 : ¬ p false 0 3 := fun t => c19605 h h10 h13 h16 h2 t _x36 _x30 _x39 _x37
  exact c3 h h18 h17
theorem c19758 (_x6 : p false 0 6) (_x18 : ¬ p false 3 6) (_x3 : ¬ p false 0 3) (_x19 : p false 4 5) (_x20 : ¬ p false 4 6) (_x15 : ¬ p false 2 6) (_x21 : p false 5 6) (_x4 : ¬ p false 0 4) (_x2 : ¬ p false 0 2) (_x5 : p false 0 5) (_x13 : p false 2 4) : False := by
  have h0 : ¬ p false 1 6 := fun t => c18930 h _x6 _x13 t _x19 _x5
  have h1 : ¬ p false 0 1 := fun t => c18949 h _x6 _x21 t _x19 _x13
  exact c1136 h h1 _x2 _x3 _x4 h0 _x15 _x18 _x20
theorem c19759 (_x17 : p false 3 5) (_x36 : p true 2 6) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p false 2 5 := fun t => c19753 h t _x36 _x30 _x39 _x37
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h h0 t)
  have h2 : ¬ p true 1 3 := fun t => c19690 h t _x36 _x30 _x39 _x37
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h2)
  have h4 : ¬ p true 2 4 := fun t => c19645 h t _x36 _x30 _x39 _x37
  have h5 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h4)
  have h6 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c19756 h t _x17 h0 h2 h4 _x36 _x39 _x37)
  have h8 : ¬ p false 0 2 := fun t => c90 h h7 t h5 h6 h3 _x17
  have h9 : ¬ p false 0 4 := fun t => c18938 h h5 h7 h3 t _x17
  have h10 : p true 0 2 := Classical.byContradiction (fun t => c2 h h8 t)
  have h11 : p true 0 4 := Classical.byContradiction (fun t => c4 h h9 t)
  have h12 : ¬ p true 5 6 := fun t => c655 h h11 h10 h1 t _x39 _x37
  have h13 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h12)
  have h14 : ¬ p false 2 6 := fun t => c816 h h6 h3 _x17 h13 t h5
  have h15 : ¬ p false 4 6 := fun t => c18980 h t h13 h3 h5 _x17
  have h16 : p true 4 6 := Classical.byContradiction (fun t => c20 h h15 t)
  have h17 : ¬ p true 3 5 := fun t => c649 h h11 h10 h1 t _x39 h16
  have h18 : ¬ p true 4 5 := fun t => c19757 h t _x17 _x36 _x30 _x39 _x37
  have h19 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h18)
  have h20 : ¬ p false 0 3 := fun t => c18921 h t h5 h3 h19 h7
  have h21 : ¬ p false 3 6 := fun t => c18988 h t h13 h19 h5 h3
  have h22 : p true 0 3 := Classical.byContradiction (fun t => c3 h h20 t)
  have h23 : ¬ p false 0 6 := fun t => c19758 h t h21 h20 h19 h15 h14 h13 h9 h8 h7 h5
  have h24 : p true 0 6 := Classical.byContradiction (fun t => c6 h h23 t)
  have h25 : p false 0 1 := Classical.byContradiction (fun t => c17286 h h0 h14 h23 h3 t)
  have h26 : ¬ p true 2 3 := fun t => c19715 h h18 t h24 h22 h11 h16 h17 h10 _x36 _x30 _x39 _x37
  have h27 : ¬ p false 2 3 := fun t => c46 h h7 h25 h6 h5 t _x17
  exact c12 h h27 h26
theorem c19760 (_x32 : p true 1 6) (_x33 : p true 2 3) (_x26 : p true 0 5) (_x41 : ¬ p true 4 6) (_x25 : ¬ p true 0 4) (_x24 : p true 0 3) (_x40 : ¬ p true 4 5) (_x35 : p true 2 5) (_x29 : ¬ p true 1 3) (_x34 : ¬ p true 2 4) (_x39 : p true 3 6) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : ¬ p true 0 1 := fun t => c303 h _x26 t _x32 _x39 _x33 _x35
  have h2 : ¬ p true 1 2 := fun t => c367 h _x26 _x24 _x39 _x32 t _x35
  exact c1309 h h1 h2 _x29 h0 _x25 _x34 _x40 _x41
theorem c19761 (_x27 : p true 0 6) (_x23 : p true 0 2) (_x24 : p true 0 3) (_x40 : ¬ p true 4 5) (_x21 : p false 5 6) (_x38 : p true 3 5) (_x35 : p true 2 5) (_x29 : ¬ p true 1 3) (_x34 : ¬ p true 2 4) (_x36 : p true 2 6) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 1 5 := fun t => c19482 h t
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h4 : p false 0 1 := Classical.byContradiction (fun t => c17225 h _x39 _x38 _x35 _x23 _x36 _x27 t)
  have h5 : ¬ p true 0 4 := fun t => c719 h _x27 t _x37 _x38 _x35 _x36
  have h6 : ¬ p true 4 6 := fun t => c647 h _x27 _x23 _x35 _x38 _x37 t
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h6)
  have h8 : ¬ p false 0 5 := fun t => c18906 h h7 _x21 t h3 h4
  have h9 : ¬ p false 2 3 := fun t => c792 h h0 h2 t h3 h7 _x21
  have h10 : p true 0 5 := Classical.byContradiction (fun t => c5 h h8 t)
  have h11 : p true 2 3 := Classical.byContradiction (fun t => c12 h h9 t)
  have h12 : ¬ p true 1 6 := fun t => c19760 h t h11 h10 h6 h5 _x24 _x40 _x35 _x29 _x34 _x39
  have h13 : p true 1 2 := Classical.byContradiction (fun t => c1289 h t _x29 h1 h12 h5 _x34 _x40 h6)
  have h14 : p true 0 1 := Classical.byContradiction (fun t => c1294 h t _x29 h1 h12 h5 _x34 _x40 h6)
  exact c267 h _x27 h14 h13 _x35 _x38 _x39
theorem c19762 (_x6 : p false 0 6) (_x24 : p true 0 3) (_x21 : p false 5 6) (_x38 : p true 3 5) (_x35 : p true 2 5) (_x13 : p false 2 4) (_x36 : p true 2 6) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 0 4 := fun t => c18970 h h0 _x21 t _x13 _x6
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c4 h h1 t)
  have h3 : ¬ p true 0 5 := fun t => c721 h t h2 _x37 _x39 _x36 _x35
  have h4 : ¬ p true 4 6 := fun t => c693 h h2 _x24 _x38 _x35 _x36 t
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h4)
  exact c18928 h h0 h6 _x6 _x13 h5
theorem c19763 (_x3 : ¬ p false 0 3) (_x40 : ¬ p true 4 5) (_x21 : p false 5 6) (_x17 : ¬ p false 3 5) (_x35 : p true 2 5) (_x29 : ¬ p true 1 3) (_x34 : ¬ p true 2 4) (_x36 : p true 2 6) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h5 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h6 : ¬ p false 0 6 := fun t => c19762 h t h5 _x21 h2 _x35 h4 _x36 _x39 _x37
  have h7 : p true 0 6 := Classical.byContradiction (fun t => c6 h h6 t)
  have h8 : ¬ p true 0 4 := fun t => c719 h h7 t _x37 h2 _x35 _x36
  have h9 : ¬ p true 0 2 := fun t => c19761 h h7 t h5 _x40 _x21 h2 _x35 _x29 _x34 _x36 _x39 _x37
  have h10 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h8)
  have h11 : p false 0 1 := Classical.byContradiction (fun t => c16879 h h8 t)
  have h12 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h9)
  have h13 : ¬ p false 4 6 := fun t => c18971 h h0 t h10 _x21 h12
  have h14 : ¬ p false 1 6 := fun t => c18972 h h10 _x21 t h12 h1
  have h15 : ¬ p false 2 6 := fun t => c18973 h _x21 t h1 h10 h11
  have h16 : ¬ p false 2 3 := fun t => c84 h h10 h12 t h3 h0 h1
  have h17 : p true 4 6 := Classical.byContradiction (fun t => c20 h h13 t)
  have h18 : p false 3 4 := Classical.byContradiction (fun t => c1721 h _x3 h16 t _x17 h6 h14 h15 h13)
  have h19 : ¬ p true 0 5 := fun t => c689 h t h5 _x37 h17 _x36 _x35
  have h20 : ¬ p false 0 5 := fun t => c18933 h t h18 h12 h3 h1
  exact c5 h h20 h19
theorem c19764 (_x40 : ¬ p true 4 5) (_x21 : p false 5 6) (_x36 : p true 2 6) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 3 5 := fun t => c19759 h t _x36 _x30 _x39 _x37
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h h1 t)
  have h3 : ¬ p false 2 5 := fun t => c19753 h t _x36 _x30 _x39 _x37
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c14 h h3 t)
  have h5 : ¬ p true 1 3 := fun t => c19690 h t _x36 _x30 _x39 _x37
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h5)
  have h7 : ¬ p true 2 4 := fun t => c19645 h t _x36 _x30 _x39 _x37
  have h8 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h7)
  have h9 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h10 : p false 0 3 := Classical.byContradiction (fun t => c19763 h t _x40 _x21 h1 h4 h5 h7 _x36 _x39 _x37)
  have h11 : ¬ p false 0 2 := fun t => c96 h h10 t h8 h9 h0 h6
  have h12 : p true 0 6 := Classical.byContradiction (fun t => c19605 h h11 _x21 t h5 h10 _x36 _x30 _x39 _x37)
  have h13 : p true 0 2 := Classical.byContradiction (fun t => c2 h h11 t)
  have h14 : ¬ p true 0 4 := fun t => c719 h h12 t _x37 h2 h4 _x36
  have h15 : ¬ p true 4 6 := fun t => c647 h h12 h13 h4 h2 _x37 t
  have h16 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h14)
  have h17 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h15)
  exact c556 h h16 h10 h6 h0 _x21 h17
theorem c19765 (_x27 : p true 0 6) (_x3 : p false 0 3) (_x40 : p true 4 5) (_x38 : p true 3 5) (_x35 : p true 2 5) (_x36 : p true 2 6) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 0 4 := fun t => c719 h _x27 t _x37 _x38 _x35 _x36
  have h1 : ¬ p true 0 2 := fun t => c651 h _x27 t _x35 _x40 _x37 _x39
  have h2 : ¬ p false 0 2 := fun t => c17407 h h0 _x3 t
  exact c2 h h2 h1
theorem c19766 (_x3 : p false 0 3) (_x21 : p false 5 6) (_x36 : p true 2 6) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c19764 h t _x21 _x36 _x30 _x39 _x37)
  have h2 : ¬ p false 3 5 := fun t => c19759 h t _x36 _x30 _x39 _x37
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h h2 t)
  have h4 : ¬ p false 2 5 := fun t => c19753 h t _x36 _x30 _x39 _x37
  have h5 : p true 2 5 := Classical.byContradiction (fun t => c14 h h4 t)
  have h6 : ¬ p true 1 3 := fun t => c19690 h t _x36 _x30 _x39 _x37
  have h7 : ¬ p true 2 4 := fun t => c19645 h t _x36 _x30 _x39 _x37
  have h8 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h7)
  have h9 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h10 : ¬ p true 0 6 := fun t => c19765 h t _x3 h1 h3 h5 _x36 _x39 _x37
  have h11 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h10)
  have h12 : p false 0 2 := Classical.byContradiction (fun t => c19605 h t _x21 h10 h6 _x3 _x36 _x30 _x39 _x37)
  exact c442 h h11 h12 h8 h9 h0 _x21
theorem c19767 (_x21 : p false 5 6) (_x36 : p true 2 6) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p false 3 5 := fun t => c19759 h t _x36 _x30 _x39 _x37
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h h0 t)
  have h2 : ¬ p false 2 5 := fun t => c19753 h t _x36 _x30 _x39 _x37
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h h2 t)
  have h4 : ¬ p true 2 4 := fun t => c19645 h t _x36 _x30 _x39 _x37
  have h5 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h4)
  have h6 : p true 4 5 := Classical.byContradiction (fun t => c19764 h t _x21 _x36 _x30 _x39 _x37)
  have h7 : ¬ p false 0 3 := fun t => c19766 h t _x21 _x36 _x30 _x39 _x37
  have h8 : p true 0 3 := Classical.byContradiction (fun t => c3 h h7 t)
  have h9 : ¬ p false 0 6 := fun t => c19762 h t h8 _x21 h1 h3 h5 _x36 _x39 _x37
  have h10 : ¬ p true 0 6 := fun t => c687 h t h8 _x37 h6 h3 _x36
  exact c6 h h9 h10
theorem c19768 (_x40 : p true 4 5) (_x6 : p false 0 6) (_x3 : ¬ p false 0 3) (_x21 : ¬ p false 5 6) (_x38 : p true 3 5) (_x14 : ¬ p false 2 5) (_x8 : p false 1 3) (_x13 : p false 2 4) (_x36 : p true 2 6) (_x9 : p false 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h2 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h4 : ¬ p true 0 2 := fun t => c669 h h1 t _x36 h2 _x40 _x37
  have h5 : ¬ p true 4 6 := fun t => c2332 h _x37 _x38 h2 t _x40 _x39
  have h6 : ¬ p true 0 4 := fun t => c701 h t h1 _x39 _x36 h3 _x40
  have h7 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h4)
  have h8 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h5)
  have h9 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h6)
  have h10 : p false 0 1 := Classical.byContradiction (fun t => c16879 h h6 t)
  have h11 : ¬ p false 3 6 := fun t => c210 h _x6 h7 _x13 _x9 _x8 t
  have h12 : ¬ p false 2 3 := fun t => c4666 h h8 t _x13 _x14 _x8 h9 h7 h10
  have h13 : ¬ p false 0 5 := fun t => c18928 h h0 h8 _x6 _x13 t
  exact c16318 h h7 h13 _x3 _x21 h11 h12 h8 _x6 h0 _x8 _x14
theorem c19769 (_x2 : p false 0 2) (_x19 : p false 4 5) (_x27 : ¬ p true 0 6) (_x24 : p true 0 3) (_x42 : p true 5 6) (_x38 : p true 3 5) (_x35 : p true 2 5) (_x29 : ¬ p true 1 3) (_x13 : p false 2 4) (_x36 : p true 2 6) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 1 5 := fun t => c19482 h t
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h3 : ¬ p false 1 6 := fun t => c446 h h2 _x2 _x13 _x19 h0 t
  have h4 : ¬ p false 4 6 := fun t => c18893 h h0 t _x19 h2 _x2
  have h5 : p true 1 6 := Classical.byContradiction (fun t => c11 h h3 t)
  have h6 : p true 4 6 := Classical.byContradiction (fun t => c20 h h4 t)
  have h7 : ¬ p true 0 5 := fun t => c689 h t _x24 _x37 h6 _x36 _x35
  have h8 : ¬ p true 0 2 := fun t => c657 h _x24 t _x35 _x42 h6 _x37
  have h9 : ¬ p true 0 4 := fun t => c693 h t _x24 _x38 _x35 _x36 h6
  have h10 : ¬ p true 1 2 := fun t => c767 h h5 t _x35 _x38 _x37 h6
  exact c896 h h8 h9 h7 _x27 h10 _x29 _x30 h1
theorem c19770 (_x27 : ¬ p true 0 6) (_x3 : ¬ p false 0 3) (_x36 : p true 2 6) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h2 : ¬ p false 5 6 := fun t => c19767 h t _x36 _x30 _x39 _x37
  have h3 : p true 5 6 := Classical.byContradiction (fun t => c21 h h2 t)
  have h4 : ¬ p false 3 5 := fun t => c19759 h t _x36 _x30 _x39 _x37
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17 h h4 t)
  have h6 : ¬ p false 2 5 := fun t => c19753 h t _x36 _x30 _x39 _x37
  have h7 : p true 2 5 := Classical.byContradiction (fun t => c14 h h6 t)
  have h8 : ¬ p true 1 3 := fun t => c19690 h t _x36 _x30 _x39 _x37
  have h9 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h8)
  have h10 : ¬ p true 2 4 := fun t => c19645 h t _x36 _x30 _x39 _x37
  have h11 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h10)
  have h12 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h13 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h14 : ¬ p true 4 5 := fun t => c19768 h t h13 _x3 h2 h5 h6 h9 h11 _x36 h12 _x39 _x37
  have h15 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h14)
  have h16 : ¬ p false 0 2 := fun t => c19769 h t h15 _x27 h1 h3 h5 h7 h8 h11 _x36 _x30 _x37
  have h17 : p true 0 2 := Classical.byContradiction (fun t => c2 h h16 t)
  have h18 : ¬ p true 0 4 := fun t => c667 h t h17 _x36 h3 h5 _x37
  have h19 : ¬ p true 4 6 := fun t => c657 h h1 h17 h7 h3 t _x37
  have h20 : p true 1 6 := Classical.byContradiction (fun t => c19754 h t h14 h3 h19 h1 h18 h7 h8 h10 _x39)
  have h21 : ¬ p true 0 1 := fun t => c301 h h1 t h20 _x36 h7 h5
  have h22 : ¬ p true 1 2 := fun t => c321 h h1 h17 t h20 h3 h5
  exact c1309 h h21 h22 h8 h0 h18 h10 h14 h19
theorem c19771 (_x41 : ¬ p true 4 6) (_x40 : ¬ p true 4 5) (_x25 : ¬ p true 0 4) (_x27 : p true 0 6) (_x24 : p true 0 3) (_x42 : p true 5 6) (_x38 : p true 3 5) (_x35 : p true 2 5) (_x29 : ¬ p true 1 3) (_x34 : ¬ p true 2 4) (_x36 : p true 2 6) (_x39 : p true 3 6) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : p true 1 6 := Classical.byContradiction (fun t => c19754 h t _x40 _x42 _x41 _x24 _x25 _x35 _x29 _x34 _x39)
  have h2 : ¬ p true 1 2 := fun t => c365 h _x27 _x24 _x38 _x35 t h1
  have h3 : ¬ p true 0 1 := fun t => c301 h _x24 t h1 _x36 _x35 _x38
  exact c1309 h h3 h2 _x29 h0 _x25 _x34 _x40 _x41
theorem c19772 (_x6 : p false 0 6) (_x16 : ¬ p false 3 4) (_x5 : p false 0 5) (_x19 : p false 4 5) (_x4 : p false 0 4) (_x3 : ¬ p false 0 3) (_x21 : ¬ p false 5 6) (_x17 : ¬ p false 3 5) (_x13 : p false 2 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 2 6 := fun t => c18951 h h0 t _x19 _x6 _x4
  have h2 : ¬ p false 4 6 := fun t => c18928 h h0 t _x6 _x13 _x5
  have h3 : ¬ p false 1 6 := fun t => c18930 h _x6 _x13 t _x19 _x5
  exact c8008 h _x16 h1 h2 h0 _x21 h3 _x3 _x4 _x5 _x13 _x17
theorem c19773 (_x20 : ¬ p false 4 6) (_x2 : p false 0 2) (_x5 : p false 0 5) (_x19 : p false 4 5) (_x1 : p false 0 1) (_x4 : p false 0 4) (_x3 : ¬ p false 0 3) (_x21 : ¬ p false 5 6) (_x17 : ¬ p false 3 5) (_x8 : p false 1 3) (_x13 : p false 2 4) (_x9 : p false 1 4) (_x39 : p true 3 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 3 4 := fun t => c94 h _x5 _x2 _x13 t _x8 h0
  have h2 : ¬ p false 0 6 := fun t => c19772 h t h1 _x5 _x19 _x4 _x3 _x21 _x17 _x13
  have h3 : ¬ p false 2 6 := fun t => c16836 h _x2 _x20 _x39 _x3 h2 _x9 h1 t _x8 _x17 h0 _x4
  have h4 : p false 1 6 := Classical.byContradiction (fun t => c8008 h h1 h3 _x20 h0 _x21 t _x3 _x4 _x5 _x13 _x17)
  exact c18725 h _x5 h1 _x20 _x21 h4 _x1 _x17 _x3 _x13 _x19
theorem c19774 (_x3 : ¬ p false 0 3) (_x36 : p true 2 6) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 5 6 := fun t => c19767 h t _x36 _x30 _x39 _x37
  have h2 : p true 5 6 := Classical.byContradiction (fun t => c21 h h1 t)
  have h3 : ¬ p false 3 5 := fun t => c19759 h t _x36 _x30 _x39 _x37
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h h3 t)
  have h5 : ¬ p false 2 5 := fun t => c19753 h t _x36 _x30 _x39 _x37
  have h6 : p true 2 5 := Classical.byContradiction (fun t => c14 h h5 t)
  have h7 : ¬ p true 1 3 := fun t => c19690 h t _x36 _x30 _x39 _x37
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h7)
  have h9 : ¬ p true 2 4 := fun t => c19645 h t _x36 _x30 _x39 _x37
  have h10 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h9)
  have h11 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h12 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h13 : p true 0 6 := Classical.byContradiction (fun t => c19770 h t _x3 _x36 _x30 _x39 _x37)
  have h14 : ¬ p true 0 4 := fun t => c719 h h13 t _x37 h4 h6 _x36
  have h15 : ¬ p true 4 5 := fun t => c687 h h13 h12 _x37 t h6 _x36
  have h16 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h14)
  have h17 : p false 0 1 := Classical.byContradiction (fun t => c16879 h h14 t)
  have h18 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h15)
  have h19 : p true 4 6 := Classical.byContradiction (fun t => c19771 h t h15 h14 h13 h12 h2 h4 h6 h7 h9 _x36 _x39)
  have h20 : ¬ p true 0 5 := fun t => c689 h t h12 _x37 h19 _x36 h6
  have h21 : ¬ p true 0 2 := fun t => c657 h h12 t h6 h2 h19 _x37
  have h22 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h20)
  have h23 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h21)
  have h24 : ¬ p false 3 4 := fun t => c94 h h22 h23 h10 t h8 h0
  have h25 : ¬ p false 2 3 := fun t => c34 h h22 h17 h8 t h10 h18
  have h26 : ¬ p false 0 6 := fun t => c19772 h t h24 h22 h18 h16 _x3 h1 h3 h10
  have h27 : p false 4 6 := Classical.byContradiction (fun t => c19773 h t h23 h22 h18 h17 h16 _x3 h1 h3 h8 h10 h11 _x39)
  have h28 : ¬ p false 2 6 := fun t => c462 h h22 h23 t h27 h11 h0
  have h29 : ¬ p false 1 6 := fun t => c448 h h22 h23 h10 h27 t h0
  exact c1720 h _x3 h25 h24 h3 h26 h29 h28 h1
theorem c19775 (_x32 : p true 1 6) (_x27 : p true 0 6) (_x33 : p true 2 3) (_x41 : ¬ p true 4 6) (_x25 : ¬ p true 0 4) (_x26 : p true 0 5) (_x23 : p true 0 2) (_x40 : ¬ p true 4 5) (_x38 : p true 3 5) (_x35 : p true 2 5) (_x29 : ¬ p true 1 3) (_x34 : ¬ p true 2 4) (_x39 : p true 3 6) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : ¬ p true 1 2 := fun t => c381 h _x27 _x26 _x38 _x33 t _x32
  have h2 : ¬ p true 0 1 := fun t => c305 h _x23 t _x32 _x39 _x38 _x35
  exact c1309 h h2 h1 _x29 h0 _x25 _x34 _x40 _x41
theorem c19776 (_x40 : ¬ p true 4 5) (_x3 : p false 0 3) (_x42 : p true 5 6) (_x38 : p true 3 5) (_x35 : p true 2 5) (_x29 : ¬ p true 1 3) (_x34 : ¬ p true 2 4) (_x36 : p true 2 6) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 1 5 := fun t => c19482 h t
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h5 : ¬ p false 0 2 := fun t => c96 h _x3 t h3 h4 h0 h2
  have h6 : ¬ p false 0 5 := fun t => c18921 h _x3 h3 h2 h4 t
  have h7 : p true 0 2 := Classical.byContradiction (fun t => c2 h h5 t)
  have h8 : p true 0 5 := Classical.byContradiction (fun t => c5 h h6 t)
  have h9 : ¬ p true 0 4 := fun t => c667 h t h7 _x36 _x42 _x38 _x37
  have h10 : ¬ p true 4 6 := fun t => c663 h h8 h7 _x36 t _x37 _x38
  have h11 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h9)
  have h12 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h10)
  have h13 : ¬ p false 2 3 := fun t => c19012 h h0 _x3 t h11 h4
  have h14 : ¬ p false 0 6 := fun t => c18961 h h12 t h3 _x3 h2
  have h15 : p true 2 3 := Classical.byContradiction (fun t => c12 h h13 t)
  have h16 : p true 0 6 := Classical.byContradiction (fun t => c6 h h14 t)
  have h17 : ¬ p true 1 6 := fun t => c19775 h t h16 h15 h10 h9 h8 h7 _x40 _x38 _x35 _x29 _x34 _x39
  have h18 : p true 1 2 := Classical.byContradiction (fun t => c1289 h t _x29 h1 h17 h9 _x34 _x40 h10)
  have h19 : p true 0 1 := Classical.byContradiction (fun t => c1294 h t _x29 h1 h17 h9 _x34 _x40 h10)
  exact c263 h h16 h19 h18 h15 _x38 _x42
theorem c19777 (_x36 : p true 2 6) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x39 : p true 3 6) : False := by
  have h0 : ¬ p true 2 4 := fun t => c19645 h t _x36 _x30 _x39 _x37
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h0)
  have h2 : ¬ p true 1 3 := fun t => c19690 h t _x36 _x30 _x39 _x37
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h2)
  have h4 : ¬ p false 2 5 := fun t => c19753 h t _x36 _x30 _x39 _x37
  have h5 : p true 2 5 := Classical.byContradiction (fun t => c14 h h4 t)
  have h6 : ¬ p false 3 5 := fun t => c19759 h t _x36 _x30 _x39 _x37
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c17 h h6 t)
  have h8 : ¬ p false 5 6 := fun t => c19767 h t _x36 _x30 _x39 _x37
  have h9 : p true 5 6 := Classical.byContradiction (fun t => c21 h h8 t)
  have h10 : p false 0 3 := Classical.byContradiction (fun t => c19774 h t _x36 _x30 _x39 _x37)
  have h11 : p true 4 5 := Classical.byContradiction (fun t => c19776 h t h10 h9 h7 h5 h2 h0 _x36 _x39 _x37)
  have h12 : ¬ p true 4 6 := fun t => c2332 h _x37 h7 h9 t h11 _x39
  have h13 : ¬ p true 0 6 := fun t => c19765 h t h10 h11 h7 h5 _x36 _x39 _x37
  have h14 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h12)
  have h15 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h13)
  exact c18961 h h14 h15 h1 h10 h3
theorem c19778 (_x25 : ¬ p true 0 4) (_x20 : p false 4 6) (_x6 : p false 0 6) (_x13 : p false 2 4) (_x15 : p false 2 6) (_x9 : p false 1 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 0 5 := fun t => c492 h _x6 t h0 _x9 _x13 _x15
  have h2 : p true 0 5 := Classical.byContradiction (fun t => c5 h h1 t)
  have h3 : ¬ p true 1 3 := fun t => c10284 h h2 t
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h3)
  have h5 : ¬ p false 0 3 := fun t => c230 h _x6 t h4 _x9 _x13 _x15
  have h6 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h7 : p false 0 1 := Classical.byContradiction (fun t => c16879 h _x25 t)
  have h8 : ¬ p false 2 3 := fun t => c17592 h h6 t _x20 h4 _x15
  have h9 : ¬ p false 3 4 := fun t => c18964 h t _x15 h6 _x6 h4
  have h10 : p false 3 6 := Classical.byContradiction (fun t => c13225 h t _x9 h0 h9 _x13 h8 h5 h6 _x15 h7 _x6)
  exact c18965 h h10 _x6 h6 h4 _x13
theorem c19779 (_x2 : p false 0 2) (_x20 : p false 4 6) (_x3 : ¬ p false 0 3) (_x5 : ¬ p false 0 5) (_x6 : p false 0 6) (_x13 : p false 2 4) (_x9 : p false 1 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h2 : ¬ p true 1 3 := fun t => c10284 h h1 t
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h2)
  have h4 : ¬ p false 3 6 := fun t => c210 h _x6 _x2 _x13 _x9 h3 t
  have h5 : ¬ p false 2 3 := fun t => c202 h _x6 _x2 t h3 _x9 _x20
  have h6 : ¬ p false 5 6 := fun t => c442 h _x6 _x2 _x13 _x9 h0 t
  have h7 : p false 2 5 := Classical.byContradiction (fun t => c16318 h _x2 _x5 _x3 h6 h4 h5 _x20 _x6 h0 h3 t)
  exact c450 h _x6 _x2 h7 h0 _x9 _x20
theorem c19780 (_x41 : ¬ p true 4 6) (_x35 : p true 2 5) (_x27 : ¬ p true 0 6) (_x6 : p false 0 6) (_x13 : p false 2 4) (_x40 : p true 4 5) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 1 5 := fun t => c19482 h t
  have h2 : ¬ p true 2 6 := fun t => c19777 h t _x30 _x37 _x39
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h2)
  have h4 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h5 : ¬ p false 0 5 := fun t => c492 h _x6 t h0 h4 _x13 h3
  have h6 : p true 0 5 := Classical.byContradiction (fun t => c5 h h5 t)
  have h7 : ¬ p true 1 3 := fun t => c10284 h h6 t
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h7)
  have h9 : ¬ p false 0 3 := fun t => c230 h _x6 t h8 h4 _x13 h3
  have h10 : p true 0 3 := Classical.byContradiction (fun t => c3 h h9 t)
  have h11 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h12 : p true 0 4 := Classical.byContradiction (fun t => c19778 h t h11 _x6 _x13 h3 h4)
  have h13 : ¬ p false 0 2 := fun t => c19779 h t h11 h9 h5 _x6 _x13 h4
  have h14 : p true 0 2 := Classical.byContradiction (fun t => c2 h h13 t)
  have h15 : ¬ p true 5 6 := fun t => c655 h h12 h14 _x35 t _x39 _x37
  have h16 : p true 0 1 := Classical.byContradiction (fun t => c1394 h t h7 _x30 h1 _x27 h2 _x41 h15)
  have h17 : p true 1 2 := Classical.byContradiction (fun t => c1389 h t h7 _x30 h1 _x27 h2 _x41 h15)
  exact c33 h h10 h16 h17 _x35 _x40 _x37
theorem c19781 (_x35 : p true 2 5) (_x27 : ¬ p true 0 6) (_x6 : p false 0 6) (_x38 : p true 3 5) (_x13 : p false 2 4) (_x40 : p true 4 5) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 2 6 := fun t => c19777 h t _x30 _x37 _x39
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h1)
  have h3 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h4 : ¬ p false 0 5 := fun t => c492 h _x6 t h0 h3 _x13 h2
  have h5 : p true 0 5 := Classical.byContradiction (fun t => c5 h h4 t)
  have h6 : ¬ p true 1 3 := fun t => c10284 h h5 t
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h6)
  have h8 : ¬ p false 0 3 := fun t => c230 h _x6 t h7 h3 _x13 h2
  have h9 : p true 0 3 := Classical.byContradiction (fun t => c3 h h8 t)
  have h10 : p true 4 6 := Classical.byContradiction (fun t => c19780 h t _x35 _x27 _x6 _x13 _x40 _x30 _x39 _x37)
  have h11 : ¬ p true 5 6 := fun t => c2332 h _x37 _x38 t h10 _x40 _x39
  have h12 : ¬ p true 0 2 := fun t => c653 h h9 t _x35 _x40 h10 _x39
  have h13 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h11)
  have h14 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h12)
  exact c442 h _x6 h14 _x13 h3 h0 h13
theorem c19782 (_x41 : p true 4 6) (_x35 : ¬ p true 2 5) (_x6 : p false 0 6) (_x38 : p true 3 5) (_x34 : ¬ p true 2 4) (_x40 : p true 4 5) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 1 5 := fun t => c19482 h t
  have h2 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h3 : ¬ p true 2 6 := fun t => c19777 h t _x30 _x37 _x39
  have h4 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h3)
  have h5 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h6 : ¬ p false 0 4 := fun t => c470 h _x6 t h2 h0 h5 h4
  have h7 : p true 0 4 := Classical.byContradiction (fun t => c4 h h6 t)
  have h8 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h9 : ¬ p false 0 5 := fun t => c492 h _x6 t h0 h2 h8 h4
  have h10 : p true 0 5 := Classical.byContradiction (fun t => c5 h h9 t)
  have h11 : ¬ p true 1 3 := fun t => c10284 h h10 t
  have h12 : ¬ p true 5 6 := fun t => c2332 h _x37 _x38 t _x41 _x40 _x39
  have h13 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h12)
  have h14 : ¬ p false 0 2 := fun t => c442 h _x6 t h8 h2 h0 h13
  have h15 : ¬ p false 0 1 := fun t => c394 h _x6 t h2 h8 h5 h13
  have h16 : p true 0 2 := Classical.byContradiction (fun t => c2 h h14 t)
  have h17 : p true 0 1 := Classical.byContradiction (fun t => c1 h h15 t)
  have h18 : ¬ p true 2 3 := fun t => c631 h h10 h16 t _x39 _x41 _x40
  have h19 : ¬ p true 1 6 := fun t => c541 h h7 h17 t _x39 _x38 _x40
  exact c1187 h h11 _x30 h1 h19 h18 _x34 _x35 h3
theorem c19783 (_x35 : ¬ p true 2 5) (_x6 : p false 0 6) (_x17 : ¬ p false 3 5) (_x34 : ¬ p true 2 4) (_x40 : p true 4 5) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 1 5 := fun t => c19482 h t
  have h2 : ¬ p true 2 6 := fun t => c19777 h t _x30 _x37 _x39
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h2)
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h5 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h6 : ¬ p false 0 5 := fun t => c492 h _x6 t h0 h5 h4 h3
  have h7 : p true 0 5 := Classical.byContradiction (fun t => c5 h h6 t)
  have h8 : ¬ p true 1 3 := fun t => c10284 h h7 t
  have h9 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h8)
  have h10 : ¬ p false 0 3 := fun t => c230 h _x6 t h9 h5 h4 h3
  have h11 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h12 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h13 : ¬ p false 0 4 := fun t => c470 h _x6 t h5 h0 h12 h3
  have h14 : p true 0 4 := Classical.byContradiction (fun t => c4 h h13 t)
  have h15 : ¬ p true 4 6 := fun t => c19782 h t _x35 _x6 h11 _x34 _x40 _x30 _x39 _x37
  have h16 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h15)
  have h17 : ¬ p false 0 2 := fun t => c19779 h t h16 h10 h6 _x6 h4 h5
  have h18 : ¬ p false 0 1 := fun t => c406 h _x6 t h0 h12 h4 h16
  have h19 : ¬ p false 3 6 := fun t => c822 h h0 h9 t h16 h4 h12
  have h20 : ¬ p false 3 4 := fun t => c808 h h0 h9 t h16 h3 h12
  have h21 : p true 0 2 := Classical.byContradiction (fun t => c2 h h17 t)
  have h22 : p true 0 1 := Classical.byContradiction (fun t => c1 h h18 t)
  have h23 : p false 2 3 := Classical.byContradiction (fun t => c982 h h18 h17 h13 h6 t h20 _x17 h19)
  have h24 : ¬ p true 1 6 := fun t => c541 h h14 h22 t _x39 h11 _x40
  have h25 : ¬ p false 5 6 := fun t => c796 h h5 h9 h23 h12 t h16
  have h26 : p true 2 3 := Classical.byContradiction (fun t => c1187 h h8 _x30 h1 h24 t _x34 _x35 h2)
  have h27 : p true 5 6 := Classical.byContradiction (fun t => c21 h h25 t)
  exact c633 h h14 h21 h26 _x39 h27 _x40
theorem c19784 (_x6 : p false 0 6) (_x17 : ¬ p false 3 5) (_x34 : ¬ p true 2 4) (_x40 : p true 4 5) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h3 : ¬ p true 2 6 := fun t => c19777 h t _x30 _x37 _x39
  have h4 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h3)
  have h5 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h6 : ¬ p false 0 5 := fun t => c492 h _x6 t h0 h5 h2 h4
  have h7 : p true 0 5 := Classical.byContradiction (fun t => c5 h h6 t)
  have h8 : ¬ p true 1 3 := fun t => c10284 h h7 t
  have h9 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h8)
  have h10 : ¬ p false 0 3 := fun t => c230 h _x6 t h9 h5 h2 h4
  have h11 : p true 2 5 := Classical.byContradiction (fun t => c19783 h t _x6 _x17 _x34 _x40 _x30 _x39 _x37)
  have h12 : p true 0 6 := Classical.byContradiction (fun t => c19781 h h11 t _x6 h1 h2 _x40 _x30 _x39 _x37)
  have h13 : ¬ p true 0 2 := fun t => c651 h h12 t h11 _x40 _x37 _x39
  have h14 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h13)
  have h15 : ¬ p false 5 6 := fun t => c442 h _x6 h14 h2 h5 h0 t
  have h16 : ¬ p false 4 6 := fun t => c19779 h h14 t h10 h6 _x6 h2 h5
  have h17 : p true 5 6 := Classical.byContradiction (fun t => c21 h h15 t)
  have h18 : p true 4 6 := Classical.byContradiction (fun t => c20 h h16 t)
  exact c2332 h _x37 h1 h17 h18 _x40 _x39
theorem c19785 (_x33 : ¬ p true 2 3) (_x23 : ¬ p true 0 2) (_x24 : p true 0 3) (_x41 : p true 4 6) (_x29 : ¬ p true 1 3) (_x38 : p true 3 5) (_x34 : ¬ p true 2 4) (_x40 : p true 4 5) (_x36 : ¬ p true 2 6) (_x30 : ¬ p true 1 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : p true 1 6 := Classical.byContradiction (fun t => c1190 h _x29 _x30 h0 t _x23 _x33 _x34 _x36)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1210 h t _x29 _x30 h0 _x23 _x33 _x34 _x36)
  exact c545 h _x24 h2 h1 _x41 _x40 _x38
theorem c19786 (_x23 : ¬ p true 0 2) (_x24 : p true 0 3) (_x41 : p true 4 6) (_x29 : ¬ p true 1 3) (_x27 : p true 0 6) (_x38 : p true 3 5) (_x34 : ¬ p true 2 4) (_x40 : p true 4 5) (_x36 : ¬ p true 2 6) (_x30 : ¬ p true 1 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c19785 h t _x23 _x24 _x41 _x29 _x38 _x34 _x40 _x36 _x30)
  have h2 : ¬ p true 2 5 := fun t => c675 h _x27 _x24 h1 t _x40 _x41
  have h3 : p true 1 6 := Classical.byContradiction (fun t => c1188 h _x29 _x30 h0 t _x23 _x34 h2 _x36)
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1208 h t _x29 _x30 h0 _x23 _x34 h2 _x36)
  exact c545 h _x24 h4 h3 _x41 _x40 _x38
theorem c19787 (_x24 : p true 0 3) (_x41 : p true 4 6) (_x17 : ¬ p false 3 5) (_x34 : ¬ p true 2 4) (_x40 : p true 4 5) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : ¬ p false 0 6 := fun t => c19784 h t _x17 _x34 _x40 _x30 _x39 _x37
  have h2 : ¬ p true 1 3 := fun t => c6727 h _x17 h1 t
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c6 h h1 t)
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h5 : ¬ p true 2 6 := fun t => c19777 h t _x30 _x37 _x39
  have h6 : p true 0 2 := Classical.byContradiction (fun t => c19786 h t _x24 _x41 h2 h3 h4 _x34 _x40 h5 _x30)
  have h7 : ¬ p true 2 5 := fun t => c651 h h3 h6 t _x40 _x37 _x39
  have h8 : ¬ p true 2 3 := fun t => c627 h h3 h6 t h4 _x40 _x41
  have h9 : ¬ p true 0 1 := fun t => c16840 h _x40 h7 h6 h0 _x41 h5 _x39 _x24 h2 h4 h3 t
  exact c1207 h h9 h2 _x30 h0 h8 _x34 h7 h5
theorem c19788 (_x41 : p true 4 6) (_x17 : ¬ p false 3 5) (_x34 : ¬ p true 2 4) (_x40 : p true 4 5) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 1 5 := fun t => c19482 h t
  have h2 : ¬ p false 0 6 := fun t => c19784 h t _x17 _x34 _x40 _x30 _x39 _x37
  have h3 : ¬ p true 1 3 := fun t => c6727 h _x17 h2 t
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h3)
  have h5 : p true 0 6 := Classical.byContradiction (fun t => c6 h h2 t)
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h7 : ¬ p true 2 6 := fun t => c19777 h t _x30 _x37 _x39
  have h8 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h7)
  have h9 : ¬ p true 5 6 := fun t => c2332 h _x37 h6 t _x41 _x40 _x39
  have h10 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h9)
  have h11 : ¬ p true 0 3 := fun t => c19787 h t _x41 _x17 _x34 _x40 _x30 _x39 _x37
  have h12 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h11)
  have h13 : ¬ p false 0 5 := fun t => c18940 h h12 h10 h8 h4 t
  have h14 : ¬ p false 0 2 := fun t => c344 h h12 t h8 h10 h0 h4
  have h15 : p true 0 5 := Classical.byContradiction (fun t => c5 h h13 t)
  have h16 : p true 0 2 := Classical.byContradiction (fun t => c2 h h14 t)
  have h17 : ¬ p true 2 3 := fun t => c631 h h15 h16 t _x39 _x41 _x40
  have h18 : ¬ p true 2 5 := fun t => c651 h h5 h16 t _x40 _x37 _x39
  have h19 : p true 1 6 := Classical.byContradiction (fun t => c1187 h h3 _x30 h1 t h17 _x34 h18 h7)
  have h20 : p true 0 1 := Classical.byContradiction (fun t => c1207 h t h3 _x30 h1 h17 _x34 h18 h7)
  exact c539 h h15 h20 h19 _x39 _x37 _x40
theorem c19789 (_x3 : p false 0 3) (_x23 : p true 0 2) (_x17 : ¬ p false 3 5) (_x34 : ¬ p true 2 4) (_x40 : p true 4 5) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 1 5 := fun t => c19482 h t
  have h2 : ¬ p true 4 6 := fun t => c19788 h t _x17 _x34 _x40 _x30 _x39 _x37
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h2)
  have h4 : ¬ p false 0 6 := fun t => c19784 h t _x17 _x34 _x40 _x30 _x39 _x37
  have h5 : ¬ p true 1 3 := fun t => c6727 h _x17 h4 t
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h5)
  have h7 : ¬ p true 2 6 := fun t => c19777 h t _x30 _x37 _x39
  have h8 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h7)
  have h9 : p true 0 6 := Classical.byContradiction (fun t => c6 h h4 t)
  have h10 : ¬ p true 2 5 := fun t => c651 h h9 _x23 t _x40 _x37 _x39
  have h11 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h10)
  have h12 : ¬ p false 3 4 := fun t => c808 h h0 h6 t h3 h8 h11
  have h13 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h14 : ¬ p false 3 6 := fun t => c822 h h0 h6 t h3 h13 h11
  have h15 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h16 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h17 : ¬ p false 0 2 := fun t => c224 h _x3 t h8 h3 h16 h6
  have h18 : ¬ p false 0 4 := fun t => c19009 h h3 _x3 h8 t h6
  have h19 : ¬ p false 0 5 := fun t => c110 h t _x3 h6 h16 h13 h11
  have h20 : p true 0 4 := Classical.byContradiction (fun t => c4 h h18 t)
  have h21 : p false 2 3 := Classical.byContradiction (fun t => c962 h h17 h18 h19 h4 t h12 _x17 h14)
  have h22 : ¬ p false 5 6 := fun t => c796 h h16 h6 h21 h11 t h3
  have h23 : ¬ p false 0 1 := fun t => c174 h _x3 t h16 h3 h8 h21
  have h24 : p true 5 6 := Classical.byContradiction (fun t => c21 h h22 t)
  have h25 : p true 0 1 := Classical.byContradiction (fun t => c1 h h23 t)
  have h26 : ¬ p true 2 3 := fun t => c633 h h20 _x23 t _x39 h24 _x40
  have h27 : ¬ p true 1 6 := fun t => c547 h h20 h25 t h24 h15 _x37
  exact c1187 h h5 _x30 h1 h27 h26 _x34 h10 h7
theorem c19790 (_x33 : ¬ p true 2 3) (_x22 : p true 0 1) (_x24 : p true 0 3) (_x35 : ¬ p true 2 5) (_x20 : p false 4 6) (_x29 : ¬ p true 1 3) (_x34 : ¬ p true 2 4) (_x40 : p true 4 5) (_x36 : ¬ p true 2 6) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h4 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h5 : p true 1 6 := Classical.byContradiction (fun t => c1187 h _x29 _x30 h0 t _x33 _x34 _x35 _x36)
  have h6 : ¬ p false 5 6 := fun t => c796 h h3 h2 h4 h1 t _x20
  have h7 : ¬ p true 5 6 := fun t => c549 h _x24 _x22 h5 t _x40 _x37
  exact c21 h h6 h7
theorem c19791 (_x32 : p true 1 6) (_x42 : ¬ p true 5 6) (_x22 : p true 0 1) (_x35 : ¬ p true 2 5) (_x17 : ¬ p false 3 5) (_x34 : ¬ p true 2 4) (_x40 : p true 4 5) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : ¬ p true 4 6 := fun t => c19788 h t _x17 _x34 _x40 _x30 _x39 _x37
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : ¬ p true 0 5 := fun t => c539 h t _x22 _x32 _x39 _x37 _x40
  have h4 : ¬ p true 0 4 := fun t => c541 h t _x22 _x32 _x39 h2 _x40
  exact c1805 h h4 _x30 _x34 h1 h3 h0 _x35 _x42
theorem c19792 (_x22 : p true 0 1) (_x23 : p true 0 2) (_x17 : ¬ p false 3 5) (_x34 : ¬ p true 2 4) (_x40 : p true 4 5) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 0 3 := fun t => c19789 h t _x23 _x17 _x34 _x40 _x30 _x39 _x37
  have h2 : p true 0 3 := Classical.byContradiction (fun t => c3 h h1 t)
  have h3 : ¬ p true 4 6 := fun t => c19788 h t _x17 _x34 _x40 _x30 _x39 _x37
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h3)
  have h5 : ¬ p false 0 6 := fun t => c19784 h t _x17 _x34 _x40 _x30 _x39 _x37
  have h6 : ¬ p true 1 3 := fun t => c6727 h _x17 h5 t
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h6)
  have h8 : ¬ p true 2 6 := fun t => c19777 h t _x30 _x37 _x39
  have h9 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h8)
  have h10 : p true 0 6 := Classical.byContradiction (fun t => c6 h h5 t)
  have h11 : ¬ p true 2 5 := fun t => c651 h h10 _x23 t _x40 _x37 _x39
  have h12 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h11)
  have h13 : ¬ p false 3 4 := fun t => c808 h h0 h7 t h4 h9 h12
  have h14 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h15 : ¬ p false 3 6 := fun t => c822 h h0 h7 t h4 h14 h12
  have h16 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h17 : p true 2 3 := Classical.byContradiction (fun t => c19790 h t _x22 h2 h11 h4 h6 _x34 _x40 h8 _x30 _x37)
  have h18 : ¬ p true 5 6 := fun t => c623 h h10 _x23 h17 _x37 _x40 t
  have h19 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h18)
  have h20 : ¬ p false 2 3 := fun t => c796 h h16 h7 t h12 h19 h4
  have h21 : ¬ p true 1 6 := fun t => c19791 h t h18 _x22 h11 _x17 _x34 _x40 _x30 _x39 _x37
  have h22 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h21)
  have h23 : p false 0 1 := Classical.byContradiction (fun t => c14696 h t h0 h16 h13 h22 h20 h4 h15 h12 _x17 h19 h9 h14)
  have h24 : ¬ p false 0 2 := fun t => c416 h t h23 h0 h19 h4 h14
  have h25 : ¬ p false 0 5 := fun t => c396 h t h23 h16 h14 h9 h19
  exact c19708 h h19 h20 h24 h25 _x17 h22 h23 h12 h7 h14 h16
theorem c19793 (_x23 : p true 0 2) (_x17 : ¬ p false 3 5) (_x34 : ¬ p true 2 4) (_x40 : p true 4 5) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : ¬ p true 4 6 := fun t => c19788 h t _x17 _x34 _x40 _x30 _x39 _x37
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h2)
  have h4 : ¬ p false 0 6 := fun t => c19784 h t _x17 _x34 _x40 _x30 _x39 _x37
  have h5 : ¬ p true 1 3 := fun t => c6727 h _x17 h4 t
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h5)
  have h7 : p true 0 6 := Classical.byContradiction (fun t => c6 h h4 t)
  have h8 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h9 : ¬ p true 2 6 := fun t => c19777 h t _x30 _x37 _x39
  have h10 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h9)
  have h11 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h12 : ¬ p true 2 5 := fun t => c651 h h7 _x23 t _x40 _x37 _x39
  have h13 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h12)
  have h14 : ¬ p false 3 4 := fun t => c808 h h1 h6 t h3 h10 h13
  have h15 : ¬ p true 0 1 := fun t => c19792 h t _x23 _x17 _x34 _x40 _x30 _x39 _x37
  have h16 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h15)
  have h17 : p true 2 3 := Classical.byContradiction (fun t => c1207 h h15 h5 _x30 h0 t _x34 h12 h9)
  have h18 : ¬ p false 0 4 := fun t => c408 h t h16 h1 h13 h10 h3
  have h19 : ¬ p false 0 5 := fun t => c402 h t h16 h11 h3 h10 h13
  have h20 : ¬ p true 5 6 := fun t => c623 h h7 _x23 h17 _x37 _x40 t
  have h21 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h20)
  have h22 : ¬ p false 2 3 := fun t => c796 h h11 h6 t h13 h21 h3
  have h23 : ¬ p false 0 2 := fun t => c416 h t h16 h1 h21 h3 h8
  exact c14703 h h13 h23 h18 h14 h22 h19 h16 _x17 h21 h8 h11 h6
theorem c19794 (_x35 : ¬ p true 2 5) (_x17 : ¬ p false 3 5) (_x34 : ¬ p true 2 4) (_x40 : p true 4 5) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 1 5 := fun t => c19482 h t
  have h2 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h3 : ¬ p true 4 6 := fun t => c19788 h t _x17 _x34 _x40 _x30 _x39 _x37
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h3)
  have h5 : ¬ p true 2 6 := fun t => c19777 h t _x30 _x37 _x39
  have h6 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h5)
  have h7 : ¬ p true 0 2 := fun t => c19793 h t _x17 _x34 _x40 _x30 _x39 _x37
  have h8 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h7)
  have h9 : ¬ p false 0 5 := fun t => c462 h t h8 h6 h4 h2 h0
  have h10 : p true 0 5 := Classical.byContradiction (fun t => c5 h h9 t)
  have h11 : ¬ p false 0 6 := fun t => c19784 h t _x17 _x34 _x40 _x30 _x39 _x37
  have h12 : ¬ p true 1 3 := fun t => c6727 h _x17 h11 t
  have h13 : p true 1 6 := Classical.byContradiction (fun t => c1188 h h12 _x30 h1 t h7 _x34 _x35 h5)
  have h14 : p true 0 1 := Classical.byContradiction (fun t => c1208 h t h12 _x30 h1 h7 _x34 _x35 h5)
  exact c539 h h10 h14 h13 _x39 _x37 _x40
theorem c19795 (_x22 : p true 0 1) (_x17 : ¬ p false 3 5) (_x34 : ¬ p true 2 4) (_x40 : p true 4 5) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : ¬ p true 2 6 := fun t => c19777 h t _x30 _x37 _x39
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h2)
  have h4 : ¬ p true 0 2 := fun t => c19793 h t _x17 _x34 _x40 _x30 _x39 _x37
  have h5 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h4)
  have h6 : ¬ p true 4 6 := fun t => c19788 h t _x17 _x34 _x40 _x30 _x39 _x37
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h6)
  have h8 : ¬ p false 0 6 := fun t => c19784 h t _x17 _x34 _x40 _x30 _x39 _x37
  have h9 : p true 0 6 := Classical.byContradiction (fun t => c6 h h8 t)
  have h10 : ¬ p true 1 3 := fun t => c6727 h _x17 h8 t
  have h11 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h12 : p true 2 5 := Classical.byContradiction (fun t => c19794 h t _x17 _x34 _x40 _x30 _x39 _x37)
  have h13 : p false 0 1 := Classical.byContradiction (fun t => c17116 h _x40 h2 h4 h0 h10 h11 h12 h9 _x39 t)
  have h14 : ¬ p false 4 5 := fun t => c412 h h5 h13 h1 t h7 h3
  have h15 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h10)
  have h16 : ¬ p false 3 4 := fun t => c160 h h5 h13 h15 t h7 h3
  have h17 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h18 : ¬ p false 0 5 := fun t => c462 h t h5 h3 h7 h17 h1
  have h19 : p true 0 5 := Classical.byContradiction (fun t => c5 h h18 t)
  have h20 : ¬ p false 0 3 := fun t => c224 h t h5 h3 h7 h17 h15
  have h21 : ¬ p true 1 6 := fun t => c539 h h19 _x22 t _x39 _x37 _x40
  have h22 : p true 2 3 := Classical.byContradiction (fun t => c1190 h h10 _x30 h0 h21 h4 t _x34 h2)
  have h23 : ¬ p true 0 4 := fun t => c723 h h9 t _x40 h12 h22 _x39
  have h24 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h23)
  have h25 : ¬ p false 2 5 := fun t => c16838 h h5 h7 h2 _x39 h17 _x37 h3 h10 h11 h9 h1 t h23 _x22
  exact c17980 h h24 h18 h16 h7 h17 h20 h25 h5 h15 h3 h14
theorem c19796 (_x17 : ¬ p false 3 5) (_x34 : ¬ p true 2 4) (_x40 : p true 4 5) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : ¬ p true 2 6 := fun t => c19777 h t _x30 _x37 _x39
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h2)
  have h4 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h6 : ¬ p false 0 6 := fun t => c19784 h t _x17 _x34 _x40 _x30 _x39 _x37
  have h7 : p true 0 6 := Classical.byContradiction (fun t => c6 h h6 t)
  have h8 : ¬ p true 1 3 := fun t => c6727 h _x17 h6 t
  have h9 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h8)
  have h10 : ¬ p true 4 6 := fun t => c19788 h t _x17 _x34 _x40 _x30 _x39 _x37
  have h11 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h10)
  have h12 : ¬ p true 0 2 := fun t => c19793 h t _x17 _x34 _x40 _x30 _x39 _x37
  have h13 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h12)
  have h14 : ¬ p false 0 3 := fun t => c224 h t h13 h3 h11 h4 h9
  have h15 : ¬ p false 0 5 := fun t => c462 h t h13 h3 h11 h4 h1
  have h16 : p true 2 5 := Classical.byContradiction (fun t => c19794 h t _x17 _x34 _x40 _x30 _x39 _x37)
  have h17 : p false 0 1 := Classical.byContradiction (fun t => c17116 h _x40 h2 h12 h0 h8 h5 h16 h7 _x39 t)
  have h18 : ¬ p false 3 4 := fun t => c160 h h13 h17 h9 t h11 h3
  have h19 : ¬ p false 4 5 := fun t => c412 h h13 h17 h1 t h11 h3
  have h20 : ¬ p true 0 1 := fun t => c19795 h t _x17 _x34 _x40 _x30 _x39 _x37
  have h21 : p true 2 3 := Classical.byContradiction (fun t => c1210 h h20 h8 _x30 h0 h12 t _x34 h2)
  have h22 : ¬ p true 0 4 := fun t => c723 h h7 t _x40 h16 h21 _x39
  have h23 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h22)
  have h24 : ¬ p false 2 5 := fun t => c408 h h23 h17 h1 t h3 h11
  exact c17980 h h23 h15 h18 h11 h4 h14 h24 h13 h9 h3 h19
theorem c19797 (_x27 : p true 0 6) (_x19 : ¬ p false 4 5) (_x5 : ¬ p false 0 5) (_x33 : p true 2 3) (_x8 : p false 1 3) (_x16 : ¬ p false 3 4) (_x35 : p true 2 5) (_x3 : ¬ p false 0 3) (_x2 : p false 0 2) (_x17 : p false 3 5) (_x40 : p true 4 5) (_x15 : p false 2 6) (_x9 : p false 1 4) (_x39 : p true 3 6) : False := by
  have h0 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h1 : ¬ p true 4 6 := fun t => c675 h _x27 h0 _x33 _x35 _x40 t
  have h2 : ¬ p true 0 4 := fun t => c723 h _x27 t _x40 _x35 _x33 _x39
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h1)
  have h4 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h2)
  have h5 : ¬ p false 2 5 := fun t => c812 h _x9 _x8 _x17 t _x15 h3
  exact c17980 h h4 _x5 _x16 h3 _x9 _x3 h5 _x2 _x8 _x15 _x19
theorem c19798 (_x29 : ¬ p true 1 3) (_x22 : ¬ p true 0 1) (_x35 : p true 2 5) (_x23 : ¬ p true 0 2) (_x17 : p false 3 5) (_x34 : ¬ p true 2 4) (_x40 : p true 4 5) (_x36 : ¬ p true 2 6) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h4 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h5 : ¬ p false 3 4 := fun t => c64 h h3 h4 h1 _x17 t h2
  have h6 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h7 : ¬ p false 0 3 := fun t => c92 h t h3 h2 h6 h1 _x17
  have h8 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h9 : ¬ p false 3 6 := fun t => c832 h h1 h6 h2 h8 t _x17
  have h10 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h11 : p true 2 3 := Classical.byContradiction (fun t => c1210 h _x22 _x29 _x30 h0 _x23 t _x34 _x36)
  have h12 : ¬ p false 5 6 := fun t => c816 h h6 h10 _x17 t h8 h2
  have h13 : ¬ p false 0 5 := fun t => c90 h t h3 h2 h6 h10 _x17
  have h14 : ¬ p false 4 5 := fun t => c44 h h3 h4 h10 _x17 t h2
  have h15 : ¬ p true 0 6 := fun t => c19797 h t h14 h13 h11 h10 h5 _x35 h7 h3 _x17 _x40 h8 h6 _x39
  have h16 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h15)
  have h17 : ¬ p false 2 3 := fun t => c290 h h16 h4 h1 _x17 t h8
  have h18 : ¬ p false 2 5 := fun t => c278 h h16 h4 h10 _x17 t h8
  exact c1668 h h7 h17 h5 h9 h13 h18 h14 h12
theorem c19799 (_x22 : ¬ p true 0 1) (_x35 : p true 2 5) (_x23 : ¬ p true 0 2) (_x17 : p false 3 5) (_x34 : ¬ p true 2 4) (_x40 : p true 4 5) (_x36 : ¬ p true 2 6) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h4 : ¬ p false 0 3 := fun t => c92 h t h3 h2 h1 h0 _x17
  have h5 : p true 0 3 := Classical.byContradiction (fun t => c3 h h4 t)
  have h6 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h7 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h8 : p true 1 3 := Classical.byContradiction (fun t => c19798 h t _x22 _x35 _x23 _x17 _x34 _x40 _x36 _x30 _x39)
  have h9 : ¬ p true 0 5 := fun t => c10284 h t h8
  have h10 : p true 0 6 := Classical.byContradiction (fun t => c10884 h _x34 t h8)
  have h11 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h9)
  have h12 : ¬ p false 2 3 := fun t => c46 h h11 h7 h1 h2 t _x17
  have h13 : ¬ p false 4 6 := fun t => c462 h h11 h3 h6 t h1 h0
  have h14 : p true 2 3 := Classical.byContradiction (fun t => c12 h h12 t)
  have h15 : p true 4 6 := Classical.byContradiction (fun t => c20 h h13 t)
  exact c675 h h10 h5 h14 _x35 _x40 h15
theorem c19800 (_x29 : p true 1 3) (_x28 : ¬ p true 1 2) (_x22 : p true 0 1) (_x23 : ¬ p true 0 2) (_x34 : ¬ p true 2 4) (_x40 : p true 4 5) (_x36 : ¬ p true 2 6) (_x9 : p false 1 4) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h4 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h5 : p true 0 6 := Classical.byContradiction (fun t => c10884 h _x34 t _x29)
  have h6 : ¬ p true 5 6 := fun t => c503 h h5 _x22 _x29 _x37 _x40 t
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h4)
  have h8 : p true 3 5 := Classical.byContradiction (fun t => c1550 h _x23 _x28 _x34 _x36 h4 h0 t h6)
  have h9 : ¬ p false 4 6 := fun t => c462 h h7 h2 h3 t _x9 h1
  have h10 : ¬ p true 4 6 := fun t => c507 h h5 _x22 _x29 h8 _x40 t
  exact c20 h h9 h10
theorem c19801 (_x35 : p true 2 5) (_x23 : ¬ p true 0 2) (_x34 : ¬ p true 2 4) (_x40 : p true 4 5) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c19796 h t _x34 _x40 _x30 _x39 _x37)
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h5 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h6 : ¬ p false 0 3 := fun t => c92 h t h5 h4 h2 h1 h3
  have h7 : p true 0 3 := Classical.byContradiction (fun t => c3 h h6 t)
  have h8 : ¬ p true 2 6 := fun t => c19777 h t _x30 _x37 _x39
  have h9 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h8)
  have h10 : ¬ p false 3 6 := fun t => c832 h h1 h2 h4 h9 t h3
  have h11 : p true 0 1 := Classical.byContradiction (fun t => c19799 h t _x35 _x23 h3 _x34 _x40 h8 _x30 _x39)
  have h12 : ¬ p true 1 2 := fun t => c33 h h7 h11 t _x35 _x40 _x37
  have h13 : ¬ p true 1 3 := fun t => c19800 h t h12 h11 _x23 _x34 _x40 h8 h2 _x37
  have h14 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h13)
  have h15 : ¬ p false 5 6 := fun t => c816 h h2 h14 h3 t h9 h4
  have h16 : ¬ p false 0 5 := fun t => c90 h t h5 h4 h2 h14 h3
  have h17 : p true 5 6 := Classical.byContradiction (fun t => c21 h h15 t)
  have h18 : ¬ p true 1 6 := fun t => c549 h h7 h11 t h17 _x40 _x37
  have h19 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h18)
  have h20 : p true 2 3 := Classical.byContradiction (fun t => c1190 h h13 _x30 h0 h18 _x23 t _x34 h8)
  have h21 : ¬ p false 4 5 := fun t => c814 h h19 h14 h3 t h4 h9
  have h22 : ¬ p false 3 4 := fun t => c856 h h19 h1 h3 t h4 h9
  have h23 : ¬ p true 0 6 := fun t => c19797 h t h21 h16 h20 h14 h22 _x35 h6 h5 h3 _x40 h9 h2 _x39
  have h24 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h23)
  have h25 : ¬ p false 2 5 := fun t => c334 h h24 h5 t h3 h14 h19
  have h26 : ¬ p false 2 3 := fun t => c326 h h24 h5 t h3 h1 h19
  exact c1668 h h6 h26 h22 h10 h16 h25 h21 h15
theorem c19802 (_x29 : ¬ p true 1 3) (_x22 : p true 0 1) (_x35 : ¬ p true 2 5) (_x23 : ¬ p true 0 2) (_x17 : p false 3 5) (_x34 : ¬ p true 2 4) (_x40 : p true 4 5) (_x36 : ¬ p true 2 6) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 1 5 := fun t => c19482 h t
  have h2 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h4 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h5 : ¬ p false 0 3 := fun t => c92 h t h4 h3 h2 h0 _x17
  have h6 : p true 0 3 := Classical.byContradiction (fun t => c3 h h5 t)
  have h7 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h9 : p true 1 6 := Classical.byContradiction (fun t => c1188 h _x29 _x30 h1 t _x23 _x34 _x35 _x36)
  have h10 : ¬ p false 5 6 := fun t => c816 h h2 h8 _x17 t h7 h3
  have h11 : ¬ p true 5 6 := fun t => c549 h h6 _x22 h9 t _x40 _x37
  exact c21 h h10 h11
theorem c19803 (_x22 : p true 0 1) (_x35 : ¬ p true 2 5) (_x23 : ¬ p true 0 2) (_x17 : p false 3 5) (_x34 : ¬ p true 2 4) (_x40 : p true 4 5) (_x36 : ¬ p true 2 6) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 1 5 := fun t => c19482 h t
  have h2 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h4 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h5 : ¬ p false 0 3 := fun t => c92 h t h4 h3 h2 h0 _x17
  have h6 : p true 0 3 := Classical.byContradiction (fun t => c3 h h5 t)
  have h7 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h8 : p true 1 3 := Classical.byContradiction (fun t => c19802 h t _x22 _x35 _x23 _x17 _x34 _x40 _x36 _x30 _x37)
  have h9 : ¬ p true 0 5 := fun t => c10284 h t h8
  have h10 : p true 0 6 := Classical.byContradiction (fun t => c10884 h _x34 t h8)
  have h11 : ¬ p true 5 6 := fun t => c503 h h10 _x22 h8 _x37 _x40 t
  have h12 : p true 1 2 := Classical.byContradiction (fun t => c19800 h h8 t _x22 _x23 _x34 _x40 _x36 h2 _x37)
  have h13 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h9)
  have h14 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h11)
  have h15 : ¬ p false 0 4 := fun t => c18913 h h14 h7 h13 t h2
  have h16 : ¬ p false 4 6 := fun t => c462 h h13 h4 h7 t h2 h0
  have h17 : ¬ p false 1 6 := fun t => c444 h h13 h4 h3 h2 t h14
  have h18 : p true 0 4 := Classical.byContradiction (fun t => c4 h h15 t)
  have h19 : p true 4 6 := Classical.byContradiction (fun t => c20 h h16 t)
  have h20 : p true 1 6 := Classical.byContradiction (fun t => c11 h h17 t)
  exact c10828 h h20 h11 h18 h6 h1 _x37 _x36 h12 _x22 h19 _x34 h9
theorem c19804 (_x23 : ¬ p true 0 2) (_x34 : ¬ p true 2 4) (_x40 : p true 4 5) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 1 5 := fun t => c19482 h t
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c19796 h t _x34 _x40 _x30 _x39 _x37)
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h4 : ¬ p true 2 6 := fun t => c19777 h t _x30 _x37 _x39
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h4)
  have h6 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h7 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h8 : ¬ p false 0 3 := fun t => c92 h t h7 h3 h6 h0 h2
  have h9 : p true 0 3 := Classical.byContradiction (fun t => c3 h h8 t)
  have h10 : ¬ p true 2 5 := fun t => c19801 h t _x23 _x34 _x40 _x30 _x39 _x37
  have h11 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h10)
  have h12 : ¬ p true 0 1 := fun t => c19803 h t h10 _x23 h2 _x34 _x40 h4 _x30 _x37
  have h13 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h12)
  have h14 : p true 1 3 := Classical.byContradiction (fun t => c1208 h h12 t _x30 h1 _x23 _x34 h10 h4)
  have h15 : p true 1 6 := Classical.byContradiction (fun t => c1193 h h12 _x30 h1 t _x23 _x34 h10 h4)
  have h16 : ¬ p false 0 4 := fun t => c19662 h h13 t h11 h7 h14 h3 h6 _x39 _x37
  have h17 : ¬ p true 0 5 := fun t => c10284 h t h14
  have h18 : p true 0 4 := Classical.byContradiction (fun t => c4 h h16 t)
  have h19 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h17)
  have h20 : ¬ p true 5 6 := fun t => c561 h h18 h9 h14 h15 t _x40
  have h21 : ¬ p false 5 6 := fun t => c396 h h19 h13 h6 h3 h5 t
  exact c21 h h21 h20
theorem c19805 (_x29 : p true 1 3) (_x1 : p false 0 1) (_x23 : p true 0 2) (_x17 : p false 3 5) (_x34 : ¬ p true 2 4) (_x40 : p true 4 5) (_x15 : p false 2 6) (_x9 : p false 1 4) (_x37 : p true 3 4) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c10884 h _x34 t _x29)
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h4 : ¬ p false 2 3 := fun t => c46 h h3 _x1 _x9 h0 t _x17
  have h5 : ¬ p false 5 6 := fun t => c396 h h3 _x1 _x9 h0 _x15 t
  have h6 : p true 2 3 := Classical.byContradiction (fun t => c12 h h4 t)
  have h7 : p true 5 6 := Classical.byContradiction (fun t => c21 h h5 t)
  exact c623 h h2 _x23 h6 _x37 _x40 h7
theorem c19806 (_x22 : ¬ p true 0 1) (_x35 : ¬ p true 2 5) (_x34 : ¬ p true 2 4) (_x40 : p true 4 5) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c19804 h t _x34 _x40 _x30 _x39 _x37)
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c19796 h t _x34 _x40 _x30 _x39 _x37)
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h5 : ¬ p true 2 6 := fun t => c19777 h t _x30 _x37 _x39
  have h6 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h5)
  have h7 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h8 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h9 : ¬ p true 1 3 := fun t => c19805 h t h8 h2 h3 _x34 _x40 h6 h7 _x37
  have h10 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h9)
  have h11 : p true 2 3 := Classical.byContradiction (fun t => c1207 h _x22 h9 _x30 h0 t _x34 _x35 h5)
  have h12 : ¬ p false 5 6 := fun t => c816 h h7 h10 h3 t h6 h4
  have h13 : ¬ p false 0 4 := fun t => c42 h t h8 h10 h3 h1 h4
  have h14 : p true 5 6 := Classical.byContradiction (fun t => c21 h h12 t)
  have h15 : p true 0 4 := Classical.byContradiction (fun t => c4 h h13 t)
  exact c633 h h15 h2 h11 _x39 h14 _x40
theorem c19807 (_x1 : p false 0 1) (_x29 : ¬ p true 1 3) (_x22 : p true 0 1) (_x35 : ¬ p true 2 5) (_x23 : p true 0 2) (_x17 : p false 3 5) (_x34 : ¬ p true 2 4) (_x40 : p true 4 5) (_x36 : ¬ p true 2 6) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h2 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h5 : ¬ p false 5 6 := fun t => c816 h h2 h4 _x17 t h3 h1
  have h6 : p true 5 6 := Classical.byContradiction (fun t => c21 h h5 t)
  have h7 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h8 : ¬ p false 0 3 := fun t => c48 h t _x1 h2 h1 h7 _x17
  have h9 : ¬ p false 0 6 := fun t => c278 h t _x1 h4 _x17 h7 h3
  have h10 : p true 0 3 := Classical.byContradiction (fun t => c3 h h8 t)
  have h11 : p true 0 6 := Classical.byContradiction (fun t => c6 h h9 t)
  have h12 : ¬ p true 1 6 := fun t => c549 h h10 _x22 t h6 _x40 _x37
  have h13 : ¬ p true 2 3 := fun t => c623 h h11 _x23 t _x37 _x40 h6
  exact c1187 h _x29 _x30 h0 h12 h13 _x34 _x35 _x36
theorem c19808 (_x29 : ¬ p true 1 3) (_x35 : ¬ p true 2 5) (_x34 : ¬ p true 2 4) (_x40 : p true 4 5) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c19806 h t _x35 _x34 _x40 _x30 _x39 _x37)
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c19804 h t _x34 _x40 _x30 _x39 _x37)
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c19796 h t _x34 _x40 _x30 _x39 _x37)
  have h5 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h6 : ¬ p true 2 6 := fun t => c19777 h t _x30 _x37 _x39
  have h7 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h6)
  have h8 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h9 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h10 : ¬ p false 5 6 := fun t => c816 h h8 h9 h4 t h7 h5
  have h11 : p true 5 6 := Classical.byContradiction (fun t => c21 h h10 t)
  have h12 : ¬ p false 0 1 := fun t => c19807 h t _x29 h1 _x35 h3 h4 _x34 _x40 h6 _x30 _x37
  have h13 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t h12)
  have h14 : ¬ p true 2 3 := fun t => c633 h h13 h3 t _x39 h11 _x40
  have h15 : p true 1 6 := Classical.byContradiction (fun t => c1187 h _x29 _x30 h0 t h14 _x34 _x35 h6)
  have h16 : ¬ p true 0 5 := fun t => c539 h t h1 h15 _x39 _x37 _x40
  have h17 : ¬ p true 0 3 := fun t => c549 h t h1 h15 h11 _x40 _x37
  have h18 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h16)
  have h19 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h17)
  exact c110 h h18 h19 h9 h8 h5 h2
theorem c19809 (_x33 : ¬ p true 2 3) (_x42 : ¬ p true 5 6) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x17 : p false 3 5) (_x34 : ¬ p true 2 4) (_x36 : ¬ p true 2 6) (_x9 : p false 1 4) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c10884 h _x34 t _x29)
  have h3 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h4 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h5 : ¬ p true 3 5 := fun t => c5792 h h4 _x29 t _x23
  have h6 : ¬ p false 4 6 := fun t => c19021 h t h1 h4 _x17 _x9
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c1540 h t _x33 _x34 _x36 h3 h0 h5 _x42)
  have h8 : p true 4 6 := Classical.byContradiction (fun t => c20 h h6 t)
  exact c191 h h2 _x23 h7 _x29 _x37 h8
theorem c19810 (_x12 : p false 2 3) (_x33 : p true 2 3) (_x25 : p true 0 4) (_x21 : p false 5 6) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x17 : p false 3 5) (_x13 : p false 2 4) (_x9 : p false 1 4) : False := by
  have h0 : ¬ p false 1 6 := fun t => c826 h t _x9 _x13 _x12 _x17 _x21
  have h1 : ¬ p false 4 6 := fun t => c19021 h t _x21 _x12 _x17 _x9
  have h2 : p true 1 6 := Classical.byContradiction (fun t => c11 h h0 t)
  have h3 : p true 4 6 := Classical.byContradiction (fun t => c20 h h1 t)
  exact c205 h _x25 _x23 _x33 _x29 h2 h3
theorem c19811 (_x35 : ¬ p true 2 5) (_x34 : ¬ p true 2 4) (_x40 : p true 4 5) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c19804 h t _x34 _x40 _x30 _x39 _x37)
  have h2 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h4 : ¬ p true 2 6 := fun t => c19777 h t _x30 _x37 _x39
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h4)
  have h6 : p false 3 5 := Classical.byContradiction (fun t => c19796 h t _x34 _x40 _x30 _x39 _x37)
  have h7 : ¬ p false 3 6 := fun t => c832 h h0 h2 h3 h5 t h6
  have h8 : p true 0 1 := Classical.byContradiction (fun t => c19806 h t _x35 _x34 _x40 _x30 _x39 _x37)
  have h9 : p true 1 3 := Classical.byContradiction (fun t => c19808 h t _x35 _x34 _x40 _x30 _x39 _x37)
  have h10 : ¬ p true 0 5 := fun t => c10284 h t h9
  have h11 : p true 0 6 := Classical.byContradiction (fun t => c10884 h _x34 t h9)
  have h12 : ¬ p true 5 6 := fun t => c503 h h11 h8 h9 _x37 _x40 t
  have h13 : ¬ p false 0 1 := fun t => c19805 h h9 t h1 h6 _x34 _x40 h5 h2 _x37
  have h14 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h10)
  have h15 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h12)
  have h16 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t h13)
  have h17 : ¬ p false 0 6 := fun t => c492 h t h14 h0 h2 h3 h5
  have h18 : ¬ p false 1 3 := fun t => c816 h h2 t h6 h15 h5 h3
  have h19 : ¬ p false 3 4 := fun t => c18981 h h15 t h6 h5 h2
  have h20 : ¬ p false 0 4 := fun t => c18913 h h15 h5 h14 t h2
  have h21 : p true 2 3 := Classical.byContradiction (fun t => c19809 h t h12 h9 h1 h6 _x34 h4 h2 _x37)
  have h22 : ¬ p false 2 3 := fun t => c19810 h t h21 h16 h15 h9 h1 h6 h3 h2
  have h23 : p false 0 2 := Classical.byContradiction (fun t => c980 h h13 t h20 h17 h18 h22 h19 h7)
  have h24 : ¬ p false 4 6 := fun t => c462 h h14 h23 h5 t h2 h0
  have h25 : ¬ p false 1 6 := fun t => c444 h h14 h23 h3 h2 t h15
  have h26 : p true 4 6 := Classical.byContradiction (fun t => c20 h h24 t)
  have h27 : p true 1 6 := Classical.byContradiction (fun t => c11 h h25 t)
  exact c189 h h1 h8 h27 h26 _x37 h21
theorem c19812 (_x34 : ¬ p true 2 4) (_x40 : p true 4 5) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 2 6 := fun t => c19777 h t _x30 _x37 _x39
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h1)
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c19796 h t _x34 _x40 _x30 _x39 _x37)
  have h5 : p true 0 2 := Classical.byContradiction (fun t => c19804 h t _x34 _x40 _x30 _x39 _x37)
  have h6 : p true 2 5 := Classical.byContradiction (fun t => c19811 h t _x34 _x40 _x30 _x39 _x37)
  have h7 : ¬ p true 0 6 := fun t => c651 h t h5 h6 _x40 _x37 _x39
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h7)
  have h9 : p true 4 6 := Classical.byContradiction (fun t => c19780 h t h6 h7 h8 h3 _x40 _x30 _x39 _x37)
  have h10 : ¬ p false 0 3 := fun t => c19016 h h0 h8 h4 t h2
  have h11 : ¬ p true 0 3 := fun t => c653 h t h5 h6 _x40 h9 _x39
  exact c3 h h10 h11
theorem c19813 (_x35 : p true 2 5) (_x17 : p false 3 5) (_x23 : p true 0 2) (_x40 : p true 4 5) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 1 5 := fun t => c19482 h t
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c19812 h t _x40 _x30 _x39 _x37)
  have h3 : ¬ p true 2 6 := fun t => c19777 h t _x30 _x37 _x39
  have h4 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h3)
  have h5 : ¬ p true 0 6 := fun t => c651 h t _x23 _x35 _x40 _x37 _x39
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h5)
  have h7 : ¬ p false 0 3 := fun t => c19016 h h0 h6 _x17 t h4
  have h8 : p true 0 3 := Classical.byContradiction (fun t => c3 h h7 t)
  have h9 : ¬ p true 1 3 := fun t => c11931 h h7 h5 t
  have h10 : ¬ p true 4 6 := fun t => c653 h h8 _x23 _x35 _x40 t _x39
  have h11 : ¬ p true 5 6 := fun t => c641 h h8 _x23 h2 _x40 t _x39
  have h12 : p true 0 1 := Classical.byContradiction (fun t => c1394 h t h9 _x30 h1 h5 h3 h10 h11)
  have h13 : p true 1 2 := Classical.byContradiction (fun t => c1389 h t h9 _x30 h1 h5 h3 h10 h11)
  exact c33 h h8 h12 h13 _x35 _x40 _x37
theorem c19814 (_x20 : p false 4 6) (_x14 : p false 2 5) (_x15 : p false 2 6) (_x9 : p false 1 4) (_x17 : p false 3 5) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 1 3 := fun t => c812 h _x9 t _x17 _x14 _x15 _x20
  have h2 : ¬ p false 2 3 := fun t => c846 h h0 _x9 _x20 _x15 t _x17
  have h3 : ¬ p false 3 4 := fun t => c19018 h h0 _x20 _x15 _x17 t
  have h4 : ¬ p false 3 6 := fun t => c19020 h _x20 t _x9 _x17 _x14
  have h5 : p true 1 3 := Classical.byContradiction (fun t => c8 h h1 t)
  have h6 : ¬ p true 0 5 := fun t => c10284 h t h5
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h6)
  have h8 : ¬ p false 0 6 := fun t => c18902 h _x20 t _x14 _x9 h7
  have h9 : ¬ p false 0 1 := fun t => c402 h h7 t _x9 _x20 _x15 _x14
  have h10 : ¬ p false 0 2 := fun t => c462 h h7 t _x15 _x20 _x9 h0
  have h11 : ¬ p false 0 4 := fun t => c18909 h _x20 h0 _x15 h7 t
  exact c980 h h9 h10 h11 h8 h1 h2 h3 h4
theorem c19815 (_x29 : p true 1 3) (_x27 : p true 0 6) (_x17 : p false 3 5) (_x23 : p true 0 2) (_x40 : p true 4 5) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p true 2 4 := Classical.byContradiction (fun t => c19812 h t _x40 _x30 _x39 _x37)
  have h1 : ¬ p true 3 5 := fun t => c639 h _x27 _x23 h0 _x40 t _x39
  have h2 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h3 : ¬ p true 2 6 := fun t => c19777 h t _x30 _x37 _x39
  have h4 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h3)
  have h5 : ¬ p true 2 5 := fun t => c19813 h t _x17 _x23 _x40 _x30 _x39 _x37
  have h6 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h5)
  have h7 : ¬ p false 4 6 := fun t => c19814 h t h6 h4 h2 _x17
  have h8 : p true 4 6 := Classical.byContradiction (fun t => c20 h h7 t)
  have h9 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h10 : ¬ p true 0 1 := fun t => c165 h _x23 t _x29 _x39 h8 h0
  have h11 : ¬ p true 1 6 := fun t => c215 h _x27 _x23 h0 _x37 _x29 t
  have h12 : ¬ p true 1 2 := fun t => c191 h _x27 _x23 t _x29 _x37 h8
  have h13 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h10)
  have h14 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h11)
  have h15 : p true 5 6 := Classical.byContradiction (fun t => c1350 h h10 h12 _x30 h11 h9 h5 h1 t)
  have h16 : ¬ p false 0 3 := fun t => c300 h t h13 h14 h4 h6 _x17
  have h17 : ¬ p true 0 3 := fun t => c641 h t _x23 h0 _x40 h15 _x39
  exact c3 h h16 h17
theorem c19816 (_x3 : p false 0 3) (_x5 : p false 0 5) (_x1 : p false 0 1) (_x6 : ¬ p false 0 6) (_x14 : p false 2 5) (_x17 : p false 3 5) (_x23 : p true 0 2) (_x40 : p true 4 5) (_x15 : p false 2 6) (_x9 : p false 1 4) (_x39 : p true 3 6) : False := by
  have h0 : ¬ p false 3 6 := fun t => c18908 h t _x15 _x17 _x5 _x1
  have h1 : ¬ p false 2 4 := fun t => c48 h _x3 _x1 _x9 t _x14 _x17
  have h2 : ¬ p false 3 4 := fun t => c19031 h t _x9 _x5 _x3 _x14
  have h3 : ¬ p false 0 4 := fun t => c19006 h _x3 t _x9 _x14 _x17
  have h4 : ¬ p false 5 6 := fun t => c18985 h t _x3 _x1 _x15 _x17
  have h5 : ¬ p false 1 6 := fun t => c300 h _x3 _x1 t _x15 _x14 _x17
  have h6 : p true 0 4 := Classical.byContradiction (fun t => c4 h h3 t)
  have h7 : p true 5 6 := Classical.byContradiction (fun t => c21 h h4 t)
  have h8 : p false 4 5 := Classical.byContradiction (fun t => c1819 h h3 h1 h2 t _x6 h5 h0 h4)
  have h9 : ¬ p true 2 3 := fun t => c633 h h6 _x23 t _x39 h7 _x40
  have h10 : ¬ p false 2 3 := fun t => c54 h _x3 _x1 _x9 h8 _x14 t
  exact c12 h h10 h9
theorem c19817 (_x26 : ¬ p true 0 5) (_x1 : p false 0 1) (_x6 : ¬ p false 0 6) (_x17 : p false 3 5) (_x23 : p true 0 2) (_x40 : p true 4 5) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h1 : ¬ p true 1 3 := fun t => c19815 h t h0 _x17 _x23 _x40 _x30 _x39 _x37
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h1)
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c19812 h t _x40 _x30 _x39 _x37)
  have h4 : ¬ p true 3 5 := fun t => c639 h h0 _x23 h3 _x40 t _x39
  have h5 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h6 : ¬ p true 2 6 := fun t => c19777 h t _x30 _x37 _x39
  have h7 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h6)
  have h8 : ¬ p true 2 5 := fun t => c19813 h t _x17 _x23 _x40 _x30 _x39 _x37
  have h9 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h8)
  have h10 : ¬ p false 4 6 := fun t => c19814 h t h9 h7 h5 _x17
  have h11 : p true 4 6 := Classical.byContradiction (fun t => c20 h h10 t)
  have h12 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h13 : ¬ p false 0 3 := fun t => c19816 h t h12 _x1 _x6 h9 _x17 _x23 _x40 h7 h5 _x39
  have h14 : p true 0 3 := Classical.byContradiction (fun t => c3 h h13 t)
  have h15 : ¬ p true 5 6 := fun t => c641 h h14 _x23 h3 _x40 t _x39
  have h16 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h15)
  have h17 : ¬ p false 0 4 := fun t => c18913 h h16 h7 h12 t h5
  have h18 : ¬ p false 2 3 := fun t => c276 h h12 _x1 h2 t h7 h16
  have h19 : p true 0 4 := Classical.byContradiction (fun t => c4 h h17 t)
  have h20 : p true 2 3 := Classical.byContradiction (fun t => c12 h h18 t)
  have h21 : p true 0 1 := Classical.byContradiction (fun t => c19616 h h15 h19 h8 _x26 h4 _x23 h1 t _x30 _x39 _x37)
  have h22 : p true 1 6 := Classical.byContradiction (fun t => c19229 h h1 h15 _x30 _x39 _x26 h20 h19 t h8 h4 h11)
  exact c189 h _x23 h21 h22 h11 _x37 h20
theorem c19818 (_x1 : p false 0 1) (_x6 : ¬ p false 0 6) (_x17 : p false 3 5) (_x23 : p true 0 2) (_x40 : p true 4 5) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h1 : ¬ p true 1 3 := fun t => c19815 h t h0 _x17 _x23 _x40 _x30 _x39 _x37
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h1)
  have h3 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h4 : ¬ p true 2 6 := fun t => c19777 h t _x30 _x37 _x39
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h4)
  have h6 : ¬ p true 2 5 := fun t => c19813 h t _x17 _x23 _x40 _x30 _x39 _x37
  have h7 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h6)
  have h8 : ¬ p false 4 6 := fun t => c19814 h t h7 h5 h3 _x17
  have h9 : p true 4 6 := Classical.byContradiction (fun t => c20 h h8 t)
  have h10 : p true 2 4 := Classical.byContradiction (fun t => c19812 h t _x40 _x30 _x39 _x37)
  have h11 : p true 0 5 := Classical.byContradiction (fun t => c19817 h t _x1 _x6 _x17 _x23 _x40 _x30 _x39 _x37)
  have h12 : ¬ p true 5 6 := fun t => c637 h h11 _x23 h10 _x37 _x39 t
  have h13 : ¬ p true 2 3 := fun t => c631 h h11 _x23 t _x39 h9 _x40
  have h14 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h12)
  have h15 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h13)
  have h16 : ¬ p false 2 4 := fun t => c816 h h3 h2 _x17 h14 h5 t
  have h17 : ¬ p false 3 4 := fun t => c18981 h h14 t _x17 h5 h3
  have h18 : ¬ p false 0 3 := fun t => c18985 h h14 t _x1 h5 _x17
  have h19 : ¬ p false 0 2 := fun t => c280 h t _x1 h2 _x17 h14 h5
  have h20 : ¬ p false 4 5 := fun t => c800 h h3 h2 h15 h5 h14 t
  have h21 : ¬ p false 0 5 := fun t => c276 h t _x1 h2 h15 h5 h14
  exact c1012 h h19 h18 h21 _x6 h16 h17 h20 h8
theorem c19819 (_x26 : p true 0 5) (_x6 : ¬ p false 0 6) (_x17 : p false 3 5) (_x23 : p true 0 2) (_x40 : p true 4 5) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 2 6 := fun t => c19777 h t _x30 _x37 _x39
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h0)
  have h2 : ¬ p true 2 5 := fun t => c19813 h t _x17 _x23 _x40 _x30 _x39 _x37
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h2)
  have h4 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c19812 h t _x40 _x30 _x39 _x37)
  have h6 : ¬ p false 0 1 := fun t => c19818 h t _x6 _x17 _x23 _x40 _x30 _x39 _x37
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c1 h h6 t)
  have h8 : ¬ p true 1 6 := fun t => c185 h _x23 h7 t _x39 _x37 h5
  have h9 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h8)
  have h10 : ¬ p false 3 4 := fun t => c838 h h9 h4 t _x17 h3 h1
  have h11 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h12 : ¬ p true 1 3 := fun t => c19815 h t h11 _x17 _x23 _x40 _x30 _x39 _x37
  have h13 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h12)
  have h14 : ¬ p false 4 6 := fun t => c19814 h t h3 h1 h4 _x17
  have h15 : p true 4 6 := Classical.byContradiction (fun t => c20 h h14 t)
  have h16 : ¬ p true 5 6 := fun t => c637 h _x26 _x23 h5 _x37 _x39 t
  have h17 : ¬ p true 2 3 := fun t => c631 h _x26 _x23 t _x39 h15 _x40
  have h18 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h16)
  have h19 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h17)
  have h20 : ¬ p false 2 4 := fun t => c816 h h4 h13 _x17 h18 h1 t
  have h21 : ¬ p false 4 5 := fun t => c800 h h4 h13 h19 h1 h18 t
  have h22 : p false 0 5 := Classical.byContradiction (fun t => c17568 h h18 h9 h21 h1 h13 h20 h3 _x17 t)
  have h23 : ¬ p false 0 3 := fun t => c18940 h t h18 h1 h13 h22
  have h24 : ¬ p false 0 2 := fun t => c19529 h h9 h21 h19 h20 h22 h10 _x17 h13 h3 t
  exact c17491 h h23 h24 h21 h18 h3 h9 h6 _x6 _x17 h14 h13 h1
theorem c19820 (_x6 : ¬ p false 0 6) (_x17 : p false 3 5) (_x23 : p true 0 2) (_x40 : p true 4 5) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 2 5 := fun t => c19813 h t _x17 _x23 _x40 _x30 _x39 _x37
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h0)
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c19812 h t _x40 _x30 _x39 _x37)
  have h3 : ¬ p true 2 6 := fun t => c19777 h t _x30 _x37 _x39
  have h4 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h3)
  have h5 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h6 : ¬ p true 3 5 := fun t => c639 h h5 _x23 h2 _x40 t _x39
  have h7 : ¬ p true 1 3 := fun t => c19815 h t h5 _x17 _x23 _x40 _x30 _x39 _x37
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h7)
  have h9 : ¬ p false 0 1 := fun t => c19818 h t _x6 _x17 _x23 _x40 _x30 _x39 _x37
  have h10 : p true 0 1 := Classical.byContradiction (fun t => c1 h h9 t)
  have h11 : ¬ p true 1 2 := fun t => c147 h h5 h10 t h2 _x37 _x39
  have h12 : ¬ p true 1 6 := fun t => c185 h _x23 h10 t _x39 _x37 h2
  have h13 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h12)
  have h14 : ¬ p true 0 5 := fun t => c19819 h t _x6 _x17 _x23 _x40 _x30 _x39 _x37
  have h15 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h14)
  have h16 : ¬ p true 0 3 := fun t => c19250 h h11 h7 h14 t _x39 _x30 h2 h12 h0 h6 _x23
  have h17 : ¬ p false 0 3 := fun t => c352 h h15 t h8 h13 h4 h1
  exact c3 h h17 h16
theorem c19821 (_x1 : ¬ p false 0 1) (_x16 : ¬ p false 3 4) (_x6 : p false 0 6) (_x20 : ¬ p false 4 6) (_x14 : p false 2 5) (_x17 : p false 3 5) (_x23 : p true 0 2) (_x34 : p true 2 4) (_x40 : p true 4 5) (_x15 : p false 2 6) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 0 3 := fun t => c19016 h h0 _x6 _x17 t _x15
  have h2 : p true 0 3 := Classical.byContradiction (fun t => c3 h h1 t)
  have h3 : ¬ p true 5 6 := fun t => c641 h h2 _x23 _x34 _x40 t _x39
  have h4 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h3)
  have h5 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h7 : ¬ p true 1 6 := fun t => c185 h _x23 h6 t _x39 _x37 _x34
  have h8 : ¬ p true 1 3 := fun t => c165 h _x23 h6 t _x39 h5 _x34
  have h9 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h7)
  have h10 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h8)
  have h11 : ¬ p false 0 5 := fun t => c18911 h _x6 _x15 h10 t _x17
  have h12 : ¬ p false 0 2 := fun t => c334 h _x6 t _x14 _x17 h10 h9
  have h13 : p true 0 5 := Classical.byContradiction (fun t => c5 h h11 t)
  have h14 : ¬ p false 2 3 := fun t => c12239 h h9 h12 h10 h4 _x16 t h11 _x17 h1 _x15 _x1 _x20
  have h15 : ¬ p true 2 3 := fun t => c631 h h13 _x23 t _x39 h5 _x40
  exact c12 h h14 h15
theorem c19822 (_x17 : p false 3 5) (_x23 : p true 0 2) (_x40 : p true 4 5) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c19812 h t _x40 _x30 _x39 _x37)
  have h2 : ¬ p true 2 6 := fun t => c19777 h t _x30 _x37 _x39
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h2)
  have h4 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h5 : ¬ p true 2 5 := fun t => c19813 h t _x17 _x23 _x40 _x30 _x39 _x37
  have h6 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h5)
  have h7 : ¬ p false 4 6 := fun t => c19814 h t h6 h3 h4 _x17
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c19820 h t _x17 _x23 _x40 _x30 _x39 _x37)
  have h9 : ¬ p false 0 3 := fun t => c19016 h h0 h8 _x17 t h3
  have h10 : ¬ p false 0 4 := fun t => c470 h h8 t h4 h0 h6 h3
  have h11 : p true 0 3 := Classical.byContradiction (fun t => c3 h h9 t)
  have h12 : ¬ p true 5 6 := fun t => c641 h h11 _x23 h1 _x40 t _x39
  have h13 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h12)
  have h14 : ¬ p false 3 4 := fun t => c18981 h h13 t _x17 h3 h4
  have h15 : p false 0 1 := Classical.byContradiction (fun t => c19821 h t h14 h8 h7 h6 _x17 _x23 h1 _x40 h3 _x39 _x37)
  have h16 : ¬ p false 1 3 := fun t => c278 h h8 h15 t _x17 h6 h3
  have h17 : ¬ p false 4 5 := fun t => c398 h h8 h15 h4 t h6 h3
  have h18 : ¬ p false 2 3 := fun t => c290 h h8 h15 h0 _x17 t h3
  have h19 : ¬ p false 3 6 := fun t => c19015 h h8 t h6 _x17 h15
  have h20 : ¬ p false 2 4 := fun t => c394 h h8 h15 h4 t h6 h13
  exact c1628 h h9 h16 h18 h19 h10 h20 h17 h7
theorem c19823 (_x20 : ¬ p false 4 6) (_x13 : ¬ p false 2 4) (_x19 : ¬ p false 4 5) (_x4 : ¬ p false 0 4) (_x14 : p false 2 5) (_x21 : p false 5 6) (_x3 : ¬ p false 0 3) (_x1 : p false 0 1) (_x8 : p false 1 3) (_x6 : p false 0 6) (_x17 : ¬ p false 3 5) (_x23 : p true 0 2) (_x34 : p true 2 4) (_x39 : p true 3 6) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h2 : p false 3 6 := Classical.byContradiction (fun t => c8537 h t _x4 _x13 _x20 _x19 _x14 _x17 _x6 _x1 _x21 _x3)
  have h3 : ¬ p true 0 5 := fun t => c643 h t _x23 _x34 h1 _x39 h0
  have h4 : ¬ p false 0 5 := fun t => c18915 h h2 _x6 _x14 _x8 t
  exact c5 h h4 h3
theorem c19824 (_x14 : p false 2 5) (_x3 : ¬ p false 0 3) (_x1 : p false 0 1) (_x23 : p true 0 2) (_x40 : p true 4 5) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 1 5 := fun t => c19482 h t
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c19812 h t _x40 _x30 _x39 _x37)
  have h3 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h4 : ¬ p true 5 6 := fun t => c641 h h3 _x23 h2 _x40 t _x39
  have h5 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h4)
  have h6 : ¬ p false 3 5 := fun t => c19822 h t _x23 _x40 _x30 _x39 _x37
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c17 h h6 t)
  have h8 : ¬ p true 0 6 := fun t => c639 h t _x23 h2 _x40 h7 _x39
  have h9 : ¬ p true 1 3 := fun t => c11418 h h6 h8 t
  have h10 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h9)
  have h11 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h8)
  have h12 : ¬ p true 2 6 := fun t => c19777 h t _x30 _x37 _x39
  have h13 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h12)
  have h14 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h15 : ¬ p false 0 4 := fun t => c470 h h11 t h14 h0 _x14 h13
  have h16 : ¬ p false 4 5 := fun t => c398 h h11 _x1 h14 t _x14 h13
  have h17 : ¬ p false 2 3 := fun t => c274 h h11 _x1 h10 t _x14 h5
  have h18 : ¬ p false 2 4 := fun t => c394 h h11 _x1 h14 t _x14 h5
  have h19 : p true 2 3 := Classical.byContradiction (fun t => c12 h h17 t)
  have h20 : p false 4 6 := Classical.byContradiction (fun t => c19823 h t h18 h16 h15 _x14 h5 _x3 _x1 h10 h11 h6 _x23 h2 _x39)
  have h21 : ¬ p false 0 5 := fun t => c18902 h h20 h11 _x14 h14 t
  have h22 : p true 0 5 := Classical.byContradiction (fun t => c5 h h21 t)
  have h23 : ¬ p true 4 6 := fun t => c631 h h22 _x23 h19 _x39 t _x40
  have h24 : p true 1 2 := Classical.byContradiction (fun t => c1389 h t h9 _x30 h1 h8 h12 h23 h4)
  have h25 : p true 0 1 := Classical.byContradiction (fun t => c1394 h t h9 _x30 h1 h8 h12 h23 h4)
  exact c27 h h22 h25 h24 h2 _x37 h7
theorem c19825 (_x3 : ¬ p false 0 3) (_x1 : p false 0 1) (_x23 : p true 0 2) (_x40 : p true 4 5) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : ¬ p false 3 5 := fun t => c19822 h t _x23 _x40 _x30 _x39 _x37
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c19812 h t _x40 _x30 _x39 _x37)
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h h1 t)
  have h4 : ¬ p true 0 6 := fun t => c639 h t _x23 h2 _x40 h3 _x39
  have h5 : ¬ p true 1 3 := fun t => c11418 h h1 h4 t
  have h6 : ¬ p true 2 6 := fun t => c19777 h t _x30 _x37 _x39
  have h7 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h8 : ¬ p true 5 6 := fun t => c641 h h7 _x23 h2 _x40 t _x39
  have h9 : ¬ p false 2 5 := fun t => c19824 h t _x3 _x1 _x23 _x40 _x30 _x39 _x37
  have h10 : p true 2 5 := Classical.byContradiction (fun t => c14 h h9 t)
  have h11 : ¬ p true 4 6 := fun t => c653 h h7 _x23 h10 _x40 t _x39
  have h12 : p true 1 2 := Classical.byContradiction (fun t => c1389 h t h5 _x30 h0 h4 h6 h11 h8)
  have h13 : p true 0 1 := Classical.byContradiction (fun t => c1394 h t h5 _x30 h0 h4 h6 h11 h8)
  exact c33 h h7 h13 h12 h10 _x40 _x37
theorem c19826 (_x42 : ¬ p true 5 6) (_x3 : p false 0 3) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) (_x38 : p true 3 5) (_x34 : p true 2 4) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 1 5 := fun t => c19482 h t
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : ¬ p true 2 6 := fun t => c19777 h t _x30 _x37 _x39
  have h4 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h3)
  have h5 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h6 : ¬ p false 0 5 := fun t => c18940 h _x3 h5 h4 h2 t
  have h7 : ¬ p true 4 6 := fun t => c16487 h _x3 _x34 h5 _x39 _x38 t h0 h2 h4
  have h8 : p true 0 5 := Classical.byContradiction (fun t => c5 h h6 t)
  have h9 : p true 1 2 := Classical.byContradiction (fun t => c1389 h t _x29 _x30 h1 _x27 h3 h7 _x42)
  have h10 : p true 0 1 := Classical.byContradiction (fun t => c1394 h t _x29 _x30 h1 _x27 h3 h7 _x42)
  exact c27 h h8 h10 h9 _x34 _x37 _x38
theorem c19827 (_x3 : p false 0 3) (_x23 : p true 0 2) (_x40 : p true 4 5) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 3 5 := fun t => c19822 h t _x23 _x40 _x30 _x39 _x37
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c19812 h t _x40 _x30 _x39 _x37)
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h h1 t)
  have h4 : ¬ p true 0 6 := fun t => c639 h t _x23 h2 _x40 h3 _x39
  have h5 : ¬ p true 1 3 := fun t => c11418 h h1 h4 t
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h5)
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h4)
  have h8 : ¬ p true 2 6 := fun t => c19777 h t _x30 _x37 _x39
  have h9 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h8)
  have h10 : ¬ p false 2 5 := fun t => c350 h h7 _x3 h6 h0 t h9
  have h11 : p true 2 5 := Classical.byContradiction (fun t => c14 h h10 t)
  have h12 : p true 5 6 := Classical.byContradiction (fun t => c19826 h t _x3 h5 h4 h3 h2 _x30 _x39 _x37)
  have h13 : ¬ p true 0 4 := fun t => c655 h t _x23 h11 h12 _x39 _x37
  have h14 : ¬ p false 0 4 := fun t => c17452 h h12 h2 h3 _x39 t _x23 h6 h9 _x40
  exact c4 h h14 h13
theorem c19828 (_x23 : p true 0 2) (_x40 : p true 4 5) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c19812 h t _x40 _x30 _x39 _x37)
  have h3 : ¬ p true 2 6 := fun t => c19777 h t _x30 _x37 _x39
  have h4 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h3)
  have h5 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h6 : ¬ p false 3 5 := fun t => c19822 h t _x23 _x40 _x30 _x39 _x37
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c17 h h6 t)
  have h8 : ¬ p true 0 6 := fun t => c639 h t _x23 h2 _x40 h7 _x39
  have h9 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h8)
  have h10 : ¬ p true 1 3 := fun t => c11418 h h6 h8 t
  have h11 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h10)
  have h12 : ¬ p false 0 3 := fun t => c19827 h t _x23 _x40 _x30 _x39 _x37
  have h13 : p true 0 3 := Classical.byContradiction (fun t => c3 h h12 t)
  have h14 : ¬ p false 0 1 := fun t => c19825 h h12 t _x23 _x40 _x30 _x39 _x37
  have h15 : ¬ p true 5 6 := fun t => c641 h h13 _x23 h2 _x40 t _x39
  have h16 : p true 0 1 := Classical.byContradiction (fun t => c1 h h14 t)
  have h17 : ¬ p false 0 4 := fun t => c17144 h t h11 h14
  have h18 : ¬ p true 1 6 := fun t => c185 h _x23 h16 t _x39 _x37 h2
  have h19 : ¬ p true 1 2 := fun t => c29 h h13 h16 t h2 _x40 h7
  have h20 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h18)
  have h21 : p true 4 6 := Classical.byContradiction (fun t => c1389 h h19 h10 _x30 h0 h8 h3 t h15)
  have h22 : ¬ p true 2 5 := fun t => c653 h h13 _x23 t _x40 h21 _x39
  have h23 : ¬ p true 0 5 := fun t => c643 h t _x23 h2 h21 _x39 h7
  have h24 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h22)
  have h25 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h23)
  have h26 : ¬ p false 4 6 := fun t => c18902 h t h9 h24 h5 h25
  have h27 : ¬ p false 2 3 := fun t => c372 h h9 h25 h1 h11 t h4
  have h28 : ¬ p false 4 5 := fun t => c18912 h h5 h9 h4 t h25
  have h29 : ¬ p false 3 6 := fun t => c18915 h t h9 h24 h11 h25
  have h30 : ¬ p false 2 4 := fun t => c496 h h9 h25 h24 t h5 h20
  exact c1618 h h12 h27 h6 h29 h17 h30 h28 h26
theorem c19829 (_x14 : p false 2 5) (_x17 : ¬ p false 3 5) (_x12 : ¬ p false 2 3) (_x13 : ¬ p false 2 4) (_x19 : ¬ p false 4 5) (_x6 : p false 0 6) (_x8 : p false 1 3) (_x4 : ¬ p false 0 4) (_x3 : ¬ p false 0 3) (_x2 : p false 0 2) (_x9 : p false 1 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 4 6 := fun t => c450 h _x6 _x2 _x14 h0 _x9 t
  have h2 : ¬ p false 3 6 := fun t => c330 h _x6 _x2 _x14 h0 _x8 t
  exact c1618 h _x3 _x12 _x17 h2 _x4 _x13 _x19 h1
theorem c19830 (_x27 : ¬ p true 0 6) (_x29 : ¬ p true 1 3) (_x42 : ¬ p true 5 6) (_x3 : ¬ p false 0 3) (_x1 : ¬ p false 0 1) (_x2 : p false 0 2) (_x34 : p true 2 4) (_x40 : p true 4 5) (_x36 : ¬ p true 2 6) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 1 5 := fun t => c19482 h t
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h4 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h5 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h6 : ¬ p false 0 4 := fun t => c464 h t _x2 h3 h5 h0 h4
  have h7 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h8 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h9 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h10 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h11 : ¬ p false 4 5 := fun t => c18946 h h4 h10 h5 t _x2
  have h12 : ¬ p false 2 4 := fun t => c442 h h10 _x2 t h4 h0 h5
  have h13 : ¬ p false 2 3 := fun t => c322 h h10 _x2 t h2 h0 h5
  have h14 : ¬ p false 3 5 := fun t => c18976 h h5 h10 t _x2 h2
  have h15 : p true 2 3 := Classical.byContradiction (fun t => c12 h h13 t)
  have h16 : p true 3 5 := Classical.byContradiction (fun t => c17 h h14 t)
  have h17 : ¬ p true 1 6 := fun t => c183 h h8 h9 t _x39 h15 _x34
  have h18 : ¬ p true 1 2 := fun t => c25 h h8 h9 t h15 h16 _x40
  have h19 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h17)
  have h20 : p true 4 6 := Classical.byContradiction (fun t => c1389 h h18 _x29 _x30 h1 _x27 _x36 t _x42)
  have h21 : ¬ p false 2 5 := fun t => c19829 h t h14 h13 h12 h11 h10 h2 h6 _x3 _x2 h4
  have h22 : p true 2 5 := Classical.byContradiction (fun t => c14 h h21 t)
  have h23 : ¬ p true 0 5 := fun t => c703 h t h7 _x39 h20 _x34 h22
  have h24 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h23)
  have h25 : ¬ p false 3 6 := fun t => c18917 h h24 t _x2 h2 h5
  exact c17999 h h5 h4 h14 h24 h25 h6 _x3 h19 _x2 h2 h11
theorem c19831 (_x35 : p true 2 5) (_x28 : ¬ p true 1 2) (_x27 : p true 0 6) (_x42 : ¬ p true 5 6) (_x25 : p true 0 4) (_x23 : ¬ p true 0 2) (_x34 : p true 2 4) (_x40 : p true 4 5) (_x36 : ¬ p true 2 6) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : ¬ p true 3 5 := fun t => c711 h _x27 _x25 _x34 _x35 t _x39
  have h2 : ¬ p true 2 3 := fun t => c723 h _x27 _x25 _x40 _x35 t _x39
  have h3 : ¬ p true 0 5 := fun t => c733 h _x27 t _x35 _x34 _x37 _x39
  exact c1555 h _x23 _x28 h2 _x36 h3 h0 h1 _x42
theorem c19832 (_x26 : ¬ p true 0 5) (_x38 : ¬ p true 3 5) (_x35 : ¬ p true 2 5) (_x28 : ¬ p true 1 2) (_x29 : ¬ p true 1 3) (_x42 : ¬ p true 5 6) (_x1 : ¬ p false 0 1) (_x23 : ¬ p true 0 2) (_x34 : p true 2 4) (_x36 : ¬ p true 2 6) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c1555 h _x23 _x28 t _x36 _x26 h0 _x38 _x42)
  have h4 : p true 1 6 := Classical.byContradiction (fun t => c1340 h _x28 _x29 _x30 t _x26 _x35 _x38 _x42)
  exact c183 h h1 h2 h4 _x39 h3 _x34
theorem c19833 (_x26 : p true 0 5) (_x35 : ¬ p true 2 5) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x22 : p true 0 1) (_x40 : p true 4 5) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : ¬ p true 0 2 := fun t => c19828 h t _x40 _x30 _x39 _x37
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c19812 h t _x40 _x30 _x39 _x37)
  have h3 : ¬ p true 2 6 := fun t => c19777 h t _x30 _x37 _x39
  have h4 : ¬ p true 2 3 := fun t => c739 h _x27 _x26 _x40 h2 t _x39
  have h5 : ¬ p true 1 6 := fun t => c539 h _x26 _x22 t _x39 _x37 _x40
  exact c1189 h _x29 _x30 h0 h5 h1 h4 _x35 h3
theorem c19834 (_x29 : ¬ p true 1 3) (_x42 : ¬ p true 5 6) (_x3 : ¬ p false 0 3) (_x1 : ¬ p false 0 1) (_x40 : p true 4 5) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 2 6 := fun t => c19777 h t _x30 _x37 _x39
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h1)
  have h3 : ¬ p true 0 2 := fun t => c19828 h t _x40 _x30 _x39 _x37
  have h4 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h3)
  have h5 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h6 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h7 : ¬ p false 0 4 := fun t => c464 h t h4 h2 h6 h0 h5
  have h8 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h9 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h10 : p true 2 4 := Classical.byContradiction (fun t => c19812 h t _x40 _x30 _x39 _x37)
  have h11 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h12 : p true 0 6 := Classical.byContradiction (fun t => c19830 h t _x29 _x42 _x3 _x1 h4 h10 _x40 h1 _x30 _x39)
  have h13 : ¬ p true 1 2 := fun t => c147 h h12 h9 t h10 _x37 _x39
  have h14 : ¬ p true 2 5 := fun t => c19831 h t h13 h12 _x42 h8 h3 h10 _x40 h1 _x39 _x37
  have h15 : ¬ p true 0 5 := fun t => c19833 h t h14 h12 _x29 h9 _x40 _x30 _x39 _x37
  have h16 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h15)
  have h17 : p true 3 5 := Classical.byContradiction (fun t => c19832 h h15 t h14 h13 _x29 _x42 _x1 h3 h10 h1 _x30 _x39)
  have h18 : ¬ p false 3 6 := fun t => c18917 h h16 t h4 h11 h6
  have h19 : ¬ p true 1 6 := fun t => c541 h h8 h9 t _x39 h17 _x40
  have h20 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h19)
  have h21 : ¬ p false 4 5 := fun t => c458 h h16 h4 h2 h20 h5 t
  have h22 : ¬ p false 3 5 := fun t => c338 h h16 h4 h2 h20 h11 t
  exact c17999 h h6 h5 h22 h16 h18 h7 _x3 h20 h4 h11 h21
theorem c19835 (_x29 : p true 1 3) (_x3 : ¬ p false 0 3) (_x1 : ¬ p false 0 1) (_x40 : p true 4 5) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : ¬ p true 0 2 := fun t => c19828 h t _x40 _x30 _x39 _x37
  have h4 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h3)
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c19812 h t _x40 _x30 _x39 _x37)
  have h6 : ¬ p true 2 6 := fun t => c19777 h t _x30 _x37 _x39
  have h7 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h6)
  have h8 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h9 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h10 : p true 0 6 := Classical.byContradiction (fun t => c11931 h _x3 t _x29)
  have h11 : ¬ p true 1 2 := fun t => c255 h h10 h1 h5 t _x29 _x39
  have h12 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h9)
  have h13 : ¬ p false 4 6 := fun t => c462 h h12 h4 h7 t h8 h0
  have h14 : p true 4 6 := Classical.byContradiction (fun t => c20 h h13 t)
  have h15 : p true 2 3 := Classical.byContradiction (fun t => c16785 h _x40 h11 t h3 _x39 _x37 h6 h14 _x29 h10 h2)
  exact c155 h h10 h2 _x29 h15 h5 h14
theorem c19836 (_x3 : ¬ p false 0 3) (_x1 : ¬ p false 0 1) (_x40 : p true 4 5) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h4 : ¬ p true 0 2 := fun t => c19828 h t _x40 _x30 _x39 _x37
  have h5 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h4)
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c19812 h t _x40 _x30 _x39 _x37)
  have h7 : ¬ p true 2 6 := fun t => c19777 h t _x30 _x37 _x39
  have h8 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h7)
  have h9 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h10 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h11 : ¬ p true 1 3 := fun t => c19835 h t _x3 _x1 _x40 _x30 _x39 _x37
  have h12 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h11)
  have h13 : p true 5 6 := Classical.byContradiction (fun t => c19834 h h11 t _x3 _x1 _x40 _x30 _x39 _x37)
  have h14 : ¬ p false 0 4 := fun t => c17144 h t h12 _x1
  have h15 : ¬ p true 2 5 := fun t => c705 h h2 h10 _x39 h13 t h6
  have h16 : ¬ p true 1 6 := fun t => c549 h h10 h3 t h13 _x40 _x37
  have h17 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h15)
  have h18 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h16)
  have h19 : p true 2 3 := Classical.byContradiction (fun t => c1189 h h11 _x30 h0 h16 h4 t h15 h7)
  have h20 : ¬ p true 0 6 := fun t => c671 h t h10 h19 h6 _x40 h13
  have h21 : ¬ p true 0 5 := fun t => c709 h t h2 h6 h19 _x39 h13
  have h22 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h20)
  have h23 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h21)
  have h24 : ¬ p false 3 5 := fun t => c334 h h22 h5 h17 t h12 h18
  have h25 : ¬ p false 2 3 := fun t => c372 h h22 h23 h1 h12 t h8
  have h26 : ¬ p false 4 5 := fun t => c18912 h h9 h22 h8 t h23
  have h27 : ¬ p false 2 4 := fun t => c492 h h22 h23 h1 h9 t h8
  exact c19829 h h17 h24 h25 h27 h26 h22 h12 h14 _x3 h5 h9
theorem c19837 (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) (_x40 : p true 4 5) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 0 3 := Classical.byContradiction (fun t => c19836 h t _x1 _x40 _x30 _x39 _x37)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : ¬ p true 0 2 := fun t => c19828 h t _x40 _x30 _x39 _x37
  have h4 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h3)
  have h5 : ¬ p true 2 6 := fun t => c19777 h t _x30 _x37 _x39
  have h6 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h5)
  have h7 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h8 : ¬ p false 4 6 := fun t => c224 h h1 h4 h6 t h7 _x8
  have h9 : ¬ p false 5 6 := fun t => c344 h h1 h4 h6 t h0 _x8
  have h10 : p true 4 6 := Classical.byContradiction (fun t => c20 h h8 t)
  have h11 : p true 5 6 := Classical.byContradiction (fun t => c21 h h9 t)
  have h12 : ¬ p true 3 5 := fun t => c2332 h _x37 t h11 h10 _x40 _x39
  have h13 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h12)
  have h14 : ¬ p false 2 4 := fun t => c92 h h1 h4 t h7 h0 h13
  have h15 : ¬ p false 1 6 := fun t => c340 h h1 h4 h6 t h0 h13
  have h16 : ¬ p false 4 5 := fun t => c19028 h h13 h7 h1 t h4
  have h17 : p true 1 6 := Classical.byContradiction (fun t => c11 h h15 t)
  have h18 : ¬ p true 0 5 := fun t => c539 h t h2 h17 _x39 _x37 _x40
  have h19 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h18)
  have h20 : p false 3 4 := Classical.byContradiction (fun t => c19519 h h6 h19 h15 t h16 h14 h1 h13 _x8 h4)
  exact c18932 h h13 h20 h7 h4 h19
theorem c19838 (_x32 : p true 1 6) (_x29 : p true 1 3) (_x3 : p false 0 3) (_x25 : p true 0 4) (_x22 : p true 0 1) (_x23 : ¬ p true 0 2) (_x34 : p true 2 4) (_x40 : p true 4 5) (_x36 : ¬ p true 2 6) (_x39 : p true 3 6) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : ¬ p true 5 6 := fun t => c513 h _x25 _x22 _x29 _x39 t _x40
  have h3 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h4 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h5 : ¬ p true 3 5 := fun t => c541 h _x25 _x22 _x32 _x39 t _x40
  have h6 : ¬ p true 2 3 := fun t => c183 h _x25 _x22 _x32 _x39 t _x34
  have h7 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h5)
  have h8 : p true 1 2 := Classical.byContradiction (fun t => c1555 h _x23 t h6 _x36 h3 h0 h5 h2)
  have h9 : ¬ p false 0 6 := fun t => c19016 h h1 t h7 _x3 h4
  have h10 : ¬ p true 0 6 := fun t => c255 h t _x25 _x34 h8 _x29 _x39
  exact c6 h h9 h10
theorem c19839 (_x1 : ¬ p false 0 1) (_x40 : p true 4 5) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 0 2 := fun t => c19828 h t _x40 _x30 _x39 _x37
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h1)
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c19812 h t _x40 _x30 _x39 _x37)
  have h4 : ¬ p true 2 6 := fun t => c19777 h t _x30 _x37 _x39
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h4)
  have h6 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h8 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h9 : p false 0 3 := Classical.byContradiction (fun t => c19836 h t _x1 _x40 _x30 _x39 _x37)
  have h10 : ¬ p false 1 3 := fun t => c19837 h t _x1 _x40 _x30 _x39 _x37
  have h11 : p true 1 3 := Classical.byContradiction (fun t => c8 h h10 t)
  have h12 : ¬ p true 0 5 := fun t => c10284 h t h11
  have h13 : ¬ p false 4 5 := fun t => c18646 h h6 h11 h5 h9 h2 t
  have h14 : ¬ p true 5 6 := fun t => c513 h h8 h7 h11 _x39 t _x40
  have h15 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h12)
  have h16 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h14)
  have h17 : ¬ p false 4 6 := fun t => c462 h h15 h2 h5 t h6 h0
  have h18 : ¬ p false 0 4 := fun t => c18913 h h16 h5 h15 t h6
  have h19 : ¬ p false 3 6 := fun t => c18923 h h0 t h9 h15 h5
  have h20 : ¬ p true 1 6 := fun t => c19838 h t h11 h9 h8 h7 h1 h3 _x40 h4 _x39
  have h21 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h20)
  have h22 : ¬ p false 3 5 := fun t => c340 h h9 h2 h5 h21 h0 t
  have h23 : ¬ p false 2 3 := fun t => c360 h h15 h9 t h5 h21 h0
  have h24 : ¬ p false 2 4 := fun t => c444 h h15 h2 t h6 h21 h16
  exact c1613 h h10 h23 h22 h19 h18 h24 h13 h17
theorem c19840 (_x3 : p false 0 3) (_x13 : ¬ p false 2 4) (_x19 : ¬ p false 4 5) (_x4 : ¬ p false 0 4) (_x21 : p false 5 6) (_x20 : ¬ p false 4 6) (_x5 : p false 0 5) (_x1 : p false 0 1) (_x15 : p false 2 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 3 6 := fun t => c18923 h h0 t _x3 _x5 _x15
  have h2 : ¬ p false 3 5 := fun t => c18985 h _x21 _x3 _x1 _x15 t
  have h3 : ¬ p false 1 3 := fun t => c18940 h _x3 _x21 _x15 t _x5
  have h4 : ¬ p false 2 3 := fun t => c294 h _x3 _x1 h0 _x21 _x15 t
  exact c1613 h h3 h4 h2 h1 _x4 _x13 _x19 _x20
theorem c19841 (_x22 : p true 0 1) (_x27 : p true 0 6) (_x24 : p true 0 3) (_x42 : ¬ p true 5 6) (_x41 : p true 4 6) (_x29 : p true 1 3) (_x23 : ¬ p true 0 2) (_x34 : p true 2 4) (_x40 : p true 4 5) (_x36 : ¬ p true 2 6) (_x39 : p true 3 6) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h2 : ¬ p true 1 2 := fun t => c149 h _x24 _x22 t _x34 _x41 _x39
  have h3 : ¬ p true 3 5 := fun t => c507 h _x27 _x22 _x29 t _x40 _x41
  have h4 : ¬ p true 2 3 := fun t => c155 h _x27 _x22 _x29 t _x34 _x41
  exact c1555 h _x23 h2 h4 _x36 h1 h0 h3 _x42
theorem c19842 (_x38 : ¬ p true 3 5) (_x35 : ¬ p true 2 5) (_x28 : ¬ p true 1 2) (_x22 : ¬ p true 0 1) (_x27 : p true 0 6) (_x42 : ¬ p true 5 6) (_x29 : p true 1 3) (_x23 : ¬ p true 0 2) (_x34 : p true 2 4) (_x36 : ¬ p true 2 6) (_x30 : ¬ p true 1 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 1 5 := fun t => c19482 h t
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h4 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h5 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h6 : ¬ p false 0 4 := fun t => c464 h t h3 h2 h5 h0 h4
  have h7 : p true 0 4 := Classical.byContradiction (fun t => c4 h h6 t)
  have h8 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h9 : p true 1 6 := Classical.byContradiction (fun t => c1350 h _x22 _x28 _x30 t h8 _x35 _x38 _x42)
  have h10 : p true 2 3 := Classical.byContradiction (fun t => c1555 h _x23 _x28 t _x36 h8 h1 _x38 _x42)
  exact c257 h _x27 h7 _x34 h10 _x29 h9
theorem c19843 (_x17 : p false 3 5) (_x8 : ¬ p false 1 3) (_x11 : p false 1 6) (_x3 : ¬ p false 0 3) (_x13 : ¬ p false 2 4) (_x19 : ¬ p false 4 5) (_x4 : ¬ p false 0 4) (_x20 : ¬ p false 4 6) (_x5 : p false 0 5) (_x1 : p false 0 1) (_x2 : p false 0 2) (_x15 : p false 2 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 3 6 := fun t => c292 h _x2 _x1 h0 _x17 t _x15
  have h2 : ¬ p false 2 3 := fun t => c298 h _x5 _x1 _x11 _x15 t _x17
  exact c1628 h _x3 _x8 h2 h1 _x4 _x13 _x19 _x20
theorem c19844 (_x8 : ¬ p false 1 3) (_x11 : p false 1 6) (_x14 : p false 2 5) (_x3 : ¬ p false 0 3) (_x13 : ¬ p false 2 4) (_x19 : ¬ p false 4 5) (_x4 : ¬ p false 0 4) (_x20 : ¬ p false 4 6) (_x29 : p true 1 3) (_x1 : p false 0 1) (_x2 : p false 0 2) (_x15 : p false 2 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h3 : ¬ p false 3 5 := fun t => c19843 h t _x8 _x11 _x3 _x13 _x19 _x4 _x20 h2 _x1 _x2 _x15
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6727 h h3 t _x29)
  have h5 : p false 2 3 := Classical.byContradiction (fun t => c1633 h _x3 _x8 t h3 _x4 _x13 _x19 _x20)
  exact c13229 h h2 h0 _x2 _x11 _x19 _x4 h4 _x20 h5 _x1 _x14 _x13
theorem c19845 (_x42 : ¬ p true 5 6) (_x29 : p true 1 3) (_x40 : p true 4 5) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 1 5 := fun t => c19482 h t
  have h2 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h3 : ¬ p true 0 2 := fun t => c19828 h t _x40 _x30 _x39 _x37
  have h4 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h3)
  have h5 : ¬ p true 2 6 := fun t => c19777 h t _x30 _x37 _x39
  have h6 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h5)
  have h7 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h7)
  have h9 : ¬ p false 4 6 := fun t => c462 h h8 h4 h6 t h2 h0
  have h10 : p true 4 6 := Classical.byContradiction (fun t => c20 h h9 t)
  have h11 : p false 0 1 := Classical.byContradiction (fun t => c19839 h t _x40 _x30 _x39 _x37)
  have h12 : p true 2 4 := Classical.byContradiction (fun t => c19812 h t _x40 _x30 _x39 _x37)
  have h13 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h14 : ¬ p false 0 4 := fun t => c464 h t h4 h6 h13 h0 h2
  have h15 : ¬ p false 4 5 := fun t => c400 h h4 h11 h2 t h13 h6
  have h16 : ¬ p false 2 4 := fun t => c396 h h8 h11 h2 t h6 h13
  have h17 : p true 0 4 := Classical.byContradiction (fun t => c4 h h14 t)
  have h18 : ¬ p false 0 3 := fun t => c19840 h t h16 h15 h14 h13 h9 h8 h11 h6
  have h19 : p true 0 3 := Classical.byContradiction (fun t => c3 h h18 t)
  have h20 : p true 0 6 := Classical.byContradiction (fun t => c11931 h h18 t _x29)
  have h21 : ¬ p true 0 1 := fun t => c19841 h t h20 h19 _x42 h10 _x29 h3 h12 _x40 h5 _x39
  have h22 : ¬ p true 1 2 := fun t => c255 h h20 h17 h12 t _x29 _x39
  have h23 : ¬ p true 2 5 := fun t => c19831 h t h22 h20 _x42 h17 h3 h12 _x40 h5 _x39 _x37
  have h24 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h23)
  have h25 : p true 3 5 := Classical.byContradiction (fun t => c19842 h t h23 h22 h21 h20 _x42 _x29 h3 h12 h5 _x30)
  have h26 : ¬ p true 1 6 := fun t => c605 h h20 h17 _x40 h25 _x29 t
  have h27 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h26)
  have h28 : p false 1 3 := Classical.byContradiction (fun t => c19844 h t h27 h24 h18 h16 h15 h14 h9 _x29 h11 h4 h6)
  have h29 : ¬ p false 3 5 := fun t => c280 h h4 h11 h28 t h13 h6
  exact c14773 h h3 h9 h23 h5 h1 h29 h26 h20 h6 h21 h13 _x30 h28
theorem c19846 (_x3 : ¬ p false 0 3) (_x17 : p false 3 5) (_x42 : p true 5 6) (_x29 : p true 1 3) (_x23 : ¬ p true 0 2) (_x34 : p true 2 4) (_x40 : p true 4 5) (_x36 : ¬ p true 2 6) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h3 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h4 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h5 : p true 0 6 := Classical.byContradiction (fun t => c11931 h _x3 t _x29)
  have h6 : ¬ p true 2 5 := fun t => c683 h h5 h4 _x37 _x34 t _x42
  have h7 : ¬ p true 2 3 := fun t => c671 h h5 h4 t _x34 _x40 _x42
  have h8 : ¬ p true 0 1 := fun t => c503 h h5 t _x29 _x37 _x40 _x42
  have h9 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h7)
  have h10 : p true 1 6 := Classical.byContradiction (fun t => c1194 h h8 _x30 h0 t _x23 h7 h6 _x36)
  have h11 : ¬ p false 0 4 := fun t => c88 h t h2 h9 _x17 h1 h3
  have h12 : ¬ p true 0 4 := fun t => c561 h t h4 _x29 h10 _x42 _x40
  exact c4 h h11 h12
theorem c19847 (_x29 : p true 1 3) (_x40 : p true 4 5) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c19839 h t _x40 _x30 _x39 _x37)
  have h2 : ¬ p true 0 2 := fun t => c19828 h t _x40 _x30 _x39 _x37
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h2)
  have h4 : p true 2 4 := Classical.byContradiction (fun t => c19812 h t _x40 _x30 _x39 _x37)
  have h5 : ¬ p true 2 6 := fun t => c19777 h t _x30 _x37 _x39
  have h6 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h5)
  have h7 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h8 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h8)
  have h10 : ¬ p false 4 6 := fun t => c462 h h9 h3 h6 t h7 h0
  have h11 : p true 4 6 := Classical.byContradiction (fun t => c20 h h10 t)
  have h12 : p true 5 6 := Classical.byContradiction (fun t => c19845 h t _x29 _x40 _x30 _x39 _x37)
  have h13 : ¬ p true 3 5 := fun t => c2332 h _x37 t h12 h11 _x40 _x39
  have h14 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h13)
  have h15 : ¬ p false 3 6 := fun t => c292 h h3 h1 h0 h14 t h6
  have h16 : ¬ p false 3 4 := fun t => c18932 h h14 t h7 h3 h9
  have h17 : p false 0 3 := Classical.byContradiction (fun t => c19846 h t h14 h12 _x29 h2 h4 _x40 h5 _x30 _x37)
  have h18 : ¬ p false 0 4 := fun t => c4881 h t h17 h1 h3
  have h19 : ¬ p false 4 5 := fun t => c18646 h h7 _x29 h6 h17 h3 t
  have h20 : ¬ p false 5 6 := fun t => c18985 h t h17 h1 h6 h14
  have h21 : ¬ p false 0 6 := fun t => c19016 h h0 t h14 h17 h6
  have h22 : ¬ p false 2 4 := fun t => c92 h h17 h3 t h7 h0 h14
  have h23 : ¬ p false 1 6 := fun t => c340 h h17 h3 h6 t h0 h14
  exact c1819 h h18 h22 h16 h19 h21 h23 h15 h20
theorem c19848 (_x3 : p false 0 3) (_x40 : p true 4 5) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 1 3 := fun t => c19847 h t _x40 _x30 _x39 _x37
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h1)
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c19839 h t _x40 _x30 _x39 _x37)
  have h4 : ¬ p true 0 2 := fun t => c19828 h t _x40 _x30 _x39 _x37
  have h5 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h4)
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c19812 h t _x40 _x30 _x39 _x37)
  have h7 : ¬ p true 2 6 := fun t => c19777 h t _x30 _x37 _x39
  have h8 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h7)
  have h9 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h10 : ¬ p false 0 4 := fun t => c4881 h t _x3 h3 h5
  have h11 : ¬ p false 5 6 := fun t => c344 h _x3 h5 h8 t h0 h2
  have h12 : ¬ p false 4 6 := fun t => c224 h _x3 h5 h8 t h9 h2
  have h13 : p true 5 6 := Classical.byContradiction (fun t => c21 h h11 t)
  have h14 : p true 4 6 := Classical.byContradiction (fun t => c20 h h12 t)
  have h15 : ¬ p true 3 5 := fun t => c2332 h _x37 t h13 h14 _x40 _x39
  have h16 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h15)
  have h17 : ¬ p false 3 6 := fun t => c292 h h5 h3 h0 h16 t h8
  have h18 : ¬ p false 0 6 := fun t => c19016 h h0 t h16 _x3 h8
  have h19 : ¬ p false 2 4 := fun t => c92 h _x3 h5 t h9 h0 h16
  have h20 : ¬ p false 1 6 := fun t => c340 h _x3 h5 h8 t h0 h16
  have h21 : ¬ p false 4 5 := fun t => c19028 h h16 h9 _x3 t h5
  have h22 : ¬ p false 2 5 := fun t => c19609 h t h16 h5 h2 _x3 h3 h9
  have h23 : p true 0 6 := Classical.byContradiction (fun t => c6 h h18 t)
  have h24 : p false 3 4 := Classical.byContradiction (fun t => c1819 h h10 h19 t h21 h18 h20 h17 h11)
  have h25 : p true 2 5 := Classical.byContradiction (fun t => c14 h h22 t)
  have h26 : ¬ p false 0 5 := fun t => c18932 h h16 h24 h9 h5 t
  have h27 : ¬ p true 0 5 := fun t => c733 h h23 t h25 h6 _x37 _x39
  exact c5 h h26 h27
theorem c19849 (_x35 : ¬ p true 2 5) (_x17 : p false 3 5) (_x24 : p true 0 3) (_x29 : ¬ p true 1 3) (_x1 : p false 0 1) (_x23 : ¬ p true 0 2) (_x34 : p true 2 4) (_x40 : p true 4 5) (_x36 : ¬ p true 2 6) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h4 : ¬ p false 5 6 := fun t => c280 h h3 _x1 h2 _x17 t h1
  have h5 : p true 5 6 := Classical.byContradiction (fun t => c21 h h4 t)
  have h6 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h7 : ¬ p false 0 6 := fun t => c278 h t _x1 h2 _x17 h6 h1
  have h8 : p true 0 6 := Classical.byContradiction (fun t => c6 h h7 t)
  have h9 : ¬ p true 2 3 := fun t => c671 h h8 _x24 t _x34 _x40 h5
  have h10 : p true 0 1 := Classical.byContradiction (fun t => c1209 h t _x29 _x30 h0 _x23 h9 _x35 _x36)
  have h11 : p true 1 6 := Classical.byContradiction (fun t => c1189 h _x29 _x30 h0 t _x23 h9 _x35 _x36)
  exact c549 h _x24 h10 h11 h5 _x40 _x37
theorem c19850 (_x17 : p false 3 5) (_x40 : p true 4 5) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 0 3 := fun t => c19848 h t _x40 _x30 _x39 _x37
  have h2 : p true 0 3 := Classical.byContradiction (fun t => c3 h h1 t)
  have h3 : ¬ p true 1 3 := fun t => c19847 h t _x40 _x30 _x39 _x37
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h3)
  have h5 : p false 0 1 := Classical.byContradiction (fun t => c19839 h t _x40 _x30 _x39 _x37)
  have h6 : ¬ p true 0 2 := fun t => c19828 h t _x40 _x30 _x39 _x37
  have h7 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h6)
  have h8 : p true 2 4 := Classical.byContradiction (fun t => c19812 h t _x40 _x30 _x39 _x37)
  have h9 : ¬ p true 2 6 := fun t => c19777 h t _x30 _x37 _x39
  have h10 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h9)
  have h11 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h12 : ¬ p false 3 6 := fun t => c292 h h7 h5 h0 _x17 t h10
  have h13 : ¬ p false 5 6 := fun t => c280 h h7 h5 h4 _x17 t h10
  have h14 : p true 5 6 := Classical.byContradiction (fun t => c21 h h13 t)
  have h15 : p true 2 5 := Classical.byContradiction (fun t => c19849 h t _x17 h2 h3 h5 h6 h8 _x40 h9 _x30 _x37)
  have h16 : ¬ p true 0 4 := fun t => c705 h t h2 _x39 h14 h15 h8
  have h17 : ¬ p true 0 6 := fun t => c683 h t h2 _x37 h8 h15 h14
  have h18 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h16)
  have h19 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h17)
  have h20 : ¬ p false 2 5 := fun t => c102 h h18 h7 t _x17 h4 h11
  have h21 : ¬ p false 4 5 := fun t => c18992 h h18 _x17 h4 t h7
  have h22 : ¬ p false 2 3 := fun t => c252 h h19 h18 h11 h4 t h10
  have h23 : ¬ p false 3 4 := fun t => c18964 h t h10 h18 h19 h4
  have h24 : ¬ p false 0 5 := fun t => c18911 h h19 h10 h4 t _x17
  exact c1668 h h1 h22 h23 h12 h24 h20 h21 h13
theorem c19851 (_x14 : ¬ p false 2 5) (_x19 : ¬ p false 4 5) (_x16 : ¬ p false 3 4) (_x20 : p false 4 6) (_x42 : p true 5 6) (_x3 : ¬ p false 0 3) (_x8 : p false 1 3) (_x2 : p false 0 2) (_x34 : p true 2 4) (_x15 : p false 2 6) (_x9 : p false 1 4) (_x39 : p true 3 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 0 5 := fun t => c462 h t _x2 _x15 _x20 _x9 h0
  have h2 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h4 : ¬ p false 0 4 := fun t => c17980 h t h1 _x16 _x20 _x9 _x3 _x14 _x2 _x8 _x15 _x19
  have h5 : ¬ p true 0 4 := fun t => c705 h t h2 _x39 _x42 h3 _x34
  exact c4 h h4 h5
theorem c19852 (_x42 : p true 5 6) (_x40 : p true 4 5) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 1 5 := fun t => c19482 h t
  have h2 : ¬ p false 3 5 := fun t => c19850 h t _x40 _x30 _x39 _x37
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h h2 t)
  have h4 : ¬ p false 0 3 := fun t => c19848 h t _x40 _x30 _x39 _x37
  have h5 : p true 0 3 := Classical.byContradiction (fun t => c3 h h4 t)
  have h6 : ¬ p true 1 3 := fun t => c19847 h t _x40 _x30 _x39 _x37
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h6)
  have h8 : p false 0 1 := Classical.byContradiction (fun t => c19839 h t _x40 _x30 _x39 _x37)
  have h9 : ¬ p true 0 2 := fun t => c19828 h t _x40 _x30 _x39 _x37
  have h10 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h9)
  have h11 : p true 2 4 := Classical.byContradiction (fun t => c19812 h t _x40 _x30 _x39 _x37)
  have h12 : ¬ p true 2 6 := fun t => c19777 h t _x30 _x37 _x39
  have h13 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h12)
  have h14 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h15 : ¬ p true 4 6 := fun t => c2332 h _x37 h3 _x42 t _x40 _x39
  have h16 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h15)
  have h17 : ¬ p false 0 5 := fun t => c462 h t h10 h13 h16 h14 h0
  have h18 : ¬ p false 3 4 := fun t => c160 h h10 h8 h7 t h16 h13
  have h19 : ¬ p false 4 5 := fun t => c412 h h10 h8 h0 t h16 h13
  have h20 : p true 0 5 := Classical.byContradiction (fun t => c5 h h17 t)
  have h21 : p false 2 5 := Classical.byContradiction (fun t => c19851 h t h19 h18 h16 _x42 h4 h7 h10 h11 h13 h14 _x39)
  have h22 : ¬ p false 0 6 := fun t => c450 h t h10 h21 h0 h14 h16
  have h23 : p true 0 6 := Classical.byContradiction (fun t => c6 h h22 t)
  have h24 : ¬ p true 2 5 := fun t => c683 h h23 h5 _x37 h11 t _x42
  have h25 : ¬ p true 2 3 := fun t => c671 h h23 h5 t h11 _x40 _x42
  have h26 : ¬ p true 0 1 := fun t => c19833 h h20 h24 h23 h6 t _x40 _x30 _x39 _x37
  exact c1209 h h26 h6 _x30 h1 h9 h25 h24 h12
theorem c19853 (_x26 : p true 0 5) (_x27 : p true 0 6) (_x40 : p true 4 5) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 1 5 := fun t => c19482 h t
  have h2 : ¬ p false 3 5 := fun t => c19850 h t _x40 _x30 _x39 _x37
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h h2 t)
  have h4 : p true 2 4 := Classical.byContradiction (fun t => c19812 h t _x40 _x30 _x39 _x37)
  have h5 : ¬ p true 2 6 := fun t => c19777 h t _x30 _x37 _x39
  have h6 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h5)
  have h7 : ¬ p true 0 2 := fun t => c19828 h t _x40 _x30 _x39 _x37
  have h8 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h7)
  have h9 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h10 : ¬ p true 5 6 := fun t => c19852 h t _x40 _x30 _x39 _x37
  have h11 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h10)
  have h12 : ¬ p false 0 4 := fun t => c464 h t h8 h6 h11 h0 h9
  have h13 : p true 0 4 := Classical.byContradiction (fun t => c4 h h12 t)
  have h14 : ¬ p true 2 5 := fun t => c711 h _x27 h13 h4 t h3 _x39
  have h15 : ¬ p true 1 3 := fun t => c19847 h t _x40 _x30 _x39 _x37
  have h16 : ¬ p true 2 3 := fun t => c739 h _x27 _x26 _x40 h4 t _x39
  have h17 : ¬ p true 0 1 := fun t => c19833 h _x26 h14 _x27 h15 t _x40 _x30 _x39 _x37
  exact c1209 h h17 h15 _x30 h1 h7 h16 h14 h5
theorem c19854 (_x27 : p true 0 6) (_x40 : p true 4 5) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 2 6 := fun t => c19777 h t _x30 _x37 _x39
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h1)
  have h3 : ¬ p true 0 2 := fun t => c19828 h t _x40 _x30 _x39 _x37
  have h4 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h3)
  have h5 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h6 : ¬ p true 5 6 := fun t => c19852 h t _x40 _x30 _x39 _x37
  have h7 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h6)
  have h8 : ¬ p false 0 4 := fun t => c464 h t h4 h2 h7 h0 h5
  have h9 : p true 0 4 := Classical.byContradiction (fun t => c4 h h8 t)
  have h10 : p false 0 1 := Classical.byContradiction (fun t => c19839 h t _x40 _x30 _x39 _x37)
  have h11 : ¬ p false 4 5 := fun t => c400 h h4 h10 h5 t h7 h2
  have h12 : ¬ p false 3 5 := fun t => c19850 h t _x40 _x30 _x39 _x37
  have h13 : p true 3 5 := Classical.byContradiction (fun t => c17 h h12 t)
  have h14 : ¬ p false 0 3 := fun t => c19848 h t _x40 _x30 _x39 _x37
  have h15 : ¬ p true 1 3 := fun t => c19847 h t _x40 _x30 _x39 _x37
  have h16 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h15)
  have h17 : p true 2 4 := Classical.byContradiction (fun t => c19812 h t _x40 _x30 _x39 _x37)
  have h18 : ¬ p true 2 5 := fun t => c711 h _x27 h9 h17 t h13 _x39
  have h19 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h18)
  have h20 : ¬ p false 4 6 := fun t => c404 h h4 h10 h5 t h7 h19
  have h21 : ¬ p false 3 6 := fun t => c284 h h4 h10 h16 t h7 h19
  have h22 : ¬ p true 0 5 := fun t => c19853 h t _x27 _x40 _x30 _x39 _x37
  have h23 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h22)
  have h24 : ¬ p false 2 4 := fun t => c396 h h23 h10 h5 t h2 h7
  have h25 : ¬ p false 2 3 := fun t => c276 h h23 h10 h16 t h2 h7
  exact c1618 h h14 h25 h12 h21 h8 h24 h11 h20
theorem c19855 (_x5 : p false 0 5) (_x12 : ¬ p false 2 3) (_x13 : ¬ p false 2 4) (_x19 : ¬ p false 4 5) (_x21 : p false 5 6) (_x17 : ¬ p false 3 5) (_x3 : ¬ p false 0 3) (_x8 : p false 1 3) (_x2 : p false 0 2) (_x15 : p false 2 6) (_x9 : p false 1 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 0 4 := fun t => c464 h t _x2 _x15 _x21 h0 _x9
  have h2 : ¬ p false 4 6 := fun t => c462 h _x5 _x2 _x15 t _x9 h0
  have h3 : ¬ p false 3 6 := fun t => c18917 h _x5 t _x2 _x8 _x21
  exact c1618 h _x3 _x12 _x17 h3 h1 _x13 _x19 h2
theorem c19856 (_x40 : p true 4 5) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 1 5 := fun t => c19482 h t
  have h2 : ¬ p true 2 6 := fun t => c19777 h t _x30 _x37 _x39
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h2)
  have h4 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c19812 h t _x40 _x30 _x39 _x37)
  have h6 : ¬ p true 0 2 := fun t => c19828 h t _x40 _x30 _x39 _x37
  have h7 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h6)
  have h8 : p false 0 1 := Classical.byContradiction (fun t => c19839 h t _x40 _x30 _x39 _x37)
  have h9 : ¬ p true 1 3 := fun t => c19847 h t _x40 _x30 _x39 _x37
  have h10 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h9)
  have h11 : ¬ p false 0 3 := fun t => c19848 h t _x40 _x30 _x39 _x37
  have h12 : p true 0 3 := Classical.byContradiction (fun t => c3 h h11 t)
  have h13 : ¬ p false 3 5 := fun t => c19850 h t _x40 _x30 _x39 _x37
  have h14 : ¬ p true 5 6 := fun t => c19852 h t _x40 _x30 _x39 _x37
  have h15 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h14)
  have h16 : ¬ p false 0 4 := fun t => c464 h t h7 h3 h15 h0 h4
  have h17 : ¬ p false 4 5 := fun t => c400 h h7 h8 h4 t h15 h3
  have h18 : p true 0 4 := Classical.byContradiction (fun t => c4 h h16 t)
  have h19 : ¬ p true 0 6 := fun t => c19854 h t _x40 _x30 _x39 _x37
  have h20 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h19)
  have h21 : ¬ p false 2 4 := fun t => c442 h h20 h7 t h4 h0 h15
  have h22 : ¬ p false 2 3 := fun t => c322 h h20 h7 t h10 h0 h15
  have h23 : p true 2 3 := Classical.byContradiction (fun t => c12 h h22 t)
  have h24 : ¬ p false 2 5 := fun t => c19829 h t h13 h22 h21 h17 h20 h10 h16 h11 h7 h4
  have h25 : p true 2 5 := Classical.byContradiction (fun t => c14 h h24 t)
  have h26 : ¬ p false 0 5 := fun t => c19855 h t h22 h21 h17 h15 h13 h11 h10 h7 h3 h4
  have h27 : p true 0 5 := Classical.byContradiction (fun t => c5 h h26 t)
  have h28 : ¬ p true 4 6 := fun t => c729 h h27 h18 t _x39 h23 h25
  have h29 : p true 0 1 := Classical.byContradiction (fun t => c14593 h _x40 h25 h9 t h1 h5 h14 h27 h19 h12 _x30 _x37)
  have h30 : p true 1 2 := Classical.byContradiction (fun t => c1389 h t h9 _x30 h1 h19 h2 h28 h14)
  exact c33 h h12 h29 h30 h25 _x40 _x37
theorem c19857 (_x1 : p false 0 1) (_x24 : p true 0 3) (_x6 : p false 0 6) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 1 5 := fun t => c19482 h t
  have h2 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h3 : ¬ p true 2 6 := fun t => c19777 h t _x30 _x37 _x39
  have h4 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h3)
  have h5 : ¬ p true 4 5 := fun t => c19856 h t _x30 _x39 _x37
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h5)
  have h7 : ¬ p false 0 5 := fun t => c18912 h h2 _x6 h4 h6 t
  have h8 : p true 0 5 := Classical.byContradiction (fun t => c5 h h7 t)
  have h9 : ¬ p true 1 3 := fun t => c10284 h h8 t
  have h10 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h9)
  have h11 : ¬ p false 0 4 := fun t => c18951 h h0 h4 h6 _x6 t
  have h12 : p true 0 4 := Classical.byContradiction (fun t => c4 h h11 t)
  have h13 : ¬ p false 2 4 := fun t => c410 h _x6 _x1 h0 h6 t h4
  have h14 : ¬ p false 2 5 := fun t => c398 h _x6 _x1 h2 h6 t h4
  have h15 : p true 2 4 := Classical.byContradiction (fun t => c13 h h13 t)
  have h16 : p true 2 5 := Classical.byContradiction (fun t => c14 h h14 t)
  have h17 : ¬ p true 5 6 := fun t => c705 h h12 _x24 _x39 t h16 h15
  have h18 : ¬ p true 0 6 := fun t => c733 h t h8 h16 h15 _x37 _x39
  have h19 : ¬ p true 4 6 := fun t => c703 h h8 _x24 _x39 t h15 h16
  have h20 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h19)
  have h21 : p true 0 1 := Classical.byContradiction (fun t => c1394 h t h9 _x30 h1 h18 h3 h19 h17)
  have h22 : p true 1 2 := Classical.byContradiction (fun t => c1389 h t h9 _x30 h1 h18 h3 h19 h17)
  have h23 : ¬ p false 3 5 := fun t => c19024 h h20 h4 t h6 h10
  have h24 : ¬ p true 3 5 := fun t => c27 h h8 h21 h22 h15 _x37 t
  exact c17 h h23 h24
theorem c19858 (_x42 : ¬ p true 5 6) (_x28 : ¬ p true 1 2) (_x34 : p true 2 4) (_x17 : ¬ p false 3 5) (_x1 : ¬ p false 0 1) (_x6 : p false 0 6) (_x19 : p false 4 5) (_x36 : ¬ p true 2 6) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 1 5 := fun t => c19482 h t
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h4 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h5 : ¬ p false 0 5 := fun t => c18912 h h3 _x6 h4 _x19 t
  have h6 : p true 0 5 := Classical.byContradiction (fun t => c5 h h5 t)
  have h7 : ¬ p true 1 3 := fun t => c10284 h h6 t
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h7)
  have h9 : ¬ p false 0 4 := fun t => c18951 h h0 h4 _x19 _x6 t
  have h10 : p true 0 4 := Classical.byContradiction (fun t => c4 h h9 t)
  have h11 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h12 : ¬ p false 0 2 := fun t => c18946 h h3 _x6 h11 _x19 t
  have h13 : ¬ p false 3 4 := fun t => c18989 h h11 t _x19 h4 h8
  have h14 : ¬ p false 2 3 := fun t => c800 h h3 h8 t h4 h11 _x19
  have h15 : p true 0 2 := Classical.byContradiction (fun t => c2 h h12 t)
  have h16 : p false 3 6 := Classical.byContradiction (fun t => c982 h _x1 h12 h9 h5 h14 h13 _x17 t)
  have h17 : ¬ p true 4 6 := fun t => c643 h h6 h15 _x34 t _x39 h2
  have h18 : ¬ p false 2 5 := fun t => c820 h h3 h8 h16 h4 t _x19
  have h19 : p true 0 6 := Classical.byContradiction (fun t => c1389 h _x28 h7 _x30 h1 t _x36 h17 _x42)
  have h20 : p true 2 5 := Classical.byContradiction (fun t => c14 h h18 t)
  exact c711 h h19 h10 _x34 h20 h2 _x39
theorem c19859 (_x34 : p true 2 4) (_x17 : ¬ p false 3 5) (_x24 : p true 0 3) (_x6 : p false 0 6) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 1 5 := fun t => c19482 h t
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : ¬ p false 0 1 := fun t => c19857 h t _x24 _x6 _x30 _x39 _x37
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h h3 t)
  have h5 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h6 : ¬ p true 2 6 := fun t => c19777 h t _x30 _x37 _x39
  have h7 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h6)
  have h8 : ¬ p true 4 5 := fun t => c19856 h t _x30 _x39 _x37
  have h9 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h8)
  have h10 : ¬ p false 0 5 := fun t => c18912 h h5 _x6 h7 h9 t
  have h11 : p true 0 5 := Classical.byContradiction (fun t => c5 h h10 t)
  have h12 : ¬ p true 1 3 := fun t => c10284 h h11 t
  have h13 : ¬ p false 0 4 := fun t => c18951 h h0 h7 h9 _x6 t
  have h14 : p true 0 4 := Classical.byContradiction (fun t => c4 h h13 t)
  have h15 : ¬ p true 1 2 := fun t => c27 h h11 h4 t _x34 _x37 h2
  have h16 : p true 5 6 := Classical.byContradiction (fun t => c19858 h t h15 _x34 _x17 h3 _x6 h9 h6 _x30 _x39)
  have h17 : ¬ p true 0 2 := fun t => c637 h h11 t _x34 _x37 _x39 h16
  have h18 : ¬ p true 2 3 := fun t => c709 h h11 h14 _x34 t _x39 h16
  have h19 : ¬ p true 2 5 := fun t => c705 h h14 _x24 _x39 h16 t _x34
  have h20 : ¬ p true 1 6 := fun t => c547 h h14 h4 t h16 h2 _x37
  exact c1189 h h12 _x30 h1 h20 h17 h18 h19 h6
theorem c19860 (_x42 : p true 5 6) (_x34 : ¬ p true 2 4) (_x17 : ¬ p false 3 5) (_x1 : ¬ p false 0 1) (_x6 : p false 0 6) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h3 : ¬ p true 2 6 := fun t => c19777 h t _x30 _x37 _x39
  have h4 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h3)
  have h5 : ¬ p true 4 5 := fun t => c19856 h t _x30 _x39 _x37
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h5)
  have h7 : ¬ p false 0 5 := fun t => c18912 h h2 _x6 h4 h6 t
  have h8 : p true 0 5 := Classical.byContradiction (fun t => c5 h h7 t)
  have h9 : ¬ p true 1 3 := fun t => c10284 h h8 t
  have h10 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h9)
  have h11 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h12 : ¬ p false 3 6 := fun t => c818 h h1 h10 t h4 h11 h6
  have h13 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h14 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h15 : ¬ p false 0 4 := fun t => c18951 h h1 h4 h6 _x6 t
  have h16 : p true 0 4 := Classical.byContradiction (fun t => c4 h h15 t)
  have h17 : ¬ p true 1 6 := fun t => c547 h h16 h14 t _x42 h13 _x37
  have h18 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h17)
  have h19 : ¬ p false 0 2 := fun t => c446 h _x6 t h11 h6 h1 h18
  have h20 : p true 0 2 := Classical.byContradiction (fun t => c2 h h19 t)
  have h21 : ¬ p true 2 5 := fun t => c655 h h16 h20 t _x42 _x39 _x37
  have h22 : ¬ p true 4 6 := fun t => c16841 h h8 _x34 _x30 _x42 h21 h20 h0 t h3 _x37 h9 h13 h14
  have h23 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h21)
  have h24 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h22)
  have h25 : ¬ p false 3 4 := fun t => c808 h h1 h10 t h24 h4 h23
  have h26 : ¬ p false 2 3 := fun t => c798 h h1 h10 t h4 h24 h6
  exact c982 h _x1 h19 h15 h7 h26 h25 _x17 h12
theorem c19861 (_x17 : ¬ p false 3 5) (_x24 : p true 0 3) (_x6 : p false 0 6) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 0 1 := fun t => c19857 h t _x24 _x6 _x30 _x39 _x37
  have h2 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h3 : ¬ p true 2 6 := fun t => c19777 h t _x30 _x37 _x39
  have h4 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h3)
  have h5 : ¬ p true 4 5 := fun t => c19856 h t _x30 _x39 _x37
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h5)
  have h7 : ¬ p false 0 5 := fun t => c18912 h h2 _x6 h4 h6 t
  have h8 : p true 0 5 := Classical.byContradiction (fun t => c5 h h7 t)
  have h9 : ¬ p true 1 3 := fun t => c10284 h h8 t
  have h10 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h9)
  have h11 : ¬ p false 0 4 := fun t => c18951 h h0 h4 h6 _x6 t
  have h12 : ¬ p true 2 4 := fun t => c19859 h t _x17 _x24 _x6 _x30 _x39 _x37
  have h13 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h12)
  have h14 : ¬ p false 3 6 := fun t => c818 h h0 h10 t h4 h13 h6
  have h15 : ¬ p true 5 6 := fun t => c19860 h t h12 _x17 h1 _x6 _x30 _x39 _x37
  have h16 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h15)
  have h17 : ¬ p false 0 2 := fun t => c18946 h h2 _x6 h16 h6 t
  have h18 : ¬ p false 3 4 := fun t => c18989 h h16 t h6 h4 h10
  have h19 : ¬ p false 2 3 := fun t => c800 h h2 h10 t h4 h16 h6
  exact c982 h h1 h17 h11 h7 h19 h18 _x17 h14
theorem c19862 (_x13 : p false 2 4) (_x17 : p false 3 5) (_x1 : ¬ p false 0 1) (_x3 : ¬ p false 0 3) (_x6 : p false 0 6) (_x19 : p false 4 5) (_x15 : p false 2 6) (_x9 : p false 1 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 3 6 := fun t => c19022 h _x9 t _x15 _x19 _x17
  have h2 : ¬ p false 0 5 := fun t => c18912 h _x9 _x6 _x15 _x19 t
  have h3 : p true 0 5 := Classical.byContradiction (fun t => c5 h h2 t)
  have h4 : ¬ p true 1 3 := fun t => c10284 h h3 t
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h4)
  have h6 : ¬ p false 4 6 := fun t => c19024 h t _x15 _x17 _x19 h5
  have h7 : ¬ p false 0 4 := fun t => c18951 h h0 _x15 _x19 _x6 t
  have h8 : ¬ p false 5 6 := fun t => c816 h _x9 h5 _x17 t _x15 _x13
  have h9 : ¬ p false 1 6 := fun t => c814 h t h5 _x17 _x19 _x13 _x15
  exact c1118 h _x1 _x3 h7 h2 h9 h1 h6 h8
theorem c19863 (_x21 : ¬ p false 5 6) (_x3 : ¬ p false 0 3) (_x6 : p false 0 6) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h2 : ¬ p true 2 6 := fun t => c19777 h t _x30 _x37 _x39
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h2)
  have h4 : ¬ p true 4 5 := fun t => c19856 h t _x30 _x39 _x37
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h4)
  have h6 : ¬ p false 0 5 := fun t => c18912 h h1 _x6 h3 h5 t
  have h7 : p true 0 5 := Classical.byContradiction (fun t => c5 h h6 t)
  have h8 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h9 : ¬ p true 1 3 := fun t => c10284 h h7 t
  have h10 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h9)
  have h11 : p false 3 5 := Classical.byContradiction (fun t => c19861 h t h8 _x6 _x30 _x39 _x37)
  have h12 : ¬ p false 4 6 := fun t => c19024 h t h3 h11 h5 h10
  have h13 : p true 4 6 := Classical.byContradiction (fun t => c20 h h12 t)
  have h14 : ¬ p false 0 1 := fun t => c19857 h t h8 _x6 _x30 _x39 _x37
  have h15 : ¬ p false 2 4 := fun t => c19862 h t h11 h14 _x3 _x6 h5 h3 h1
  have h16 : p true 2 4 := Classical.byContradiction (fun t => c13 h h15 t)
  have h17 : ¬ p true 2 5 := fun t => c703 h h7 h8 _x39 h13 h16 t
  have h18 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h17)
  have h19 : ¬ p false 3 6 := fun t => c19022 h h1 t h3 h5 h11
  have h20 : ¬ p false 0 4 := fun t => c18951 h h0 h3 h5 _x6 t
  have h21 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h22 : p false 1 6 := Classical.byContradiction (fun t => c1118 h h14 _x3 h20 h6 t h19 h12 _x21)
  have h23 : ¬ p true 0 2 := fun t => c637 h h7 t h16 _x37 _x39 h21
  have h24 : ¬ p false 0 2 := fun t => c454 h _x6 t h18 h5 h1 h22
  exact c2 h h24 h23
theorem c19864 (_x3 : ¬ p false 0 3) (_x6 : p false 0 6) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h1 : ¬ p true 2 6 := fun t => c19777 h t _x30 _x37 _x39
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h1)
  have h3 : ¬ p true 4 5 := fun t => c19856 h t _x30 _x39 _x37
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h3)
  have h5 : ¬ p false 0 5 := fun t => c18912 h h0 _x6 h2 h4 t
  have h6 : p true 0 5 := Classical.byContradiction (fun t => c5 h h5 t)
  have h7 : ¬ p true 1 3 := fun t => c10284 h h6 t
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h7)
  have h9 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h10 : ¬ p false 0 1 := fun t => c19857 h t h9 _x6 _x30 _x39 _x37
  have h11 : p true 0 1 := Classical.byContradiction (fun t => c1 h h10 t)
  have h12 : p false 3 5 := Classical.byContradiction (fun t => c19861 h t h9 _x6 _x30 _x39 _x37)
  have h13 : ¬ p false 4 6 := fun t => c19024 h t h2 h12 h4 h8
  have h14 : p true 4 6 := Classical.byContradiction (fun t => c20 h h13 t)
  have h15 : ¬ p false 2 4 := fun t => c19862 h t h12 h10 _x3 _x6 h4 h2 h0
  have h16 : p true 2 4 := Classical.byContradiction (fun t => c13 h h15 t)
  have h17 : ¬ p true 2 5 := fun t => c703 h h6 h9 _x39 h14 h16 t
  have h18 : ¬ p true 1 2 := fun t => c149 h h9 h11 t h16 h14 _x39
  have h19 : p false 5 6 := Classical.byContradiction (fun t => c19863 h t _x3 _x6 _x30 _x39 _x37)
  have h20 : ¬ p false 0 2 := fun t => c18946 h h0 _x6 h19 h4 t
  have h21 : ¬ p false 2 3 := fun t => c800 h h0 h8 t h2 h19 h4
  have h22 : p true 0 2 := Classical.byContradiction (fun t => c2 h h20 t)
  have h23 : p true 2 3 := Classical.byContradiction (fun t => c12 h h21 t)
  have h24 : ¬ p true 3 5 := fun t => c643 h h6 h22 h16 h14 _x39 t
  exact c16735 h h23 h24 h3 _x30 h17 h18 _x37 h22 h6 h14 h7 h11
theorem c19865 (_x6 : p false 0 6) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 4 5 := fun t => c19856 h t _x30 _x39 _x37
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h1)
  have h3 : ¬ p true 2 6 := fun t => c19777 h t _x30 _x37 _x39
  have h4 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h3)
  have h5 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h6 : ¬ p false 0 5 := fun t => c18912 h h5 _x6 h4 h2 t
  have h7 : ¬ p false 0 4 := fun t => c18951 h h0 h4 h2 _x6 t
  have h8 : p true 0 5 := Classical.byContradiction (fun t => c5 h h6 t)
  have h9 : ¬ p true 1 3 := fun t => c10284 h h8 t
  have h10 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h9)
  have h11 : p false 0 3 := Classical.byContradiction (fun t => c19864 h t _x6 _x30 _x39 _x37)
  have h12 : ¬ p false 5 6 := fun t => c550 h _x6 h11 h10 h5 h2 t
  have h13 : ¬ p false 4 6 := fun t => c554 h _x6 h11 h10 h0 h2 t
  have h14 : ¬ p false 3 5 := fun t => c19016 h h0 _x6 t h11 h4
  have h15 : ¬ p false 2 5 := fun t => c350 h _x6 h11 h10 h0 t h4
  have h16 : ¬ p false 3 4 := fun t => c19032 h h5 t h11 _x6 h4
  have h17 : ¬ p false 2 4 := fun t => c230 h _x6 h11 h10 h5 t h4
  exact c1768 h h7 h17 h16 h13 h6 h15 h14 h12
theorem c19866 (_x34 : p true 2 4) (_x26 : p true 0 5) (_x42 : p true 5 6) (_x3 : p false 0 3) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 3 := fun t => c10284 h _x26 t
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h0)
  have h2 : ¬ p false 0 6 := fun t => c19865 h t _x30 _x39 _x37
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c6 h h2 t)
  have h4 : ¬ p true 4 5 := fun t => c19856 h t _x30 _x39 _x37
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h4)
  have h6 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h7 : ¬ p true 0 2 := fun t => c637 h _x26 t _x34 _x37 _x39 _x42
  have h8 : ¬ p true 2 5 := fun t => c733 h h3 _x26 t _x34 _x37 _x39
  have h9 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h7)
  have h10 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h8)
  exact c104 h _x3 h9 h10 h5 h6 h1
theorem c19867 (_x38 : p true 3 5) (_x23 : p true 0 2) (_x34 : ¬ p true 2 4) (_x26 : p true 0 5) (_x41 : p true 4 6) (_x42 : p true 5 6) (_x27 : p true 0 6) (_x36 : ¬ p true 2 6) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : ¬ p true 2 3 := fun t => c625 h _x26 _x23 t _x37 _x41 _x42
  have h2 : ¬ p true 1 3 := fun t => c10284 h _x26 t
  have h3 : ¬ p true 2 5 := fun t => c647 h _x27 _x23 t _x38 _x37 _x41
  have h4 : ¬ p true 0 1 := fun t => c16841 h _x26 _x34 _x30 _x42 h3 _x23 h0 _x41 _x36 _x37 h2 _x38 t
  exact c1207 h h4 h2 _x30 h0 h1 _x34 h3 _x36
theorem c19868 (_x26 : p true 0 5) (_x20 : ¬ p false 4 6) (_x21 : ¬ p false 5 6) (_x3 : p false 0 3) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h2 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h3 : ¬ p false 0 6 := fun t => c19865 h t _x30 _x39 _x37
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c6 h h3 t)
  have h5 : ¬ p true 4 5 := fun t => c19856 h t _x30 _x39 _x37
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h5)
  have h7 : ¬ p true 2 6 := fun t => c19777 h t _x30 _x37 _x39
  have h8 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h7)
  have h9 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h10 : ¬ p true 1 3 := fun t => c10284 h _x26 t
  have h11 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h10)
  have h12 : ¬ p true 2 4 := fun t => c19866 h t _x26 h2 _x3 _x30 _x39 _x37
  have h13 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h12)
  have h14 : ¬ p false 0 5 := fun t => c18921 h _x3 h13 h11 h6 t
  have h15 : ¬ p false 0 2 := fun t => c96 h _x3 t h13 h6 h0 h11
  have h16 : ¬ p false 3 6 := fun t => c818 h h0 h11 t h8 h13 h6
  have h17 : p true 0 2 := Classical.byContradiction (fun t => c2 h h15 t)
  have h18 : ¬ p true 2 3 := fun t => c625 h _x26 h17 t _x37 h1 h2
  have h19 : ¬ p true 3 5 := fun t => c19867 h t h17 h12 _x26 h1 h2 h4 h7 _x30 _x37
  have h20 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h18)
  have h21 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h19)
  have h22 : ¬ p false 0 4 := fun t => c19012 h h0 _x3 h20 t h6
  have h23 : ¬ p false 1 6 := fun t => c844 h t h9 h6 h21 h20 h8
  have h24 : ¬ p false 0 1 := fun t => c66 h _x3 t h0 h6 h13 h20
  exact c1123 h h24 h15 h22 h14 h23 h16 _x20 _x21
theorem c19869 (_x13 : p false 2 4) (_x5 : p false 0 5) (_x3 : p false 0 3) (_x6 : ¬ p false 0 6) (_x19 : p false 4 5) (_x15 : p false 2 6) (_x9 : p false 1 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 2 3 := fun t => c18919 h _x9 t _x3 _x5 _x19
  have h2 : ¬ p false 3 6 := fun t => c18923 h h0 t _x3 _x5 _x15
  have h3 : ¬ p false 1 3 := fun t => c18921 h _x3 _x13 t _x19 _x5
  have h4 : ¬ p false 3 4 := fun t => c18922 h h0 t _x13 _x3 _x5
  have h5 : p true 1 3 := Classical.byContradiction (fun t => c8 h h3 t)
  have h6 : ¬ p false 0 2 := fun t => c18646 h _x9 h5 _x15 _x3 t _x19
  have h7 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t _x6 h5)
  have h8 : ¬ p false 0 1 := fun t => c19026 h t _x3 _x19 _x13 h7
  have h9 : ¬ p false 0 4 := fun t => c19003 h h0 _x3 t h7 _x13
  exact c980 h h8 h6 h9 _x6 h3 h1 h4 h2
theorem c19870 (_x29 : p true 1 3) (_x17 : p false 3 5) (_x14 : p false 2 5) (_x23 : p true 0 2) (_x34 : p true 2 4) (_x33 : p true 2 3) (_x41 : p true 4 6) (_x3 : p false 0 3) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h1 : ¬ p false 0 4 := fun t => c19006 h _x3 t h0 _x14 _x17
  have h2 : ¬ p false 0 6 := fun t => c19865 h t _x30 _x39 _x37
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c6 h h2 t)
  have h4 : ¬ p true 0 1 := fun t => c155 h h3 t _x29 _x33 _x34 _x41
  have h5 : ¬ p true 1 2 := fun t => c191 h h3 _x23 t _x29 _x37 _x41
  exact c19641 h _x14 _x17 h5 h3 h1 _x29 _x3 h4 _x34 _x30 _x39 _x37
theorem c19871 (_x2 : ¬ p false 0 2) (_x20 : ¬ p false 4 6) (_x21 : ¬ p false 5 6) (_x3 : p false 0 3) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h2 : ¬ p true 2 6 := fun t => c19777 h t _x30 _x37 _x39
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h2)
  have h4 : ¬ p true 4 5 := fun t => c19856 h t _x30 _x39 _x37
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h4)
  have h6 : ¬ p false 0 6 := fun t => c19865 h t _x30 _x39 _x37
  have h7 : ¬ p true 0 5 := fun t => c19868 h t _x20 _x21 _x3 _x30 _x39 _x37
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h7)
  have h9 : ¬ p false 2 4 := fun t => c19869 h t h8 _x3 h6 h5 h3 h1
  have h10 : p true 2 4 := Classical.byContradiction (fun t => c13 h h9 t)
  have h11 : ¬ p false 2 3 := fun t => c18919 h h1 t _x3 h8 h5
  have h12 : p true 2 3 := Classical.byContradiction (fun t => c12 h h11 t)
  have h13 : ¬ p false 3 6 := fun t => c18923 h h0 t _x3 h8 h3
  have h14 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h15 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h16 : p true 0 6 := Classical.byContradiction (fun t => c6 h h6 t)
  have h17 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h18 : p false 2 5 := Classical.byContradiction (fun t => c1568 h _x2 h11 h9 t h6 h13 _x20 _x21)
  have h19 : ¬ p true 3 5 := fun t => c635 h h16 h17 h10 _x37 t h15
  have h20 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h19)
  have h21 : ¬ p false 0 4 := fun t => c19006 h _x3 t h1 h18 h20
  have h22 : p true 0 4 := Classical.byContradiction (fun t => c4 h h21 t)
  have h23 : ¬ p true 2 5 := fun t => c655 h h22 h17 t h15 _x39 _x37
  have h24 : ¬ p true 1 3 := fun t => c19870 h t h20 h18 h17 h10 h12 h14 _x3 _x30 _x39 _x37
  have h25 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h24)
  have h26 : p true 0 1 := Classical.byContradiction (fun t => c19619 h h3 h7 h12 h23 h22 h20 h17 h16 h24 _x3 t h10 _x30 _x39 _x37)
  have h27 : ¬ p false 1 6 := fun t => c352 h h8 _x3 h25 t h3 h18
  have h28 : ¬ p true 1 6 := fun t => c185 h h17 h26 t _x39 _x37 h10
  exact c11 h h27 h28
theorem c19872 (_x20 : ¬ p false 4 6) (_x21 : ¬ p false 5 6) (_x3 : p false 0 3) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h1 : ¬ p false 0 6 := fun t => c19865 h t _x30 _x39 _x37
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c6 h h1 t)
  have h3 : ¬ p true 4 5 := fun t => c19856 h t _x30 _x39 _x37
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h3)
  have h5 : ¬ p true 2 6 := fun t => c19777 h t _x30 _x37 _x39
  have h6 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h5)
  have h7 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h8 : ¬ p true 0 5 := fun t => c19868 h t _x20 _x21 _x3 _x30 _x39 _x37
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h8)
  have h10 : ¬ p false 2 3 := fun t => c18919 h h7 t _x3 h9 h4
  have h11 : p true 2 3 := Classical.byContradiction (fun t => c12 h h10 t)
  have h12 : ¬ p false 2 4 := fun t => c19869 h t h9 _x3 h1 h4 h6 h7
  have h13 : p true 2 4 := Classical.byContradiction (fun t => c13 h h12 t)
  have h14 : p false 0 2 := Classical.byContradiction (fun t => c19871 h t _x20 _x21 _x3 _x30 _x39 _x37)
  have h15 : ¬ p false 3 5 := fun t => c19028 h t h7 _x3 h4 h14
  have h16 : p true 0 4 := Classical.byContradiction (fun t => c17407 h t _x3 h14)
  have h17 : p true 3 5 := Classical.byContradiction (fun t => c17 h h15 t)
  exact c707 h h2 h16 h13 h11 h17 h0
theorem c19873 (_x34 : p true 2 4) (_x21 : ¬ p false 5 6) (_x3 : p false 0 3) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c19872 h t _x21 _x3 _x30 _x39 _x37)
  have h2 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h3 : ¬ p false 0 6 := fun t => c19865 h t _x30 _x39 _x37
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c6 h h3 t)
  have h5 : ¬ p true 2 6 := fun t => c19777 h t _x30 _x37 _x39
  have h6 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h5)
  have h7 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h8 : ¬ p true 0 5 := fun t => c19866 h _x34 t h2 _x3 _x30 _x39 _x37
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h8)
  have h10 : ¬ p false 0 2 := fun t => c462 h h9 t h6 h1 h7 h0
  have h11 : ¬ p false 0 4 := fun t => c18909 h h1 h0 h6 h9 t
  have h12 : p true 0 2 := Classical.byContradiction (fun t => c2 h h10 t)
  have h13 : p true 0 4 := Classical.byContradiction (fun t => c4 h h11 t)
  have h14 : ¬ p true 3 5 := fun t => c635 h h4 h12 _x34 _x37 t h2
  have h15 : ¬ p true 2 5 := fun t => c655 h h13 h12 t h2 _x39 _x37
  have h16 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h14)
  have h17 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h15)
  exact c19814 h h1 h17 h6 h7 h16
theorem c19874 (_x21 : ¬ p false 5 6) (_x3 : p false 0 3) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 0 6 := fun t => c19865 h t _x30 _x39 _x37
  have h2 : ¬ p true 4 5 := fun t => c19856 h t _x30 _x39 _x37
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h2)
  have h4 : ¬ p true 2 6 := fun t => c19777 h t _x30 _x37 _x39
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h4)
  have h6 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h7 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h8 : p false 4 6 := Classical.byContradiction (fun t => c19872 h t _x21 _x3 _x30 _x39 _x37)
  have h9 : ¬ p true 2 4 := fun t => c19873 h t _x21 _x3 _x30 _x39 _x37
  have h10 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h9)
  have h11 : ¬ p false 0 5 := fun t => c19869 h h10 t _x3 h1 h3 h5 h6
  have h12 : p true 0 5 := Classical.byContradiction (fun t => c5 h h11 t)
  have h13 : ¬ p true 1 3 := fun t => c10284 h h12 t
  have h14 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h13)
  have h15 : ¬ p false 3 5 := fun t => c19024 h h8 h5 t h3 h14
  have h16 : ¬ p false 0 2 := fun t => c224 h _x3 t h5 h8 h6 h14
  have h17 : ¬ p false 0 4 := fun t => c19009 h h8 _x3 h5 t h14
  have h18 : ¬ p false 2 3 := fun t => c798 h h0 h14 t h5 h8 h3
  have h19 : ¬ p false 3 6 := fun t => c818 h h0 h14 t h5 h10 h3
  have h20 : p true 0 2 := Classical.byContradiction (fun t => c2 h h16 t)
  have h21 : p true 0 4 := Classical.byContradiction (fun t => c4 h h17 t)
  have h22 : p false 3 4 := Classical.byContradiction (fun t => c962 h h16 h17 h11 h1 h18 t h15 h19)
  have h23 : ¬ p true 2 5 := fun t => c655 h h21 h20 t h7 _x39 _x37
  have h24 : ¬ p false 2 5 := fun t => c808 h h0 h14 h22 h8 h5 t
  exact c14 h h24 h23
theorem c19875 (_x13 : p false 2 4) (_x21 : p false 5 6) (_x3 : p false 0 3) (_x6 : ¬ p false 0 6) (_x19 : p false 4 5) (_x15 : p false 2 6) (_x9 : p false 1 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 0 5 := fun t => c19869 h _x13 t _x3 _x6 _x19 _x15 _x9
  have h2 : p true 0 5 := Classical.byContradiction (fun t => c5 h h1 t)
  have h3 : ¬ p true 1 3 := fun t => c10284 h h2 t
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h3)
  have h5 : ¬ p false 0 2 := fun t => c96 h _x3 t _x13 _x19 h0 h4
  have h6 : ¬ p false 3 6 := fun t => c818 h h0 h4 t _x15 _x13 _x19
  have h7 : ¬ p false 3 4 := fun t => c18989 h _x21 t _x19 _x15 h4
  have h8 : ¬ p false 2 3 := fun t => c800 h _x9 h4 t _x15 _x21 _x19
  have h9 : ¬ p false 3 5 := fun t => c816 h _x9 h4 t _x21 _x15 _x13
  have h10 : p false 0 1 := Classical.byContradiction (fun t => c972 h t h5 h1 _x6 h8 h7 h9 h6)
  have h11 : p false 0 4 := Classical.byContradiction (fun t => c962 h h5 t h1 _x6 h8 h7 h9 h6)
  exact c18973 h _x21 _x15 _x19 h11 h10
theorem c19876 (_x17 : ¬ p false 3 5) (_x2 : ¬ p false 0 2) (_x3 : p false 0 3) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h2 : ¬ p true 2 6 := fun t => c19777 h t _x30 _x37 _x39
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h2)
  have h4 : ¬ p true 4 5 := fun t => c19856 h t _x30 _x39 _x37
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h4)
  have h6 : ¬ p false 0 6 := fun t => c19865 h t _x30 _x39 _x37
  have h7 : p false 5 6 := Classical.byContradiction (fun t => c19874 h t _x3 _x30 _x39 _x37)
  have h8 : ¬ p false 2 4 := fun t => c19875 h t h7 _x3 h6 h5 h3 h1
  have h9 : p true 2 4 := Classical.byContradiction (fun t => c13 h h8 t)
  have h10 : p true 0 6 := Classical.byContradiction (fun t => c6 h h6 t)
  have h11 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h12 : ¬ p true 1 3 := fun t => c6727 h _x17 h6 t
  have h13 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h12)
  have h14 : ¬ p false 0 5 := fun t => c18940 h _x3 h7 h3 h13 t
  have h15 : ¬ p false 3 4 := fun t => c18989 h h7 t h5 h3 h13
  have h16 : ¬ p false 2 3 := fun t => c800 h h1 h13 t h3 h7 h5
  have h17 : ¬ p true 4 6 := fun t => c16487 h _x3 h9 h7 _x39 h11 t h0 h13 h3
  have h18 : p true 0 5 := Classical.byContradiction (fun t => c5 h h14 t)
  have h19 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h17)
  have h20 : ¬ p true 2 5 := fun t => c733 h h10 h18 t h9 _x37 _x39
  have h21 : ¬ p false 0 4 := fun t => c556 h t _x3 h13 h0 h7 h19
  have h22 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h20)
  have h23 : p false 3 6 := Classical.byContradiction (fun t => c962 h _x2 h21 h14 h6 h16 h15 _x17 t)
  exact c820 h h1 h13 h23 h3 h22 h5
theorem c19877 (_x2 : ¬ p false 0 2) (_x3 : p false 0 3) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h2 : ¬ p true 2 6 := fun t => c19777 h t _x30 _x37 _x39
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h2)
  have h4 : ¬ p true 4 5 := fun t => c19856 h t _x30 _x39 _x37
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h4)
  have h6 : ¬ p false 0 6 := fun t => c19865 h t _x30 _x39 _x37
  have h7 : p false 5 6 := Classical.byContradiction (fun t => c19874 h t _x3 _x30 _x39 _x37)
  have h8 : ¬ p false 2 4 := fun t => c19875 h t h7 _x3 h6 h5 h3 h1
  have h9 : p true 2 4 := Classical.byContradiction (fun t => c13 h h8 t)
  have h10 : p true 0 6 := Classical.byContradiction (fun t => c6 h h6 t)
  have h11 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h12 : p false 3 5 := Classical.byContradiction (fun t => c19876 h t _x2 _x3 _x30 _x39 _x37)
  have h13 : ¬ p false 0 1 := fun t => c18985 h h7 _x3 t h3 h12
  have h14 : ¬ p false 3 6 := fun t => c19022 h h1 t h3 h5 h12
  have h15 : ¬ p false 3 4 := fun t => c18981 h h7 t h12 h3 h1
  have h16 : p true 0 1 := Classical.byContradiction (fun t => c1 h h13 t)
  have h17 : ¬ p true 1 2 := fun t => c147 h h10 h16 t h9 _x37 _x39
  have h18 : ¬ p true 1 6 := fun t => c185 h h11 h16 t _x39 _x37 h9
  have h19 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h18)
  have h20 : ¬ p false 0 4 := fun t => c576 h t _x3 h12 h7 h19 h1
  have h21 : ¬ p false 2 3 := fun t => c844 h h19 h1 h5 h12 t h3
  have h22 : p false 1 3 := Classical.byContradiction (fun t => c980 h h13 _x2 h20 h6 t h21 h15 h14)
  have h23 : ¬ p false 0 5 := fun t => c18940 h _x3 h7 h3 h22 t
  have h24 : ¬ p false 4 6 := fun t => c19024 h t h3 h12 h5 h22
  have h25 : p true 0 5 := Classical.byContradiction (fun t => c5 h h23 t)
  have h26 : p true 4 6 := Classical.byContradiction (fun t => c20 h h24 t)
  have h27 : ¬ p true 1 3 := fun t => c10284 h h25 t
  have h28 : ¬ p true 2 5 := fun t => c733 h h10 h25 t h9 _x37 _x39
  have h29 : ¬ p true 3 5 := fun t => c16487 h _x3 h9 h7 _x39 t h26 h0 h22 h3
  exact c19493 h h4 h28 h17 h27 h29 h18 h11 h9 _x30 _x39 _x37
theorem c19878 (_x3 : p false 0 3) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 4 5 := fun t => c19856 h t _x30 _x39 _x37
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h1)
  have h3 : ¬ p true 2 6 := fun t => c19777 h t _x30 _x37 _x39
  have h4 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h3)
  have h5 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h6 : p false 5 6 := Classical.byContradiction (fun t => c19874 h t _x3 _x30 _x39 _x37)
  have h7 : p false 0 2 := Classical.byContradiction (fun t => c19877 h t _x3 _x30 _x39 _x37)
  have h8 : ¬ p false 1 3 := fun t => c344 h _x3 h7 h4 h6 h0 t
  have h9 : ¬ p true 1 3 := fun t => c18646 h h5 t h4 _x3 h7 h2
  exact c8 h h8 h9
theorem c19879 (_x34 : p true 2 4) (_x29 : ¬ p true 1 3) (_x21 : p false 5 6) (_x2 : p false 0 2) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 2 6 := fun t => c19777 h t _x30 _x37 _x39
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h1)
  have h3 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h4 : ¬ p true 4 5 := fun t => c19856 h t _x30 _x39 _x37
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h4)
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h7 : ¬ p false 2 3 := fun t => c800 h h3 h6 t h2 _x21 h5
  have h8 : p true 2 3 := Classical.byContradiction (fun t => c12 h h7 t)
  have h9 : ¬ p false 3 4 := fun t => c18989 h _x21 t h5 h2 h6
  have h10 : ¬ p false 0 1 := fun t => c400 h _x2 t h3 h5 _x21 h2
  have h11 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t h10)
  have h12 : p true 0 1 := Classical.byContradiction (fun t => c1 h h10 t)
  have h13 : ¬ p false 0 4 := fun t => c464 h t _x2 h2 _x21 h0 h3
  have h14 : ¬ p false 0 6 := fun t => c19865 h t _x30 _x39 _x37
  have h15 : p true 0 6 := Classical.byContradiction (fun t => c6 h h14 t)
  have h16 : ¬ p true 1 2 := fun t => c147 h h15 h12 t _x34 _x37 _x39
  have h17 : ¬ p true 1 6 := fun t => c183 h h11 h12 t _x39 h8 _x34
  have h18 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h17)
  have h19 : ¬ p false 0 5 := fun t => c458 h t _x2 h2 h18 h3 h5
  have h20 : p true 0 5 := Classical.byContradiction (fun t => c5 h h19 t)
  have h21 : ¬ p true 2 5 := fun t => c733 h h15 h20 t _x34 _x37 _x39
  have h22 : ¬ p true 5 6 := fun t => c709 h h20 h11 _x34 h8 _x39 t
  have h23 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h21)
  have h24 : p true 3 5 := Classical.byContradiction (fun t => c1337 h h16 _x29 _x30 h17 h21 t h4 h22)
  have h25 : ¬ p false 3 6 := fun t => c820 h h3 h6 t h2 h23 h5
  have h26 : ¬ p true 4 6 := fun t => c735 h h15 h20 h24 h8 _x34 t
  have h27 : p false 3 5 := Classical.byContradiction (fun t => c967 h h10 h13 h19 h14 h7 h9 t h25)
  have h28 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h26)
  exact c19024 h h28 h2 h27 h5 h6
theorem c19880 (_x29 : ¬ p true 1 3) (_x21 : p false 5 6) (_x2 : p false 0 2) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 1 5 := fun t => c19482 h t
  have h2 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h3 : ¬ p true 4 5 := fun t => c19856 h t _x30 _x39 _x37
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h3)
  have h5 : ¬ p true 2 6 := fun t => c19777 h t _x30 _x37 _x39
  have h6 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h5)
  have h7 : ¬ p false 0 1 := fun t => c400 h _x2 t h2 h4 _x21 h6
  have h8 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t h7)
  have h9 : p true 0 1 := Classical.byContradiction (fun t => c1 h h7 t)
  have h10 : ¬ p false 0 4 := fun t => c464 h t _x2 h6 _x21 h0 h2
  have h11 : ¬ p false 0 6 := fun t => c19865 h t _x30 _x39 _x37
  have h12 : p true 0 6 := Classical.byContradiction (fun t => c6 h h11 t)
  have h13 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h14 : ¬ p false 3 4 := fun t => c18989 h _x21 t h4 h6 h13
  have h15 : ¬ p false 2 3 := fun t => c800 h h2 h13 t h6 _x21 h4
  have h16 : p true 2 3 := Classical.byContradiction (fun t => c12 h h15 t)
  have h17 : ¬ p true 2 4 := fun t => c19879 h t _x29 _x21 _x2 _x30 _x39 _x37
  have h18 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h17)
  have h19 : ¬ p false 3 6 := fun t => c818 h h0 h13 t h6 h18 h4
  have h20 : ¬ p false 3 5 := fun t => c816 h h2 h13 t _x21 h6 h18
  have h21 : p true 3 5 := Classical.byContradiction (fun t => c17 h h20 t)
  have h22 : p false 0 5 := Classical.byContradiction (fun t => c967 h h7 h10 t h11 h15 h14 h20 h19)
  have h23 : ¬ p false 4 6 := fun t => c462 h h22 _x2 h6 t h2 h0
  have h24 : ¬ p false 1 6 := fun t => c458 h h22 _x2 h6 t h2 h4
  have h25 : p true 4 6 := Classical.byContradiction (fun t => c20 h h23 t)
  have h26 : p true 1 6 := Classical.byContradiction (fun t => c11 h h24 t)
  have h27 : ¬ p true 1 2 := fun t => c143 h h12 h9 t h16 _x37 h25
  have h28 : ¬ p true 0 2 := fun t => c189 h t h9 h26 h25 _x37 h16
  have h29 : ¬ p true 5 6 := fun t => c547 h h8 h9 h26 t h21 _x37
  have h30 : ¬ p true 0 5 := fun t => c543 h t h9 h26 h25 _x37 h21
  exact c1549 h h28 h27 h17 h5 h30 h1 h3 h29
theorem c19882 (_x34 : p true 2 4) (_x32 : p true 1 6) (_x41 : p true 4 6) (_x29 : p true 1 3) (_x25 : p true 0 4) (_x22 : p true 0 1) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h2 : ¬ p false 0 3 := fun t => c19878 h t _x30 _x39 _x37
  have h3 : p true 0 3 := Classical.byContradiction (fun t => c3 h h2 t)
  have h4 : ¬ p false 0 6 := fun t => c19865 h t _x30 _x39 _x37
  have h5 : p true 0 6 := Classical.byContradiction (fun t => c6 h h4 t)
  have h6 : ¬ p true 4 5 := fun t => c19856 h t _x30 _x39 _x37
  have h7 : ¬ p true 2 6 := fun t => c19777 h t _x30 _x37 _x39
  have h8 : ¬ p true 1 2 := fun t => c147 h h5 _x22 t _x34 _x37 _x39
  have h9 : ¬ p true 2 3 := fun t => c183 h _x25 _x22 _x32 _x39 t _x34
  have h10 : ¬ p true 0 2 := fun t => c165 h t _x22 _x29 _x39 _x41 _x34
  have h11 : p true 5 6 := Classical.byContradiction (fun t => c11921 h _x32 t _x22 _x25 _x39 _x41 h3 _x34 _x29)
  have h12 : p true 3 5 := Classical.byContradiction (fun t => c1556 h h10 h8 h9 h7 h1 h0 t h6)
  exact c547 h _x25 _x22 _x32 h11 h12 _x37
theorem c19883 (_x38 : p true 3 5) (_x33 : ¬ p true 2 3) (_x34 : ¬ p true 2 4) (_x41 : p true 4 6) (_x29 : p true 1 3) (_x25 : p true 0 4) (_x22 : p true 0 1) (_x40 : ¬ p true 4 5) (_x36 : ¬ p true 2 6) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h3 : ¬ p true 5 6 := fun t => c509 h _x25 _x22 _x29 _x38 t _x41
  have h4 : ¬ p true 0 2 := fun t => c5792 h h1 _x29 _x38 t
  exact c1544 h h4 _x33 _x34 _x36 h2 h0 _x40 h3
theorem c19884 (_x33 : ¬ p true 2 3) (_x34 : ¬ p true 2 4) (_x41 : p true 4 6) (_x29 : p true 1 3) (_x25 : p true 0 4) (_x22 : p true 0 1) (_x27 : p true 0 6) (_x40 : ¬ p true 4 5) (_x36 : ¬ p true 2 6) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h2 : ¬ p true 3 5 := fun t => c19883 h t _x33 _x34 _x41 _x29 _x25 _x22 _x40 _x36
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c1546 h t _x33 _x34 _x36 h1 h0 h2 _x40)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c1541 h t _x33 _x34 _x36 h1 h0 h2 _x40)
  exact c191 h _x27 h3 h4 _x29 _x37 _x41
theorem c19885 (_x21 : p false 5 6) (_x2 : p false 0 2) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 1 5 := fun t => c19482 h t
  have h2 : ¬ p false 0 6 := fun t => c19865 h t _x30 _x39 _x37
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c6 h h2 t)
  have h4 : ¬ p true 4 5 := fun t => c19856 h t _x30 _x39 _x37
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h4)
  have h6 : ¬ p true 2 6 := fun t => c19777 h t _x30 _x37 _x39
  have h7 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h6)
  have h8 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h9 : ¬ p false 0 1 := fun t => c400 h _x2 t h8 h5 _x21 h7
  have h10 : p true 0 1 := Classical.byContradiction (fun t => c1 h h9 t)
  have h11 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t h9)
  have h12 : p true 1 3 := Classical.byContradiction (fun t => c19880 h t _x21 _x2 _x30 _x39 _x37)
  have h13 : ¬ p true 0 5 := fun t => c10284 h t h12
  have h14 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h13)
  have h15 : ¬ p false 4 6 := fun t => c462 h h14 _x2 h7 t h8 h0
  have h16 : ¬ p false 1 6 := fun t => c458 h h14 _x2 h7 t h8 h5
  have h17 : p true 4 6 := Classical.byContradiction (fun t => c20 h h15 t)
  have h18 : p true 1 6 := Classical.byContradiction (fun t => c11 h h16 t)
  have h19 : ¬ p true 2 4 := fun t => c19882 h t h18 h17 h12 h11 h10 _x30 _x39 _x37
  have h20 : p true 2 3 := Classical.byContradiction (fun t => c19884 h t h19 h17 h12 h11 h10 h3 h4 h6 _x37)
  have h21 : ¬ p true 0 2 := fun t => c205 h h11 t h20 h12 h18 h17
  have h22 : ¬ p true 1 2 := fun t => c143 h h3 h10 t h20 _x37 h17
  have h23 : p true 3 5 := Classical.byContradiction (fun t => c1551 h h21 h22 h19 h6 h13 h1 t h4)
  have h24 : p true 5 6 := Classical.byContradiction (fun t => c1549 h h21 h22 h19 h6 h13 h1 h4 t)
  exact c509 h h11 h10 h12 h23 h24 h17
theorem c19886 (_x34 : ¬ p true 2 4) (_x29 : p true 1 3) (_x21 : ¬ p false 5 6) (_x2 : p false 0 2) (_x3 : ¬ p false 0 3) (_x6 : ¬ p false 0 6) (_x40 : ¬ p true 4 5) (_x36 : ¬ p true 2 6) (_x9 : p false 1 4) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 1 5 := fun t => c19482 h t
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h4 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h4)
  have h6 : ¬ p false 1 6 := fun t => c458 h h5 _x2 h3 t _x9 h2
  have h7 : p true 1 6 := Classical.byContradiction (fun t => c11 h h6 t)
  have h8 : ¬ p false 4 6 := fun t => c462 h h5 _x2 h3 t _x9 h0
  have h9 : p true 4 6 := Classical.byContradiction (fun t => c20 h h8 t)
  have h10 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t _x6 _x29)
  have h11 : ¬ p false 3 4 := fun t => c18932 h h10 t _x9 _x2 h5
  have h12 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h13 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h14 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h15 : ¬ p false 1 3 := fun t => c90 h h5 _x2 h14 _x9 t h10
  have h16 : p false 2 3 := Classical.byContradiction (fun t => c1734 h _x3 h15 t h11 _x6 h6 h8 _x21)
  have h17 : ¬ p false 0 4 := fun t => c88 h t _x2 h16 h10 h0 _x9
  have h18 : ¬ p false 0 1 := fun t => c56 h _x2 t _x9 h2 h10 h16
  have h19 : p true 0 4 := Classical.byContradiction (fun t => c4 h h17 t)
  have h20 : p true 0 1 := Classical.byContradiction (fun t => c1 h h18 t)
  have h21 : ¬ p true 3 5 := fun t => c509 h h19 h20 _x29 t h12 h9
  have h22 : p true 2 3 := Classical.byContradiction (fun t => c19884 h t _x34 h9 _x29 h19 h20 h13 _x40 _x36 _x37)
  have h23 : ¬ p true 0 2 := fun t => c205 h h19 t h22 _x29 h7 h9
  have h24 : ¬ p true 1 2 := fun t => c143 h h13 h20 t h22 _x37 h9
  exact c1551 h h23 h24 _x34 _x36 h4 h1 h21 _x40
theorem c19887 (_x22 : p true 0 1) (_x29 : p true 1 3) (_x2 : p false 0 2) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h2 : ¬ p true 2 6 := fun t => c19777 h t _x30 _x37 _x39
  have h3 : ¬ p true 4 5 := fun t => c19856 h t _x30 _x39 _x37
  have h4 : ¬ p false 0 6 := fun t => c19865 h t _x30 _x39 _x37
  have h5 : ¬ p false 0 3 := fun t => c19878 h t _x30 _x39 _x37
  have h6 : ¬ p false 5 6 := fun t => c19885 h t _x2 _x30 _x39 _x37
  have h7 : p true 2 4 := Classical.byContradiction (fun t => c19886 h t _x29 h6 _x2 h5 h4 h3 h2 h1 _x37)
  have h8 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h3)
  have h9 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h2)
  have h10 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h11 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h10)
  have h12 : ¬ p false 1 6 := fun t => c458 h h11 _x2 h9 t h1 h8
  have h13 : p true 1 6 := Classical.byContradiction (fun t => c11 h h12 t)
  have h14 : ¬ p false 4 6 := fun t => c462 h h11 _x2 h9 t h1 h0
  have h15 : p true 4 6 := Classical.byContradiction (fun t => c20 h h14 t)
  have h16 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t h4 _x29)
  have h17 : p true 0 6 := Classical.byContradiction (fun t => c6 h h4 t)
  have h18 : ¬ p true 2 3 := fun t => c155 h h17 _x22 _x29 t h7 h15
  have h19 : ¬ p true 0 4 := fun t => c19882 h h7 h13 h15 _x29 t _x22 _x30 _x39 _x37
  have h20 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h18)
  have h21 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h19)
  exact c88 h h21 _x2 h20 h16 h0 h1
theorem c19888 (_x29 : p true 1 3) (_x2 : p false 0 2) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 5 6 := fun t => c19885 h t _x2 _x30 _x39 _x37
  have h2 : ¬ p false 0 3 := fun t => c19878 h t _x30 _x39 _x37
  have h3 : ¬ p false 0 6 := fun t => c19865 h t _x30 _x39 _x37
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c6 h h3 t)
  have h5 : ¬ p true 4 5 := fun t => c19856 h t _x30 _x39 _x37
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h5)
  have h7 : ¬ p true 2 6 := fun t => c19777 h t _x30 _x37 _x39
  have h8 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h7)
  have h9 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h10 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h11 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t h3 _x29)
  have h12 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h10)
  have h13 : ¬ p false 3 4 := fun t => c18932 h h11 t h9 _x2 h12
  have h14 : ¬ p false 4 6 := fun t => c462 h h12 _x2 h8 t h9 h0
  have h15 : ¬ p false 1 6 := fun t => c458 h h12 _x2 h8 t h9 h6
  have h16 : p true 1 6 := Classical.byContradiction (fun t => c11 h h15 t)
  have h17 : p true 2 4 := Classical.byContradiction (fun t => c19886 h t _x29 h1 _x2 h2 h3 h5 h7 h9 _x37)
  have h18 : ¬ p true 0 1 := fun t => c19887 h t _x29 _x2 _x30 _x39 _x37
  have h19 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h18)
  have h20 : ¬ p false 2 3 := fun t => c56 h _x2 h19 h9 h6 h11 t
  have h21 : p true 2 3 := Classical.byContradiction (fun t => c12 h h20 t)
  have h22 : p false 1 3 := Classical.byContradiction (fun t => c1734 h h2 t h20 h13 h3 h15 h14 h1)
  have h23 : ¬ p true 0 4 := fun t => c257 h h4 t h17 h21 _x29 h16
  have h24 : ¬ p false 0 4 := fun t => c18992 h t h11 h22 h6 _x2
  exact c4 h h24 h23
theorem c19889 (_x33 : p true 2 3) (_x22 : ¬ p true 0 1) (_x34 : p true 2 4) (_x29 : ¬ p true 1 3) (_x21 : ¬ p false 5 6) (_x2 : p false 0 2) (_x3 : ¬ p false 0 3) (_x6 : ¬ p false 0 6) (_x40 : ¬ p true 4 5) (_x15 : p false 2 6) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h3 : ¬ p false 4 6 := fun t => c412 h _x2 h2 h0 h1 t _x15
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c20 h h3 t)
  have h5 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h6 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h7 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h8 : ¬ p true 2 5 := fun t => c683 h h5 h6 _x37 _x34 t h7
  have h9 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h8)
  have h10 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h11 : ¬ p false 3 4 := fun t => c40 h _x2 h2 h10 t h1 h9
  have h12 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h13 : ¬ p true 0 5 := fun t => c673 h t h6 _x33 _x34 h4 h7
  have h14 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h13)
  have h15 : ¬ p false 1 6 := fun t => c458 h h14 _x2 _x15 t h12 h1
  have h16 : ¬ p false 2 3 := fun t => c82 h h14 _x2 t h10 h12 h1
  have h17 : p true 1 6 := Classical.byContradiction (fun t => c11 h h15 t)
  have h18 : p false 3 5 := Classical.byContradiction (fun t => c1719 h _x3 h16 h11 t _x6 h15 h3 _x21)
  have h19 : ¬ p true 1 2 := fun t => c245 h h5 h6 _x37 _x34 t h17
  have h20 : ¬ p false 0 4 := fun t => c18992 h t h18 h10 h1 _x2
  have h21 : p true 3 5 := Classical.byContradiction (fun t => c1361 h _x22 h19 _x29 _x30 h13 h8 t _x40)
  have h22 : p true 0 4 := Classical.byContradiction (fun t => c4 h h20 t)
  exact c707 h h5 h22 _x34 _x33 h21 h7
theorem c19890 (_x22 : ¬ p true 0 1) (_x34 : p true 2 4) (_x2 : p false 0 2) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 1 5 := fun t => c19482 h t
  have h2 : ¬ p false 0 6 := fun t => c19865 h t _x30 _x39 _x37
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c6 h h2 t)
  have h4 : ¬ p false 0 3 := fun t => c19878 h t _x30 _x39 _x37
  have h5 : p true 0 3 := Classical.byContradiction (fun t => c3 h h4 t)
  have h6 : ¬ p false 5 6 := fun t => c19885 h t _x2 _x30 _x39 _x37
  have h7 : p true 5 6 := Classical.byContradiction (fun t => c21 h h6 t)
  have h8 : ¬ p true 2 5 := fun t => c683 h h3 h5 _x37 _x34 t h7
  have h9 : ¬ p true 1 3 := fun t => c19888 h t _x2 _x30 _x39 _x37
  have h10 : ¬ p true 4 5 := fun t => c19856 h t _x30 _x39 _x37
  have h11 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h10)
  have h12 : ¬ p true 2 6 := fun t => c19777 h t _x30 _x37 _x39
  have h13 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h12)
  have h14 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h15 : ¬ p false 4 6 := fun t => c412 h _x2 h14 h0 h11 t h13
  have h16 : p true 4 6 := Classical.byContradiction (fun t => c20 h h15 t)
  have h17 : ¬ p true 2 3 := fun t => c19889 h t _x22 _x34 h9 h6 _x2 h4 h2 h10 h13 _x30 _x37
  have h18 : p true 0 2 := Classical.byContradiction (fun t => c1209 h _x22 h9 _x30 h1 t h17 h8 h12)
  have h19 : ¬ p true 3 5 := fun t => c645 h h5 h18 _x34 h16 h7 t
  have h20 : ¬ p true 0 5 := fun t => c637 h t h18 _x34 _x37 _x39 h7
  exact c19564 h h9 h19 h16 h8 h10 h20 h18 h5 _x22 _x30 _x37
theorem c19891 (_x33 : ¬ p true 2 3) (_x34 : p true 2 4) (_x2 : p false 0 2) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 1 5 := fun t => c19482 h t
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c19890 h t _x34 _x2 _x30 _x39 _x37)
  have h3 : ¬ p true 1 3 := fun t => c19888 h t _x2 _x30 _x39 _x37
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h3)
  have h5 : ¬ p true 4 5 := fun t => c19856 h t _x30 _x39 _x37
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h5)
  have h7 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h8 : ¬ p true 2 6 := fun t => c19777 h t _x30 _x37 _x39
  have h9 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h8)
  have h10 : ¬ p false 0 6 := fun t => c19865 h t _x30 _x39 _x37
  have h11 : p true 0 6 := Classical.byContradiction (fun t => c6 h h10 t)
  have h12 : ¬ p false 0 3 := fun t => c19878 h t _x30 _x39 _x37
  have h13 : p true 0 3 := Classical.byContradiction (fun t => c3 h h12 t)
  have h14 : ¬ p false 5 6 := fun t => c19885 h t _x2 _x30 _x39 _x37
  have h15 : p true 5 6 := Classical.byContradiction (fun t => c21 h h14 t)
  have h16 : ¬ p true 2 5 := fun t => c683 h h11 h13 _x37 _x34 t h15
  have h17 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h16)
  have h18 : ¬ p false 3 6 := fun t => c820 h h7 h4 t h9 h17 h6
  have h19 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h20 : ¬ p false 4 6 := fun t => c798 h h0 h4 h19 h9 t h6
  have h21 : ¬ p false 0 4 := fun t => c84 h t _x2 h19 h4 h0 h6
  have h22 : ¬ p false 0 5 := fun t => c82 h t _x2 h19 h4 h7 h6
  have h23 : p true 4 6 := Classical.byContradiction (fun t => c20 h h20 t)
  have h24 : p true 0 5 := Classical.byContradiction (fun t => c5 h h22 t)
  have h25 : ¬ p true 0 2 := fun t => c637 h h24 t _x34 _x37 _x39 h15
  have h26 : p true 1 6 := Classical.byContradiction (fun t => c1189 h h3 _x30 h1 t h25 _x33 h16 h8)
  have h27 : ¬ p true 3 5 := fun t => c543 h h24 h2 h26 h23 _x37 t
  have h28 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h27)
  have h29 : ¬ p false 0 1 := fun t => c56 h _x2 t h7 h6 h28 h19
  have h30 : ¬ p false 1 6 := fun t => c844 h t h7 h6 h28 h19 h9
  exact c1118 h h29 h12 h21 h22 h30 h18 h20 h14
theorem c19892 (_x26 : p true 0 5) (_x33 : p true 2 3) (_x28 : ¬ p true 1 2) (_x34 : p true 2 4) (_x42 : p true 5 6) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p false 0 6 := fun t => c19865 h t _x30 _x39 _x37
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c6 h h0 t)
  have h2 : ¬ p false 0 3 := fun t => c19878 h t _x30 _x39 _x37
  have h3 : p true 0 3 := Classical.byContradiction (fun t => c3 h h2 t)
  have h4 : ¬ p true 2 5 := fun t => c683 h h1 h3 _x37 _x34 t _x42
  have h5 : ¬ p true 4 5 := fun t => c19856 h t _x30 _x39 _x37
  have h6 : ¬ p true 2 6 := fun t => c19777 h t _x30 _x37 _x39
  have h7 : ¬ p true 0 4 := fun t => c709 h _x26 t _x34 _x33 _x39 _x42
  have h8 : ¬ p true 4 6 := fun t => c673 h _x26 h3 _x33 _x34 t _x42
  have h9 : ¬ p true 0 2 := fun t => c637 h _x26 t _x34 _x37 _x39 _x42
  exact c1499 h h9 _x28 h4 h6 h7 _x30 h5 h8
theorem c19893 (_x34 : p true 2 4) (_x2 : p false 0 2) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 5 6 := fun t => c19885 h t _x2 _x30 _x39 _x37
  have h2 : p true 5 6 := Classical.byContradiction (fun t => c21 h h1 t)
  have h3 : ¬ p false 0 3 := fun t => c19878 h t _x30 _x39 _x37
  have h4 : p true 0 3 := Classical.byContradiction (fun t => c3 h h3 t)
  have h5 : ¬ p false 0 6 := fun t => c19865 h t _x30 _x39 _x37
  have h6 : p true 0 6 := Classical.byContradiction (fun t => c6 h h5 t)
  have h7 : ¬ p true 4 5 := fun t => c19856 h t _x30 _x39 _x37
  have h8 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h7)
  have h9 : ¬ p true 2 6 := fun t => c19777 h t _x30 _x37 _x39
  have h10 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h9)
  have h11 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h12 : p true 0 1 := Classical.byContradiction (fun t => c19890 h t _x34 _x2 _x30 _x39 _x37)
  have h13 : ¬ p true 1 2 := fun t => c147 h h6 h12 t _x34 _x37 _x39
  have h14 : p true 2 3 := Classical.byContradiction (fun t => c19891 h t _x34 _x2 _x30 _x39 _x37)
  have h15 : ¬ p true 0 5 := fun t => c19892 h t h14 h13 _x34 h2 _x30 _x39 _x37
  have h16 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h15)
  have h17 : ¬ p false 4 6 := fun t => c462 h h16 _x2 h10 t h11 h0
  have h18 : ¬ p false 1 6 := fun t => c458 h h16 _x2 h10 t h11 h8
  have h19 : p true 4 6 := Classical.byContradiction (fun t => c20 h h17 t)
  have h20 : p true 1 6 := Classical.byContradiction (fun t => c11 h h18 t)
  exact c187 h h4 h12 h20 h19 _x34 h14
theorem c19894 (_x5 : p false 0 5) (_x13 : p false 2 4) (_x8 : p false 1 3) (_x21 : ¬ p false 5 6) (_x2 : p false 0 2) (_x3 : ¬ p false 0 3) (_x6 : ¬ p false 0 6) (_x19 : p false 4 5) (_x15 : p false 2 6) (_x9 : p false 1 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 4 6 := fun t => c462 h _x5 _x2 _x15 t _x9 h0
  have h2 : ¬ p false 1 6 := fun t => c458 h _x5 _x2 _x15 t _x9 _x19
  have h3 : ¬ p false 3 4 := fun t => c18933 h _x5 t _x2 _x8 _x19
  have h4 : ¬ p false 2 3 := fun t => c82 h _x5 _x2 t _x8 _x9 _x19
  have h5 : ¬ p false 3 5 := fun t => c90 h _x5 _x2 _x13 _x9 _x8 t
  exact c1719 h _x3 h4 h3 h5 _x6 h2 h1 _x21
theorem c19895 (_x20 : ¬ p false 4 6) (_x33 : p true 2 3) (_x22 : p true 0 1) (_x5 : ¬ p false 0 5) (_x34 : ¬ p true 2 4) (_x29 : ¬ p true 1 3) (_x21 : ¬ p false 5 6) (_x2 : p false 0 2) (_x3 : ¬ p false 0 3) (_x27 : p true 0 6) (_x19 : p false 4 5) (_x36 : ¬ p true 2 6) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 1 5 := fun t => c19482 h t
  have h2 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h5 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h6 : ¬ p false 3 6 := fun t => c818 h h0 h3 t h4 h5 _x19
  have h7 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h8 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h9 : ¬ p true 0 2 := fun t => c625 h h2 t _x33 _x37 h8 h7
  have h10 : ¬ p true 2 5 := fun t => c731 h _x27 h2 t _x33 _x37 h8
  have h11 : p true 1 6 := Classical.byContradiction (fun t => c1188 h _x29 _x30 h1 t h9 _x34 h10 _x36)
  have h12 : ¬ p true 3 5 := fun t => c543 h h2 _x22 h11 h8 _x37 t
  have h13 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h12)
  have h14 : ¬ p false 0 4 := fun t => c18992 h t h13 h3 _x19 _x2
  have h15 : ¬ p false 0 1 := fun t => c44 h _x2 t h3 h13 _x19 h5
  have h16 : ¬ p false 1 6 := fun t => c814 h t h3 h13 _x19 h5 h4
  exact c1118 h h15 _x3 h14 _x5 h16 h6 _x20 _x21
theorem c19896 (_x33 : p true 2 3) (_x22 : p true 0 1) (_x34 : ¬ p true 2 4) (_x29 : ¬ p true 1 3) (_x21 : ¬ p false 5 6) (_x2 : p false 0 2) (_x3 : ¬ p false 0 3) (_x6 : ¬ p false 0 6) (_x19 : p false 4 5) (_x36 : ¬ p true 2 6) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h5 : ¬ p false 0 5 := fun t => c19894 h t h4 h3 _x21 _x2 _x3 _x6 _x19 h2 h1
  have h6 : ¬ p false 3 6 := fun t => c818 h h0 h3 t h2 h4 _x19
  have h7 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h8 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h9 : p false 4 6 := Classical.byContradiction (fun t => c19895 h t _x33 _x22 h5 _x34 _x29 _x21 _x2 _x3 h8 _x19 _x36 _x30 _x37)
  have h10 : ¬ p false 3 5 := fun t => c19024 h h9 h2 t _x19 h3
  have h11 : ¬ p false 2 3 := fun t => c798 h h0 h3 t h2 h9 _x19
  have h12 : ¬ p false 0 1 := fun t => c412 h _x2 t h0 _x19 h9 h2
  have h13 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t h12)
  have h14 : ¬ p false 0 4 := fun t => c17144 h t h3 h12
  have h15 : ¬ p true 2 5 := fun t => c715 h h8 h13 _x37 _x33 t h7
  have h16 : p false 3 4 := Classical.byContradiction (fun t => c967 h h12 h14 h5 _x6 h11 t h10 h6)
  have h17 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h15)
  exact c808 h h0 h3 h16 h9 h2 h17
theorem c19897 (_x38 : p true 3 5) (_x25 : p true 0 4) (_x41 : p true 4 6) (_x33 : ¬ p true 2 3) (_x22 : p true 0 1) (_x26 : p true 0 5) (_x34 : ¬ p true 2 4) (_x29 : ¬ p true 1 3) (_x42 : p true 5 6) (_x27 : p true 0 6) (_x36 : ¬ p true 2 6) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : ¬ p true 1 6 := fun t => c547 h _x25 _x22 t _x42 _x38 _x37
  have h2 : ¬ p true 0 2 := fun t => c19867 h _x38 t _x34 _x26 _x41 _x42 _x27 _x36 _x30 _x37
  exact c1190 h _x29 _x30 h0 h1 h2 _x33 _x34 _x36
theorem c19898 (_x22 : p true 0 1) (_x34 : ¬ p true 2 4) (_x29 : ¬ p true 1 3) (_x21 : ¬ p false 5 6) (_x2 : p false 0 2) (_x3 : ¬ p false 0 3) (_x6 : ¬ p false 0 6) (_x19 : p false 4 5) (_x36 : ¬ p true 2 6) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h5 : ¬ p false 0 5 := fun t => c19894 h t h4 h3 _x21 _x2 _x3 _x6 _x19 h2 h1
  have h6 : p true 0 5 := Classical.byContradiction (fun t => c5 h h5 t)
  have h7 : ¬ p false 3 6 := fun t => c818 h h0 h3 t h2 h4 _x19
  have h8 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h9 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h10 : ¬ p true 2 3 := fun t => c19896 h t _x22 _x34 _x29 _x21 _x2 _x3 _x6 _x19 _x36 _x30 _x37
  have h11 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h10)
  have h12 : ¬ p false 4 6 := fun t => c798 h h0 h3 h11 h2 t _x19
  have h13 : ¬ p false 0 4 := fun t => c84 h t _x2 h11 h3 h0 _x19
  have h14 : p true 4 6 := Classical.byContradiction (fun t => c20 h h12 t)
  have h15 : p true 0 4 := Classical.byContradiction (fun t => c4 h h13 t)
  have h16 : ¬ p true 3 5 := fun t => c19897 h t h15 h14 h10 _x22 h6 _x34 _x29 h8 h9 _x36 _x30 _x37
  have h17 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h16)
  have h18 : ¬ p false 0 1 := fun t => c44 h _x2 t h3 h17 _x19 h4
  have h19 : ¬ p false 1 6 := fun t => c814 h t h3 h17 _x19 h4 h2
  exact c1118 h h18 _x3 h13 h5 h19 h7 h12 _x21
theorem c19899 (_x2 : p false 0 2) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 1 5 := fun t => c19482 h t
  have h2 : ¬ p false 0 3 := fun t => c19878 h t _x30 _x39 _x37
  have h3 : ¬ p false 0 6 := fun t => c19865 h t _x30 _x39 _x37
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c6 h h3 t)
  have h5 : ¬ p true 4 5 := fun t => c19856 h t _x30 _x39 _x37
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h5)
  have h7 : ¬ p true 2 6 := fun t => c19777 h t _x30 _x37 _x39
  have h8 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h7)
  have h9 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h10 : ¬ p false 5 6 := fun t => c19885 h t _x2 _x30 _x39 _x37
  have h11 : p true 5 6 := Classical.byContradiction (fun t => c21 h h10 t)
  have h12 : ¬ p true 1 3 := fun t => c19888 h t _x2 _x30 _x39 _x37
  have h13 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h12)
  have h14 : ¬ p true 2 4 := fun t => c19893 h t _x2 _x30 _x39 _x37
  have h15 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h14)
  have h16 : ¬ p false 0 5 := fun t => c19894 h t h15 h13 h10 _x2 h2 h3 h6 h8 h9
  have h17 : p true 0 5 := Classical.byContradiction (fun t => c5 h h16 t)
  have h18 : ¬ p true 0 1 := fun t => c19898 h t h14 h12 h10 _x2 h2 h3 h6 h7 _x30 _x37
  have h19 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h18)
  have h20 : ¬ p false 4 6 := fun t => c412 h _x2 h19 h0 h6 t h8
  have h21 : ¬ p false 3 5 := fun t => c44 h _x2 h19 h13 t h6 h15
  have h22 : p true 4 6 := Classical.byContradiction (fun t => c20 h h20 t)
  have h23 : p true 3 5 := Classical.byContradiction (fun t => c17 h h21 t)
  have h24 : ¬ p true 0 2 := fun t => c19867 h h23 t h14 h17 h22 h11 h4 h7 _x30 _x37
  have h25 : p true 2 3 := Classical.byContradiction (fun t => c1210 h h18 h12 _x30 h1 h24 t h14 h7)
  have h26 : p true 2 5 := Classical.byContradiction (fun t => c1208 h h18 h12 _x30 h1 h24 h14 t h7)
  exact c731 h h4 h17 h26 h25 _x37 h22
theorem c19900 (_x21 : ¬ p false 5 6) (_x5 : ¬ p false 0 5) (_x20 : ¬ p false 4 6) (_x34 : ¬ p true 2 4) (_x2 : ¬ p false 0 2) (_x3 : ¬ p false 0 3) (_x27 : p true 0 6) (_x19 : p false 4 5) (_x36 : ¬ p true 2 6) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h1 : ¬ p true 1 3 := fun t => c10284 h h0 t
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h1)
  have h3 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h5 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h6 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h7 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h8 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h9 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h10 : ¬ p true 2 5 := fun t => c657 h h6 h5 t h9 h3 _x37
  have h11 : ¬ p true 3 5 := fun t => c19867 h t h5 _x34 h0 h3 h9 _x27 _x36 _x30 _x37
  have h12 : ¬ p true 2 3 := fun t => c625 h h0 h5 t _x37 h3 h9
  have h13 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h10)
  have h14 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h11)
  have h15 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h12)
  have h16 : p false 0 1 := Classical.byContradiction (fun t => c19751 h _x21 _x19 h15 _x3 _x5 h14 t h13 h2 h4 h8)
  have h17 : ¬ p false 1 6 := fun t => c814 h t h2 h14 _x19 h4 h7
  have h18 : ¬ p false 0 4 := fun t => c42 h t h16 h2 h14 h13 h4
  exact c19719 h _x20 _x2 _x19 _x5 _x3 h18 h14 h17 h2 h4 h8
theorem c19901 (_x5 : ¬ p false 0 5) (_x20 : ¬ p false 4 6) (_x34 : ¬ p true 2 4) (_x2 : ¬ p false 0 2) (_x3 : ¬ p false 0 3) (_x6 : ¬ p false 0 6) (_x19 : p false 4 5) (_x36 : ¬ p true 2 6) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h4 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h5 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h6 : ¬ p true 1 3 := fun t => c10284 h h5 t
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h6)
  have h8 : ¬ p false 3 6 := fun t => c818 h h0 h7 t h3 h1 _x19
  have h9 : p false 5 6 := Classical.byContradiction (fun t => c19900 h t _x5 _x20 _x34 _x2 _x3 h2 _x19 _x36 _x30 _x37)
  have h10 : ¬ p false 3 5 := fun t => c816 h h4 h7 t h9 h3 h1
  have h11 : ¬ p false 3 4 := fun t => c804 h h0 h7 t h1 h3 h9
  have h12 : ¬ p false 2 3 := fun t => c800 h h4 h7 t h3 h9 _x19
  have h13 : p false 0 1 := Classical.byContradiction (fun t => c972 h t _x2 _x5 _x6 h12 h11 h10 h8)
  have h14 : p false 0 4 := Classical.byContradiction (fun t => c962 h _x2 t _x5 _x6 h12 h11 h10 h8)
  exact c18973 h h9 h3 _x19 h14 h13
theorem c19902 (_x17 : ¬ p false 3 5) (_x4 : ¬ p false 0 4) (_x1 : ¬ p false 0 1) (_x21 : p false 5 6) (_x13 : p false 2 4) (_x2 : ¬ p false 0 2) (_x6 : ¬ p false 0 6) (_x19 : p false 4 5) (_x15 : p false 2 6) (_x9 : p false 1 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 1 3 := fun t => c6727 h _x17 _x6 t
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h1)
  have h3 : ¬ p false 3 6 := fun t => c818 h h0 h2 t _x15 _x13 _x19
  have h4 : ¬ p false 3 4 := fun t => c804 h h0 h2 t _x13 _x15 _x21
  have h5 : ¬ p false 2 3 := fun t => c800 h _x9 h2 t _x15 _x21 _x19
  exact c977 h _x1 _x2 _x4 _x6 h5 h4 _x17 h3
theorem c19903 (_x21 : p false 5 6) (_x5 : p false 0 5) (_x41 : p true 4 6) (_x34 : ¬ p true 2 4) (_x2 : ¬ p false 0 2) (_x6 : ¬ p false 0 6) (_x40 : ¬ p true 4 5) (_x36 : ¬ p true 2 6) (_x9 : p false 1 4) (_x37 : p true 3 4) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h4 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h5 : ¬ p false 0 1 := fun t => c396 h _x5 t _x9 h0 h4 _x21
  have h6 : ¬ p false 0 4 := fun t => c18913 h _x21 h4 _x5 t _x9
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c1 h h5 t)
  have h8 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t h5)
  have h9 : p false 3 5 := Classical.byContradiction (fun t => c19902 h t h6 h5 _x21 h0 _x2 _x6 h3 h4 _x9)
  have h10 : ¬ p false 3 6 := fun t => c19022 h _x9 t h4 h3 h9
  have h11 : ¬ p false 3 4 := fun t => c18981 h _x21 t h9 h4 _x9
  have h12 : ¬ p false 1 3 := fun t => c816 h _x9 t h9 _x21 h4 h0
  have h13 : p true 1 3 := Classical.byContradiction (fun t => c8 h h12 t)
  have h14 : p false 2 3 := Classical.byContradiction (fun t => c980 h h5 _x2 h6 _x6 h12 t h11 h10)
  have h15 : p true 2 3 := Classical.byContradiction (fun t => c19884 h t _x34 _x41 h13 h8 h7 h2 _x40 _x36 _x37)
  exact c19810 h h14 h15 h8 _x21 h13 h1 h9 h0 _x9
theorem c19904 (_x1 : ¬ p false 0 1) (_x8 : ¬ p false 1 3) (_x17 : p false 3 5) (_x5 : p false 0 5) (_x41 : p true 4 6) (_x34 : ¬ p true 2 4) (_x23 : p true 0 2) (_x6 : ¬ p false 0 6) (_x40 : ¬ p true 4 5) (_x36 : ¬ p true 2 6) (_x9 : p false 1 4) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p true 1 3 := Classical.byContradiction (fun t => c8 h _x8 t)
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h4 : ¬ p false 3 6 := fun t => c19022 h _x9 t h2 h3 _x17
  have h5 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h6 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h8 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h9 : p true 2 3 := Classical.byContradiction (fun t => c19884 h t _x34 _x41 h1 h8 h7 h6 _x40 _x36 _x37)
  have h10 : ¬ p true 1 6 := fun t => c189 h _x23 h7 t _x41 _x37 h9
  have h11 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h10)
  have h12 : ¬ p false 2 3 := fun t => c844 h h11 _x9 h3 _x17 t h2
  have h13 : ¬ p false 0 4 := fun t => c480 h _x5 t h5 h2 h11 h0
  have h14 : ¬ p false 3 4 := fun t => c856 h h11 h0 _x17 t h5 h2
  exact c8452 h _x1 _x6 h12 _x8 _x9 h3 h4 h13 h14 h2 h11
theorem c19905 (_x8 : ¬ p false 1 3) (_x17 : p false 3 5) (_x21 : ¬ p false 5 6) (_x5 : p false 0 5) (_x41 : p true 4 6) (_x34 : ¬ p true 2 4) (_x23 : p true 0 2) (_x3 : ¬ p false 0 3) (_x6 : ¬ p false 0 6) (_x40 : ¬ p true 4 5) (_x36 : ¬ p true 2 6) (_x9 : p false 1 4) (_x37 : p true 3 4) : False := by
  have h0 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h1 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h2 : ¬ p true 2 5 := fun t => c657 h h0 _x23 t h1 _x41 _x37
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h2)
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h6 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h7 : p false 0 1 := Classical.byContradiction (fun t => c19904 h t _x8 _x17 _x5 _x41 _x34 _x23 _x6 _x40 _x36 _x9 _x37)
  have h8 : ¬ p false 1 6 := fun t => c418 h _x5 h7 t h6 h4 h5
  have h9 : ¬ p false 2 3 := fun t => c46 h _x5 h7 _x9 h4 t _x17
  have h10 : ¬ p false 3 4 := fun t => c18931 h t h7 _x17 h4 _x5
  exact c19680 h _x6 h8 h10 _x8 _x3 _x21 h3 h9 h7 _x5 _x9
end A5.SevenCert
