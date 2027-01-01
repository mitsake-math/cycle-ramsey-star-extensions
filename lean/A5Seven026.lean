import A5Seven025
namespace A5.SevenCert
variable {p : Coloring} (h : Bad p)
include h
theorem c5792 (_x12 : p false 2 3) (_x29 : p true 1 3) (_x38 : p true 3 5) (_x23 : p true 0 2) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c5383 h t _x12 _x29 _x23 _x38)
  have h1 : ¬ p true 0 3 := fun t => c5642 h t _x12 _x29 _x23 _x38
  have h2 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h1)
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c5707 h t _x12 _x29 _x23 _x38)
  have h4 : ¬ p false 3 4 := fun t => c5744 h t _x12 _x29 _x23 _x38
  have h5 : p true 3 4 := Classical.byContradiction (fun t => c16 h h4 t)
  have h6 : ¬ p false 0 4 := fun t => c5775 h t _x12 _x29 _x23 _x38
  have h7 : p true 0 4 := Classical.byContradiction (fun t => c4 h h6 t)
  have h8 : ¬ p true 2 5 := fun t => c103 h h7 _x23 t _x38 _x29 h3
  have h9 : ¬ p true 2 4 := fun t => c5779 h t _x12 _x29 _x23 _x38
  have h10 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h9)
  have h11 : ¬ p true 3 6 := fun t => c5786 h t _x12 _x29 _x23 _x38
  have h12 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h11)
  have h13 : p true 0 1 := Classical.byContradiction (fun t => c5787 h t _x12 _x29 _x23 _x38)
  have h14 : p true 0 6 := Classical.byContradiction (fun t => c5790 h t _x12 _x29 _x23 _x38)
  have h15 : ¬ p true 5 6 := fun t => c587 h h14 h7 h3 _x29 _x38 t
  have h16 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h15)
  have h17 : ¬ p true 1 6 := fun t => c5791 h t _x12 _x29 _x23 _x38
  have h18 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h17)
  have h19 : ¬ p false 0 5 := fun t => c356 h t h2 _x12 h0 h18 h16
  have h20 : p true 0 5 := Classical.byContradiction (fun t => c5 h h19 t)
  have h21 : ¬ p true 1 2 := fun t => c75 h h20 _x23 t h3 h5 _x38
  have h22 : ¬ p true 4 6 := fun t => c615 h h14 h20 _x38 _x29 h3 t
  have h23 : ¬ p true 1 5 := fun t => c5590 h h7 h8 h15 h3 h14 h9 t h22 h5 _x23 _x38
  have h24 : p true 2 3 := Classical.byContradiction (fun t => c1587 h h21 t h9 h8 h17 h11 h22 h15)
  have h25 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h23)
  have h26 : ¬ p true 4 5 := fun t => c57 h _x23 h13 h3 t _x38 h24
  have h27 : ¬ p false 4 5 := fun t => c858 h h18 h25 t h10 _x12 h12
  exact c19 h h27 h26
theorem c5793 (_x18 : p false 3 6) (_x5 : ¬ p false 0 5) (_x19 : p false 4 5) (_x7 : p false 1 2) (_x13 : p false 2 4) (_x10 : p false 1 5) (_x15 : p false 2 6) (_x14 : p false 2 5) (_x20 : p false 4 6) (_x3 : p false 0 3) (_x11 : p false 1 6) (_x12 : ¬ p false 2 3) : False := by
  have h0 : ¬ p false 3 4 := fun t => c770 h _x11 _x7 _x14 _x19 t _x18
  have h1 : ¬ p false 0 4 := fun t => c700 h t _x3 _x18 _x15 _x14 _x19
  have h2 : ¬ p false 0 1 := fun t => c148 h _x3 t _x7 _x13 _x20 _x18
  have h3 : ¬ p false 0 2 := fun t => c332 h _x3 t _x14 _x10 _x11 _x18
  have h4 : ¬ p false 3 5 := fun t => c762 h _x10 _x7 _x13 _x20 _x18 t
  have h5 : ¬ p false 1 3 := fun t => c822 h _x10 t _x18 _x20 _x13 _x14
  exact c986 h h2 h3 h1 _x5 h5 _x12 h0 h4
theorem c5794 (_x8 : ¬ p false 1 3) (_x1 : ¬ p false 0 1) (_x4 : ¬ p false 0 4) (_x16 : ¬ p false 3 4) (_x18 : ¬ p false 3 6) (_x5 : ¬ p false 0 5) (_x19 : p false 4 5) (_x7 : p false 1 2) (_x10 : p false 1 5) (_x20 : p false 4 6) (_x12 : ¬ p false 2 3) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c970 h _x1 _x4 _x5 t _x8 _x12 _x16 _x18)
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c985 h _x1 t _x4 _x5 _x8 _x12 _x16 _x18)
  exact c434 h h0 h1 _x7 _x10 _x19 _x20
theorem c5795 (_x1 : ¬ p false 0 1) (_x4 : ¬ p false 0 4) (_x16 : ¬ p false 3 4) (_x5 : ¬ p false 0 5) (_x19 : p false 4 5) (_x7 : p false 1 2) (_x13 : p false 2 4) (_x21 : p false 5 6) (_x10 : p false 1 5) (_x15 : p false 2 6) (_x14 : p false 2 5) (_x20 : p false 4 6) (_x3 : p false 0 3) (_x11 : p false 1 6) (_x12 : ¬ p false 2 3) : False := by
  have h0 : ¬ p false 3 6 := fun t => c5793 h t _x5 _x19 _x7 _x13 _x10 _x15 _x14 _x20 _x3 _x11 _x12
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c5794 h t _x1 _x4 _x16 h0 _x5 _x19 _x7 _x10 _x20 _x12)
  have h2 : ¬ p false 0 6 := fun t => c346 h t _x3 h1 _x7 _x14 _x21
  have h3 : ¬ p false 3 5 := fun t => c810 h _x11 h1 t _x14 _x13 _x20
  have h4 : ¬ p false 0 2 := fun t => c344 h _x3 t _x15 _x21 _x10 h1
  exact c977 h _x1 h4 _x4 h2 _x12 _x16 h3 h0
theorem c5796 (_x4 : ¬ p false 0 4) (_x16 : ¬ p false 3 4) (_x5 : ¬ p false 0 5) (_x19 : p false 4 5) (_x7 : p false 1 2) (_x13 : p false 2 4) (_x21 : p false 5 6) (_x14 : p false 2 5) (_x31 : ¬ p true 1 5) (_x36 : ¬ p true 2 6) (_x41 : ¬ p true 4 6) (_x3 : p false 0 3) (_x11 : p false 1 6) (_x37 : p true 3 4) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p false 2 3 := fun t => c5792 h t _x29 _x38 _x23
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h4 : ¬ p false 3 6 := fun t => c5793 h t _x5 _x19 _x7 _x13 h3 h2 _x14 h1 _x3 _x11 h0
  have h5 : p true 3 6 := Classical.byContradiction (fun t => c18 h h4 t)
  have h6 : p false 0 1 := Classical.byContradiction (fun t => c5795 h t _x4 _x16 _x5 _x19 _x7 _x13 _x21 h3 h2 _x14 h1 _x3 _x11 h0)
  have h7 : ¬ p false 3 5 := fun t => c272 h _x3 h6 _x7 h2 _x21 t
  have h8 : ¬ p false 0 6 := fun t => c5435 h _x31 _x37 _x41 _x36 t h5 _x19 h6 _x7 _x29 _x23 _x38
  have h9 : ¬ p false 0 2 := fun t => c412 h t h6 h3 _x19 h1 h2
  exact c962 h h9 _x4 _x5 h8 h0 _x16 h7 h4
theorem c5797 (_x16 : ¬ p false 3 4) (_x5 : ¬ p false 0 5) (_x19 : p false 4 5) (_x7 : p false 1 2) (_x13 : p false 2 4) (_x21 : p false 5 6) (_x14 : p false 2 5) (_x31 : ¬ p true 1 5) (_x36 : ¬ p true 2 6) (_x41 : ¬ p true 4 6) (_x3 : p false 0 3) (_x11 : p false 1 6) (_x37 : p true 3 4) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p false 2 3 := fun t => c5792 h t _x29 _x38 _x23
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h4 : ¬ p false 3 6 := fun t => c5793 h t _x5 _x19 _x7 _x13 h3 h2 _x14 h1 _x3 _x11 h0
  have h5 : p false 0 4 := Classical.byContradiction (fun t => c5796 h t _x16 _x5 _x19 _x7 _x13 _x21 _x14 _x31 _x36 _x41 _x3 _x11 _x37 _x29 _x23 _x38)
  have h6 : ¬ p false 1 3 := fun t => c560 h h5 _x3 t _x11 _x21 _x19
  have h7 : ¬ p false 3 5 := fun t => c692 h h5 _x3 t _x14 h2 h1
  exact c5538 h h5 _x11 _x16 h4 h3 h6 _x14 h7 h1 _x21 _x13 _x7
theorem c5798 (_x5 : ¬ p false 0 5) (_x19 : p false 4 5) (_x7 : p false 1 2) (_x13 : p false 2 4) (_x21 : p false 5 6) (_x14 : p false 2 5) (_x31 : ¬ p true 1 5) (_x36 : ¬ p true 2 6) (_x41 : ¬ p true 4 6) (_x3 : p false 0 3) (_x11 : p false 1 6) (_x37 : p true 3 4) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h3 : ¬ p false 2 3 := fun t => c5792 h t _x29 _x38 _x23
  have h4 : ¬ p false 3 6 := fun t => c5793 h t _x5 _x19 _x7 _x13 h0 h1 _x14 h2 _x3 _x11 h3
  have h5 : p false 3 4 := Classical.byContradiction (fun t => c5797 h t _x5 _x19 _x7 _x13 _x21 _x14 _x31 _x36 _x41 _x3 _x11 _x37 _x29 _x23 _x38)
  have h6 : ¬ p false 0 6 := fun t => c244 h t _x3 h5 _x13 _x7 _x11
  have h7 : ¬ p false 0 1 := fun t => c180 h _x3 t _x11 h1 _x13 h5
  have h8 : ¬ p false 0 2 := fun t => c200 h _x3 t _x7 _x11 h2 h5
  have h9 : ¬ p false 3 5 := fun t => c766 h _x11 _x7 _x14 t h5 h2
  have h10 : ¬ p false 1 3 := fun t => c776 h t _x7 _x14 _x21 h2 h5
  exact c974 h h7 h8 _x5 h6 h10 h3 h9 h4
theorem c5799 (_x26 : p true 0 5) (_x13 : p false 2 4) (_x21 : p false 5 6) (_x14 : p false 2 5) (_x31 : ¬ p true 1 5) (_x36 : ¬ p true 2 6) (_x41 : ¬ p true 4 6) (_x30 : p true 1 4) (_x3 : p false 0 3) (_x11 : p false 1 6) (_x37 : p true 3 4) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h3 : ¬ p false 2 3 := fun t => c5792 h t _x29 _x38 _x23
  have h4 : p true 2 3 := Classical.byContradiction (fun t => c12 h h3 t)
  have h5 : ¬ p true 1 2 := fun t => c75 h _x26 _x23 t _x30 _x37 _x38
  have h6 : ¬ p true 4 5 := fun t => c83 h _x26 _x23 h4 _x29 _x30 t
  have h7 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h5)
  have h8 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h6)
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c5798 h t h8 h7 _x13 _x21 _x14 _x31 _x36 _x41 _x3 _x11 _x37 _x29 _x23 _x38)
  have h10 : ¬ p false 3 4 := fun t => c124 h h9 _x3 t _x13 h7 h0
  have h11 : ¬ p false 0 4 := fun t => c476 h h9 t _x13 h7 _x11 _x21
  have h12 : ¬ p false 3 6 := fun t => c366 h h9 _x3 t _x11 h7 _x14
  have h13 : ¬ p false 1 3 := fun t => c352 h h9 _x3 t _x11 h1 _x14
  have h14 : ¬ p false 0 6 := fun t => c500 h t h9 h8 _x13 h7 _x11
  have h15 : ¬ p false 0 2 := fun t => c438 h h9 t h7 _x11 h2 h8
  have h16 : ¬ p false 0 1 := fun t => c384 h h9 t h7 _x13 h2 _x21
  exact c980 h h16 h15 h11 h14 h13 h3 h10 h12
theorem c5800 (_x13 : p false 2 4) (_x21 : p false 5 6) (_x14 : p false 2 5) (_x31 : ¬ p true 1 5) (_x36 : ¬ p true 2 6) (_x30 : p true 1 4) (_x3 : p false 0 3) (_x11 : p false 1 6) (_x37 : p true 3 4) (_x27 : p true 0 6) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h2 : ¬ p false 2 3 := fun t => c5792 h t _x29 _x38 _x23
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c12 h h2 t)
  have h4 : ¬ p true 4 6 := fun t => c203 h _x27 _x23 h3 _x29 _x30 t
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h4)
  have h6 : ¬ p true 0 5 := fun t => c5799 h t _x13 _x21 _x14 _x31 _x36 h4 _x30 _x3 _x11 _x37 _x29 _x23 _x38
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h6)
  have h8 : ¬ p false 3 4 := fun t => c684 h h7 _x3 t _x13 h1 _x21
  have h9 : ¬ p false 1 3 := fun t => c352 h h7 _x3 t _x11 h1 _x14
  have h10 : ¬ p false 3 6 := fun t => c702 h h7 _x3 t h5 _x13 _x14
  have h11 : ¬ p false 0 4 := fun t => c480 h h7 t _x13 h1 _x11 h0
  have h12 : ¬ p false 0 2 := fun t => c448 h h7 t _x13 h5 _x11 h0
  have h13 : ¬ p false 0 1 := fun t => c422 h h7 t _x11 h5 _x13 _x14
  have h14 : p true 3 6 := Classical.byContradiction (fun t => c18 h h10 t)
  have h15 : p false 0 6 := Classical.byContradiction (fun t => c980 h h13 h12 h11 t h9 h2 h8 h10)
  have h16 : ¬ p true 1 2 := fun t => c195 h _x27 _x23 t _x30 _x37 h14
  have h17 : ¬ p false 1 2 := fun t => c490 h h15 h7 h0 t _x13 h5
  exact c7 h h17 h16
theorem c5801 (_x30 : p true 1 4) (_x3 : p false 0 3) (_x32 : ¬ p true 1 6) (_x25 : p true 0 4) (_x37 : p true 3 4) (_x27 : p true 0 6) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h1 : ¬ p false 2 3 := fun t => c5792 h t _x29 _x38 _x23
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c12 h h1 t)
  have h3 : ¬ p true 4 6 := fun t => c203 h _x27 _x23 h2 _x29 _x30 t
  have h4 : ¬ p true 2 5 := fun t => c103 h _x25 _x23 t _x38 _x29 _x30
  have h5 : ¬ p true 2 6 := fun t => c253 h _x27 _x25 _x30 _x29 h2 t
  have h6 : ¬ p true 1 5 := fun t => c89 h _x25 _x23 h2 _x38 t _x30
  have h7 : ¬ p true 5 6 := fun t => c587 h _x27 _x25 _x30 _x29 _x38 t
  have h8 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h4)
  have h9 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h7)
  have h10 : ¬ p false 2 4 := fun t => c5800 h t h9 h8 h6 h5 _x30 _x3 h0 _x37 _x27 _x29 _x23 _x38
  have h11 : p true 2 4 := Classical.byContradiction (fun t => c13 h h10 t)
  have h12 : ¬ p true 0 5 := fun t => c91 h t _x23 h11 _x30 _x29 _x38
  have h13 : ¬ p true 3 6 := fun t => c211 h _x27 _x23 h11 _x30 _x29 t
  have h14 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h12)
  have h15 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h13)
  have h16 : p true 4 5 := Classical.byContradiction (fun t => c1902 h h12 h6 h4 t _x32 h5 h13 h3)
  have h17 : ¬ p false 1 2 := fun t => c366 h h14 _x3 h15 h0 t h8
  have h18 : ¬ p true 1 2 := fun t => c73 h _x25 _x23 t _x29 _x38 h16
  exact c7 h h17 h18
theorem c5802 (_x40 : p true 4 5) (_x42 : ¬ p true 5 6) (_x34 : p true 2 4) (_x30 : ¬ p true 1 4) (_x25 : p true 0 4) (_x27 : p true 0 6) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p false 2 3 := fun t => c5792 h t _x29 _x38 _x23
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c12 h h0 t)
  have h2 : ¬ p true 0 1 := fun t => c45 h _x23 t _x29 _x38 _x40 _x34
  have h3 : ¬ p true 1 2 := fun t => c73 h _x25 _x23 t _x29 _x38 _x40
  have h4 : ¬ p true 3 6 := fun t => c639 h _x27 _x23 _x34 _x40 _x38 t
  have h5 : ¬ p true 4 6 := fun t => c627 h _x27 _x23 h1 _x38 _x40 t
  have h6 : ¬ p true 1 5 := fun t => c85 h _x25 _x23 h1 _x29 t _x40
  have h7 : ¬ p true 2 6 := fun t => c725 h _x27 _x25 _x40 _x38 h1 t
  exact c1397 h h2 h3 _x30 h6 h7 h4 h5 _x42
theorem c5803 (_x36 : p true 2 6) (_x39 : p true 3 6) (_x40 : ¬ p true 4 5) (_x42 : ¬ p true 5 6) (_x34 : p true 2 4) (_x30 : ¬ p true 1 4) (_x32 : ¬ p true 1 6) (_x25 : p true 0 4) (_x37 : p true 3 4) (_x27 : p true 0 6) (_x29 : p true 1 3) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 2 5 := fun t => c711 h _x27 _x25 _x34 t _x38 _x39
  have h1 : ¬ p true 1 2 := fun t => c255 h _x27 _x25 _x34 t _x29 _x39
  have h2 : ¬ p true 0 1 := fun t => c163 h _x25 t _x29 _x39 _x36 _x34
  have h3 : ¬ p true 0 5 := fun t => c737 h _x27 t _x38 _x37 _x34 _x36
  exact c1349 h h2 h1 _x30 _x32 h3 h0 _x40 _x42
theorem c5804 (_x5 : p false 0 5) (_x34 : p true 2 4) (_x3 : p false 0 3) (_x32 : ¬ p true 1 6) (_x25 : p true 0 4) (_x37 : p true 3 4) (_x27 : p true 0 6) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 1 4 := fun t => c5801 h t _x3 _x32 _x25 _x37 _x27 _x29 _x23 _x38
  have h1 : ¬ p true 5 6 := fun t => c635 h _x27 _x23 _x34 _x37 _x38 t
  have h2 : ¬ p true 4 5 := fun t => c5802 h t h1 _x34 h0 _x25 _x27 _x29 _x23 _x38
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h2)
  have h4 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h1)
  have h5 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h0)
  have h6 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h7 : ¬ p false 2 3 := fun t => c5792 h t _x29 _x38 _x23
  have h8 : ¬ p false 3 4 := fun t => c564 h _x5 _x3 t h5 h6 h4
  have h9 : ¬ p false 3 6 := fun t => c578 h _x5 _x3 t h6 h5 h3
  have h10 : p true 3 6 := Classical.byContradiction (fun t => c18 h h9 t)
  have h11 : ¬ p true 1 2 := fun t => c255 h _x27 _x25 _x34 t _x29 h10
  have h12 : ¬ p true 2 5 := fun t => c711 h _x27 _x25 _x34 t _x38 h10
  have h13 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h11)
  have h14 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h12)
  have h15 : ¬ p true 2 6 := fun t => c5803 h t h10 h2 h1 _x34 h0 _x32 _x25 _x37 _x27 _x29 _x38
  have h16 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h15)
  have h17 : ¬ p false 0 2 := fun t => c458 h _x5 t h16 h6 h5 h3
  have h18 : ¬ p false 1 3 := fun t => c352 h _x5 _x3 t h6 h16 h14
  have h19 : ¬ p false 0 4 := fun t => c468 h _x5 t h5 h13 h16 h4
  have h20 : ¬ p false 0 6 := fun t => c498 h t _x5 h3 h5 h13 h16
  have h21 : p false 0 1 := Classical.byContradiction (fun t => c980 h t h17 h19 h20 h18 h7 h8 h9)
  have h22 : ¬ p false 4 6 := fun t => c402 h _x5 h21 h5 t h16 h14
  have h23 : p true 4 6 := Classical.byContradiction (fun t => c20 h h22 t)
  have h24 : ¬ p true 0 1 := fun t => c165 h _x23 t _x29 h10 h23 _x34
  have h25 : ¬ p true 0 5 := fun t => c643 h t _x23 _x34 h23 h10 _x38
  exact c1349 h h24 h11 h0 _x32 h25 h12 h2 h1
theorem c5805 (_x1 : p false 0 1) (_x14 : p false 2 5) (_x39 : p true 3 6) (_x7 : p false 1 2) (_x41 : ¬ p true 4 6) (_x36 : ¬ p true 2 6) (_x31 : ¬ p true 1 5) (_x5 : ¬ p false 0 5) (_x19 : p false 4 5) (_x21 : p false 5 6) (_x3 : p false 0 3) (_x11 : p false 1 6) (_x37 : p true 3 4) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h3 : ¬ p false 2 3 := fun t => c5792 h t _x29 _x38 _x23
  have h4 : ¬ p false 3 4 := fun t => c152 h _x3 _x1 _x7 h1 h0 t
  have h5 : ¬ p false 0 4 := fun t => c392 h t _x1 _x7 h1 _x21 _x19
  have h6 : ¬ p false 3 6 := fun t => c268 h _x3 _x1 _x7 _x14 _x21 t
  have h7 : ¬ p false 3 5 := fun t => c300 h _x3 _x1 _x11 h1 _x14 t
  have h8 : ¬ p false 0 6 := fun t => c5435 h _x31 _x37 _x41 _x36 t _x39 _x19 _x1 _x7 _x29 _x23 _x38
  have h9 : ¬ p false 0 2 := fun t => c412 h t _x1 h2 _x19 h0 h1
  exact c962 h h9 h5 _x5 h8 h3 h4 h7 h6
theorem c5806 (_x6 : ¬ p false 0 6) (_x2 : ¬ p false 0 2) (_x16 : ¬ p false 3 4) (_x18 : ¬ p false 3 6) (_x1 : ¬ p false 0 1) (_x14 : p false 2 5) (_x20 : p false 4 6) (_x15 : p false 2 6) (_x5 : ¬ p false 0 5) (_x9 : p false 1 4) (_x12 : ¬ p false 2 3) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c975 h _x1 _x2 _x5 _x6 t _x12 _x16 _x18)
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c972 h _x1 _x2 _x5 _x6 _x12 _x16 t _x18)
  exact c812 h _x9 h0 h1 _x14 _x15 _x20
theorem c5807 (_x6 : p false 0 6) (_x16 : ¬ p false 3 4) (_x18 : ¬ p false 3 6) (_x22 : p true 0 1) (_x14 : p false 2 5) (_x7 : p false 1 2) (_x10 : p false 1 5) (_x41 : ¬ p true 4 6) (_x36 : ¬ p true 2 6) (_x5 : ¬ p false 0 5) (_x19 : p false 4 5) (_x21 : p false 5 6) (_x9 : p false 1 4) (_x3 : p false 0 3) (_x11 : p false 1 6) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p false 1 3 := fun t => c346 h _x6 _x3 t _x7 _x14 _x21
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c5584 h _x6 t _x5 _x18 h0 _x10 _x41 _x16 _x19 _x36 _x22 _x7 _x29 _x23 _x38)
  exact c574 h _x6 _x3 h1 _x19 _x9 _x11
theorem c5808 (_x16 : ¬ p false 3 4) (_x18 : ¬ p false 3 6) (_x1 : ¬ p false 0 1) (_x14 : p false 2 5) (_x7 : p false 1 2) (_x10 : p false 1 5) (_x41 : ¬ p true 4 6) (_x36 : ¬ p true 2 6) (_x5 : ¬ p false 0 5) (_x19 : p false 4 5) (_x21 : p false 5 6) (_x9 : p false 1 4) (_x3 : p false 0 3) (_x11 : p false 1 6) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h3 : ¬ p false 2 3 := fun t => c5792 h t _x29 _x38 _x23
  have h4 : ¬ p false 0 6 := fun t => c5807 h t _x16 _x18 h0 _x14 _x7 _x10 _x41 _x36 _x5 _x19 _x21 _x9 _x3 _x11 _x29 _x23 _x38
  have h5 : p false 0 2 := Classical.byContradiction (fun t => c5806 h h4 t _x16 _x18 _x1 _x14 h1 h2 _x5 _x9 h3)
  have h6 : ¬ p false 3 5 := fun t => c664 h _x3 h5 h2 h1 _x19 t
  have h7 : ¬ p false 0 4 := fun t => c456 h t h5 _x14 _x21 _x11 _x9
  have h8 : ¬ p false 1 3 := fun t => c344 h _x3 h5 h2 _x21 _x10 t
  exact c968 h _x1 h7 _x5 h4 h8 _x16 h6 _x18
theorem c5809 (_x18 : ¬ p false 3 6) (_x1 : ¬ p false 0 1) (_x14 : p false 2 5) (_x7 : p false 1 2) (_x10 : p false 1 5) (_x41 : ¬ p true 4 6) (_x36 : ¬ p true 2 6) (_x5 : ¬ p false 0 5) (_x19 : p false 4 5) (_x21 : p false 5 6) (_x9 : p false 1 4) (_x3 : p false 0 3) (_x11 : p false 1 6) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h2 : ¬ p false 2 3 := fun t => c5792 h t _x29 _x38 _x23
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c5808 h t _x18 _x1 _x14 _x7 _x10 _x41 _x36 _x5 _x19 _x21 _x9 _x3 _x11 _x29 _x23 _x38)
  have h4 : ¬ p false 0 2 := fun t => c200 h _x3 t _x7 _x11 h0 h3
  have h5 : ¬ p false 3 5 := fun t => c766 h _x11 _x7 _x14 t h3 h0
  have h6 : ¬ p false 1 3 := fun t => c776 h t _x7 _x14 _x21 h0 h3
  have h7 : ¬ p false 0 6 := fun t => c242 h t _x3 h3 _x9 _x7 h1
  exact c974 h _x1 h4 _x5 h7 h6 h2 h5 _x18
theorem c5810 (_x39 : p true 3 6) (_x5 : ¬ p false 0 5) (_x19 : p false 4 5) (_x34 : p true 2 4) (_x9 : p false 1 4) (_x3 : p false 0 3) (_x11 : p false 1 6) (_x25 : p true 0 4) (_x37 : p true 3 4) (_x27 : p true 0 6) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h1 : ¬ p true 1 2 := fun t => c135 h h0 _x25 _x34 t _x29 _x38
  have h2 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h1)
  have h3 : ¬ p false 2 3 := fun t => c5792 h t _x29 _x38 _x23
  have h4 : p true 2 3 := Classical.byContradiction (fun t => c12 h h3 t)
  have h5 : ¬ p true 4 6 := fun t => c735 h _x27 h0 _x38 h4 _x34 t
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h5)
  have h7 : ¬ p true 2 6 := fun t => c737 h _x27 h0 _x38 _x37 _x34 t
  have h8 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h7)
  have h9 : ¬ p true 1 5 := fun t => c95 h h0 _x23 _x34 _x37 _x29 t
  have h10 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h9)
  have h11 : ¬ p true 5 6 := fun t => c635 h _x27 _x23 _x34 _x37 _x38 t
  have h12 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h11)
  have h13 : ¬ p true 2 5 := fun t => c711 h _x27 _x25 _x34 t _x38 _x39
  have h14 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h13)
  have h15 : ¬ p false 0 1 := fun t => c5805 h t h14 _x39 h2 h5 h7 h9 _x5 _x19 h12 _x3 _x11 _x37 _x29 _x23 _x38
  have h16 : p false 3 6 := Classical.byContradiction (fun t => c5809 h t h15 h14 h2 h10 h5 h7 _x5 _x19 h12 _x9 _x3 _x11 _x29 _x23 _x38)
  have h17 : ¬ p false 3 4 := fun t => c770 h _x11 h2 h14 _x19 t h16
  have h18 : ¬ p false 0 2 := fun t => c652 h _x3 t h14 _x19 h6 h16
  have h19 : ¬ p false 1 3 := fun t => c772 h t h2 h14 _x19 h6 h16
  have h20 : ¬ p false 0 4 := fun t => c700 h t _x3 h16 h8 h14 _x19
  have h21 : ¬ p false 3 5 := fun t => c780 h _x9 h2 h8 h16 t _x19
  exact c986 h h15 h18 h20 _x5 h19 h3 h17 h21
theorem c5811 (_x34 : p true 2 4) (_x3 : p false 0 3) (_x32 : ¬ p true 1 6) (_x25 : p true 0 4) (_x37 : p true 3 4) (_x27 : p true 0 6) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 1 4 := fun t => c5801 h t _x3 _x32 _x25 _x37 _x27 _x29 _x23 _x38
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h0)
  have h2 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h3 : ¬ p false 2 3 := fun t => c5792 h t _x29 _x38 _x23
  have h4 : p true 2 3 := Classical.byContradiction (fun t => c12 h h3 t)
  have h5 : ¬ p true 5 6 := fun t => c635 h _x27 _x23 _x34 _x37 _x38 t
  have h6 : ¬ p true 4 5 := fun t => c5802 h t h5 _x34 h0 _x25 _x27 _x29 _x23 _x38
  have h7 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h6)
  have h8 : ¬ p false 0 5 := fun t => c5804 h t _x34 _x3 _x32 _x25 _x37 _x27 _x29 _x23 _x38
  have h9 : p true 0 5 := Classical.byContradiction (fun t => c5 h h8 t)
  have h10 : ¬ p true 1 5 := fun t => c95 h h9 _x23 _x34 _x37 _x29 t
  have h11 : ¬ p true 2 6 := fun t => c737 h _x27 h9 _x38 _x37 _x34 t
  have h12 : ¬ p true 4 6 := fun t => c735 h _x27 h9 _x38 h4 _x34 t
  have h13 : ¬ p true 1 2 := fun t => c135 h h9 _x25 _x34 t _x29 _x38
  have h14 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h10)
  have h15 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h11)
  have h16 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h12)
  have h17 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h13)
  have h18 : ¬ p true 3 6 := fun t => c5810 h t h8 h7 _x34 h1 _x3 h2 _x25 _x37 _x27 _x29 _x23 _x38
  have h19 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h18)
  have h20 : p true 0 1 := Classical.byContradiction (fun t => c1397 h t h13 h0 h10 h11 h18 h12 h5)
  have h21 : ¬ p false 3 4 := fun t => c778 h h14 h17 h15 h19 t h7
  have h22 : ¬ p false 0 1 := fun t => c532 h _x3 t h14 h7 h16 h19
  have h23 : ¬ p false 0 4 := fun t => c580 h t _x3 h19 h2 h14 h7
  have h24 : ¬ p false 3 5 := fun t => c780 h h1 h17 h15 h19 t h7
  have h25 : ¬ p false 0 2 := fun t => c196 h _x3 t h17 h1 h16 h19
  have h26 : ¬ p true 2 5 := fun t => c43 h _x25 h20 _x29 _x38 t _x34
  have h27 : p false 1 3 := Classical.byContradiction (fun t => c986 h h22 h25 h23 h8 t h3 h21 h24)
  have h28 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h26)
  exact c820 h h1 h27 h19 h15 h28 h7
theorem c5812 (_x19 : p false 4 5) (_x5 : ¬ p false 0 5) (_x17 : ¬ p false 3 5) (_x14 : p false 2 5) (_x2 : ¬ p false 0 2) (_x1 : ¬ p false 0 1) (_x18 : p false 3 6) (_x15 : p false 2 6) (_x9 : p false 1 4) (_x3 : p false 0 3) (_x11 : p false 1 6) (_x25 : p true 0 4) (_x37 : p true 3 4) (_x12 : ¬ p false 2 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p false 0 4 := fun t => c700 h t _x3 _x18 _x15 _x14 _x19
  have h1 : ¬ p false 1 3 := fun t => c820 h _x9 t _x18 _x15 _x14 _x19
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c986 h _x1 _x2 h0 _x5 h1 _x12 t _x17)
  have h3 : ¬ p false 1 5 := fun t => c840 h t _x9 h2 _x18 _x15 _x14
  have h4 : ¬ p false 1 2 := fun t => c770 h _x11 t _x14 _x19 h2 _x18
  have h5 : p true 1 5 := Classical.byContradiction (fun t => c10 h h3 t)
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h h4 t)
  exact c79 h _x25 _x23 h6 h5 _x38 _x37
theorem c5813 (_x5 : ¬ p false 0 5) (_x14 : p false 2 5) (_x18 : p false 3 6) (_x15 : p false 2 6) (_x13 : p false 2 4) (_x9 : p false 1 4) (_x3 : p false 0 3) (_x11 : p false 1 6) (_x25 : p true 0 4) (_x37 : p true 3 4) (_x27 : p true 0 6) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p false 3 5 := fun t => c830 h _x11 _x9 _x13 _x14 t _x18
  have h1 : ¬ p false 0 2 := fun t => c212 h _x3 t _x13 _x9 _x11 _x18
  have h2 : ¬ p false 0 1 := fun t => c168 h _x3 t _x9 _x13 _x15 _x18
  have h3 : ¬ p false 2 3 := fun t => c5792 h t _x29 _x38 _x23
  have h4 : p true 2 3 := Classical.byContradiction (fun t => c12 h h3 t)
  have h5 : ¬ p false 4 5 := fun t => c5812 h t _x5 h0 _x14 h1 h2 _x18 _x15 _x9 _x3 _x11 _x25 _x37 h3 _x23 _x38
  have h6 : p true 4 5 := Classical.byContradiction (fun t => c19 h h5 t)
  have h7 : ¬ p true 1 2 := fun t => c73 h _x25 _x23 t _x29 _x38 h6
  have h8 : ¬ p true 5 6 := fun t => c623 h _x27 _x23 h4 _x37 h6 t
  have h9 : ¬ p true 1 5 := fun t => c85 h _x25 _x23 h4 _x29 t h6
  have h10 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h7)
  have h11 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h8)
  have h12 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h9)
  have h13 : ¬ p false 0 4 := fun t => c246 h t _x3 _x18 _x11 h10 _x13
  have h14 : ¬ p false 3 4 := fun t => c756 h h12 h10 _x13 t _x18 h11
  have h15 : ¬ p false 1 3 := fun t => c824 h _x9 t _x18 h11 _x14 _x13
  exact c986 h h2 h1 h13 _x5 h15 h3 h14 h0
theorem c5814 (_x14 : p false 2 5) (_x18 : p false 3 6) (_x15 : p false 2 6) (_x13 : p false 2 4) (_x9 : p false 1 4) (_x3 : p false 0 3) (_x11 : p false 1 6) (_x25 : p true 0 4) (_x37 : p true 3 4) (_x27 : p true 0 6) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p false 0 1 := fun t => c168 h _x3 t _x9 _x13 _x15 _x18
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h h0 t)
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5813 h t _x14 _x18 _x15 _x13 _x9 _x3 _x11 _x25 _x37 _x27 _x29 _x23 _x38)
  have h3 : ¬ p false 4 6 := fun t => c702 h h2 _x3 _x18 t _x13 _x14
  have h4 : ¬ p false 4 5 := fun t => c698 h h2 _x3 _x18 _x15 _x13 t
  have h5 : p true 4 6 := Classical.byContradiction (fun t => c20 h h3 t)
  have h6 : p true 4 5 := Classical.byContradiction (fun t => c19 h h4 t)
  exact c507 h _x27 h1 _x29 _x38 h6 h5
theorem c5815 (_x18 : p false 3 6) (_x15 : p false 2 6) (_x13 : p false 2 4) (_x9 : p false 1 4) (_x3 : p false 0 3) (_x11 : p false 1 6) (_x25 : p true 0 4) (_x37 : p true 3 4) (_x27 : p true 0 6) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p false 2 3 := fun t => c5792 h t _x29 _x38 _x23
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c12 h h0 t)
  have h2 : ¬ p false 0 1 := fun t => c168 h _x3 t _x9 _x13 _x15 _x18
  have h3 : ¬ p false 0 2 := fun t => c212 h _x3 t _x13 _x9 _x11 _x18
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h h2 t)
  have h5 : ¬ p false 2 5 := fun t => c5814 h t _x18 _x15 _x13 _x9 _x3 _x11 _x25 _x37 _x27 _x29 _x23 _x38
  have h6 : p true 2 5 := Classical.byContradiction (fun t => c14 h h5 t)
  have h7 : ¬ p true 1 5 := fun t => c99 h _x25 _x23 h6 t _x29 _x37
  have h8 : ¬ p true 4 5 := fun t => c41 h _x23 h4 _x29 _x37 t h6
  have h9 : ¬ p true 4 6 := fun t => c647 h _x27 _x23 h6 _x38 _x37 t
  have h10 : ¬ p true 5 6 := fun t => c715 h _x27 _x25 _x37 h1 h6 t
  have h11 : ¬ p true 1 2 := fun t => c31 h _x25 h4 t h6 _x38 _x37
  have h12 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h7)
  have h13 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h8)
  have h14 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h9)
  have h15 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h10)
  have h16 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h11)
  have h17 : ¬ p false 3 4 := fun t => c778 h h12 h16 _x15 _x18 t h13
  have h18 : ¬ p false 3 5 := fun t => c832 h h12 _x9 _x13 _x15 _x18 t
  have h19 : ¬ p false 0 4 := fun t => c584 h t _x3 _x18 h15 h12 _x9
  have h20 : ¬ p false 0 5 := fun t => c582 h t _x3 _x18 h14 _x9 h12
  have h21 : ¬ p false 1 3 := fun t => c818 h h12 t _x18 _x15 _x13 h13
  exact c986 h h2 h3 h19 h20 h21 h0 h17 h18
theorem c5816 (_x17 : ¬ p false 3 5) (_x2 : ¬ p false 0 2) (_x1 : ¬ p false 0 1) (_x16 : ¬ p false 3 4) (_x5 : ¬ p false 0 5) (_x7 : p false 1 2) (_x21 : p false 5 6) (_x10 : p false 1 5) (_x18 : ¬ p false 3 6) (_x13 : p false 2 4) (_x12 : ¬ p false 2 3) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c972 h _x1 _x2 _x5 t _x12 _x16 _x17 _x18)
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c982 h _x1 _x2 t _x5 _x12 _x16 _x17 _x18)
  exact c474 h h0 h1 _x13 _x7 _x10 _x21
theorem c5817 (_x2 : ¬ p false 0 2) (_x1 : ¬ p false 0 1) (_x16 : ¬ p false 3 4) (_x5 : ¬ p false 0 5) (_x7 : p false 1 2) (_x19 : p false 4 5) (_x21 : p false 5 6) (_x20 : p false 4 6) (_x10 : p false 1 5) (_x18 : ¬ p false 3 6) (_x15 : p false 2 6) (_x13 : p false 2 4) (_x3 : p false 0 3) (_x12 : ¬ p false 2 3) : False := by
  have h0 : p false 3 5 := Classical.byContradiction (fun t => c5816 h t _x2 _x1 _x16 _x5 _x7 _x21 _x10 _x18 _x13 _x12)
  have h1 : ¬ p false 1 3 := fun t => c784 h t _x7 _x15 _x20 _x19 h0
  have h2 : ¬ p false 0 4 := fun t => c126 h t _x3 h0 _x10 _x7 _x13
  exact c985 h _x1 _x2 h2 _x5 h1 _x12 _x16 _x18
theorem c5818 (_x1 : ¬ p false 0 1) (_x16 : ¬ p false 3 4) (_x5 : ¬ p false 0 5) (_x7 : p false 1 2) (_x19 : p false 4 5) (_x21 : p false 5 6) (_x20 : p false 4 6) (_x10 : p false 1 5) (_x18 : ¬ p false 3 6) (_x15 : p false 2 6) (_x13 : p false 2 4) (_x9 : p false 1 4) (_x3 : p false 0 3) (_x12 : ¬ p false 2 3) : False := by
  have h0 : p false 0 2 := Classical.byContradiction (fun t => c5817 h t _x1 _x16 _x5 _x7 _x19 _x21 _x20 _x10 _x18 _x15 _x13 _x3 _x12)
  have h1 : ¬ p false 3 5 := fun t => c92 h _x3 h0 _x13 _x9 _x10 t
  have h2 : ¬ p false 0 6 := fun t => c434 h t h0 _x7 _x10 _x19 _x20
  have h3 : ¬ p false 0 4 := fun t => c436 h t h0 _x7 _x10 _x21 _x20
  exact c967 h _x1 h3 _x5 h2 _x12 _x16 h1 _x18
theorem c5819 (_x16 : ¬ p false 3 4) (_x5 : ¬ p false 0 5) (_x7 : p false 1 2) (_x19 : p false 4 5) (_x21 : p false 5 6) (_x41 : ¬ p true 4 6) (_x31 : ¬ p true 1 5) (_x18 : ¬ p false 3 6) (_x36 : ¬ p true 2 6) (_x13 : p false 2 4) (_x9 : p false 1 4) (_x3 : p false 0 3) (_x11 : p false 1 6) (_x37 : p true 3 4) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h2 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h4 : ¬ p false 2 3 := fun t => c5792 h t _x29 _x38 _x23
  have h5 : p false 0 1 := Classical.byContradiction (fun t => c5818 h t _x16 _x5 _x7 _x19 _x21 h0 h1 _x18 h3 _x13 _x9 _x3 h4)
  have h6 : ¬ p false 0 4 := fun t => c392 h t h5 _x7 h3 _x21 _x19
  have h7 : ¬ p false 0 6 := fun t => c5435 h _x31 _x37 _x41 _x36 t h2 _x19 h5 _x7 _x29 _x23 _x38
  have h8 : ¬ p false 0 2 := fun t => c412 h t h5 h1 _x19 h0 h3
  have h9 : ¬ p false 3 5 := fun t => c544 h _x3 h5 _x11 h0 _x19 t
  exact c962 h h8 h6 _x5 h7 h4 _x16 h9 _x18
theorem c5820 (_x5 : ¬ p false 0 5) (_x7 : p false 1 2) (_x19 : p false 4 5) (_x21 : p false 5 6) (_x41 : ¬ p true 4 6) (_x31 : ¬ p true 1 5) (_x18 : ¬ p false 3 6) (_x36 : ¬ p true 2 6) (_x13 : p false 2 4) (_x9 : p false 1 4) (_x3 : p false 0 3) (_x11 : p false 1 6) (_x37 : p true 3 4) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h3 : ¬ p false 2 3 := fun t => c5792 h t _x29 _x38 _x23
  have h4 : p false 3 4 := Classical.byContradiction (fun t => c5819 h t _x5 _x7 _x19 _x21 _x41 _x31 _x18 _x36 _x13 _x9 _x3 _x11 _x37 _x29 _x23 _x38)
  have h5 : ¬ p false 0 1 := fun t => c180 h _x3 t _x11 h2 _x13 h4
  have h6 : ¬ p false 0 2 := fun t => c200 h _x3 t _x7 _x11 h0 h4
  have h7 : ¬ p false 0 6 := fun t => c562 h t _x3 h4 _x9 h1 _x21
  have h8 : ¬ p false 1 3 := fun t => c804 h h1 t h4 _x13 h2 _x21
  have h9 : ¬ p false 3 5 := fun t => c856 h _x11 h1 t h4 _x13 h2
  exact c974 h h5 h6 _x5 h7 h8 h3 h9 _x18
theorem c5821 (_x35 : p true 2 5) (_x36 : ¬ p true 2 6) (_x13 : p false 2 4) (_x9 : p false 1 4) (_x3 : p false 0 3) (_x11 : p false 1 6) (_x25 : p true 0 4) (_x37 : p true 3 4) (_x27 : p true 0 6) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h1 : ¬ p false 3 6 := fun t => c5815 h t h0 _x13 _x9 _x3 _x11 _x25 _x37 _x27 _x29 _x23 _x38
  have h2 : p true 3 6 := Classical.byContradiction (fun t => c18 h h1 t)
  have h3 : ¬ p false 2 3 := fun t => c5792 h t _x29 _x38 _x23
  have h4 : p true 2 3 := Classical.byContradiction (fun t => c12 h h3 t)
  have h5 : ¬ p true 1 5 := fun t => c99 h _x25 _x23 _x35 t _x29 _x37
  have h6 : ¬ p true 4 6 := fun t => c647 h _x27 _x23 _x35 _x38 _x37 t
  have h7 : ¬ p true 5 6 := fun t => c715 h _x27 _x25 _x37 h4 _x35 t
  have h8 : ¬ p true 4 5 := fun t => c651 h _x27 _x23 _x35 t _x37 h2
  have h9 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h5)
  have h10 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h6)
  have h11 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h7)
  have h12 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h8)
  have h13 : ¬ p true 1 2 := fun t => c5292 h _x35 _x11 _x13 h12 _x25 h0 _x37 t _x29 _x38
  have h14 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h13)
  have h15 : p false 0 5 := Classical.byContradiction (fun t => c5820 h t h14 h12 h11 h6 h5 h1 _x36 _x13 _x9 _x3 _x11 _x37 _x29 _x23 _x38)
  have h16 : ¬ p false 0 2 := fun t => c448 h h15 t _x13 h10 _x11 h9
  have h17 : ¬ p false 0 6 := fun t => c492 h t h15 h9 _x9 _x13 h0
  have h18 : ¬ p false 0 1 := fun t => c396 h h15 t _x9 _x13 h0 h11
  have h19 : ¬ p false 1 3 := fun t => c348 h h15 _x3 t h14 h0 h11
  have h20 : ¬ p false 3 4 := fun t => c568 h h15 _x3 t h10 _x11 h9
  have h21 : ¬ p false 0 4 := fun t => c488 h h15 t h10 h0 h14 h9
  exact c980 h h18 h16 h21 h17 h19 h3 h20 h1
theorem c5822 (_x1 : ¬ p false 0 1) (_x16 : ¬ p false 3 4) (_x4 : ¬ p false 0 4) (_x6 : ¬ p false 0 6) (_x8 : ¬ p false 1 3) (_x5 : p false 0 5) (_x18 : ¬ p false 3 6) (_x15 : p false 2 6) (_x13 : p false 2 4) (_x9 : p false 1 4) (_x11 : p false 1 6) (_x37 : p true 3 4) (_x27 : p true 0 6) (_x12 : ¬ p false 2 3) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c980 h _x1 t _x4 _x6 _x8 _x12 _x16 _x18)
  have h2 : ¬ p false 5 6 := fun t => c444 h _x5 h1 _x13 _x9 _x11 t
  have h3 : ¬ p false 4 5 := fun t => c458 h _x5 h1 _x15 _x11 _x9 t
  have h4 : p true 5 6 := Classical.byContradiction (fun t => c21 h h2 t)
  have h5 : p true 4 5 := Classical.byContradiction (fun t => c19 h h3 t)
  exact c503 h _x27 h0 _x29 _x37 h5 h4
theorem c5823 (_x1 : p false 0 1) (_x5 : p false 0 5) (_x14 : p false 2 5) (_x15 : p false 2 6) (_x13 : p false 2 4) (_x9 : p false 1 4) (_x3 : p false 0 3) (_x11 : p false 1 6) (_x37 : p true 3 4) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p false 4 5 := fun t => c418 h _x5 _x1 _x11 _x15 _x13 t
  have h1 : ¬ p false 5 6 := fun t => c396 h _x5 _x1 _x9 _x13 _x15 t
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c19 h h0 t)
  have h3 : p true 5 6 := Classical.byContradiction (fun t => c21 h h1 t)
  exact c4231 h _x9 _x37 _x13 h2 _x15 _x14 _x38 h3 _x5 _x3 _x1
theorem c5824 (_x5 : p false 0 5) (_x14 : p false 2 5) (_x18 : ¬ p false 3 6) (_x15 : p false 2 6) (_x13 : p false 2 4) (_x9 : p false 1 4) (_x3 : p false 0 3) (_x11 : p false 1 6) (_x37 : p true 3 4) (_x27 : p true 0 6) (_x12 : ¬ p false 2 3) (_x29 : p true 1 3) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p false 1 3 := fun t => c110 h _x5 _x3 t _x9 _x13 _x14
  have h1 : ¬ p false 0 6 := fun t => c496 h t _x5 _x14 _x13 _x9 _x11
  have h2 : ¬ p false 0 4 := fun t => c472 h _x5 t _x9 _x11 _x15 _x14
  have h3 : ¬ p false 0 1 := fun t => c5823 h t _x5 _x14 _x15 _x13 _x9 _x3 _x11 _x37 _x38
  have h4 : p false 3 4 := Classical.byContradiction (fun t => c5822 h h3 t h2 h1 h0 _x5 _x18 _x15 _x13 _x9 _x11 _x37 _x27 _x12 _x29)
  have h5 : ¬ p false 3 5 := fun t => c838 h _x11 _x9 h4 t _x14 _x15
  have h6 : ¬ p false 0 2 := fun t => c220 h _x3 t _x15 _x11 _x9 h4
  exact c979 h h3 h6 h2 h1 h0 _x12 h5 _x18
theorem c5825 (_x8 : p false 1 3) (_x22 : p true 0 1) (_x16 : p false 3 4) (_x14 : p false 2 5) (_x15 : p false 2 6) (_x13 : p false 2 4) (_x11 : p false 1 6) (_x37 : p true 3 4) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 5 6 := fun t => c802 h _x11 _x8 _x16 _x13 _x14 t
  have h1 : ¬ p false 4 5 := fun t => c806 h _x11 _x8 _x16 t _x14 _x15
  have h2 : p true 5 6 := Classical.byContradiction (fun t => c21 h h0 t)
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c19 h h1 t)
  exact c503 h _x27 _x22 _x29 _x37 h3 h2
theorem c5826 (_x16 : p false 3 4) (_x5 : ¬ p false 0 5) (_x14 : p false 2 5) (_x18 : ¬ p false 3 6) (_x15 : p false 2 6) (_x13 : p false 2 4) (_x9 : p false 1 4) (_x3 : p false 0 3) (_x11 : p false 1 6) (_x37 : p true 3 4) (_x27 : p true 0 6) (_x12 : ¬ p false 2 3) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 0 1 := fun t => c180 h _x3 t _x11 _x15 _x13 _x16
  have h1 : ¬ p false 3 5 := fun t => c838 h _x11 _x9 _x16 t _x14 _x15
  have h2 : ¬ p false 0 2 := fun t => c220 h _x3 t _x15 _x11 _x9 _x16
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h h0 t)
  have h4 : ¬ p false 1 3 := fun t => c5825 h t h3 _x16 _x14 _x15 _x13 _x11 _x37 _x27 _x29
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c974 h h0 h2 _x5 t h4 _x12 h1 _x18)
  have h6 : ¬ p false 5 6 := fun t => c682 h h5 _x3 _x16 _x13 _x14 t
  have h7 : ¬ p false 4 5 := fun t => c686 h h5 _x3 _x16 t _x14 _x15
  have h8 : p true 5 6 := Classical.byContradiction (fun t => c21 h h6 t)
  have h9 : p true 4 5 := Classical.byContradiction (fun t => c19 h h7 t)
  exact c503 h _x27 h3 _x29 _x37 h9 h8
theorem c5827 (_x4 : p false 0 4) (_x6 : p false 0 6) (_x14 : p false 2 5) (_x13 : p false 2 4) (_x11 : p false 1 6) (_x25 : p true 0 4) (_x37 : p true 3 4) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p false 2 3 := fun t => c5792 h t _x29 _x38 _x23
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c12 h h0 t)
  have h2 : ¬ p false 1 5 := fun t => c478 h _x6 _x4 _x13 _x14 t _x11
  have h3 : p true 1 5 := Classical.byContradiction (fun t => c10 h h2 t)
  have h4 : ¬ p true 1 2 := fun t => c79 h _x25 _x23 t h3 _x38 _x37
  have h5 : ¬ p true 4 5 := fun t => c85 h _x25 _x23 h1 _x29 h3 t
  have h6 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h4)
  have h7 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h5)
  exact c484 h _x6 _x4 h7 _x14 h6 _x11
theorem c5828 (_x6 : p false 0 6) (_x1 : ¬ p false 0 1) (_x16 : ¬ p false 3 4) (_x5 : ¬ p false 0 5) (_x14 : p false 2 5) (_x18 : ¬ p false 3 6) (_x15 : p false 2 6) (_x13 : p false 2 4) (_x9 : p false 1 4) (_x3 : p false 0 3) (_x11 : p false 1 6) (_x25 : p true 0 4) (_x37 : p true 3 4) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h2 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h3 : ¬ p false 2 3 := fun t => c5792 h t _x29 _x38 _x23
  have h4 : p true 2 3 := Classical.byContradiction (fun t => c12 h h3 t)
  have h5 : ¬ p false 1 3 := fun t => c230 h _x6 _x3 t _x9 _x13 _x15
  have h6 : ¬ p false 0 4 := fun t => c5827 h t _x6 _x14 _x13 _x11 _x25 _x37 _x29 _x23 _x38
  have h7 : p false 0 2 := Classical.byContradiction (fun t => c985 h _x1 t h6 _x5 h5 h3 _x16 _x18)
  have h8 : ¬ p false 4 5 := fun t => c454 h _x6 h7 _x14 t _x9 _x11
  have h9 : p true 4 5 := Classical.byContradiction (fun t => c19 h h8 t)
  have h10 : ¬ p true 4 6 := fun t => c511 h h1 h0 _x29 h2 t h9
  have h11 : ¬ p true 1 5 := fun t => c85 h _x25 _x23 h4 _x29 t h9
  have h12 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h10)
  have h13 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h11)
  exact c450 h _x6 h7 _x14 h13 _x9 h12
theorem c5829 (_x8 : ¬ p false 1 3) (_x6 : ¬ p false 0 6) (_x1 : ¬ p false 0 1) (_x16 : ¬ p false 3 4) (_x5 : ¬ p false 0 5) (_x14 : p false 2 5) (_x18 : ¬ p false 3 6) (_x15 : p false 2 6) (_x9 : p false 1 4) (_x11 : p false 1 6) (_x25 : p true 0 4) (_x37 : p true 3 4) (_x27 : p true 0 6) (_x12 : ¬ p false 2 3) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c975 h _x1 t _x5 _x6 _x8 _x12 _x16 _x18)
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c970 h _x1 t _x5 _x6 _x8 _x12 _x16 _x18)
  have h3 : ¬ p false 5 6 := fun t => c456 h h2 h1 _x14 t _x11 _x9
  have h4 : p true 5 6 := Classical.byContradiction (fun t => c21 h h3 t)
  have h5 : ¬ p true 4 5 := fun t => c503 h _x27 h0 _x29 _x37 t h4
  have h6 : ¬ p true 1 5 := fun t => c595 h _x27 _x25 _x37 _x29 t h4
  have h7 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h5)
  have h8 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h6)
  exact c460 h h2 h1 _x15 _x11 h8 h7
theorem c5830 (_x1 : ¬ p false 0 1) (_x36 : ¬ p true 2 6) (_x13 : p false 2 4) (_x9 : p false 1 4) (_x3 : p false 0 3) (_x11 : p false 1 6) (_x25 : p true 0 4) (_x37 : p true 3 4) (_x27 : p true 0 6) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p false 2 3 := fun t => c5792 h t _x29 _x38 _x23
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h2 : ¬ p false 3 6 := fun t => c5815 h t h1 _x13 _x9 _x3 _x11 _x25 _x37 _x27 _x29 _x23 _x38
  have h3 : ¬ p true 2 5 := fun t => c5821 h t _x36 _x13 _x9 _x3 _x11 _x25 _x37 _x27 _x29 _x23 _x38
  have h4 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h3)
  have h5 : ¬ p false 0 5 := fun t => c5824 h t h4 h2 h1 _x13 _x9 _x3 _x11 _x37 _x27 h0 _x29 _x38
  have h6 : ¬ p false 3 4 := fun t => c5826 h t h5 h4 h2 h1 _x13 _x9 _x3 _x11 _x37 _x27 h0 _x29
  have h7 : p true 0 5 := Classical.byContradiction (fun t => c5 h h5 t)
  have h8 : p true 3 6 := Classical.byContradiction (fun t => c18 h h2 t)
  have h9 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h10 : ¬ p false 0 6 := fun t => c5828 h t _x1 h6 h5 h4 h2 h1 _x13 _x9 _x3 _x11 _x25 _x37 _x29 _x23 _x38
  have h11 : p false 1 3 := Classical.byContradiction (fun t => c5829 h t h10 _x1 h6 h5 h4 h2 h1 _x9 _x11 _x25 _x37 _x27 h0 _x29)
  have h12 : ¬ p false 0 4 := fun t => c232 h t _x3 h11 _x11 h1 _x13
  have h13 : p false 3 5 := Classical.byContradiction (fun t => c967 h _x1 h12 h5 h10 h0 h6 t h2)
  have h14 : ¬ p false 4 5 := fun t => c814 h _x11 h11 h13 t _x13 h1
  have h15 : ¬ p false 4 6 := fun t => c812 h _x9 h11 h13 h4 h1 t
  have h16 : p true 4 5 := Classical.byContradiction (fun t => c19 h h14 t)
  have h17 : p true 4 6 := Classical.byContradiction (fun t => c20 h h15 t)
  exact c511 h h7 h9 _x29 h8 h17 h16
theorem c5831 (_x8 : p false 1 3) (_x6 : ¬ p false 0 6) (_x17 : ¬ p false 3 5) (_x16 : ¬ p false 3 4) (_x5 : ¬ p false 0 5) (_x14 : p false 2 5) (_x18 : ¬ p false 3 6) (_x15 : p false 2 6) (_x13 : p false 2 4) (_x9 : p false 1 4) (_x3 : p false 0 3) (_x11 : p false 1 6) (_x25 : p true 0 4) (_x12 : ¬ p false 2 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h1 : ¬ p false 0 4 := fun t => c232 h t _x3 _x8 _x11 _x15 _x13
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c962 h t h1 _x5 _x6 _x12 _x16 _x17 _x18)
  have h3 : ¬ p false 5 6 := fun t => c336 h _x3 h2 _x14 t _x11 _x8
  have h4 : ¬ p false 4 6 := fun t => c224 h _x3 h2 _x15 t _x9 _x8
  have h5 : p true 5 6 := Classical.byContradiction (fun t => c21 h h3 t)
  have h6 : p true 4 6 := Classical.byContradiction (fun t => c20 h h4 t)
  exact c629 h _x25 _x23 h0 _x38 h5 h6
theorem c5832 (_x41 : p true 4 6) (_x4 : ¬ p false 0 4) (_x8 : ¬ p false 1 3) (_x6 : ¬ p false 0 6) (_x17 : ¬ p false 3 5) (_x16 : ¬ p false 3 4) (_x5 : ¬ p false 0 5) (_x18 : ¬ p false 3 6) (_x15 : p false 2 6) (_x9 : p false 1 4) (_x25 : p true 0 4) (_x37 : p true 3 4) (_x27 : p true 0 6) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p false 2 3 := fun t => c5792 h t _x29 _x38 _x23
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c12 h h0 t)
  have h2 : ¬ p true 1 2 := fun t => c191 h _x27 _x23 t _x29 _x37 _x41
  have h3 : ¬ p true 4 5 := fun t => c627 h _x27 _x23 h1 _x38 t _x41
  have h4 : ¬ p true 5 6 := fun t => c629 h _x25 _x23 h1 _x38 t _x41
  have h5 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h2)
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h3)
  have h7 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h4)
  exact c5571 h _x4 _x17 _x9 _x5 _x8 h7 _x18 _x6 _x16 h6 _x15 h5
theorem c5833 (_x4 : ¬ p false 0 4) (_x8 : ¬ p false 1 3) (_x6 : ¬ p false 0 6) (_x17 : ¬ p false 3 5) (_x1 : p false 0 1) (_x16 : ¬ p false 3 4) (_x5 : ¬ p false 0 5) (_x14 : p false 2 5) (_x18 : ¬ p false 3 6) (_x15 : p false 2 6) (_x9 : p false 1 4) (_x11 : p false 1 6) (_x25 : p true 0 4) (_x37 : p true 3 4) (_x27 : p true 0 6) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p false 2 3 := fun t => c5792 h t _x29 _x38 _x23
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c12 h h0 t)
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c963 h t _x4 _x5 _x6 _x8 _x16 _x17 _x18)
  have h3 : ¬ p true 4 6 := fun t => c5832 h t _x4 _x8 _x6 _x17 _x16 _x5 _x18 _x15 _x9 _x25 _x37 _x27 _x29 _x23 _x38
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h3)
  have h5 : ¬ p false 4 5 := fun t => c2865 h _x17 t _x18 _x16 _x8 _x5 h4 _x6 _x14 _x4 _x11
  have h6 : ¬ p false 5 6 := fun t => c404 h h2 _x1 _x9 h4 t _x14
  have h7 : p true 4 5 := Classical.byContradiction (fun t => c19 h h5 t)
  have h8 : p true 5 6 := Classical.byContradiction (fun t => c21 h h6 t)
  exact c623 h _x27 _x23 h1 _x37 h7 h8
theorem c5834 (_x4 : p false 0 4) (_x1 : p false 0 1) (_x14 : p false 2 5) (_x15 : p false 2 6) (_x13 : p false 2 4) (_x11 : p false 1 6) (_x37 : p true 3 4) (_x27 : p true 0 6) (_x33 : p true 2 3) (_x23 : p true 0 2) : False := by
  have h0 : ¬ p false 4 5 := fun t => c420 h _x4 _x1 _x11 _x15 _x14 t
  have h1 : ¬ p false 5 6 := fun t => c426 h _x4 _x1 _x11 t _x14 _x13
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c19 h h0 t)
  have h3 : p true 5 6 := Classical.byContradiction (fun t => c21 h h1 t)
  exact c623 h _x27 _x23 _x33 _x37 h2 h3
theorem c5835 (_x6 : ¬ p false 0 6) (_x36 : ¬ p true 2 6) (_x13 : p false 2 4) (_x9 : p false 1 4) (_x3 : p false 0 3) (_x11 : p false 1 6) (_x25 : p true 0 4) (_x37 : p true 3 4) (_x27 : p true 0 6) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p false 2 3 := fun t => c5792 h t _x29 _x38 _x23
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c12 h h0 t)
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h3 : ¬ p true 2 5 := fun t => c5821 h t _x36 _x13 _x9 _x3 _x11 _x25 _x37 _x27 _x29 _x23 _x38
  have h4 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h3)
  have h5 : p false 0 1 := Classical.byContradiction (fun t => c5830 h t _x36 _x13 _x9 _x3 _x11 _x25 _x37 _x27 _x29 _x23 _x38)
  have h6 : ¬ p false 0 4 := fun t => c5834 h t h5 h4 h2 _x13 _x11 _x37 _x27 h1 _x23
  have h7 : ¬ p false 3 5 := fun t => c300 h _x3 h5 _x11 h2 h4 t
  have h8 : ¬ p false 3 6 := fun t => c5815 h t h2 _x13 _x9 _x3 _x11 _x25 _x37 _x27 _x29 _x23 _x38
  have h9 : ¬ p false 0 5 := fun t => c5824 h t h4 h8 h2 _x13 _x9 _x3 _x11 _x37 _x27 h0 _x29 _x38
  have h10 : ¬ p false 3 4 := fun t => c5826 h t h9 h4 h8 h2 _x13 _x9 _x3 _x11 _x37 _x27 h0 _x29
  have h11 : ¬ p false 1 3 := fun t => c5831 h t _x6 h7 h10 h9 h4 h8 h2 _x13 _x9 _x3 _x11 _x25 h0 _x23 _x38
  exact c5833 h h6 h11 _x6 h7 h5 h10 h9 h4 h8 h2 _x9 _x11 _x25 _x37 _x27 _x29 _x23 _x38
theorem c5836 (_x36 : ¬ p true 2 6) (_x13 : p false 2 4) (_x9 : p false 1 4) (_x3 : p false 0 3) (_x11 : p false 1 6) (_x25 : p true 0 4) (_x37 : p true 3 4) (_x27 : p true 0 6) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p false 2 3 := fun t => c5792 h t _x29 _x38 _x23
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c12 h h0 t)
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h3 : ¬ p true 2 5 := fun t => c5821 h t _x36 _x13 _x9 _x3 _x11 _x25 _x37 _x27 _x29 _x23 _x38
  have h4 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h3)
  have h5 : p false 0 1 := Classical.byContradiction (fun t => c5830 h t _x36 _x13 _x9 _x3 _x11 _x25 _x37 _x27 _x29 _x23 _x38)
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c5835 h t _x36 _x13 _x9 _x3 _x11 _x25 _x37 _x27 _x29 _x23 _x38)
  have h7 : ¬ p false 5 6 := fun t => c394 h h6 h5 _x9 _x13 h4 t
  have h8 : ¬ p false 4 5 := fun t => c398 h h6 h5 _x9 t h4 h2
  have h9 : p true 5 6 := Classical.byContradiction (fun t => c21 h h7 t)
  have h10 : p true 4 5 := Classical.byContradiction (fun t => c19 h h8 t)
  exact c623 h _x27 _x23 h1 _x37 h10 h9
theorem c5837 (_x41 : p true 4 6) (_x35 : ¬ p true 2 5) (_x28 : ¬ p true 1 2) (_x40 : ¬ p true 4 5) (_x36 : p true 2 6) (_x30 : ¬ p true 1 4) (_x25 : p true 0 4) (_x37 : p true 3 4) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p false 2 3 := fun t => c5792 h t _x29 _x38 _x23
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c12 h h0 t)
  have h2 : ¬ p true 0 1 := fun t => c157 h _x25 t _x29 h1 _x36 _x41
  exact c5442 h _x37 _x35 _x28 _x25 _x30 _x41 _x36 _x40 h2 _x29 _x23 _x38
theorem c5838 (_x1 : p false 0 1) (_x20 : p false 4 6) (_x14 : p false 2 5) (_x7 : p false 1 2) (_x21 : p false 5 6) (_x19 : p false 4 5) (_x13 : p false 2 4) (_x9 : p false 1 4) (_x3 : p false 0 3) (_x11 : p false 1 6) (_x12 : ¬ p false 2 3) : False := by
  have h0 : ¬ p false 3 4 := fun t => c32 h _x3 _x1 _x7 _x14 _x19 t
  have h1 : ¬ p false 3 6 := fun t => c268 h _x3 _x1 _x7 _x14 _x21 t
  have h2 : ¬ p false 3 5 := fun t => c28 h _x3 _x1 _x7 _x13 _x19 t
  have h3 : ¬ p false 0 4 := fun t => c426 h t _x1 _x11 _x21 _x14 _x13
  have h4 : ¬ p false 0 6 := fun t => c394 h t _x1 _x9 _x13 _x14 _x21
  have h5 : ¬ p false 0 2 := fun t => c428 h t _x1 _x11 _x21 _x19 _x13
  have h6 : ¬ p false 0 5 := fun t => c422 h t _x1 _x11 _x20 _x13 _x14
  exact c962 h h5 h3 h6 h4 _x12 h0 h2 h1
theorem c5839 (_x4 : ¬ p false 0 4) (_x16 : ¬ p false 3 4) (_x5 : ¬ p false 0 5) (_x18 : ¬ p false 3 6) (_x6 : ¬ p false 0 6) (_x1 : ¬ p false 0 1) (_x20 : p false 4 6) (_x14 : p false 2 5) (_x13 : p false 2 4) (_x11 : p false 1 6) (_x12 : ¬ p false 2 3) : False := by
  have h0 : p false 3 5 := Classical.byContradiction (fun t => c967 h _x1 _x4 _x5 _x6 _x12 _x16 t _x18)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c970 h _x1 _x4 _x5 _x6 t _x12 _x16 _x18)
  exact c810 h _x11 h1 h0 _x14 _x13 _x20
theorem c5840 (_x16 : ¬ p false 3 4) (_x5 : ¬ p false 0 5) (_x18 : ¬ p false 3 6) (_x6 : ¬ p false 0 6) (_x1 : ¬ p false 0 1) (_x20 : p false 4 6) (_x14 : p false 2 5) (_x21 : p false 5 6) (_x19 : p false 4 5) (_x13 : p false 2 4) (_x9 : p false 1 4) (_x3 : p false 0 3) (_x11 : p false 1 6) (_x12 : ¬ p false 2 3) : False := by
  have h0 : p false 0 4 := Classical.byContradiction (fun t => c5839 h t _x16 _x5 _x18 _x6 _x1 _x20 _x14 _x13 _x11 _x12)
  have h1 : ¬ p false 1 3 := fun t => c560 h h0 _x3 t _x11 _x21 _x19
  have h2 : ¬ p false 0 2 := fun t => c456 h h0 t _x14 _x21 _x11 _x9
  exact c975 h _x1 h2 _x5 _x6 h1 _x12 _x16 _x18
theorem c5841 (_x5 : ¬ p false 0 5) (_x18 : ¬ p false 3 6) (_x6 : ¬ p false 0 6) (_x20 : p false 4 6) (_x14 : p false 2 5) (_x7 : p false 1 2) (_x21 : p false 5 6) (_x19 : p false 4 5) (_x13 : p false 2 4) (_x9 : p false 1 4) (_x3 : p false 0 3) (_x11 : p false 1 6) (_x12 : ¬ p false 2 3) : False := by
  have h0 : ¬ p false 0 1 := fun t => c5838 h t _x20 _x14 _x7 _x21 _x19 _x13 _x9 _x3 _x11 _x12
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c5840 h t _x5 _x18 _x6 h0 _x20 _x14 _x21 _x19 _x13 _x9 _x3 _x11 _x12)
  have h2 : ¬ p false 0 2 := fun t => c656 h _x3 t _x14 _x21 _x20 h1
  have h3 : ¬ p false 3 5 := fun t => c754 h _x11 _x7 _x13 h1 t _x21
  have h4 : ¬ p false 1 3 := fun t => c802 h _x11 t h1 _x13 _x14 _x21
  exact c974 h h0 h2 _x5 _x6 h4 _x12 h3 _x18
theorem c5842 (_x18 : ¬ p false 3 6) (_x6 : ¬ p false 0 6) (_x20 : p false 4 6) (_x14 : p false 2 5) (_x7 : p false 1 2) (_x21 : p false 5 6) (_x19 : p false 4 5) (_x13 : p false 2 4) (_x9 : p false 1 4) (_x3 : p false 0 3) (_x11 : p false 1 6) (_x12 : ¬ p false 2 3) : False := by
  have h0 : ¬ p false 0 1 := fun t => c5838 h t _x20 _x14 _x7 _x21 _x19 _x13 _x9 _x3 _x11 _x12
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c5841 h t _x18 _x6 _x20 _x14 _x7 _x21 _x19 _x13 _x9 _x3 _x11 _x12)
  have h2 : ¬ p false 1 3 := fun t => c110 h h1 _x3 t _x9 _x13 _x14
  have h3 : ¬ p false 0 4 := fun t => c486 h h1 t _x20 _x11 _x7 _x14
  have h4 : ¬ p false 0 2 := fun t => c438 h h1 t _x7 _x11 _x20 _x19
  have h5 : ¬ p false 3 4 := fun t => c564 h h1 _x3 t _x9 _x11 _x21
  exact c980 h h0 h4 h3 _x6 h2 _x12 h5 _x18
theorem c5843 (_x6 : ¬ p false 0 6) (_x20 : p false 4 6) (_x14 : p false 2 5) (_x7 : p false 1 2) (_x21 : p false 5 6) (_x19 : p false 4 5) (_x13 : p false 2 4) (_x9 : p false 1 4) (_x3 : p false 0 3) (_x11 : p false 1 6) (_x12 : ¬ p false 2 3) : False := by
  have h0 : ¬ p false 0 1 := fun t => c5838 h t _x20 _x14 _x7 _x21 _x19 _x13 _x9 _x3 _x11 _x12
  have h1 : p false 3 6 := Classical.byContradiction (fun t => c5842 h t _x6 _x20 _x14 _x7 _x21 _x19 _x13 _x9 _x3 _x11 _x12)
  have h2 : ¬ p false 0 2 := fun t => c212 h _x3 t _x13 _x9 _x11 h1
  have h3 : ¬ p false 0 5 := fun t => c578 h t _x3 h1 _x11 _x9 _x19
  have h4 : ¬ p false 3 5 := fun t => c758 h _x11 _x7 _x13 _x19 t h1
  have h5 : ¬ p false 1 3 := fun t => c824 h _x9 t h1 _x21 _x14 _x13
  have h6 : ¬ p false 3 4 := fun t => c770 h _x11 _x7 _x14 _x19 t h1
  exact c976 h h0 h2 h3 _x6 h5 _x12 h6 h4
theorem c5844 (_x3 : p false 0 3) (_x32 : ¬ p true 1 6) (_x25 : p true 0 4) (_x37 : p true 3 4) (_x27 : p true 0 6) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h1 : ¬ p false 2 3 := fun t => c5792 h t _x29 _x38 _x23
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c12 h h1 t)
  have h3 : ¬ p true 1 4 := fun t => c5801 h t _x3 _x32 _x25 _x37 _x27 _x29 _x23 _x38
  have h4 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h3)
  have h5 : ¬ p true 2 4 := fun t => c5811 h t _x3 _x32 _x25 _x37 _x27 _x29 _x23 _x38
  have h6 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h5)
  have h7 : p true 2 6 := Classical.byContradiction (fun t => c5836 h t h6 h4 _x3 h0 _x25 _x37 _x27 _x29 _x23 _x38)
  have h8 : ¬ p true 4 5 := fun t => c725 h _x27 _x25 t _x38 h2 h7
  have h9 : ¬ p true 5 6 := fun t => c667 h _x25 _x23 h7 t _x38 _x37
  have h10 : ¬ p true 1 2 := fun t => c259 h _x27 _x25 _x37 _x29 t h7
  have h11 : ¬ p true 2 5 := fun t => c719 h _x27 _x25 _x37 _x38 t h7
  have h12 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h8)
  have h13 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h9)
  have h14 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h10)
  have h15 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h11)
  have h16 : ¬ p true 4 6 := fun t => c5837 h t h11 h10 h8 h7 h3 _x25 _x37 _x29 _x23 _x38
  have h17 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h16)
  have h18 : ¬ p false 0 1 := fun t => c5838 h t h17 h15 h14 h13 h12 h6 h4 _x3 h0 h1
  have h19 : p true 0 1 := Classical.byContradiction (fun t => c1 h h18 t)
  have h20 : ¬ p true 1 5 := fun t => c291 h _x27 h19 t _x38 h2 h7
  have h21 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h20)
  have h22 : p false 0 6 := Classical.byContradiction (fun t => c5843 h t h17 h15 h14 h13 h12 h6 h4 _x3 h0 h1)
  have h23 : ¬ p false 3 4 := fun t => c682 h h22 _x3 t h6 h15 h13
  have h24 : ¬ p false 0 5 := fun t => c490 h h22 t h21 h14 h6 h17
  have h25 : ¬ p false 0 4 := fun t => c5827 h t h22 h15 h6 h0 _x25 _x37 _x29 _x23 _x38
  have h26 : ¬ p false 1 3 := fun t => c554 h h22 _x3 t h21 h12 h17
  have h27 : ¬ p false 0 2 := fun t => c446 h h22 t h6 h12 h21 h0
  have h28 : ¬ p false 3 5 := fun t => c574 h h22 _x3 t h12 h4 h0
  exact c986 h h18 h27 h25 h24 h26 h1 h23 h28
theorem c5845 (_x8 : ¬ p false 1 3) (_x7 : p false 1 2) (_x16 : ¬ p false 3 4) (_x2 : ¬ p false 0 2) (_x19 : p false 4 5) (_x4 : ¬ p false 0 4) (_x5 : ¬ p false 0 5) (_x1 : ¬ p false 0 1) (_x13 : p false 2 4) (_x11 : p false 1 6) (_x12 : ¬ p false 2 3) : False := by
  have h0 : p false 3 6 := Classical.byContradiction (fun t => c985 h _x1 _x2 _x4 _x5 _x8 _x12 _x16 t)
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c986 h _x1 _x2 _x4 _x5 _x8 _x12 _x16 t)
  exact c758 h _x11 _x7 _x13 _x19 h1 h0
theorem c5847 (_x8 : p false 1 3) (_x16 : ¬ p false 3 4) (_x2 : ¬ p false 0 2) (_x21 : p false 5 6) (_x4 : ¬ p false 0 4) (_x5 : ¬ p false 0 5) (_x1 : ¬ p false 0 1) (_x20 : p false 4 6) (_x14 : p false 2 5) (_x9 : p false 1 4) (_x13 : p false 2 4) (_x11 : p false 1 6) (_x12 : ¬ p false 2 3) : False := by
  have h0 : ¬ p false 3 6 := fun t => c824 h _x9 _x8 t _x21 _x14 _x13
  have h1 : ¬ p false 3 5 := fun t => c810 h _x11 _x8 t _x14 _x13 _x20
  exact c982 h _x1 _x2 _x4 _x5 _x12 _x16 h1 h0
theorem c5848 (_x16 : ¬ p false 3 4) (_x2 : ¬ p false 0 2) (_x12 : ¬ p false 2 3) (_x21 : p false 5 6) (_x4 : ¬ p false 0 4) (_x5 : ¬ p false 0 5) (_x1 : ¬ p false 0 1) (_x20 : p false 4 6) (_x14 : p false 2 5) (_x9 : p false 1 4) (_x13 : p false 2 4) (_x11 : p false 1 6) : False := by
  have h0 : ¬ p false 1 3 := fun t => c5847 h t _x16 _x2 _x21 _x4 _x5 _x1 _x20 _x14 _x9 _x13 _x11 _x12
  have h1 : p false 3 6 := Classical.byContradiction (fun t => c985 h _x1 _x2 _x4 _x5 h0 _x12 _x16 t)
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c986 h _x1 _x2 _x4 _x5 h0 _x12 _x16 t)
  exact c830 h _x11 _x9 _x13 _x14 h2 h1
theorem c5849 (_x17 : p false 3 5) (_x16 : p false 3 4) (_x26 : p true 0 5) (_x20 : p false 4 6) (_x14 : p false 2 5) (_x9 : p false 1 4) (_x11 : p false 1 6) (_x27 : p true 0 6) (_x29 : p true 1 3) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p false 1 2 := fun t => c766 h _x11 t _x14 _x17 _x16 _x20
  have h1 : ¬ p false 2 6 := fun t => c838 h _x11 _x9 _x16 _x17 _x14 t
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h h0 t)
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c15 h h1 t)
  exact c379 h _x27 _x26 _x38 _x29 h2 h3
theorem c5850 (_x19 : p false 4 5) (_x21 : p false 5 6) (_x6 : p false 0 6) (_x1 : ¬ p false 0 1) (_x20 : p false 4 6) (_x14 : p false 2 5) (_x9 : p false 1 4) (_x13 : p false 2 4) (_x11 : p false 1 6) (_x25 : p true 0 4) (_x37 : p true 3 4) (_x27 : p true 0 6) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p false 0 5 := fun t => c496 h _x6 t _x14 _x13 _x9 _x11
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c5 h h0 t)
  have h2 : ¬ p false 0 4 := fun t => c5827 h t _x6 _x14 _x13 _x11 _x25 _x37 _x29 _x23 _x38
  have h3 : ¬ p false 2 3 := fun t => c5792 h t _x29 _x38 _x23
  have h4 : ¬ p false 0 2 := fun t => c454 h _x6 t _x14 _x19 _x9 _x11
  have h5 : p false 3 4 := Classical.byContradiction (fun t => c5848 h t h4 h3 _x21 h2 h0 _x1 _x20 _x14 _x9 _x13 _x11)
  have h6 : ¬ p false 1 3 := fun t => c802 h _x11 t h5 _x13 _x14 _x21
  have h7 : ¬ p false 3 5 := fun t => c5849 h t h5 h1 _x20 _x14 _x9 _x11 _x27 _x29 _x38
  have h8 : p false 3 6 := Classical.byContradiction (fun t => c984 h _x1 h4 h2 h0 h6 h3 h7 t)
  have h9 : ¬ p false 1 2 := fun t => c770 h _x11 t _x14 _x19 h5 h8
  have h10 : ¬ p false 1 5 := fun t => c852 h _x11 t _x14 _x13 h5 h8
  have h11 : p true 1 2 := Classical.byContradiction (fun t => c7 h h9 t)
  have h12 : p true 1 5 := Classical.byContradiction (fun t => c10 h h10 t)
  exact c79 h _x25 _x23 h11 h12 _x38 _x37
theorem c5851 (_x21 : p false 5 6) (_x6 : p false 0 6) (_x1 : ¬ p false 0 1) (_x20 : p false 4 6) (_x14 : p false 2 5) (_x9 : p false 1 4) (_x13 : p false 2 4) (_x11 : p false 1 6) (_x25 : p true 0 4) (_x37 : p true 3 4) (_x27 : p true 0 6) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p false 0 5 := fun t => c496 h _x6 t _x14 _x13 _x9 _x11
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c5 h h0 t)
  have h2 : ¬ p false 0 4 := fun t => c5827 h t _x6 _x14 _x13 _x11 _x25 _x37 _x29 _x23 _x38
  have h3 : ¬ p false 2 3 := fun t => c5792 h t _x29 _x38 _x23
  have h4 : p true 2 3 := Classical.byContradiction (fun t => c12 h h3 t)
  have h5 : ¬ p false 4 5 := fun t => c5850 h t _x21 _x6 _x1 _x20 _x14 _x9 _x13 _x11 _x25 _x37 _x27 _x29 _x23 _x38
  have h6 : p true 4 5 := Classical.byContradiction (fun t => c19 h h5 t)
  have h7 : ¬ p true 1 2 := fun t => c73 h _x25 _x23 t _x29 _x38 h6
  have h8 : ¬ p true 1 5 := fun t => c85 h _x25 _x23 h4 _x29 t h6
  have h9 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h7)
  have h10 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h8)
  have h11 : ¬ p false 0 2 := fun t => c450 h _x6 t _x14 h10 _x9 _x20
  have h12 : p false 3 4 := Classical.byContradiction (fun t => c5848 h t h11 h3 _x21 h2 h0 _x1 _x20 _x14 _x9 _x13 _x11)
  have h13 : ¬ p false 1 3 := fun t => c802 h _x11 t h12 _x13 _x14 _x21
  have h14 : ¬ p false 3 5 := fun t => c5849 h t h12 h1 _x20 _x14 _x9 _x11 _x27 _x29 _x38
  have h15 : ¬ p false 3 6 := fun t => c774 h _x9 h9 _x14 _x21 t h12
  exact c984 h _x1 h11 h2 h0 h13 h3 h14 h15
theorem c5852 (_x16 : p false 3 4) (_x2 : ¬ p false 0 2) (_x7 : p false 1 2) (_x19 : p false 4 5) (_x15 : p false 2 6) (_x4 : ¬ p false 0 4) (_x5 : ¬ p false 0 5) (_x1 : ¬ p false 0 1) (_x20 : p false 4 6) (_x14 : p false 2 5) (_x9 : p false 1 4) (_x13 : p false 2 4) (_x11 : p false 1 6) (_x37 : p true 3 4) (_x27 : p true 0 6) (_x12 : ¬ p false 2 3) (_x29 : p true 1 3) (_x38 : p true 3 5) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : ¬ p false 1 3 := fun t => c5825 h t h1 _x16 _x14 _x15 _x13 _x11 _x37 _x27 _x29
  have h3 : ¬ p false 3 5 := fun t => c5849 h t _x16 h0 _x20 _x14 _x9 _x11 _x27 _x29 _x38
  have h4 : ¬ p false 3 6 := fun t => c770 h _x11 _x7 _x14 _x19 _x16 t
  exact c984 h _x1 _x2 _x4 _x5 h2 _x12 h3 h4
theorem c5853 (_x6 : p false 0 6) (_x1 : ¬ p false 0 1) (_x20 : p false 4 6) (_x14 : p false 2 5) (_x9 : p false 1 4) (_x13 : p false 2 4) (_x11 : p false 1 6) (_x25 : p true 0 4) (_x37 : p true 3 4) (_x27 : p true 0 6) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p false 2 3 := fun t => c5792 h t _x29 _x38 _x23
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c12 h h0 t)
  have h2 : ¬ p false 0 5 := fun t => c496 h _x6 t _x14 _x13 _x9 _x11
  have h3 : ¬ p false 0 4 := fun t => c5827 h t _x6 _x14 _x13 _x11 _x25 _x37 _x29 _x23 _x38
  have h4 : ¬ p false 5 6 := fun t => c5851 h t _x6 _x1 _x20 _x14 _x9 _x13 _x11 _x25 _x37 _x27 _x29 _x23 _x38
  have h5 : p true 5 6 := Classical.byContradiction (fun t => c21 h h4 t)
  have h6 : ¬ p true 1 5 := fun t => c595 h _x27 _x25 _x37 _x29 t h5
  have h7 : ¬ p true 2 6 := fun t => c667 h _x25 _x23 t h5 _x38 _x37
  have h8 : ¬ p true 4 5 := fun t => c623 h _x27 _x23 h1 _x37 t h5
  have h9 : ¬ p true 1 2 := fun t => c311 h _x27 _x23 t _x29 _x38 h5
  have h10 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h6)
  have h11 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h7)
  have h12 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h8)
  have h13 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h9)
  have h14 : ¬ p false 0 2 := fun t => c450 h _x6 t _x14 h10 _x9 _x20
  have h15 : ¬ p false 3 4 := fun t => c5852 h t h14 h13 h12 h11 h3 h2 _x1 _x20 _x14 _x9 _x13 _x11 _x37 _x27 h0 _x29 _x38
  have h16 : p false 1 3 := Classical.byContradiction (fun t => c5845 h t h13 h15 h14 h12 h3 h2 _x1 _x13 _x11 h0)
  have h17 : ¬ p false 3 6 := fun t => c822 h h10 h16 t _x20 _x13 _x14
  have h18 : ¬ p false 3 5 := fun t => c810 h _x11 h16 t _x14 _x13 _x20
  exact c982 h _x1 h14 h3 h2 h0 h15 h18 h17
theorem c5854 (_x17 : ¬ p false 3 5) (_x2 : ¬ p false 0 2) (_x16 : ¬ p false 3 4) (_x5 : ¬ p false 0 5) (_x6 : ¬ p false 0 6) (_x1 : ¬ p false 0 1) (_x20 : p false 4 6) (_x14 : p false 2 5) (_x9 : p false 1 4) (_x13 : p false 2 4) (_x25 : p true 0 4) (_x37 : p true 3 4) (_x27 : p true 0 6) (_x12 : ¬ p false 2 3) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 6 := Classical.byContradiction (fun t => c972 h _x1 _x2 _x5 _x6 _x12 _x16 _x17 t)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c976 h _x1 _x2 _x5 _x6 t _x12 _x16 _x17)
  have h2 : ¬ p false 5 6 := fun t => c824 h _x9 h1 h0 t _x14 _x13
  have h3 : ¬ p false 1 5 := fun t => c822 h t h1 h0 _x20 _x13 _x14
  have h4 : p true 5 6 := Classical.byContradiction (fun t => c21 h h2 t)
  have h5 : p true 1 5 := Classical.byContradiction (fun t => c10 h h3 t)
  exact c595 h _x27 _x25 _x37 _x29 h5 h4
theorem c5855 (_x2 : ¬ p false 0 2) (_x16 : ¬ p false 3 4) (_x5 : ¬ p false 0 5) (_x6 : ¬ p false 0 6) (_x1 : ¬ p false 0 1) (_x20 : p false 4 6) (_x14 : p false 2 5) (_x9 : p false 1 4) (_x13 : p false 2 4) (_x11 : p false 1 6) (_x25 : p true 0 4) (_x37 : p true 3 4) (_x27 : p true 0 6) (_x12 : ¬ p false 2 3) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 5 := Classical.byContradiction (fun t => c5854 h t _x2 _x16 _x5 _x6 _x1 _x20 _x14 _x9 _x13 _x25 _x37 _x27 _x12 _x29)
  have h1 : ¬ p false 3 6 := fun t => c830 h _x11 _x9 _x13 _x14 h0 t
  have h2 : ¬ p false 1 3 := fun t => c810 h _x11 t h0 _x14 _x13 _x20
  exact c975 h _x1 _x2 _x5 _x6 h2 _x12 _x16 h1
theorem c5856 (_x17 : p false 3 5) (_x16 : ¬ p false 3 4) (_x5 : ¬ p false 0 5) (_x1 : ¬ p false 0 1) (_x20 : p false 4 6) (_x14 : p false 2 5) (_x9 : p false 1 4) (_x13 : p false 2 4) (_x11 : p false 1 6) (_x25 : p true 0 4) (_x37 : p true 3 4) (_x27 : p true 0 6) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p false 2 3 := fun t => c5792 h t _x29 _x38 _x23
  have h1 : ¬ p false 0 6 := fun t => c5853 h t _x1 _x20 _x14 _x9 _x13 _x11 _x25 _x37 _x27 _x29 _x23 _x38
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c5855 h t _x16 _x5 h1 _x1 _x20 _x14 _x9 _x13 _x11 _x25 _x37 _x27 h0 _x29)
  have h3 : ¬ p false 3 6 := fun t => c830 h _x11 _x9 _x13 _x14 _x17 t
  have h4 : ¬ p false 1 3 := fun t => c810 h _x11 t _x17 _x14 _x13 _x20
  have h5 : p false 0 4 := Classical.byContradiction (fun t => c5839 h t _x16 _x5 h3 h1 _x1 _x20 _x14 _x13 _x11 h0)
  have h6 : ¬ p false 2 6 := fun t => c5829 h h4 h1 _x1 _x16 _x5 _x14 h3 t _x9 _x11 _x25 _x37 _x27 h0 _x29
  have h7 : ¬ p false 5 6 := fun t => c456 h h5 h2 _x14 t _x11 _x9
  have h8 : p true 2 6 := Classical.byContradiction (fun t => c15 h h6 t)
  have h9 : p true 5 6 := Classical.byContradiction (fun t => c21 h h7 t)
  exact c667 h _x25 _x23 h8 h9 _x38 _x37
theorem c5857 (_x4 : p false 0 4) (_x2 : p false 0 2) (_x20 : p false 4 6) (_x14 : p false 2 5) (_x9 : p false 1 4) (_x11 : p false 1 6) (_x25 : p true 0 4) (_x37 : p true 3 4) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 5 6 := fun t => c456 h _x4 _x2 _x14 t _x11 _x9
  have h1 : ¬ p false 1 5 := fun t => c452 h _x4 _x2 _x14 t _x11 _x20
  have h2 : p true 5 6 := Classical.byContradiction (fun t => c21 h h0 t)
  have h3 : p true 1 5 := Classical.byContradiction (fun t => c10 h h1 t)
  exact c595 h _x27 _x25 _x37 _x29 h3 h2
theorem c5858 (_x16 : ¬ p false 3 4) (_x5 : ¬ p false 0 5) (_x1 : ¬ p false 0 1) (_x20 : p false 4 6) (_x14 : p false 2 5) (_x9 : p false 1 4) (_x13 : p false 2 4) (_x11 : p false 1 6) (_x25 : p true 0 4) (_x37 : p true 3 4) (_x27 : p true 0 6) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p false 0 6 := fun t => c5853 h t _x1 _x20 _x14 _x9 _x13 _x11 _x25 _x37 _x27 _x29 _x23 _x38
  have h1 : ¬ p false 2 3 := fun t => c5792 h t _x29 _x38 _x23
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c5855 h t _x16 _x5 h0 _x1 _x20 _x14 _x9 _x13 _x11 _x25 _x37 _x27 h1 _x29)
  have h3 : ¬ p false 3 5 := fun t => c5856 h t _x16 _x5 _x1 _x20 _x14 _x9 _x13 _x11 _x25 _x37 _x27 _x29 _x23 _x38
  have h4 : ¬ p false 0 4 := fun t => c5857 h t h2 _x20 _x14 _x9 _x11 _x25 _x37 _x27 _x29
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c971 h _x1 h4 _x5 h0 t h1 _x16 h3)
  have h6 : p false 3 6 := Classical.byContradiction (fun t => c5839 h h4 _x16 _x5 t h0 _x1 _x20 _x14 _x13 _x11 h1)
  have h7 : ¬ p false 5 6 := fun t => c824 h _x9 h5 h6 t _x14 _x13
  have h8 : ¬ p false 1 5 := fun t => c822 h t h5 h6 _x20 _x13 _x14
  have h9 : p true 5 6 := Classical.byContradiction (fun t => c21 h h7 t)
  have h10 : p true 1 5 := Classical.byContradiction (fun t => c10 h h8 t)
  exact c595 h _x27 _x25 _x37 _x29 h10 h9
theorem c5859 (_x8 : p false 1 3) (_x16 : p false 3 4) (_x22 : p true 0 1) (_x14 : p false 2 5) (_x13 : p false 2 4) (_x11 : p false 1 6) (_x25 : p true 0 4) (_x37 : p true 3 4) (_x27 : p true 0 6) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p false 5 6 := fun t => c802 h _x11 _x8 _x16 _x13 _x14 t
  have h1 : ¬ p false 2 6 := fun t => c5825 h _x8 _x22 _x16 _x14 t _x13 _x11 _x37 _x27 _x29
  have h2 : p true 5 6 := Classical.byContradiction (fun t => c21 h h0 t)
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c15 h h1 t)
  exact c667 h _x25 _x23 h3 h2 _x38 _x37
theorem c5860 (_x18 : p false 3 6) (_x16 : p false 3 4) (_x14 : p false 2 5) (_x9 : p false 1 4) (_x13 : p false 2 4) (_x11 : p false 1 6) (_x25 : p true 0 4) (_x37 : p true 3 4) (_x27 : p true 0 6) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p false 2 3 := fun t => c5792 h t _x29 _x38 _x23
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c12 h h0 t)
  have h2 : ¬ p false 1 5 := fun t => c852 h _x11 t _x14 _x13 _x16 _x18
  have h3 : p true 1 5 := Classical.byContradiction (fun t => c10 h h2 t)
  have h4 : ¬ p true 1 2 := fun t => c79 h _x25 _x23 t h3 _x38 _x37
  have h5 : ¬ p true 5 6 := fun t => c323 h _x27 _x23 h1 _x29 h3 t
  have h6 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h4)
  have h7 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h5)
  exact c774 h _x9 h6 _x14 h7 _x18 _x16
theorem c5861 (_x5 : ¬ p false 0 5) (_x1 : ¬ p false 0 1) (_x20 : p false 4 6) (_x14 : p false 2 5) (_x9 : p false 1 4) (_x13 : p false 2 4) (_x11 : p false 1 6) (_x25 : p true 0 4) (_x37 : p true 3 4) (_x27 : p true 0 6) (_x29 : p true 1 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p false 0 6 := fun t => c5853 h t _x1 _x20 _x14 _x9 _x13 _x11 _x25 _x37 _x27 _x29 _x23 _x38
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : ¬ p false 2 3 := fun t => c5792 h t _x29 _x38 _x23
  have h3 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h4 : p false 3 4 := Classical.byContradiction (fun t => c5858 h t _x5 _x1 _x20 _x14 _x9 _x13 _x11 _x25 _x37 _x27 _x29 _x23 _x38)
  have h5 : ¬ p false 3 5 := fun t => c5849 h t h4 h3 _x20 _x14 _x9 _x11 _x27 _x29 _x38
  have h6 : ¬ p false 1 3 := fun t => c5859 h t h4 h1 _x14 _x13 _x11 _x25 _x37 _x27 _x29 _x23 _x38
  have h7 : ¬ p false 3 6 := fun t => c5860 h t h4 _x14 _x9 _x13 _x11 _x25 _x37 _x27 _x29 _x23 _x38
  have h8 : p false 0 2 := Classical.byContradiction (fun t => c974 h _x1 t _x5 h0 h6 h2 h5 h7)
  have h9 : p false 0 4 := Classical.byContradiction (fun t => c969 h _x1 t _x5 h0 h6 h2 h5 h7)
  exact c5857 h h9 h8 _x20 _x14 _x9 _x11 _x25 _x37 _x27 _x29
theorem c5863 (_x2 : p false 0 2) (_x25 : p true 0 4) (_x37 : p true 3 4) (_x20 : p false 4 6) (_x27 : p true 0 6) (_x5 : p false 0 5) (_x9 : p false 1 4) (_x13 : p false 2 4) (_x11 : p false 1 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 5 6 := fun t => c444 h _x5 _x2 _x13 _x9 _x11 t
  have h1 : ¬ p false 1 5 := fun t => c448 h _x5 _x2 _x13 _x20 _x11 t
  have h2 : p true 5 6 := Classical.byContradiction (fun t => c21 h h0 t)
  have h3 : p true 1 5 := Classical.byContradiction (fun t => c10 h h1 t)
  exact c595 h _x27 _x25 _x37 _x29 h3 h2
theorem c5868 (_x5 : p false 0 5) (_x14 : p false 2 5) (_x23 : p true 0 2) (_x38 : p true 3 5) (_x22 : p true 0 1) (_x27 : p true 0 6) (_x25 : ¬ p true 0 4) (_x37 : p true 3 4) (_x9 : p false 1 4) (_x11 : p false 1 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 2 3 := fun t => c5792 h t _x29 _x38 _x23
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c12 h h0 t)
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h3 : ¬ p false 2 6 := fun t => c472 h _x5 h2 _x9 _x11 t _x14
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c15 h h3 t)
  have h5 : ¬ p true 2 4 := fun t => c159 h _x27 _x22 _x29 _x37 t h4
  have h6 : ¬ p true 2 5 := fun t => c279 h _x27 _x22 _x29 _x38 t h4
  have h7 : ¬ p true 5 6 := fun t => c281 h _x23 _x22 _x29 _x38 t h4
  have h8 : ¬ p true 4 6 := fun t => c161 h _x23 _x22 _x29 _x37 t h4
  have h9 : ¬ p true 1 4 := fun t => c171 h _x27 _x22 t _x37 h1 h4
  have h10 : ¬ p true 1 5 := fun t => c291 h _x27 _x22 t _x38 h1 h4
  have h11 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h5)
  have h12 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h7)
  have h13 : p true 0 5 := Classical.byContradiction (fun t => c1805 h _x25 h9 h5 h8 t h10 h6 h7)
  have h14 : ¬ p false 1 2 := fun t => c476 h _x5 h2 h11 t _x11 h12
  have h15 : ¬ p true 1 2 := fun t => c379 h _x27 h13 _x38 _x29 t h4
  exact c7 h h14 h15
theorem c5872 (_x8 : ¬ p false 1 3) (_x7 : p false 1 2) (_x10 : p false 1 5) (_x5 : ¬ p false 0 5) (_x19 : p false 4 5) (_x15 : p false 2 6) (_x12 : ¬ p false 2 3) (_x2 : ¬ p false 0 2) (_x17 : ¬ p false 3 5) (_x1 : ¬ p false 0 1) (_x6 : ¬ p false 0 6) : False := by
  have h0 : p false 3 6 := Classical.byContradiction (fun t => c974 h _x1 _x2 _x5 _x6 _x8 _x12 _x17 t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c976 h _x1 _x2 _x5 _x6 _x8 _x12 t _x17)
  exact c778 h _x10 _x7 _x15 h0 h1 _x19
theorem c5873 (_x5 : ¬ p false 0 5) (_x35 : p true 2 5) (_x2 : ¬ p false 0 2) (_x17 : ¬ p false 3 5) (_x1 : ¬ p false 0 1) (_x6 : ¬ p false 0 6) (_x25 : ¬ p true 0 4) (_x37 : p true 3 4) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : ¬ p true 4 5 := fun t => c41 h h0 h1 _x29 _x37 t _x35
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h2)
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h6 : ¬ p false 2 3 := fun t => c5792 h t _x29 h5 h0
  have h7 : p true 2 3 := Classical.byContradiction (fun t => c12 h h6 t)
  have h8 : ¬ p true 5 6 := fun t => c275 h h4 h1 _x29 h7 _x35 t
  have h9 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h8)
  have h10 : ¬ p true 2 6 := fun t => c279 h h4 h1 _x29 h5 _x35 t
  have h11 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h10)
  have h12 : ¬ p true 1 4 := fun t => c53 h h0 h1 t _x37 h5 _x35
  have h13 : ¬ p true 1 6 := fun t => c335 h h4 h0 _x35 h5 _x29 t
  have h14 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h15 : ¬ p true 2 4 := fun t => c39 h h14 h1 _x29 _x37 t _x35
  have h16 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h15)
  have h17 : p true 3 6 := Classical.byContradiction (fun t => c1852 h _x25 h12 h15 h2 h13 h10 t h8)
  have h18 : ¬ p true 1 5 := fun t => c331 h h4 h0 _x35 t _x29 h17
  have h19 : ¬ p true 1 2 := fun t => c267 h h4 h1 t _x35 h5 h17
  have h20 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h18)
  have h21 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h19)
  have h22 : p false 1 3 := Classical.byContradiction (fun t => c5872 h t h21 h20 _x5 h3 h11 h6 _x2 _x17 _x1 _x6)
  have h23 : ¬ p false 3 4 := fun t => c804 h h20 h22 t h16 h11 h9
  have h24 : ¬ p false 3 6 := fun t => c760 h h22 h21 h16 h3 h9 t
  exact c972 h _x1 _x2 _x5 _x6 h6 h23 _x17 h24
theorem c5874 (_x14 : ¬ p false 2 5) (_x2 : ¬ p false 0 2) (_x17 : ¬ p false 3 5) (_x1 : ¬ p false 0 1) (_x6 : ¬ p false 0 6) (_x25 : ¬ p true 0 4) (_x37 : p true 3 4) (_x11 : p false 1 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h2 : ¬ p false 2 3 := fun t => c5792 h t _x29 h0 h1
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c12 h h2 t)
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h5 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h6 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h7 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h8 : ¬ p true 1 6 := fun t => c335 h h5 h1 h7 h0 _x29 t
  have h9 : ¬ p true 1 4 := fun t => c53 h h1 h4 t _x37 h0 h7
  have h10 : ¬ p true 2 6 := fun t => c279 h h5 h4 _x29 h0 h7 t
  have h11 : ¬ p true 5 6 := fun t => c275 h h5 h4 _x29 h3 h7 t
  have h12 : ¬ p true 4 5 := fun t => c41 h h1 h4 _x29 _x37 t h7
  have h13 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h9)
  have h14 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h10)
  have h15 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h11)
  have h16 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h12)
  have h17 : p false 0 5 := Classical.byContradiction (fun t => c5873 h t h7 _x2 _x17 _x1 _x6 _x25 _x37 _x29)
  have h18 : ¬ p false 1 2 := fun t => c468 h h17 h6 h13 t h14 h15
  have h19 : p true 1 2 := Classical.byContradiction (fun t => c7 h h18 t)
  have h20 : ¬ p true 3 6 := fun t => c267 h h5 h4 h19 h7 h0 t
  have h21 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h20)
  have h22 : p true 2 4 := Classical.byContradiction (fun t => c1852 h _x25 h9 t h12 h8 h10 h20 h11)
  have h23 : ¬ p false 0 3 := fun t => c578 h h17 t h21 _x11 h13 h16
  have h24 : ¬ p false 1 3 := fun t => c588 h h17 h6 h13 t h21 h15
  have h25 : ¬ p true 1 5 := fun t => c65 h h1 h4 t h0 _x37 h22
  have h26 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h25)
  have h27 : ¬ p false 2 4 := fun t => c480 h h17 h6 t h14 _x11 h26
  have h28 : ¬ p false 3 4 := fun t => c600 h h17 h6 t h21 _x11 h26
  exact c1436 h _x2 h18 h27 _x14 h23 h24 h28 _x17
theorem c5875 (_x34 : p true 2 4) (_x14 : p false 2 5) (_x40 : ¬ p true 4 5) (_x28 : p true 1 2) (_x31 : ¬ p true 1 5) (_x36 : ¬ p true 2 6) (_x4 : p false 0 4) (_x37 : p true 3 4) (_x5 : p false 0 5) (_x23 : p true 0 2) (_x38 : p true 3 5) (_x22 : p true 0 1) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 4 6 := fun t => c191 h _x27 _x23 _x28 _x29 _x37 t
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h2 : ¬ p true 1 6 := fun t => c215 h _x27 _x23 _x34 _x37 _x29 t
  have h3 : ¬ p true 3 6 := fun t => c147 h _x27 _x22 _x28 _x34 _x37 t
  have h4 : ¬ p true 0 5 := fun t => c27 h t _x22 _x28 _x34 _x37 _x38
  have h5 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h2)
  have h6 : p true 2 5 := Classical.byContradiction (fun t => c1902 h h4 _x31 t _x40 h2 _x36 h3 h0)
  have h7 : ¬ p false 1 4 := fun t => c472 h _x5 _x4 t h5 h1 _x14
  have h8 : ¬ p true 1 4 := fun t => c53 h _x23 _x22 t _x37 _x38 h6
  exact c9 h h7 h8
theorem c5876 (_x34 : ¬ p true 2 4) (_x25 : ¬ p true 0 4) (_x28 : p true 1 2) (_x31 : ¬ p true 1 5) (_x15 : p false 2 6) (_x4 : p false 0 4) (_x37 : p true 3 4) (_x5 : p false 0 5) (_x23 : p true 0 2) (_x38 : p true 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 4 6 := fun t => c191 h _x27 _x23 _x28 _x29 _x37 t
  have h1 : ¬ p true 5 6 := fun t => c311 h _x27 _x23 _x28 _x29 _x38 t
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h3 : ¬ p false 2 3 := fun t => c5792 h t _x29 _x38 _x23
  have h4 : p true 2 3 := Classical.byContradiction (fun t => c12 h h3 t)
  have h5 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h6 : ¬ p false 1 6 := fun t => c480 h _x5 _x4 h5 _x15 t h2
  have h7 : p true 1 6 := Classical.byContradiction (fun t => c11 h h6 t)
  have h8 : ¬ p true 1 4 := fun t => c207 h _x27 _x23 h4 _x37 t h7
  have h9 : ¬ p true 2 5 := fun t => c335 h _x27 _x23 t _x38 _x29 h7
  have h10 : ¬ p true 0 5 := fun t => c381 h _x27 t _x38 h4 _x28 h7
  exact c1805 h _x25 h8 _x34 h0 h10 _x31 h9 h1
theorem c5877 (_x25 : ¬ p true 0 4) (_x40 : ¬ p true 4 5) (_x28 : p true 1 2) (_x31 : ¬ p true 1 5) (_x36 : ¬ p true 2 6) (_x4 : p false 0 4) (_x37 : p true 3 4) (_x5 : p false 0 5) (_x2 : ¬ p false 0 2) (_x17 : ¬ p false 3 5) (_x1 : ¬ p false 0 1) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c5876 h t _x25 _x28 _x31 h0 _x4 _x37 _x5 h1 h2 h4 _x29)
  have h6 : ¬ p true 1 6 := fun t => c215 h h4 h1 h5 _x37 _x29 t
  have h7 : ¬ p false 2 5 := fun t => c5875 h h5 t _x40 _x28 _x31 _x36 _x4 _x37 _x5 h1 h2 h3 h4 _x29
  have h8 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h6)
  exact c5874 h h7 _x2 _x17 _x1 _x6 _x25 _x37 h8 _x29
theorem c5878 (_x40 : ¬ p true 4 5) (_x28 : p true 1 2) (_x31 : ¬ p true 1 5) (_x36 : ¬ p true 2 6) (_x4 : p false 0 4) (_x37 : p true 3 4) (_x5 : p false 0 5) (_x2 : ¬ p false 0 2) (_x17 : ¬ p false 3 5) (_x1 : ¬ p false 0 1) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h4 : ¬ p false 2 3 := fun t => c5792 h t _x29 h2 h3
  have h5 : p true 2 3 := Classical.byContradiction (fun t => c12 h h4 t)
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h7 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h8 : p true 0 4 := Classical.byContradiction (fun t => c5877 h t _x40 _x28 _x31 _x36 _x4 _x37 _x5 _x2 _x17 _x1 _x6 _x29)
  have h9 : ¬ p true 1 6 := fun t => c261 h h7 h8 _x37 h5 _x28 t
  have h10 : ¬ p true 2 5 := fun t => c31 h h8 h6 _x28 t h2 _x37
  have h11 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h9)
  have h12 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h10)
  have h13 : ¬ p false 2 4 := fun t => c480 h _x5 _x4 t h1 h11 h0
  have h14 : ¬ p true 2 4 := fun t => c5875 h t h12 _x40 _x28 _x31 _x36 _x4 _x37 _x5 h3 h2 h6 h7 _x29
  exact c13 h h13 h14
theorem c5879 (_x28 : p true 1 2) (_x31 : ¬ p true 1 5) (_x36 : ¬ p true 2 6) (_x4 : p false 0 4) (_x37 : p true 3 4) (_x5 : p false 0 5) (_x2 : ¬ p false 0 2) (_x17 : ¬ p false 3 5) (_x1 : ¬ p false 0 1) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h5 : p true 4 5 := Classical.byContradiction (fun t => c5878 h t _x28 _x31 _x36 _x4 _x37 _x5 _x2 _x17 _x1 _x6 _x29)
  have h6 : ¬ p true 2 4 := fun t => c45 h h1 h3 _x29 h2 h5 t
  have h7 : ¬ p true 0 4 := fun t => c73 h t h1 _x28 _x29 h2 h5
  exact c5876 h h6 h7 _x28 _x31 h0 _x4 _x37 _x5 h1 h2 h4 _x29
theorem c5880 (_x31 : ¬ p true 1 5) (_x36 : ¬ p true 2 6) (_x18 : p false 3 6) (_x4 : p false 0 4) (_x16 : ¬ p false 3 4) (_x5 : p false 0 5) (_x2 : ¬ p false 0 2) (_x17 : ¬ p false 3 5) (_x1 : ¬ p false 0 1) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h4 : ¬ p false 2 3 := fun t => c5792 h t _x29 h2 h3
  have h5 : p true 2 3 := Classical.byContradiction (fun t => c12 h h4 t)
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h7 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h8 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h9 : ¬ p true 1 2 := fun t => c5879 h t _x31 _x36 _x4 h1 _x5 _x2 _x17 _x1 _x6 _x29
  have h10 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h9)
  have h11 : ¬ p false 0 3 := fun t => c368 h _x5 t _x18 h0 h10 h8
  have h12 : ¬ p false 4 6 := fun t => c488 h _x5 _x4 t h0 h10 h8
  have h13 : p true 4 6 := Classical.byContradiction (fun t => c20 h h12 t)
  have h14 : ¬ p true 1 6 := fun t => c189 h h3 h6 t h13 h1 h5
  have h15 : ¬ p true 1 4 := fun t => c203 h h7 h3 h5 _x29 t h13
  have h16 : ¬ p true 2 5 := fun t => c647 h h7 h3 t h2 h1 h13
  have h17 : ¬ p true 2 4 := fun t => c155 h h7 h6 _x29 h5 t h13
  have h18 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h14)
  have h19 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h15)
  have h20 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h16)
  have h21 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h17)
  exact c2090 h h18 h11 h21 h4 _x16 _x17 _x5 h19 h10 _x4 h20
theorem c5881 (_x36 : ¬ p true 2 6) (_x18 : p false 3 6) (_x4 : p false 0 4) (_x16 : ¬ p false 3 4) (_x5 : p false 0 5) (_x2 : ¬ p false 0 2) (_x17 : ¬ p false 3 5) (_x1 : ¬ p false 0 1) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h3 : ¬ p false 2 3 := fun t => c5792 h t _x29 h1 h2
  have h4 : p true 2 3 := Classical.byContradiction (fun t => c12 h h3 t)
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h6 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h7 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h8 : p true 1 5 := Classical.byContradiction (fun t => c5880 h t _x36 _x18 _x4 _x16 _x5 _x2 _x17 _x1 _x6 _x29)
  have h9 : ¬ p true 2 4 := fun t => c65 h h2 h5 h8 h1 h0 t
  have h10 : ¬ p true 4 5 := fun t => c69 h h2 h5 h8 t h0 h4
  have h11 : ¬ p true 1 6 := fun t => c327 h h6 h2 h4 h1 h8 t
  have h12 : ¬ p true 5 6 := fun t => c323 h h6 h2 h4 _x29 h8 t
  have h13 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h9)
  have h14 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h10)
  have h15 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h11)
  have h16 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h12)
  have h17 : ¬ p false 0 3 := fun t => c698 h _x5 t _x18 h7 h13 h14
  have h18 : ¬ p false 1 5 := fun t => c480 h _x5 _x4 h13 h7 h15 t
  have h19 : ¬ p false 1 2 := fun t => c476 h _x5 _x4 h13 t h15 h16
  have h20 : p true 1 2 := Classical.byContradiction (fun t => c7 h h19 t)
  have h21 : p false 1 4 := Classical.byContradiction (fun t => c1236 h _x1 h19 t h18 h17 h3 _x16 _x17)
  have h22 : ¬ p true 0 4 := fun t => c79 h t h2 h20 h8 h1 h0
  have h23 : ¬ p false 2 5 := fun t => c5868 h _x5 t h2 h1 h5 h6 h22 h0 h21 h15 _x29
  exact c5874 h h23 _x2 _x17 _x1 _x6 h22 h0 h15 _x29
theorem c5883 (_x28 : p true 1 2) (_x31 : ¬ p true 1 5) (_x30 : ¬ p true 1 4) (_x41 : ¬ p true 4 6) (_x42 : ¬ p true 5 6) (_x35 : ¬ p true 2 5) (_x34 : ¬ p true 2 4) (_x36 : p true 2 6) (_x37 : p true 3 4) (_x38 : p true 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 4 := fun t => c259 h _x27 t _x37 _x29 _x28 _x36
  have h1 : ¬ p true 0 5 := fun t => c379 h _x27 t _x38 _x29 _x28 _x36
  exact c1805 h h0 _x30 _x34 _x41 h1 _x31 _x35 _x42
theorem c5884 (_x36 : p true 2 6) (_x4 : p false 0 4) (_x37 : p true 3 4) (_x5 : p false 0 5) (_x23 : p true 0 2) (_x38 : p true 3 5) (_x22 : p true 0 1) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 2 3 := fun t => c5792 h t _x29 _x38 _x23
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c12 h h0 t)
  have h2 : ¬ p true 2 4 := fun t => c159 h _x27 _x22 _x29 _x37 t _x36
  have h3 : ¬ p true 2 5 := fun t => c279 h _x27 _x22 _x29 _x38 t _x36
  have h4 : ¬ p true 5 6 := fun t => c281 h _x23 _x22 _x29 _x38 t _x36
  have h5 : ¬ p true 4 6 := fun t => c161 h _x23 _x22 _x29 _x37 t _x36
  have h6 : ¬ p true 1 4 := fun t => c171 h _x27 _x22 t _x37 h1 _x36
  have h7 : ¬ p true 1 5 := fun t => c291 h _x27 _x22 t _x38 h1 _x36
  have h8 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h2)
  have h9 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h4)
  have h10 : ¬ p true 1 2 := fun t => c5883 h t h7 h6 h5 h4 h3 h2 _x36 _x37 _x38 _x27 _x29
  have h11 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h10)
  have h12 : ¬ p false 1 6 := fun t => c476 h _x5 _x4 h8 h11 t h9
  have h13 : p true 1 6 := Classical.byContradiction (fun t => c11 h h12 t)
  have h14 : ¬ p true 0 4 := fun t => c219 h t _x23 _x36 h13 _x29 _x37
  have h15 : ¬ p true 0 5 := fun t => c299 h t _x22 h13 _x36 h1 _x38
  exact c1805 h h14 h6 h2 h5 h15 h7 h3 h4
theorem c5885 (_x9 : p false 1 4) (_x14 : p false 2 5) (_x21 : p false 5 6) (_x4 : p false 0 4) (_x13 : p false 2 4) (_x7 : p false 1 2) (_x10 : p false 1 5) (_x15 : p false 2 6) (_x16 : ¬ p false 3 4) (_x12 : ¬ p false 2 3) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) : False := by
  have h0 : ¬ p false 0 1 := fun t => c414 h _x4 t _x10 _x21 _x15 _x13
  have h1 : ¬ p false 0 5 := fun t => c468 h t _x4 _x9 _x7 _x15 _x21
  have h2 : ¬ p false 0 2 := fun t => c464 h _x4 t _x15 _x21 _x10 _x9
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c972 h h0 h2 h1 _x6 _x12 _x16 _x17 t)
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c976 h h0 h2 h1 _x6 t _x12 _x16 _x17)
  exact c824 h _x9 h4 h3 _x21 _x14 _x13
theorem c5886 (_x14 : p false 2 5) (_x21 : p false 5 6) (_x4 : p false 0 4) (_x13 : p false 2 4) (_x22 : p true 0 1) (_x7 : p false 1 2) (_x10 : p false 1 5) (_x15 : p false 2 6) (_x16 : ¬ p false 3 4) (_x23 : p true 0 2) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 0 1 := fun t => c414 h _x4 t _x10 _x21 _x15 _x13
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : ¬ p false 2 3 := fun t => c5792 h t _x29 h1 _x23
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c12 h h2 t)
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h5 : ¬ p false 1 4 := fun t => c5885 h t _x14 _x21 _x4 _x13 _x7 _x10 _x15 _x16 h2 _x17 _x6
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c9 h h5 t)
  have h7 : ¬ p true 4 6 := fun t => c203 h h4 _x23 h3 _x29 h6 t
  have h8 : ¬ p true 4 5 := fun t => c57 h _x23 _x22 h6 t h1 h3
  have h9 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h7)
  have h10 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h8)
  have h11 : ¬ p false 0 5 := fun t => c488 h t _x4 h9 _x15 _x7 _x10
  have h12 : ¬ p false 0 2 := fun t => c436 h _x4 t _x7 _x10 _x21 h9
  have h13 : p false 3 6 := Classical.byContradiction (fun t => c972 h h0 h12 h11 _x6 h2 _x16 _x17 t)
  have h14 : p false 1 3 := Classical.byContradiction (fun t => c976 h h0 h12 h11 _x6 t h2 _x16 _x17)
  exact c772 h h14 _x7 _x14 h10 h9 h13
theorem c5887 (_x21 : p false 5 6) (_x25 : ¬ p true 0 4) (_x13 : p false 2 4) (_x22 : p true 0 1) (_x7 : p false 1 2) (_x10 : p false 1 5) (_x15 : p false 2 6) (_x16 : ¬ p false 3 4) (_x23 : p true 0 2) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h4 : ¬ p false 0 1 := fun t => c414 h h0 t _x10 _x21 _x15 _x13
  have h5 : ¬ p false 2 5 := fun t => c5886 h t _x21 h0 _x13 _x22 _x7 _x10 _x15 _x16 _x23 _x17 _x6 _x29
  have h6 : p true 2 5 := Classical.byContradiction (fun t => c14 h h5 t)
  have h7 : ¬ p true 1 6 := fun t => c335 h h3 _x23 h6 h2 _x29 t
  have h8 : ¬ p true 4 5 := fun t => c41 h _x23 _x22 _x29 h1 t h6
  have h9 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h7)
  have h10 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h8)
  have h11 : p false 0 2 := Classical.byContradiction (fun t => c5874 h h5 t _x17 h4 _x6 _x25 h1 h9 _x29)
  exact c440 h h0 h11 _x7 h9 _x21 h10
theorem c5888 (_x25 : ¬ p true 0 4) (_x13 : p false 2 4) (_x22 : p true 0 1) (_x7 : p false 1 2) (_x10 : p false 1 5) (_x15 : p false 2 6) (_x16 : ¬ p false 3 4) (_x23 : p true 0 2) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : ¬ p false 2 3 := fun t => c5792 h t _x29 h1 _x23
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c12 h h2 t)
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h5 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h6 : ¬ p false 5 6 := fun t => c5887 h t _x25 _x13 _x22 _x7 _x10 _x15 _x16 _x23 _x17 _x6 _x29
  have h7 : p true 5 6 := Classical.byContradiction (fun t => c21 h h6 t)
  have h8 : ¬ p true 1 4 := fun t => c515 h h4 _x22 t h0 h1 h7
  have h9 : ¬ p true 1 6 := fun t => c309 h _x23 _x22 t h7 h1 h3
  have h10 : ¬ p true 2 5 := fun t => c275 h h4 _x22 _x29 h3 t h7
  have h11 : ¬ p true 4 5 := fun t => c623 h h4 _x23 h3 h0 t h7
  have h12 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h8)
  have h13 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h9)
  have h14 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h10)
  have h15 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h11)
  have h16 : ¬ p false 0 5 := fun t => c480 h t h5 _x13 _x15 h13 _x10
  have h17 : ¬ p false 0 1 := fun t => c5834 h h5 t h14 _x15 _x13 h13 h0 h4 h3 _x23
  have h18 : ¬ p false 0 2 := fun t => c460 h h5 t _x15 h13 _x10 h15
  have h19 : p false 3 6 := Classical.byContradiction (fun t => c972 h h17 h18 h16 _x6 h2 _x16 _x17 t)
  have h20 : p false 1 3 := Classical.byContradiction (fun t => c976 h h17 h18 h16 _x6 t h2 _x16 _x17)
  exact c820 h h12 h20 h19 _x15 h14 h15
theorem c5889 (_x1 : ¬ p false 0 1) (_x42 : p true 5 6) (_x25 : p true 0 4) (_x13 : p false 2 4) (_x10 : p false 1 5) (_x15 : p false 2 6) (_x16 : ¬ p false 3 4) (_x23 : p true 0 2) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : ¬ p false 2 3 := fun t => c5792 h t _x29 h0 _x23
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c12 h h1 t)
  have h3 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h5 : ¬ p true 4 5 := fun t => c623 h h4 _x23 h2 h3 t _x42
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h5)
  have h7 : ¬ p true 2 5 := fun t => c715 h h4 _x25 h3 h2 t _x42
  have h8 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h7)
  have h9 : ¬ p true 4 6 := fun t => c629 h _x25 _x23 h2 h0 _x42 t
  have h10 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h9)
  have h11 : ¬ p true 1 4 := fun t => c587 h h4 _x25 t _x29 h0 _x42
  have h12 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h11)
  have h13 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h14 : ¬ p true 1 6 := fun t => c547 h _x25 h13 t _x42 h0 h3
  have h15 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h14)
  have h16 : p false 0 5 := Classical.byContradiction (fun t => c5861 h t _x1 h10 h8 h12 _x13 h15 _x25 h3 h4 _x29 _x23 h0)
  have h17 : ¬ p false 0 2 := fun t => c462 h h16 t _x15 h10 h12 _x10
  have h18 : ¬ p false 0 4 := fun t => c480 h h16 t _x13 _x15 h15 _x10
  have h19 : p false 3 6 := Classical.byContradiction (fun t => c977 h _x1 h17 h18 _x6 h1 _x16 _x17 t)
  have h20 : p false 1 3 := Classical.byContradiction (fun t => c981 h _x1 h17 h18 _x6 t h1 _x16 _x17)
  exact c820 h h12 h20 h19 _x15 h8 h6
theorem c5890 (_x42 : p true 5 6) (_x25 : p true 0 4) (_x13 : p false 2 4) (_x7 : p false 1 2) (_x10 : p false 1 5) (_x15 : p false 2 6) (_x16 : ¬ p false 3 4) (_x23 : p true 0 2) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : ¬ p false 2 3 := fun t => c5792 h t _x29 h1 _x23
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c12 h h2 t)
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h5 : ¬ p true 1 4 := fun t => c587 h h4 _x25 t _x29 h1 _x42
  have h6 : ¬ p true 4 6 := fun t => c629 h _x25 _x23 h3 h1 _x42 t
  have h7 : ¬ p true 2 5 := fun t => c715 h h4 _x25 h0 h3 t _x42
  have h8 : ¬ p true 4 5 := fun t => c623 h h4 _x23 h3 h0 t _x42
  have h9 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h5)
  have h10 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h6)
  have h11 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h7)
  have h12 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h8)
  have h13 : p false 0 1 := Classical.byContradiction (fun t => c5889 h t _x42 _x25 _x13 _x10 _x15 _x16 _x23 _x17 _x6 _x29)
  have h14 : ¬ p false 0 4 := fun t => c408 h t h13 _x10 h11 _x15 h10
  have h15 : ¬ p false 0 2 := fun t => c412 h t h13 _x10 h12 h10 _x15
  have h16 : ¬ p false 0 5 := fun t => c390 h t h13 _x7 _x15 h10 h12
  have h17 : p false 3 6 := Classical.byContradiction (fun t => c962 h h15 h14 h16 _x6 h2 _x16 _x17 t)
  have h18 : p false 1 3 := Classical.byContradiction (fun t => c966 h h15 h14 h16 _x6 t h2 _x16 _x17)
  exact c820 h h9 h18 h17 _x15 h11 h12
theorem c5891 (_x5 : ¬ p false 0 5) (_x19 : p false 4 5) (_x2 : ¬ p false 0 2) (_x4 : ¬ p false 0 4) (_x21 : p false 5 6) (_x13 : p false 2 4) (_x7 : p false 1 2) (_x16 : ¬ p false 3 4) (_x12 : ¬ p false 2 3) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) : False := by
  have h0 : p false 3 6 := Classical.byContradiction (fun t => c962 h _x2 _x4 _x5 _x6 _x12 _x16 _x17 t)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c966 h _x2 _x4 _x5 _x6 t _x12 _x16 _x17)
  exact c760 h h1 _x7 _x13 _x19 _x21 h0
theorem c5892 (_x19 : p false 4 5) (_x2 : ¬ p false 0 2) (_x4 : ¬ p false 0 4) (_x1 : p false 0 1) (_x21 : p false 5 6) (_x13 : p false 2 4) (_x7 : p false 1 2) (_x15 : p false 2 6) (_x16 : ¬ p false 3 4) (_x12 : ¬ p false 2 3) (_x23 : p true 0 2) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) : False := by
  have h0 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5891 h t _x19 _x2 _x4 _x21 _x13 _x7 _x16 _x12 _x17 _x6)
  have h4 : ¬ p false 1 6 := fun t => c418 h h3 _x1 t _x15 _x13 _x19
  have h5 : ¬ p false 1 4 := fun t => c396 h h3 _x1 t _x13 _x15 _x21
  have h6 : p true 1 6 := Classical.byContradiction (fun t => c11 h h4 t)
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c9 h h5 t)
  exact c207 h h2 _x23 h1 h0 h7 h6
theorem c5893 (_x14 : p false 2 5) (_x20 : p false 4 6) (_x11 : p false 1 6) (_x2 : ¬ p false 0 2) (_x4 : ¬ p false 0 4) (_x1 : p false 0 1) (_x13 : p false 2 4) (_x10 : p false 1 5) (_x16 : ¬ p false 3 4) (_x12 : ¬ p false 2 3) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) : False := by
  have h0 : ¬ p false 0 5 := fun t => c422 h t _x1 _x11 _x20 _x13 _x14
  have h1 : p false 3 6 := Classical.byContradiction (fun t => c962 h _x2 _x4 h0 _x6 _x12 _x16 _x17 t)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c966 h _x2 _x4 h0 _x6 t _x12 _x16 _x17)
  exact c822 h _x10 h2 h1 _x20 _x13 _x14
theorem c5894 (_x2 : ¬ p false 0 2) (_x1 : p false 0 1) (_x25 : p true 0 4) (_x13 : p false 2 4) (_x7 : p false 1 2) (_x31 : ¬ p true 1 5) (_x36 : ¬ p true 2 6) (_x16 : ¬ p false 3 4) (_x23 : p true 0 2) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h2 : ¬ p true 5 6 := fun t => c5890 h t _x25 _x13 _x7 h1 h0 _x16 _x23 _x17 _x6 _x29
  have h3 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h2)
  have h4 : ¬ p false 0 4 := fun t => c414 h t _x1 h1 h3 h0 _x13
  have h5 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h7 : ¬ p false 2 3 := fun t => c5792 h t _x29 h6 _x23
  have h8 : p true 2 3 := Classical.byContradiction (fun t => c12 h h7 t)
  have h9 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h10 : ¬ p false 4 5 := fun t => c5892 h t _x2 h4 _x1 h3 _x13 _x7 h0 _x16 h7 _x23 _x17 _x6
  have h11 : p true 4 5 := Classical.byContradiction (fun t => c19 h h10 t)
  have h12 : ¬ p true 1 2 := fun t => c73 h _x25 _x23 t _x29 h6 h11
  have h13 : ¬ p true 1 6 := fun t => c605 h h9 _x25 h11 h6 _x29 t
  have h14 : ¬ p true 4 6 := fun t => c627 h h9 _x23 h8 h6 h11 t
  have h15 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h13)
  have h16 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h14)
  have h17 : ¬ p false 2 5 := fun t => c5893 h t h16 h15 _x2 h4 _x1 _x13 h1 _x16 h7 _x17 _x6
  have h18 : p true 2 5 := Classical.byContradiction (fun t => c14 h h17 t)
  have h19 : ¬ p true 1 4 := fun t => c103 h _x25 _x23 h18 h6 _x29 t
  have h20 : ¬ p true 0 1 := fun t => c41 h _x23 t _x29 h5 h11 h18
  have h21 : ¬ p true 3 6 := fun t => c723 h h9 _x25 h11 h18 h8 t
  exact c1397 h h20 h12 h19 _x31 _x36 h21 h14 h2
theorem c5895 (_x1 : p false 0 1) (_x25 : p true 0 4) (_x13 : p false 2 4) (_x7 : p false 1 2) (_x31 : ¬ p true 1 5) (_x36 : ¬ p true 2 6) (_x16 : ¬ p false 3 4) (_x23 : p true 0 2) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h2 : ¬ p true 5 6 := fun t => c5890 h t _x25 _x13 _x7 h1 h0 _x16 _x23 _x17 _x6 _x29
  have h3 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h2)
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h5 : ¬ p false 2 3 := fun t => c5792 h t _x29 h4 _x23
  have h6 : p true 2 3 := Classical.byContradiction (fun t => c12 h h5 t)
  have h7 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h8 : p false 0 2 := Classical.byContradiction (fun t => c5894 h t _x1 _x25 _x13 _x7 _x31 _x36 _x16 _x23 _x17 _x6 _x29)
  have h9 : ¬ p false 4 6 := fun t => c416 h h8 _x1 h1 h3 t _x13
  have h10 : p true 4 6 := Classical.byContradiction (fun t => c20 h h9 t)
  have h11 : ¬ p true 1 4 := fun t => c203 h h7 _x23 h6 _x29 t h10
  have h12 : ¬ p true 4 5 := fun t => c627 h h7 _x23 h6 h4 t h10
  have h13 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h11)
  have h14 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h12)
  exact c400 h h8 _x1 h13 h14 h3 h0
theorem c5896 (_x41 : p true 4 6) (_x21 : p false 5 6) (_x10 : p false 1 5) (_x15 : p false 2 6) (_x2 : p false 0 2) (_x1 : ¬ p false 0 1) (_x13 : p false 2 4) (_x16 : ¬ p false 3 4) (_x23 : p true 0 2) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : ¬ p false 2 3 := fun t => c5792 h t _x29 h2 _x23
  have h4 : p true 2 3 := Classical.byContradiction (fun t => c12 h h3 t)
  have h5 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h6 : ¬ p true 1 4 := fun t => c203 h h5 _x23 h4 _x29 t _x41
  have h7 : ¬ p true 4 5 := fun t => c627 h h5 _x23 h4 h2 t _x41
  have h8 : ¬ p true 2 5 := fun t => c647 h h5 _x23 t h2 h1 _x41
  have h9 : ¬ p true 1 6 := fun t => c189 h _x23 h0 t _x41 h1 h4
  have h10 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h6)
  have h11 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h7)
  have h12 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h8)
  have h13 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h9)
  have h14 : ¬ p false 0 4 := fun t => c464 h t _x2 _x15 _x21 _x10 h10
  have h15 : ¬ p false 0 5 := fun t => c444 h t _x2 _x13 h10 h13 _x21
  have h16 : p false 1 3 := Classical.byContradiction (fun t => c971 h _x1 h14 h15 _x6 t h3 _x16 _x17)
  have h17 : p false 3 6 := Classical.byContradiction (fun t => c967 h _x1 h14 h15 _x6 h3 _x16 _x17 t)
  exact c820 h h10 h16 h17 _x15 h12 h11
theorem c5897 (_x9 : p false 1 4) (_x19 : p false 4 5) (_x20 : p false 4 6) (_x21 : p false 5 6) (_x10 : p false 1 5) (_x15 : p false 2 6) (_x2 : p false 0 2) (_x1 : ¬ p false 0 1) (_x13 : p false 2 4) (_x16 : ¬ p false 3 4) (_x12 : ¬ p false 2 3) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) : False := by
  have h0 : ¬ p false 0 4 := fun t => c464 h t _x2 _x15 _x21 _x10 _x9
  have h1 : ¬ p false 0 5 := fun t => c462 h t _x2 _x15 _x20 _x9 _x10
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c971 h _x1 h0 h1 _x6 t _x12 _x16 _x17)
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c967 h _x1 h0 h1 _x6 _x12 _x16 _x17 t)
  exact c818 h _x10 h2 h3 _x15 _x13 _x19
theorem c5898 (_x30 : p true 1 4) (_x20 : p false 4 6) (_x10 : p false 1 5) (_x2 : p false 0 2) (_x1 : ¬ p false 0 1) (_x13 : p false 2 4) (_x16 : ¬ p false 3 4) (_x12 : ¬ p false 2 3) (_x23 : p true 0 2) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h5 : ¬ p true 1 6 := fun t => c207 h h4 _x23 h2 h1 _x30 t
  have h6 : ¬ p true 2 5 := fun t => c53 h _x23 h0 _x30 h1 h3 t
  have h7 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h5)
  have h8 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h6)
  have h9 : ¬ p false 0 5 := fun t => c448 h t _x2 _x13 _x20 h7 _x10
  have h10 : ¬ p false 0 4 := fun t => c452 h t _x2 h8 _x10 h7 _x20
  have h11 : p false 3 6 := Classical.byContradiction (fun t => c5839 h h10 _x16 h9 t _x6 _x1 _x20 h8 _x13 h7 _x12)
  have h12 : p false 1 3 := Classical.byContradiction (fun t => c971 h _x1 h10 h9 _x6 t _x12 _x16 _x17)
  exact c822 h _x10 h12 h11 _x20 _x13 h8
theorem c5899 (_x21 : p false 5 6) (_x10 : p false 1 5) (_x15 : p false 2 6) (_x2 : p false 0 2) (_x1 : ¬ p false 0 1) (_x13 : p false 2 4) (_x16 : ¬ p false 3 4) (_x23 : p true 0 2) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : ¬ p false 2 3 := fun t => c5792 h t _x29 h1 _x23
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c12 h h2 t)
  have h4 : ¬ p true 4 6 := fun t => c5896 h t _x21 _x10 _x15 _x2 _x1 _x13 _x16 _x23 _x17 _x6 _x29
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h4)
  have h6 : ¬ p true 1 4 := fun t => c5898 h t h5 _x10 _x2 _x1 _x13 _x16 h2 _x23 _x17 _x6
  have h7 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h6)
  have h8 : ¬ p false 0 4 := fun t => c464 h t _x2 _x15 _x21 _x10 h7
  have h9 : ¬ p false 0 5 := fun t => c462 h t _x2 _x15 h5 h7 _x10
  have h10 : ¬ p false 4 5 := fun t => c5897 h h7 t h5 _x21 _x10 _x15 _x2 _x1 _x13 _x16 h2 _x17 _x6
  have h11 : p true 0 4 := Classical.byContradiction (fun t => c4 h h8 t)
  have h12 : p false 1 3 := Classical.byContradiction (fun t => c971 h _x1 h8 h9 _x6 t h2 _x16 _x17)
  have h13 : p false 3 6 := Classical.byContradiction (fun t => c967 h _x1 h8 h9 _x6 h2 _x16 _x17 t)
  have h14 : p true 4 5 := Classical.byContradiction (fun t => c19 h h10 t)
  have h15 : ¬ p false 2 5 := fun t => c822 h _x10 h12 h13 h5 _x13 t
  have h16 : ¬ p true 2 5 := fun t => c37 h h11 h0 _x29 h3 t h14
  exact c14 h h15 h16
theorem c5900 (_x10 : p false 1 5) (_x15 : p false 2 6) (_x2 : p false 0 2) (_x1 : ¬ p false 0 1) (_x13 : p false 2 4) (_x16 : ¬ p false 3 4) (_x23 : p true 0 2) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h3 : ¬ p false 5 6 := fun t => c5899 h t _x10 _x15 _x2 _x1 _x13 _x16 _x23 _x17 _x6 _x29
  have h4 : p true 5 6 := Classical.byContradiction (fun t => c21 h h3 t)
  have h5 : ¬ p true 1 2 := fun t => c311 h h2 _x23 t _x29 h1 h4
  have h6 : ¬ p true 0 4 := fun t => c5889 h _x1 h4 t _x13 _x10 _x15 _x16 _x23 _x17 _x6 _x29
  have h7 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h5)
  exact c5888 h h6 _x13 h0 h7 _x10 _x15 _x16 _x23 _x17 _x6 _x29
theorem c5901 (_x25 : ¬ p true 0 4) (_x42 : ¬ p true 5 6) (_x10 : ¬ p false 1 5) (_x15 : p false 2 6) (_x2 : p false 0 2) (_x1 : ¬ p false 0 1) (_x34 : ¬ p true 2 4) (_x16 : ¬ p false 3 4) (_x12 : ¬ p false 2 3) (_x23 : p true 0 2) (_x17 : ¬ p false 3 5) (_x27 : p true 0 6) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h4 : ¬ p true 1 6 := fun t => c327 h _x27 _x23 h1 h2 h3 t
  have h5 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h4)
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h7 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h8 : ¬ p true 4 5 := fun t => c69 h _x23 h6 h3 t h7 h1
  have h9 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h8)
  have h10 : ¬ p true 2 6 := fun t => c291 h _x27 h6 h3 h2 h1 t
  have h11 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h12 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h13 : ¬ p false 1 2 := fun t => c440 h h12 _x2 t h5 h0 h9
  have h14 : p true 1 2 := Classical.byContradiction (fun t => c7 h h13 t)
  have h15 : ¬ p true 3 6 := fun t => c315 h _x27 _x23 h14 h3 h2 t
  have h16 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h15)
  have h17 : p true 1 4 := Classical.byContradiction (fun t => c1852 h _x25 t _x34 h8 h4 h10 h15 _x42)
  have h18 : ¬ p false 0 3 := fun t => c640 h t _x2 h11 h9 h0 h16
  have h19 : ¬ p true 0 5 := fun t => c87 h t _x23 h1 h7 h17 h3
  have h20 : p false 1 4 := Classical.byContradiction (fun t => c1236 h _x1 h13 t _x10 h18 _x12 _x16 _x17)
  have h21 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h19)
  exact c458 h h21 _x2 _x15 h5 h20 h9
theorem c5902 (_x15 : p false 2 6) (_x2 : p false 0 2) (_x1 : ¬ p false 0 1) (_x34 : ¬ p true 2 4) (_x16 : ¬ p false 3 4) (_x23 : p true 0 2) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h2 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h4 : ¬ p false 2 3 := fun t => c5792 h t _x29 h3 _x23
  have h5 : p true 2 3 := Classical.byContradiction (fun t => c12 h h4 t)
  have h6 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h7 : ¬ p false 1 5 := fun t => c5900 h t _x15 _x2 _x1 h1 _x16 _x23 _x17 _x6 _x29
  have h8 : p true 1 5 := Classical.byContradiction (fun t => c10 h h7 t)
  have h9 : ¬ p true 4 6 := fun t => c527 h h6 h0 h8 h3 h2 t
  have h10 : ¬ p true 1 6 := fun t => c327 h h6 _x23 h5 h3 h8 t
  have h11 : ¬ p true 5 6 := fun t => c323 h h6 _x23 h5 _x29 h8 t
  have h12 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h9)
  have h13 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h10)
  have h14 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h11)
  have h15 : p true 0 4 := Classical.byContradiction (fun t => c5901 h t h11 h7 _x15 _x2 _x1 _x34 _x16 h4 _x23 _x17 h6)
  have h16 : ¬ p true 1 2 := fun t => c79 h h15 _x23 t h8 h3 h2
  have h17 : ¬ p true 1 4 := fun t => c89 h h15 _x23 h5 h3 h8 t
  have h18 : ¬ p true 2 5 := fun t => c99 h h15 _x23 t h8 _x29 h2
  have h19 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h16)
  have h20 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h17)
  have h21 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h18)
  have h22 : ¬ p false 0 5 := fun t => c432 h t _x2 h19 h20 h12 h14
  exact c5861 h h22 _x1 h12 h21 h20 h1 h13 h15 h2 h6 _x29 _x23 h3
theorem c5903 (_x2 : p false 0 2) (_x1 : ¬ p false 0 1) (_x34 : ¬ p true 2 4) (_x16 : ¬ p false 3 4) (_x23 : p true 0 2) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h2 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h4 : ¬ p false 2 3 := fun t => c5792 h t _x29 h3 _x23
  have h5 : p true 2 3 := Classical.byContradiction (fun t => c12 h h4 t)
  have h6 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h7 : ¬ p false 2 6 := fun t => c5902 h t _x2 _x1 _x34 _x16 _x23 _x17 _x6 _x29
  have h8 : p true 2 6 := Classical.byContradiction (fun t => c15 h h7 t)
  have h9 : ¬ p true 2 5 := fun t => c279 h h6 h0 _x29 h3 t h8
  have h10 : ¬ p true 5 6 := fun t => c281 h _x23 h0 _x29 h3 t h8
  have h11 : ¬ p true 4 6 := fun t => c161 h _x23 h0 _x29 h2 t h8
  have h12 : ¬ p true 1 4 := fun t => c171 h h6 h0 t h2 h5 h8
  have h13 : ¬ p true 1 5 := fun t => c291 h h6 h0 t h3 h5 h8
  have h14 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h9)
  have h15 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h10)
  have h16 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h11)
  have h17 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h12)
  have h18 : ¬ p true 1 2 := fun t => c5883 h t h13 h12 h11 h10 h9 _x34 h8 h2 h3 h6 _x29
  have h19 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h13)
  have h20 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h18)
  have h21 : ¬ p false 0 4 := fun t => c436 h t _x2 h20 h19 h15 h16
  have h22 : ¬ p false 0 5 := fun t => c432 h t _x2 h20 h17 h16 h15
  have h23 : p false 1 3 := Classical.byContradiction (fun t => c971 h _x1 h21 h22 _x6 t h4 _x16 _x17)
  have h24 : p false 3 6 := Classical.byContradiction (fun t => c967 h _x1 h21 h22 _x6 h4 _x16 _x17 t)
  exact c822 h h19 h23 h24 h16 h1 h14
theorem c5904 (_x5 : ¬ p false 0 5) (_x20 : p false 4 6) (_x14 : p false 2 5) (_x10 : p false 1 5) (_x2 : ¬ p false 0 2) (_x1 : ¬ p false 0 1) (_x13 : p false 2 4) (_x16 : ¬ p false 3 4) (_x12 : ¬ p false 2 3) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) : False := by
  have h0 : p false 3 6 := Classical.byContradiction (fun t => c972 h _x1 _x2 _x5 _x6 _x12 _x16 _x17 t)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c976 h _x1 _x2 _x5 _x6 t _x12 _x16 _x17)
  exact c822 h _x10 h1 h0 _x20 _x13 _x14
theorem c5905 (_x36 : p true 2 6) (_x10 : p false 1 5) (_x2 : ¬ p false 0 2) (_x1 : ¬ p false 0 1) (_x13 : p false 2 4) (_x16 : ¬ p false 3 4) (_x23 : p true 0 2) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : ¬ p false 2 3 := fun t => c5792 h t _x29 h2 _x23
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h5 : ¬ p true 2 5 := fun t => c279 h h4 h0 _x29 h2 t _x36
  have h6 : ¬ p true 4 6 := fun t => c161 h _x23 h0 _x29 h1 t _x36
  have h7 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h5)
  have h8 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h6)
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c5904 h t h8 h7 _x10 _x2 _x1 _x13 _x16 h3 _x17 _x6)
  have h10 : ¬ p false 0 4 := fun t => c5884 h _x36 t h1 h9 _x23 h2 h0 h4 _x29
  have h11 : p false 3 6 := Classical.byContradiction (fun t => c977 h _x1 _x2 h10 _x6 h3 _x16 _x17 t)
  have h12 : p false 1 3 := Classical.byContradiction (fun t => c981 h _x1 _x2 h10 _x6 t h3 _x16 _x17)
  exact c822 h _x10 h12 h11 h8 _x13 h7
theorem c5906 (_x18 : p false 3 6) (_x14 : p false 2 5) (_x20 : p false 4 6) (_x5 : p false 0 5) (_x36 : ¬ p true 2 6) (_x10 : p false 1 5) (_x2 : ¬ p false 0 2) (_x1 : ¬ p false 0 1) (_x13 : p false 2 4) (_x16 : ¬ p false 3 4) (_x12 : ¬ p false 2 3) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 0 4 := fun t => c5881 h _x36 _x18 t _x16 _x5 _x2 _x17 _x1 _x6 _x29
  have h1 : ¬ p false 1 3 := fun t => c822 h _x10 t _x18 _x20 _x13 _x14
  exact c981 h _x1 _x2 h0 _x6 h1 _x12 _x16 _x17
theorem c5907 (_x18 : ¬ p false 3 6) (_x20 : p false 4 6) (_x5 : p false 0 5) (_x36 : ¬ p true 2 6) (_x10 : p false 1 5) (_x2 : ¬ p false 0 2) (_x1 : ¬ p false 0 1) (_x16 : ¬ p false 3 4) (_x23 : p true 0 2) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : ¬ p false 2 3 := fun t => c5792 h t _x29 h2 _x23
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h5 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h6 : p false 0 4 := Classical.byContradiction (fun t => c977 h _x1 _x2 t _x6 h3 _x16 _x17 _x18)
  have h7 : ¬ p false 1 2 := fun t => c488 h _x5 h6 _x20 h0 t _x10
  have h8 : p true 1 2 := Classical.byContradiction (fun t => c7 h h7 t)
  have h9 : ¬ p true 1 5 := fun t => c315 h h4 _x23 h8 t h2 h5
  exact c5879 h h8 h9 _x36 h6 h1 _x5 _x2 _x17 _x1 _x6 _x29
theorem c5908 (_x20 : p false 4 6) (_x5 : p false 0 5) (_x10 : p false 1 5) (_x2 : ¬ p false 0 2) (_x1 : ¬ p false 0 1) (_x13 : p false 2 4) (_x16 : ¬ p false 3 4) (_x23 : p true 0 2) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 2 6 := fun t => c5905 h t _x10 _x2 _x1 _x13 _x16 _x23 _x17 _x6 _x29
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h0)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h5 : ¬ p false 2 3 := fun t => c5792 h t _x29 h4 _x23
  have h6 : p false 3 6 := Classical.byContradiction (fun t => c5907 h t _x20 _x5 h0 _x10 _x2 _x1 _x16 _x23 _x17 _x6 _x29)
  have h7 : ¬ p false 0 4 := fun t => c5881 h h0 h6 t _x16 _x5 _x2 _x17 _x1 _x6 _x29
  have h8 : ¬ p false 2 5 := fun t => c5906 h h6 t _x20 _x5 h0 _x10 _x2 _x1 _x13 _x16 h5 _x17 _x6 _x29
  have h9 : p false 1 3 := Classical.byContradiction (fun t => c981 h _x1 _x2 h7 _x6 t h5 _x16 _x17)
  have h10 : p true 2 5 := Classical.byContradiction (fun t => c14 h h8 t)
  have h11 : ¬ p false 4 5 := fun t => c818 h _x10 h9 h6 h1 _x13 t
  have h12 : ¬ p true 4 5 := fun t => c41 h _x23 h2 _x29 h3 t h10
  exact c19 h h11 h12
theorem c5909 (_x5 : p false 0 5) (_x10 : p false 1 5) (_x2 : ¬ p false 0 2) (_x1 : ¬ p false 0 1) (_x13 : p false 2 4) (_x16 : ¬ p false 3 4) (_x23 : p true 0 2) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 2 6 := fun t => c5905 h t _x10 _x2 _x1 _x13 _x16 _x23 _x17 _x6 _x29
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h0)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h5 : ¬ p false 2 3 := fun t => c5792 h t _x29 h4 _x23
  have h6 : p true 2 3 := Classical.byContradiction (fun t => c12 h h5 t)
  have h7 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h8 : ¬ p false 4 6 := fun t => c5908 h t _x5 _x10 _x2 _x1 _x13 _x16 _x23 _x17 _x6 _x29
  have h9 : p true 4 6 := Classical.byContradiction (fun t => c20 h h8 t)
  have h10 : ¬ p true 1 2 := fun t => c191 h h7 _x23 t _x29 h3 h9
  have h11 : ¬ p true 4 5 := fun t => c627 h h7 _x23 h6 h4 t h9
  have h12 : ¬ p true 1 6 := fun t => c189 h _x23 h2 t h9 h3 h6
  have h13 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h10)
  have h14 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h11)
  have h15 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h12)
  have h16 : p true 0 4 := Classical.byContradiction (fun t => c5888 h t _x13 h2 h13 _x10 h1 _x16 _x23 _x17 _x6 _x29)
  have h17 : ¬ p true 5 6 := fun t => c5890 h t h16 _x13 h13 _x10 h1 _x16 _x23 _x17 _x6 _x29
  have h18 : ¬ p false 0 4 := fun t => c480 h _x5 t _x13 h1 h15 _x10
  have h19 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h17)
  have h20 : p false 3 6 := Classical.byContradiction (fun t => c977 h _x1 _x2 h18 _x6 h5 _x16 _x17 t)
  have h21 : p false 1 3 := Classical.byContradiction (fun t => c981 h _x1 _x2 h18 _x6 t h5 _x16 _x17)
  exact c760 h h21 h13 _x13 h14 h19 h20
theorem c5910 (_x10 : p false 1 5) (_x2 : ¬ p false 0 2) (_x1 : ¬ p false 0 1) (_x13 : p false 2 4) (_x16 : ¬ p false 3 4) (_x23 : p true 0 2) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : ¬ p false 2 3 := fun t => c5792 h t _x29 h2 _x23
  have h4 : p true 2 3 := Classical.byContradiction (fun t => c12 h h3 t)
  have h5 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h6 : ¬ p true 2 6 := fun t => c5905 h t _x10 _x2 _x1 _x13 _x16 _x23 _x17 _x6 _x29
  have h7 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h6)
  have h8 : ¬ p false 0 5 := fun t => c5909 h t _x10 _x2 _x1 _x13 _x16 _x23 _x17 _x6 _x29
  have h9 : p false 3 6 := Classical.byContradiction (fun t => c972 h _x1 _x2 h8 _x6 h3 _x16 _x17 t)
  have h10 : p false 1 3 := Classical.byContradiction (fun t => c976 h _x1 _x2 h8 _x6 t h3 _x16 _x17)
  have h11 : ¬ p false 4 5 := fun t => c818 h _x10 h10 h9 h7 _x13 t
  have h12 : p true 4 5 := Classical.byContradiction (fun t => c19 h h11 t)
  have h13 : ¬ p true 5 6 := fun t => c623 h h5 _x23 h4 h1 h12 t
  have h14 : ¬ p true 1 4 := fun t => c57 h _x23 h0 t h12 h2 h4
  have h15 : ¬ p true 2 5 := fun t => c41 h _x23 h0 _x29 h1 h12 t
  have h16 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h13)
  have h17 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h14)
  have h18 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h15)
  exact c824 h h17 h10 h9 h16 h18 _x13
theorem c5911 (_x5 : ¬ p false 0 5) (_x2 : ¬ p false 0 2) (_x1 : ¬ p false 0 1) (_x13 : p false 2 4) (_x16 : ¬ p false 3 4) (_x23 : p true 0 2) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h3 : ¬ p false 2 3 := fun t => c5792 h t _x29 h1 _x23
  have h4 : p true 2 3 := Classical.byContradiction (fun t => c12 h h3 t)
  have h5 : ¬ p false 1 5 := fun t => c5910 h t _x2 _x1 _x13 _x16 _x23 _x17 _x6 _x29
  have h6 : p true 1 5 := Classical.byContradiction (fun t => c10 h h5 t)
  have h7 : ¬ p true 2 6 := fun t => c291 h h2 h0 h6 h1 h4 t
  have h8 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h7)
  have h9 : ¬ p true 5 6 := fun t => c323 h h2 _x23 h4 _x29 h6 t
  have h10 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h9)
  have h11 : ¬ p true 1 6 := fun t => c327 h h2 _x23 h4 h1 h6 t
  have h12 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h11)
  have h13 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h14 : ¬ p true 4 5 := fun t => c69 h _x23 h0 h6 t h13 h4
  have h15 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h14)
  have h16 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h17 : p false 3 6 := Classical.byContradiction (fun t => c972 h _x1 _x2 _x5 _x6 h3 _x16 _x17 t)
  have h18 : p false 1 3 := Classical.byContradiction (fun t => c976 h _x1 _x2 _x5 _x6 t h3 _x16 _x17)
  have h19 : ¬ p true 1 4 := fun t => c87 h h16 _x23 h4 h13 t h6
  have h20 : ¬ p false 1 2 := fun t => c760 h h18 t _x13 h15 h10 h17
  have h21 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h19)
  have h22 : p true 1 2 := Classical.byContradiction (fun t => c7 h h20 t)
  have h23 : ¬ p false 2 5 := fun t => c820 h h21 h18 h17 h8 t h15
  have h24 : ¬ p true 0 4 := fun t => c79 h t _x23 h22 h6 h1 h13
  exact c5874 h h23 _x2 _x17 _x1 _x6 h24 h13 h12 _x29
theorem c5912 (_x18 : p false 3 6) (_x2 : ¬ p false 0 2) (_x1 : ¬ p false 0 1) (_x13 : p false 2 4) (_x16 : ¬ p false 3 4) (_x23 : p true 0 2) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 5 := Classical.byContradiction (fun t => c5911 h t _x2 _x1 _x13 _x16 _x23 _x17 _x6 _x29)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : ¬ p false 2 3 := fun t => c5792 h t _x29 h2 _x23
  have h4 : p true 2 3 := Classical.byContradiction (fun t => c12 h h3 t)
  have h5 : ¬ p false 1 5 := fun t => c5910 h t _x2 _x1 _x13 _x16 _x23 _x17 _x6 _x29
  have h6 : p true 1 5 := Classical.byContradiction (fun t => c10 h h5 t)
  have h7 : ¬ p true 5 6 := fun t => c323 h h1 _x23 h4 _x29 h6 t
  have h8 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h7)
  have h9 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h10 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h11 : ¬ p true 4 5 := fun t => c69 h _x23 h9 h6 t h10 h4
  have h12 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h11)
  have h13 : ¬ p true 2 6 := fun t => c291 h h1 h9 h6 h2 h4 t
  have h14 : ¬ p false 0 4 := fun t => c5881 h h13 _x18 t _x16 h0 _x2 _x17 _x1 _x6 _x29
  have h15 : p true 0 4 := Classical.byContradiction (fun t => c4 h h14 t)
  have h16 : p false 1 3 := Classical.byContradiction (fun t => c981 h _x1 _x2 h14 _x6 t h3 _x16 _x17)
  have h17 : ¬ p true 1 2 := fun t => c79 h h15 _x23 t h6 h2 h10
  have h18 : ¬ p false 1 2 := fun t => c760 h h16 t _x13 h12 h8 _x18
  exact c7 h h18 h17
theorem c5913 (_x1 : ¬ p false 0 1) (_x34 : ¬ p true 2 4) (_x16 : ¬ p false 3 4) (_x23 : p true 0 2) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : ¬ p false 2 3 := fun t => c5792 h t _x29 h1 _x23
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c12 h h2 t)
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h5 : ¬ p false 0 2 := fun t => c5903 h t _x1 _x34 _x16 _x23 _x17 _x6 _x29
  have h6 : ¬ p false 1 5 := fun t => c5910 h t h5 _x1 h0 _x16 _x23 _x17 _x6 _x29
  have h7 : p true 1 5 := Classical.byContradiction (fun t => c10 h h6 t)
  have h8 : ¬ p true 1 6 := fun t => c327 h h4 _x23 h3 h1 h7 t
  have h9 : ¬ p true 5 6 := fun t => c323 h h4 _x23 h3 _x29 h7 t
  have h10 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h8)
  have h11 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h9)
  have h12 : p false 0 5 := Classical.byContradiction (fun t => c5911 h t h5 _x1 h0 _x16 _x23 _x17 _x6 _x29)
  have h13 : ¬ p false 3 6 := fun t => c5912 h t h5 _x1 h0 _x16 _x23 _x17 _x6 _x29
  have h14 : p true 3 6 := Classical.byContradiction (fun t => c18 h h13 t)
  have h15 : p false 0 4 := Classical.byContradiction (fun t => c977 h _x1 h5 t _x6 h2 _x16 _x17 h13)
  have h16 : ¬ p true 1 2 := fun t => c315 h h4 _x23 t h7 h1 h14
  have h17 : ¬ p false 1 2 := fun t => c476 h h12 h15 h0 t h10 h11
  exact c7 h h17 h16
theorem c5914 (_x7 : ¬ p false 1 2) (_x21 : p false 5 6) (_x18 : ¬ p false 3 6) (_x5 : p false 0 5) (_x2 : ¬ p false 0 2) (_x1 : p false 0 1) (_x34 : ¬ p true 2 4) (_x16 : ¬ p false 3 4) (_x23 : p true 0 2) (_x17 : ¬ p false 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h2 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : ¬ p true 5 6 := fun t => c311 h _x27 _x23 h4 _x29 h3 t
  have h6 : ¬ p true 4 6 := fun t => c191 h _x27 _x23 h4 _x29 h2 t
  have h7 : ¬ p true 1 5 := fun t => c315 h _x27 _x23 h4 t h3 h0
  have h8 : ¬ p true 1 4 := fun t => c195 h _x27 _x23 h4 t h2 h0
  have h9 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h6)
  have h10 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h8)
  have h11 : ¬ p false 2 6 := fun t => c396 h _x5 _x1 h10 h1 t _x21
  have h12 : p true 2 6 := Classical.byContradiction (fun t => c15 h h11 t)
  have h13 : ¬ p true 0 4 := fun t => c259 h _x27 t h2 _x29 h4 h12
  have h14 : p true 2 5 := Classical.byContradiction (fun t => c5883 h h4 h7 h8 h6 h5 t _x34 h12 h2 h3 _x27 _x29)
  have h15 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h13)
  have h16 : ¬ p true 1 6 := fun t => c335 h _x27 _x23 h14 h3 _x29 t
  have h17 : ¬ p true 4 5 := fun t => c651 h _x27 _x23 h14 t h2 h0
  have h18 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h16)
  have h19 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h17)
  have h20 : ¬ p false 2 5 := fun t => c426 h h15 _x1 h18 _x21 t h1
  have h21 : p false 1 3 := Classical.byContradiction (fun t => c1422 h _x2 _x7 h20 h11 t _x16 _x17 _x18)
  have h22 : p false 0 3 := Classical.byContradiction (fun t => c1423 h _x2 _x7 h20 h11 t _x16 _x17 _x18)
  exact c558 h _x5 h22 h21 h18 h9 h19
theorem c5915 (_x21 : p false 5 6) (_x18 : ¬ p false 3 6) (_x5 : p false 0 5) (_x2 : ¬ p false 0 2) (_x34 : ¬ p true 2 4) (_x16 : ¬ p false 3 4) (_x23 : p true 0 2) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c5913 h t _x34 _x16 _x23 _x17 _x6 _x29)
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h2 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h4 : ¬ p false 2 3 := fun t => c5792 h t _x29 h3 _x23
  have h5 : p true 2 3 := Classical.byContradiction (fun t => c12 h h4 t)
  have h6 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h7 : p false 1 2 := Classical.byContradiction (fun t => c5914 h t _x21 _x18 _x5 _x2 h0 _x34 _x16 _x23 _x17 h6 _x29)
  have h8 : ¬ p false 4 6 := fun t => c384 h _x5 h0 h7 h1 t _x21
  have h9 : p true 4 6 := Classical.byContradiction (fun t => c20 h h8 t)
  have h10 : ¬ p true 1 2 := fun t => c191 h h6 _x23 t _x29 h2 h9
  have h11 : ¬ p true 1 4 := fun t => c203 h h6 _x23 h5 _x29 t h9
  have h12 : ¬ p true 4 5 := fun t => c627 h h6 _x23 h5 h3 t h9
  have h13 : ¬ p true 2 5 := fun t => c647 h h6 _x23 t h3 h2 h9
  have h14 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h11)
  have h15 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h12)
  have h16 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h13)
  have h17 : ¬ p false 2 6 := fun t => c396 h _x5 h0 h14 h1 t _x21
  have h18 : p true 2 6 := Classical.byContradiction (fun t => c15 h h17 t)
  have h19 : ¬ p true 0 4 := fun t => c5837 h h9 h13 h10 h12 h18 h11 t h2 _x29 _x23 h3
  have h20 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h19)
  have h21 : ¬ p false 1 6 := fun t => c476 h _x5 h20 h1 h7 t _x21
  have h22 : ¬ p false 0 3 := fun t => c4223 h h14 h8 h21 h15 h7 h16 _x6 _x5 h20 t h0
  exact c1721 h h22 h4 _x16 _x17 _x6 h21 h17 h8
theorem c5916 (_x15 : ¬ p false 2 6) (_x14 : p false 2 5) (_x9 : p false 1 4) (_x11 : ¬ p false 1 6) (_x4 : p false 0 4) (_x7 : p false 1 2) (_x21 : ¬ p false 5 6) (_x5 : p false 0 5) (_x13 : p false 2 4) (_x16 : ¬ p false 3 4) (_x12 : ¬ p false 2 3) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) : False := by
  have h0 : p false 0 3 := Classical.byContradiction (fun t => c1720 h t _x12 _x16 _x17 _x6 _x11 _x15 _x21)
  exact c2061 h h0 _x15 _x21 _x12 _x6 _x11 _x5 _x13 _x9 _x7 _x4 _x14
theorem c5917 (_x11 : ¬ p false 1 6) (_x4 : p false 0 4) (_x21 : ¬ p false 5 6) (_x5 : p false 0 5) (_x34 : ¬ p true 2 4) (_x16 : ¬ p false 3 4) (_x23 : p true 0 2) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h2 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h3 : ¬ p true 1 2 := fun t => c311 h h1 _x23 t _x29 h0 h2
  have h4 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h3)
  have h5 : ¬ p false 2 3 := fun t => c5792 h t _x29 h0 _x23
  have h6 : p true 2 3 := Classical.byContradiction (fun t => c12 h h5 t)
  have h7 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h8 : ¬ p true 4 5 := fun t => c623 h h1 _x23 h6 h7 t h2
  have h9 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h8)
  have h10 : p false 0 1 := Classical.byContradiction (fun t => c5913 h t _x34 _x16 _x23 _x17 _x6 _x29)
  have h11 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h12 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h13 : ¬ p true 1 4 := fun t => c207 h h1 _x23 h6 h7 t h12
  have h14 : ¬ p true 2 5 := fun t => c335 h h1 _x23 t h0 _x29 h12
  have h15 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h13)
  have h16 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h14)
  have h17 : p false 2 6 := Classical.byContradiction (fun t => c5916 h t h16 h15 _x11 _x4 h4 _x21 _x5 h11 _x16 h5 _x17 _x6)
  have h18 : ¬ p false 4 6 := fun t => c402 h _x5 h10 h15 t h17 h16
  have h19 : p false 0 3 := Classical.byContradiction (fun t => c1719 h t h5 _x16 _x17 _x6 _x11 h18 _x21)
  exact c4223 h h15 h18 _x11 h9 h4 h16 _x6 _x5 _x4 h19 h10
theorem c5918 (_x14 : p false 2 5) (_x15 : ¬ p false 2 6) (_x11 : p false 1 6) (_x4 : p false 0 4) (_x10 : p false 1 5) (_x21 : ¬ p false 5 6) (_x5 : p false 0 5) (_x1 : p false 0 1) (_x13 : p false 2 4) (_x16 : ¬ p false 3 4) (_x12 : ¬ p false 2 3) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) : False := by
  have h0 : ¬ p false 4 6 := fun t => c422 h _x5 _x1 _x11 t _x13 _x14
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c1713 h t _x12 _x16 _x17 _x6 _x15 h0 _x21)
  have h2 : p false 0 3 := Classical.byContradiction (fun t => c1718 h t _x12 _x16 _x17 _x6 _x15 h0 _x21)
  exact c112 h _x4 h2 h1 _x10 _x14 _x13
theorem c5919 (_x4 : p false 0 4) (_x21 : ¬ p false 5 6) (_x5 : p false 0 5) (_x34 : ¬ p true 2 4) (_x16 : ¬ p false 3 4) (_x23 : p true 0 2) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : ¬ p false 2 3 := fun t => c5792 h t _x29 h0 _x23
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c12 h h1 t)
  have h3 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h5 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h6 : ¬ p true 4 5 := fun t => c623 h h4 _x23 h2 h3 t h5
  have h7 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h6)
  have h8 : ¬ p true 1 5 := fun t => c323 h h4 _x23 h2 _x29 t h5
  have h9 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h8)
  have h10 : ¬ p true 1 2 := fun t => c311 h h4 _x23 t _x29 h0 h5
  have h11 : p false 0 1 := Classical.byContradiction (fun t => c5913 h t _x34 _x16 _x23 _x17 _x6 _x29)
  have h12 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h13 : p false 1 6 := Classical.byContradiction (fun t => c5917 h t _x4 _x21 _x5 _x34 _x16 _x23 _x17 _x6 _x29)
  have h14 : ¬ p false 2 6 := fun t => c418 h _x5 h11 h13 t h12 h7
  have h15 : p true 2 6 := Classical.byContradiction (fun t => c15 h h14 t)
  have h16 : ¬ p true 0 1 := fun t => c281 h _x23 t _x29 h0 h5 h15
  have h17 : ¬ p true 0 4 := fun t => c667 h t _x23 h15 h5 h0 h3
  have h18 : ¬ p false 2 5 := fun t => c5918 h t h14 h13 _x4 h9 _x21 _x5 h11 h12 _x16 h1 _x17 _x6
  have h19 : p true 2 5 := Classical.byContradiction (fun t => c14 h h18 t)
  have h20 : ¬ p true 1 6 := fun t => c335 h h4 _x23 h19 h0 _x29 t
  have h21 : ¬ p true 4 6 := fun t => c647 h h4 _x23 h19 h0 h3 t
  exact c1299 h h16 h10 h8 h20 h17 _x34 h6 h21
theorem c5920 (_x21 : ¬ p false 5 6) (_x5 : p false 0 5) (_x34 : ¬ p true 2 4) (_x16 : ¬ p false 3 4) (_x23 : p true 0 2) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c5913 h t _x34 _x16 _x23 _x17 _x6 _x29)
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h2 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h4 : ¬ p false 2 3 := fun t => c5792 h t _x29 h3 _x23
  have h5 : p true 2 3 := Classical.byContradiction (fun t => c12 h h4 t)
  have h6 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h7 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h8 : ¬ p true 1 5 := fun t => c323 h h6 _x23 h5 _x29 t h7
  have h9 : ¬ p true 1 2 := fun t => c311 h h6 _x23 t _x29 h3 h7
  have h10 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h9)
  have h11 : ¬ p false 0 4 := fun t => c5919 h t _x21 _x5 _x34 _x16 _x23 _x17 _x6 _x29
  have h12 : p true 0 4 := Classical.byContradiction (fun t => c4 h h11 t)
  have h13 : p true 2 6 := Classical.byContradiction (fun t => c5895 h h0 h12 h1 h10 h8 t _x16 _x23 _x17 _x6 _x29)
  exact c667 h h12 _x23 h13 h7 h3 h2
theorem c5921 (_x28 : ¬ p true 1 2) (_x31 : ¬ p true 1 5) (_x25 : p true 0 4) (_x5 : p false 0 5) (_x34 : ¬ p true 2 4) (_x16 : ¬ p false 3 4) (_x23 : p true 0 2) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c5920 h t _x5 _x34 _x16 _x23 _x17 _x6 _x29)
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c5913 h t _x34 _x16 _x23 _x17 _x6 _x29)
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h3 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h5 : ¬ p false 2 3 := fun t => c5792 h t _x29 h4 _x23
  have h6 : p true 2 3 := Classical.byContradiction (fun t => c12 h h5 t)
  have h7 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h8 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h9 : ¬ p false 4 6 := fun t => c384 h _x5 h1 h8 h2 t h0
  have h10 : p true 2 6 := Classical.byContradiction (fun t => c5895 h h1 _x25 h2 h8 _x31 t _x16 _x23 _x17 _x6 _x29)
  have h11 : p true 4 6 := Classical.byContradiction (fun t => c20 h h9 t)
  have h12 : ¬ p true 1 4 := fun t => c253 h h7 _x25 t _x29 h6 h10
  have h13 : ¬ p true 4 5 := fun t => c725 h h7 _x25 t h4 h6 h10
  have h14 : ¬ p true 2 5 := fun t => c719 h h7 _x25 h3 h4 t h10
  exact c5837 h h11 h14 _x28 h13 h10 h12 _x25 h3 _x29 _x23 h4
theorem c5922 (_x28 : p true 1 2) (_x25 : p true 0 4) (_x5 : p false 0 5) (_x1 : p false 0 1) (_x13 : p false 2 4) (_x37 : p true 3 4) (_x23 : p true 0 2) (_x38 : p true 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 2 3 := fun t => c5792 h t _x29 _x38 _x23
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c12 h h0 t)
  have h2 : ¬ p true 2 6 := fun t => c259 h _x27 _x25 _x37 _x29 _x28 t
  have h3 : ¬ p true 4 5 := fun t => c73 h _x25 _x23 _x28 _x29 _x38 t
  have h4 : ¬ p true 1 6 := fun t => c261 h _x27 _x25 _x37 h1 _x28 t
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h2)
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h3)
  have h7 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h4)
  exact c418 h _x5 _x1 h7 h5 _x13 h6
theorem c5923 (_x25 : p true 0 4) (_x5 : p false 0 5) (_x34 : ¬ p true 2 4) (_x16 : ¬ p false 3 4) (_x23 : p true 0 2) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c5920 h t _x5 _x34 _x16 _x23 _x17 _x6 _x29)
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c5913 h t _x34 _x16 _x23 _x17 _x6 _x29)
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h3 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h5 : ¬ p false 2 3 := fun t => c5792 h t _x29 h4 _x23
  have h6 : p true 2 3 := Classical.byContradiction (fun t => c12 h h5 t)
  have h7 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h8 : ¬ p true 1 2 := fun t => c5922 h t _x25 _x5 h1 h2 h3 _x23 h4 h7 _x29
  have h9 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h8)
  have h10 : p true 1 5 := Classical.byContradiction (fun t => c5921 h h8 t _x25 _x5 _x34 _x16 _x23 _x17 _x6 _x29)
  have h11 : ¬ p false 4 6 := fun t => c384 h _x5 h1 h9 h2 t h0
  have h12 : ¬ p true 1 6 := fun t => c327 h h7 _x23 h6 h4 h10 t
  have h13 : ¬ p true 4 5 := fun t => c85 h _x25 _x23 h6 _x29 h10 t
  have h14 : ¬ p true 1 4 := fun t => c89 h _x25 _x23 h6 h4 h10 t
  have h15 : ¬ p true 2 5 := fun t => c99 h _x25 _x23 t h10 _x29 h3
  have h16 : p true 4 6 := Classical.byContradiction (fun t => c20 h h11 t)
  have h17 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h12)
  have h18 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h13)
  have h19 : ¬ p true 2 6 := fun t => c5837 h h16 h15 h8 h13 t h14 _x25 h3 _x29 _x23 h4
  have h20 : ¬ p false 2 6 := fun t => c418 h _x5 h1 h17 t h2 h18
  exact c15 h h20 h19
theorem c5924 (_x36 : ¬ p true 2 6) (_x41 : ¬ p true 4 6) (_x28 : p true 1 2) (_x35 : p true 2 5) (_x42 : ¬ p true 5 6) (_x32 : ¬ p true 1 6) (_x31 : p true 1 5) (_x21 : p false 5 6) (_x5 : p false 0 5) (_x1 : p false 0 1) (_x13 : p false 2 4) (_x37 : p true 3 4) (_x23 : p true 0 2) (_x38 : p true 3 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h1 : ¬ p false 2 3 := fun t => c5792 h t _x29 _x38 _x23
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c12 h h1 t)
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h4 : ¬ p false 1 4 := fun t => c396 h _x5 _x1 t _x13 h3 _x21
  have h5 : ¬ p false 4 5 := fun t => c418 h _x5 _x1 h0 h3 _x13 t
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c9 h h4 t)
  have h7 : p true 4 5 := Classical.byContradiction (fun t => c19 h h5 t)
  have h8 : p true 0 1 := Classical.byContradiction (fun t => c3659 h t h2 h7 h6 _x37 _x31 _x41 _x32 _x29 _x42 _x36 _x35 _x28)
  exact c57 h _x23 h8 h6 h7 _x38 h2
theorem c5925 (_x31 : p true 1 5) (_x4 : p false 0 4) (_x21 : p false 5 6) (_x5 : p false 0 5) (_x1 : p false 0 1) (_x13 : p false 2 4) (_x37 : p true 3 4) (_x23 : p true 0 2) (_x38 : p true 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 2 3 := fun t => c5792 h t _x29 _x38 _x23
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c12 h h0 t)
  have h2 : ¬ p true 1 6 := fun t => c327 h _x27 _x23 h1 _x38 _x31 t
  have h3 : ¬ p true 5 6 := fun t => c323 h _x27 _x23 h1 _x29 _x31 t
  have h4 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h2)
  have h5 : ¬ p false 2 5 := fun t => c426 h _x4 _x1 h4 _x21 t _x13
  have h6 : ¬ p false 1 2 := fun t => c476 h _x5 _x4 _x13 t h4 _x21
  have h7 : p true 2 5 := Classical.byContradiction (fun t => c14 h h5 t)
  have h8 : p true 1 2 := Classical.byContradiction (fun t => c7 h h6 t)
  have h9 : ¬ p true 4 6 := fun t => c647 h _x27 _x23 h7 _x38 _x37 t
  have h10 : ¬ p true 3 6 := fun t => c331 h _x27 _x23 h7 _x31 _x29 t
  have h11 : p true 2 6 := Classical.byContradiction (fun t => c5924 h t h9 h8 h7 h3 h2 _x31 _x21 _x5 _x1 _x13 _x37 _x23 _x38 _x29)
  have h12 : ¬ p true 0 1 := fun t => c291 h _x27 t _x31 _x38 h1 h11
  have h13 : ¬ p true 0 5 := fun t => c373 h _x27 t _x31 _x29 h1 h11
  have h14 : ¬ p true 0 3 := fun t => c363 h _x27 t _x38 _x31 h8 h11
  exact c3149 h h13 h14 h12 h2 _x37 _x31 h3 h10 h9 h7 _x29
theorem c5926 (_x11 : p false 1 6) (_x8 : ¬ p false 1 3) (_x18 : p false 3 6) (_x7 : ¬ p false 1 2) (_x28 : p true 1 2) (_x22 : ¬ p true 0 1) (_x10 : p false 1 5) (_x25 : ¬ p true 0 4) (_x21 : p false 5 6) (_x1 : p false 0 1) (_x13 : p false 2 4) (_x16 : ¬ p false 3 4) (_x23 : p true 0 2) (_x17 : ¬ p false 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h1 : ¬ p true 4 6 := fun t => c191 h _x27 _x23 _x28 _x29 h0 t
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h1)
  have h3 : ¬ p false 0 2 := fun t => c416 h t _x1 _x10 _x21 h2 _x13
  have h4 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h5 : ¬ p false 2 6 := fun t => c414 h h4 _x1 _x10 _x21 t _x13
  have h6 : p true 2 6 := Classical.byContradiction (fun t => c15 h h5 t)
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h8 : ¬ p true 0 5 := fun t => c379 h _x27 t h7 _x29 _x28 h6
  have h9 : ¬ p true 5 6 := fun t => c311 h _x27 _x23 _x28 _x29 h7 t
  have h10 : ¬ p false 2 5 := fun t => c426 h h4 _x1 _x11 _x21 t _x13
  have h11 : p true 2 5 := Classical.byContradiction (fun t => c14 h h10 t)
  have h12 : p false 0 3 := Classical.byContradiction (fun t => c1426 h h3 _x7 h10 h5 t _x8 _x16 _x17)
  have h13 : ¬ p true 1 6 := fun t => c335 h _x27 _x23 h11 h7 _x29 t
  have h14 : ¬ p false 4 5 := fun t => c580 h h4 h12 _x18 _x11 _x10 t
  have h15 : ¬ p false 1 4 := fun t => c584 h h4 h12 _x18 _x21 _x10 t
  have h16 : p true 4 5 := Classical.byContradiction (fun t => c19 h h14 t)
  have h17 : p true 1 4 := Classical.byContradiction (fun t => c9 h h15 t)
  have h18 : ¬ p true 3 6 := fun t => c651 h _x27 _x23 h11 h16 h0 t
  exact c3325 h h8 _x25 _x22 h18 h16 h1 h17 h9 h7 h13 _x28
theorem c5927 (_x28 : p true 1 2) (_x5 : p false 0 5) (_x34 : ¬ p true 2 4) (_x16 : ¬ p false 3 4) (_x23 : p true 0 2) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h1 : ¬ p true 0 4 := fun t => c5923 h t _x5 _x34 _x16 _x23 _x17 _x6 _x29
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h1)
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h4 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h5 : p false 0 1 := Classical.byContradiction (fun t => c5913 h t _x34 _x16 _x23 _x17 _x6 _x29)
  have h6 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h7 : p false 5 6 := Classical.byContradiction (fun t => c5920 h t _x5 _x34 _x16 _x23 _x17 _x6 _x29)
  have h8 : ¬ p true 1 5 := fun t => c5925 h t h2 h7 _x5 h5 h6 h4 _x23 h3 h0 _x29
  have h9 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h8)
  have h10 : ¬ p false 2 6 := fun t => c414 h h2 h5 h9 h7 t h6
  have h11 : p true 2 6 := Classical.byContradiction (fun t => c15 h h10 t)
  have h12 : ¬ p true 0 1 := fun t => c5884 h h11 h2 h4 _x5 _x23 h3 t h0 _x29
  have h13 : ¬ p false 2 3 := fun t => c5792 h t _x29 h3 _x23
  have h14 : p true 2 3 := Classical.byContradiction (fun t => c12 h h13 t)
  have h15 : ¬ p true 5 6 := fun t => c311 h h0 _x23 _x28 _x29 h3 t
  have h16 : ¬ p true 4 6 := fun t => c191 h h0 _x23 _x28 _x29 h4 t
  have h17 : ¬ p true 0 5 := fun t => c379 h h0 t h3 _x29 _x28 h11
  have h18 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h16)
  have h19 : ¬ p false 1 2 := fun t => c384 h _x5 h5 t h6 h18 h7
  have h20 : ¬ p false 0 2 := fun t => c416 h t h5 h9 h7 h18 h6
  have h21 : p false 3 6 := Classical.byContradiction (fun t => c5915 h h7 t _x5 h20 _x34 _x16 _x23 _x17 _x6 _x29)
  have h22 : ¬ p false 1 3 := fun t => c608 h _x5 h2 h18 h21 t h9
  have h23 : ¬ p false 1 6 := fun t => c5926 h t h22 h21 h19 _x28 h12 h9 h1 h7 h5 h6 _x16 _x23 _x17 h0 _x29
  have h24 : p true 1 6 := Classical.byContradiction (fun t => c11 h h23 t)
  have h25 : ¬ p true 1 4 := fun t => c207 h h0 _x23 h14 h4 t h24
  have h26 : ¬ p true 2 5 := fun t => c335 h h0 _x23 t h3 _x29 h24
  exact c1805 h h1 h25 _x34 h16 h17 h8 h26 h15
theorem c5928 (_x5 : p false 0 5) (_x34 : ¬ p true 2 4) (_x16 : ¬ p false 3 4) (_x23 : p true 0 2) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c5913 h t _x34 _x16 _x23 _x17 _x6 _x29)
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h2 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h4 : ¬ p false 2 3 := fun t => c5792 h t _x29 h3 _x23
  have h5 : p true 2 3 := Classical.byContradiction (fun t => c12 h h4 t)
  have h6 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h7 : p false 5 6 := Classical.byContradiction (fun t => c5920 h t _x5 _x34 _x16 _x23 _x17 _x6 _x29)
  have h8 : ¬ p true 0 4 := fun t => c5923 h t _x5 _x34 _x16 _x23 _x17 _x6 _x29
  have h9 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h8)
  have h10 : ¬ p true 1 5 := fun t => c5925 h t h9 h7 _x5 h0 h1 h2 _x23 h3 h6 _x29
  have h11 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h10)
  have h12 : ¬ p false 2 6 := fun t => c414 h h9 h0 h11 h7 t h1
  have h13 : ¬ p true 1 2 := fun t => c5927 h t _x5 _x34 _x16 _x23 _x17 _x6 _x29
  have h14 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h13)
  have h15 : ¬ p false 4 6 := fun t => c384 h _x5 h0 h14 h1 t h7
  have h16 : ¬ p false 1 6 := fun t => c476 h _x5 h9 h1 h14 t h7
  have h17 : p true 4 6 := Classical.byContradiction (fun t => c20 h h15 t)
  have h18 : p false 1 3 := Classical.byContradiction (fun t => c1716 h t h4 _x16 _x17 _x6 h16 h12 h15)
  have h19 : p false 0 3 := Classical.byContradiction (fun t => c1721 h t h4 _x16 _x17 _x6 h16 h12 h15)
  have h20 : ¬ p true 4 5 := fun t => c627 h h6 _x23 h5 h3 t h17
  have h21 : ¬ p false 4 5 := fun t => c106 h _x5 h19 h18 h14 h1 t
  exact c19 h h21 h20
theorem c5929 (_x32 : p true 1 6) (_x7 : p false 1 2) (_x10 : p false 1 5) (_x34 : ¬ p true 2 4) (_x16 : ¬ p false 3 4) (_x23 : p true 0 2) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 0 5 := fun t => c5928 h t _x34 _x16 _x23 _x17 _x6 _x29
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c5 h h0 t)
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c5913 h t _x34 _x16 _x23 _x17 _x6 _x29)
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h4 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h6 : ¬ p false 2 3 := fun t => c5792 h t _x29 h5 _x23
  have h7 : p true 2 3 := Classical.byContradiction (fun t => c12 h h6 t)
  have h8 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h9 : ¬ p true 1 4 := fun t => c207 h h8 _x23 h7 h4 t _x32
  have h10 : ¬ p true 5 6 := fun t => c325 h h1 _x23 h7 _x29 _x32 t
  have h11 : ¬ p true 4 5 := fun t => c621 h h8 h1 t h4 _x29 _x32
  have h12 : ¬ p true 2 6 := fun t => c339 h h1 _x23 t _x32 _x29 h5
  have h13 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h9)
  have h14 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h10)
  have h15 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h11)
  have h16 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h12)
  have h17 : ¬ p false 0 2 := fun t => c400 h t h2 h13 h15 h14 h16
  have h18 : ¬ p false 0 4 := fun t => c414 h t h2 _x10 h14 h16 h3
  exact c5892 h h15 h17 h18 h2 h14 h3 _x7 h16 _x16 h6 _x23 _x17 _x6
theorem c5930 (_x4 : ¬ p false 0 4) (_x21 : p false 5 6) (_x7 : p false 1 2) (_x31 : ¬ p true 1 5) (_x34 : ¬ p true 2 4) (_x16 : ¬ p false 3 4) (_x23 : p true 0 2) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h1 : ¬ p true 1 6 := fun t => c5929 h t _x7 h0 _x34 _x16 _x23 _x17 _x6 _x29
  have h2 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h1)
  have h3 : ¬ p false 0 5 := fun t => c5928 h t _x34 _x16 _x23 _x17 _x6 _x29
  have h4 : p false 0 1 := Classical.byContradiction (fun t => c5913 h t _x34 _x16 _x23 _x17 _x6 _x29)
  have h5 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h7 : ¬ p false 2 3 := fun t => c5792 h t _x29 h6 _x23
  have h8 : p true 2 3 := Classical.byContradiction (fun t => c12 h h7 t)
  have h9 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h10 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h11 : p true 2 6 := Classical.byContradiction (fun t => c5895 h h4 h10 h5 _x7 _x31 t _x16 _x23 _x17 _x6 _x29)
  have h12 : ¬ p true 4 5 := fun t => c725 h h9 h10 t h6 h8 h11
  have h13 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h12)
  have h14 : ¬ p false 0 2 := fun t => c428 h t h4 h2 _x21 h13 h5
  exact c5891 h h3 h13 h14 _x4 _x21 h5 _x7 _x16 h7 _x17 _x6
theorem c5931 (_x21 : p false 5 6) (_x28 : ¬ p true 1 2) (_x31 : ¬ p true 1 5) (_x34 : ¬ p true 2 4) (_x16 : ¬ p false 3 4) (_x23 : p true 0 2) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h1 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h2 : ¬ p true 1 6 := fun t => c5929 h t h1 h0 _x34 _x16 _x23 _x17 _x6 _x29
  have h3 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h2)
  have h4 : ¬ p false 0 5 := fun t => c5928 h t _x34 _x16 _x23 _x17 _x6 _x29
  have h5 : p true 0 5 := Classical.byContradiction (fun t => c5 h h4 t)
  have h6 : p false 0 1 := Classical.byContradiction (fun t => c5913 h t _x34 _x16 _x23 _x17 _x6 _x29)
  have h7 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h8 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h9 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h10 : ¬ p false 2 3 := fun t => c5792 h t _x29 h9 _x23
  have h11 : p true 2 3 := Classical.byContradiction (fun t => c12 h h10 t)
  have h12 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h13 : p false 0 4 := Classical.byContradiction (fun t => c5930 h t _x21 h1 _x31 _x34 _x16 _x23 _x17 _x6 _x29)
  have h14 : ¬ p false 2 6 := fun t => c414 h h13 h6 h0 _x21 t h7
  have h15 : ¬ p false 2 5 := fun t => c426 h h13 h6 h3 _x21 t h7
  have h16 : p true 2 6 := Classical.byContradiction (fun t => c15 h h14 t)
  have h17 : p true 2 5 := Classical.byContradiction (fun t => c14 h h15 t)
  have h18 : ¬ p true 0 1 := fun t => c279 h h12 t _x29 h9 h17 h16
  have h19 : ¬ p true 4 5 := fun t => c741 h h12 h5 t h8 h11 h16
  have h20 : ¬ p true 4 6 := fun t => c663 h h5 _x23 h16 t h8 h9
  have h21 : ¬ p true 0 4 := fun t => c719 h h12 t h8 h9 h17 h16
  exact c1299 h h18 _x28 _x31 h2 h21 _x34 h19 h20
theorem c5932 (_x36 : p true 2 6) (_x40 : ¬ p true 4 5) (_x42 : p true 5 6) (_x32 : ¬ p true 1 6) (_x28 : ¬ p true 1 2) (_x31 : ¬ p true 1 5) (_x26 : p true 0 5) (_x34 : ¬ p true 2 4) (_x37 : p true 3 4) (_x23 : p true 0 2) (_x38 : p true 3 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 2 3 := fun t => c5792 h t _x29 _x38 _x23
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c12 h h0 t)
  have h2 : ¬ p true 4 6 := fun t => c625 h _x26 _x23 h1 _x37 t _x42
  have h3 : ¬ p true 0 1 := fun t => c277 h _x26 t _x29 h1 _x36 _x42
  have h4 : ¬ p true 0 4 := fun t => c667 h t _x23 _x36 _x42 _x38 _x37
  exact c1299 h h3 _x28 _x31 _x32 h4 _x34 _x40 h2
theorem c5933 (_x28 : ¬ p true 1 2) (_x31 : ¬ p true 1 5) (_x34 : ¬ p true 2 4) (_x16 : ¬ p false 3 4) (_x23 : p true 0 2) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h1 : ¬ p false 0 5 := fun t => c5928 h t _x34 _x16 _x23 _x17 _x6 _x29
  have h2 : p true 0 5 := Classical.byContradiction (fun t => c5 h h1 t)
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c5913 h t _x34 _x16 _x23 _x17 _x6 _x29)
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h5 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h7 : ¬ p false 2 3 := fun t => c5792 h t _x29 h6 _x23
  have h8 : p true 2 3 := Classical.byContradiction (fun t => c12 h h7 t)
  have h9 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h10 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h11 : ¬ p true 1 6 := fun t => c5929 h t h10 h0 _x34 _x16 _x23 _x17 _x6 _x29
  have h12 : ¬ p false 5 6 := fun t => c5931 h t _x28 _x31 _x34 _x16 _x23 _x17 _x6 _x29
  have h13 : p true 5 6 := Classical.byContradiction (fun t => c21 h h12 t)
  have h14 : ¬ p true 4 5 := fun t => c623 h h9 _x23 h8 h5 t h13
  have h15 : ¬ p true 4 6 := fun t => c625 h h2 _x23 h8 h5 t h13
  have h16 : ¬ p true 2 6 := fun t => c5932 h t h14 h13 h11 _x28 _x31 h2 _x34 h5 _x23 h6 _x29
  have h17 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h16)
  have h18 : ¬ p true 0 4 := fun t => c5895 h h3 t h4 h10 _x31 h16 _x16 _x23 _x17 _x6 _x29
  have h19 : ¬ p true 0 1 := fun t => c5888 h h18 h4 t h10 h0 h17 _x16 _x23 _x17 _x6 _x29
  exact c1299 h h19 _x28 _x31 h11 h18 _x34 h14 h15
theorem c5934 (_x31 : ¬ p true 1 5) (_x34 : ¬ p true 2 4) (_x16 : ¬ p false 3 4) (_x23 : p true 0 2) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 0 5 := fun t => c5928 h t _x34 _x16 _x23 _x17 _x6 _x29
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c5 h h0 t)
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c5913 h t _x34 _x16 _x23 _x17 _x6 _x29)
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h4 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h6 : ¬ p false 2 3 := fun t => c5792 h t _x29 h5 _x23
  have h7 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h8 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h9 : p true 1 2 := Classical.byContradiction (fun t => c5933 h t _x31 _x34 _x16 _x23 _x17 _x6 _x29)
  have h10 : ¬ p true 5 6 := fun t => c311 h h7 _x23 h9 _x29 h5 t
  have h11 : ¬ p true 4 6 := fun t => c191 h h7 _x23 h9 _x29 h4 t
  have h12 : ¬ p true 2 6 := fun t => c379 h h7 h1 h5 _x29 h9 t
  have h13 : ¬ p true 4 5 := fun t => c71 h h1 _x23 h9 _x29 h4 t
  have h14 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h10)
  have h15 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h11)
  have h16 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h12)
  have h17 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h13)
  have h18 : ¬ p false 0 2 := fun t => c416 h t h2 h8 h14 h15 h3
  have h19 : ¬ p false 0 4 := fun t => c414 h t h2 h8 h14 h16 h3
  have h20 : p false 1 3 := Classical.byContradiction (fun t => c966 h h18 h19 h0 _x6 t h6 _x16 _x17)
  have h21 : p false 3 6 := Classical.byContradiction (fun t => c962 h h18 h19 h0 _x6 h6 _x16 _x17 t)
  exact c818 h h8 h20 h21 h16 h3 h17
theorem c5935 (_x28 : p true 1 2) (_x31 : p true 1 5) (_x26 : p true 0 5) (_x34 : ¬ p true 2 4) (_x37 : p true 3 4) (_x23 : p true 0 2) (_x38 : p true 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 2 3 := fun t => c5792 h t _x29 _x38 _x23
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c12 h h0 t)
  have h2 : ¬ p true 1 4 := fun t => c87 h _x26 _x23 h1 _x37 t _x31
  have h3 : ¬ p true 2 6 := fun t => c373 h _x27 _x26 _x31 _x29 h1 t
  have h4 : ¬ p true 5 6 := fun t => c323 h _x27 _x23 h1 _x29 _x31 t
  have h5 : ¬ p true 1 6 := fun t => c327 h _x27 _x23 h1 _x38 _x31 t
  have h6 : ¬ p true 3 6 := fun t => c315 h _x27 _x23 _x28 _x31 _x38 t
  have h7 : ¬ p true 0 4 := fun t => c79 h t _x23 _x28 _x31 _x38 _x37
  have h8 : ¬ p true 4 5 := fun t => c71 h _x26 _x23 _x28 _x29 _x37 t
  exact c1852 h h7 h2 _x34 h8 h5 h3 h6 h4
theorem c5936 (_x19 : p false 4 5) (_x7 : p false 1 2) (_x15 : p false 2 6) (_x21 : p false 5 6) (_x11 : p false 1 6) (_x1 : p false 0 1) (_x13 : p false 2 4) (_x16 : ¬ p false 3 4) (_x12 : ¬ p false 2 3) (_x23 : p true 0 2) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) : False := by
  have h0 : ¬ p false 0 2 := fun t => c428 h t _x1 _x11 _x21 _x19 _x13
  have h1 : ¬ p false 0 4 := fun t => c392 h t _x1 _x7 _x15 _x21 _x19
  exact c5892 h _x19 h0 h1 _x1 _x21 _x13 _x7 _x15 _x16 _x12 _x23 _x17 _x6
theorem c5937 (_x34 : ¬ p true 2 4) (_x16 : ¬ p false 3 4) (_x23 : p true 0 2) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : ¬ p false 2 3 := fun t => c5792 h t _x29 h1 _x23
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c12 h h2 t)
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h5 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h6 : p false 0 1 := Classical.byContradiction (fun t => c5913 h t _x34 _x16 _x23 _x17 _x6 _x29)
  have h7 : ¬ p false 0 5 := fun t => c5928 h t _x34 _x16 _x23 _x17 _x6 _x29
  have h8 : p true 0 5 := Classical.byContradiction (fun t => c5 h h7 t)
  have h9 : p true 1 5 := Classical.byContradiction (fun t => c5934 h t _x34 _x16 _x23 _x17 _x6 _x29)
  have h10 : ¬ p true 1 6 := fun t => c327 h h4 _x23 h3 h1 h9 t
  have h11 : ¬ p true 5 6 := fun t => c323 h h4 _x23 h3 _x29 h9 t
  have h12 : ¬ p true 2 6 := fun t => c373 h h4 h8 h9 _x29 h3 t
  have h13 : ¬ p true 1 4 := fun t => c87 h h8 _x23 h3 h0 t h9
  have h14 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h10)
  have h15 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h11)
  have h16 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h12)
  have h17 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h13)
  have h18 : ¬ p true 1 2 := fun t => c5935 h t h9 h8 _x34 h0 _x23 h1 h4 _x29
  have h19 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h18)
  have h20 : ¬ p false 4 5 := fun t => c5936 h t h19 h16 h15 h14 h6 h5 _x16 h2 _x23 _x17 _x6
  have h21 : p true 4 5 := Classical.byContradiction (fun t => c19 h h20 t)
  have h22 : ¬ p true 0 4 := fun t => c85 h t _x23 h3 _x29 h9 h21
  have h23 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h22)
  have h24 : ¬ p false 1 5 := fun t => c414 h h23 h6 t h15 h16 h5
  have h25 : ¬ p false 2 5 := fun t => c426 h h23 h6 h14 h15 t h5
  have h26 : p true 2 5 := Classical.byContradiction (fun t => c14 h h25 t)
  have h27 : ¬ p true 3 6 := fun t => c331 h h4 _x23 h26 h9 _x29 t
  have h28 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h27)
  have h29 : ¬ p false 0 3 := fun t => c248 h h23 t h28 h16 h19 h17
  have h30 : ¬ p false 1 3 := fun t => c162 h h23 h6 t h28 h16 h5
  exact c1686 h h29 h30 h2 _x16 h7 h24 h25 h20
theorem c5938 (_x13 : p false 2 4) (_x36 : ¬ p true 2 6) (_x41 : ¬ p true 4 6) (_x39 : ¬ p true 3 6) (_x40 : p true 4 5) (_x28 : ¬ p true 1 2) (_x42 : ¬ p true 5 6) (_x34 : p true 2 4) (_x23 : p true 0 2) (_x38 : p true 3 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h1 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h2 : ¬ p true 0 1 := fun t => c45 h _x23 t _x29 _x38 _x40 _x34
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h2)
  have h4 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h5 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h6 : ¬ p false 0 3 := fun t => c148 h t h3 h4 _x13 h0 h1
  have h7 : ¬ p false 0 5 := fun t => c384 h t h3 h4 _x13 h0 h5
  have h8 : p true 0 3 := Classical.byContradiction (fun t => c3 h h6 t)
  have h9 : p true 0 5 := Classical.byContradiction (fun t => c5 h h7 t)
  have h10 : ¬ p true 1 5 := fun t => c97 h h8 _x23 _x34 _x40 t _x29
  have h11 : ¬ p true 1 4 := fun t => c91 h h9 _x23 _x34 t _x29 _x38
  exact c1397 h h2 _x28 h11 h10 _x36 _x39 _x41 _x42
theorem c5939 (_x31 : ¬ p true 1 5) (_x13 : ¬ p false 2 4) (_x36 : ¬ p true 2 6) (_x41 : ¬ p true 4 6) (_x39 : ¬ p true 3 6) (_x22 : ¬ p true 0 1) (_x28 : ¬ p true 1 2) (_x42 : ¬ p true 5 6) (_x34 : p true 2 4) (_x23 : p true 0 2) (_x17 : ¬ p false 3 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h2 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h4 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h6 : ¬ p false 2 3 := fun t => c5792 h t _x29 h5 _x23
  have h7 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h8 : p true 1 4 := Classical.byContradiction (fun t => c1397 h _x22 _x28 t _x31 _x36 _x39 _x41 _x42)
  have h9 : ¬ p true 0 5 := fun t => c91 h t _x23 _x34 h8 _x29 h5
  have h10 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h9)
  have h11 : ¬ p false 4 5 := fun t => c390 h h10 h3 h4 h0 h1 t
  have h12 : ¬ p false 0 4 := fun t => c488 h h10 t h1 h0 h4 h7
  have h13 : ¬ p false 0 3 := fun t => c368 h h10 t h2 h0 h4 h7
  have h14 : p true 0 4 := Classical.byContradiction (fun t => c4 h h12 t)
  have h15 : ¬ p true 2 5 := fun t => c103 h h14 _x23 t h5 _x29 h8
  have h16 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h15)
  have h17 : ¬ p false 1 3 := fun t => c282 h h10 h3 t h2 h0 h16
  have h18 : ¬ p false 1 4 := fun t => c402 h h10 h3 t h1 h0 h16
  exact c1636 h h13 h17 h6 _x17 h12 h18 _x13 h11
theorem c5940 (_x36 : ¬ p true 2 6) (_x41 : ¬ p true 4 6) (_x39 : ¬ p true 3 6) (_x40 : p true 4 5) (_x28 : ¬ p true 1 2) (_x42 : ¬ p true 5 6) (_x32 : ¬ p true 1 6) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x23 : p true 0 2) (_x17 : ¬ p false 3 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : ¬ p true 0 1 := fun t => c45 h _x23 t _x29 h0 _x40 _x34
  have h2 : ¬ p false 2 3 := fun t => c5792 h t _x29 h0 _x23
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c12 h h2 t)
  have h4 : ¬ p false 2 4 := fun t => c5938 h t _x36 _x41 _x39 _x40 _x28 _x42 _x34 _x23 h0 _x29
  have h5 : p true 1 5 := Classical.byContradiction (fun t => c5939 h t h4 _x36 _x41 _x39 h1 _x28 _x42 _x34 _x23 _x17 _x29)
  have h6 : ¬ p true 0 5 := fun t => c95 h t _x23 _x34 _x37 _x29 h5
  have h7 : ¬ p true 0 3 := fun t => c97 h t _x23 _x34 _x40 h5 _x29
  exact c3156 h h6 h7 h1 _x42 h3 _x32 h5 _x40 _x36 _x41 _x29
theorem c5941 (_x40 : p true 4 5) (_x28 : ¬ p true 1 2) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x23 : p true 0 2) (_x17 : ¬ p false 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : ¬ p true 5 6 := fun t => c635 h _x27 _x23 _x34 _x37 h0 t
  have h2 : ¬ p true 1 6 := fun t => c215 h _x27 _x23 _x34 _x37 _x29 t
  have h3 : ¬ p false 2 3 := fun t => c5792 h t _x29 h0 _x23
  have h4 : p true 2 3 := Classical.byContradiction (fun t => c12 h h3 t)
  have h5 : ¬ p true 0 1 := fun t => c45 h _x23 t _x29 h0 _x40 _x34
  have h6 : ¬ p true 3 6 := fun t => c639 h _x27 _x23 _x34 _x40 h0 t
  have h7 : ¬ p true 4 6 := fun t => c627 h _x27 _x23 h4 h0 _x40 t
  have h8 : p true 2 6 := Classical.byContradiction (fun t => c5940 h t h7 h6 _x40 _x28 h1 h2 _x34 _x37 _x23 _x17 _x29)
  have h9 : ¬ p true 0 5 := fun t => c737 h _x27 t h0 _x37 _x34 h8
  exact c4063 h _x40 h2 h6 h5 h9 h8 _x34 h0 h4 h7 h1 _x27
theorem c5942 (_x24 : ¬ p true 0 3) (_x41 : ¬ p true 4 6) (_x39 : ¬ p true 3 6) (_x36 : p true 2 6) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x23 : p true 0 2) (_x38 : p true 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 5 := fun t => c737 h _x27 t _x38 _x37 _x34 _x36
  have h1 : ¬ p true 0 1 := fun t => c159 h _x27 t _x29 _x37 _x34 _x36
  have h2 : ¬ p true 5 6 := fun t => c635 h _x27 _x23 _x34 _x37 _x38 t
  have h3 : ¬ p true 1 6 := fun t => c215 h _x27 _x23 _x34 _x37 _x29 t
  have h4 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h5 : p true 0 4 := Classical.byContradiction (fun t => c1143 h h1 _x24 t h0 h3 _x39 _x41 h2)
  exact c5811 h _x34 h4 h3 h5 _x37 _x27 _x29 _x23 _x38
theorem c5943 (_x41 : ¬ p true 4 6) (_x39 : ¬ p true 3 6) (_x36 : p true 2 6) (_x28 : ¬ p true 1 2) (_x34 : p true 2 4) (_x16 : ¬ p false 3 4) (_x23 : p true 0 2) (_x17 : ¬ p false 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h3 : ¬ p true 0 5 := fun t => c737 h _x27 t h1 h2 _x34 _x36
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h5 : ¬ p true 0 1 := fun t => c159 h _x27 t _x29 h2 _x34 _x36
  have h6 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h5)
  have h7 : ¬ p true 4 5 := fun t => c5941 h t _x28 _x34 h2 _x23 _x17 _x27 _x29
  have h8 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h7)
  have h9 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h10 : ¬ p true 5 6 := fun t => c635 h _x27 _x23 _x34 h2 h1 t
  have h11 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h10)
  have h12 : ¬ p true 1 6 := fun t => c215 h _x27 _x23 _x34 h2 _x29 t
  have h13 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h12)
  have h14 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h15 : ¬ p false 2 4 := fun t => c384 h h4 h6 h9 t h14 h11
  have h16 : ¬ p false 2 6 := fun t => c390 h h4 h6 h9 t h14 h8
  have h17 : ¬ p false 0 2 := fun t => c438 h h4 t h9 h13 h14 h8
  have h18 : ¬ p false 1 3 := fun t => c510 h h4 h6 t h0 h14 h8
  have h19 : p true 0 3 := Classical.byContradiction (fun t => c5942 h t _x41 _x39 _x36 _x34 h2 _x23 h1 _x27 _x29)
  have h20 : ¬ p true 1 4 := fun t => c231 h _x27 h19 _x29 t _x34 _x36
  have h21 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h20)
  have h22 : p true 2 5 := Classical.byContradiction (fun t => c1349 h h5 _x28 h20 h12 h3 t h7 h10)
  have h23 : ¬ p false 0 3 := fun t => c578 h h4 t h0 h13 h21 h8
  have h24 : ¬ p true 0 4 := fun t => c719 h _x27 t h2 h1 h22 _x36
  have h25 : p false 2 5 := Classical.byContradiction (fun t => c1421 h h17 h15 t h16 h23 h18 _x16 _x17)
  have h26 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h24)
  exact c486 h h4 h26 h14 h13 h9 h25
theorem c5944 (_x41 : p true 4 6) (_x26 : ¬ p true 0 5) (_x22 : ¬ p true 0 1) (_x40 : ¬ p true 4 5) (_x28 : ¬ p true 1 2) (_x42 : ¬ p true 5 6) (_x32 : ¬ p true 1 6) (_x37 : p true 3 4) (_x23 : p true 0 2) (_x38 : p true 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 2 3 := fun t => c5792 h t _x29 _x38 _x23
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c12 h h0 t)
  have h2 : ¬ p true 1 4 := fun t => c203 h _x27 _x23 h1 _x29 t _x41
  have h3 : ¬ p true 2 5 := fun t => c647 h _x27 _x23 t _x38 _x37 _x41
  exact c1349 h _x22 _x28 h2 _x32 _x26 h3 _x40 _x42
theorem c5945 (_x3 : ¬ p false 0 3) (_x4 : p false 0 4) (_x9 : p false 1 4) (_x20 : p false 4 6) (_x5 : p false 0 5) (_x1 : p false 0 1) (_x19 : p false 4 5) (_x7 : p false 1 2) (_x21 : p false 5 6) (_x11 : p false 1 6) (_x16 : ¬ p false 3 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : ¬ p false 2 5 := fun t => c388 h _x4 _x1 _x7 t _x21 _x20
  have h1 : ¬ p false 0 2 := fun t => c438 h _x5 t _x7 _x11 _x20 _x19
  have h2 : ¬ p false 2 6 := fun t => c390 h _x5 _x1 _x7 t _x20 _x19
  have h3 : ¬ p false 2 4 := fun t => c384 h _x5 _x1 _x7 t _x20 _x21
  have h4 : p false 3 6 := Classical.byContradiction (fun t => c5516 h _x4 h1 _x11 _x3 _x5 _x17 _x9 t _x16 _x20 _x21 _x7)
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c1421 h h1 h3 h0 h2 _x3 t _x16 _x17)
  exact c510 h _x5 _x1 h5 h4 _x20 _x19
theorem c5946 (_x36 : p true 2 6) (_x28 : ¬ p true 1 2) (_x34 : p true 2 4) (_x16 : ¬ p false 3 4) (_x23 : p true 0 2) (_x17 : ¬ p false 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h1 : ¬ p true 4 5 := fun t => c5941 h t _x28 _x34 h0 _x23 _x17 _x27 _x29
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h1)
  have h3 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h5 : ¬ p true 5 6 := fun t => c635 h _x27 _x23 _x34 h0 h4 t
  have h6 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h5)
  have h7 : ¬ p true 1 6 := fun t => c215 h _x27 _x23 _x34 h0 _x29 t
  have h8 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h7)
  have h9 : ¬ p true 0 1 := fun t => c159 h _x27 t _x29 h0 _x34 _x36
  have h10 : ¬ p true 0 5 := fun t => c737 h _x27 t h4 h0 _x34 _x36
  have h11 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h9)
  have h12 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h10)
  have h13 : ¬ p true 4 6 := fun t => c5944 h t h10 h9 h1 _x28 h5 h7 h0 _x23 h4 _x27 _x29
  have h14 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h13)
  have h15 : p true 3 6 := Classical.byContradiction (fun t => c5943 h h13 t _x36 _x28 _x34 _x16 _x23 _x17 _x27 _x29)
  have h16 : ¬ p false 2 4 := fun t => c384 h h12 h11 h3 t h14 h6
  have h17 : ¬ p false 2 6 := fun t => c390 h h12 h11 h3 t h14 h2
  have h18 : ¬ p false 0 2 := fun t => c438 h h12 t h3 h8 h14 h2
  have h19 : ¬ p true 1 4 := fun t => c211 h _x27 _x23 _x34 t _x29 h15
  have h20 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h19)
  have h21 : ¬ p true 0 4 := fun t => c5803 h _x36 h15 h1 h5 _x34 h19 h7 t h0 _x27 _x29 h4
  have h22 : p true 2 5 := Classical.byContradiction (fun t => c1349 h h9 _x28 h19 h7 h10 t h1 h5)
  have h23 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h21)
  have h24 : ¬ p true 1 5 := fun t => c331 h _x27 _x23 h22 t _x29 h15
  have h25 : ¬ p false 2 5 := fun t => c388 h h23 h11 h3 t h6 h14
  have h26 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h24)
  have h27 : p false 0 3 := Classical.byContradiction (fun t => c5945 h t h23 h20 h14 h12 h11 h2 h3 h6 h8 _x16 _x17)
  have h28 : ¬ p false 1 3 := fun t => c552 h h12 h27 t h20 h14 h6
  have h29 : ¬ p false 3 6 := fun t => c580 h h23 h27 t h8 h26 h2
  exact c1417 h h18 h16 h25 h17 h28 _x16 _x17 h29
theorem c5947 (_x20 : p false 4 6) (_x5 : p false 0 5) (_x28 : ¬ p true 1 2) (_x16 : ¬ p false 3 4) (_x23 : p true 0 2) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c5937 h t _x16 _x23 _x17 _x6 _x29)
  have h2 : ¬ p true 2 6 := fun t => c5946 h t _x28 h1 _x16 _x23 _x17 h0 _x29
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h2)
  have h4 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h5 : ¬ p true 4 5 := fun t => c5941 h t _x28 h1 h4 _x23 _x17 h0 _x29
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h5)
  have h7 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h8 : ¬ p true 1 6 := fun t => c215 h h0 _x23 h1 h4 _x29 t
  have h9 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h8)
  have h10 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h11 : ¬ p false 2 3 := fun t => c5792 h t _x29 h10 _x23
  have h12 : ¬ p false 0 1 := fun t => c390 h _x5 t h7 h3 _x20 h6
  have h13 : ¬ p false 0 2 := fun t => c438 h _x5 t h7 h9 _x20 h6
  have h14 : p true 0 1 := Classical.byContradiction (fun t => c1 h h12 t)
  have h15 : ¬ p true 1 5 := fun t => c65 h _x23 h14 t h10 h4 h1
  have h16 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h15)
  have h17 : p false 3 6 := Classical.byContradiction (fun t => c5907 h t _x20 _x5 h2 h16 h13 h12 _x16 _x23 _x17 _x6 _x29)
  have h18 : ¬ p false 0 4 := fun t => c488 h _x5 t _x20 h3 h7 h16
  have h19 : p true 0 4 := Classical.byContradiction (fun t => c4 h h18 t)
  have h20 : p false 1 3 := Classical.byContradiction (fun t => c981 h h12 h13 h18 _x6 t h11 _x16 _x17)
  have h21 : ¬ p true 2 5 := fun t => c43 h h19 h14 _x29 h10 t h1
  have h22 : ¬ p false 2 5 := fun t => c772 h h20 h7 t h6 _x20 h17
  exact c14 h h22 h21
theorem c5948 (_x26 : ¬ p true 0 5) (_x28 : ¬ p true 1 2) (_x16 : ¬ p false 3 4) (_x23 : p true 0 2) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c5937 h t _x16 _x23 _x17 _x6 _x29)
  have h3 : ¬ p true 4 5 := fun t => c5941 h t _x28 h2 h1 _x23 _x17 h0 _x29
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h5 : ¬ p true 5 6 := fun t => c635 h h0 _x23 h2 h1 h4 t
  have h6 : ¬ p true 1 6 := fun t => c215 h h0 _x23 h2 h1 _x29 t
  have h7 : ¬ p false 2 3 := fun t => c5792 h t _x29 h4 _x23
  have h8 : p true 2 3 := Classical.byContradiction (fun t => c12 h h7 t)
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h10 : ¬ p false 4 6 := fun t => c5947 h t h9 _x28 _x16 _x23 _x17 _x6 _x29
  have h11 : p true 4 6 := Classical.byContradiction (fun t => c20 h h10 t)
  have h12 : ¬ p true 0 1 := fun t => c155 h h0 t _x29 h8 h2 h11
  exact c5944 h h11 _x26 h12 h3 _x28 h5 h6 h1 _x23 h4 h0 _x29
theorem c5949 (_x22 : ¬ p true 0 1) (_x5 : ¬ p false 0 5) (_x31 : ¬ p true 1 5) (_x30 : ¬ p true 1 4) (_x26 : p true 0 5) (_x36 : ¬ p true 2 6) (_x19 : p false 4 5) (_x28 : ¬ p true 1 2) (_x42 : ¬ p true 5 6) (_x34 : p true 2 4) (_x16 : ¬ p false 3 4) (_x12 : ¬ p false 2 3) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h3 : ¬ p true 4 6 := fun t => c735 h h0 _x26 h1 h2 _x34 t
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h3)
  have h5 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h6 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h7 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h8 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h9 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h10 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h11 : p true 3 6 := Classical.byContradiction (fun t => c1397 h _x22 _x28 _x30 _x31 _x36 t h3 _x42)
  have h12 : ¬ p false 0 4 := fun t => c392 h t h10 h7 h6 h8 _x19
  have h13 : ¬ p false 0 2 := fun t => c400 h t h10 h5 _x19 h8 h6
  have h14 : ¬ p true 2 5 := fun t => c733 h h0 _x26 t _x34 h9 h11
  have h15 : p false 3 6 := Classical.byContradiction (fun t => c962 h h13 h12 _x5 _x6 _x12 _x16 _x17 t)
  have h16 : p false 1 3 := Classical.byContradiction (fun t => c966 h h13 h12 _x5 _x6 t _x12 _x16 _x17)
  have h17 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h14)
  exact c772 h h16 h7 h17 _x19 h4 h15
theorem c5950 (_x1 : p false 0 1) (_x14 : p false 2 5) (_x5 : ¬ p false 0 5) (_x20 : p false 4 6) (_x9 : p false 1 4) (_x15 : p false 2 6) (_x19 : p false 4 5) (_x7 : p false 1 2) (_x21 : p false 5 6) (_x16 : ¬ p false 3 4) (_x12 : ¬ p false 2 3) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) : False := by
  have h0 : ¬ p false 0 4 := fun t => c392 h t _x1 _x7 _x15 _x21 _x19
  have h1 : ¬ p false 0 2 := fun t => c400 h t _x1 _x9 _x19 _x21 _x15
  have h2 : p false 3 6 := Classical.byContradiction (fun t => c962 h h1 h0 _x5 _x6 _x12 _x16 _x17 t)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c966 h h1 h0 _x5 _x6 t _x12 _x16 _x17)
  exact c772 h h3 _x7 _x14 _x19 _x20 h2
theorem c5951 (_x8 : ¬ p false 1 3) (_x1 : ¬ p false 0 1) (_x5 : ¬ p false 0 5) (_x19 : p false 4 5) (_x7 : p false 1 2) (_x21 : p false 5 6) (_x11 : p false 1 6) (_x16 : ¬ p false 3 4) (_x12 : ¬ p false 2 3) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) : False := by
  have h0 : p false 0 2 := Classical.byContradiction (fun t => c976 h _x1 t _x5 _x6 _x8 _x12 _x16 _x17)
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c971 h _x1 t _x5 _x6 _x8 _x12 _x16 _x17)
  exact c440 h h1 h0 _x7 _x11 _x21 _x19
theorem c5952 (_x28 : ¬ p true 1 2) (_x16 : ¬ p false 3 4) (_x23 : p true 0 2) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c5937 h t _x16 _x23 _x17 _x6 _x29)
  have h4 : ¬ p true 5 6 := fun t => c635 h h2 _x23 h3 h0 h1 t
  have h5 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h4)
  have h6 : ¬ p true 1 6 := fun t => c215 h h2 _x23 h3 h0 _x29 t
  have h7 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h6)
  have h8 : ¬ p false 2 3 := fun t => c5792 h t _x29 h1 _x23
  have h9 : p true 2 3 := Classical.byContradiction (fun t => c12 h h8 t)
  have h10 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h11 : ¬ p true 4 5 := fun t => c5941 h t _x28 h3 h0 _x23 _x17 h2 _x29
  have h12 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h11)
  have h13 : ¬ p true 2 6 := fun t => c5946 h t _x28 h3 _x16 _x23 _x17 h2 _x29
  have h14 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h13)
  have h15 : p true 0 5 := Classical.byContradiction (fun t => c5948 h t _x28 _x16 _x23 _x17 _x6 _x29)
  have h16 : ¬ p true 1 4 := fun t => c91 h h15 _x23 h3 t _x29 h1
  have h17 : ¬ p true 1 5 := fun t => c95 h h15 _x23 h3 h0 _x29 t
  have h18 : ¬ p true 4 6 := fun t => c735 h h2 h15 h1 h9 h3 t
  have h19 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h16)
  have h20 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h17)
  have h21 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h18)
  have h22 : ¬ p false 0 5 := fun t => c5947 h h21 t _x28 _x16 _x23 _x17 _x6 _x29
  have h23 : p true 0 1 := Classical.byContradiction (fun t => c5949 h t h22 h17 h16 h15 h13 h12 _x28 h4 h3 _x16 h8 _x17 _x6)
  have h24 : ¬ p true 2 5 := fun t => c39 h h15 h23 _x29 h0 h3 t
  have h25 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h24)
  have h26 : ¬ p false 0 1 := fun t => c5950 h t h25 h22 h21 h19 h14 h12 h10 h5 _x16 h8 _x17 _x6
  have h27 : p false 1 3 := Classical.byContradiction (fun t => c5951 h t h26 h22 h12 h10 h5 h7 _x16 h8 _x17 _x6)
  have h28 : ¬ p false 3 6 := fun t => c772 h h27 h10 h25 h12 h21 t
  have h29 : p false 0 4 := Classical.byContradiction (fun t => c967 h h26 t h22 _x6 h8 _x16 _x17 h28)
  have h30 : p false 0 2 := Classical.byContradiction (fun t => c972 h h26 t h22 _x6 h8 _x16 _x17 h28)
  exact c436 h h29 h30 h10 h20 h5 h21
theorem c5953 (_x26 : p true 0 5) (_x28 : p true 1 2) (_x34 : p true 2 4) (_x16 : ¬ p false 3 4) (_x23 : p true 0 2) (_x17 : ¬ p false 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h1 : ¬ p true 4 6 := fun t => c191 h _x27 _x23 _x28 _x29 h0 t
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h1)
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h4 : ¬ p true 5 6 := fun t => c635 h _x27 _x23 _x34 h0 h3 t
  have h5 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h4)
  have h6 : ¬ p true 1 6 := fun t => c215 h _x27 _x23 _x34 h0 _x29 t
  have h7 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h6)
  have h8 : ¬ p true 0 4 := fun t => c135 h _x26 t _x34 _x28 _x29 h3
  have h9 : ¬ p true 0 1 := fun t => c27 h _x26 t _x28 _x34 h0 h3
  have h10 : ¬ p true 1 4 := fun t => c91 h _x26 _x23 _x34 t _x29 h3
  have h11 : ¬ p true 1 5 := fun t => c95 h _x26 _x23 _x34 h0 _x29 t
  have h12 : ¬ p true 2 6 := fun t => c737 h _x27 _x26 h3 h0 _x34 t
  have h13 : ¬ p true 4 5 := fun t => c71 h _x26 _x23 _x28 _x29 h0 t
  have h14 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h8)
  have h15 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h9)
  have h16 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h10)
  have h17 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h11)
  have h18 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h12)
  have h19 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h13)
  have h20 : ¬ p false 2 4 := fun t => c414 h h14 h15 h17 h5 h18 t
  have h21 : ¬ p false 0 2 := fun t => c464 h h14 t h18 h5 h17 h16
  have h22 : ¬ p false 1 2 := fun t => c392 h h14 h15 t h18 h5 h19
  have h23 : ¬ p false 2 5 := fun t => c420 h h14 h15 h7 h18 t h19
  have h24 : p true 2 5 := Classical.byContradiction (fun t => c14 h h23 t)
  have h25 : ¬ p true 3 6 := fun t => c375 h _x27 _x26 h24 _x28 _x29 t
  have h26 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h25)
  have h27 : ¬ p false 0 3 := fun t => c532 h t h15 h17 h19 h2 h26
  have h28 : ¬ p false 1 3 := fun t => c512 h h14 h15 t h26 h5 h19
  exact c1436 h h21 h22 h20 h23 h27 h28 _x16 _x17
theorem c5954 (_x3 : p false 0 3) (_x35 : p true 2 5) (_x4 : p false 0 4) (_x18 : p false 3 6) (_x19 : p false 4 5) (_x5 : p false 0 5) (_x28 : p true 1 2) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x23 : p true 0 2) (_x38 : p true 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 4 6 := fun t => c191 h _x27 _x23 _x28 _x29 _x37 t
  have h1 : ¬ p true 1 6 := fun t => c215 h _x27 _x23 _x34 _x37 _x29 t
  have h2 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h1)
  have h3 : ¬ p true 5 6 := fun t => c635 h _x27 _x23 _x34 _x37 _x38 t
  have h4 : ¬ p false 2 3 := fun t => c5792 h t _x29 _x38 _x23
  have h5 : p true 2 3 := Classical.byContradiction (fun t => c12 h h4 t)
  have h6 : ¬ p false 1 5 := fun t => c580 h _x4 _x3 _x18 h2 t _x19
  have h7 : ¬ p false 1 4 := fun t => c578 h _x5 _x3 _x18 h2 t _x19
  have h8 : p true 1 5 := Classical.byContradiction (fun t => c10 h h6 t)
  have h9 : p true 1 4 := Classical.byContradiction (fun t => c9 h h7 t)
  have h10 : ¬ p true 0 1 := fun t => c65 h _x23 t h8 _x38 _x37 _x34
  have h11 : ¬ p true 3 6 := fun t => c331 h _x27 _x23 _x35 h8 _x29 t
  exact c3293 h h10 h0 h8 h11 h5 h3 h9 _x37 _x38 h1 _x34 _x35 _x28
theorem c5955 (_x4 : p false 0 4) (_x15 : p false 2 6) (_x18 : p false 3 6) (_x7 : ¬ p false 1 2) (_x1 : p false 0 1) (_x19 : p false 4 5) (_x28 : p true 1 2) (_x34 : p true 2 4) (_x16 : ¬ p false 3 4) (_x23 : p true 0 2) (_x17 : ¬ p false 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 5 := fun t => c5953 h t _x28 _x34 _x16 _x23 _x17 _x27 _x29
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h0)
  have h2 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h3 : ¬ p true 1 6 := fun t => c215 h _x27 _x23 _x34 h2 _x29 t
  have h4 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h3)
  have h5 : ¬ p false 2 4 := fun t => c418 h h1 _x1 h4 _x15 t _x19
  have h6 : ¬ p true 4 6 := fun t => c191 h _x27 _x23 _x28 _x29 h2 t
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h6)
  have h8 : ¬ p false 1 3 := fun t => c510 h h1 _x1 t _x18 h7 _x19
  have h9 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h10 : ¬ p false 2 5 := fun t => c420 h _x4 _x1 h4 _x15 t _x19
  have h11 : p true 2 5 := Classical.byContradiction (fun t => c14 h h10 t)
  have h12 : ¬ p false 0 3 := fun t => c5954 h t h11 _x4 _x18 _x19 h1 _x28 _x34 h2 _x23 h9 _x27 _x29
  have h13 : p true 0 3 := Classical.byContradiction (fun t => c3 h h12 t)
  have h14 : p false 0 2 := Classical.byContradiction (fun t => c1436 h t _x7 h5 h10 h12 h8 _x16 _x17)
  have h15 : ¬ p false 1 4 := fun t => c458 h h1 h14 _x15 h4 t _x19
  have h16 : ¬ p false 1 5 := fun t => c460 h _x4 h14 _x15 h4 t _x19
  have h17 : p true 1 4 := Classical.byContradiction (fun t => c9 h h15 t)
  have h18 : p true 1 5 := Classical.byContradiction (fun t => c10 h h16 t)
  exact c93 h h13 _x23 _x34 h17 h18 h9
theorem c5956 (_x15 : p false 2 6) (_x18 : p false 3 6) (_x7 : ¬ p false 1 2) (_x1 : p false 0 1) (_x40 : ¬ p true 4 5) (_x28 : p true 1 2) (_x34 : p true 2 4) (_x16 : ¬ p false 3 4) (_x23 : p true 0 2) (_x17 : ¬ p false 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 5 := fun t => c5953 h t _x28 _x34 _x16 _x23 _x17 _x27 _x29
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h0)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h3 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h4 : ¬ p true 4 6 := fun t => c191 h _x27 _x23 _x28 _x29 h3 t
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h4)
  have h6 : ¬ p false 1 3 := fun t => c510 h h1 _x1 t _x18 h5 h2
  have h7 : ¬ p true 1 6 := fun t => c215 h _x27 _x23 _x34 h3 _x29 t
  have h8 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h7)
  have h9 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h10 : ¬ p false 2 4 := fun t => c418 h h1 _x1 h8 _x15 t h2
  have h11 : ¬ p false 0 4 := fun t => c5955 h t _x15 _x18 _x7 _x1 h2 _x28 _x34 _x16 _x23 _x17 _x27 _x29
  have h12 : p true 0 4 := Classical.byContradiction (fun t => c4 h h11 t)
  have h13 : ¬ p false 0 3 := fun t => c5844 h t h7 h12 h3 _x27 _x29 _x23 h9
  have h14 : ¬ p true 2 6 := fun t => c259 h _x27 h12 h3 _x29 _x28 t
  have h15 : ¬ p true 1 5 := fun t => c79 h h12 _x23 _x28 t h9 h3
  have h16 : ¬ p true 3 6 := fun t => c255 h _x27 h12 _x34 _x28 _x29 t
  have h17 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h15)
  have h18 : p true 2 5 := Classical.byContradiction (fun t => c1902 h h0 h15 t _x40 h7 h14 h16 h4)
  have h19 : ¬ p false 0 2 := fun t => c412 h t _x1 h17 h2 h5 _x15
  have h20 : ¬ p true 1 4 := fun t => c103 h h12 _x23 h18 h9 _x29 t
  have h21 : p false 2 5 := Classical.byContradiction (fun t => c1436 h h19 _x7 h10 t h13 h6 _x16 _x17)
  have h22 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h20)
  exact c402 h h1 _x1 h22 h5 _x15 h21
theorem c5957 (_x3 : p false 0 3) (_x4 : p false 0 4) (_x22 : ¬ p true 0 1) (_x36 : p true 2 6) (_x18 : p false 3 6) (_x19 : p false 4 5) (_x26 : ¬ p true 0 5) (_x41 : ¬ p true 4 6) (_x28 : p true 1 2) (_x42 : ¬ p true 5 6) (_x32 : ¬ p true 1 6) (_x33 : p true 2 3) (_x23 : p true 0 2) (_x38 : p true 3 5) (_x27 : p true 0 6) : False := by
  have h0 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h1 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h2 : ¬ p false 1 5 := fun t => c580 h _x4 _x3 _x18 h1 t _x19
  have h3 : ¬ p false 1 4 := fun t => c578 h h0 _x3 _x18 h1 t _x19
  have h4 : p true 1 5 := Classical.byContradiction (fun t => c10 h h2 t)
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c9 h h3 t)
  have h6 : ¬ p true 3 6 := fun t => c315 h _x27 _x23 _x28 h4 _x38 t
  have h7 : ¬ p true 0 3 := fun t => c363 h _x27 t _x38 h4 _x28 _x36
  exact c3292 h _x26 h7 _x22 _x41 h4 h6 _x33 _x42 h5 _x38 _x32
theorem c5958 (_x18 : p false 3 6) (_x7 : ¬ p false 1 2) (_x1 : p false 0 1) (_x40 : ¬ p true 4 5) (_x28 : p true 1 2) (_x34 : p true 2 4) (_x16 : ¬ p false 3 4) (_x23 : p true 0 2) (_x17 : ¬ p false 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h1 : ¬ p true 0 5 := fun t => c5953 h t _x28 _x34 _x16 _x23 _x17 _x27 _x29
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h3 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h4 : ¬ p true 4 6 := fun t => c191 h _x27 _x23 _x28 _x29 h3 t
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h4)
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h7 : ¬ p true 5 6 := fun t => c635 h _x27 _x23 _x34 h3 h6 t
  have h8 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h7)
  have h9 : ¬ p true 1 6 := fun t => c215 h _x27 _x23 _x34 h3 _x29 t
  have h10 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h9)
  have h11 : ¬ p false 2 3 := fun t => c5792 h t _x29 h6 _x23
  have h12 : p true 2 3 := Classical.byContradiction (fun t => c12 h h11 t)
  have h13 : ¬ p false 1 3 := fun t => c510 h h2 _x1 t _x18 h5 h0
  have h14 : ¬ p false 2 6 := fun t => c5956 h t _x18 _x7 _x1 _x40 _x28 _x34 _x16 _x23 _x17 _x27 _x29
  have h15 : p true 2 6 := Classical.byContradiction (fun t => c15 h h14 t)
  have h16 : ¬ p true 0 1 := fun t => c159 h _x27 t _x29 h3 _x34 h15
  have h17 : ¬ p true 0 4 := fun t => c259 h _x27 t h3 _x29 _x28 h15
  have h18 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h17)
  have h19 : ¬ p false 0 3 := fun t => c5957 h t h18 h16 h15 _x18 h0 h1 h4 _x28 h7 h9 h12 _x23 h6 _x27
  have h20 : p true 0 3 := Classical.byContradiction (fun t => c3 h h19 t)
  have h21 : ¬ p true 1 5 := fun t => c363 h _x27 h20 h6 t _x28 h15
  have h22 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h21)
  have h23 : ¬ p false 2 4 := fun t => c5926 h h10 h13 _x18 _x7 _x28 h16 h22 h17 h8 _x1 t _x16 _x23 _x17 _x27 _x29
  have h24 : p false 2 5 := Classical.byContradiction (fun t => c1416 h _x7 h23 t h14 h19 h13 _x16 _x17)
  have h25 : p false 0 2 := Classical.byContradiction (fun t => c1431 h t _x7 h23 h14 h19 h13 _x16 _x17)
  exact c424 h h25 _x1 h10 h5 h0 h24
theorem c5959 (_x2 : p false 0 2) (_x4 : p false 0 4) (_x10 : p false 1 5) (_x9 : p false 1 4) (_x18 : ¬ p false 3 6) (_x7 : ¬ p false 1 2) (_x1 : p false 0 1) (_x19 : p false 4 5) (_x5 : p false 0 5) (_x20 : p false 4 6) (_x21 : p false 5 6) (_x11 : p false 1 6) (_x16 : ¬ p false 3 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : ¬ p false 0 3 := fun t => c4881 h _x4 t _x1 _x2
  have h1 : ¬ p false 2 4 := fun t => c416 h _x2 _x1 _x10 _x21 _x20 t
  have h2 : ¬ p false 2 6 := fun t => c458 h _x5 _x2 t _x11 _x9 _x19
  have h3 : ¬ p false 2 5 := fun t => c452 h _x4 _x2 t _x10 _x11 _x20
  exact c1413 h _x7 h1 h3 h2 h0 _x16 _x17 _x18
theorem c5962 (_x13 : p false 2 4) (_x8 : ¬ p false 1 3) (_x2 : ¬ p false 0 2) (_x9 : p false 1 4) (_x18 : ¬ p false 3 6) (_x7 : ¬ p false 1 2) (_x1 : p false 0 1) (_x5 : p false 0 5) (_x20 : p false 4 6) (_x21 : p false 5 6) (_x11 : p false 1 6) (_x16 : ¬ p false 3 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : ¬ p false 2 5 := fun t => c422 h _x5 _x1 _x11 _x20 _x13 t
  have h1 : ¬ p false 2 6 := fun t => c396 h _x5 _x1 _x9 _x13 t _x21
  exact c1422 h _x2 _x7 h0 h1 _x8 _x16 _x17 _x18
theorem c5963 (_x8 : ¬ p false 1 3) (_x2 : ¬ p false 0 2) (_x17 : ¬ p false 3 5) (_x9 : p false 1 4) (_x18 : ¬ p false 3 6) (_x7 : ¬ p false 1 2) (_x1 : p false 0 1) (_x5 : p false 0 5) (_x20 : p false 4 6) (_x21 : p false 5 6) (_x11 : p false 1 6) (_x16 : ¬ p false 3 4) : False := by
  have h0 : ¬ p false 2 4 := fun t => c5962 h t _x8 _x2 _x9 _x18 _x7 _x1 _x5 _x20 _x21 _x11 _x16 _x17
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c1427 h _x2 _x7 h0 t _x8 _x16 _x17 _x18)
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c1432 h _x2 _x7 h0 t _x8 _x16 _x17 _x18)
  exact c402 h _x5 _x1 _x9 _x20 h1 h2
theorem c5964 (_x13 : ¬ p false 2 4) (_x3 : ¬ p false 0 3) (_x2 : ¬ p false 0 2) (_x9 : p false 1 4) (_x18 : ¬ p false 3 6) (_x7 : ¬ p false 1 2) (_x1 : p false 0 1) (_x5 : p false 0 5) (_x20 : p false 4 6) (_x16 : ¬ p false 3 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 2 6 := Classical.byContradiction (fun t => c1428 h _x2 _x7 _x13 t _x3 _x16 _x17 _x18)
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c1433 h _x2 _x7 _x13 t _x3 _x16 _x17 _x18)
  exact c402 h _x5 _x1 _x9 _x20 h0 h1
theorem c5965 (_x4 : p false 0 4) (_x10 : p false 1 5) (_x17 : ¬ p false 3 5) (_x9 : p false 1 4) (_x18 : ¬ p false 3 6) (_x7 : ¬ p false 1 2) (_x1 : p false 0 1) (_x19 : p false 4 5) (_x5 : p false 0 5) (_x20 : p false 4 6) (_x21 : p false 5 6) (_x11 : p false 1 6) (_x16 : ¬ p false 3 4) : False := by
  have h0 : ¬ p false 0 2 := fun t => c5959 h t _x4 _x10 _x9 _x18 _x7 _x1 _x19 _x5 _x20 _x21 _x11 _x16 _x17
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c5963 h t h0 _x17 _x9 _x18 _x7 _x1 _x5 _x20 _x21 _x11 _x16)
  have h2 : ¬ p false 0 3 := fun t => c558 h _x5 t h1 _x11 _x20 _x19
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c5964 h t h2 h0 _x9 _x18 _x7 _x1 _x5 _x20 _x16 _x17)
  have h4 : ¬ p false 2 5 := fun t => c422 h _x5 _x1 _x11 _x20 h3 t
  have h5 : ¬ p false 2 6 := fun t => c396 h _x5 _x1 _x9 h3 t _x21
  exact c1423 h h0 _x7 h4 h5 h2 _x16 _x17 _x18
theorem c5966 (_x7 : ¬ p false 1 2) (_x1 : p false 0 1) (_x40 : ¬ p true 4 5) (_x28 : p true 1 2) (_x34 : p true 2 4) (_x16 : ¬ p false 3 4) (_x23 : p true 0 2) (_x17 : ¬ p false 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h1 : ¬ p true 0 5 := fun t => c5953 h t _x28 _x34 _x16 _x23 _x17 _x27 _x29
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h3 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h4 : ¬ p true 4 6 := fun t => c191 h _x27 _x23 _x28 _x29 h3 t
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h4)
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h7 : ¬ p true 5 6 := fun t => c635 h _x27 _x23 _x34 h3 h6 t
  have h8 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h7)
  have h9 : ¬ p true 1 6 := fun t => c215 h _x27 _x23 _x34 h3 _x29 t
  have h10 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h9)
  have h11 : ¬ p false 3 6 := fun t => c5958 h t _x7 _x1 _x40 _x28 _x34 _x16 _x23 _x17 _x27 _x29
  have h12 : p true 3 6 := Classical.byContradiction (fun t => c18 h h11 t)
  have h13 : ¬ p true 1 4 := fun t => c195 h _x27 _x23 _x28 t h3 h12
  have h14 : ¬ p true 1 5 := fun t => c315 h _x27 _x23 _x28 t h6 h12
  have h15 : ¬ p true 0 4 := fun t => c255 h _x27 t _x34 _x28 _x29 h12
  have h16 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h13)
  have h17 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h14)
  have h18 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h15)
  exact c5965 h h18 h17 _x17 h16 h11 _x7 _x1 h0 h2 h5 h8 h10 _x16
theorem c5967 (_x18 : ¬ p false 3 6) (_x14 : ¬ p false 2 5) (_x4 : p false 0 4) (_x13 : ¬ p false 2 4) (_x15 : ¬ p false 2 6) (_x2 : ¬ p false 0 2) (_x19 : p false 4 5) (_x21 : p false 5 6) (_x11 : p false 1 6) (_x16 : ¬ p false 3 4) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 0 3 := Classical.byContradiction (fun t => c1418 h _x2 _x13 _x14 _x15 t _x16 _x17 _x18)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c1417 h _x2 _x13 _x14 _x15 t _x16 _x17 _x18)
  exact c560 h _x4 h0 h1 _x11 _x21 _x19
theorem c5968 (_x1 : p false 0 1) (_x40 : ¬ p true 4 5) (_x28 : p true 1 2) (_x34 : p true 2 4) (_x16 : ¬ p false 3 4) (_x23 : p true 0 2) (_x17 : ¬ p false 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h1 : ¬ p true 0 5 := fun t => c5953 h t _x28 _x34 _x16 _x23 _x17 _x27 _x29
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h3 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h4 : ¬ p true 4 6 := fun t => c191 h _x27 _x23 _x28 _x29 h3 t
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h4)
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h7 : ¬ p true 5 6 := fun t => c635 h _x27 _x23 _x34 h3 h6 t
  have h8 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h7)
  have h9 : ¬ p true 1 6 := fun t => c215 h _x27 _x23 _x34 h3 _x29 t
  have h10 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h9)
  have h11 : ¬ p false 2 3 := fun t => c5792 h t _x29 h6 _x23
  have h12 : p true 2 3 := Classical.byContradiction (fun t => c12 h h11 t)
  have h13 : p false 1 2 := Classical.byContradiction (fun t => c5966 h t _x1 _x40 _x28 _x34 _x16 _x23 _x17 _x27 _x29)
  have h14 : ¬ p false 0 2 := fun t => c438 h h2 t h13 h10 h5 h0
  have h15 : ¬ p false 2 6 := fun t => c390 h h2 _x1 h13 t h5 h0
  have h16 : ¬ p false 2 4 := fun t => c384 h h2 _x1 h13 t h5 h8
  have h17 : p true 2 6 := Classical.byContradiction (fun t => c15 h h15 t)
  have h18 : ¬ p true 0 1 := fun t => c159 h _x27 t _x29 h3 _x34 h17
  have h19 : ¬ p true 0 4 := fun t => c259 h _x27 t h3 _x29 _x28 h17
  have h20 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h19)
  have h21 : ¬ p false 2 5 := fun t => c486 h h2 h20 h5 h10 h13 t
  have h22 : p false 3 6 := Classical.byContradiction (fun t => c5967 h t h21 h20 h16 h15 h14 h0 h8 h10 _x16 _x17)
  have h23 : ¬ p false 1 3 := fun t => c510 h h2 _x1 t h22 h5 h0
  have h24 : ¬ p false 0 3 := fun t => c5957 h t h20 h18 h17 h22 h0 h1 h4 _x28 h7 h9 h12 _x23 h6 _x27
  exact c1421 h h14 h16 h21 h15 h24 h23 _x16 _x17
theorem c5969 (_x40 : ¬ p true 4 5) (_x16 : ¬ p false 3 4) (_x23 : p true 0 2) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c5937 h t _x16 _x23 _x17 _x6 _x29)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c5952 h t _x16 _x23 _x17 _x6 _x29)
  have h3 : ¬ p true 0 5 := fun t => c5953 h t h2 h1 _x16 _x23 _x17 h0 _x29
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h5 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h6 : ¬ p true 4 6 := fun t => c191 h h0 _x23 h2 _x29 h5 t
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h8 : ¬ p true 5 6 := fun t => c635 h h0 _x23 h1 h5 h7 t
  have h9 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h8)
  have h10 : ¬ p true 1 6 := fun t => c215 h h0 _x23 h1 h5 _x29 t
  have h11 : ¬ p false 0 1 := fun t => c5968 h t _x40 h2 h1 _x16 _x23 _x17 h0 _x29
  have h12 : p true 0 1 := Classical.byContradiction (fun t => c1 h h11 t)
  have h13 : ¬ p true 2 6 := fun t => c159 h h0 h12 _x29 h5 h1 t
  have h14 : ¬ p true 1 5 := fun t => c65 h _x23 h12 t h7 h5 h1
  have h15 : ¬ p true 3 6 := fun t => c147 h h0 h12 h2 h1 h5 t
  have h16 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h13)
  have h17 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h14)
  have h18 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h15)
  have h19 : p true 2 5 := Classical.byContradiction (fun t => c1902 h h3 h14 t _x40 h10 h13 h15 h6)
  have h20 : ¬ p true 0 4 := fun t => c43 h t h12 _x29 h7 h19 h1
  have h21 : ¬ p true 1 4 := fun t => c53 h _x23 h12 t h5 h7 h19
  have h22 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h20)
  have h23 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h21)
  have h24 : p false 0 2 := Classical.byContradiction (fun t => c5881 h h13 h18 h22 _x16 h4 t _x17 h11 _x6 _x29)
  exact c464 h h22 h24 h16 h9 h17 h23
theorem c5970 (_x16 : ¬ p false 3 4) (_x23 : p true 0 2) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : ¬ p false 2 3 := fun t => c5792 h t _x29 h0 _x23
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c12 h h1 t)
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h4 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c5937 h t _x16 _x23 _x17 _x6 _x29)
  have h6 : ¬ p true 1 6 := fun t => c215 h h3 _x23 h5 h4 _x29 t
  have h7 : ¬ p true 5 6 := fun t => c635 h h3 _x23 h5 h4 h0 t
  have h8 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h7)
  have h9 : p true 1 2 := Classical.byContradiction (fun t => c5952 h t _x16 _x23 _x17 _x6 _x29)
  have h10 : ¬ p true 4 6 := fun t => c191 h h3 _x23 h9 _x29 h4 t
  have h11 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h10)
  have h12 : ¬ p true 0 5 := fun t => c5953 h t h9 h5 _x16 _x23 _x17 h3 _x29
  have h13 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h12)
  have h14 : p true 4 5 := Classical.byContradiction (fun t => c5969 h t _x16 _x23 _x17 _x6 _x29)
  have h15 : ¬ p true 0 1 := fun t => c45 h _x23 t _x29 h0 h14 h5
  have h16 : ¬ p true 3 6 := fun t => c639 h h3 _x23 h5 h14 h0 t
  have h17 : ¬ p true 0 4 := fun t => c73 h t _x23 h9 _x29 h0 h14
  have h18 : ¬ p true 1 4 := fun t => c3325 h h12 h17 h15 h16 h14 h10 t h7 h0 h6 h9
  have h19 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h15)
  have h20 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h16)
  have h21 : ¬ p true 2 6 := fun t => c4063 h h14 h6 h16 h15 h12 t h5 h0 h2 h10 h7 h3
  have h22 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h17)
  have h23 : ¬ p true 1 5 := fun t => c3100 h h15 h12 h17 h7 h16 t h6 h21 h5 h14 _x29
  have h24 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h18)
  have h25 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h21)
  have h26 : ¬ p false 1 3 := fun t => c588 h h13 h22 h24 t h20 h8
  have h27 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h23)
  have h28 : ¬ p false 1 2 := fun t => c468 h h13 h22 h24 t h25 h8
  have h29 : ¬ p false 2 4 := fun t => c396 h h13 h19 h24 t h25 h8
  have h30 : ¬ p false 0 2 := fun t => c462 h h13 t h25 h11 h24 h27
  have h31 : ¬ p false 2 5 := fun t => c402 h h13 h19 h24 h11 h25 t
  have h32 : ¬ p false 0 3 := fun t => c582 h h13 t h20 h11 h24 h27
  exact c1436 h h30 h28 h29 h31 h32 h26 _x16 _x17
theorem c5971 (_x15 : p false 2 6) (_x21 : p false 5 6) (_x1 : p false 0 1) (_x4 : p false 0 4) (_x18 : p false 3 6) (_x40 : p true 4 5) (_x5 : p false 0 5) (_x16 : p false 3 4) (_x23 : p true 0 2) (_x38 : p true 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 2 3 := fun t => c5792 h t _x29 _x38 _x23
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c12 h h0 t)
  have h2 : ¬ p false 1 5 := fun t => c534 h _x4 _x1 t _x21 _x18 _x16
  have h3 : p true 1 5 := Classical.byContradiction (fun t => c10 h h2 t)
  have h4 : ¬ p true 5 6 := fun t => c323 h _x27 _x23 h1 _x29 h3 t
  have h5 : ¬ p true 1 6 := fun t => c327 h _x27 _x23 h1 _x38 h3 t
  have h6 : ¬ p false 1 4 := fun t => c516 h _x5 _x1 t _x16 _x18 _x21
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c9 h h6 t)
  have h8 : ¬ p true 0 5 := fun t => c83 h t _x23 h1 _x29 h7 _x40
  have h9 : ¬ p true 0 1 := fun t => c57 h _x23 t h7 _x40 _x38 h1
  have h10 : ¬ p true 0 4 := fun t => c89 h t _x23 h1 _x38 h3 h7
  have h11 : ¬ p true 4 6 := fun t => c627 h _x27 _x23 h1 _x38 _x40 t
  have h12 : ¬ p false 2 5 := fun t => c720 h _x5 _x4 _x16 _x18 _x15 t
  have h13 : ¬ p false 1 2 := fun t => c150 h _x4 _x1 t _x15 _x18 _x16
  have h14 : p true 2 5 := Classical.byContradiction (fun t => c14 h h12 t)
  have h15 : p true 1 2 := Classical.byContradiction (fun t => c7 h h13 t)
  have h16 : ¬ p true 3 6 := fun t => c331 h _x27 _x23 h14 h3 _x29 t
  exact c3325 h h8 h10 h9 h16 _x40 h11 h7 h4 _x38 h5 h15
theorem c5972 (_x28 : p true 1 2) (_x42 : ¬ p true 5 6) (_x32 : ¬ p true 1 6) (_x26 : ¬ p true 0 5) (_x22 : ¬ p true 0 1) (_x25 : ¬ p true 0 4) (_x31 : p true 1 5) (_x30 : p true 1 4) (_x41 : ¬ p true 4 6) (_x40 : p true 4 5) (_x23 : p true 0 2) (_x38 : p true 3 5) (_x27 : p true 0 6) : False := by
  have h0 : p true 3 6 := Classical.byContradiction (fun t => c3325 h _x26 _x25 _x22 t _x40 _x41 _x30 _x42 _x38 _x32 _x28)
  exact c315 h _x27 _x23 _x28 _x31 _x38 h0
theorem c5973 (_x21 : p false 5 6) (_x1 : p false 0 1) (_x4 : p false 0 4) (_x18 : p false 3 6) (_x40 : p true 4 5) (_x5 : p false 0 5) (_x16 : p false 3 4) (_x23 : p true 0 2) (_x38 : p true 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 2 3 := fun t => c5792 h t _x29 _x38 _x23
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c12 h h0 t)
  have h2 : ¬ p true 4 6 := fun t => c627 h _x27 _x23 h1 _x38 _x40 t
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h2)
  have h4 : ¬ p false 1 4 := fun t => c516 h _x5 _x1 t _x16 _x18 _x21
  have h5 : ¬ p false 1 5 := fun t => c534 h _x4 _x1 t _x21 _x18 _x16
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c9 h h4 t)
  have h7 : p true 1 5 := Classical.byContradiction (fun t => c10 h h5 t)
  have h8 : ¬ p true 0 4 := fun t => c89 h t _x23 h1 _x38 h7 h6
  have h9 : ¬ p true 0 1 := fun t => c57 h _x23 t h6 _x40 _x38 h1
  have h10 : ¬ p true 0 5 := fun t => c83 h t _x23 h1 _x29 h6 _x40
  have h11 : ¬ p true 1 6 := fun t => c327 h _x27 _x23 h1 _x38 h7 t
  have h12 : ¬ p true 5 6 := fun t => c323 h _x27 _x23 h1 _x29 h7 t
  have h13 : ¬ p false 2 6 := fun t => c5971 h t _x21 _x1 _x4 _x18 _x40 _x5 _x16 _x23 _x38 _x27 _x29
  have h14 : p true 2 6 := Classical.byContradiction (fun t => c15 h h13 t)
  have h15 : ¬ p true 1 2 := fun t => c5972 h t h12 h11 h10 h9 h8 h7 h6 h2 _x40 _x23 _x38 _x27
  have h16 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h15)
  have h17 : ¬ p false 2 4 := fun t => c384 h _x5 _x1 h16 t h3 _x21
  have h18 : p true 2 4 := Classical.byContradiction (fun t => c13 h h17 t)
  have h19 : ¬ p true 3 6 := fun t => c639 h _x27 _x23 h18 _x40 _x38 t
  exact c4063 h _x40 h11 h19 h9 h10 h14 h18 _x38 h1 h2 h12 _x27
theorem c5974 (_x21 : ¬ p false 5 6) (_x4 : p false 0 4) (_x18 : p false 3 6) (_x40 : p true 4 5) (_x5 : p false 0 5) (_x23 : p true 0 2) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : ¬ p false 2 3 := fun t => c5792 h t _x29 h0 _x23
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c12 h h1 t)
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h4 : ¬ p true 4 6 := fun t => c627 h h3 _x23 h2 h0 _x40 t
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h4)
  have h6 : p false 3 4 := Classical.byContradiction (fun t => c5970 h t _x23 _x17 _x6 _x29)
  have h7 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h8 : ¬ p true 1 5 := fun t => c323 h h3 _x23 h2 _x29 t h7
  have h9 : ¬ p true 1 2 := fun t => c311 h h3 _x23 t _x29 h0 h7
  have h10 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h8)
  have h11 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h9)
  have h12 : ¬ p false 1 6 := fun t => c600 h _x5 _x4 h6 _x18 t h10
  have h13 : ¬ p false 1 3 := fun t => c608 h _x5 _x4 h5 _x18 t h10
  have h14 : ¬ p false 2 6 := fun t => c488 h _x5 _x4 h5 t h11 h10
  have h15 : p true 1 6 := Classical.byContradiction (fun t => c11 h h12 t)
  have h16 : p false 0 3 := Classical.byContradiction (fun t => c1730 h t h13 h1 _x17 _x6 h12 h14 _x21)
  have h17 : p true 2 6 := Classical.byContradiction (fun t => c15 h h14 t)
  have h18 : ¬ p true 2 4 := fun t => c815 h h15 _x29 h0 _x40 t h17
  have h19 : ¬ p false 2 4 := fun t => c124 h _x5 h16 h6 t h11 h10
  exact c13 h h19 h18
theorem c5975 (_x32 : p true 1 6) (_x22 : p true 0 1) (_x18 : p false 3 6) (_x40 : p true 4 5) (_x16 : p false 3 4) (_x23 : p true 0 2) (_x38 : p true 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 2 3 := fun t => c5792 h t _x29 _x38 _x23
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c12 h h0 t)
  have h2 : ¬ p true 1 4 := fun t => c57 h _x23 _x22 t _x40 _x38 h1
  have h3 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h2)
  have h4 : ¬ p true 2 4 := fun t => c45 h _x23 _x22 _x29 _x38 _x40 t
  have h5 : ¬ p true 4 6 := fun t => c627 h _x27 _x23 h1 _x38 _x40 t
  have h6 : ¬ p true 2 5 := fun t => c335 h _x27 _x23 t _x38 _x29 _x32
  have h7 : ¬ p true 1 5 := fun t => c327 h _x27 _x23 h1 _x38 t _x32
  have h8 : ¬ p true 0 4 := fun t => c605 h _x27 t _x40 _x38 _x29 _x32
  have h9 : ¬ p true 5 6 := fun t => c309 h _x23 _x22 _x32 t _x38 h1
  have h10 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h6)
  have h11 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h7)
  have h12 : p true 0 5 := Classical.byContradiction (fun t => c1805 h h8 h2 h4 h5 t h7 h6 h9)
  have h13 : ¬ p false 2 6 := fun t => c840 h h11 h3 _x16 _x18 t h10
  have h14 : ¬ p true 2 6 := fun t => c339 h h12 _x23 t _x32 _x29 _x38
  exact c15 h h13 h14
theorem c5976 (_x4 : p false 0 4) (_x18 : p false 3 6) (_x40 : p true 4 5) (_x5 : p false 0 5) (_x23 : p true 0 2) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c5970 h t _x23 _x17 _x6 _x29)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : ¬ p false 2 3 := fun t => c5792 h t _x29 h1 _x23
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c12 h h2 t)
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h5 : p false 5 6 := Classical.byContradiction (fun t => c5974 h t _x4 _x18 _x40 _x5 _x23 _x17 _x6 _x29)
  have h6 : ¬ p false 0 1 := fun t => c5973 h h5 t _x4 _x18 _x40 _x5 h0 _x23 h1 h4 _x29
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c1 h h6 t)
  have h8 : ¬ p true 2 4 := fun t => c45 h _x23 h7 _x29 h1 _x40 t
  have h9 : ¬ p true 1 4 := fun t => c57 h _x23 h7 t _x40 h1 h3
  have h10 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h8)
  have h11 : ¬ p true 1 6 := fun t => c5975 h t h7 _x18 _x40 h0 _x23 h1 h4 _x29
  have h12 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h11)
  have h13 : ¬ p false 1 5 := fun t => c600 h _x5 _x4 h0 _x18 h12 t
  have h14 : ¬ p false 1 2 := fun t => c476 h _x5 _x4 h10 t h12 h5
  have h15 : p true 1 5 := Classical.byContradiction (fun t => c10 h h13 t)
  have h16 : p true 1 2 := Classical.byContradiction (fun t => c7 h h14 t)
  have h17 : ¬ p true 5 6 := fun t => c323 h h4 _x23 h3 _x29 h15 t
  have h18 : ¬ p true 0 4 := fun t => c85 h t _x23 h3 _x29 h15 _x40
  have h19 : ¬ p true 2 6 := fun t => c291 h h4 h7 h15 h1 h3 t
  have h20 : ¬ p true 3 4 := fun t => c69 h _x23 h7 h15 _x40 t h3
  have h21 : ¬ p true 3 6 := fun t => c315 h h4 _x23 h16 h15 h1 t
  exact c1857 h h18 h9 h8 h20 h11 h19 h21 h17
theorem c5977 (_x42 : ¬ p true 5 6) (_x31 : ¬ p true 1 5) (_x28 : ¬ p true 1 2) (_x36 : ¬ p true 2 6) (_x18 : p false 3 6) (_x40 : p true 4 5) (_x16 : p false 3 4) (_x23 : p true 0 2) (_x17 : ¬ p false 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h1 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : ¬ p false 2 3 := fun t => c5792 h t _x29 h2 _x23
  have h4 : p true 2 3 := Classical.byContradiction (fun t => c12 h h3 t)
  have h5 : ¬ p true 4 6 := fun t => c627 h _x27 _x23 h4 h2 _x40 t
  have h6 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h7 : ¬ p false 2 4 := fun t => c756 h h0 h1 t _x16 _x18 h6
  have h8 : p true 2 4 := Classical.byContradiction (fun t => c13 h h7 t)
  have h9 : ¬ p true 0 1 := fun t => c45 h _x23 t _x29 h2 _x40 h8
  have h10 : ¬ p true 3 6 := fun t => c639 h _x27 _x23 h8 _x40 h2 t
  exact c5939 h _x31 h7 _x36 h5 h10 h9 _x28 _x42 h8 _x23 _x17 _x29
theorem c5978 (_x18 : p false 3 6) (_x40 : p true 4 5) (_x5 : p false 0 5) (_x23 : p true 0 2) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : ¬ p false 2 3 := fun t => c5792 h t _x29 h0 _x23
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c12 h h1 t)
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h4 : ¬ p true 4 6 := fun t => c627 h h3 _x23 h2 h0 _x40 t
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h4)
  have h6 : p false 3 4 := Classical.byContradiction (fun t => c5970 h t _x23 _x17 _x6 _x29)
  have h7 : ¬ p false 0 4 := fun t => c5976 h t _x18 _x40 _x5 _x23 _x17 _x6 _x29
  have h8 : p true 0 4 := Classical.byContradiction (fun t => c4 h h7 t)
  have h9 : ¬ p true 2 6 := fun t => c725 h h3 h8 _x40 h0 h2 t
  have h10 : ¬ p true 1 2 := fun t => c73 h h8 _x23 t _x29 h0 _x40
  have h11 : ¬ p true 1 5 := fun t => c85 h h8 _x23 h2 _x29 t _x40
  have h12 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h9)
  have h13 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h10)
  have h14 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h11)
  have h15 : ¬ p false 0 3 := fun t => c368 h _x5 t _x18 h12 h13 h14
  have h16 : ¬ p false 4 5 := fun t => c778 h h14 h13 h12 _x18 h6 t
  have h17 : p true 5 6 := Classical.byContradiction (fun t => c5977 h t h11 h10 h9 _x18 _x40 h6 _x23 _x17 h3 _x29)
  have h18 : ¬ p true 1 4 := fun t => c587 h h3 h8 t _x29 h0 h17
  have h19 : ¬ p true 2 4 := fun t => c707 h h3 h8 t h2 h0 h17
  have h20 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h18)
  have h21 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h19)
  have h22 : ¬ p false 0 2 := fun t => c462 h _x5 t h12 h5 h20 h14
  have h23 : ¬ p false 2 5 := fun t => c840 h h14 h20 h6 _x18 h12 t
  have h24 : ¬ p false 5 6 := fun t => c756 h h14 h13 h21 h6 _x18 t
  exact c1062 h h22 h15 h7 _x6 h23 _x17 h16 h24
theorem c5979 (_x42 : p true 5 6) (_x31 : ¬ p true 1 5) (_x40 : p true 4 5) (_x5 : p false 0 5) (_x23 : p true 0 2) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h3 : ¬ p false 3 6 := fun t => c5978 h t _x40 _x5 _x23 _x17 _x6 _x29
  have h4 : p true 3 6 := Classical.byContradiction (fun t => c18 h h3 t)
  have h5 : ¬ p true 2 4 := fun t => c639 h h2 _x23 t _x40 h1 h4
  have h6 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h5)
  have h7 : ¬ p false 2 3 := fun t => c5792 h t _x29 h1 _x23
  have h8 : p true 2 3 := Classical.byContradiction (fun t => c12 h h7 t)
  have h9 : ¬ p true 4 6 := fun t => c627 h h2 _x23 h8 h1 _x40 t
  have h10 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h9)
  have h11 : p false 3 4 := Classical.byContradiction (fun t => c5970 h t _x23 _x17 _x6 _x29)
  have h12 : ¬ p true 3 4 := fun t => c623 h h2 _x23 h8 t _x40 _x42
  have h13 : ¬ p true 1 2 := fun t => c311 h h2 _x23 t _x29 h1 _x42
  have h14 : ¬ p true 0 4 := fun t => c633 h t _x23 h8 h4 _x42 _x40
  have h15 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h13)
  have h16 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h14)
  have h17 : ¬ p false 2 6 := fun t => c488 h _x5 h16 h10 t h15 h0
  have h18 : ¬ p false 0 3 := fun t => c124 h _x5 t h11 h6 h15 h0
  have h19 : p true 2 6 := Classical.byContradiction (fun t => c15 h h17 t)
  have h20 : ¬ p true 0 1 := fun t => c281 h _x23 t _x29 h1 _x42 h19
  have h21 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h20)
  have h22 : p true 1 6 := Classical.byContradiction (fun t => c1300 h h20 h13 _x31 t h14 h5 h12 h9)
  have h23 : ¬ p false 5 6 := fun t => c384 h _x5 h21 h15 h6 h10 t
  have h24 : ¬ p true 2 5 := fun t => c335 h h2 _x23 t h1 _x29 h22
  have h25 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h24)
  have h26 : ¬ p false 1 6 := fun t => c422 h _x5 h21 t h10 h6 h25
  have h27 : ¬ p false 1 3 := fun t => c38 h _x5 h21 t h11 h6 h25
  exact c1730 h h18 h27 h7 _x17 _x6 h26 h17 h23
theorem c5980 (_x7 : p false 1 2) (_x36 : p true 2 6) (_x42 : ¬ p true 5 6) (_x31 : ¬ p true 1 5) (_x34 : ¬ p true 2 4) (_x40 : p true 4 5) (_x5 : p false 0 5) (_x16 : p false 3 4) (_x23 : p true 0 2) (_x38 : p true 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 2 3 := fun t => c5792 h t _x29 _x38 _x23
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c12 h h0 t)
  have h2 : ¬ p true 0 4 := fun t => c725 h _x27 t _x40 _x38 h1 _x36
  have h3 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h2)
  have h4 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h5 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h6 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h7 : ¬ p true 4 6 := fun t => c627 h _x27 _x23 h1 _x38 _x40 t
  have h8 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h7)
  have h9 : ¬ p false 0 3 := fun t => c124 h _x5 t _x16 h6 _x7 h5
  have h10 : ¬ p false 0 1 := fun t => c384 h _x5 t _x7 h6 h8 h4
  have h11 : ¬ p false 1 6 := fun t => c476 h _x5 h3 h6 _x7 t h4
  have h12 : p true 0 3 := Classical.byContradiction (fun t => c3 h h9 t)
  have h13 : p true 0 1 := Classical.byContradiction (fun t => c1 h h10 t)
  have h14 : p true 1 6 := Classical.byContradiction (fun t => c11 h h11 t)
  have h15 : ¬ p true 1 4 := fun t => c575 h _x27 h12 _x38 _x40 t h14
  have h16 : ¬ p true 3 4 := fun t => c5884 h _x36 h3 t _x5 _x23 _x38 h13 _x27 _x29
  have h17 : ¬ p true 2 5 := fun t => c279 h _x27 h13 _x29 _x38 t _x36
  have h18 : ¬ p true 0 5 := fun t => c339 h t _x23 _x36 h14 _x29 _x38
  exact c1790 h h15 _x34 h16 h7 h18 _x31 h17 _x42
theorem c5981 (_x36 : p true 2 6) (_x42 : ¬ p true 5 6) (_x31 : ¬ p true 1 5) (_x18 : ¬ p false 3 6) (_x40 : p true 4 5) (_x5 : p false 0 5) (_x16 : p false 3 4) (_x23 : p true 0 2) (_x17 : ¬ p false 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h4 : ¬ p true 2 4 := fun t => c639 h _x27 _x23 t _x40 h2 h3
  have h5 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h4)
  have h6 : ¬ p false 2 3 := fun t => c5792 h t _x29 h2 _x23
  have h7 : p true 2 3 := Classical.byContradiction (fun t => c12 h h6 t)
  have h8 : ¬ p true 4 6 := fun t => c627 h _x27 _x23 h7 h2 _x40 t
  have h9 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h8)
  have h10 : ¬ p true 0 4 := fun t => c725 h _x27 t _x40 h2 h7 _x36
  have h11 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h10)
  have h12 : ¬ p false 1 2 := fun t => c5980 h t _x36 _x42 _x31 h4 _x40 _x5 _x16 _x23 h2 _x27 _x29
  have h13 : p true 1 2 := Classical.byContradiction (fun t => c7 h h12 t)
  have h14 : ¬ p true 1 4 := fun t => c781 h t h13 _x36 h3 h2 _x40
  have h15 : ¬ p true 0 5 := fun t => c379 h _x27 t h2 _x29 h13 _x36
  have h16 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h14)
  have h17 : p true 2 5 := Classical.byContradiction (fun t => c1805 h h10 h14 h4 h8 h15 _x31 t _x42)
  have h18 : ¬ p true 1 6 := fun t => c335 h _x27 _x23 h17 h2 _x29 t
  have h19 : ¬ p true 0 1 := fun t => c267 h _x27 t h13 h17 h2 h3
  have h20 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h18)
  have h21 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h19)
  have h22 : ¬ p false 0 2 := fun t => c444 h _x5 t h5 h16 h20 h0
  have h23 : ¬ p false 0 3 := fun t => c568 h _x5 t _x16 h9 h20 h1
  have h24 : ¬ p false 2 5 := fun t => c422 h _x5 h21 h20 h9 h5 t
  have h25 : ¬ p false 2 6 := fun t => c480 h _x5 h11 h5 t h20 h1
  have h26 : ¬ p false 1 3 := fun t => c596 h _x5 h11 _x16 t h20 h0
  exact c1424 h h22 h12 h24 h25 h23 h26 _x17 _x18
theorem c5982 (_x28 : p true 1 2) (_x24 : p true 0 3) (_x15 : p false 2 6) (_x42 : ¬ p true 5 6) (_x31 : ¬ p true 1 5) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x5 : p false 0 5) (_x23 : p true 0 2) (_x38 : p true 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h1 : ¬ p true 2 4 := fun t => c639 h _x27 _x23 t _x40 _x38 _x39
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h1)
  have h3 : ¬ p false 2 3 := fun t => c5792 h t _x29 _x38 _x23
  have h4 : p true 2 3 := Classical.byContradiction (fun t => c12 h h3 t)
  have h5 : ¬ p true 4 6 := fun t => c627 h _x27 _x23 h4 _x38 _x40 t
  have h6 : ¬ p true 0 4 := fun t => c73 h t _x23 _x28 _x29 _x38 _x40
  have h7 : ¬ p true 1 4 := fun t => c77 h _x24 _x23 _x28 t _x40 _x38
  have h8 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h6)
  have h9 : ¬ p false 1 6 := fun t => c480 h _x5 h8 h2 _x15 t h0
  have h10 : p true 1 6 := Classical.byContradiction (fun t => c11 h h9 t)
  have h11 : ¬ p true 2 5 := fun t => c335 h _x27 _x23 t _x38 _x29 h10
  have h12 : ¬ p true 0 5 := fun t => c319 h t _x23 _x28 h10 _x39 _x38
  exact c1805 h h6 h7 h1 h5 h12 _x31 h11 _x42
theorem c5983 (_x31 : ¬ p true 1 5) (_x40 : p true 4 5) (_x5 : p false 0 5) (_x23 : p true 0 2) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h2 : ¬ p false 3 6 := fun t => c5978 h t _x40 _x5 _x23 _x17 _x6 _x29
  have h3 : p true 3 6 := Classical.byContradiction (fun t => c18 h h2 t)
  have h4 : ¬ p true 2 4 := fun t => c639 h h1 _x23 t _x40 h0 h3
  have h5 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h4)
  have h6 : ¬ p false 2 3 := fun t => c5792 h t _x29 h0 _x23
  have h7 : p true 2 3 := Classical.byContradiction (fun t => c12 h h6 t)
  have h8 : ¬ p true 4 6 := fun t => c627 h h1 _x23 h7 h0 _x40 t
  have h9 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h8)
  have h10 : p false 3 4 := Classical.byContradiction (fun t => c5970 h t _x23 _x17 _x6 _x29)
  have h11 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h12 : ¬ p true 5 6 := fun t => c5979 h t _x31 _x40 _x5 _x23 _x17 _x6 _x29
  have h13 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h12)
  have h14 : ¬ p true 2 6 := fun t => c5981 h t h12 _x31 h2 _x40 _x5 h10 _x23 _x17 h1 _x29
  have h15 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h14)
  have h16 : ¬ p false 0 3 := fun t => c684 h _x5 t h10 h5 h15 h13
  have h17 : ¬ p false 1 3 := fun t => c804 h h11 t h10 h5 h15 h13
  have h18 : p true 0 3 := Classical.byContradiction (fun t => c3 h h16 t)
  have h19 : ¬ p true 1 2 := fun t => c5982 h t h18 h15 h12 _x31 h3 _x40 _x5 _x23 h0 h1 _x29
  have h20 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h19)
  have h21 : ¬ p false 0 4 := fun t => c488 h _x5 t h9 h15 h20 h11
  have h22 : ¬ p false 0 1 := fun t => c384 h _x5 t h20 h5 h9 h13
  have h23 : p true 0 4 := Classical.byContradiction (fun t => c4 h h21 t)
  have h24 : p false 0 2 := Classical.byContradiction (fun t => c979 h h22 t h21 _x6 h17 h6 _x17 h2)
  have h25 : ¬ p true 1 6 := fun t => c605 h h1 h23 _x40 h0 _x29 t
  have h26 : ¬ p false 1 6 := fun t => c448 h _x5 h24 h5 h9 t h11
  exact c11 h h26 h25
theorem c5984 (_x40 : p true 4 5) (_x5 : p false 0 5) (_x23 : p true 0 2) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : ¬ p false 2 3 := fun t => c5792 h t _x29 h0 _x23
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c12 h h1 t)
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h4 : ¬ p true 4 6 := fun t => c627 h h3 _x23 h2 h0 _x40 t
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h4)
  have h6 : ¬ p false 3 6 := fun t => c5978 h t _x40 _x5 _x23 _x17 _x6 _x29
  have h7 : p true 3 6 := Classical.byContradiction (fun t => c18 h h6 t)
  have h8 : p true 1 5 := Classical.byContradiction (fun t => c5983 h t _x40 _x5 _x23 _x17 _x6 _x29)
  have h9 : ¬ p true 1 6 := fun t => c327 h h3 _x23 h2 h0 h8 t
  have h10 : ¬ p true 0 4 := fun t => c85 h t _x23 h2 _x29 h8 _x40
  have h11 : ¬ p true 1 2 := fun t => c315 h h3 _x23 t h8 h0 h7
  have h12 : ¬ p true 2 5 := fun t => c331 h h3 _x23 t h8 _x29 h7
  have h13 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h9)
  have h14 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h10)
  have h15 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h11)
  have h16 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h12)
  exact c486 h _x5 h14 h5 h13 h15 h16
theorem c5985 (_x39 : p true 3 6) (_x4 : p false 0 4) (_x28 : ¬ p true 1 2) (_x31 : p true 1 5) (_x40 : ¬ p true 4 5) (_x5 : p false 0 5) (_x23 : p true 0 2) (_x38 : p true 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h1 : ¬ p false 2 3 := fun t => c5792 h t _x29 _x38 _x23
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c12 h h1 t)
  have h3 : ¬ p true 1 6 := fun t => c327 h _x27 _x23 h2 _x38 _x31 t
  have h4 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h3)
  have h5 : ¬ p true 5 6 := fun t => c323 h _x27 _x23 h2 _x29 _x31 t
  have h6 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h5)
  have h7 : ¬ p false 2 4 := fun t => c476 h _x5 _x4 t h0 h4 h6
  have h8 : p true 2 4 := Classical.byContradiction (fun t => c13 h h7 t)
  have h9 : ¬ p true 1 4 := fun t => c211 h _x27 _x23 h8 t _x29 _x39
  have h10 : ¬ p true 2 5 := fun t => c331 h _x27 _x23 t _x31 _x29 _x39
  have h11 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h9)
  have h12 : ¬ p false 2 6 := fun t => c468 h _x5 _x4 h11 h0 t h6
  have h13 : p true 2 6 := Classical.byContradiction (fun t => c15 h h12 t)
  have h14 : ¬ p true 0 1 := fun t => c291 h _x27 t _x31 _x38 h2 h13
  have h15 : ¬ p true 0 5 := fun t => c373 h _x27 t _x31 _x29 h2 h13
  exact c1349 h h14 _x28 h9 h3 h15 h10 _x40 h5
theorem c5986 (_x4 : p false 0 4) (_x28 : ¬ p true 1 2) (_x31 : p true 1 5) (_x40 : ¬ p true 4 5) (_x5 : p false 0 5) (_x16 : p false 3 4) (_x23 : p true 0 2) (_x38 : p true 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h1 : ¬ p false 2 3 := fun t => c5792 h t _x29 _x38 _x23
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c12 h h1 t)
  have h3 : ¬ p true 5 6 := fun t => c323 h _x27 _x23 h2 _x29 _x31 t
  have h4 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h3)
  have h5 : ¬ p true 1 6 := fun t => c327 h _x27 _x23 h2 _x38 _x31 t
  have h6 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h5)
  have h7 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h8 : ¬ p false 0 2 := fun t => c440 h _x4 t h0 h6 h4 h7
  have h9 : ¬ p false 2 4 := fun t => c476 h _x5 _x4 t h0 h6 h4
  have h10 : ¬ p false 1 3 := fun t => c596 h _x5 _x4 _x16 t h6 h4
  have h11 : ¬ p true 3 6 := fun t => c5985 h t _x4 _x28 _x31 _x40 _x5 _x23 _x38 _x27 _x29
  have h12 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h11)
  have h13 : ¬ p false 0 1 := fun t => c538 h _x5 t h6 h12 _x16 h7
  have h14 : ¬ p false 1 5 := fun t => c600 h _x5 _x4 _x16 h12 h6 t
  have h15 : ¬ p false 2 5 := fun t => c770 h h6 h0 t h7 _x16 h12
  have h16 : p true 0 1 := Classical.byContradiction (fun t => c1 h h13 t)
  have h17 : p false 1 4 := Classical.byContradiction (fun t => c1186 h h13 h10 t h14 h8 h1 h9 h15)
  have h18 : ¬ p true 2 6 := fun t => c291 h _x27 h16 _x31 _x38 h2 t
  have h19 : ¬ p false 2 6 := fun t => c468 h _x5 _x4 h17 h0 t h4
  exact c15 h h19 h18
theorem c5987 (_x39 : ¬ p true 3 6) (_x28 : ¬ p true 1 2) (_x31 : p true 1 5) (_x40 : ¬ p true 4 5) (_x5 : p false 0 5) (_x16 : p false 3 4) (_x23 : p true 0 2) (_x38 : p true 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 2 3 := fun t => c5792 h t _x29 _x38 _x23
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c12 h h0 t)
  have h2 : ¬ p false 0 4 := fun t => c5986 h t _x28 _x31 _x40 _x5 _x16 _x23 _x38 _x27 _x29
  have h3 : p true 0 4 := Classical.byContradiction (fun t => c4 h h2 t)
  have h4 : ¬ p true 1 4 := fun t => c89 h h3 _x23 h1 _x38 _x31 t
  have h5 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h6 : ¬ p true 1 6 := fun t => c327 h _x27 _x23 h1 _x38 _x31 t
  have h7 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h6)
  have h8 : ¬ p true 5 6 := fun t => c323 h _x27 _x23 h1 _x29 _x31 t
  have h9 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h10 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h11 : ¬ p false 0 1 := fun t => c538 h _x5 t h7 h10 _x16 h9
  have h12 : ¬ p false 2 5 := fun t => c770 h h7 h5 t h9 _x16 h10
  have h13 : p true 0 1 := Classical.byContradiction (fun t => c1 h h11 t)
  have h14 : p true 2 5 := Classical.byContradiction (fun t => c14 h h12 t)
  have h15 : ¬ p true 2 4 := fun t => c63 h h3 h13 _x31 _x38 h1 t
  have h16 : ¬ p true 2 6 := fun t => c291 h _x27 h13 _x31 _x38 h1 t
  have h17 : ¬ p true 3 4 := fun t => c99 h h3 _x23 h14 _x31 _x29 t
  exact c1837 h h4 h15 h17 _x40 h6 h16 _x39 h8
theorem c5988 (_x15 : p false 2 6) (_x28 : ¬ p true 1 2) (_x31 : p true 1 5) (_x5 : p false 0 5) (_x23 : p true 0 2) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c5970 h t _x23 _x17 _x6 _x29)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : ¬ p false 2 3 := fun t => c5792 h t _x29 h2 _x23
  have h4 : p true 2 3 := Classical.byContradiction (fun t => c12 h h3 t)
  have h5 : ¬ p true 5 6 := fun t => c323 h h1 _x23 h4 _x29 _x31 t
  have h6 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h5)
  have h7 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h8 : ¬ p true 4 5 := fun t => c5984 h t _x5 _x23 _x17 _x6 _x29
  have h9 : ¬ p false 0 4 := fun t => c5986 h t _x28 _x31 h8 _x5 h0 _x23 h2 h1 _x29
  have h10 : p true 0 4 := Classical.byContradiction (fun t => c4 h h9 t)
  have h11 : ¬ p true 1 4 := fun t => c89 h h10 _x23 h4 h2 _x31 t
  have h12 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h11)
  have h13 : p true 3 6 := Classical.byContradiction (fun t => c5987 h t _x28 _x31 h8 _x5 h0 _x23 h2 h1 _x29)
  have h14 : ¬ p true 2 5 := fun t => c331 h h1 _x23 t _x31 _x29 h13
  have h15 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h14)
  have h16 : ¬ p false 3 6 := fun t => c774 h h12 h7 h15 h6 t h0
  have h17 : ¬ p true 1 6 := fun t => c327 h h1 _x23 h4 h2 _x31 t
  have h18 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h17)
  have h19 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h8)
  have h20 : ¬ p false 1 3 := fun t => c788 h t h7 _x15 h6 h19 h0
  have h21 : ¬ p false 0 2 := fun t => c458 h _x5 t _x15 h18 h12 h19
  have h22 : p false 0 1 := Classical.byContradiction (fun t => c979 h t h21 h9 _x6 h20 h3 _x17 h16)
  have h23 : ¬ p false 4 6 := fun t => c390 h _x5 h22 h7 _x15 t h19
  have h24 : ¬ p false 2 4 := fun t => c396 h _x5 h22 h12 t _x15 h6
  have h25 : p true 4 6 := Classical.byContradiction (fun t => c20 h h23 t)
  have h26 : p true 2 4 := Classical.byContradiction (fun t => c13 h h24 t)
  have h27 : ¬ p true 0 1 := fun t => c155 h h1 t _x29 h4 h26 h25
  have h28 : ¬ p true 0 5 := fun t => c643 h t _x23 h26 h25 h13 h2
  exact c1349 h h27 _x28 h11 h17 h28 h14 h8 h5
theorem c5989 (_x28 : ¬ p true 1 2) (_x31 : p true 1 5) (_x5 : p false 0 5) (_x23 : p true 0 2) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : ¬ p false 2 3 := fun t => c5792 h t _x29 h1 _x23
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c12 h h2 t)
  have h4 : ¬ p true 5 6 := fun t => c323 h h0 _x23 h3 _x29 _x31 t
  have h5 : ¬ p true 1 6 := fun t => c327 h h0 _x23 h3 h1 _x31 t
  have h6 : ¬ p true 4 5 := fun t => c5984 h t _x5 _x23 _x17 _x6 _x29
  have h7 : p false 3 4 := Classical.byContradiction (fun t => c5970 h t _x23 _x17 _x6 _x29)
  have h8 : ¬ p false 0 4 := fun t => c5986 h t _x28 _x31 h6 _x5 h7 _x23 h1 h0 _x29
  have h9 : p true 0 4 := Classical.byContradiction (fun t => c4 h h8 t)
  have h10 : ¬ p true 1 4 := fun t => c89 h h9 _x23 h3 h1 _x31 t
  have h11 : p true 3 6 := Classical.byContradiction (fun t => c5987 h t _x28 _x31 h6 _x5 h7 _x23 h1 h0 _x29)
  have h12 : ¬ p true 2 5 := fun t => c331 h h0 _x23 t _x31 _x29 h11
  have h13 : ¬ p false 2 6 := fun t => c5988 h t _x28 _x31 _x5 _x23 _x17 _x6 _x29
  have h14 : p true 2 6 := Classical.byContradiction (fun t => c15 h h13 t)
  have h15 : ¬ p true 0 1 := fun t => c291 h h0 t _x31 h1 h3 h14
  have h16 : ¬ p true 0 5 := fun t => c373 h h0 t _x31 _x29 h3 h14
  exact c1349 h h15 _x28 h10 h5 h16 h12 h6 h4
theorem c5990 (_x25 : p true 0 4) (_x36 : ¬ p true 2 6) (_x22 : p true 0 1) (_x39 : ¬ p true 3 6) (_x28 : p true 1 2) (_x42 : ¬ p true 5 6) (_x32 : ¬ p true 1 6) (_x31 : p true 1 5) (_x40 : ¬ p true 4 5) (_x33 : p true 2 3) (_x23 : p true 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p true 3 4 := fun t => c79 h _x25 _x23 _x28 _x31 _x38 t
  have h1 : ¬ p true 1 4 := fun t => c89 h _x25 _x23 _x33 _x38 _x31 t
  have h2 : ¬ p true 2 4 := fun t => c63 h _x25 _x22 _x31 _x38 _x33 t
  exact c1837 h h1 h2 h0 _x40 _x32 _x36 _x39 _x42
theorem c5991 (_x31 : p true 1 5) (_x5 : p false 0 5) (_x23 : p true 0 2) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 4 5 := fun t => c5984 h t _x5 _x23 _x17 _x6 _x29
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h0)
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c5970 h t _x23 _x17 _x6 _x29)
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h4 : ¬ p false 2 3 := fun t => c5792 h t _x29 h3 _x23
  have h5 : p true 2 3 := Classical.byContradiction (fun t => c12 h h4 t)
  have h6 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h7 : ¬ p true 1 6 := fun t => c327 h h6 _x23 h5 h3 _x31 t
  have h8 : ¬ p true 5 6 := fun t => c323 h h6 _x23 h5 _x29 _x31 t
  have h9 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h7)
  have h10 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h8)
  have h11 : p true 1 2 := Classical.byContradiction (fun t => c5989 h t _x31 _x5 _x23 _x17 _x6 _x29)
  have h12 : ¬ p true 3 6 := fun t => c315 h h6 _x23 h11 _x31 h3 t
  have h13 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h12)
  have h14 : ¬ p false 0 1 := fun t => c538 h _x5 t h9 h13 h2 h1
  have h15 : p true 0 1 := Classical.byContradiction (fun t => c1 h h14 t)
  have h16 : ¬ p true 2 6 := fun t => c291 h h6 h15 _x31 h3 h5 t
  have h17 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h16)
  have h18 : ¬ p false 0 2 := fun t => c658 h _x5 t h17 h13 h2 h1
  have h19 : ¬ p true 0 4 := fun t => c5990 h t h16 h15 h12 h11 h8 h7 _x31 h0 h5 _x23 h3
  have h20 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h19)
  have h21 : ¬ p false 1 3 := fun t => c596 h _x5 h20 h2 t h9 h10
  have h22 : ¬ p false 1 5 := fun t => c600 h _x5 h20 h2 h13 h9 t
  have h23 : ¬ p false 2 5 := fun t => c720 h _x5 h20 h2 h13 h17 t
  have h24 : p true 2 5 := Classical.byContradiction (fun t => c14 h h23 t)
  have h25 : ¬ p true 3 4 := fun t => c5874 h h23 h18 _x17 h14 _x6 h19 t h9 _x29
  have h26 : p true 2 4 := Classical.byContradiction (fun t => c1842 h h19 t h25 h0 h7 h16 h12 h8)
  have h27 : p true 1 4 := Classical.byContradiction (fun t => c1847 h h19 t h25 h0 h7 h16 h12 h8)
  have h28 : ¬ p true 0 3 := fun t => c49 h t h15 h27 h26 h24 h3
  have h29 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h28)
  have h30 : ¬ p false 1 4 := fun t => c564 h _x5 h29 h2 t h9 h10
  have h31 : ¬ p false 2 4 := fun t => c684 h _x5 h29 h2 t h17 h10
  exact c1186 h h14 h21 h30 h22 h18 h4 h31 h23
theorem c5992 (_x30 : p true 1 4) (_x25 : p true 0 4) (_x32 : ¬ p true 1 6) (_x36 : ¬ p true 2 6) (_x39 : ¬ p true 3 6) (_x28 : p true 1 2) (_x31 : ¬ p true 1 5) (_x40 : ¬ p true 4 5) (_x23 : p true 0 2) (_x38 : p true 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 2 3 := fun t => c5792 h t _x29 _x38 _x23
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c12 h h0 t)
  have h2 : ¬ p true 4 6 := fun t => c203 h _x27 _x23 h1 _x29 _x30 t
  have h3 : ¬ p true 0 5 := fun t => c131 h t _x25 _x30 _x28 h1 _x38
  have h4 : ¬ p true 2 5 := fun t => c103 h _x25 _x23 t _x38 _x29 _x30
  exact c1902 h h3 _x31 h4 _x40 _x32 _x36 _x39 h2
theorem c5993 (_x32 : ¬ p true 1 6) (_x22 : p true 0 1) (_x36 : ¬ p true 2 6) (_x39 : ¬ p true 3 6) (_x28 : p true 1 2) (_x31 : ¬ p true 1 5) (_x40 : ¬ p true 4 5) (_x5 : p false 0 5) (_x16 : p false 3 4) (_x23 : p true 0 2) (_x38 : p true 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h1 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h2 : ¬ p true 5 6 := fun t => c311 h _x27 _x23 _x28 _x29 _x38 t
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h4 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h5 : ¬ p false 0 4 := fun t => c600 h _x5 t _x16 h1 h4 h3
  have h6 : p true 0 4 := Classical.byContradiction (fun t => c4 h h5 t)
  have h7 : ¬ p true 1 4 := fun t => c5992 h t h6 _x32 _x36 _x39 _x28 _x31 _x40 _x23 _x38 _x27 _x29
  have h8 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h7)
  have h9 : ¬ p false 2 5 := fun t => c840 h h3 h8 _x16 h1 h0 t
  have h10 : p true 2 5 := Classical.byContradiction (fun t => c14 h h9 t)
  have h11 : ¬ p true 2 4 := fun t => c43 h h6 _x22 _x29 _x38 h10 t
  have h12 : ¬ p true 3 4 := fun t => c31 h h6 _x22 _x28 h10 _x38 t
  exact c1837 h h7 h11 h12 _x40 _x32 _x36 _x39 h2
theorem c5994 (_x32 : p true 1 6) (_x7 : ¬ p false 1 2) (_x2 : ¬ p false 0 2) (_x15 : p false 2 6) (_x18 : p false 3 6) (_x10 : p false 1 5) (_x5 : p false 0 5) (_x16 : p false 3 4) (_x23 : p true 0 2) (_x38 : p true 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 2 3 := fun t => c5792 h t _x29 _x38 _x23
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c12 h h0 t)
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h3 : ¬ p true 2 5 := fun t => c335 h h2 _x23 t _x38 _x29 _x32
  have h4 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h3)
  have h5 : ¬ p false 0 4 := fun t => c720 h _x5 t _x16 _x18 _x15 h4
  have h6 : ¬ p false 1 4 := fun t => c840 h _x10 t _x16 _x18 _x15 h4
  have h7 : p true 0 4 := Classical.byContradiction (fun t => c4 h h5 t)
  have h8 : ¬ p true 4 6 := fun t => c205 h h7 _x23 h1 _x29 _x32 t
  have h9 : ¬ p true 2 4 := fun t => c257 h h2 h7 t h1 _x29 _x32
  have h10 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h8)
  have h11 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h9)
  have h12 : ¬ p false 0 3 := fun t => c688 h _x5 t _x16 h10 _x15 h4
  have h13 : ¬ p false 1 3 := fun t => c822 h _x10 t _x18 h10 h11 h4
  have h14 : ¬ p false 1 6 := fun t => c852 h t _x10 h4 h11 _x16 _x18
  exact c880 h _x2 h12 h5 _x6 _x7 h13 h6 h14
theorem c5995 (_x36 : ¬ p true 2 6) (_x39 : ¬ p true 3 6) (_x28 : p true 1 2) (_x31 : ¬ p true 1 5) (_x40 : ¬ p true 4 5) (_x5 : p false 0 5) (_x16 : p false 3 4) (_x23 : p true 0 2) (_x38 : p true 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h4 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h5 : ¬ p false 0 2 := fun t => c658 h _x5 t h4 h0 _x16 h2
  have h6 : ¬ p false 1 2 := fun t => c778 h h1 t h4 h0 _x16 h2
  have h7 : ¬ p true 1 6 := fun t => c5994 h t h6 h5 h4 h0 h1 _x5 _x16 _x23 _x38 _x6 _x29
  have h8 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h7)
  have h9 : ¬ p true 0 1 := fun t => c5993 h h7 t _x36 _x39 _x28 _x31 _x40 _x5 _x16 _x23 _x38 h3 _x29
  have h10 : ¬ p false 0 1 := fun t => c538 h _x5 t h8 h0 _x16 h2
  exact c1 h h10 h9
theorem c5996 (_x11 : p false 1 6) (_x36 : p true 2 6) (_x18 : p false 3 6) (_x10 : p false 1 5) (_x19 : p false 4 5) (_x5 : p false 0 5) (_x16 : p false 3 4) (_x12 : ¬ p false 2 3) (_x38 : p true 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h2 : ¬ p false 0 1 := fun t => c538 h _x5 t _x11 _x18 _x16 _x19
  have h3 : ¬ p false 0 4 := fun t => c600 h _x5 t _x16 _x18 _x11 _x10
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h h2 t)
  have h5 : p true 0 4 := Classical.byContradiction (fun t => c4 h h3 t)
  have h6 : ¬ p true 4 6 := fun t => c157 h h5 h4 _x29 h0 _x36 t
  have h7 : ¬ p true 2 5 := fun t => c279 h h1 h4 _x29 _x38 t _x36
  have h8 : ¬ p true 1 4 := fun t => c253 h h1 h5 t _x29 h0 _x36
  have h9 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h6)
  have h10 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h7)
  have h11 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h8)
  have h12 : ¬ p false 0 3 := fun t => c568 h _x5 t _x16 h9 _x11 _x10
  have h13 : ¬ p false 1 2 := fun t => c770 h _x11 t h10 _x19 _x16 _x18
  have h14 : ¬ p false 2 4 := fun t => c852 h _x11 _x10 h10 t _x16 _x18
  have h15 : ¬ p false 2 6 := fun t => c840 h _x10 h11 _x16 _x18 t h10
  exact c930 h h2 h12 h3 _x6 h13 _x12 h14 h15
theorem c5997 (_x25 : p true 0 4) (_x35 : ¬ p true 2 5) (_x32 : p true 1 6) (_x26 : ¬ p true 0 5) (_x36 : p true 2 6) (_x42 : ¬ p true 5 6) (_x28 : p true 1 2) (_x31 : ¬ p true 1 5) (_x33 : p true 2 3) (_x23 : p true 0 2) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 4 6 := fun t => c205 h _x25 _x23 _x33 _x29 _x32 t
  have h1 : ¬ p true 3 4 := fun t => c259 h _x27 _x25 t _x29 _x28 _x36
  have h2 : ¬ p true 2 4 := fun t => c257 h _x27 _x25 t _x33 _x29 _x32
  have h3 : ¬ p true 1 4 := fun t => c253 h _x27 _x25 t _x29 _x33 _x36
  exact c1790 h h3 h2 h1 h0 _x26 _x31 _x35 _x42
theorem c5998 (_x41 : ¬ p true 4 6) (_x1 : ¬ p false 0 1) (_x15 : ¬ p false 2 6) (_x37 : ¬ p true 3 4) (_x2 : ¬ p false 0 2) (_x25 : ¬ p true 0 4) (_x35 : ¬ p true 2 5) (_x11 : ¬ p false 1 6) (_x26 : ¬ p true 0 5) (_x36 : p true 2 6) (_x18 : p false 3 6) (_x42 : ¬ p true 5 6) (_x31 : ¬ p true 1 5) (_x5 : p false 0 5) (_x12 : ¬ p false 2 3) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h4 : p true 1 4 := Classical.byContradiction (fun t => c1800 h _x25 t _x37 _x41 _x26 _x31 _x35 _x42)
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c1795 h _x25 t _x37 _x41 _x26 _x31 _x35 _x42)
  have h6 : ¬ p false 1 3 := fun t => c608 h _x5 h0 h3 _x18 t h2
  have h7 : ¬ p true 0 3 := fun t => c231 h _x27 t _x29 h4 h5 _x36
  have h8 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h7)
  have h9 : ¬ p false 1 4 := fun t => c582 h _x5 h8 _x18 h3 t h2
  have h10 : ¬ p false 2 4 := fun t => c702 h _x5 h8 _x18 h3 t h1
  exact c1180 h _x1 h6 h9 _x11 _x2 _x12 h10 _x15
theorem c5999 (_x41 : p true 4 6) (_x37 : ¬ p true 3 4) (_x22 : p true 0 1) (_x25 : ¬ p true 0 4) (_x35 : ¬ p true 2 5) (_x26 : ¬ p true 0 5) (_x42 : ¬ p true 5 6) (_x31 : ¬ p true 1 5) (_x33 : p true 2 3) (_x23 : p true 0 2) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 1 4 := fun t => c203 h _x27 _x23 _x33 _x29 t _x41
  have h1 : ¬ p true 2 4 := fun t => c155 h _x27 _x22 _x29 _x33 t _x41
  exact c1810 h _x25 h0 h1 _x37 _x26 _x31 _x35 _x42
theorem c6000 (_x39 : ¬ p true 3 6) (_x28 : p true 1 2) (_x31 : ¬ p true 1 5) (_x40 : ¬ p true 4 5) (_x5 : p false 0 5) (_x16 : p false 3 4) (_x23 : p true 0 2) (_x38 : p true 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h1 : ¬ p true 5 6 := fun t => c311 h h0 _x23 _x28 _x29 _x38 t
  have h2 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h1)
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h5 : ¬ p false 2 3 := fun t => c5792 h t _x29 _x38 _x23
  have h6 : p true 2 3 := Classical.byContradiction (fun t => c12 h h5 t)
  have h7 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h8 : p true 2 6 := Classical.byContradiction (fun t => c5995 h t _x39 _x28 _x31 _x40 _x5 _x16 _x23 _x38 _x6 _x29)
  have h9 : ¬ p true 0 5 := fun t => c379 h h0 t _x38 _x29 _x28 h8
  have h10 : ¬ p false 1 6 := fun t => c5996 h t h8 h7 h3 h4 _x5 _x16 h5 _x38 _x6 _x29
  have h11 : p true 1 6 := Classical.byContradiction (fun t => c11 h h10 t)
  have h12 : ¬ p true 2 5 := fun t => c335 h h0 _x23 t _x38 _x29 h11
  have h13 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h12)
  have h14 : ¬ p true 0 4 := fun t => c5997 h t h12 h11 h9 h8 h1 _x28 _x31 h6 _x23 h0 _x29
  have h15 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h14)
  have h16 : ¬ p false 0 2 := fun t => c654 h h15 t h13 h2 h7 _x16
  have h17 : ¬ p false 0 1 := fun t => c534 h h15 t h3 h2 h7 _x16
  have h18 : ¬ p false 2 6 := fun t => c720 h _x5 h15 _x16 h7 t h13
  have h19 : p true 0 1 := Classical.byContradiction (fun t => c1 h h17 t)
  have h20 : ¬ p true 3 4 := fun t => c5884 h h8 h15 t _x5 _x23 _x38 h19 h0 _x29
  have h21 : ¬ p true 4 6 := fun t => c5999 h t h20 h19 h14 h12 h9 h1 _x31 h6 _x23 h0 _x29
  exact c5998 h h21 h17 h18 h20 h16 h14 h12 h10 h9 h8 h7 h1 _x31 _x5 h5 h0 _x29
theorem c6001 (_x37 : ¬ p true 3 4) (_x41 : ¬ p true 4 6) (_x25 : ¬ p true 0 4) (_x35 : ¬ p true 2 5) (_x26 : ¬ p true 0 5) (_x39 : p true 3 6) (_x42 : ¬ p true 5 6) (_x31 : ¬ p true 1 5) (_x23 : p true 0 2) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c1800 h _x25 t _x37 _x41 _x26 _x31 _x35 _x42)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c1795 h _x25 t _x37 _x41 _x26 _x31 _x35 _x42)
  exact c211 h _x27 _x23 h1 h0 _x29 _x39
theorem c6002 (_x41 : ¬ p true 4 6) (_x25 : ¬ p true 0 4) (_x35 : ¬ p true 2 5) (_x32 : p true 1 6) (_x26 : ¬ p true 0 5) (_x39 : p true 3 6) (_x42 : ¬ p true 5 6) (_x31 : ¬ p true 1 5) (_x33 : p true 2 3) (_x23 : p true 0 2) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 4 := Classical.byContradiction (fun t => c6001 h t _x41 _x25 _x35 _x26 _x39 _x42 _x31 _x23 _x27 _x29)
  have h1 : ¬ p true 1 4 := fun t => c207 h _x27 _x23 _x33 h0 t _x32
  have h2 : ¬ p true 2 4 := fun t => c215 h _x27 _x23 t h0 _x29 _x32
  exact c1805 h _x25 h1 h2 _x41 _x26 _x31 _x35 _x42
theorem c6003 (_x32 : p true 1 6) (_x36 : p true 2 6) (_x39 : p true 3 6) (_x28 : p true 1 2) (_x31 : ¬ p true 1 5) (_x19 : p false 4 5) (_x5 : p false 0 5) (_x16 : p false 3 4) (_x23 : p true 0 2) (_x38 : p true 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h1 : ¬ p true 0 5 := fun t => c379 h h0 t _x38 _x29 _x28 _x36
  have h2 : ¬ p true 5 6 := fun t => c311 h h0 _x23 _x28 _x29 _x38 t
  have h3 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h2)
  have h4 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h5 : ¬ p false 2 3 := fun t => c5792 h t _x29 _x38 _x23
  have h6 : p true 2 3 := Classical.byContradiction (fun t => c12 h h5 t)
  have h7 : ¬ p true 2 5 := fun t => c335 h h0 _x23 t _x38 _x29 _x32
  have h8 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h7)
  have h9 : ¬ p true 0 4 := fun t => c5997 h t h7 _x32 h1 _x36 h2 _x28 _x31 h6 _x23 h0 _x29
  have h10 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h9)
  have h11 : p true 4 6 := Classical.byContradiction (fun t => c6002 h t h9 h7 _x32 h1 _x39 h2 _x31 h6 _x23 h0 _x29)
  have h12 : ¬ p true 3 4 := fun t => c191 h h0 _x23 _x28 _x29 t h11
  have h13 : ¬ p true 1 4 := fun t => c203 h h0 _x23 h6 _x29 t h11
  have h14 : ¬ p true 0 1 := fun t => c5999 h h11 h12 t h9 h7 h1 h2 _x31 h6 _x23 h0 _x29
  have h15 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h13)
  have h16 : p true 2 4 := Classical.byContradiction (fun t => c1810 h h9 h13 t h12 h1 _x31 h7 h2)
  have h17 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h14)
  have h18 : ¬ p true 0 3 := fun t => c217 h t _x23 h16 h11 _x32 _x29
  have h19 : ¬ p false 3 6 := fun t => c516 h _x5 h17 h15 _x16 t h3
  have h20 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h18)
  have h21 : ¬ p false 0 2 := fun t => c4881 h h10 h20 h17 t
  have h22 : ¬ p false 4 6 := fun t => c536 h h20 h17 h4 h3 t _x16
  have h23 : ¬ p false 2 4 := fun t => c60 h h20 h17 h4 h8 t _x16
  have h24 : ¬ p false 1 2 := fun t => c32 h h20 h17 t h8 _x19 _x16
  have h25 : p false 1 6 := Classical.byContradiction (fun t => c1586 h h21 h24 h5 h23 _x6 t h19 h22)
  exact c564 h _x5 h20 _x16 h15 h25 h3
end A5.SevenCert
