import A5Seven083
namespace A5.SevenCert
variable {p : Coloring} (h : Bad p)
include h
theorem c18105 (_x24 : ¬ p true 0 3) (_x38 : p true 3 5) (_x2 : ¬ p false 0 2) (_x27 : ¬ p true 0 6) (_x23 : p true 0 2) (_x29 : ¬ p true 1 3) (_x25 : p true 0 4) (_x34 : p true 2 4) (_x16 : p false 3 4) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h3 : ¬ p true 1 6 := fun t => c461 h _x25 _x23 h2 t _x31 h1
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c18104 h t _x24 _x38 _x2 h0 _x23 _x25 _x16 _x19 _x31)
  have h5 : ¬ p true 4 6 := fun t => c413 h _x23 h4 _x31 h1 t h2
  have h6 : ¬ p true 5 6 := fun t => c415 h _x25 h4 _x31 t h2 _x34
  have h7 : ¬ p true 3 4 := fun t => c65 h _x23 h4 _x31 _x38 t _x34
  have h8 : ¬ p true 2 3 := fun t => c63 h _x25 h4 _x31 _x38 t _x34
  exact c1759 h _x24 _x29 h8 h7 _x27 h3 h5 h6
theorem c18106 (_x29 : ¬ p true 1 3) (_x25 : p true 0 4) (_x34 : p true 2 4) (_x14 : ¬ p false 2 5) (_x16 : p false 3 4) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h5 : p true 0 2 := Classical.byContradiction (fun t => c18088 h t _x29 _x25 _x34 _x14 _x16 _x19 _x31)
  have h6 : ¬ p true 1 6 := fun t => c461 h _x25 h5 h2 t _x31 h3
  have h7 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h6)
  have h8 : ¬ p true 0 6 := fun t => c18092 h t h5 _x25 _x34 _x14 _x16 _x19 _x31
  have h9 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h8)
  have h10 : ¬ p false 0 2 := fun t => c18084 h h9 h7 t h4 _x25 _x14 _x16 _x19 _x31
  have h11 : p true 3 5 := Classical.byContradiction (fun t => c18099 h t _x29 _x25 _x34 _x14 _x16 _x19 _x31)
  have h12 : ¬ p true 3 6 := fun t => c661 h _x25 h5 h2 t h11 h3
  have h13 : p true 0 3 := Classical.byContradiction (fun t => c18105 h t h11 h10 h8 h5 _x29 _x25 _x34 _x16 _x19 _x31)
  have h14 : ¬ p true 4 6 := fun t => c693 h _x25 h13 h11 h1 h2 t
  have h15 : ¬ p true 1 4 := fun t => c93 h h13 h5 _x34 t _x31 h11
  have h16 : ¬ p true 5 6 := fun t => c697 h _x25 h13 h11 t h2 _x34
  have h17 : ¬ p true 1 2 := fun t => c127 h _x25 h13 h11 _x31 t _x34
  have h18 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h14)
  have h19 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h15)
  have h20 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h16)
  have h21 : p true 0 1 := Classical.byContradiction (fun t => c1408 h t h17 _x29 h15 h8 h12 h14 h16)
  have h22 : ¬ p false 0 4 := fun t => c16224 h h13 _x34 h3 h9 h7 _x31 h1 t h21
  have h23 : ¬ p true 2 3 := fun t => c67 h h13 h21 _x31 h3 _x34 t
  have h24 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h23)
  have h25 : ¬ p false 0 1 := fun t => c142 h h9 t h0 h24 _x16 h18
  have h26 : ¬ p false 3 5 := fun t => c748 h h19 h0 h24 t h20 h18
  have h27 : ¬ p false 0 3 := fun t => c234 h h9 t h24 h0 h19 h18
  have h28 : ¬ p false 1 5 := fun t => c744 h t h0 h24 _x16 h18 h20
  exact c1086 h h25 h10 h27 h22 h28 _x14 h26 _x19
theorem c18107 (_x2 : p false 0 2) (_x1 : p false 0 1) (_x11 : p false 1 6) (_x38 : p true 3 5) (_x3 : p false 0 3) (_x18 : p false 3 6) (_x29 : p true 1 3) (_x25 : p true 0 4) (_x14 : ¬ p false 2 5) (_x16 : p false 3 4) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h3 : ¬ p false 4 6 := fun t => c200 h _x3 _x2 h0 _x11 t _x16
  have h4 : ¬ p false 3 5 := fun t => c318 h h2 _x2 h0 _x11 _x18 t
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c12544 h _x38 _x14 t _x25 _x2 _x1 h3)
  exact c17413 h _x16 h4 _x3 _x11 _x29 h5
theorem c18108 (_x38 : p true 3 5) (_x25 : p true 0 4) (_x34 : p true 2 4) (_x14 : ¬ p false 2 5) (_x16 : p false 3 4) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : p true 1 3 := Classical.byContradiction (fun t => c18106 h t _x25 _x34 _x14 _x16 _x19 _x31)
  have h2 : ¬ p true 0 3 := fun t => c113 h _x25 t h1 _x31 h0 _x34
  have h3 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h2)
  have h4 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h6 : ¬ p true 3 6 := fun t => c819 h _x31 h1 t h5 _x34 h4
  have h7 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h6)
  have h8 : ¬ p true 1 6 := fun t => c815 h t h1 _x38 h4 _x34 h5
  have h9 : ¬ p true 0 1 := fun t => c43 h _x25 t h1 _x38 h0 _x34
  have h10 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h8)
  have h11 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h9)
  have h12 : ¬ p false 0 2 := fun t => c18107 h t h11 h10 _x38 h3 h7 h1 _x25 _x14 _x16
  have h13 : p true 0 2 := Classical.byContradiction (fun t => c2 h h12 t)
  have h14 : ¬ p false 0 6 := fun t => c18104 h h9 h2 _x38 h12 t h13 _x25 _x16 _x19 _x31
  have h15 : ¬ p true 0 6 := fun t => c18092 h t h13 _x25 _x34 _x14 _x16 _x19 _x31
  exact c6 h h14 h15
theorem c18109 (_x11 : p false 1 6) (_x25 : p true 0 4) (_x34 : p true 2 4) (_x14 : ¬ p false 2 5) (_x16 : p false 3 4) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 3 5 := fun t => c18108 h t _x25 _x34 _x14 _x16 _x19 _x31
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h1)
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h5 : p true 1 3 := Classical.byContradiction (fun t => c18106 h t _x25 _x34 _x14 _x16 _x19 _x31)
  have h6 : ¬ p true 3 6 := fun t => c819 h _x31 h5 t h4 _x34 h3
  have h7 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h6)
  have h8 : ¬ p true 0 5 := fun t => c10284 h t h5
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h8)
  have h10 : ¬ p false 0 2 := fun t => c318 h h9 t h0 _x11 h7 h2
  have h11 : p true 0 2 := Classical.byContradiction (fun t => c2 h h10 t)
  have h12 : ¬ p true 0 6 := fun t => c18092 h t h11 _x25 _x34 _x14 _x16 _x19 _x31
  have h13 : ¬ p true 2 3 := fun t => c85 h _x25 h11 t h5 _x31 h3
  have h14 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h12)
  have h15 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h13)
  exact c380 h h14 h9 h2 h15 h0 _x11
theorem c18110 (_x22 : ¬ p true 0 1) (_x9 : ¬ p false 1 4) (_x27 : ¬ p true 0 6) (_x37 : ¬ p true 3 4) (_x23 : ¬ p true 0 2) (_x11 : ¬ p false 1 6) (_x38 : ¬ p true 3 5) (_x24 : ¬ p true 0 3) (_x39 : ¬ p true 3 6) (_x29 : p true 1 3) (_x25 : p true 0 4) (_x14 : ¬ p false 2 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h5 : ¬ p false 1 5 := fun t => c314 h h4 h2 h0 t h1 h3
  have h6 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h6)
  have h8 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h9 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h10 : ¬ p false 2 6 := fun t => c270 h h7 h9 h0 t h3 h1
  have h11 : p true 2 3 := Classical.byContradiction (fun t => c997 h _x22 _x23 h6 _x27 t _x37 _x38 _x39)
  have h12 : ¬ p true 4 6 := fun t => c12002 h h11 _x31 _x39 t _x24 _x25 h8 _x27 _x29
  have h13 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h12)
  exact c11998 h _x11 h10 _x9 h5 h13 _x25 h9 _x14 _x27 _x29
theorem c18111 (_x25 : p true 0 4) (_x34 : p true 2 4) (_x14 : ¬ p false 2 5) (_x16 : p false 3 4) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h4 : p true 1 3 := Classical.byContradiction (fun t => c18106 h t _x25 _x34 _x14 _x16 _x19 _x31)
  have h5 : ¬ p true 0 5 := fun t => c10284 h t h4
  have h6 : ¬ p true 3 6 := fun t => c819 h _x31 h4 t h2 _x34 h3
  have h7 : ¬ p true 0 3 := fun t => c113 h _x25 t h4 _x31 h1 _x34
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h5)
  have h9 : ¬ p true 3 5 := fun t => c18108 h t _x25 _x34 _x14 _x16 _x19 _x31
  have h10 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h9)
  have h11 : ¬ p false 1 6 := fun t => c18109 h t _x25 _x34 _x14 _x16 _x19 _x31
  have h12 : p true 1 6 := Classical.byContradiction (fun t => c11 h h11 t)
  have h13 : ¬ p true 0 2 := fun t => c461 h _x25 t h2 h12 _x31 h3
  have h14 : ¬ p true 3 4 := fun t => c807 h h12 h4 t h3 h1 h2
  have h15 : ¬ p true 0 6 := fun t => c479 h t _x25 _x34 h1 _x31 h12
  have h16 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h13)
  have h17 : ¬ p false 1 4 := fun t => c74 h h8 h16 h0 t _x16 h10
  have h18 : p true 0 1 := Classical.byContradiction (fun t => c18110 h t h17 h15 h14 h13 h11 h9 h7 h6 h4 _x25 _x14 _x31)
  exact c421 h _x25 h18 h12 h2 h1 h3
theorem c18112 (_x29 : p true 1 3) (_x3 : ¬ p false 0 3) (_x35 : p true 2 5) (_x36 : p true 2 6) (_x31 : p true 1 5) : False := by
  have h0 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c11931 h _x3 t _x29)
  exact c351 h h1 h0 _x29 _x31 _x35 _x36
theorem c18113 (_x27 : p true 0 6) (_x23 : ¬ p true 0 2) (_x2 : p false 0 2) (_x11 : ¬ p false 1 6) (_x34 : p true 2 4) (_x14 : ¬ p false 2 5) (_x16 : p false 3 4) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h2 : ¬ p true 0 4 := fun t => c18111 h t _x34 _x14 _x16 _x19 _x31
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c16879 h h2 t)
  have h4 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h2)
  have h5 : ¬ p false 0 3 := fun t => c4881 h h4 t h3 _x2
  have h6 : p true 0 3 := Classical.byContradiction (fun t => c3 h h5 t)
  have h7 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h8 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h9 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h10 : ¬ p true 1 3 := fun t => c18112 h t h5 h9 h8 _x31
  have h11 : ¬ p false 2 6 := fun t => c18074 h _x16 h3 _x34 h6 h7 _x14 _x23 h10 t h1 _x31
  have h12 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h10)
  have h13 : ¬ p true 0 1 := fun t => c411 h _x27 t _x31 h1 _x34 h8
  have h14 : ¬ p true 3 4 := fun t => c687 h _x27 h6 t h1 h9 h8
  have h15 : ¬ p true 3 5 := fun t => c695 h _x27 h6 t h1 _x34 h8
  have h16 : ¬ p true 2 3 := fun t => c359 h _x27 h6 t h9 _x31 h7
  have h17 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h15)
  have h18 : p true 0 5 := Classical.byContradiction (fun t => c1011 h h13 _x23 h2 t h10 h16 h14 h15)
  have h19 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h16)
  have h20 : ¬ p false 1 5 := fun t => c78 h h4 _x2 h0 t h17 _x16
  have h21 : ¬ p true 1 4 := fun t => c497 h _x27 h18 h9 _x34 t h7
  have h22 : ¬ p true 3 6 := fun t => c699 h h18 h6 t h8 _x34 h1
  have h23 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h21)
  have h24 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h22)
  have h25 : ¬ p false 0 6 := fun t => c250 h t h4 h23 h0 h19 h24
  have h26 : ¬ p false 0 5 := fun t => c74 h t _x2 h0 h23 _x16 h17
  have h27 : ¬ p false 4 6 := fun t => c192 h h4 _x2 h0 h12 h24 t
  exact c1880 h h26 h20 _x14 _x19 h25 _x11 h11 h27
theorem c18114 (_x26 : p true 0 5) (_x22 : ¬ p true 0 1) (_x42 : p true 5 6) (_x27 : ¬ p true 0 6) (_x23 : ¬ p true 0 2) (_x29 : ¬ p true 1 3) (_x24 : p true 0 3) (_x32 : p true 1 6) (_x25 : ¬ p true 0 4) (_x34 : p true 2 4) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h2 : ¬ p true 2 3 := fun t => c361 h _x26 _x24 t h0 _x32 _x31
  have h3 : ¬ p true 3 4 := fun t => c685 h _x26 _x24 t _x34 h0 _x42
  have h4 : ¬ p true 3 6 := fun t => c699 h _x26 _x24 t h0 _x34 h1
  exact c1005 h _x22 _x23 _x25 _x27 _x29 h2 h3 h4
theorem c18115 (_x17 : p false 3 5) (_x27 : ¬ p true 0 6) (_x23 : ¬ p true 0 2) (_x2 : p false 0 2) (_x32 : p true 1 6) (_x25 : ¬ p true 0 4) (_x34 : p true 2 4) (_x35 : p true 2 5) (_x16 : p false 3 4) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c16879 h _x25 t)
  have h3 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h4 : ¬ p false 0 3 := fun t => c4881 h h3 t h2 _x2
  have h5 : ¬ p true 1 3 := fun t => c18112 h t h4 _x35 h1 _x31
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h5)
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h8 : ¬ p false 4 6 := fun t => c190 h h7 _x2 h0 h6 _x16 t
  have h9 : p true 4 6 := Classical.byContradiction (fun t => c20 h h8 t)
  have h10 : p true 0 3 := Classical.byContradiction (fun t => c3 h h4 t)
  have h11 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h12 : ¬ p false 5 6 := fun t => c310 h h7 _x2 h0 h6 _x17 t
  have h13 : p true 5 6 := Classical.byContradiction (fun t => c21 h h12 t)
  have h14 : ¬ p true 0 1 := fun t => c16200 h h10 _x34 h13 h9 h11 _x27 _x32 _x31 h1 _x35 _x25 t
  have h15 : ¬ p true 0 5 := fun t => c18114 h t h14 h13 _x27 _x23 h5 h10 _x32 _x25 _x34 _x19 _x31
  have h16 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h15)
  have h17 : ¬ p false 1 4 := fun t => c16201 h t h16 _x2 h11 _x17 _x32 _x31 h1 h3
  have h18 : p true 3 5 := Classical.byContradiction (fun t => c18080 h t h7 h16 _x32 _x23 h6 _x34 _x35 _x16 _x19 _x31)
  have h19 : p true 1 4 := Classical.byContradiction (fun t => c9 h h17 t)
  exact c3064 h _x25 _x23 h18 _x32 h1 h11 _x34 h9 _x35 h19
theorem c18116 (_x23 : ¬ p true 0 2) (_x2 : p false 0 2) (_x11 : ¬ p false 1 6) (_x34 : p true 2 4) (_x14 : ¬ p false 2 5) (_x16 : p false 3 4) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : ¬ p true 0 4 := fun t => c18111 h t _x34 _x14 _x16 _x19 _x31
  have h4 : p false 0 1 := Classical.byContradiction (fun t => c16879 h h3 t)
  have h5 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h3)
  have h6 : ¬ p false 0 3 := fun t => c4881 h h5 t h4 _x2
  have h7 : ¬ p true 1 3 := fun t => c18112 h t h6 h2 h1 _x31
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h7)
  have h9 : p true 0 3 := Classical.byContradiction (fun t => c3 h h6 t)
  have h10 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h11 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h12 : ¬ p true 0 6 := fun t => c18113 h t _x23 _x2 _x11 _x34 _x14 _x16 _x19 _x31
  have h13 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h12)
  have h14 : ¬ p false 4 6 := fun t => c190 h h13 _x2 h0 h8 _x16 t
  have h15 : p true 4 6 := Classical.byContradiction (fun t => c20 h h14 t)
  have h16 : ¬ p false 3 5 := fun t => c18115 h t h12 _x23 _x2 h10 h3 _x34 h2 _x16 _x19 _x31
  have h17 : p true 3 5 := Classical.byContradiction (fun t => c17 h h16 t)
  have h18 : ¬ p true 3 4 := fun t => c857 h h10 _x31 h17 t _x34 h1
  have h19 : ¬ p true 1 4 := fun t => c3064 h h3 _x23 h17 h10 h1 h11 _x34 h15 h2 t
  have h20 : ¬ p true 0 1 := fun t => c301 h h9 t h10 h1 h2 h17
  have h21 : ¬ p true 2 3 := fun t => c855 h h10 _x31 h17 t _x34 h15
  have h22 : p true 3 6 := Classical.byContradiction (fun t => c1005 h h20 _x23 h3 h12 h7 h21 h18 t)
  have h23 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h19)
  have h24 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h21)
  have h25 : ¬ p true 0 5 := fun t => c703 h t h9 h22 h15 _x34 h2
  have h26 : ¬ p false 3 6 := fun t => c194 h h13 _x2 h0 h23 _x16 t
  have h27 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h25)
  exact c13375 h h26 h24 h4 h16 h13 _x2 h0 h27 _x16 h23
theorem c18117 (_x2 : p false 0 2) (_x11 : ¬ p false 1 6) (_x34 : p true 2 4) (_x14 : ¬ p false 2 5) (_x16 : p false 3 4) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h2 : ¬ p true 0 4 := fun t => c18111 h t _x34 _x14 _x16 _x19 _x31
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c16879 h h2 t)
  have h4 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h2)
  have h5 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h6 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h7 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h8 : ¬ p false 0 3 := fun t => c4881 h h4 t h3 _x2
  have h9 : p true 0 3 := Classical.byContradiction (fun t => c3 h h8 t)
  have h10 : ¬ p true 1 3 := fun t => c18112 h t h8 h5 h6 _x31
  have h11 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h10)
  have h12 : p true 0 2 := Classical.byContradiction (fun t => c18116 h t _x2 _x11 _x34 _x14 _x16 _x19 _x31)
  have h13 : ¬ p true 0 6 := fun t => c447 h t h12 _x34 h7 _x31 h1
  have h14 : ¬ p true 3 6 := fun t => c333 h h9 h12 h5 _x31 h1 t
  have h15 : ¬ p true 3 5 := fun t => c341 h h9 h12 h6 h1 _x31 t
  have h16 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h13)
  have h17 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h14)
  have h18 : ¬ p false 4 6 := fun t => c190 h h16 _x2 h0 h11 _x16 t
  have h19 : ¬ p false 1 4 := fun t => c194 h h16 _x2 h0 t _x16 h17
  have h20 : p true 4 6 := Classical.byContradiction (fun t => c20 h h18 t)
  have h21 : p true 1 4 := Classical.byContradiction (fun t => c9 h h19 t)
  have h22 : ¬ p true 0 1 := fun t => c413 h h12 t _x31 h7 h20 h6
  have h23 : ¬ p true 0 5 := fun t => c449 h t h12 _x34 h20 h1 _x31
  have h24 : ¬ p true 3 4 := fun t => c221 h h9 h12 h6 h1 h21 t
  exact c3314 h h23 h2 h22 h14 h21 _x31 h24 h20 h15 h10 h5
theorem c18118 (_x26 : ¬ p true 0 5) (_x22 : ¬ p true 0 1) (_x38 : ¬ p true 3 5) (_x39 : ¬ p true 3 6) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) (_x32 : p true 1 6) (_x25 : ¬ p true 0 4) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c994 h _x22 _x25 _x26 _x27 _x29 t _x38 _x39)
  have h3 : p true 3 4 := Classical.byContradiction (fun t => c993 h _x22 _x25 _x26 _x27 _x29 t _x38 _x39)
  exact c861 h _x32 _x31 h1 h3 h2 h0
theorem c18119 (_x26 : p true 0 5) (_x18 : p false 3 6) (_x24 : p true 0 3) (_x6 : p false 0 6) (_x23 : p true 0 2) (_x32 : p true 1 6) (_x4 : p false 0 4) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h3 : ¬ p true 1 4 := fun t => c459 h _x26 _x23 h1 _x32 t h2
  have h4 : ¬ p true 2 3 := fun t => c361 h _x26 _x24 t h1 _x32 _x31
  have h5 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h3)
  have h6 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h4)
  exact c250 h _x6 _x4 h5 h0 h6 _x18
theorem c18120 (_x24 : p true 0 3) (_x29 : ¬ p true 1 3) (_x23 : p true 0 2) (_x32 : p true 1 6) (_x25 : ¬ p true 0 4) (_x34 : p true 2 4) (_x35 : p true 2 5) (_x16 : p false 3 4) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h2 : ¬ p true 0 6 := fun t => c447 h t _x23 _x34 h1 _x31 _x32
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h2)
  have h4 : p false 0 1 := Classical.byContradiction (fun t => c16879 h _x25 t)
  have h5 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h6 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h7 : ¬ p true 3 6 := fun t => c333 h _x24 _x23 _x35 _x31 _x32 t
  have h8 : ¬ p true 3 5 := fun t => c341 h _x24 _x23 h6 _x32 _x31 t
  have h9 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h7)
  have h10 : ¬ p true 0 5 := fun t => c18119 h t h9 _x24 h3 _x23 _x32 h5 _x19 _x31
  have h11 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h10)
  have h12 : p true 0 1 := Classical.byContradiction (fun t => c18118 h h10 t h8 h7 _x29 h2 _x32 _x25 _x19 _x31)
  have h13 : ¬ p true 4 6 := fun t => c413 h _x23 h12 _x31 h1 t h6
  have h14 : ¬ p true 5 6 := fun t => c429 h _x23 h12 _x32 t h1 _x34
  have h15 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h13)
  have h16 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h14)
  exact c504 h h11 h4 h0 _x16 h15 h16
theorem c18121 (_x22 : p true 0 1) (_x8 : p false 1 3) (_x23 : p true 0 2) (_x32 : p true 1 6) (_x1 : p false 0 1) (_x34 : p true 2 4) (_x16 : p false 3 4) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h2 : ¬ p true 0 5 := fun t => c419 h t _x22 _x32 h0 _x34 h1
  have h3 : ¬ p true 4 6 := fun t => c413 h _x23 _x22 _x31 h1 t h0
  have h4 : ¬ p true 5 6 := fun t => c429 h _x23 _x22 _x32 t h1 _x34
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h3)
  have h7 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h4)
  exact c504 h h5 _x1 _x8 _x16 h6 h7
theorem c18122 (_x20 : p false 4 6) (_x26 : ¬ p true 0 5) (_x22 : ¬ p true 0 1) (_x3 : p false 0 3) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) (_x2 : ¬ p false 0 2) (_x32 : p true 1 6) (_x25 : ¬ p true 0 4) (_x35 : p true 2 5) (_x16 : p false 3 4) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h3 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h5 : ¬ p false 2 6 := fun t => c258 h h2 h3 _x16 h4 h0 t
  have h6 : p false 0 1 := Classical.byContradiction (fun t => c16879 h _x25 t)
  have h7 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h8 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h9 : ¬ p false 5 6 := fun t => c504 h h1 h6 h4 _x16 _x20 t
  have h10 : ¬ p false 1 5 := fun t => c610 h h2 h1 t h4 _x16 _x20
  have h11 : ¬ p false 2 4 := fun t => c226 h h2 _x3 h4 h0 t _x20
  have h12 : ¬ p false 2 3 := fun t => c142 h h2 h6 h0 t _x16 _x20
  have h13 : p true 2 3 := Classical.byContradiction (fun t => c12 h h12 t)
  have h14 : p false 3 5 := Classical.byContradiction (fun t => c1517 h _x2 h12 h11 h5 h10 t _x19 h9)
  have h15 : ¬ p true 3 4 := fun t => c861 h _x32 _x31 h8 t h13 h7
  have h16 : ¬ p false 1 4 := fun t => c614 h h2 h1 h14 h4 t _x20
  have h17 : ¬ p true 1 4 := fun t => c12769 h t _x26 _x22 _x25 _x32 h7 h8 h13 _x35 h15 _x29 _x27
  exact c9 h h16 h17
theorem c18123 (_x33 : p true 2 3) (_x41 : p true 4 6) (_x26 : ¬ p true 0 5) (_x22 : ¬ p true 0 1) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) (_x32 : p true 1 6) (_x25 : ¬ p true 0 4) (_x34 : p true 2 4) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h2 : ¬ p true 3 4 := fun t => c861 h _x32 _x31 h1 t _x33 h0
  have h3 : ¬ p true 3 6 := fun t => c859 h _x32 _x31 h1 _x34 _x33 t
  have h4 : ¬ p true 3 5 := fun t => c855 h _x32 _x31 t _x33 _x34 _x41
  exact c993 h _x22 _x25 _x26 _x27 _x29 h2 h4 h3
theorem c18124 (_x9 : p false 1 4) (_x10 : ¬ p false 1 5) (_x12 : p false 2 3) (_x20 : ¬ p false 4 6) (_x5 : p false 0 5) (_x15 : ¬ p false 2 6) (_x6 : p false 0 6) (_x11 : ¬ p false 1 6) (_x4 : p false 0 4) (_x14 : ¬ p false 2 5) (_x19 : ¬ p false 4 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 3 6 := fun t => c250 h _x6 _x4 _x9 h0 _x12 t
  have h2 : ¬ p false 3 5 := fun t => c130 h _x5 _x4 _x9 h0 _x12 t
  exact c1862 h _x10 _x14 h2 _x19 _x11 _x15 h1 _x20
theorem c18125 (_x38 : p true 3 5) (_x30 : p true 1 4) (_x33 : ¬ p true 2 3) (_x26 : ¬ p true 0 5) (_x22 : ¬ p true 0 1) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) (_x32 : p true 1 6) (_x25 : ¬ p true 0 4) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p true 3 4 := fun t => c857 h _x32 _x31 _x38 t _x34 _x36
  have h1 : ¬ p true 3 6 := fun t => c833 h _x31 _x30 _x34 _x36 t _x38
  exact c995 h _x22 _x25 _x26 _x27 _x29 _x33 h0 h1
theorem c18126 (_x26 : ¬ p true 0 5) (_x29 : ¬ p true 1 3) (_x11 : ¬ p false 1 6) (_x34 : p true 2 4) (_x14 : ¬ p false 2 5) (_x16 : p false 3 4) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 0 4 := fun t => c18111 h t _x34 _x14 _x16 _x19 _x31
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c16879 h h1 t)
  have h3 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h4 : ¬ p false 0 2 := fun t => c18117 h t _x11 _x34 _x14 _x16 _x19 _x31
  have h5 : p true 0 2 := Classical.byContradiction (fun t => c2 h h4 t)
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h7 : ¬ p true 0 1 := fun t => c18121 h t h6 h5 h3 h2 _x34 _x16 _x19 _x31
  have h8 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h9 : ¬ p true 0 3 := fun t => c18120 h t _x29 h5 h3 h1 _x34 h8 _x16 _x19 _x31
  have h10 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h9)
  have h11 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h12 : ¬ p true 0 6 := fun t => c447 h t h5 _x34 h11 _x31 h3
  have h13 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h12)
  have h14 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h1)
  have h15 : ¬ p false 2 6 := fun t => c258 h h13 h14 _x16 h6 h0 t
  have h16 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h17 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h18 : ¬ p false 4 6 := fun t => c18122 h t _x26 h7 h10 _x29 h12 h4 h3 h1 h8 _x16 _x19 _x31
  have h19 : p true 4 6 := Classical.byContradiction (fun t => c20 h h18 t)
  have h20 : ¬ p true 2 3 := fun t => c18123 h t h19 _x26 h7 _x29 h12 h3 h1 _x34 _x19 _x31
  have h21 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h20)
  have h22 : ¬ p false 1 5 := fun t => c140 h h17 h14 _x16 h21 h0 t
  have h23 : ¬ p false 1 4 := fun t => c18124 h t h22 h21 h18 h17 h15 h13 _x11 h14 _x14 _x19
  have h24 : p true 1 4 := Classical.byContradiction (fun t => c9 h h23 t)
  have h25 : ¬ p true 3 5 := fun t => c18125 h t h24 h20 _x26 h7 _x29 h12 h3 h1 _x34 h16 _x31
  have h26 : p true 3 6 := Classical.byContradiction (fun t => c18118 h _x26 h7 h25 t _x29 h12 h3 h1 _x19 _x31)
  have h27 : p true 3 4 := Classical.byContradiction (fun t => c996 h h7 h1 _x26 h12 _x29 h20 t h25)
  exact c853 h h3 _x31 h8 _x34 h27 h26
theorem c18127 (_x17 : p false 3 5) (_x13 : ¬ p false 2 4) (_x12 : ¬ p false 2 3) (_x20 : p false 4 6) (_x9 : p false 1 4) (_x8 : p false 1 3) (_x6 : p false 0 6) (_x2 : ¬ p false 0 2) (_x25 : ¬ p true 0 4) (_x16 : p false 3 4) (_x19 : ¬ p false 4 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h2 : ¬ p false 2 6 := fun t => c258 h _x6 h1 _x16 _x8 h0 t
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c16879 h _x25 t)
  have h4 : ¬ p false 0 5 := fun t => c614 h _x6 t _x17 _x8 _x9 _x20
  have h5 : ¬ p false 5 6 := fun t => c586 h _x6 h1 _x9 _x8 _x17 t
  have h6 : ¬ p false 1 5 := fun t => c526 h _x6 h3 t _x17 _x16 _x20
  exact c1519 h _x2 _x12 _x13 h2 h4 h6 _x19 h5
theorem c18128 (_x5 : ¬ p false 0 5) (_x17 : ¬ p false 3 5) (_x13 : ¬ p false 2 4) (_x12 : ¬ p false 2 3) (_x9 : p false 1 4) (_x3 : p false 0 3) (_x15 : ¬ p false 2 6) (_x6 : p false 0 6) (_x2 : ¬ p false 0 2) (_x16 : p false 3 4) (_x19 : ¬ p false 4 5) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c1518 h _x2 _x12 _x13 _x15 _x5 _x17 _x19 t)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c1521 h _x2 _x12 _x13 _x15 _x5 t _x17 _x19)
  exact c562 h _x6 _x3 _x16 _x9 h1 h0
theorem c18129 (_x29 : ¬ p true 1 3) (_x11 : ¬ p false 1 6) (_x34 : p true 2 4) (_x14 : ¬ p false 2 5) (_x16 : p false 3 4) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h3 : ¬ p false 0 2 := fun t => c18117 h t _x11 _x34 _x14 _x16 _x19 _x31
  have h4 : p true 0 2 := Classical.byContradiction (fun t => c2 h h3 t)
  have h5 : ¬ p true 0 6 := fun t => c447 h t h4 _x34 h2 _x31 h1
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h5)
  have h7 : ¬ p true 0 4 := fun t => c18111 h t _x34 _x14 _x16 _x19 _x31
  have h8 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h7)
  have h9 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h10 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h11 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h12 : ¬ p false 2 6 := fun t => c258 h h6 h8 _x16 h11 h0 t
  have h13 : ¬ p true 0 3 := fun t => c18120 h t _x29 h4 h1 h7 _x34 h9 _x16 _x19 _x31
  have h14 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h13)
  have h15 : p true 0 5 := Classical.byContradiction (fun t => c18126 h t _x29 _x11 _x34 _x14 _x16 _x19 _x31)
  have h16 : ¬ p true 1 4 := fun t => c459 h h15 h4 h10 h1 t h2
  have h17 : ¬ p true 4 6 := fun t => c449 h h15 h4 _x34 t h1 _x31
  have h18 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h16)
  have h19 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h17)
  have h20 : ¬ p false 2 3 := fun t => c234 h h6 h14 t h0 h18 h19
  have h21 : ¬ p false 2 4 := fun t => c226 h h6 h14 h11 h0 t h19
  have h22 : p true 2 3 := Classical.byContradiction (fun t => c12 h h20 t)
  have h23 : ¬ p true 3 6 := fun t => c859 h h1 _x31 h2 _x34 h22 t
  have h24 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h23)
  have h25 : ¬ p false 3 5 := fun t => c18127 h t h21 h20 h19 h18 h11 h6 h3 h7 _x16 _x19
  have h26 : p false 0 5 := Classical.byContradiction (fun t => c18128 h t h25 h21 h20 h18 h14 h12 h6 h3 _x16 _x19)
  have h27 : ¬ p false 5 6 := fun t => c588 h h26 h8 h18 h11 h24 t
  have h28 : ¬ p false 1 5 := fun t => c582 h h26 h14 h24 h19 h18 t
  exact c1517 h h3 h20 h21 h12 h28 h25 _x19 h27
theorem c18130 (_x9 : p false 1 4) (_x18 : p false 3 6) (_x17 : p false 3 5) (_x29 : p true 1 3) (_x25 : ¬ p true 0 4) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c16879 h _x25 t)
  have h4 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h6 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h7 : ¬ p false 2 3 := fun t => c130 h h2 h4 _x9 h0 t _x17
  have h8 : ¬ p false 4 6 := fun t => c522 h h2 h3 _x9 t _x18 _x17
  have h9 : p true 2 3 := Classical.byContradiction (fun t => c12 h h7 t)
  have h10 : p true 4 6 := Classical.byContradiction (fun t => c20 h h8 t)
  exact c799 h _x31 _x29 h9 h5 h10 h6
theorem c18131 (_x41 : p true 4 6) (_x38 : ¬ p true 3 5) (_x37 : ¬ p true 3 4) (_x39 : ¬ p true 3 6) (_x29 : p true 1 3) (_x27 : ¬ p true 0 6) (_x23 : p true 0 2) (_x25 : ¬ p true 0 4) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h3 : ¬ p true 2 3 := fun t => c799 h _x31 _x29 t h1 _x41 h2
  have h4 : ¬ p true 0 1 := fun t => c413 h _x23 t _x31 h2 _x41 h1
  exact c992 h h4 _x25 h0 _x27 h3 _x37 _x38 _x39
theorem c18132 (_x11 : ¬ p false 1 6) (_x34 : p true 2 4) (_x14 : ¬ p false 2 5) (_x16 : p false 3 4) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 0 4 := fun t => c18111 h t _x34 _x14 _x16 _x19 _x31
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c16879 h h1 t)
  have h3 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h1)
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h6 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h7 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h8 : ¬ p false 0 2 := fun t => c18117 h t _x11 _x34 _x14 _x16 _x19 _x31
  have h9 : p true 0 2 := Classical.byContradiction (fun t => c2 h h8 t)
  have h10 : ¬ p true 0 6 := fun t => c447 h t h9 _x34 h6 _x31 h7
  have h11 : p true 1 3 := Classical.byContradiction (fun t => c18129 h t _x11 _x34 _x14 _x16 _x19 _x31)
  have h12 : ¬ p true 0 5 := fun t => c10284 h t h11
  have h13 : ¬ p true 3 6 := fun t => c819 h _x31 h11 t h5 _x34 h6
  have h14 : ¬ p true 3 4 := fun t => c807 h h7 h11 t h6 h4 h5
  have h15 : ¬ p true 3 5 := fun t => c815 h h7 h11 t h6 _x34 h5
  have h16 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t h10 h11)
  have h17 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h12)
  have h18 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h13)
  have h19 : ¬ p false 2 6 := fun t => c270 h h17 h2 h0 t h18 h16
  have h20 : ¬ p false 1 4 := fun t => c18130 h t h18 h16 h11 h1 _x19 _x31
  have h21 : ¬ p true 4 6 := fun t => c18131 h t h15 h14 h13 h11 h10 h9 h1 _x19 _x31
  have h22 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h21)
  have h23 : ¬ p false 1 5 := fun t => c11973 h h22 t h3 h2 h4 h10 h11
  exact c11982 h _x11 h19 h15 h20 h22 h23 h3 h2 _x14 h10 h11
theorem c18133 (_x29 : p true 1 3) (_x20 : p false 4 6) (_x11 : p false 1 6) (_x25 : ¬ p true 0 4) (_x34 : p true 2 4) (_x35 : p true 2 5) (_x16 : p false 3 4) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c16879 h _x25 t)
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h4 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h5 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h6 : ¬ p true 3 6 := fun t => c819 h _x31 _x29 t h3 _x34 h4
  have h7 : p false 0 3 := Classical.byContradiction (fun t => c18112 h _x29 t _x35 h3 _x31)
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h5)
  have h9 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h6)
  have h10 : ¬ p false 0 2 := fun t => c17407 h _x25 h7 t
  have h11 : ¬ p false 2 4 := fun t => c148 h h7 h1 h0 t _x20 h9
  have h12 : ¬ p false 2 6 := fun t => c152 h h7 h1 h0 t _x20 _x16
  have h13 : ¬ p false 2 3 := fun t => c236 h h2 h7 t h0 _x11 _x20
  have h14 : ¬ p false 1 5 := fun t => c600 h h8 h2 _x16 h9 _x11 t
  have h15 : ¬ p false 3 5 := fun t => c542 h h8 h1 _x11 _x20 _x16 t
  have h16 : p false 5 6 := Classical.byContradiction (fun t => c1517 h h10 h13 h11 h12 h14 h15 _x19 t)
  have h17 : p false 1 4 := Classical.byContradiction (fun t => c13058 h t h11 _x29 h15)
  exact c564 h h8 h7 _x16 h17 _x11 h16
theorem c18134 (_x5 : p false 0 5) (_x18 : p false 3 6) (_x8 : p false 1 3) (_x20 : p false 4 6) (_x11 : p false 1 6) (_x1 : p false 0 1) (_x4 : p false 0 4) (_x34 : p true 2 4) (_x16 : p false 3 4) (_x36 : p true 2 6) (_x19 : ¬ p false 4 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 2 3 := fun t => c144 h _x4 _x1 h0 t _x18 _x20
  have h2 : ¬ p false 2 6 := fun t => c17706 h _x4 _x18 _x16 _x8 t
  have h3 : ¬ p false 0 2 := fun t => c198 h _x4 t h0 _x11 _x18 _x16
  have h4 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h5 : ¬ p false 1 5 := fun t => c600 h _x5 _x4 _x16 _x18 _x11 t
  have h6 : ¬ p false 3 5 := fun t => c542 h _x5 _x1 _x11 _x20 _x16 t
  have h7 : ¬ p false 5 6 := fun t => c596 h _x5 _x4 _x16 _x8 _x11 t
  have h8 : p true 3 5 := Classical.byContradiction (fun t => c17 h h6 t)
  have h9 : p false 2 4 := Classical.byContradiction (fun t => c1517 h h3 h1 t h2 h5 h6 _x19 h7)
  have h10 : ¬ p false 0 6 := fun t => c254 h t _x4 h9 h0 _x8 _x18
  have h11 : ¬ p false 0 3 := fun t => c246 h _x4 t _x18 _x11 h0 h9
  have h12 : p true 0 6 := Classical.byContradiction (fun t => c6 h h10 t)
  have h13 : p true 0 3 := Classical.byContradiction (fun t => c3 h h11 t)
  exact c695 h h12 h13 h8 h4 _x34 _x36
theorem c18135 (_x13 : p false 2 4) (_x38 : p true 3 5) (_x18 : p false 3 6) (_x8 : p false 1 3) (_x11 : p false 1 6) (_x4 : p false 0 4) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x40 : p true 4 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 0 6 := fun t => c254 h t _x4 _x13 h0 _x8 _x18
  have h2 : ¬ p false 0 3 := fun t => c246 h _x4 t _x18 _x11 h0 _x13
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c6 h h1 t)
  have h4 : p true 0 3 := Classical.byContradiction (fun t => c3 h h2 t)
  exact c695 h h3 h4 _x38 _x40 _x34 _x36
theorem c18136 (_x17 : ¬ p false 3 5) (_x5 : ¬ p false 0 5) (_x12 : ¬ p false 2 3) (_x18 : p false 3 6) (_x8 : p false 1 3) (_x11 : p false 1 6) (_x1 : p false 0 1) (_x4 : p false 0 4) (_x34 : p true 2 4) (_x16 : p false 3 4) (_x36 : p true 2 6) (_x19 : ¬ p false 4 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 2 6 := fun t => c17706 h _x4 _x18 _x16 _x8 t
  have h2 : ¬ p false 0 2 := fun t => c198 h _x4 t h0 _x11 _x18 _x16
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h5 : ¬ p false 2 4 := fun t => c18135 h t h4 _x18 _x8 _x11 _x4 _x34 _x36 h3
  have h6 : p false 5 6 := Classical.byContradiction (fun t => c1518 h h2 _x12 h5 h1 _x5 _x17 _x19 t)
  have h7 : p false 1 5 := Classical.byContradiction (fun t => c1521 h h2 _x12 h5 h1 _x5 t _x17 _x19)
  exact c534 h _x4 _x1 h7 h6 _x18 _x16
theorem c18137 (_x18 : p false 3 6) (_x8 : p false 1 3) (_x20 : p false 4 6) (_x11 : p false 1 6) (_x1 : p false 0 1) (_x4 : p false 0 4) (_x34 : p true 2 4) (_x16 : p false 3 4) (_x36 : p true 2 6) (_x19 : ¬ p false 4 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h2 : ¬ p false 0 2 := fun t => c198 h _x4 t h0 _x11 _x18 _x16
  have h3 : ¬ p false 2 6 := fun t => c17706 h _x4 _x18 _x16 _x8 t
  have h4 : ¬ p false 2 3 := fun t => c144 h _x4 _x1 h0 t _x18 _x20
  have h5 : p true 2 3 := Classical.byContradiction (fun t => c12 h h4 t)
  have h6 : ¬ p false 0 5 := fun t => c18134 h t _x18 _x8 _x20 _x11 _x1 _x4 _x34 _x16 _x36 _x19
  have h7 : p false 3 5 := Classical.byContradiction (fun t => c18136 h t h6 h4 _x18 _x8 _x11 _x1 _x4 _x34 _x16 _x36 _x19)
  have h8 : ¬ p false 5 6 := fun t => c546 h _x4 _x1 _x11 t h7 _x16
  have h9 : ¬ p false 1 5 := fun t => c528 h _x4 _x1 t h7 _x18 _x20
  have h10 : p true 5 6 := Classical.byContradiction (fun t => c21 h h8 t)
  have h11 : p false 2 4 := Classical.byContradiction (fun t => c1519 h h2 h4 t h3 h6 h9 _x19 h8)
  have h12 : ¬ p false 0 6 := fun t => c254 h t _x4 h11 h0 _x8 _x18
  have h13 : ¬ p false 0 3 := fun t => c246 h _x4 t _x18 _x11 h0 h11
  have h14 : p true 0 6 := Classical.byContradiction (fun t => c6 h h12 t)
  have h15 : p true 0 3 := Classical.byContradiction (fun t => c3 h h13 t)
  exact c671 h h14 h15 h5 _x34 h1 h10
theorem c18138 (_x5 : ¬ p false 0 5) (_x2 : ¬ p false 0 2) (_x8 : p false 1 3) (_x20 : p false 4 6) (_x11 : p false 1 6) (_x1 : p false 0 1) (_x4 : p false 0 4) (_x34 : p true 2 4) (_x16 : p false 3 4) (_x36 : p true 2 6) (_x19 : ¬ p false 4 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 3 6 := fun t => c18137 h t _x8 _x20 _x11 _x1 _x4 _x34 _x16 _x36 _x19
  have h2 : p true 3 6 := Classical.byContradiction (fun t => c18 h h1 t)
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h4 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h5 : ¬ p true 0 3 := fun t => c699 h h4 t h2 _x36 _x34 h3
  have h6 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h5)
  have h7 : ¬ p false 2 6 := fun t => c152 h h6 _x1 h0 t _x20 _x16
  have h8 : ¬ p false 2 3 := fun t => c236 h _x4 h6 t h0 _x11 _x20
  have h9 : p true 2 3 := Classical.byContradiction (fun t => c12 h h8 t)
  have h10 : ¬ p true 0 6 := fun t => c739 h t h4 h3 _x34 h9 h2
  have h11 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h10)
  have h12 : ¬ p false 2 4 := fun t => c244 h h11 h6 _x16 t h0 _x11
  have h13 : p false 5 6 := Classical.byContradiction (fun t => c18103 h _x5 _x20 t h7 _x1 h12 _x2 h11 _x16 _x19)
  have h14 : ¬ p false 3 5 := fun t => c546 h _x4 _x1 _x11 h13 t _x16
  have h15 : ¬ p false 1 5 := fun t => c556 h _x4 h6 _x8 t h13 _x20
  exact c1521 h _x2 h8 h12 h7 _x5 h15 h14 _x19
theorem c18139 (_x2 : ¬ p false 0 2) (_x8 : p false 1 3) (_x20 : p false 4 6) (_x11 : p false 1 6) (_x1 : p false 0 1) (_x4 : p false 0 4) (_x34 : p true 2 4) (_x16 : p false 3 4) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h2 : ¬ p false 3 6 := fun t => c18137 h t _x8 _x20 _x11 _x1 _x4 _x34 _x16 h1 _x19
  have h3 : p true 3 6 := Classical.byContradiction (fun t => c18 h h2 t)
  have h4 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h5 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c18138 h t _x2 _x8 _x20 _x11 _x1 _x4 _x34 _x16 h1 _x19)
  have h7 : ¬ p false 3 5 := fun t => c542 h h6 _x1 _x11 _x20 _x16 t
  have h8 : ¬ p false 5 6 := fun t => c596 h h6 _x4 _x16 _x8 _x11 t
  have h9 : p true 3 5 := Classical.byContradiction (fun t => c17 h h7 t)
  have h10 : p true 5 6 := Classical.byContradiction (fun t => c21 h h8 t)
  have h11 : ¬ p true 0 6 := fun t => c639 h t h5 _x34 h4 h9 h3
  have h12 : ¬ p false 2 6 := fun t => c17453 h _x34 h9 h3 _x4 h6 h5 _x8 t h4 _x31
  have h13 : ¬ p true 0 3 := fun t => c641 h t h5 _x34 h4 h10 h3
  have h14 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h11)
  have h15 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h13)
  have h16 : ¬ p false 2 3 := fun t => c260 h h14 _x4 _x16 t h0 _x11
  have h17 : ¬ p false 2 4 := fun t => c244 h h14 h15 _x16 t h0 _x11
  have h18 : ¬ p false 1 5 := fun t => c610 h h14 h6 t _x8 _x16 _x20
  exact c1517 h _x2 h16 h17 h12 h18 h7 _x19 h8
theorem c18140 (_x20 : p false 4 6) (_x11 : p false 1 6) (_x25 : ¬ p true 0 4) (_x34 : p true 2 4) (_x35 : p true 2 5) (_x16 : p false 3 4) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c16879 h _x25 t)
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h4 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h5 : ¬ p true 1 3 := fun t => c18133 h t _x20 _x11 _x25 _x34 _x35 _x16 _x19 _x31
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h5)
  have h7 : ¬ p false 3 6 := fun t => c18137 h t h6 _x20 _x11 h1 h2 _x34 _x16 h3 _x19
  have h8 : p true 3 6 := Classical.byContradiction (fun t => c18 h h7 t)
  have h9 : p false 0 2 := Classical.byContradiction (fun t => c18139 h t h6 _x20 _x11 h1 h2 _x34 _x16 _x19 _x31)
  have h10 : ¬ p false 0 3 := fun t => c4881 h h2 t h1 h9
  have h11 : ¬ p false 0 6 := fun t => c190 h t h9 h0 h6 _x16 _x20
  have h12 : p true 0 3 := Classical.byContradiction (fun t => c3 h h10 t)
  have h13 : p true 0 6 := Classical.byContradiction (fun t => c6 h h11 t)
  have h14 : ¬ p true 0 5 := fun t => c699 h t h12 h8 h3 _x34 h4
  have h15 : ¬ p true 3 5 := fun t => c695 h h13 h12 t h4 _x34 h3
  have h16 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h14)
  have h17 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h15)
  exact c542 h h16 h1 _x11 _x20 _x16 h17
theorem c18141 (_x2 : p false 0 2) (_x39 : p true 3 6) (_x8 : p false 1 3) (_x11 : p false 1 6) (_x25 : ¬ p true 0 4) (_x34 : p true 2 4) (_x35 : p true 2 5) (_x16 : p false 3 4) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 4 6 := fun t => c18140 h t _x11 _x25 _x34 _x35 _x16 _x19 _x31
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c20 h h1 t)
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c16879 h _x25 t)
  have h4 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h6 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h7 : ¬ p false 0 3 := fun t => c4881 h h4 t h3 _x2
  have h8 : p true 0 3 := Classical.byContradiction (fun t => c3 h h7 t)
  have h9 : ¬ p true 0 5 := fun t => c699 h t h8 _x39 h5 _x34 h6
  have h10 : ¬ p true 0 1 := fun t => c289 h h8 t _x31 _x35 h5 _x39
  have h11 : ¬ p true 0 2 := fun t => c653 h h8 t _x35 h6 h2 _x39
  have h12 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h9)
  have h13 : ¬ p true 1 4 := fun t => c2529 h t h10 _x31 _x25 h5 h11 h9 _x34 h2 _x39 _x35
  have h14 : ¬ p false 5 6 := fun t => c596 h h12 h4 _x16 _x8 _x11 t
  have h15 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h13)
  have h16 : p true 5 6 := Classical.byContradiction (fun t => c21 h h14 t)
  have h17 : ¬ p false 3 5 := fun t => c74 h h12 _x2 h0 h15 _x16 t
  have h18 : p true 3 5 := Classical.byContradiction (fun t => c17 h h17 t)
  have h19 : ¬ p true 0 6 := fun t => c695 h t h8 h18 h6 _x34 h5
  have h20 : ¬ p true 2 3 := fun t => c3017 h h8 h18 h16 _x34 _x39 h5 h2 h6 _x35 t
  have h21 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h19)
  have h22 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h20)
  exact c260 h h21 h4 _x16 h22 h0 _x11
theorem c18142 (_x38 : p true 3 5) (_x42 : p true 5 6) (_x23 : p true 0 2) (_x39 : p true 3 6) (_x29 : ¬ p true 1 3) (_x41 : p true 4 6) (_x11 : p false 1 6) (_x4 : p false 0 4) (_x34 : p true 2 4) (_x35 : p true 2 5) (_x16 : p false 3 4) (_x40 : p true 4 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 0 3 := fun t => c653 h t _x23 _x35 _x40 _x41 _x39
  have h2 : ¬ p true 0 6 := fun t => c639 h t _x23 _x34 _x40 _x38 _x39
  have h3 : ¬ p true 2 3 := fun t => c3025 h _x29 h1 _x4 _x38 _x42 _x34 _x39 _x41 _x40 _x16 _x35 t
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h2)
  have h5 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h3)
  exact c260 h h4 _x4 _x16 h5 h0 _x11
theorem c18143 (_x6 : p false 0 6) (_x17 : p false 3 5) (_x5 : p false 0 5) (_x39 : p true 3 6) (_x8 : p false 1 3) (_x41 : p true 4 6) (_x11 : p false 1 6) (_x1 : p false 0 1) (_x4 : p false 0 4) (_x16 : p false 3 4) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 5 6 := fun t => c596 h _x5 _x4 _x16 _x8 _x11 t
  have h2 : p true 5 6 := Classical.byContradiction (fun t => c21 h h1 t)
  have h3 : ¬ p false 2 3 := fun t => c260 h _x6 _x4 _x16 t h0 _x11
  have h4 : ¬ p false 1 4 := fun t => c616 h _x6 _x5 _x17 _x16 t _x11
  have h5 : p true 2 3 := Classical.byContradiction (fun t => c12 h h3 t)
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c9 h h4 t)
  exact c12462 h h6 h2 h5 _x5 _x39 _x16 _x31 _x1 _x41 _x8
theorem c18144 (_x5 : p false 0 5) (_x2 : ¬ p false 0 2) (_x39 : p true 3 6) (_x29 : ¬ p true 1 3) (_x20 : ¬ p false 4 6) (_x11 : p false 1 6) (_x1 : p false 0 1) (_x4 : p false 0 4) (_x34 : p true 2 4) (_x14 : ¬ p false 2 5) (_x16 : p false 3 4) (_x40 : p true 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h5 : ¬ p false 5 6 := fun t => c596 h _x5 _x4 _x16 h2 _x11 t
  have h6 : p true 5 6 := Classical.byContradiction (fun t => c21 h h5 t)
  have h7 : ¬ p true 3 5 := fun t => c18142 h t h6 h1 _x39 _x29 h3 _x11 _x4 _x34 h4 _x16 _x40
  have h8 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h7)
  have h9 : ¬ p false 2 4 := fun t => c134 h _x5 _x4 t h0 h2 h8
  have h10 : ¬ p false 0 6 := fun t => c18143 h t h8 _x5 _x39 h2 h3 _x11 _x1 _x4 _x16 _x31
  have h11 : p true 0 6 := Classical.byContradiction (fun t => c6 h h10 t)
  have h12 : ¬ p true 1 4 := fun t => c451 h h11 h1 h4 _x31 t h3
  have h13 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h12)
  have h14 : ¬ p false 3 6 := fun t => c592 h _x5 _x4 h13 _x11 t h8
  have h15 : ¬ p false 2 3 := fun t => c130 h _x5 _x4 h13 h0 t h8
  exact c1568 h _x2 h15 h9 _x14 h10 h14 _x20 h5
theorem c18145 (_x39 : p true 3 6) (_x29 : ¬ p true 1 3) (_x34 : p true 2 4) (_x14 : ¬ p false 2 5) (_x16 : p false 3 4) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : ¬ p true 0 4 := fun t => c18111 h t _x34 _x14 _x16 _x19 _x31
  have h4 : p false 1 6 := Classical.byContradiction (fun t => c18132 h t _x34 _x14 _x16 _x19 _x31)
  have h5 : ¬ p false 4 6 := fun t => c18140 h t h4 h3 _x34 h2 _x16 _x19 _x31
  have h6 : p true 4 6 := Classical.byContradiction (fun t => c20 h h5 t)
  have h7 : p false 0 1 := Classical.byContradiction (fun t => c16879 h h3 t)
  have h8 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h3)
  have h9 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h10 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h11 : ¬ p false 0 2 := fun t => c18141 h t _x39 h1 h4 h3 _x34 h2 _x16 _x19 _x31
  have h12 : p true 0 2 := Classical.byContradiction (fun t => c2 h h11 t)
  have h13 : ¬ p true 0 3 := fun t => c653 h t h12 h2 h10 h6 _x39
  have h14 : ¬ p true 0 1 := fun t => c413 h h12 t _x31 h10 h6 h9
  have h15 : ¬ p false 0 5 := fun t => c18144 h t h11 _x39 _x29 h5 h4 h7 h8 _x34 _x14 _x16 h10 _x31
  have h16 : p true 0 5 := Classical.byContradiction (fun t => c5 h h15 t)
  have h17 : ¬ p true 3 4 := fun t => c659 h h16 h12 h9 _x39 t h10
  have h18 : ¬ p true 3 5 := fun t => c643 h h16 h12 _x34 h6 _x39 t
  have h19 : ¬ p true 1 6 := fun t => c449 h h16 h12 _x34 h6 t _x31
  have h20 : ¬ p true 1 4 := fun t => c463 h h16 h12 h9 h6 t _x31
  have h21 : ¬ p true 2 3 := fun t => c631 h h16 h12 t _x39 h6 h10
  have h22 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h21)
  have h23 : p true 1 2 := Classical.byContradiction (fun t => c1256 h h14 t h20 h19 h13 h21 h17 h18)
  have h24 : ¬ p false 0 6 := fun t => c260 h t h8 _x16 h22 h0 h4
  have h25 : ¬ p true 0 6 := fun t => c435 h t h12 h23 _x31 h10 h6
  exact c6 h h24 h25
theorem c18146 (_x38 : ¬ p true 3 5) (_x27 : ¬ p true 0 6) (_x39 : ¬ p true 3 6) (_x29 : ¬ p true 1 3) (_x41 : p true 4 6) (_x11 : p false 1 6) (_x25 : ¬ p true 0 4) (_x16 : p false 3 4) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h3 : ¬ p false 2 3 := fun t => c260 h h2 h1 _x16 t h0 _x11
  have h4 : p true 2 3 := Classical.byContradiction (fun t => c12 h h3 t)
  have h5 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h7 : ¬ p false 2 4 := fun t => c254 h h2 h1 t h0 h6 h5
  have h8 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h9 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h10 : ¬ p false 0 2 := fun t => c198 h h1 t h0 _x11 h5 _x16
  have h11 : p true 0 2 := Classical.byContradiction (fun t => c2 h h10 t)
  have h12 : ¬ p true 0 1 := fun t => c413 h h11 t _x31 h9 _x41 h8
  have h13 : ¬ p false 2 6 := fun t => c17706 h h1 h5 _x16 h6 t
  have h14 : p false 0 1 := Classical.byContradiction (fun t => c16879 h _x25 t)
  have h15 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h16 : ¬ p false 5 6 := fun t => c546 h h1 h14 _x11 t h15 _x16
  have h17 : ¬ p false 1 5 := fun t => c598 h h2 h1 _x16 h15 t _x11
  have h18 : p true 5 6 := Classical.byContradiction (fun t => c21 h h16 t)
  have h19 : p false 0 5 := Classical.byContradiction (fun t => c1519 h h10 h3 h7 h13 t h17 _x19 h16)
  have h20 : ¬ p false 1 4 := fun t => c592 h h19 h1 t _x11 h5 h15
  have h21 : p true 1 4 := Classical.byContradiction (fun t => c9 h h20 t)
  have h22 : p true 3 4 := Classical.byContradiction (fun t => c3922 h _x27 _x25 h12 _x29 t _x31 h8 _x39 h21 _x38 _x41)
  exact c837 h _x31 h21 h22 h4 h8 h18
theorem c18147 (_x5 : p false 0 5) (_x9 : p false 1 4) (_x6 : p false 0 6) (_x18 : p false 3 6) (_x8 : p false 1 3) (_x11 : p false 1 6) (_x4 : p false 0 4) (_x16 : p false 3 4) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 2 4 := fun t => c254 h _x6 _x4 t h0 _x8 _x18
  have h2 : ¬ p false 2 3 := fun t => c260 h _x6 _x4 _x16 t h0 _x11
  have h3 : ¬ p false 2 6 := fun t => c17706 h _x4 _x18 _x16 _x8 t
  have h4 : ¬ p false 0 2 := fun t => c198 h _x4 t h0 _x11 _x18 _x16
  have h5 : ¬ p false 5 6 := fun t => c596 h _x5 _x4 _x16 _x8 _x11 t
  have h6 : ¬ p false 1 5 := fun t => c600 h _x5 _x4 _x16 _x18 _x11 t
  have h7 : ¬ p false 3 5 := fun t => c592 h _x5 _x4 _x9 _x11 _x18 t
  exact c16139 h h5 _x9 h2 h1 _x6 _x18 h7 h6 h4 _x8 h3
theorem c18148 (_x27 : ¬ p true 0 6) (_x39 : ¬ p true 3 6) (_x29 : ¬ p true 1 3) (_x41 : p true 4 6) (_x11 : p false 1 6) (_x25 : ¬ p true 0 4) (_x34 : p true 2 4) (_x16 : p false 3 4) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h4 : ¬ p false 2 6 := fun t => c17706 h h1 h3 _x16 h2 t
  have h5 : ¬ p false 0 2 := fun t => c198 h h1 t h0 _x11 h3 _x16
  have h6 : p false 0 1 := Classical.byContradiction (fun t => c16879 h _x25 t)
  have h7 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h9 : ¬ p false 2 3 := fun t => c260 h h8 h1 _x16 t h0 _x11
  have h10 : ¬ p false 2 4 := fun t => c254 h h8 h1 t h0 h2 h3
  have h11 : p true 2 3 := Classical.byContradiction (fun t => c12 h h9 t)
  have h12 : p true 3 5 := Classical.byContradiction (fun t => c18146 h t _x27 _x39 _x29 _x41 _x11 _x25 _x16 _x19 _x31)
  have h13 : ¬ p true 1 4 := fun t => c847 h _x31 t _x41 h7 h11 h12
  have h14 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h13)
  have h15 : ¬ p false 0 5 := fun t => c18147 h t h14 h8 h3 h2 _x11 h1 _x16
  have h16 : p false 3 5 := Classical.byContradiction (fun t => c18136 h t h15 h9 h3 h2 _x11 h6 h1 _x34 _x16 h7 _x19)
  have h17 : ¬ p false 5 6 := fun t => c546 h h1 h6 _x11 t h16 _x16
  have h18 : ¬ p false 1 5 := fun t => c598 h h8 h1 _x16 h16 t _x11
  exact c1519 h h5 h9 h10 h4 h15 h18 _x19 h17
theorem c18149 (_x33 : p true 2 3) (_x32 : ¬ p true 1 6) (_x30 : ¬ p true 1 4) (_x28 : ¬ p true 1 2) (_x27 : p true 0 6) (_x22 : ¬ p true 0 1) (_x23 : p true 0 2) (_x39 : ¬ p true 3 6) (_x41 : p true 4 6) (_x35 : p true 2 5) (_x16 : p false 3 4) (_x36 : p true 2 6) (_x40 : p true 4 5) : False := by
  have h0 : ¬ p true 0 3 := fun t => c675 h _x27 t _x33 _x35 _x40 _x41
  have h1 : ¬ p true 3 5 := fun t => c627 h _x27 _x23 _x33 t _x40 _x41
  exact c18090 h _x39 h0 h1 _x30 _x28 _x22 _x27 _x32 _x23 _x16 _x36 _x40
theorem c18150 (_x38 : ¬ p true 3 5) (_x33 : ¬ p true 2 3) (_x32 : ¬ p true 1 6) (_x30 : ¬ p true 1 4) (_x28 : ¬ p true 1 2) (_x27 : p true 0 6) (_x22 : ¬ p true 0 1) (_x23 : p true 0 2) (_x39 : ¬ p true 3 6) (_x35 : p true 2 5) (_x16 : p false 3 4) (_x36 : p true 2 6) (_x40 : p true 4 5) : False := by
  have h0 : p true 0 3 := Classical.byContradiction (fun t => c18090 h _x39 t _x38 _x30 _x28 _x22 _x27 _x32 _x23 _x16 _x36 _x40)
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c1252 h _x22 _x28 _x30 _x32 _x33 t _x38 _x39)
  exact c687 h _x27 h0 h1 _x40 _x35 _x36
theorem c18151 (_x29 : ¬ p true 1 3) (_x34 : p true 2 4) (_x14 : ¬ p false 2 5) (_x16 : p false 3 4) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : ¬ p true 0 4 := fun t => c18111 h t _x34 _x14 _x16 _x19 _x31
  have h3 : p false 1 6 := Classical.byContradiction (fun t => c18132 h t _x34 _x14 _x16 _x19 _x31)
  have h4 : ¬ p false 4 6 := fun t => c18140 h t h3 h2 _x34 h1 _x16 _x19 _x31
  have h5 : p true 4 6 := Classical.byContradiction (fun t => c20 h h4 t)
  have h6 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h2)
  have h7 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h8 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h9 : ¬ p true 3 6 := fun t => c18145 h t _x29 _x34 _x14 _x16 _x19 _x31
  have h10 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h9)
  have h11 : ¬ p false 0 2 := fun t => c198 h h6 t h0 h3 h10 _x16
  have h12 : p true 0 2 := Classical.byContradiction (fun t => c2 h h11 t)
  have h13 : ¬ p true 0 1 := fun t => c413 h h12 t _x31 h8 h5 h7
  have h14 : p true 0 6 := Classical.byContradiction (fun t => c18148 h t h9 _x29 h5 h3 h2 _x34 _x16 _x19 _x31)
  have h15 : ¬ p true 1 2 := fun t => c435 h h14 h12 t _x31 h8 h5
  have h16 : ¬ p true 1 4 := fun t => c451 h h14 h12 h1 _x31 t h5
  have h17 : ¬ p true 1 6 := fun t => c447 h h14 h12 _x34 h8 _x31 t
  have h18 : ¬ p true 2 3 := fun t => c18149 h t h17 h16 h15 h14 h13 h12 h9 h5 h1 _x16 h7 h8
  have h19 : p true 3 5 := Classical.byContradiction (fun t => c18150 h t h18 h17 h16 h15 h14 h13 h12 h9 h1 _x16 h7 h8)
  have h20 : ¬ p true 0 3 := fun t => c695 h h14 t h19 h8 _x34 h7
  have h21 : ¬ p true 3 4 := fun t => c647 h h14 h12 h1 h19 t h5
  exact c1255 h h13 h15 h16 h17 h20 h18 h21 h9
theorem c18152 (_x34 : p true 2 4) (_x14 : ¬ p false 2 5) (_x16 : p false 3 4) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h3 : ¬ p true 0 4 := fun t => c18111 h t _x34 _x14 _x16 _x19 _x31
  have h4 : p false 1 6 := Classical.byContradiction (fun t => c18132 h t _x34 _x14 _x16 _x19 _x31)
  have h5 : ¬ p false 4 6 := fun t => c18140 h t h4 h3 _x34 h0 _x16 _x19 _x31
  have h6 : p true 4 6 := Classical.byContradiction (fun t => c20 h h5 t)
  have h7 : p true 1 3 := Classical.byContradiction (fun t => c18151 h t _x34 _x14 _x16 _x19 _x31)
  have h8 : ¬ p true 3 6 := fun t => c819 h _x31 h7 t h1 _x34 h2
  have h9 : p false 0 3 := Classical.byContradiction (fun t => c18112 h h7 t h0 h1 _x31)
  have h10 : ¬ p true 2 3 := fun t => c799 h _x31 h7 t h1 h6 h2
  have h11 : ¬ p true 3 4 := fun t => c809 h _x31 h7 t h6 h1 h0
  have h12 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h8)
  have h13 : ¬ p false 0 2 := fun t => c17407 h h3 h9 t
  have h14 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h10)
  have h15 : p true 0 2 := Classical.byContradiction (fun t => c2 h h13 t)
  have h16 : ¬ p true 3 5 := fun t => c5792 h h14 h7 t h15
  have h17 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h16)
  have h18 : p true 0 6 := Classical.byContradiction (fun t => c18131 h h6 h16 h11 h8 h7 t h15 h3 _x19 _x31)
  have h19 : ¬ p false 1 4 := fun t => c18130 h t h12 h17 h7 h3 _x19 _x31
  have h20 : ¬ p true 1 4 := fun t => c451 h h18 h15 h0 _x31 t h6
  exact c9 h h19 h20
theorem c18153 (_x29 : p true 1 3) (_x11 : p false 1 6) (_x1 : p false 0 1) (_x13 : p false 2 4) (_x35 : p true 2 5) (_x16 : p false 3 4) (_x36 : p true 2 6) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h2 : p false 0 3 := Classical.byContradiction (fun t => c18112 h _x29 t _x35 _x36 _x31)
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h4 : ¬ p false 0 6 := fun t => c244 h t h2 _x16 _x13 h0 _x11
  have h5 : ¬ p false 3 5 := fun t => c26 h h3 _x1 h0 _x13 _x16 t
  exact c6727 h h5 h4 _x29
theorem c18154 (_x33 : p true 2 3) (_x28 : ¬ p true 1 2) (_x22 : ¬ p true 0 1) (_x37 : ¬ p true 3 4) (_x27 : p true 0 6) (_x23 : p true 0 2) (_x38 : p true 3 5) (_x29 : ¬ p true 1 3) (_x25 : ¬ p true 0 4) (_x34 : ¬ p true 2 4) (_x40 : p true 4 5) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p true 4 6 := fun t => c627 h _x27 _x23 _x33 _x38 _x40 t
  have h1 : ¬ p true 1 6 := fun t => c327 h _x27 _x23 _x33 _x38 _x31 t
  exact c1305 h _x22 _x28 _x29 h1 _x25 _x34 _x37 h0
theorem c18155 (_x3 : p false 0 3) (_x17 : ¬ p false 3 5) (_x11 : p false 1 6) (_x25 : ¬ p true 0 4) (_x14 : ¬ p false 2 5) (_x16 : p false 3 4) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h4 : ¬ p true 2 4 := fun t => c18152 h t _x14 _x16 _x19 _x31
  have h5 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h4)
  have h6 : p false 0 1 := Classical.byContradiction (fun t => c16879 h _x25 t)
  have h7 : ¬ p true 1 3 := fun t => c18153 h t _x11 h6 h5 h3 _x16 h2 _x31
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h7)
  have h9 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h10 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h11 : ¬ p false 0 2 := fun t => c17407 h _x25 _x3 t
  have h12 : ¬ p false 3 6 := fun t => c246 h h9 _x3 t _x11 h0 h5
  have h13 : ¬ p false 0 6 := fun t => c244 h t _x3 _x16 h5 h0 _x11
  have h14 : ¬ p false 2 6 := fun t => c180 h _x3 h6 _x11 t h5 _x16
  have h15 : p true 0 2 := Classical.byContradiction (fun t => c2 h h11 t)
  have h16 : p true 3 6 := Classical.byContradiction (fun t => c18 h h12 t)
  have h17 : p true 0 6 := Classical.byContradiction (fun t => c6 h h13 t)
  have h18 : ¬ p true 3 4 := fun t => c651 h h17 h15 h3 h10 t h16
  have h19 : ¬ p true 0 1 := fun t => c293 h h15 t _x31 h1 h16 h2
  have h20 : ¬ p true 1 2 := fun t => c315 h h17 h15 t _x31 h1 h16
  have h21 : ¬ p true 2 3 := fun t => c18154 h t h20 h19 h18 h17 h15 h1 h7 _x25 h4 h10 _x31
  have h22 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h21)
  have h23 : ¬ p false 4 6 := fun t => c236 h h9 _x3 h22 h0 _x11 t
  have h24 : p false 1 5 := Classical.byContradiction (fun t => c13162 h h8 _x17 _x3 h9 h6 h0 _x14 h5 t h22 h13)
  exact c16290 h h22 _x3 h23 h5 _x11 h24 h8 h14 _x14 h9
theorem c18156 (_x23 : p true 0 2) (_x22 : ¬ p true 0 1) (_x39 : p true 3 6) (_x28 : ¬ p true 1 2) (_x37 : ¬ p true 3 4) (_x24 : p true 0 3) (_x29 : ¬ p true 1 3) (_x25 : ¬ p true 0 4) (_x34 : ¬ p true 2 4) (_x35 : p true 2 5) (_x40 : p true 4 5) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p true 4 6 := fun t => c653 h _x24 _x23 _x35 _x40 t _x39
  have h1 : ¬ p true 1 6 := fun t => c333 h _x24 _x23 _x35 _x31 t _x39
  exact c1305 h _x22 _x28 _x29 h1 _x25 _x34 _x37 h0
theorem c18157 (_x41 : ¬ p true 4 6) (_x15 : ¬ p false 2 6) (_x2 : p false 0 2) (_x22 : ¬ p true 0 1) (_x28 : ¬ p true 1 2) (_x37 : ¬ p true 3 4) (_x27 : p true 0 6) (_x24 : p true 0 3) (_x29 : ¬ p true 1 3) (_x25 : ¬ p true 0 4) (_x34 : ¬ p true 2 4) (_x14 : ¬ p false 2 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c16879 h _x25 t)
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h5 : p true 1 6 := Classical.byContradiction (fun t => c1305 h _x22 _x28 _x29 t _x25 _x34 _x37 _x41)
  have h6 : ¬ p false 2 3 := fun t => c2437 h _x2 h1 h4 h0 h2 t _x14 _x15
  have h7 : ¬ p true 2 3 := fun t => c359 h _x27 _x24 t h3 _x31 h5
  exact c12 h h6 h7
theorem c18158 (_x39 : p true 3 6) (_x6 : ¬ p false 0 6) (_x17 : ¬ p false 3 5) (_x11 : p false 1 6) (_x25 : ¬ p true 0 4) (_x14 : ¬ p false 2 5) (_x16 : p false 3 4) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h2 : ¬ p false 0 3 := fun t => c18155 h t _x17 _x11 _x25 _x14 _x16 _x19 _x31
  have h3 : p true 0 3 := Classical.byContradiction (fun t => c3 h h2 t)
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h5 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h6 : ¬ p true 1 2 := fun t => c363 h h5 h3 h4 _x31 t h1
  have h7 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h8 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h9 : ¬ p true 3 4 := fun t => c687 h h5 h3 t h8 h7 h1
  have h10 : ¬ p true 2 4 := fun t => c18152 h t _x14 _x16 _x19 _x31
  have h11 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h10)
  have h12 : p false 0 1 := Classical.byContradiction (fun t => c16879 h _x25 t)
  have h13 : ¬ p true 1 3 := fun t => c18153 h t _x11 h12 h11 h7 _x16 h1 _x31
  have h14 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h13)
  have h15 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h16 : ¬ p true 0 1 := fun t => c289 h h3 t _x31 h7 h1 _x39
  have h17 : ¬ p true 0 2 := fun t => c18156 h t h16 _x39 h6 h9 h3 h13 _x25 h10 h7 h8 _x31
  have h18 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h17)
  have h19 : ¬ p false 3 6 := fun t => c198 h h15 h18 h0 _x11 t _x16
  have h20 : ¬ p false 2 6 := fun t => c218 h h15 h18 t _x11 h14 _x16
  have h21 : p true 4 6 := Classical.byContradiction (fun t => c18157 h t h20 h18 h16 h6 h9 h5 h3 h13 _x25 h10 _x14 _x31)
  have h22 : ¬ p true 2 3 := fun t => c675 h h5 h3 t h7 h8 h21
  have h23 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h22)
  have h24 : ¬ p false 4 6 := fun t => c188 h h18 h12 _x11 t _x16 h23
  have h25 : p false 1 5 := Classical.byContradiction (fun t => c1863 h t _x14 _x17 _x19 _x6 h20 h19 h24)
  have h26 : p false 0 5 := Classical.byContradiction (fun t => c1868 h t _x14 _x17 _x19 _x6 h20 h19 h24)
  exact c94 h h26 h18 h11 _x16 h14 h25
theorem c18159 (_x6 : ¬ p false 0 6) (_x17 : ¬ p false 3 5) (_x11 : p false 1 6) (_x25 : ¬ p true 0 4) (_x14 : ¬ p false 2 5) (_x16 : p false 3 4) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 0 3 := fun t => c18155 h t _x17 _x11 _x25 _x14 _x16 _x19 _x31
  have h2 : p true 0 3 := Classical.byContradiction (fun t => c3 h h1 t)
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h5 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h6 : ¬ p true 2 4 := fun t => c18152 h t _x14 _x16 _x19 _x31
  have h7 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h6)
  have h8 : p false 0 1 := Classical.byContradiction (fun t => c16879 h _x25 t)
  have h9 : ¬ p true 1 3 := fun t => c18153 h t _x11 h8 h7 h5 _x16 h4 _x31
  have h10 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h11 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h12 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h13 : ¬ p true 3 4 := fun t => c687 h h12 h2 t h11 h5 h4
  have h14 : ¬ p true 1 2 := fun t => c363 h h12 h2 h3 _x31 t h4
  have h15 : ¬ p true 3 6 := fun t => c18158 h t _x6 _x17 _x11 _x25 _x14 _x16 _x19 _x31
  have h16 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h15)
  have h17 : ¬ p false 0 2 := fun t => c198 h h10 t h0 _x11 h16 _x16
  have h18 : ¬ p false 2 3 := fun t => c182 h h10 h8 _x11 h16 t h7
  have h19 : p true 0 2 := Classical.byContradiction (fun t => c2 h h17 t)
  have h20 : p true 2 3 := Classical.byContradiction (fun t => c12 h h18 t)
  have h21 : ¬ p true 0 1 := fun t => c291 h h12 t _x31 h3 h20 h4
  exact c18154 h h20 h14 h21 h13 h12 h19 h3 h9 _x25 h6 h11 _x31
theorem c18161 (_x28 : p true 1 2) (_x39 : p true 3 6) (_x23 : p true 0 2) (_x24 : p true 0 3) (_x8 : p false 1 3) (_x11 : p false 1 6) (_x4 : p false 0 4) (_x16 : p false 3 4) (_x36 : p true 2 6) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p true 5 6 := fun t => c317 h _x24 _x23 _x28 _x31 t _x39
  have h1 : ¬ p true 0 5 := fun t => c369 h t _x24 _x39 _x36 _x28 _x31
  have h2 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h0)
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  exact c596 h h3 _x4 _x16 _x8 _x11 h2
theorem c18162 (_x17 : ¬ p false 3 5) (_x11 : p false 1 6) (_x25 : ¬ p true 0 4) (_x14 : ¬ p false 2 5) (_x16 : p false 3 4) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : ¬ p true 2 4 := fun t => c18152 h t _x14 _x16 _x19 _x31
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h3)
  have h5 : p false 0 1 := Classical.byContradiction (fun t => c16879 h _x25 t)
  have h6 : ¬ p true 1 3 := fun t => c18153 h t _x11 h5 h4 h2 _x16 h1 _x31
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h6)
  have h8 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h9 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h10 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h11 : ¬ p false 0 3 := fun t => c18155 h t _x17 _x11 _x25 _x14 _x16 _x19 _x31
  have h12 : p true 0 3 := Classical.byContradiction (fun t => c3 h h11 t)
  have h13 : p false 0 6 := Classical.byContradiction (fun t => c18159 h t _x17 _x11 _x25 _x14 _x16 _x19 _x31)
  have h14 : ¬ p false 0 2 := fun t => c214 h h13 t h4 _x16 h7 _x11
  have h15 : ¬ p false 3 6 := fun t => c254 h h13 h8 h4 h0 h7 t
  have h16 : p true 0 2 := Classical.byContradiction (fun t => c2 h h14 t)
  have h17 : p true 3 6 := Classical.byContradiction (fun t => c18 h h15 t)
  have h18 : ¬ p true 0 1 := fun t => c293 h h16 t _x31 h10 h17 h1
  have h19 : ¬ p true 1 2 := fun t => c18161 h t h17 h16 h12 h7 _x11 h8 _x16 h1 _x31
  have h20 : p true 3 4 := Classical.byContradiction (fun t => c18156 h h16 h18 h17 h19 t h12 h6 _x25 h3 h2 h9 _x31)
  have h21 : ¬ p true 5 6 := fun t => c669 h h12 h16 h1 t h9 h20
  have h22 : ¬ p true 0 5 := fun t => c659 h t h16 h1 h17 h20 h9
  have h23 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h21)
  have h24 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h22)
  exact c596 h h24 h8 _x16 h7 _x11 h23
theorem c18163 (_x3 : p false 0 3) (_x22 : ¬ p true 0 1) (_x23 : p true 0 2) (_x39 : p true 3 6) (_x11 : p false 1 6) (_x25 : ¬ p true 0 4) (_x14 : ¬ p false 2 5) (_x16 : p false 3 4) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : ¬ p true 2 4 := fun t => c18152 h t _x14 _x16 _x19 _x31
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h3)
  have h5 : p false 0 1 := Classical.byContradiction (fun t => c16879 h _x25 t)
  have h6 : ¬ p true 1 3 := fun t => c18153 h t _x11 h5 h4 h2 _x16 h1 _x31
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h6)
  have h8 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h9 : p false 3 5 := Classical.byContradiction (fun t => c18162 h t _x11 _x25 _x14 _x16 _x19 _x31)
  have h10 : ¬ p false 0 5 := fun t => c134 h t h8 h4 h0 h7 h9
  have h11 : p true 0 5 := Classical.byContradiction (fun t => c5 h h10 t)
  have h12 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h13 : ¬ p true 3 4 := fun t => c659 h h11 _x23 h1 _x39 t h12
  have h14 : ¬ p false 3 6 := fun t => c246 h h8 _x3 t _x11 h0 h4
  have h15 : ¬ p false 0 6 := fun t => c244 h t _x3 _x16 h4 h0 _x11
  have h16 : ¬ p false 2 6 := fun t => c180 h _x3 h5 _x11 t h4 _x16
  have h17 : ¬ p false 1 5 := fun t => c126 h h8 _x3 h9 t h0 h4
  have h18 : p true 0 6 := Classical.byContradiction (fun t => c6 h h15 t)
  have h19 : p false 4 6 := Classical.byContradiction (fun t => c1878 h h10 h17 _x14 _x19 h15 h16 h14 t)
  have h20 : ¬ p false 2 3 := fun t => c186 h _x3 h5 _x11 h19 h4 t
  have h21 : p true 2 3 := Classical.byContradiction (fun t => c12 h h20 t)
  have h22 : ¬ p true 4 6 := fun t => c631 h h11 _x23 h21 _x39 t h12
  have h23 : ¬ p true 1 6 := fun t => c329 h h11 _x23 h21 _x39 t _x31
  exact c17676 h _x39 h23 h22 h21 h13 _x22 h18 h2 h11 h6 h12 _x31
theorem c18164 (_x22 : ¬ p true 0 1) (_x23 : p true 0 2) (_x39 : p true 3 6) (_x11 : p false 1 6) (_x25 : ¬ p true 0 4) (_x14 : ¬ p false 2 5) (_x16 : p false 3 4) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : ¬ p true 2 4 := fun t => c18152 h t _x14 _x16 _x19 _x31
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h3)
  have h5 : p false 0 1 := Classical.byContradiction (fun t => c16879 h _x25 t)
  have h6 : ¬ p true 1 3 := fun t => c18153 h t _x11 h5 h4 h2 _x16 h1 _x31
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h6)
  have h8 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h9 : p false 3 5 := Classical.byContradiction (fun t => c18162 h t _x11 _x25 _x14 _x16 _x19 _x31)
  have h10 : ¬ p false 0 5 := fun t => c134 h t h8 h4 h0 h7 h9
  have h11 : p true 0 5 := Classical.byContradiction (fun t => c5 h h10 t)
  have h12 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h13 : ¬ p true 3 4 := fun t => c659 h h11 _x23 h1 _x39 t h12
  have h14 : ¬ p false 5 6 := fun t => c546 h h8 h5 _x11 t h9 _x16
  have h15 : p true 5 6 := Classical.byContradiction (fun t => c21 h h14 t)
  have h16 : ¬ p false 0 3 := fun t => c18163 h t _x22 _x23 _x39 _x11 _x25 _x14 _x16 _x19 _x31
  have h17 : p true 0 3 := Classical.byContradiction (fun t => c3 h h16 t)
  have h18 : ¬ p true 1 2 := fun t => c317 h h17 _x23 t _x31 h15 _x39
  exact c18156 h _x23 _x22 _x39 h18 h13 h17 h6 _x25 h3 h2 h12 _x31
theorem c18165 (_x23 : p true 0 2) (_x39 : p true 3 6) (_x11 : p false 1 6) (_x25 : ¬ p true 0 4) (_x14 : ¬ p false 2 5) (_x16 : p false 3 4) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c16879 h _x25 t)
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c18162 h t _x11 _x25 _x14 _x16 _x19 _x31)
  have h3 : ¬ p false 5 6 := fun t => c546 h h1 h0 _x11 t h2 _x16
  have h4 : p true 5 6 := Classical.byContradiction (fun t => c21 h h3 t)
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h6 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h7 : ¬ p true 2 4 := fun t => c18152 h t _x14 _x16 _x19 _x31
  have h8 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h7)
  have h9 : ¬ p true 1 3 := fun t => c18153 h t _x11 h0 h8 h6 _x16 h5 _x31
  have h10 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h11 : p true 0 1 := Classical.byContradiction (fun t => c18164 h t _x23 _x39 _x11 _x25 _x14 _x16 _x19 _x31)
  have h12 : ¬ p true 4 6 := fun t => c413 h _x23 h11 _x31 h10 t h5
  have h13 : ¬ p true 0 3 := fun t => c289 h t h11 _x31 h6 h5 _x39
  have h14 : ¬ p true 1 4 := fun t => c401 h _x23 h11 t h10 h4 h5
  have h15 : ¬ p true 2 3 := fun t => c297 h _x23 h11 _x31 h4 _x39 t
  have h16 : ¬ p true 3 5 := fun t => c293 h _x23 h11 _x31 t _x39 h5
  exact c1660 h h13 h9 h15 h16 _x25 h14 h7 h12
theorem c18166 (_x39 : p true 3 6) (_x11 : p false 1 6) (_x25 : ¬ p true 0 4) (_x14 : ¬ p false 2 5) (_x16 : p false 3 4) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : ¬ p true 2 4 := fun t => c18152 h t _x14 _x16 _x19 _x31
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h3)
  have h5 : p false 0 1 := Classical.byContradiction (fun t => c16879 h _x25 t)
  have h6 : ¬ p true 1 3 := fun t => c18153 h t _x11 h5 h4 h2 _x16 h1 _x31
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h6)
  have h8 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h9 : p false 3 5 := Classical.byContradiction (fun t => c18162 h t _x11 _x25 _x14 _x16 _x19 _x31)
  have h10 : ¬ p false 0 5 := fun t => c134 h t h8 h4 h0 h7 h9
  have h11 : p true 0 5 := Classical.byContradiction (fun t => c5 h h10 t)
  have h12 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h13 : ¬ p true 0 2 := fun t => c18165 h t _x39 _x11 _x25 _x14 _x16 _x19 _x31
  have h14 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h13)
  have h15 : ¬ p false 0 3 := fun t => c4881 h h8 t h5 h14
  have h16 : ¬ p false 3 6 := fun t => c198 h h8 h14 h0 _x11 t _x16
  have h17 : ¬ p false 2 6 := fun t => c218 h h8 h14 t _x11 h7 _x16
  have h18 : ¬ p false 0 6 := fun t => c214 h t h14 h4 _x16 h7 _x11
  have h19 : ¬ p false 1 5 := fun t => c78 h h8 h14 h0 t h9 _x16
  have h20 : p true 0 3 := Classical.byContradiction (fun t => c3 h h15 t)
  have h21 : p true 0 6 := Classical.byContradiction (fun t => c6 h h18 t)
  have h22 : p false 4 6 := Classical.byContradiction (fun t => c1878 h h10 h19 _x14 _x19 h18 h17 h16 t)
  have h23 : ¬ p true 1 2 := fun t => c369 h h11 h20 _x39 h1 t _x31
  have h24 : ¬ p true 0 1 := fun t => c289 h h20 t _x31 h2 h1 _x39
  have h25 : ¬ p true 3 4 := fun t => c687 h h21 h20 t h12 h2 h1
  have h26 : ¬ p false 2 3 := fun t => c2437 h h14 h5 h22 h7 h4 t _x14 h17
  have h27 : p true 4 6 := Classical.byContradiction (fun t => c18157 h t h17 h14 h24 h23 h25 h21 h20 h6 _x25 h3 _x14 _x31)
  have h28 : p true 2 3 := Classical.byContradiction (fun t => c12 h h26 t)
  exact c675 h h21 h20 h28 h2 h12 h27
theorem c18167 (_x11 : p false 1 6) (_x25 : ¬ p true 0 4) (_x14 : ¬ p false 2 5) (_x16 : p false 3 4) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c16879 h _x25 t)
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h3 : ¬ p true 2 4 := fun t => c18152 h t _x14 _x16 _x19 _x31
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h3)
  have h5 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h6 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h7 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h8 : ¬ p true 1 3 := fun t => c18153 h t _x11 h1 h4 h5 _x16 h6 _x31
  have h9 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h8)
  have h10 : p false 3 5 := Classical.byContradiction (fun t => c18162 h t _x11 _x25 _x14 _x16 _x19 _x31)
  have h11 : ¬ p false 5 6 := fun t => c546 h h2 h1 _x11 t h10 _x16
  have h12 : ¬ p false 0 5 := fun t => c134 h t h2 h4 h0 h9 h10
  have h13 : p true 5 6 := Classical.byContradiction (fun t => c21 h h11 t)
  have h14 : p true 0 5 := Classical.byContradiction (fun t => c5 h h12 t)
  have h15 : ¬ p true 3 6 := fun t => c18166 h t _x11 _x25 _x14 _x16 _x19 _x31
  have h16 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h15)
  have h17 : ¬ p false 0 6 := fun t => c254 h t h2 h4 h0 h9 h16
  have h18 : ¬ p false 0 3 := fun t => c246 h h2 t h16 _x11 h0 h4
  have h19 : ¬ p false 2 3 := fun t => c182 h h2 h1 _x11 h16 t h4
  have h20 : p true 0 6 := Classical.byContradiction (fun t => c6 h h17 t)
  have h21 : p true 0 3 := Classical.byContradiction (fun t => c3 h h18 t)
  have h22 : p true 2 3 := Classical.byContradiction (fun t => c12 h h19 t)
  have h23 : ¬ p true 3 4 := fun t => c687 h h20 h21 t h7 h5 h6
  have h24 : ¬ p true 1 2 := fun t => c355 h h20 h21 h22 t _x31 h13
  have h25 : ¬ p true 1 6 := fun t => c361 h h14 h21 h22 h6 t _x31
  have h26 : ¬ p true 4 6 := fun t => c679 h h14 h21 h22 h6 t h7
  have h27 : ¬ p true 0 1 := fun t => c295 h h21 t _x31 h13 h6 h22
  exact c1305 h h27 h24 h8 h25 _x25 h3 h23 h26
theorem c18168 (_x5 : ¬ p false 0 5) (_x20 : ¬ p false 4 6) (_x12 : p false 2 3) (_x6 : ¬ p false 0 6) (_x15 : ¬ p false 2 6) (_x11 : ¬ p false 1 6) (_x1 : p false 0 1) (_x4 : p false 0 4) (_x13 : p false 2 4) (_x14 : ¬ p false 2 5) (_x19 : ¬ p false 4 5) : False := by
  have h0 : p false 3 5 := Classical.byContradiction (fun t => c1870 h _x5 _x14 t _x19 _x6 _x11 _x15 _x20)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c1880 h _x5 t _x14 _x19 _x6 _x11 _x15 _x20)
  exact c62 h _x4 _x1 h1 h0 _x12 _x13
theorem c18169 (_x12 : p false 2 3) (_x6 : ¬ p false 0 6) (_x18 : p false 3 6) (_x11 : ¬ p false 1 6) (_x1 : p false 0 1) (_x4 : p false 0 4) (_x13 : p false 2 4) (_x14 : ¬ p false 2 5) (_x16 : p false 3 4) (_x19 : ¬ p false 4 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 2 6 := fun t => c150 h _x4 _x1 h0 t _x18 _x16
  have h2 : ¬ p false 4 6 := fun t => c144 h _x4 _x1 h0 _x12 _x18 t
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c18168 h t h2 _x12 _x6 h1 _x11 _x1 _x4 _x13 _x14 _x19)
  have h4 : ¬ p false 3 5 := fun t => c26 h h3 _x1 h0 _x13 _x16 t
  have h5 : ¬ p false 1 5 := fun t => c140 h h3 _x4 _x16 _x12 h0 t
  exact c1865 h h5 _x14 h4 _x19 _x6 _x11 h1 h2
theorem c18170 (_x18 : p false 3 6) (_x8 : p false 1 3) (_x25 : ¬ p true 0 4) (_x14 : ¬ p false 2 5) (_x16 : p false 3 4) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 1 6 := fun t => c18167 h t _x25 _x14 _x16 _x19 _x31
  have h2 : p true 1 6 := Classical.byContradiction (fun t => c11 h h1 t)
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c16879 h _x25 t)
  have h4 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h5 : ¬ p true 2 4 := fun t => c18152 h t _x14 _x16 _x19 _x31
  have h6 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h5)
  have h7 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h8 : ¬ p false 2 6 := fun t => c150 h h4 h3 h0 t _x18 _x16
  have h9 : ¬ p false 0 6 := fun t => c254 h t h4 h6 h0 _x8 _x18
  have h10 : p true 0 6 := Classical.byContradiction (fun t => c6 h h9 t)
  have h11 : ¬ p false 2 3 := fun t => c18169 h t h9 _x18 h1 h3 h4 h6 _x14 _x16 _x19
  have h12 : p true 2 3 := Classical.byContradiction (fun t => c12 h h11 t)
  have h13 : ¬ p true 0 3 := fun t => c359 h h10 t h12 h7 _x31 h2
  have h14 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h13)
  have h15 : ¬ p false 0 2 := fun t => c17407 h _x25 h14 t
  have h16 : ¬ p false 4 6 := fun t => c148 h h14 h3 h0 h6 t _x18
  have h17 : p true 0 2 := Classical.byContradiction (fun t => c2 h h15 t)
  have h18 : ¬ p true 3 5 := fun t => c327 h h10 h17 h12 t _x31 h2
  have h19 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h18)
  have h20 : ¬ p false 0 5 := fun t => c134 h t h4 h6 h0 _x8 h19
  have h21 : ¬ p false 1 5 := fun t => c126 h h4 h14 h19 t h0 h6
  exact c1880 h h20 h21 _x14 _x19 h9 h1 h8 h16
theorem c18171 (_x26 : p true 0 5) (_x33 : p true 2 3) (_x39 : p true 3 6) (_x32 : p true 1 6) (_x1 : p false 0 1) (_x4 : p false 0 4) (_x36 : p true 2 6) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p true 0 2 := fun t => c329 h _x26 t _x33 _x39 _x32 _x31
  have h1 : ¬ p true 0 3 := fun t => c361 h _x26 t _x33 _x36 _x32 _x31
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h0)
  have h3 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h1)
  exact c4881 h _x4 h3 _x1 h2
theorem c18172 (_x3 : p false 0 3) (_x33 : p true 2 3) (_x29 : ¬ p true 1 3) (_x25 : ¬ p true 0 4) (_x14 : ¬ p false 2 5) (_x16 : p false 3 4) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c16879 h _x25 t)
  have h2 : ¬ p true 2 4 := fun t => c18152 h t _x14 _x16 _x19 _x31
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h2)
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h5 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h6 : ¬ p false 1 6 := fun t => c18167 h t _x25 _x14 _x16 _x19 _x31
  have h7 : p true 1 6 := Classical.byContradiction (fun t => c11 h h6 t)
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h9 : ¬ p false 3 6 := fun t => c18170 h t h8 _x25 _x14 _x16 _x19 _x31
  have h10 : p true 3 6 := Classical.byContradiction (fun t => c18 h h9 t)
  have h11 : ¬ p true 0 5 := fun t => c18171 h t _x33 h10 h7 h1 h5 h4 _x31
  have h12 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h11)
  have h13 : ¬ p false 3 5 := fun t => c26 h h12 h1 h0 h3 _x16 t
  have h14 : p true 3 5 := Classical.byContradiction (fun t => c17 h h13 t)
  have h15 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h16 : ¬ p false 0 2 := fun t => c17407 h _x25 _x3 t
  have h17 : ¬ p false 1 5 := fun t => c124 h h12 _x3 _x16 h3 h0 t
  have h18 : p true 0 2 := Classical.byContradiction (fun t => c2 h h16 t)
  have h19 : ¬ p true 0 6 := fun t => c327 h t h18 _x33 h14 _x31 h7
  have h20 : ¬ p true 0 1 := fun t => c293 h h18 t _x31 h14 h10 h4
  have h21 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h19)
  have h22 : ¬ p false 4 6 := fun t => c18122 h t h11 h20 _x3 _x29 h19 h16 h7 _x25 h15 _x16 _x19 _x31
  have h23 : ¬ p false 2 6 := fun t => c258 h h21 h5 _x16 h8 h0 t
  exact c16206 h h3 h22 _x3 h13 h21 h6 h17 h8 h23 _x14 h5
theorem c18173 (_x33 : p true 2 3) (_x29 : ¬ p true 1 3) (_x25 : ¬ p true 0 4) (_x14 : ¬ p false 2 5) (_x16 : p false 3 4) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : ¬ p false 3 6 := fun t => c18170 h t h1 _x25 _x14 _x16 _x19 _x31
  have h3 : p true 3 6 := Classical.byContradiction (fun t => c18 h h2 t)
  have h4 : ¬ p false 1 6 := fun t => c18167 h t _x25 _x14 _x16 _x19 _x31
  have h5 : p true 1 6 := Classical.byContradiction (fun t => c11 h h4 t)
  have h6 : p false 0 1 := Classical.byContradiction (fun t => c16879 h _x25 t)
  have h7 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h8 : ¬ p true 2 4 := fun t => c18152 h t _x14 _x16 _x19 _x31
  have h9 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h8)
  have h10 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h11 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h12 : ¬ p true 0 5 := fun t => c18171 h t _x33 h3 h5 h6 h7 h11 _x31
  have h13 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h12)
  have h14 : ¬ p false 3 5 := fun t => c26 h h13 h6 h0 h9 _x16 t
  have h15 : ¬ p false 0 3 := fun t => c18172 h t _x33 _x29 _x25 _x14 _x16 _x19 _x31
  have h16 : p true 0 3 := Classical.byContradiction (fun t => c3 h h15 t)
  have h17 : ¬ p true 0 2 := fun t => c333 h h16 t h10 _x31 h5 h3
  have h18 : ¬ p true 0 6 := fun t => c359 h t h16 _x33 h10 _x31 h5
  have h19 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h17)
  have h20 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h18)
  have h21 : ¬ p false 1 5 := fun t => c94 h h13 h19 h9 _x16 h1 t
  have h22 : ¬ p false 2 6 := fun t => c258 h h20 h7 _x16 h1 h0 t
  exact c16106 h _x16 h4 h13 h20 h14 h21 h2 h19 h1 h22 _x14
theorem c18174 (_x2 : p false 0 2) (_x5 : p false 0 5) (_x12 : p false 2 3) (_x18 : ¬ p false 3 6) (_x8 : p false 1 3) (_x11 : ¬ p false 1 6) (_x1 : p false 0 1) (_x4 : p false 0 4) (_x13 : p false 2 4) (_x14 : ¬ p false 2 5) (_x16 : p false 3 4) (_x19 : ¬ p false 4 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 1 5 := fun t => c140 h _x5 _x4 _x16 _x12 h0 t
  have h2 : ¬ p false 3 5 := fun t => c26 h _x5 _x1 h0 _x13 _x16 t
  have h3 : ¬ p false 2 6 := fun t => c18071 h _x4 _x16 _x12 _x1 _x13 _x14 _x2 _x8 t _x19
  have h4 : ¬ p false 4 6 := fun t => c4666 h t _x12 _x13 _x14 _x8 _x4 _x2 _x1
  exact c1862 h h1 _x14 h2 _x19 _x11 h3 _x18 h4
theorem c18175 (_x5 : p false 0 5) (_x29 : ¬ p true 1 3) (_x25 : ¬ p true 0 4) (_x14 : ¬ p false 2 5) (_x16 : p false 3 4) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 2 3 := fun t => c18173 h t _x29 _x25 _x14 _x16 _x19 _x31
  have h2 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h1)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : ¬ p false 3 6 := fun t => c18170 h t h3 _x25 _x14 _x16 _x19 _x31
  have h5 : ¬ p false 1 6 := fun t => c18167 h t _x25 _x14 _x16 _x19 _x31
  have h6 : p true 1 6 := Classical.byContradiction (fun t => c11 h h5 t)
  have h7 : p false 0 1 := Classical.byContradiction (fun t => c16879 h _x25 t)
  have h8 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h9 : ¬ p true 2 4 := fun t => c18152 h t _x14 _x16 _x19 _x31
  have h10 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h9)
  have h11 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h12 : ¬ p false 3 5 := fun t => c26 h _x5 h7 h0 h10 _x16 t
  have h13 : ¬ p false 1 5 := fun t => c140 h _x5 h8 _x16 h2 h0 t
  have h14 : p true 3 5 := Classical.byContradiction (fun t => c17 h h12 t)
  have h15 : ¬ p false 0 2 := fun t => c18174 h t _x5 h2 h4 h3 h5 h7 h8 h10 _x14 _x16 _x19
  have h16 : p true 0 2 := Classical.byContradiction (fun t => c2 h h15 t)
  have h17 : ¬ p true 0 3 := fun t => c341 h t h16 h11 h6 _x31 h14
  have h18 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h17)
  have h19 : p false 0 6 := Classical.byContradiction (fun t => c13109 h h3 _x16 h7 h18 h8 _x5 t h2 h10 h0)
  have h20 : ¬ p false 2 6 := fun t => c258 h h19 h8 _x16 h3 h0 t
  have h21 : ¬ p false 4 6 := fun t => c226 h h19 h18 h3 h0 h10 t
  exact c16206 h h10 h21 h18 h12 h19 h5 h13 h3 h20 _x14 h8
theorem c18176 (_x23 : p true 0 2) (_x29 : ¬ p true 1 3) (_x25 : ¬ p true 0 4) (_x14 : ¬ p false 2 5) (_x16 : p false 3 4) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 0 5 := fun t => c18175 h t _x29 _x25 _x14 _x16 _x19 _x31
  have h2 : p true 0 5 := Classical.byContradiction (fun t => c5 h h1 t)
  have h3 : ¬ p true 2 3 := fun t => c18173 h t _x29 _x25 _x14 _x16 _x19 _x31
  have h4 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h3)
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h6 : ¬ p false 3 6 := fun t => c18170 h t h5 _x25 _x14 _x16 _x19 _x31
  have h7 : p true 3 6 := Classical.byContradiction (fun t => c18 h h6 t)
  have h8 : ¬ p false 1 6 := fun t => c18167 h t _x25 _x14 _x16 _x19 _x31
  have h9 : p true 1 6 := Classical.byContradiction (fun t => c11 h h8 t)
  have h10 : p false 0 1 := Classical.byContradiction (fun t => c16879 h _x25 t)
  have h11 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h12 : ¬ p true 2 4 := fun t => c18152 h t _x14 _x16 _x19 _x31
  have h13 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h12)
  have h14 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h15 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h16 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h17 : ¬ p true 0 3 := fun t => c333 h t _x23 h14 _x31 h9 h7
  have h18 : ¬ p true 1 4 := fun t => c459 h h2 _x23 h15 h9 t h16
  have h19 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h17)
  have h20 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h18)
  have h21 : p false 0 6 := Classical.byContradiction (fun t => c13312 h h20 h0 h19 t h11 h4 h10 h13)
  have h22 : p false 3 5 := Classical.byContradiction (fun t => c1951 h h1 h4 h13 h10 _x19 _x14 t h11 h19 h20 h5 h0)
  have h23 : ¬ p false 2 6 := fun t => c258 h h21 h11 _x16 h5 h0 t
  have h24 : ¬ p false 4 6 := fun t => c226 h h21 h19 h5 h0 h13 t
  have h25 : ¬ p false 1 5 := fun t => c62 h h11 h10 t h22 h4 h13
  exact c1877 h h1 h25 _x14 _x19 h8 h23 h6 h24
theorem c18177 (_x29 : ¬ p true 1 3) (_x25 : ¬ p true 0 4) (_x14 : ¬ p false 2 5) (_x16 : p false 3 4) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p false 1 6 := fun t => c18167 h t _x25 _x14 _x16 _x19 _x31
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c16879 h _x25 t)
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h3 : ¬ p true 2 4 := fun t => c18152 h t _x14 _x16 _x19 _x31
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h3)
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h6 : ¬ p false 3 6 := fun t => c18170 h t h5 _x25 _x14 _x16 _x19 _x31
  have h7 : ¬ p true 2 3 := fun t => c18173 h t _x29 _x25 _x14 _x16 _x19 _x31
  have h8 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h7)
  have h9 : ¬ p false 0 5 := fun t => c18175 h t _x29 _x25 _x14 _x16 _x19 _x31
  have h10 : ¬ p true 0 2 := fun t => c18176 h t _x29 _x25 _x14 _x16 _x19 _x31
  have h11 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h10)
  have h12 : ¬ p false 2 6 := fun t => c18071 h h2 _x16 h8 h1 h4 _x14 h11 h5 t _x19
  have h13 : ¬ p false 4 6 := fun t => c4666 h t h8 h4 _x14 h5 h2 h11 h1
  have h14 : p false 1 5 := Classical.byContradiction (fun t => c1877 h h9 t _x14 _x19 h0 h12 h6 h13)
  have h15 : p false 3 5 := Classical.byContradiction (fun t => c1867 h h9 _x14 t _x19 h0 h12 h6 h13)
  exact c62 h h2 h1 h14 h15 h8 h4
theorem c18178 (_x25 : ¬ p true 0 4) (_x14 : ¬ p false 2 5) (_x16 : p false 3 4) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 2 4 := fun t => c18152 h t _x14 _x16 _x19 _x31
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h1)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h5 : p false 0 1 := Classical.byContradiction (fun t => c16879 h _x25 t)
  have h6 : ¬ p false 1 6 := fun t => c18167 h t _x25 _x14 _x16 _x19 _x31
  have h7 : p true 1 6 := Classical.byContradiction (fun t => c11 h h6 t)
  have h8 : p true 1 3 := Classical.byContradiction (fun t => c18177 h t _x25 _x14 _x16 _x19 _x31)
  have h9 : ¬ p true 0 5 := fun t => c10284 h t h8
  have h10 : p false 0 3 := Classical.byContradiction (fun t => c18112 h h8 t h3 h4 _x31)
  have h11 : p true 0 6 := Classical.byContradiction (fun t => c10884 h h1 t h8)
  have h12 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h9)
  have h13 : ¬ p false 0 2 := fun t => c17407 h _x25 h10 t
  have h14 : ¬ p false 3 5 := fun t => c26 h h12 h5 h0 h2 _x16 t
  have h15 : p true 0 2 := Classical.byContradiction (fun t => c2 h h13 t)
  have h16 : p true 3 5 := Classical.byContradiction (fun t => c17 h h14 t)
  exact c335 h h11 h15 h3 h16 h8 h7
theorem c18179 (_x29 : p true 1 3) (_x38 : p true 3 5) (_x32 : p true 1 6) (_x25 : p true 0 4) (_x34 : ¬ p true 2 4) (_x40 : p true 4 5) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c10884 h _x34 t _x29)
  exact c605 h h0 _x25 _x40 _x38 _x29 _x32
theorem c18180 (_x15 : ¬ p false 2 6) (_x12 : p false 2 3) (_x8 : p false 1 3) (_x38 : p true 3 5) (_x1 : p false 0 1) (_x2 : p false 0 2) (_x25 : p true 0 4) (_x13 : p false 2 4) (_x14 : ¬ p false 2 5) : False := by
  have h0 : p false 4 6 := Classical.byContradiction (fun t => c12544 h _x38 _x14 _x15 _x25 _x2 _x1 t)
  exact c2437 h _x2 _x1 h0 _x8 _x13 _x12 _x14 _x15
theorem c18181 (_x27 : p true 0 6) (_x5 : p false 0 5) (_x11 : ¬ p false 1 6) (_x14 : ¬ p false 2 5) (_x16 : p false 3 4) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h3 : p true 0 4 := Classical.byContradiction (fun t => c18178 h t _x14 _x16 _x19 _x31)
  have h4 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h5 : ¬ p true 0 2 := fun t => c461 h h3 t h2 h4 _x31 h1
  have h6 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h5)
  have h7 : ¬ p true 2 4 := fun t => c18152 h t _x14 _x16 _x19 _x31
  have h8 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h7)
  have h9 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h10 : ¬ p true 0 1 := fun t => c421 h h3 t h4 h2 h9 h1
  have h11 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h10)
  have h12 : ¬ p false 3 5 := fun t => c26 h _x5 h11 h0 h8 _x16 t
  have h13 : p true 3 5 := Classical.byContradiction (fun t => c17 h h12 t)
  have h14 : ¬ p true 1 3 := fun t => c18179 h t h13 h4 h3 h7 h1
  have h15 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h14)
  have h16 : ¬ p false 1 5 := fun t => c94 h _x5 h6 h8 _x16 h15 t
  have h17 : ¬ p true 1 4 := fun t => c471 h _x27 h3 t _x31 h9 h2
  have h18 : ¬ p true 2 3 := fun t => c725 h _x27 h3 h1 h13 t h2
  have h19 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h17)
  have h20 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h18)
  have h21 : p false 2 6 := Classical.byContradiction (fun t => c18180 h t h20 h15 h13 h11 h6 h3 h8 _x14)
  have h22 : ¬ p false 4 6 := fun t => c160 h h6 h11 h15 _x16 t h21
  have h23 : ¬ p false 0 6 := fun t => c158 h t h11 h15 _x16 h8 h21
  have h24 : ¬ p false 3 6 := fun t => c172 h h6 h11 h19 _x16 t h21
  exact c2401 h _x19 h16 h22 h24 h23 _x11 h0 h11 _x14 h8 _x16
theorem c18182 (_x5 : p false 0 5) (_x11 : ¬ p false 1 6) (_x14 : ¬ p false 2 5) (_x16 : p false 3 4) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : p true 0 4 := Classical.byContradiction (fun t => c18178 h t _x14 _x16 _x19 _x31)
  have h4 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h5 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h6 : ¬ p true 0 1 := fun t => c421 h h3 t h5 h1 h2 h4
  have h7 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h6)
  have h8 : ¬ p true 0 2 := fun t => c461 h h3 t h1 h5 _x31 h4
  have h9 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h8)
  have h10 : ¬ p true 2 4 := fun t => c18152 h t _x14 _x16 _x19 _x31
  have h11 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h10)
  have h12 : ¬ p false 3 5 := fun t => c26 h _x5 h7 h0 h11 _x16 t
  have h13 : p true 3 5 := Classical.byContradiction (fun t => c17 h h12 t)
  have h14 : ¬ p true 1 3 := fun t => c18179 h t h13 h5 h3 h10 h4
  have h15 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h14)
  have h16 : ¬ p false 1 5 := fun t => c94 h _x5 h9 h11 _x16 h15 t
  have h17 : ¬ p true 0 6 := fun t => c18181 h t _x5 _x11 _x14 _x16 _x19 _x31
  have h18 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h17)
  have h19 : ¬ p false 3 6 := fun t => c146 h h18 h7 h0 h11 _x16 t
  have h20 : ¬ p false 2 6 := fun t => c158 h h18 h7 h15 _x16 h11 t
  exact c16106 h _x16 _x11 _x5 h18 h12 h16 h19 h9 h15 h20 _x14
theorem c18183 (_x15 : ¬ p false 2 6) (_x38 : p true 3 5) (_x8 : p false 1 3) (_x1 : p false 0 1) (_x2 : p false 0 2) (_x25 : p true 0 4) (_x13 : p false 2 4) (_x14 : ¬ p false 2 5) (_x16 : p false 3 4) (_x36 : p true 2 6) (_x40 : p true 4 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c12544 h _x38 _x14 _x15 _x25 _x2 _x1 t)
  have h2 : ¬ p false 2 3 := fun t => c18180 h _x15 t _x8 _x38 _x1 _x2 _x25 _x13 _x14
  have h3 : ¬ p false 0 6 := fun t => c190 h t _x2 h0 _x8 _x16 h1
  have h4 : p true 2 3 := Classical.byContradiction (fun t => c12 h h2 t)
  have h5 : p true 0 6 := Classical.byContradiction (fun t => c6 h h3 t)
  exact c725 h h5 _x25 _x40 _x38 h4 _x36
theorem c18184 (_x38 : p true 3 5) (_x9 : p false 1 4) (_x8 : p false 1 3) (_x1 : p false 0 1) (_x2 : p false 0 2) (_x25 : p true 0 4) (_x13 : p false 2 4) (_x14 : ¬ p false 2 5) (_x16 : p false 3 4) (_x36 : p true 2 6) (_x19 : ¬ p false 4 5) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c18183 h t _x38 _x8 _x1 _x2 _x25 _x13 _x14 _x16 _x36 h1)
  have h3 : ¬ p false 4 6 := fun t => c160 h _x2 _x1 _x8 _x16 t h2
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c20 h h3 t)
  have h5 : ¬ p false 0 3 := fun t => c18058 h _x1 _x13 h3 _x9 _x16 t _x14 _x2 h2 _x19
  have h6 : ¬ p true 0 3 := fun t => c693 h _x25 t _x38 h0 _x36 h4
  exact c3 h h5 h6
theorem c18185 (_x15 : p false 2 6) (_x10 : ¬ p false 1 5) (_x9 : p false 1 4) (_x5 : ¬ p false 0 5) (_x1 : p false 0 1) (_x2 : p false 0 2) (_x11 : ¬ p false 1 6) (_x13 : p false 2 4) (_x14 : ¬ p false 2 5) (_x16 : p false 3 4) (_x19 : ¬ p false 4 5) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h1 : ¬ p true 1 3 := fun t => c10284 h h0 t
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h1)
  have h3 : ¬ p false 4 6 := fun t => c160 h _x2 _x1 h2 _x16 t _x15
  have h4 : ¬ p false 0 6 := fun t => c158 h t _x1 h2 _x16 _x13 _x15
  have h5 : ¬ p false 3 6 := fun t => c172 h _x2 _x1 _x9 _x16 t _x15
  exact c1879 h _x5 _x10 _x14 _x19 h4 _x11 h5 h3
theorem c18186 (_x11 : ¬ p false 1 6) (_x14 : ¬ p false 2 5) (_x16 : p false 3 4) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c18178 h t _x14 _x16 _x19 _x31)
  have h2 : ¬ p true 2 4 := fun t => c18152 h t _x14 _x16 _x19 _x31
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h2)
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h6 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h7 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h8 : ¬ p true 0 2 := fun t => c461 h h1 t h5 h7 _x31 h6
  have h9 : ¬ p true 0 1 := fun t => c421 h h1 t h7 h5 h4 h6
  have h10 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h8)
  have h11 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h9)
  have h12 : ¬ p false 0 5 := fun t => c18182 h t _x11 _x14 _x16 _x19 _x31
  have h13 : p true 0 5 := Classical.byContradiction (fun t => c5 h h12 t)
  have h14 : ¬ p true 1 3 := fun t => c10284 h h13 t
  have h15 : ¬ p true 1 4 := fun t => c473 h h13 h1 t h7 h5 h4
  have h16 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h14)
  have h17 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h15)
  have h18 : ¬ p true 3 5 := fun t => c18184 h t h17 h16 h11 h10 h1 h3 _x14 _x16 h5 _x19
  have h19 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h18)
  have h20 : ¬ p false 1 5 := fun t => c64 h h10 h11 t h19 _x16 h3
  have h21 : ¬ p false 2 6 := fun t => c18185 h t h20 h17 h12 h11 h10 _x11 h3 _x14 _x16 _x19
  have h22 : p false 4 6 := Classical.byContradiction (fun t => c4676 h h21 h17 t _x11 h0 h20 _x14 _x19 _x16 h12 h10)
  have h23 : ¬ p false 0 6 := fun t => c190 h t h10 h0 h16 _x16 h22
  have h24 : ¬ p false 3 6 := fun t => c164 h h10 h11 h16 t h22 h3
  exact c1881 h h12 h20 _x14 _x19 h23 _x11 h21 h24
theorem c18187 (_x2 : p false 0 2) (_x1 : p false 0 1) (_x11 : p false 1 6) (_x25 : p true 0 4) (_x13 : p false 2 4) (_x14 : ¬ p false 2 5) (_x16 : p false 3 4) (_x36 : p true 2 6) (_x40 : p true 4 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : ¬ p false 3 6 := fun t => c184 h _x2 _x1 _x11 t _x16 _x13
  have h3 : p true 3 6 := Classical.byContradiction (fun t => c18 h h2 t)
  have h4 : ¬ p true 0 3 := fun t => c701 h _x25 t h3 _x36 h1 _x40
  have h5 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h4)
  have h6 : ¬ p false 4 6 := fun t => c200 h h5 _x2 h0 _x11 t _x16
  have h7 : ¬ p false 2 6 := fun t => c180 h h5 _x1 _x11 t _x13 _x16
  exact c5002 h h2 h6 _x14 h7 h5 _x2 _x1
theorem c18188 (_x39 : p true 3 6) (_x41 : p true 4 6) (_x23 : p true 0 2) (_x14 : ¬ p false 2 5) (_x16 : p false 3 4) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c18178 h t _x14 _x16 _x19 _x31)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h4 : ¬ p true 0 1 := fun t => c409 h h1 t _x31 h3 h2 _x41
  have h5 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h6 : ¬ p true 1 6 := fun t => c461 h h1 _x23 h2 t _x31 h5
  have h7 : p false 1 6 := Classical.byContradiction (fun t => c18186 h t _x14 _x16 _x19 _x31)
  have h8 : ¬ p true 2 4 := fun t => c18152 h t _x14 _x16 _x19 _x31
  have h9 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h8)
  have h10 : ¬ p true 0 3 := fun t => c701 h h1 t _x39 h2 h3 h5
  have h11 : ¬ p true 3 5 := fun t => c649 h h1 _x23 h3 t _x39 _x41
  have h12 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h10)
  have h13 : ¬ p false 0 6 := fun t => c244 h t h12 _x16 h9 h0 h7
  have h14 : p true 0 6 := Classical.byContradiction (fun t => c6 h h13 t)
  have h15 : ¬ p true 1 2 := fun t => c483 h h14 h1 h5 _x31 t h2
  have h16 : ¬ p true 1 4 := fun t => c471 h h14 h1 t _x31 h3 h2
  exact c18091 h h10 h11 h16 h15 h4 h14 h6 _x23 h1 h3 _x16 h2 h5
theorem c18189 (_x41 : p true 4 6) (_x1 : p false 0 1) (_x14 : ¬ p false 2 5) (_x16 : p false 3 4) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h3 : p true 0 4 := Classical.byContradiction (fun t => c18178 h t _x14 _x16 _x19 _x31)
  have h4 : ¬ p true 2 4 := fun t => c18152 h t _x14 _x16 _x19 _x31
  have h5 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h4)
  have h6 : p false 1 6 := Classical.byContradiction (fun t => c18186 h t _x14 _x16 _x19 _x31)
  have h7 : ¬ p false 0 2 := fun t => c18187 h t _x1 h6 h3 h5 _x14 _x16 h2 h1
  have h8 : p true 0 2 := Classical.byContradiction (fun t => c2 h h7 t)
  have h9 : ¬ p true 1 6 := fun t => c461 h h3 h8 h2 t _x31 h1
  have h10 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h11 : ¬ p true 0 1 := fun t => c409 h h3 t _x31 h10 h2 _x41
  have h12 : ¬ p true 3 6 := fun t => c18188 h t _x41 h8 _x14 _x16 _x19 _x31
  have h13 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h12)
  have h14 : ¬ p false 0 6 := fun t => c146 h t _x1 h0 h5 _x16 h13
  have h15 : p true 0 6 := Classical.byContradiction (fun t => c6 h h14 t)
  have h16 : ¬ p true 1 2 := fun t => c483 h h15 h3 h1 _x31 t h2
  have h17 : ¬ p true 1 4 := fun t => c471 h h15 h3 t _x31 h10 h2
  have h18 : ¬ p true 2 3 := fun t => c18149 h t h9 h17 h16 h15 h11 h8 h12 _x41 h10 _x16 h2 h1
  have h19 : p true 3 5 := Classical.byContradiction (fun t => c18150 h t h18 h9 h17 h16 h15 h11 h8 h12 h10 _x16 h2 h1)
  have h20 : ¬ p true 3 4 := fun t => c719 h h15 h3 t h19 h10 h2
  have h21 : ¬ p true 0 3 := fun t => c693 h h3 t h19 h10 h2 _x41
  exact c1255 h h11 h16 h17 h9 h21 h18 h20 h12
theorem c18190 (_x12 : p false 2 3) (_x9 : p false 1 4) (_x18 : p false 3 6) (_x20 : p false 4 6) (_x2 : ¬ p false 0 2) (_x1 : p false 0 1) (_x11 : p false 1 6) (_x13 : p false 2 4) (_x14 : ¬ p false 2 5) (_x16 : p false 3 4) (_x19 : ¬ p false 4 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 0 3 := fun t => c148 h t _x1 h0 _x13 _x20 _x18
  have h2 : ¬ p false 0 6 := fun t => c146 h t _x1 h0 _x13 _x16 _x18
  have h3 : ¬ p false 0 4 := fun t => c182 h t _x1 _x11 _x18 _x12 _x13
  have h4 : ¬ p false 1 5 := fun t => c5470 h _x18 t _x13 _x9 _x20 _x1 h0 _x12
  have h5 : p false 5 6 := Classical.byContradiction (fun t => c5479 h _x14 t _x11 h4 h2 h1 _x2 h3 _x20 h0 _x12)
  have h6 : p false 3 5 := Classical.byContradiction (fun t => c1066 h _x2 h1 h3 h2 h4 _x14 t _x19)
  exact c754 h _x11 h0 _x13 _x16 h6 h5
theorem c18191 (_x18 : p false 3 6) (_x1 : p false 0 1) (_x14 : ¬ p false 2 5) (_x16 : p false 3 4) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 4 6 := fun t => c18189 h t _x1 _x14 _x16 _x19 _x31
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h1)
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h5 : ¬ p true 2 4 := fun t => c18152 h t _x14 _x16 _x19 _x31
  have h6 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h5)
  have h7 : p true 0 4 := Classical.byContradiction (fun t => c18178 h t _x14 _x16 _x19 _x31)
  have h8 : p false 1 6 := Classical.byContradiction (fun t => c18186 h t _x14 _x16 _x19 _x31)
  have h9 : ¬ p false 0 2 := fun t => c18187 h t _x1 h8 h7 h6 _x14 _x16 h4 h3
  have h10 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h11 : ¬ p false 0 6 := fun t => c146 h t _x1 h0 h6 _x16 _x18
  have h12 : ¬ p false 0 3 := fun t => c148 h t _x1 h0 h6 h2 _x18
  have h13 : p true 0 6 := Classical.byContradiction (fun t => c6 h h11 t)
  have h14 : p true 0 3 := Classical.byContradiction (fun t => c3 h h12 t)
  have h15 : ¬ p true 1 4 := fun t => c471 h h13 h7 t _x31 h10 h4
  have h16 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h15)
  have h17 : ¬ p false 2 3 := fun t => c18190 h t h16 _x18 h2 h9 _x1 h8 h6 _x14 _x16 _x19
  have h18 : p true 2 3 := Classical.byContradiction (fun t => c12 h h17 t)
  have h19 : ¬ p true 3 5 := fun t => c725 h h13 h7 h3 t h18 h4
  have h20 : ¬ p true 5 6 := fun t => c681 h h7 h14 h18 h4 t h3
  have h21 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h19)
  have h22 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h20)
  exact c754 h h8 h0 h6 _x16 h21 h22
theorem c18192 (_x1 : p false 0 1) (_x14 : ¬ p false 2 5) (_x16 : p false 3 4) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 1 6 := Classical.byContradiction (fun t => c18186 h t _x14 _x16 _x19 _x31)
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c18178 h t _x14 _x16 _x19 _x31)
  have h3 : ¬ p true 2 4 := fun t => c18152 h t _x14 _x16 _x19 _x31
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h3)
  have h5 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h6 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h7 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h8 : ¬ p true 4 6 := fun t => c18189 h t _x1 _x14 _x16 _x19 _x31
  have h9 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h8)
  have h10 : ¬ p false 3 6 := fun t => c18191 h t _x1 _x14 _x16 _x19 _x31
  have h11 : p true 3 6 := Classical.byContradiction (fun t => c18 h h10 t)
  have h12 : ¬ p true 0 3 := fun t => c701 h h2 t h11 h6 h5 h7
  have h13 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h12)
  have h14 : ¬ p false 0 6 := fun t => c244 h t h13 _x16 h4 h0 h1
  have h15 : ¬ p false 2 3 := fun t => c186 h h13 _x1 h1 h9 h4 t
  have h16 : p true 0 6 := Classical.byContradiction (fun t => c6 h h14 t)
  have h17 : p true 2 3 := Classical.byContradiction (fun t => c12 h h15 t)
  exact c723 h h16 h2 h7 h5 h17 h11
theorem c18193 (_x39 : p true 3 6) (_x14 : ¬ p false 2 5) (_x16 : p false 3 4) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c18178 h t _x14 _x16 _x19 _x31)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h4 : ¬ p false 0 1 := fun t => c18192 h t _x14 _x16 _x19 _x31
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h h4 t)
  have h6 : ¬ p true 4 6 := fun t => c409 h h1 h5 _x31 h3 h2 t
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h6)
  have h8 : p false 1 6 := Classical.byContradiction (fun t => c18186 h t _x14 _x16 _x19 _x31)
  have h9 : ¬ p true 2 4 := fun t => c18152 h t _x14 _x16 _x19 _x31
  have h10 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h9)
  have h11 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h12 : ¬ p true 0 3 := fun t => c701 h h1 t _x39 h2 h3 h11
  have h13 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h12)
  have h14 : ¬ p false 0 2 := fun t => c200 h h13 t h0 h8 h7 _x16
  have h15 : ¬ p false 0 6 := fun t => c244 h t h13 _x16 h10 h0 h8
  have h16 : p true 0 2 := Classical.byContradiction (fun t => c2 h h14 t)
  have h17 : p true 0 6 := Classical.byContradiction (fun t => c6 h h15 t)
  have h18 : ¬ p true 1 3 := fun t => c331 h h17 h16 h3 _x31 t _x39
  have h19 : ¬ p true 3 5 := fun t => c293 h h16 h5 _x31 t _x39 h2
  have h20 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h18)
  have h21 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h19)
  have h22 : p false 2 6 := Classical.byContradiction (fun t => c17367 h _x19 t h15 h20 h4)
  have h23 : ¬ p false 1 5 := fun t => c856 h h8 t h21 _x16 h10 h22
  exact c17198 h h23 h21 _x14 _x19 h14 h7 h2 h15 h20 h4
theorem c18194 (_x17 : p false 3 5) (_x3 : p false 0 3) (_x6 : ¬ p false 0 6) (_x18 : p false 3 6) (_x20 : p false 4 6) (_x1 : ¬ p false 0 1) (_x11 : p false 1 6) (_x13 : p false 2 4) (_x14 : ¬ p false 2 5) (_x16 : p false 3 4) (_x19 : ¬ p false 4 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 0 4 := fun t => c246 h t _x3 _x18 _x11 h0 _x13
  have h2 : ¬ p false 0 2 := fun t => c200 h _x3 t h0 _x11 _x20 _x16
  have h3 : ¬ p false 5 6 := fun t => c754 h _x11 h0 _x13 _x16 _x17 t
  have h4 : ¬ p false 1 5 := fun t => c762 h t h0 _x13 _x20 _x18 _x17
  exact c1074 h _x1 h2 h1 _x6 h4 _x14 _x19 h3
theorem c18195 (_x3 : p false 0 3) (_x6 : ¬ p false 0 6) (_x18 : p false 3 6) (_x20 : p false 4 6) (_x1 : ¬ p false 0 1) (_x11 : p false 1 6) (_x13 : p false 2 4) (_x14 : ¬ p false 2 5) (_x16 : p false 3 4) (_x19 : ¬ p false 4 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 0 2 := fun t => c200 h _x3 t h0 _x11 _x20 _x16
  have h2 : ¬ p false 0 4 := fun t => c246 h t _x3 _x18 _x11 h0 _x13
  have h3 : ¬ p false 3 5 := fun t => c18194 h t _x3 _x6 _x18 _x20 _x1 _x11 _x13 _x14 _x16 _x19
  have h4 : p false 5 6 := Classical.byContradiction (fun t => c1072 h _x1 h1 h2 _x6 _x14 h3 _x19 t)
  have h5 : p false 1 5 := Classical.byContradiction (fun t => c1076 h _x1 h1 h2 _x6 t _x14 h3 _x19)
  exact c756 h h5 h0 _x13 _x16 _x18 h4
theorem c18196 (_x6 : ¬ p false 0 6) (_x14 : ¬ p false 2 5) (_x16 : p false 3 4) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p true 3 6 := fun t => c18193 h t _x14 _x16 _x19 _x31
  have h1 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h0)
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c18178 h t _x14 _x16 _x19 _x31)
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h5 : ¬ p false 0 1 := fun t => c18192 h t _x14 _x16 _x19 _x31
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h h5 t)
  have h7 : ¬ p true 4 6 := fun t => c409 h h2 h6 _x31 h4 h3 t
  have h8 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h7)
  have h9 : p false 1 6 := Classical.byContradiction (fun t => c18186 h t _x14 _x16 _x19 _x31)
  have h10 : ¬ p true 2 4 := fun t => c18152 h t _x14 _x16 _x19 _x31
  have h11 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h10)
  have h12 : ¬ p false 0 3 := fun t => c18195 h t _x6 h1 h8 h5 h9 h11 _x14 _x16 _x19
  have h13 : ¬ p true 1 3 := fun t => c18112 h t h12 h4 h3 _x31
  have h14 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h13)
  have h15 : ¬ p false 0 4 := fun t => c17144 h t h14 h5
  have h16 : p false 2 6 := Classical.byContradiction (fun t => c17367 h _x19 t _x6 h14 h5)
  exact c17970 h h11 h5 _x6 h15 _x16 h8 h12 _x14 h14 h16 _x19
theorem c18197 (_x17 : ¬ p false 3 5) (_x15 : p false 2 6) (_x2 : ¬ p false 0 2) (_x8 : p false 1 3) (_x3 : ¬ p false 0 3) (_x6 : p false 0 6) (_x1 : ¬ p false 0 1) (_x13 : p false 2 4) (_x14 : ¬ p false 2 5) (_x16 : p false 3 4) (_x19 : ¬ p false 4 5) : False := by
  have h0 : ¬ p false 0 4 := fun t => c17144 h t _x8 _x1
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c1082 h _x1 _x2 _x3 h0 _x14 _x17 _x19 t)
  exact c17662 h _x13 _x2 _x16 _x14 _x6 _x3 h1 _x17 _x8 _x15 _x19
theorem c18198 (_x17 : p false 3 5) (_x2 : ¬ p false 0 2) (_x4 : ¬ p false 0 4) (_x3 : ¬ p false 0 3) (_x18 : p false 3 6) (_x20 : p false 4 6) (_x1 : ¬ p false 0 1) (_x11 : p false 1 6) (_x13 : p false 2 4) (_x14 : ¬ p false 2 5) (_x16 : p false 3 4) (_x19 : ¬ p false 4 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 5 6 := fun t => c754 h _x11 h0 _x13 _x16 _x17 t
  have h2 : ¬ p false 1 5 := fun t => c762 h t h0 _x13 _x20 _x18 _x17
  exact c1084 h _x1 _x2 _x3 _x4 h2 _x14 _x19 h1
theorem c18199 (_x2 : ¬ p false 0 2) (_x4 : ¬ p false 0 4) (_x19 : ¬ p false 4 5) (_x3 : ¬ p false 0 3) (_x18 : p false 3 6) (_x20 : p false 4 6) (_x1 : ¬ p false 0 1) (_x11 : p false 1 6) (_x13 : p false 2 4) (_x14 : ¬ p false 2 5) (_x16 : p false 3 4) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 3 5 := fun t => c18198 h t _x2 _x4 _x3 _x18 _x20 _x1 _x11 _x13 _x14 _x16 _x19
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c1086 h _x1 _x2 _x3 _x4 t _x14 h1 _x19)
  have h3 : p false 5 6 := Classical.byContradiction (fun t => c1082 h _x1 _x2 _x3 _x4 _x14 h1 _x19 t)
  exact c756 h h2 h0 _x13 _x16 _x18 h3
theorem c18200 (_x14 : ¬ p false 2 5) (_x16 : p false 3 4) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : ¬ p true 2 4 := fun t => c18152 h t _x14 _x16 _x19 _x31
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h3)
  have h5 : p true 0 4 := Classical.byContradiction (fun t => c18178 h t _x14 _x16 _x19 _x31)
  have h6 : p false 1 6 := Classical.byContradiction (fun t => c18186 h t _x14 _x16 _x19 _x31)
  have h7 : ¬ p false 0 1 := fun t => c18192 h t _x14 _x16 _x19 _x31
  have h8 : p true 0 1 := Classical.byContradiction (fun t => c1 h h7 t)
  have h9 : ¬ p true 4 6 := fun t => c409 h h5 h8 _x31 h2 h1 t
  have h10 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h9)
  have h11 : ¬ p true 3 6 := fun t => c18193 h t _x14 _x16 _x19 _x31
  have h12 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h11)
  have h13 : p false 0 6 := Classical.byContradiction (fun t => c18196 h t _x14 _x16 _x19 _x31)
  have h14 : ¬ p false 0 3 := fun t => c244 h h13 t _x16 h4 h0 h6
  have h15 : ¬ p true 1 3 := fun t => c18112 h t h14 h2 h1 _x31
  have h16 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h15)
  have h17 : ¬ p false 0 4 := fun t => c17144 h t h16 h7
  have h18 : ¬ p false 0 2 := fun t => c18084 h h13 h6 t h16 h5 _x14 _x16 _x19 _x31
  exact c18199 h h18 h17 _x19 h14 h12 h10 h7 h6 h4 _x14 _x16
theorem c18201 (_x2 : ¬ p false 0 2) (_x4 : ¬ p false 0 4) (_x3 : ¬ p false 0 3) (_x11 : p false 1 6) (_x1 : ¬ p false 0 1) (_x13 : p false 2 4) (_x16 : p false 3 4) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c18200 h t _x16 _x19 _x31)
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h5 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h6 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h7 : ¬ p true 1 6 := fun t => c461 h h1 h6 h4 t _x31 h5
  have h8 : ¬ p true 4 6 := fun t => c413 h h6 h2 _x31 h5 t h4
  have h9 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h8)
  have h10 : ¬ p false 3 5 := fun t => c766 h _x11 h0 h3 t _x16 h9
  have h11 : p true 3 5 := Classical.byContradiction (fun t => c17 h h10 t)
  have h12 : ¬ p true 3 6 := fun t => c661 h h1 h6 h4 t h11 h5
  have h13 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h12)
  have h14 : ¬ p false 1 5 := fun t => c852 h _x11 t h3 _x13 _x16 h13
  have h15 : p false 5 6 := Classical.byContradiction (fun t => c1083 h _x1 _x2 _x3 _x4 h14 h10 _x19 t)
  have h16 : ¬ p false 1 3 := fun t => c776 h t h0 h3 h15 h9 _x16
  have h17 : ¬ p false 1 4 := fun t => c774 h t h0 h3 h15 h13 _x16
  have h18 : p true 1 3 := Classical.byContradiction (fun t => c8 h h16 t)
  have h19 : ¬ p true 1 2 := fun t => c7932 h t h18 h17 h10
  have h20 : ¬ p true 2 5 := fun t => c18112 h h18 _x3 t h4 _x31
  have h21 : ¬ p true 2 3 := fun t => c85 h h1 h6 t h18 _x31 h5
  have h22 : ¬ p true 2 4 := fun t => c45 h h6 h2 h18 h11 h5 t
  have h23 : ¬ p true 5 6 := fun t => c281 h h6 h2 h18 h11 t h4
  exact c1587 h h19 h21 h22 h20 h7 h12 h8 h23
theorem c18202 (_x29 : p true 1 3) (_x18 : p false 3 6) (_x17 : ¬ p false 3 5) (_x13 : p false 2 4) (_x14 : p false 2 5) (_x16 : p false 3 4) : False := by
  have h0 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h0)
  exact c732 h h1 h2 _x14 _x13 _x16 _x18
theorem c18203 (_x18 : p false 3 6) (_x20 : p false 4 6) (_x3 : ¬ p false 0 3) (_x11 : p false 1 6) (_x1 : ¬ p false 0 1) (_x13 : p false 2 4) (_x14 : p false 2 5) (_x16 : p false 3 4) (_x19 : ¬ p false 4 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 3 5 := fun t => c766 h _x11 h0 _x14 t _x16 _x20
  have h2 : ¬ p false 1 5 := fun t => c852 h _x11 t _x14 _x13 _x16 _x18
  have h3 : ¬ p true 1 3 := fun t => c18202 h t _x18 h1 _x13 _x14 _x16
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h3)
  have h5 : ¬ p false 5 6 := fun t => c802 h _x11 h4 _x16 _x13 _x14 t
  exact c17657 h _x3 h2 _x20 _x1 h5 _x16 h1 h4 _x19
theorem c18204 (_x8 : p false 1 3) (_x20 : p false 4 6) (_x2 : p false 0 2) (_x11 : p false 1 6) (_x1 : ¬ p false 0 1) (_x13 : p false 2 4) (_x14 : p false 2 5) (_x16 : p false 3 4) (_x19 : ¬ p false 4 5) : False := by
  have h0 : ¬ p false 0 6 := fun t => c214 h t _x2 _x13 _x16 _x8 _x11
  have h1 : ¬ p false 2 6 := fun t => c17895 h _x20 _x11 _x16 _x1 _x14 _x2 _x8 t _x19
  exact c17197 h _x2 _x20 h1 h0 _x8 _x1
theorem c18205 (_x20 : p false 4 6) (_x2 : p false 0 2) (_x3 : ¬ p false 0 3) (_x11 : p false 1 6) (_x1 : ¬ p false 0 1) (_x13 : p false 2 4) (_x16 : p false 3 4) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c18200 h t _x16 _x19 _x31)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h3 : ¬ p false 3 6 := fun t => c18203 h t _x20 _x3 _x11 _x1 _x13 h1 _x16 _x19
  have h4 : p true 3 6 := Classical.byContradiction (fun t => c18 h h3 t)
  have h5 : ¬ p false 1 3 := fun t => c18204 h t _x20 _x2 _x11 _x1 _x13 h1 _x16 _x19
  have h6 : p true 1 3 := Classical.byContradiction (fun t => c8 h h5 t)
  have h7 : p true 0 6 := Classical.byContradiction (fun t => c11192 h _x13 t h6)
  exact c603 h h7 h0 h2 _x31 h6 h4
theorem c18206 (_x29 : p true 1 3) (_x41 : p true 4 6) (_x24 : p true 0 3) (_x13 : p false 2 4) (_x40 : p true 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c11192 h _x13 t _x29)
  exact c555 h h0 _x24 _x29 _x31 _x40 _x41
theorem c18207 (_x4 : ¬ p false 0 4) (_x3 : ¬ p false 0 3) (_x11 : p false 1 6) (_x1 : ¬ p false 0 1) (_x13 : p false 2 4) (_x16 : p false 3 4) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c18200 h t _x16 _x19 _x31)
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h5 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h6 : p false 0 2 := Classical.byContradiction (fun t => c18201 h t _x4 _x3 _x11 _x1 _x13 _x16 _x19 _x31)
  have h7 : ¬ p false 4 6 := fun t => c18205 h t h6 _x3 _x11 _x1 _x13 _x16 _x19 _x31
  have h8 : p true 4 6 := Classical.byContradiction (fun t => c20 h h7 t)
  have h9 : ¬ p true 2 5 := fun t => c409 h h1 h2 _x31 t h4 h8
  have h10 : ¬ p true 3 6 := fun t => c533 h h0 h2 _x31 h5 h8 t
  have h11 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h10)
  have h12 : ¬ p false 1 5 := fun t => c852 h _x11 t h3 _x13 _x16 h11
  have h13 : ¬ p true 1 3 := fun t => c18206 h t h8 h0 _x13 h5 _x31
  have h14 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h13)
  have h15 : ¬ p false 0 6 := fun t => c214 h t h6 _x13 _x16 h14 _x11
  have h16 : ¬ p false 5 6 := fun t => c802 h _x11 h14 _x16 _x13 h3 t
  have h17 : p true 5 6 := Classical.byContradiction (fun t => c21 h h16 t)
  have h18 : p false 3 5 := Classical.byContradiction (fun t => c1068 h _x1 _x3 _x4 h15 h12 t _x19 h16)
  exact c17311 h _x31 _x13 h0 _x11 h17 h18 h9 h5 h3 h8 h4 _x1
theorem c18208 (_x3 : ¬ p false 0 3) (_x11 : p false 1 6) (_x1 : ¬ p false 0 1) (_x13 : p false 2 4) (_x16 : p false 3 4) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c18200 h t _x16 _x19 _x31)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h3 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h4 : p false 0 4 := Classical.byContradiction (fun t => c18207 h t _x3 _x11 _x1 _x13 _x16 _x19 _x31)
  have h5 : ¬ p false 1 3 := fun t => c17144 h h4 t _x1
  have h6 : p true 1 3 := Classical.byContradiction (fun t => c8 h h5 t)
  have h7 : ¬ p true 0 5 := fun t => c10284 h t h6
  have h8 : ¬ p true 4 6 := fun t => c18206 h h6 t h3 _x13 h2 _x31
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h7)
  have h10 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h8)
  exact c486 h h9 h4 h10 _x11 h0 h1
theorem c18209 (_x20 : p false 4 6) (_x11 : p false 1 6) (_x1 : ¬ p false 0 1) (_x13 : p false 2 4) (_x16 : p false 3 4) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 0 3 := Classical.byContradiction (fun t => c18208 h t _x11 _x1 _x13 _x16 _x19 _x31)
  have h2 : ¬ p false 0 6 := fun t => c244 h t h1 _x16 _x13 h0 _x11
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c6 h h2 t)
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h5 : p false 2 5 := Classical.byContradiction (fun t => c18200 h t _x16 _x19 _x31)
  have h6 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h7 : ¬ p false 3 5 := fun t => c766 h _x11 h0 h5 t _x16 _x20
  have h8 : ¬ p false 0 2 := fun t => c200 h h1 t h0 _x11 _x20 _x16
  have h9 : p true 3 5 := Classical.byContradiction (fun t => c17 h h7 t)
  have h10 : ¬ p true 1 3 := fun t => c6727 h h7 h2 t
  have h11 : ¬ p true 2 3 := fun t => c291 h h3 h4 _x31 h9 t h6
  have h12 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h10)
  have h13 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h11)
  have h14 : ¬ p false 0 4 := fun t => c17144 h t h12 _x1
  have h15 : ¬ p false 5 6 := fun t => c802 h _x11 h12 _x16 _x13 h5 t
  have h16 : ¬ p false 1 5 := fun t => c850 h _x11 t h5 h13 _x16 _x20
  exact c1073 h _x1 h8 h14 h2 h16 h7 _x19 h15
theorem c18210 (_x8 : p false 1 3) (_x41 : p true 4 6) (_x6 : ¬ p false 0 6) (_x3 : p false 0 3) (_x11 : p false 1 6) (_x1 : ¬ p false 0 1) (_x13 : p false 2 4) (_x14 : p false 2 5) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h3 : ¬ p true 0 2 := fun t => c413 h t h0 _x31 h2 _x41 h1
  have h4 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h3)
  have h5 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h6 : ¬ p true 2 5 := fun t => c409 h h5 h0 _x31 t h1 _x41
  have h7 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h8 : p false 2 6 := Classical.byContradiction (fun t => c17367 h _x19 t _x6 _x8 _x1)
  have h9 : p true 1 3 := Classical.byContradiction (fun t => c17370 h _x11 t _x1 _x31 _x13 h6 _x3 h2 h4 _x14 _x41 h1 h7 _x8)
  exact c17414 h _x3 h7 _x11 h3 h9 h8 h2 _x31
theorem c18211 (_x11 : p false 1 6) (_x1 : ¬ p false 0 1) (_x13 : p false 2 4) (_x16 : p false 3 4) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c18200 h t _x16 _x19 _x31)
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h4 : p false 0 3 := Classical.byContradiction (fun t => c18208 h t _x11 _x1 _x13 _x16 _x19 _x31)
  have h5 : ¬ p false 0 6 := fun t => c244 h t h4 _x16 _x13 h0 _x11
  have h6 : p true 0 6 := Classical.byContradiction (fun t => c6 h h5 t)
  have h7 : ¬ p false 4 6 := fun t => c18209 h t _x11 _x1 _x13 _x16 _x19 _x31
  have h8 : p true 4 6 := Classical.byContradiction (fun t => c20 h h7 t)
  have h9 : ¬ p false 1 3 := fun t => c18210 h t h8 h5 h4 _x11 _x1 _x13 h2 _x19 _x31
  have h10 : p true 1 3 := Classical.byContradiction (fun t => c8 h h9 t)
  have h11 : ¬ p true 0 5 := fun t => c10284 h t h10
  have h12 : ¬ p true 3 6 := fun t => c603 h h6 h1 h3 _x31 h10 t
  have h13 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h11)
  have h14 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h12)
  exact c366 h h13 h4 h14 _x11 h0 h2
theorem c18212 (_x29 : p true 1 3) (_x41 : p true 4 6) (_x1 : ¬ p false 0 1) (_x13 : p false 2 4) (_x16 : p false 3 4) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h3 : ¬ p false 1 6 := fun t => c18211 h t _x1 _x13 _x16 _x19 _x31
  have h4 : p true 1 6 := Classical.byContradiction (fun t => c11 h h3 t)
  have h5 : ¬ p true 0 2 := fun t => c461 h h2 t h1 h4 _x31 h0
  have h6 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h5)
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h8 : ¬ p true 2 5 := fun t => c421 h h2 h7 h4 h1 t h0
  have h9 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h10 : p true 0 6 := Classical.byContradiction (fun t => c11192 h _x13 t _x29)
  have h11 : ¬ p true 0 3 := fun t => c18206 h _x29 _x41 t _x13 h0 _x31
  have h12 : ¬ p true 3 6 := fun t => c603 h h10 h2 h0 _x31 _x29 t
  have h13 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h9)
  have h14 : ¬ p true 2 4 := fun t => c411 h h10 h7 _x31 h0 t h1
  have h15 : ¬ p true 1 2 := fun t => c483 h h10 h2 h0 _x31 t h1
  have h16 : p true 3 4 := Classical.byContradiction (fun t => c17330 h _x31 h12 h11 t h15 h8 h0 _x41 h1 h10 h7)
  have h17 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h12)
  have h18 : ¬ p false 5 6 := fun t => c636 h h13 h6 _x13 _x16 h17 t
  have h19 : ¬ p true 5 6 := fun t => c13332 h h1 h4 h14 t h16 _x31 _x29 h0
  exact c21 h h18 h19
theorem c18214 (_x3 : ¬ p false 0 3) (_x10 : ¬ p false 1 5) (_x6 : ¬ p false 0 6) (_x21 : ¬ p false 5 6) (_x28 : ¬ p true 1 2) (_x34 : ¬ p true 2 4) (_x29 : ¬ p true 1 3) (_x41 : p true 4 6) (_x32 : p true 1 6) (_x1 : ¬ p false 0 1) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : ¬ p false 0 4 := fun t => c17144 h t h0 _x1
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h5 : ¬ p true 0 2 := fun t => c461 h h4 t h3 _x32 _x31 h2
  have h6 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h5)
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h8 : ¬ p true 2 5 := fun t => c421 h h4 h7 _x32 h3 t h2
  have h9 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h10 : p false 3 5 := Classical.byContradiction (fun t => c1068 h _x1 _x3 h1 _x6 _x10 t _x19 _x21)
  have h11 : ¬ p true 3 4 := fun t => c18062 h t h10 h7 h9 _x32 h6 h0 h2 _x31
  have h12 : ¬ p true 3 5 := fun t => c573 h h4 h9 t _x31 _x32 _x41
  exact c17297 h _x31 _x34 h11 _x29 h12 h9 _x28 h8 h2 _x41 h3 h7
theorem c18215 (_x27 : p true 0 6) (_x41 : p true 4 6) (_x1 : ¬ p false 0 1) (_x13 : p false 2 4) (_x16 : p false 3 4) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p true 1 3 := fun t => c18212 h t _x41 _x1 _x13 _x16 _x19 _x31
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h0)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h5 : ¬ p false 1 6 := fun t => c18211 h t _x1 _x13 _x16 _x19 _x31
  have h6 : p true 1 6 := Classical.byContradiction (fun t => c11 h h5 t)
  have h7 : ¬ p true 0 2 := fun t => c461 h h4 t h3 h6 _x31 h2
  have h8 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h7)
  have h9 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h10 : ¬ p true 2 5 := fun t => c421 h h4 h9 h6 h3 t h2
  have h11 : p false 2 5 := Classical.byContradiction (fun t => c18200 h t _x16 _x19 _x31)
  have h12 : ¬ p true 2 4 := fun t => c411 h _x27 h9 _x31 h2 t h3
  have h13 : ¬ p true 1 2 := fun t => c483 h _x27 h4 h2 _x31 t h3
  have h14 : ¬ p false 5 6 := fun t => c17317 h _x31 h6 _x13 t h10 h8 h2 h11 _x41 h3 _x27 h1 _x1
  have h15 : ¬ p true 3 6 := fun t => c17164 h t h10 h7 h6 h12 h13 h2 _x31 _x27 _x1
  have h16 : ¬ p true 1 4 := fun t => c17368 h h6 h0 h13 h7 h12 _x31 h10 t h2 _x27 _x1
  have h17 : p true 5 6 := Classical.byContradiction (fun t => c21 h h14 t)
  have h18 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h15)
  have h19 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h16)
  have h20 : ¬ p false 0 6 := fun t => c210 h t h8 _x13 h19 h1 h18
  have h21 : p false 2 6 := Classical.byContradiction (fun t => c17367 h _x19 t h20 h1 _x1)
  have h22 : ¬ p false 1 5 := fun t => c840 h t h19 _x16 h18 h21 h11
  have h23 : p false 0 3 := Classical.byContradiction (fun t => c18214 h t h22 h20 h14 h13 h12 h0 _x41 h6 _x1 _x19 _x31)
  have h24 : ¬ p true 3 5 := fun t => c17334 h h23 _x13 h17 h0 t h10 h8 h2 h11 _x41 h3 _x27 h1 _x1
  have h25 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h24)
  have h26 : p true 0 3 := Classical.byContradiction (fun t => c1459 h h7 h13 h12 h10 t h0 h24 h15)
  have h27 : p true 3 4 := Classical.byContradiction (fun t => c1457 h h7 h13 h12 h10 h0 t h24 h15)
  exact c18062 h h27 h25 h9 h26 h6 h8 h1 h2 _x31
theorem c18217 (_x24 : ¬ p true 0 3) (_x28 : ¬ p true 1 2) (_x34 : ¬ p true 2 4) (_x30 : p true 1 4) (_x26 : p true 0 5) (_x29 : ¬ p true 1 3) (_x41 : p true 4 6) (_x35 : ¬ p true 2 5) (_x23 : ¬ p true 0 2) (_x32 : p true 1 6) (_x22 : p true 0 1) (_x36 : p true 2 6) (_x40 : p true 4 5) : False := by
  have h0 : ¬ p true 3 6 := fun t => c16549 h _x26 _x30 _x24 _x23 _x40 _x32 _x41 t _x36 _x29 _x22
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c1460 h _x23 _x28 _x34 _x35 _x24 _x29 t h0)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c1459 h _x23 _x28 _x34 _x35 _x24 _x29 t h0)
  exact c543 h _x26 _x22 _x32 _x41 h1 h2
theorem c18218 (_x18 : p false 3 6) (_x41 : p true 4 6) (_x1 : ¬ p false 0 1) (_x13 : p false 2 4) (_x16 : p false 3 4) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 0 6 := fun t => c18215 h t _x41 _x1 _x13 _x16 _x19 _x31
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h1)
  have h3 : ¬ p true 1 3 := fun t => c18212 h t _x41 _x1 _x13 _x16 _x19 _x31
  have h4 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h6 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h7 : ¬ p false 1 6 := fun t => c18211 h t _x1 _x13 _x16 _x19 _x31
  have h8 : p true 1 6 := Classical.byContradiction (fun t => c11 h h7 t)
  have h9 : ¬ p true 0 2 := fun t => c461 h h6 t h5 h8 _x31 h4
  have h10 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h9)
  have h11 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h12 : ¬ p true 2 5 := fun t => c421 h h6 h11 h8 h5 t h4
  have h13 : p false 2 5 := Classical.byContradiction (fun t => c18200 h t _x16 _x19 _x31)
  have h14 : ¬ p false 0 5 := fun t => c732 h h2 t h13 _x13 _x16 _x18
  have h15 : ¬ p false 1 4 := fun t => c194 h h2 h10 h0 t _x16 _x18
  have h16 : p true 0 5 := Classical.byContradiction (fun t => c5 h h14 t)
  have h17 : p true 1 4 := Classical.byContradiction (fun t => c9 h h15 t)
  have h18 : ¬ p true 2 4 := fun t => c481 h h16 h6 t h5 h8 _x31
  have h19 : ¬ p true 1 2 := fun t => c489 h h16 h6 _x41 h5 t _x31
  have h20 : p true 0 3 := Classical.byContradiction (fun t => c18217 h t h19 h18 h17 h16 h3 _x41 h12 h9 h8 h11 h5 h4)
  have h21 : ¬ p true 3 6 := fun t => c533 h h20 h11 _x31 h4 _x41 t
  have h22 : ¬ p true 3 5 := fun t => c573 h h6 h20 t _x31 h8 _x41
  have h23 : p true 3 4 := Classical.byContradiction (fun t => c1457 h h9 h19 h18 h12 h3 t h22 h21)
  exact c569 h h16 h20 h23 _x41 h8 _x31
theorem c18219 (_x41 : p true 4 6) (_x1 : ¬ p false 0 1) (_x13 : p false 2 4) (_x16 : p false 3 4) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h4 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h5 : ¬ p false 1 6 := fun t => c18211 h t _x1 _x13 _x16 _x19 _x31
  have h6 : p true 1 6 := Classical.byContradiction (fun t => c11 h h5 t)
  have h7 : ¬ p true 2 5 := fun t => c421 h h3 h2 h6 h1 t h4
  have h8 : ¬ p true 0 2 := fun t => c461 h h3 t h1 h6 _x31 h4
  have h9 : p false 2 5 := Classical.byContradiction (fun t => c18200 h t _x16 _x19 _x31)
  have h10 : ¬ p true 1 3 := fun t => c18212 h t _x41 _x1 _x13 _x16 _x19 _x31
  have h11 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h10)
  have h12 : ¬ p true 0 6 := fun t => c18215 h t _x41 _x1 _x13 _x16 _x19 _x31
  have h13 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h12)
  have h14 : ¬ p false 3 6 := fun t => c18218 h t _x41 _x1 _x13 _x16 _x19 _x31
  have h15 : p true 3 6 := Classical.byContradiction (fun t => c18 h h14 t)
  have h16 : ¬ p true 0 3 := fun t => c533 h t h2 _x31 h4 _x41 h15
  have h17 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h16)
  have h18 : ¬ p false 5 6 := fun t => c346 h h13 h17 h11 h0 h9 t
  have h19 : p true 5 6 := Classical.byContradiction (fun t => c21 h h18 t)
  have h20 : ¬ p true 2 4 := fun t => c415 h h3 h2 _x31 h19 h1 t
  have h21 : ¬ p true 1 2 := fun t => c393 h h3 h2 t h1 h19 h4
  have h22 : p true 3 4 := Classical.byContradiction (fun t => c17291 h h15 h16 t h20 h8 h6 h21 h19 h7 h4 _x1)
  exact c535 h h3 h2 _x31 h19 h15 h22
theorem c18220 (_x29 : ¬ p true 1 3) (_x20 : p false 4 6) (_x32 : p true 1 6) (_x1 : ¬ p false 0 1) (_x16 : p false 3 4) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h3 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h4 : ¬ p true 0 2 := fun t => c461 h h3 t h2 _x32 _x31 h1
  have h5 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h4)
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h7 : ¬ p true 2 5 := fun t => c421 h h3 h6 _x32 h2 t h1
  have h8 : p false 2 5 := Classical.byContradiction (fun t => c18200 h t _x16 _x19 _x31)
  have h9 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h10 : ¬ p false 0 4 := fun t => c17144 h t h9 _x1
  have h11 : ¬ p false 0 6 := fun t => c190 h t h5 h0 h9 _x16 _x20
  have h12 : ¬ p false 5 6 := fun t => c776 h h9 h0 h8 t _x20 _x16
  have h13 : p false 2 6 := Classical.byContradiction (fun t => c17197 h h5 _x20 t h11 h9 _x1)
  have h14 : p true 0 6 := Classical.byContradiction (fun t => c6 h h11 t)
  have h15 : ¬ p false 1 5 := fun t => c808 h t h9 _x16 _x20 h13 h8
  have h16 : ¬ p true 2 4 := fun t => c411 h h14 h6 _x31 h1 t h2
  have h17 : ¬ p true 1 2 := fun t => c483 h h14 h3 h1 _x31 t h2
  have h18 : ¬ p false 3 5 := fun t => c17167 h t h1 _x31 h8 h5 _x20 h2 h14 h9 _x1
  have h19 : ¬ p true 1 4 := fun t => c17368 h _x32 _x29 h17 h4 h16 _x31 h7 t h1 h14 _x1
  have h20 : p false 0 3 := Classical.byContradiction (fun t => c1068 h _x1 t h10 h11 h15 h18 _x19 h12)
  have h21 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h19)
  exact c224 h h20 h5 h13 _x20 h21 h9
theorem c18221 (_x1 : ¬ p false 0 1) (_x13 : p false 2 4) (_x16 : p false 3 4) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h3 : ¬ p false 1 6 := fun t => c18211 h t _x1 _x13 _x16 _x19 _x31
  have h4 : p true 1 6 := Classical.byContradiction (fun t => c11 h h3 t)
  have h5 : ¬ p true 0 2 := fun t => c461 h h2 t h0 h4 _x31 h1
  have h6 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h5)
  have h7 : ¬ p true 4 6 := fun t => c18219 h t _x1 _x13 _x16 _x19 _x31
  have h8 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h7)
  have h9 : p true 1 3 := Classical.byContradiction (fun t => c18220 h t h8 h4 _x1 _x16 _x19 _x31)
  have h10 : ¬ p true 0 5 := fun t => c10284 h t h9
  have h11 : p true 0 6 := Classical.byContradiction (fun t => c11192 h _x13 t h9)
  have h12 : ¬ p true 3 6 := fun t => c603 h h11 h2 h1 _x31 h9 t
  have h13 : ¬ p true 3 5 := fun t => c605 h h11 h2 h1 t h9 h4
  have h14 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h10)
  have h15 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h12)
  have h16 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h13)
  exact c642 h h14 h6 _x13 h8 h15 h16
theorem c18222 (_x41 : ¬ p true 4 6) (_x39 : p true 3 6) (_x17 : ¬ p false 3 5) (_x29 : p true 1 3) (_x14 : p false 2 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h5 : p false 1 4 := Classical.byContradiction (fun t => c13061 h _x39 _x41 _x29 t _x17)
  exact c494 h h1 h3 _x14 h0 h5 h4
theorem c18223 (_x29 : p true 1 3) (_x13 : p false 2 4) (_x16 : p false 3 4) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c18221 h t _x13 _x16 _x19 _x31)
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c18200 h t _x16 _x19 _x31)
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h4 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h5 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h6 : p true 0 6 := Classical.byContradiction (fun t => c11192 h _x13 t _x29)
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h5)
  have h8 : ¬ p false 3 5 := fun t => c26 h h7 h1 h0 _x13 _x16 t
  have h9 : p true 3 5 := Classical.byContradiction (fun t => c17 h h8 t)
  have h10 : ¬ p false 3 6 := fun t => c18202 h _x29 t h8 _x13 h2 _x16
  have h11 : p true 3 6 := Classical.byContradiction (fun t => c18 h h10 t)
  have h12 : ¬ p true 0 4 := fun t => c603 h h6 t h4 _x31 _x29 h11
  have h13 : p true 4 6 := Classical.byContradiction (fun t => c18222 h t h11 h8 _x29 h2)
  have h14 : ¬ p true 0 3 := fun t => c18206 h _x29 h13 t _x13 h4 _x31
  have h15 : ¬ p true 2 3 := fun t => c799 h _x31 _x29 t h3 h13 h4
  have h16 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h14)
  have h17 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h15)
  have h18 : ¬ p false 0 2 := fun t => c17407 h h12 h16 t
  have h19 : ¬ p true 0 2 := fun t => c5792 h h17 _x29 h9 t
  exact c2 h h18 h19
theorem c18224 (_x20 : ¬ p false 4 6) (_x12 : p false 2 3) (_x10 : ¬ p false 1 5) (_x15 : ¬ p false 2 6) (_x4 : p false 0 4) (_x18 : ¬ p false 3 6) (_x17 : ¬ p false 3 5) (_x5 : ¬ p false 0 5) (_x16 : p false 3 4) (_x19 : ¬ p false 4 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 1 6 := Classical.byContradiction (fun t => c1872 h _x5 _x10 _x17 _x19 t _x15 _x18 _x20)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c1873 h _x5 _x10 _x17 _x19 t _x15 _x18 _x20)
  exact c260 h h2 _x4 _x16 _x12 h0 h1
theorem c18225 (_x2 : p false 0 2) (_x25 : ¬ p true 0 4) (_x18 : ¬ p false 3 6) (_x17 : ¬ p false 3 5) (_x41 : p true 4 6) (_x5 : ¬ p false 0 5) (_x8 : p false 1 3) (_x1 : p false 0 1) (_x14 : p false 2 5) (_x16 : p false 3 4) (_x36 : p true 2 6) (_x19 : ¬ p false 4 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h2 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h4 : ¬ p false 0 3 := fun t => c17407 h _x25 t _x2
  have h5 : ¬ p false 2 6 := fun t => c13069 h t h0 h1 _x1 _x8 _x14 _x16 _x2
  have h6 : ¬ p false 1 5 := fun t => c98 h h1 _x2 _x14 t _x8 _x16
  have h7 : p true 0 3 := Classical.byContradiction (fun t => c3 h h4 t)
  have h8 : ¬ p true 2 3 := fun t => c679 h h2 h7 t _x36 _x41 h3
  have h9 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h8)
  have h10 : p false 4 6 := Classical.byContradiction (fun t => c18224 h t h9 h6 h5 h1 _x18 _x17 _x5 _x16 _x19)
  have h11 : ¬ p false 0 6 := fun t => c142 h t _x1 h0 h9 _x16 h10
  have h12 : ¬ p false 1 6 := fun t => c204 h h1 _x2 h9 _x8 t h10
  exact c1876 h _x5 h6 _x17 _x19 h11 h12 h5 _x18
theorem c18226 (_x25 : ¬ p true 0 4) (_x18 : ¬ p false 3 6) (_x39 : p true 3 6) (_x17 : ¬ p false 3 5) (_x41 : p true 4 6) (_x13 : p false 2 4) (_x16 : p false 3 4) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c18221 h t _x13 _x16 _x19 _x31)
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c18200 h t _x16 _x19 _x31)
  have h4 : ¬ p true 1 3 := fun t => c18223 h t _x13 _x16 _x19 _x31
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h4)
  have h6 : ¬ p false 0 5 := fun t => c38 h t h2 h5 _x16 _x13 h3
  have h7 : p true 0 5 := Classical.byContradiction (fun t => c5 h h6 t)
  have h8 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h9 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h10 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h11 : ¬ p false 0 2 := fun t => c18225 h t _x25 _x18 _x17 _x41 h6 h5 h2 h3 _x16 h8 _x19
  have h12 : p true 0 2 := Classical.byContradiction (fun t => c2 h h11 t)
  have h13 : ¬ p true 0 3 := fun t => c665 h t h12 h8 _x41 h9 h1
  have h14 : ¬ p true 1 4 := fun t => c463 h h7 h12 h8 _x41 t _x31
  have h15 : ¬ p true 2 3 := fun t => c631 h h7 h12 t _x39 _x41 h9
  have h16 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h13)
  have h17 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h14)
  have h18 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h15)
  have h19 : ¬ p false 1 5 := fun t => c60 h h16 h2 t h3 _x13 _x16
  have h20 : p false 0 6 := Classical.byContradiction (fun t => c13312 h h17 h0 h16 t h10 h18 h2 _x13)
  have h21 : ¬ p false 2 6 := fun t => c170 h h20 h2 h17 _x16 h18 t
  have h22 : p false 4 6 := Classical.byContradiction (fun t => c18224 h t h18 h19 h21 h10 _x18 _x17 h6 _x16 _x19)
  exact c154 h h20 h2 h5 h18 _x13 h22
theorem c18227 (_x20 : p false 4 6) (_x12 : p false 2 3) (_x25 : p true 0 4) (_x18 : ¬ p false 3 6) (_x39 : p true 3 6) (_x17 : ¬ p false 3 5) (_x13 : p false 2 4) (_x16 : p false 3 4) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h4 : ¬ p true 0 2 := fun t => c661 h _x25 t h1 _x39 h2 h3
  have h5 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h4)
  have h6 : p false 0 1 := Classical.byContradiction (fun t => c18221 h t _x13 _x16 _x19 _x31)
  have h7 : p false 2 5 := Classical.byContradiction (fun t => c18200 h t _x16 _x19 _x31)
  have h8 : ¬ p true 1 3 := fun t => c18223 h t _x13 _x16 _x19 _x31
  have h9 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h8)
  have h10 : ¬ p false 0 5 := fun t => c38 h t h6 h9 _x16 _x13 h7
  have h11 : ¬ p false 0 6 := fun t => c142 h t h6 h0 _x12 _x16 _x20
  have h12 : ¬ p false 1 6 := fun t => c188 h h5 h6 t _x20 _x16 _x12
  have h13 : ¬ p false 2 6 := fun t => c160 h h5 h6 h9 _x16 _x20 t
  have h14 : p true 1 6 := Classical.byContradiction (fun t => c11 h h12 t)
  have h15 : p false 1 5 := Classical.byContradiction (fun t => c1876 h h10 t _x17 _x19 h11 h12 h13 _x18)
  have h16 : ¬ p true 0 3 := fun t => c581 h _x25 t _x39 h14 _x31 h3
  have h17 : ¬ p false 0 3 := fun t => c60 h t h6 h15 h7 _x13 _x16
  exact c3 h h17 h16
theorem c18228 (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x34 : ¬ p true 2 4) (_x22 : ¬ p true 0 1) (_x33 : ¬ p true 2 3) (_x23 : ¬ p true 0 2) (_x25 : p true 0 4) (_x39 : p true 3 6) (_x29 : ¬ p true 1 3) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h2 : ¬ p true 1 6 := fun t => c581 h _x25 _x24 _x39 t _x31 h1
  have h3 : ¬ p true 2 5 := fun t => c701 h _x25 _x24 _x39 h0 t h1
  exact c1206 h _x22 _x29 _x30 h2 _x23 _x33 _x34 h3
theorem c18229 (_x6 : ¬ p false 0 6) (_x18 : ¬ p false 3 6) (_x39 : p true 3 6) (_x17 : ¬ p false 3 5) (_x41 : p true 4 6) (_x13 : p false 2 4) (_x16 : p false 3 4) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c18226 h t _x18 _x39 _x17 _x41 _x13 _x16 _x19 _x31)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c18221 h t _x13 _x16 _x19 _x31)
  have h4 : p false 2 5 := Classical.byContradiction (fun t => c18200 h t _x16 _x19 _x31)
  have h5 : ¬ p true 1 3 := fun t => c18223 h t _x13 _x16 _x19 _x31
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h5)
  have h7 : ¬ p false 0 5 := fun t => c38 h t h3 h6 _x16 _x13 h4
  have h8 : p true 0 5 := Classical.byContradiction (fun t => c5 h h7 t)
  have h9 : ¬ p true 2 3 := fun t => c727 h h8 h0 _x41 h2 t h1
  have h10 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h9)
  have h11 : ¬ p false 4 6 := fun t => c18227 h t h10 h0 _x18 _x39 _x17 _x13 _x16 _x19 _x31
  have h12 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h13 : ¬ p true 0 2 := fun t => c661 h h0 t h2 _x39 h1 h12
  have h14 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h13)
  have h15 : ¬ p true 2 4 := fun t => c713 h h8 h0 t h2 _x39 h1
  have h16 : ¬ p true 0 1 := fun t => c529 h h0 t _x31 h1 _x39 _x41
  have h17 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h18 : ¬ p true 1 4 := fun t => c17784 h t _x39 h17 _x41 h1 h14 _x31
  have h19 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h18)
  have h20 : ¬ p true 0 3 := fun t => c18228 h t h18 h15 h16 h9 h13 h0 _x39 h5 _x19 _x31
  have h21 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h20)
  have h22 : ¬ p false 1 5 := fun t => c60 h h21 h3 t h4 _x13 _x16
  have h23 : ¬ p false 2 6 := fun t => c13629 h h19 h4 h11 h14 _x6 _x13 _x19 h22 h7 h21 h3 t _x16
  exact c1873 h h7 h22 _x17 _x19 _x6 h23 _x18 h11
theorem c18230 (_x18 : ¬ p false 3 6) (_x39 : p true 3 6) (_x17 : ¬ p false 3 5) (_x41 : p true 4 6) (_x13 : p false 2 4) (_x16 : p false 3 4) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c18221 h t _x13 _x16 _x19 _x31)
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c18200 h t _x16 _x19 _x31)
  have h3 : ¬ p true 1 3 := fun t => c18223 h t _x13 _x16 _x19 _x31
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h3)
  have h5 : ¬ p false 0 5 := fun t => c38 h t h1 h4 _x16 _x13 h2
  have h6 : p true 0 5 := Classical.byContradiction (fun t => c5 h h5 t)
  have h7 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h8 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h9 : p true 0 4 := Classical.byContradiction (fun t => c18226 h t _x18 _x39 _x17 _x41 _x13 _x16 _x19 _x31)
  have h10 : ¬ p true 0 2 := fun t => c661 h h9 t h7 _x39 h0 h8
  have h11 : ¬ p true 2 3 := fun t => c727 h h6 h9 _x41 h7 t h0
  have h12 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h10)
  have h13 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h11)
  have h14 : ¬ p false 4 6 := fun t => c18227 h t h13 h9 _x18 _x39 _x17 _x13 _x16 _x19 _x31
  have h15 : p false 0 6 := Classical.byContradiction (fun t => c18229 h t _x18 _x39 _x17 _x41 _x13 _x16 _x19 _x31)
  have h16 : ¬ p false 2 6 := fun t => c158 h h15 h1 h4 _x16 _x13 t
  have h17 : ¬ p false 1 6 := fun t => c214 h h15 h12 _x13 _x16 h4 t
  have h18 : p true 1 6 := Classical.byContradiction (fun t => c11 h h17 t)
  have h19 : p false 1 5 := Classical.byContradiction (fun t => c1872 h h5 t _x17 _x19 h17 h16 _x18 h14)
  have h20 : ¬ p true 0 3 := fun t => c581 h h9 t _x39 h18 _x31 h8
  have h21 : ¬ p false 0 3 := fun t => c60 h t h1 h19 h2 _x13 _x16
  exact c3 h h21 h20
theorem c18231 (_x25 : p true 0 4) (_x39 : p true 3 6) (_x17 : ¬ p false 3 5) (_x41 : p true 4 6) (_x13 : p false 2 4) (_x16 : p false 3 4) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c18221 h t _x13 _x16 _x19 _x31)
  have h2 : p false 3 6 := Classical.byContradiction (fun t => c18230 h t _x39 _x17 _x41 _x13 _x16 _x19 _x31)
  have h3 : ¬ p false 0 6 := fun t => c146 h t h1 h0 _x13 _x16 h2
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c6 h h3 t)
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h6 : p false 2 5 := Classical.byContradiction (fun t => c18200 h t _x16 _x19 _x31)
  have h7 : ¬ p true 1 3 := fun t => c18223 h t _x13 _x16 _x19 _x31
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h7)
  have h9 : ¬ p false 0 5 := fun t => c38 h t h1 h8 _x16 _x13 h6
  have h10 : p true 0 5 := Classical.byContradiction (fun t => c5 h h9 t)
  have h11 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h12 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h13 : ¬ p true 0 2 := fun t => c661 h _x25 t h11 _x39 h5 h12
  have h14 : ¬ p true 2 3 := fun t => c727 h h10 _x25 _x41 h11 t h5
  have h15 : ¬ p true 0 1 := fun t => c529 h _x25 t _x31 h5 _x39 _x41
  have h16 : ¬ p true 2 4 := fun t => c713 h h10 _x25 t h11 _x39 h5
  have h17 : ¬ p true 1 4 := fun t => c591 h h4 _x25 t _x31 h5 _x39
  have h18 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h13)
  have h19 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h17)
  have h20 : ¬ p true 0 3 := fun t => c18228 h t h17 h16 h15 h14 h13 _x25 _x39 h7 _x19 _x31
  have h21 : ¬ p false 1 6 := fun t => c184 h h18 h1 t h2 _x16 _x13
  have h22 : ¬ p false 4 6 := fun t => c164 h h18 h1 h8 h2 t _x13
  have h23 : ¬ p false 2 6 := fun t => c172 h h18 h1 h19 _x16 h2 t
  have h24 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h20)
  have h25 : p false 1 5 := Classical.byContradiction (fun t => c1875 h h9 t _x17 _x19 h3 h21 h23 h22)
  exact c60 h h24 h1 h25 h6 _x13 _x16
theorem c18232 (_x2 : p false 0 2) (_x4 : p false 0 4) (_x18 : p false 3 6) (_x17 : ¬ p false 3 5) (_x8 : p false 1 3) (_x1 : p false 0 1) (_x13 : p false 2 4) (_x14 : p false 2 5) (_x16 : p false 3 4) (_x19 : ¬ p false 4 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 2 6 := fun t => c150 h _x4 _x1 h0 t _x18 _x16
  have h2 : ¬ p false 0 6 := fun t => c146 h t _x1 h0 _x13 _x16 _x18
  have h3 : ¬ p false 0 5 := fun t => c38 h t _x1 _x8 _x16 _x13 _x14
  have h4 : ¬ p false 1 6 := fun t => c184 h _x2 _x1 t _x18 _x16 _x13
  have h5 : ¬ p false 4 6 := fun t => c164 h _x2 _x1 _x8 _x18 t _x13
  have h6 : ¬ p false 1 5 := fun t => c98 h _x4 _x2 _x14 t _x8 _x16
  exact c1875 h h3 h6 _x17 _x19 h2 h4 h1 h5
theorem c18233 (_x39 : p true 3 6) (_x17 : ¬ p false 3 5) (_x41 : p true 4 6) (_x13 : p false 2 4) (_x16 : p false 3 4) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c18221 h t _x13 _x16 _x19 _x31)
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c18200 h t _x16 _x19 _x31)
  have h4 : ¬ p true 1 3 := fun t => c18223 h t _x13 _x16 _x19 _x31
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h4)
  have h6 : ¬ p false 0 5 := fun t => c38 h t h2 h5 _x16 _x13 h3
  have h7 : p true 0 5 := Classical.byContradiction (fun t => c5 h h6 t)
  have h8 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h9 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h10 : p false 3 6 := Classical.byContradiction (fun t => c18230 h t _x39 _x17 _x41 _x13 _x16 _x19 _x31)
  have h11 : ¬ p false 0 6 := fun t => c146 h t h2 h0 _x13 _x16 h10
  have h12 : ¬ p true 0 4 := fun t => c18231 h t _x39 _x17 _x41 _x13 _x16 _x19 _x31
  have h13 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h12)
  have h14 : ¬ p false 0 2 := fun t => c18232 h t h13 h10 _x17 h5 h2 _x13 h3 _x16 _x19
  have h15 : p true 0 2 := Classical.byContradiction (fun t => c2 h h14 t)
  have h16 : ¬ p true 0 3 := fun t => c665 h t h15 h8 _x41 h9 h1
  have h17 : ¬ p true 1 4 := fun t => c463 h h7 h15 h8 _x41 t _x31
  have h18 : ¬ p true 2 3 := fun t => c631 h h7 h15 t _x39 _x41 h9
  have h19 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h16)
  have h20 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h17)
  have h21 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h18)
  exact c13312 h h20 h0 h19 h11 h13 h21 h2 _x13
theorem c18234 (_x4 : p false 0 4) (_x17 : ¬ p false 3 5) (_x41 : p true 4 6) (_x13 : p false 2 4) (_x16 : p false 3 4) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c18221 h t _x13 _x16 _x19 _x31)
  have h2 : ¬ p true 3 6 := fun t => c18233 h t _x17 _x41 _x13 _x16 _x19 _x31
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h2)
  have h4 : ¬ p false 0 6 := fun t => c146 h t h1 h0 _x13 _x16 h3
  have h5 : p true 0 6 := Classical.byContradiction (fun t => c6 h h4 t)
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h7 : p false 2 5 := Classical.byContradiction (fun t => c18200 h t _x16 _x19 _x31)
  have h8 : ¬ p true 1 3 := fun t => c18223 h t _x13 _x16 _x19 _x31
  have h9 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h8)
  have h10 : ¬ p false 0 5 := fun t => c38 h t h1 h9 _x16 _x13 h7
  have h11 : p true 0 5 := Classical.byContradiction (fun t => c5 h h10 t)
  have h12 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h13 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h14 : ¬ p false 0 2 := fun t => c18232 h t _x4 h3 _x17 h9 h1 _x13 h7 _x16 _x19
  have h15 : p true 0 2 := Classical.byContradiction (fun t => c2 h h14 t)
  have h16 : ¬ p true 0 3 := fun t => c665 h t h15 h12 _x41 h13 h6
  have h17 : ¬ p true 1 4 := fun t => c463 h h11 h15 h12 _x41 t _x31
  have h18 : ¬ p true 2 3 := fun t => c627 h h5 h15 t h6 h13 _x41
  have h19 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h16)
  have h20 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h17)
  have h21 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h18)
  exact c13312 h h20 h0 h19 h4 _x4 h21 h1 _x13
theorem c18235 (_x23 : p true 0 2) (_x25 : p true 0 4) (_x39 : ¬ p true 3 6) (_x38 : p true 3 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h1 : ¬ p true 1 2 := fun t => c489 h _x26 _x25 _x41 h0 t _x31
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h3 : ¬ p true 1 6 := fun t => c461 h _x25 _x23 h0 t _x31 h2
  have h4 : ¬ p true 0 1 := fun t => c413 h _x23 t _x31 h2 _x41 h0
  have h5 : ¬ p true 0 3 := fun t => c665 h t _x23 h0 _x41 h2 _x38
  have h6 : ¬ p true 1 4 := fun t => c463 h _x26 _x23 h0 _x41 t _x31
  have h7 : ¬ p true 3 4 := fun t => c663 h _x26 _x23 h0 _x41 t _x38
  exact c8147 h h5 h6 h3 h7 h4 h1 h0 _x39 _x25 _x41 _x26
theorem c18236 (_x17 : ¬ p false 3 5) (_x41 : p true 4 6) (_x13 : p false 2 4) (_x16 : p false 3 4) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c18221 h t _x13 _x16 _x19 _x31)
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c18200 h t _x16 _x19 _x31)
  have h3 : ¬ p true 1 3 := fun t => c18223 h t _x13 _x16 _x19 _x31
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h3)
  have h5 : ¬ p false 0 5 := fun t => c38 h t h1 h4 _x16 _x13 h2
  have h6 : p true 0 5 := Classical.byContradiction (fun t => c5 h h5 t)
  have h7 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h8 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h9 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h10 : ¬ p true 3 6 := fun t => c18233 h t _x17 _x41 _x13 _x16 _x19 _x31
  have h11 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h10)
  have h12 : ¬ p false 0 6 := fun t => c146 h t h1 h0 _x13 _x16 h11
  have h13 : p true 0 6 := Classical.byContradiction (fun t => c6 h h12 t)
  have h14 : ¬ p false 0 4 := fun t => c18234 h t _x17 _x41 _x13 _x16 _x19 _x31
  have h15 : p true 0 4 := Classical.byContradiction (fun t => c4 h h14 t)
  have h16 : ¬ p true 1 2 := fun t => c489 h h6 h15 _x41 h7 t _x31
  have h17 : ¬ p true 0 2 := fun t => c18235 h t h15 h10 h9 _x41 h6 _x19 _x31
  have h18 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h17)
  have h19 : ¬ p false 1 6 := fun t => c184 h h18 h1 t h11 _x16 _x13
  have h20 : ¬ p false 4 6 := fun t => c164 h h18 h1 h4 h11 t _x13
  have h21 : p true 1 6 := Classical.byContradiction (fun t => c11 h h19 t)
  have h22 : ¬ p true 2 4 := fun t => c481 h h6 h15 t h7 h21 _x31
  have h23 : ¬ p true 0 3 := fun t => c573 h h15 t h9 _x31 h21 _x41
  have h24 : ¬ p true 3 4 := fun t => c17785 h h21 h13 t h9 h18 h8 _x31
  have h25 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h23)
  have h26 : p true 2 5 := Classical.byContradiction (fun t => c1460 h h17 h16 h22 t h23 h3 h24 h10)
  have h27 : ¬ p false 1 5 := fun t => c60 h h25 h1 t h2 _x13 _x16
  have h28 : ¬ p true 1 4 := fun t => c471 h h13 h15 t _x31 h26 h7
  have h29 : p false 2 6 := Classical.byContradiction (fun t => c1875 h h5 h27 _x17 _x19 h12 h19 t h20)
  have h30 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h28)
  exact c172 h h18 h1 h30 _x16 h11 h29
theorem c18237 (_x39 : ¬ p true 3 6) (_x2 : p false 0 2) (_x41 : p true 4 6) (_x13 : p false 2 4) (_x16 : p false 3 4) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c18221 h t _x13 _x16 _x19 _x31)
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c18200 h t _x16 _x19 _x31)
  have h3 : ¬ p true 1 3 := fun t => c18223 h t _x13 _x16 _x19 _x31
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h3)
  have h5 : ¬ p false 0 5 := fun t => c38 h t h1 h4 _x16 _x13 h2
  have h6 : p true 0 5 := Classical.byContradiction (fun t => c5 h h5 t)
  have h7 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h8 : p false 3 5 := Classical.byContradiction (fun t => c18236 h t _x41 _x13 _x16 _x19 _x31)
  have h9 : ¬ p false 1 4 := fun t => c52 h _x2 h1 t _x16 h8 h2
  have h10 : p true 1 4 := Classical.byContradiction (fun t => c9 h h9 t)
  have h11 : ¬ p true 0 2 := fun t => c463 h h6 t h7 _x41 h10 _x31
  have h12 : ¬ p false 0 4 := fun t => c30 h t h1 h0 h2 h8 _x16
  have h13 : p true 0 4 := Classical.byContradiction (fun t => c4 h h12 t)
  have h14 : ¬ p true 1 2 := fun t => c489 h h6 h13 _x41 h7 t _x31
  have h15 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h16 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h17 : ¬ p false 1 6 := fun t => c304 h _x2 h1 t h16 h8 h2
  have h18 : ¬ p false 0 6 := fun t => c146 h t h1 h0 _x13 _x16 h16
  have h19 : p true 1 6 := Classical.byContradiction (fun t => c11 h h17 t)
  have h20 : p true 0 6 := Classical.byContradiction (fun t => c6 h h18 t)
  have h21 : ¬ p true 2 4 := fun t => c481 h h6 h13 t h7 h19 _x31
  have h22 : ¬ p true 2 5 := fun t => c473 h h6 h13 h10 h19 h7 t
  exact c17166 h h3 h10 _x39 h22 h11 h19 h21 h14 h15 _x31 h20 h13
theorem c18238 (_x38 : p true 3 5) (_x39 : p true 3 6) (_x30 : p true 1 4) (_x2 : p false 0 2) (_x25 : p true 0 4) (_x17 : p false 3 5) (_x26 : p true 0 5) (_x8 : p false 1 3) (_x14 : p false 2 5) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p true 0 6 := fun t => c591 h t _x25 _x30 _x31 _x38 _x39
  have h1 : ¬ p true 1 6 := fun t => c593 h _x26 _x25 _x30 t _x39 _x38
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h0)
  have h3 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h1)
  exact c334 h h2 _x2 _x14 _x17 _x8 h3
theorem c18239 (_x27 : p true 0 6) (_x24 : ¬ p true 0 3) (_x38 : ¬ p true 3 5) (_x39 : p true 3 6) (_x23 : ¬ p true 0 2) (_x30 : p true 1 4) (_x28 : ¬ p true 1 2) (_x25 : p true 0 4) (_x26 : p true 0 5) (_x29 : ¬ p true 1 3) (_x36 : p true 2 6) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p true 2 5 := fun t => c471 h _x27 _x25 _x30 _x31 t _x36
  have h1 : ¬ p true 2 4 := fun t => c493 h _x27 _x26 _x31 _x30 t _x36
  have h2 : ¬ p true 3 4 := fun t => c613 h _x27 _x26 _x31 _x30 t _x39
  exact c1461 h _x23 _x28 h1 h0 _x24 _x29 h2 _x38
theorem c18240 (_x24 : ¬ p true 0 3) (_x39 : p true 3 6) (_x23 : ¬ p true 0 2) (_x30 : p true 1 4) (_x2 : p false 0 2) (_x28 : ¬ p true 1 2) (_x25 : p true 0 4) (_x17 : p false 3 5) (_x26 : p true 0 5) (_x29 : ¬ p true 1 3) (_x14 : p false 2 5) (_x36 : p true 2 6) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : ¬ p true 3 5 := fun t => c18238 h t _x39 _x30 _x2 _x25 _x17 _x26 h0 _x14 _x31
  have h2 : ¬ p true 0 6 := fun t => c18239 h t _x24 h1 _x39 _x23 _x30 _x28 _x25 _x26 _x29 _x36 _x31
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h2)
  have h4 : ¬ p false 1 6 := fun t => c334 h h3 _x2 _x14 _x17 h0 t
  have h5 : p true 1 6 := Classical.byContradiction (fun t => c11 h h4 t)
  have h6 : ¬ p true 2 4 := fun t => c481 h _x26 _x25 t _x36 h5 _x31
  have h7 : ¬ p true 3 4 := fun t => c601 h _x26 _x25 t _x39 h5 _x31
  have h8 : ¬ p true 2 5 := fun t => c473 h _x26 _x25 _x30 h5 _x36 t
  exact c1461 h _x23 _x28 h6 h8 _x24 _x29 h7 h1
theorem c18241 (_x2 : p false 0 2) (_x41 : p true 4 6) (_x13 : p false 2 4) (_x16 : p false 3 4) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c18221 h t _x13 _x16 _x19 _x31)
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c18200 h t _x16 _x19 _x31)
  have h3 : ¬ p true 1 3 := fun t => c18223 h t _x13 _x16 _x19 _x31
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h3)
  have h5 : ¬ p false 0 5 := fun t => c38 h t h1 h4 _x16 _x13 h2
  have h6 : p true 0 5 := Classical.byContradiction (fun t => c5 h h5 t)
  have h7 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h8 : p false 3 5 := Classical.byContradiction (fun t => c18236 h t _x41 _x13 _x16 _x19 _x31)
  have h9 : ¬ p false 0 4 := fun t => c30 h t h1 h0 h2 h8 _x16
  have h10 : p true 0 4 := Classical.byContradiction (fun t => c4 h h9 t)
  have h11 : ¬ p true 1 2 := fun t => c489 h h6 h10 _x41 h7 t _x31
  have h12 : ¬ p false 1 4 := fun t => c52 h _x2 h1 t _x16 h8 h2
  have h13 : p true 1 4 := Classical.byContradiction (fun t => c9 h h12 t)
  have h14 : ¬ p true 0 2 := fun t => c463 h h6 t h7 _x41 h13 _x31
  have h15 : p true 3 6 := Classical.byContradiction (fun t => c18237 h t _x2 _x41 _x13 _x16 _x19 _x31)
  have h16 : p true 0 3 := Classical.byContradiction (fun t => c18240 h t h15 h14 h13 _x2 h11 h10 h8 h6 h3 h2 h7 _x31)
  exact c583 h h6 h16 h15 _x41 h13 _x31
theorem c18242 (_x41 : p true 4 6) (_x13 : p false 2 4) (_x16 : p false 3 4) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c18221 h t _x13 _x16 _x19 _x31)
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c18200 h t _x16 _x19 _x31)
  have h3 : ¬ p true 1 3 := fun t => c18223 h t _x13 _x16 _x19 _x31
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h3)
  have h5 : ¬ p false 0 5 := fun t => c38 h t h1 h4 _x16 _x13 h2
  have h6 : p true 0 5 := Classical.byContradiction (fun t => c5 h h5 t)
  have h7 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h8 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h9 : p false 3 5 := Classical.byContradiction (fun t => c18236 h t _x41 _x13 _x16 _x19 _x31)
  have h10 : ¬ p false 0 4 := fun t => c30 h t h1 h0 h2 h9 _x16
  have h11 : p true 0 4 := Classical.byContradiction (fun t => c4 h h10 t)
  have h12 : ¬ p false 0 2 := fun t => c18241 h t _x41 _x13 _x16 _x19 _x31
  have h13 : p true 0 2 := Classical.byContradiction (fun t => c2 h h12 t)
  have h14 : ¬ p true 1 6 := fun t => c461 h h11 h13 h7 t _x31 h8
  have h15 : ¬ p true 1 4 := fun t => c463 h h6 h13 h7 _x41 t _x31
  have h16 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h14)
  have h17 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h15)
  have h18 : ¬ p false 5 6 := fun t => c802 h h16 h4 _x16 _x13 h2 t
  have h19 : ¬ p false 4 6 := fun t => c766 h h16 h0 h2 h9 _x16 t
  have h20 : ¬ p false 2 6 := fun t => c838 h h16 h17 _x16 h9 h2 t
  have h21 : ¬ p false 0 3 := fun t => c48 h t h1 h17 _x13 h2 h9
  have h22 : ¬ p false 3 6 := fun t => c830 h h16 h17 _x13 h2 h9 t
  exact c1112 h h12 h21 h10 h5 h20 h22 h19 h18
theorem c18243 (_x17 : p false 3 5) (_x13 : p false 2 4) (_x16 : p false 3 4) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c18200 h t _x16 _x19 _x31)
  have h2 : ¬ p true 1 3 := fun t => c18223 h t _x13 _x16 _x19 _x31
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h2)
  have h4 : ¬ p true 4 6 := fun t => c18242 h t _x13 _x16 _x19 _x31
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h4)
  have h6 : ¬ p false 5 6 := fun t => c776 h h3 h0 h1 t h5 _x16
  have h7 : p true 5 6 := Classical.byContradiction (fun t => c21 h h6 t)
  have h8 : p false 0 1 := Classical.byContradiction (fun t => c18221 h t _x13 _x16 _x19 _x31)
  have h9 : ¬ p false 0 5 := fun t => c38 h t h8 h3 _x16 _x13 h1
  have h10 : p true 0 5 := Classical.byContradiction (fun t => c5 h h9 t)
  have h11 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h12 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h13 : ¬ p false 0 4 := fun t => c30 h t h8 h0 h1 _x17 _x16
  have h14 : ¬ p false 1 6 := fun t => c766 h t h0 h1 _x17 _x16 h5
  have h15 : p true 0 4 := Classical.byContradiction (fun t => c4 h h13 t)
  have h16 : p true 1 6 := Classical.byContradiction (fun t => c11 h h14 t)
  have h17 : ¬ p true 0 2 := fun t => c461 h h15 t h11 h16 _x31 h12
  have h18 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h17)
  have h19 : ¬ p false 1 4 := fun t => c52 h h18 h8 t _x16 _x17 h1
  have h20 : ¬ p false 3 6 := fun t => c164 h h18 h8 h3 t h5 _x13
  have h21 : p true 1 4 := Classical.byContradiction (fun t => c9 h h19 t)
  have h22 : p true 3 6 := Classical.byContradiction (fun t => c18 h h20 t)
  have h23 : ¬ p true 1 2 := fun t => c469 h h10 h15 h21 t h11 h7
  have h24 : ¬ p true 0 3 := fun t => c585 h h15 t h22 h7 _x31 h21
  exact c18240 h h24 h22 h17 h21 h18 h23 h15 _x17 h10 h2 h1 h11 _x31
theorem c18244 (_x2 : p false 0 2) (_x25 : p true 0 4) (_x13 : p false 2 4) (_x16 : p false 3 4) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 3 5 := fun t => c18243 h t _x13 _x16 _x19 _x31
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h h1 t)
  have h3 : ¬ p true 4 6 := fun t => c18242 h t _x13 _x16 _x19 _x31
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h3)
  have h5 : ¬ p true 1 3 := fun t => c18223 h t _x13 _x16 _x19 _x31
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h5)
  have h7 : p false 0 1 := Classical.byContradiction (fun t => c18221 h t _x13 _x16 _x19 _x31)
  have h8 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h9 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h10 : ¬ p false 0 6 := fun t => c190 h t _x2 h0 h6 _x16 h4
  have h11 : ¬ p false 3 6 := fun t => c164 h _x2 h7 h6 t h4 _x13
  have h12 : p true 0 6 := Classical.byContradiction (fun t => c6 h h10 t)
  have h13 : p true 3 6 := Classical.byContradiction (fun t => c18 h h11 t)
  have h14 : ¬ p false 2 3 := fun t => c18227 h h4 t _x25 h11 h13 h1 _x13 _x16 _x19 _x31
  have h15 : ¬ p true 2 3 := fun t => c725 h h12 _x25 h9 h2 t h8
  exact c12 h h14 h15
theorem c18245 (_x25 : p true 0 4) (_x13 : p false 2 4) (_x16 : p false 3 4) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 3 5 := fun t => c18243 h t _x13 _x16 _x19 _x31
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h h1 t)
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c18200 h t _x16 _x19 _x31)
  have h4 : ¬ p true 1 3 := fun t => c18223 h t _x13 _x16 _x19 _x31
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h4)
  have h6 : ¬ p true 4 6 := fun t => c18242 h t _x13 _x16 _x19 _x31
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h6)
  have h8 : ¬ p false 5 6 := fun t => c776 h h5 h0 h3 t h7 _x16
  have h9 : p false 0 1 := Classical.byContradiction (fun t => c18221 h t _x13 _x16 _x19 _x31)
  have h10 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h11 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h12 : ¬ p false 0 2 := fun t => c18244 h t _x25 _x13 _x16 _x19 _x31
  have h13 : p true 0 2 := Classical.byContradiction (fun t => c2 h h12 t)
  have h14 : ¬ p true 1 6 := fun t => c461 h _x25 h13 h10 t _x31 h11
  have h15 : ¬ p true 3 6 := fun t => c661 h _x25 h13 h10 t h2 h11
  have h16 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h14)
  have h17 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h15)
  have h18 : ¬ p false 0 6 := fun t => c146 h t h9 h0 _x13 _x16 h17
  have h19 : ¬ p false 0 3 := fun t => c148 h t h9 h0 _x13 h7 h17
  have h20 : ¬ p false 1 5 := fun t => c852 h h16 t h3 _x13 _x16 h17
  have h21 : p true 0 6 := Classical.byContradiction (fun t => c6 h h18 t)
  have h22 : p false 0 4 := Classical.byContradiction (fun t => c1063 h h12 h19 t h18 h20 h1 _x19 h8)
  have h23 : ¬ p true 2 3 := fun t => c725 h h21 _x25 h11 h2 t h10
  have h24 : ¬ p false 2 3 := fun t => c144 h h22 h9 h0 t h17 h7
  exact c12 h h24 h23
theorem c18246 (_x18 : p false 3 6) (_x23 : p true 0 2) (_x13 : p false 2 4) (_x16 : p false 3 4) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 0 4 := fun t => c18245 h t _x13 _x16 _x19 _x31
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h1)
  have h3 : ¬ p false 3 5 := fun t => c18243 h t _x13 _x16 _x19 _x31
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h h3 t)
  have h5 : p false 2 5 := Classical.byContradiction (fun t => c18200 h t _x16 _x19 _x31)
  have h6 : ¬ p true 1 3 := fun t => c18223 h t _x13 _x16 _x19 _x31
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h6)
  have h8 : ¬ p true 4 6 := fun t => c18242 h t _x13 _x16 _x19 _x31
  have h9 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h8)
  have h10 : ¬ p false 5 6 := fun t => c776 h h7 h0 h5 t h9 _x16
  have h11 : p true 5 6 := Classical.byContradiction (fun t => c21 h h10 t)
  have h12 : p false 0 1 := Classical.byContradiction (fun t => c18221 h t _x13 _x16 _x19 _x31)
  have h13 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h14 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h15 : ¬ p false 0 6 := fun t => c146 h t h12 h0 _x13 _x16 _x18
  have h16 : ¬ p false 0 3 := fun t => c148 h t h12 h0 _x13 h9 _x18
  have h17 : ¬ p false 2 3 := fun t => c144 h h2 h12 h0 t _x18 h9
  have h18 : p true 0 6 := Classical.byContradiction (fun t => c6 h h15 t)
  have h19 : p true 0 3 := Classical.byContradiction (fun t => c3 h h16 t)
  have h20 : p true 2 3 := Classical.byContradiction (fun t => c12 h h17 t)
  have h21 : ¬ p true 1 6 := fun t => c341 h h19 _x23 h13 t _x31 h4
  have h22 : ¬ p true 2 4 := fun t => c695 h h18 h19 h4 h14 t h13
  have h23 : ¬ p true 1 2 := fun t => c363 h h18 h19 h4 _x31 t h13
  have h24 : ¬ p true 3 4 := fun t => c669 h h19 _x23 h13 h11 h14 t
  have h25 : ¬ p true 0 1 := fun t => c295 h h19 t _x31 h11 h13 h20
  exact c1305 h h25 h23 h6 h21 h1 h22 h24 h8
theorem c18247 (_x6 : ¬ p false 0 6) (_x39 : p true 3 6) (_x23 : p true 0 2) (_x25 : ¬ p true 0 4) (_x38 : p true 3 5) (_x41 : ¬ p true 4 6) (_x26 : p true 0 5) (_x29 : ¬ p true 1 3) (_x1 : p false 0 1) (_x13 : p false 2 4) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h2 : ¬ p true 0 1 := fun t => c293 h _x23 t _x31 _x38 _x39 h1
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h4 : ¬ p true 3 4 := fun t => c659 h _x26 _x23 h1 _x39 t h3
  have h5 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h6 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h7 : ¬ p true 2 4 := fun t => c639 h h6 _x23 t h3 _x38 _x39
  have h8 : ¬ p true 1 2 := fun t => c315 h h6 _x23 t _x31 _x38 _x39
  have h9 : p true 1 6 := Classical.byContradiction (fun t => c1305 h h2 h8 _x29 t _x25 h7 h4 _x41)
  have h10 : ¬ p true 2 3 := fun t => c18154 h t h8 h2 h4 h6 _x23 _x38 _x29 _x25 h7 h3 _x31
  have h11 : ¬ p true 0 3 := fun t => c341 h t _x23 h1 h9 _x31 _x38
  have h12 : ¬ p true 1 4 := fun t => c459 h _x26 _x23 h1 h9 t h3
  have h13 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h10)
  have h14 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h11)
  have h15 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h12)
  exact c13312 h h15 h0 h14 _x6 h5 h13 _x1 _x13
theorem c18248 (_x23 : p true 0 2) (_x13 : p false 2 4) (_x16 : p false 3 4) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 0 4 := fun t => c18245 h t _x13 _x16 _x19 _x31
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h1)
  have h3 : ¬ p false 3 5 := fun t => c18243 h t _x13 _x16 _x19 _x31
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h h3 t)
  have h5 : p false 2 5 := Classical.byContradiction (fun t => c18200 h t _x16 _x19 _x31)
  have h6 : ¬ p true 1 3 := fun t => c18223 h t _x13 _x16 _x19 _x31
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h6)
  have h8 : ¬ p true 4 6 := fun t => c18242 h t _x13 _x16 _x19 _x31
  have h9 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h8)
  have h10 : ¬ p false 5 6 := fun t => c776 h h7 h0 h5 t h9 _x16
  have h11 : p true 5 6 := Classical.byContradiction (fun t => c21 h h10 t)
  have h12 : p false 0 1 := Classical.byContradiction (fun t => c18221 h t _x13 _x16 _x19 _x31)
  have h13 : ¬ p false 0 5 := fun t => c38 h t h12 h7 _x16 _x13 h5
  have h14 : p true 0 5 := Classical.byContradiction (fun t => c5 h h13 t)
  have h15 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h16 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h17 : ¬ p false 3 6 := fun t => c18246 h t _x23 _x13 _x16 _x19 _x31
  have h18 : p true 3 6 := Classical.byContradiction (fun t => c18 h h17 t)
  have h19 : ¬ p true 3 4 := fun t => c659 h h14 _x23 h15 h18 t h16
  have h20 : ¬ p true 0 1 := fun t => c293 h _x23 t _x31 h4 h18 h15
  have h21 : p false 0 6 := Classical.byContradiction (fun t => c18247 h t h18 _x23 h1 h4 h8 h14 h6 h12 _x13 _x19 _x31)
  have h22 : ¬ p false 2 3 := fun t => c154 h h21 h12 h7 t _x13 h9
  have h23 : ¬ p false 0 3 := fun t => c226 h h21 t h7 h0 _x13 h9
  have h24 : p true 2 3 := Classical.byContradiction (fun t => c12 h h22 t)
  have h25 : p true 0 3 := Classical.byContradiction (fun t => c3 h h23 t)
  have h26 : ¬ p true 1 6 := fun t => c18171 h h14 h24 h18 t h12 h2 h15 _x31
  have h27 : ¬ p true 2 4 := fun t => c641 h h25 _x23 t h16 h11 h18
  have h28 : ¬ p true 1 2 := fun t => c317 h h25 _x23 t _x31 h11 h18
  exact c1305 h h20 h28 h6 h26 h1 h27 h19 h8
theorem c18249 (_x13 : p false 2 4) (_x16 : p false 3 4) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c18200 h t _x16 _x19 _x31)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h4 : p false 0 1 := Classical.byContradiction (fun t => c18221 h t _x13 _x16 _x19 _x31)
  have h5 : ¬ p true 1 3 := fun t => c18223 h t _x13 _x16 _x19 _x31
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h5)
  have h7 : ¬ p false 0 5 := fun t => c38 h t h4 h6 _x16 _x13 h1
  have h8 : p true 0 5 := Classical.byContradiction (fun t => c5 h h7 t)
  have h9 : ¬ p true 4 6 := fun t => c18242 h t _x13 _x16 _x19 _x31
  have h10 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h9)
  have h11 : ¬ p false 5 6 := fun t => c776 h h6 h0 h1 t h10 _x16
  have h12 : p true 5 6 := Classical.byContradiction (fun t => c21 h h11 t)
  have h13 : ¬ p false 3 5 := fun t => c18243 h t _x13 _x16 _x19 _x31
  have h14 : ¬ p true 0 4 := fun t => c18245 h t _x13 _x16 _x19 _x31
  have h15 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h14)
  have h16 : ¬ p true 0 2 := fun t => c18248 h t _x13 _x16 _x19 _x31
  have h17 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h16)
  have h18 : ¬ p false 0 3 := fun t => c17407 h h14 t h17
  have h19 : ¬ p false 0 6 := fun t => c190 h t h17 h0 h6 _x16 h10
  have h20 : ¬ p false 2 6 := fun t => c160 h h17 h4 h6 _x16 h10 t
  have h21 : ¬ p false 3 6 := fun t => c164 h h17 h4 h6 t h10 _x13
  have h22 : ¬ p false 1 5 := fun t => c98 h h15 h17 h1 t h6 _x16
  have h23 : p true 0 3 := Classical.byContradiction (fun t => c3 h h18 t)
  have h24 : p true 0 6 := Classical.byContradiction (fun t => c6 h h19 t)
  have h25 : p true 3 6 := Classical.byContradiction (fun t => c18 h h21 t)
  have h26 : p false 1 6 := Classical.byContradiction (fun t => c1876 h h7 h22 h13 _x19 h19 t h20 h21)
  have h27 : ¬ p true 1 2 := fun t => c369 h h8 h23 h25 h2 t _x31
  have h28 : ¬ p true 2 4 := fun t => c699 h h8 h23 h25 h2 t h3
  have h29 : ¬ p false 2 3 := fun t => c188 h h17 h4 h26 h10 _x16 t
  have h30 : p true 2 3 := Classical.byContradiction (fun t => c12 h h29 t)
  have h31 : ¬ p true 1 6 := fun t => c18171 h h8 h30 h25 t h4 h15 h2 _x31
  have h32 : ¬ p true 0 1 := fun t => c295 h h23 t _x31 h12 h2 h30
  have h33 : ¬ p true 3 4 := fun t => c741 h h24 h8 h3 t h30 h2
  exact c1305 h h32 h27 h5 h31 h14 h28 h33 h9
theorem c18250 (_x2 : p false 0 2) (_x25 : ¬ p true 0 4) (_x16 : p false 3 4) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c16879 h _x25 t)
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c18200 h t _x16 _x19 _x31)
  have h3 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h4 : ¬ p false 3 5 := fun t => c30 h h3 h1 h0 h2 t _x16
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17 h h4 t)
  have h6 : ¬ p false 2 4 := fun t => c18249 h t _x16 _x19 _x31
  have h7 : p true 2 4 := Classical.byContradiction (fun t => c13 h h6 t)
  have h8 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h9 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h10 : ¬ p false 0 3 := fun t => c17407 h _x25 t _x2
  have h11 : p true 0 3 := Classical.byContradiction (fun t => c3 h h10 t)
  have h12 : ¬ p true 0 6 := fun t => c695 h t h11 h5 h9 h7 h8
  have h13 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h12)
  have h14 : ¬ p true 1 3 := fun t => c11931 h h10 h12 t
  have h15 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h14)
  have h16 : ¬ p false 0 5 := fun t => c138 h t h3 _x16 h15 h0 h2
  have h17 : ¬ p false 4 6 := fun t => c190 h h13 _x2 h0 h15 _x16 t
  have h18 : p true 0 5 := Classical.byContradiction (fun t => c5 h h16 t)
  have h19 : p true 4 6 := Classical.byContradiction (fun t => c20 h h17 t)
  have h20 : ¬ p true 3 6 := fun t => c699 h h18 h11 t h8 h7 h9
  have h21 : p false 3 6 := Classical.byContradiction (fun t => c18225 h _x2 _x25 t h4 h19 h16 h15 h1 h2 _x16 h8 _x19)
  have h22 : ¬ p true 0 2 := fun t => c665 h h11 t h8 h19 h9 h5
  have h23 : ¬ p false 1 6 := fun t => c18148 h h12 h20 h14 h19 t _x25 h7 _x16 _x19 _x31
  have h24 : ¬ p false 5 6 := fun t => c284 h _x2 h1 h15 h21 t h2
  have h25 : ¬ p true 0 1 := fun t => c16646 h _x16 h9 _x2 h18 h21 h13 h15 h3 t
  have h26 : p true 1 6 := Classical.byContradiction (fun t => c11 h h23 t)
  have h27 : p true 5 6 := Classical.byContradiction (fun t => c21 h h24 t)
  exact c18114 h h18 h25 h27 h12 h22 h14 h11 h26 _x25 h7 _x19 _x31
theorem c18251 (_x32 : p true 1 6) (_x6 : p false 0 6) (_x18 : p false 3 6) (_x25 : ¬ p true 0 4) (_x16 : p false 3 4) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c16879 h _x25 t)
  have h3 : ¬ p false 2 6 := fun t => c150 h h1 h2 h0 t _x18 _x16
  have h4 : ¬ p false 0 2 := fun t => c18250 h t _x25 _x16 _x19 _x31
  have h5 : p true 0 2 := Classical.byContradiction (fun t => c2 h h4 t)
  have h6 : p false 2 5 := Classical.byContradiction (fun t => c18200 h t _x16 _x19 _x31)
  have h7 : ¬ p false 3 5 := fun t => c30 h h1 h2 h0 h6 t _x16
  have h8 : p true 3 5 := Classical.byContradiction (fun t => c17 h h7 t)
  have h9 : ¬ p false 2 4 := fun t => c18249 h t _x16 _x19 _x31
  have h10 : p true 2 4 := Classical.byContradiction (fun t => c13 h h9 t)
  have h11 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h12 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h13 : ¬ p true 0 3 := fun t => c341 h t h5 h11 _x32 _x31 h8
  have h14 : ¬ p true 1 3 := fun t => c815 h _x32 t h8 h12 h10 h11
  have h15 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h13)
  have h16 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h14)
  have h17 : ¬ p false 5 6 := fun t => c268 h h15 h2 h0 h6 t _x18
  have h18 : ¬ p false 0 5 := fun t => c138 h t h1 _x16 h16 h0 h6
  have h19 : ¬ p false 4 6 := fun t => c18103 h h18 t h17 h3 h2 h9 h4 _x6 _x16 _x19
  have h20 : p true 0 5 := Classical.byContradiction (fun t => c5 h h18 t)
  have h21 : p true 4 6 := Classical.byContradiction (fun t => c20 h h19 t)
  exact c449 h h20 h5 h10 h21 _x32 _x31
theorem c18252 (_x3 : p false 0 3) (_x12 : ¬ p false 2 3) (_x11 : p false 1 6) (_x15 : ¬ p false 2 6) (_x18 : p false 3 6) (_x2 : ¬ p false 0 2) (_x17 : ¬ p false 3 5) (_x1 : p false 0 1) (_x13 : ¬ p false 2 4) (_x14 : p false 2 5) (_x19 : ¬ p false 4 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 5 6 := fun t => c268 h _x3 _x1 h0 _x14 t _x18
  have h2 : ¬ p false 0 5 := fun t => c366 h t _x3 _x18 _x11 h0 _x14
  exact c1518 h _x2 _x12 _x13 _x15 h2 _x17 _x19 h1
theorem c18253 (_x6 : p false 0 6) (_x18 : p false 3 6) (_x25 : ¬ p true 0 4) (_x16 : p false 3 4) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c16879 h _x25 t)
  have h3 : ¬ p false 2 6 := fun t => c150 h h1 h2 h0 t _x18 _x16
  have h4 : ¬ p false 0 2 := fun t => c18250 h t _x25 _x16 _x19 _x31
  have h5 : p true 0 2 := Classical.byContradiction (fun t => c2 h h4 t)
  have h6 : p false 2 5 := Classical.byContradiction (fun t => c18200 h t _x16 _x19 _x31)
  have h7 : ¬ p false 3 5 := fun t => c30 h h1 h2 h0 h6 t _x16
  have h8 : p true 3 5 := Classical.byContradiction (fun t => c17 h h7 t)
  have h9 : ¬ p false 2 4 := fun t => c18249 h t _x16 _x19 _x31
  have h10 : p true 2 4 := Classical.byContradiction (fun t => c13 h h9 t)
  have h11 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h12 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h13 : ¬ p true 1 6 := fun t => c18251 h t _x6 _x18 _x25 _x16 _x19 _x31
  have h14 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h13)
  have h15 : ¬ p false 2 3 := fun t => c260 h _x6 h1 _x16 t h0 h14
  have h16 : ¬ p false 0 3 := fun t => c18252 h t h15 h14 h3 _x18 h4 h7 h2 h9 h6 _x19
  have h17 : p true 0 3 := Classical.byContradiction (fun t => c3 h h16 t)
  have h18 : ¬ p true 1 3 := fun t => c97 h h17 h5 h10 h12 _x31 t
  have h19 : ¬ p true 4 6 := fun t => c665 h h17 h5 h11 t h12 h8
  have h20 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h18)
  have h21 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h19)
  exact c18139 h h4 h20 h21 h14 h2 h1 h10 _x16 _x19 _x31
theorem c18254 (_x6 : ¬ p false 0 6) (_x25 : ¬ p true 0 4) (_x16 : p false 3 4) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 0 2 := fun t => c18250 h t _x25 _x16 _x19 _x31
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h h1 t)
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c16879 h _x25 t)
  have h4 : p false 2 5 := Classical.byContradiction (fun t => c18200 h t _x16 _x19 _x31)
  have h5 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h6 : ¬ p false 3 5 := fun t => c30 h h5 h3 h0 h4 t _x16
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c17 h h6 t)
  have h8 : ¬ p false 2 4 := fun t => c18249 h t _x16 _x19 _x31
  have h9 : p true 2 4 := Classical.byContradiction (fun t => c13 h h8 t)
  have h10 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h11 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h12 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h13 : ¬ p true 1 3 := fun t => c6727 h h6 _x6 t
  have h14 : ¬ p true 3 6 := fun t => c639 h h12 h2 h9 h11 h7 t
  have h15 : ¬ p true 0 3 := fun t => c695 h h12 t h7 h11 h9 h10
  have h16 : ¬ p true 0 1 := fun t => c411 h h12 t _x31 h11 h9 h10
  have h17 : ¬ p true 1 6 := fun t => c447 h h12 h2 h9 h11 _x31 t
  have h18 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h13)
  have h19 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h17)
  have h20 : ¬ p false 0 5 := fun t => c138 h t h5 _x16 h18 h0 h4
  have h21 : ¬ p false 4 6 := fun t => c18139 h h1 h18 t h19 h3 h5 h9 _x16 _x19 _x31
  have h22 : p true 0 5 := Classical.byContradiction (fun t => c5 h h20 t)
  have h23 : p true 4 6 := Classical.byContradiction (fun t => c20 h h21 t)
  have h24 : ¬ p true 1 4 := fun t => c493 h h12 h22 _x31 t h9 h10
  have h25 : ¬ p true 1 2 := fun t => c491 h h12 h22 _x31 t h9 h23
  have h26 : ¬ p true 3 4 := fun t => c737 h h12 h22 h7 t h9 h10
  have h27 : ¬ p true 2 3 := fun t => c735 h h12 h22 h7 t h9 h23
  exact c1255 h h16 h25 h24 h17 h15 h27 h26 h14
theorem c18255 (_x25 : ¬ p true 0 4) (_x16 : p false 3 4) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 2 4 := fun t => c18249 h t _x16 _x19 _x31
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c13 h h1 t)
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c18200 h t _x16 _x19 _x31)
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h5 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h6 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h7 : p false 0 1 := Classical.byContradiction (fun t => c16879 h _x25 t)
  have h8 : ¬ p false 3 5 := fun t => c30 h h6 h7 h0 h3 t _x16
  have h9 : p true 3 5 := Classical.byContradiction (fun t => c17 h h8 t)
  have h10 : ¬ p false 0 2 := fun t => c18250 h t _x25 _x16 _x19 _x31
  have h11 : p true 0 2 := Classical.byContradiction (fun t => c2 h h10 t)
  have h12 : p false 0 6 := Classical.byContradiction (fun t => c18254 h t _x25 _x16 _x19 _x31)
  have h13 : ¬ p false 3 6 := fun t => c18253 h h12 t _x25 _x16 _x19 _x31
  have h14 : p true 3 6 := Classical.byContradiction (fun t => c18 h h13 t)
  have h15 : ¬ p true 1 3 := fun t => c819 h _x31 t h14 h4 h2 h5
  have h16 : ¬ p true 1 4 := fun t => c833 h _x31 t h2 h4 h14 h9
  have h17 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h15)
  have h18 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h16)
  have h19 : ¬ p false 0 5 := fun t => c138 h t h6 _x16 h17 h0 h3
  have h20 : ¬ p false 2 6 := fun t => c258 h h12 h6 _x16 h17 h0 t
  have h21 : ¬ p false 5 6 := fun t => c466 h h12 h6 h18 h0 h3 t
  have h22 : p true 0 5 := Classical.byContradiction (fun t => c5 h h19 t)
  have h23 : ¬ p false 4 6 := fun t => c18103 h h19 t h21 h20 h7 h1 h10 h12 _x16 _x19
  have h24 : ¬ p true 4 6 := fun t => c643 h h22 h11 h2 t h14 h9
  exact c20 h h23 h24
theorem c18256 (_x24 : p true 0 3) (_x22 : ¬ p true 0 1) (_x41 : p true 4 6) (_x29 : ¬ p true 1 3) (_x39 : p true 3 6) (_x32 : ¬ p true 1 6) (_x23 : p true 0 2) (_x25 : p true 0 4) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x40 : p true 4 5) : False := by
  have h0 : ¬ p true 3 5 := fun t => c661 h _x25 _x23 _x36 _x39 t _x40
  have h1 : ¬ p true 2 5 := fun t => c701 h _x25 _x24 _x39 _x36 t _x40
  have h2 : ¬ p true 0 5 := fun t => c699 h t _x24 _x39 _x36 _x34 _x40
  have h3 : ¬ p true 5 6 := fun t => c641 h _x24 _x23 _x34 _x40 t _x39
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c1355 h _x22 t _x29 _x32 h2 h1 h0 h3)
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c1345 h _x22 _x29 t _x32 h2 h1 h0 h3)
  exact c197 h _x24 _x23 h4 h5 _x41 _x39
theorem c18257 (_x26 : ¬ p true 0 5) (_x28 : ¬ p true 1 2) (_x3 : p false 0 3) (_x22 : ¬ p true 0 1) (_x38 : ¬ p true 3 5) (_x29 : ¬ p true 1 3) (_x32 : ¬ p true 1 6) (_x23 : p true 0 2) (_x25 : p true 0 4) (_x14 : p false 2 5) (_x16 : p false 3 4) (_x36 : p true 2 6) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h2 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h3 : ¬ p false 0 6 := fun t => c364 h t _x3 h1 _x14 h0 h2
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c6 h h3 t)
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h6 : ¬ p false 1 4 := fun t => c122 h h5 _x3 _x16 t h0 _x14
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c9 h h6 t)
  have h8 : ¬ p true 5 6 := fun t => c465 h _x25 _x23 _x36 t _x31 h7
  have h9 : ¬ p true 2 5 := fun t => c471 h h4 _x25 h7 _x31 t _x36
  exact c1355 h _x22 _x28 _x29 _x32 _x26 h9 _x38 h8
theorem c18258 (_x39 : p true 3 6) (_x23 : p true 0 2) (_x16 : p false 3 4) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h3 : p true 0 4 := Classical.byContradiction (fun t => c18255 h t _x16 _x19 _x31)
  have h4 : ¬ p true 1 6 := fun t => c461 h h3 _x23 h2 t _x31 h1
  have h5 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h4)
  have h6 : ¬ p false 2 4 := fun t => c18249 h t _x16 _x19 _x31
  have h7 : p true 2 4 := Classical.byContradiction (fun t => c13 h h6 t)
  have h8 : p false 2 5 := Classical.byContradiction (fun t => c18200 h t _x16 _x19 _x31)
  have h9 : ¬ p true 1 3 := fun t => c819 h _x31 t _x39 h2 h7 h1
  have h10 : ¬ p true 3 5 := fun t => c661 h h3 _x23 h2 _x39 t h1
  have h11 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h10)
  have h12 : ¬ p false 4 6 := fun t => c766 h h5 h0 h8 h11 _x16 t
  have h13 : p true 4 6 := Classical.byContradiction (fun t => c20 h h12 t)
  have h14 : ¬ p true 0 1 := fun t => c413 h _x23 t _x31 h1 h13 h2
  have h15 : ¬ p true 0 3 := fun t => c18256 h t h14 h13 h9 _x39 h4 _x23 h3 h7 h2 h1
  have h16 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h15)
  have h17 : ¬ p false 0 6 := fun t => c364 h t h16 h11 h8 h0 h5
  have h18 : p true 0 6 := Classical.byContradiction (fun t => c6 h h17 t)
  have h19 : ¬ p true 1 2 := fun t => c483 h h18 h3 h1 _x31 t h2
  have h20 : p true 0 5 := Classical.byContradiction (fun t => c18257 h t h19 h16 h14 h10 h9 h4 _x23 h3 h8 _x16 h2 _x31)
  have h21 : ¬ p true 1 4 := fun t => c493 h h18 h20 _x31 t h7 h2
  have h22 : ¬ p true 3 4 := fun t => c659 h h20 _x23 h2 _x39 t h1
  have h23 : ¬ p true 2 3 := fun t => c631 h h20 _x23 t _x39 h13 h1
  exact c1256 h h14 h19 h21 h4 h15 h23 h22 h10
theorem c18259 (_x26 : p true 0 5) (_x27 : p true 0 6) (_x38 : ¬ p true 3 5) (_x41 : p true 4 6) (_x23 : p true 0 2) (_x16 : p false 3 4) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c18255 h t _x16 _x19 _x31)
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h4 : ¬ p true 1 2 := fun t => c483 h _x27 h2 h3 _x31 t h1
  have h5 : ¬ p true 0 1 := fun t => c413 h _x23 t _x31 h3 _x41 h1
  have h6 : ¬ p true 3 6 := fun t => c18258 h t _x23 _x16 _x19 _x31
  have h7 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h6)
  have h8 : ¬ p true 1 6 := fun t => c461 h h2 _x23 h1 t _x31 h3
  have h9 : ¬ p false 2 4 := fun t => c18249 h t _x16 _x19 _x31
  have h10 : p true 2 4 := Classical.byContradiction (fun t => c13 h h9 t)
  have h11 : p false 2 5 := Classical.byContradiction (fun t => c18200 h t _x16 _x19 _x31)
  have h12 : ¬ p true 1 4 := fun t => c493 h _x27 _x26 _x31 t h10 h1
  have h13 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h12)
  have h14 : p true 0 3 := Classical.byContradiction (fun t => c18086 h h6 _x41 t _x26 _x38 h12 h4 h5 _x27 h8 h2 h1 h3)
  have h15 : ¬ p false 5 6 := fun t => c774 h h13 h0 h11 t h7 _x16
  have h16 : ¬ p true 2 3 := fun t => c679 h _x26 h14 t h1 _x41 h3
  have h17 : p true 5 6 := Classical.byContradiction (fun t => c21 h h15 t)
  have h18 : p true 3 4 := Classical.byContradiction (fun t => c1252 h h5 h4 h12 h8 h16 t _x38 h6)
  exact c685 h _x26 h14 h18 h10 h1 h17
theorem c18260 (_x38 : ¬ p true 3 5) (_x41 : p true 4 6) (_x29 : ¬ p true 1 3) (_x1 : p false 0 1) (_x23 : p true 0 2) (_x16 : p false 3 4) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h3 : ¬ p true 0 1 := fun t => c413 h _x23 t _x31 h2 _x41 h1
  have h4 : ¬ p true 3 6 := fun t => c18258 h t _x23 _x16 _x19 _x31
  have h5 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h4)
  have h6 : p true 0 4 := Classical.byContradiction (fun t => c18255 h t _x16 _x19 _x31)
  have h7 : ¬ p true 1 6 := fun t => c461 h h6 _x23 h1 t _x31 h2
  have h8 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h7)
  have h9 : p false 2 5 := Classical.byContradiction (fun t => c18200 h t _x16 _x19 _x31)
  have h10 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h11 : ¬ p false 0 6 := fun t => c266 h t _x1 h0 h9 h10 h5
  have h12 : p true 0 6 := Classical.byContradiction (fun t => c6 h h11 t)
  have h13 : ¬ p true 1 2 := fun t => c483 h h12 h6 h2 _x31 t h1
  have h14 : ¬ p true 0 5 := fun t => c18259 h t h12 _x38 _x41 _x23 _x16 _x19 _x31
  have h15 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h14)
  have h16 : ¬ p false 0 3 := fun t => c18257 h h14 h13 t h3 _x38 _x29 h7 _x23 h6 h9 _x16 h1 _x31
  have h17 : ¬ p false 2 3 := fun t => c302 h h15 _x1 h8 h5 t h9
  have h18 : p true 0 3 := Classical.byContradiction (fun t => c3 h h16 t)
  have h19 : p true 2 3 := Classical.byContradiction (fun t => c12 h h17 t)
  have h20 : ¬ p true 5 6 := fun t => c14300 h h5 h9 h8 _x1 h18 h15 h6 t h1 _x16
  have h21 : ¬ p true 2 5 := fun t => c675 h h12 h18 h19 t h2 _x41
  exact c1355 h h3 h13 _x29 h7 h14 h21 _x38 h20
theorem c18261 (_x41 : p true 4 6) (_x29 : ¬ p true 1 3) (_x1 : p false 0 1) (_x23 : p true 0 2) (_x16 : p false 3 4) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 3 6 := fun t => c18258 h t _x23 _x16 _x19 _x31
  have h2 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h1)
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h5 : p true 0 4 := Classical.byContradiction (fun t => c18255 h t _x16 _x19 _x31)
  have h6 : ¬ p true 1 6 := fun t => c461 h h5 _x23 h4 t _x31 h3
  have h7 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h6)
  have h8 : p false 2 5 := Classical.byContradiction (fun t => c18200 h t _x16 _x19 _x31)
  have h9 : p true 3 5 := Classical.byContradiction (fun t => c18260 h t _x41 _x29 _x1 _x23 _x16 _x19 _x31)
  have h10 : ¬ p true 0 3 := fun t => c665 h t _x23 h4 _x41 h3 h9
  have h11 : ¬ p true 0 5 := fun t => c18235 h _x23 h5 h1 h9 _x41 t _x19 _x31
  have h12 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h10)
  have h13 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h11)
  exact c366 h h13 h12 h2 h7 h0 h8
theorem c18262 (_x29 : ¬ p true 1 3) (_x1 : p false 0 1) (_x2 : ¬ p false 0 2) (_x16 : p false 3 4) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h2 : ¬ p true 3 6 := fun t => c18258 h t h1 _x16 _x19 _x31
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h5 : p true 0 4 := Classical.byContradiction (fun t => c18255 h t _x16 _x19 _x31)
  have h6 : ¬ p true 1 6 := fun t => c461 h h5 h1 h4 t _x31 h3
  have h7 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h6)
  have h8 : ¬ p false 2 4 := fun t => c18249 h t _x16 _x19 _x31
  have h9 : p true 2 4 := Classical.byContradiction (fun t => c13 h h8 t)
  have h10 : p false 2 5 := Classical.byContradiction (fun t => c18200 h t _x16 _x19 _x31)
  have h11 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h12 : ¬ p true 4 6 := fun t => c18261 h t _x29 _x1 h1 _x16 _x19 _x31
  have h13 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h12)
  have h14 : ¬ p false 5 6 := fun t => c776 h h11 h0 h10 t h13 _x16
  have h15 : ¬ p false 3 5 := fun t => c766 h h7 h0 h10 t _x16 h13
  have h16 : p true 5 6 := Classical.byContradiction (fun t => c21 h h14 t)
  have h17 : p true 3 5 := Classical.byContradiction (fun t => c17 h h15 t)
  have h18 : ¬ p true 0 1 := fun t => c415 h h5 t _x31 h16 h4 h9
  have h19 : ¬ p true 0 3 := fun t => c697 h h5 t h17 h16 h4 h9
  have h20 : ¬ p true 1 4 := fun t => c465 h h5 h1 h4 h16 _x31 t
  have h21 : ¬ p true 3 4 := fun t => c667 h h5 h1 h4 h16 h17 t
  have h22 : p true 0 6 := Classical.byContradiction (fun t => c18105 h h19 h17 _x2 t h1 _x29 h5 h9 _x16 _x19 _x31)
  have h23 : ¬ p true 1 2 := fun t => c483 h h22 h5 h3 _x31 t h4
  have h24 : ¬ p true 2 3 := fun t => c725 h h22 h5 h3 h17 t h4
  exact c1255 h h18 h23 h20 h6 h19 h24 h21 h2
theorem c18263 (_x29 : p true 1 3) (_x18 : p false 3 6) (_x11 : p false 1 6) (_x23 : p true 0 2) (_x34 : p true 2 4) (_x14 : p false 2 5) (_x40 : p true 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h2 : ¬ p true 0 3 := fun t => c97 h t _x23 _x34 _x40 _x31 _x29
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h4 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h2)
  exact c366 h h3 h4 _x18 _x11 h0 _x14
theorem c18264 (_x2 : ¬ p false 0 2) (_x16 : p false 3 4) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c18255 h t _x16 _x19 _x31)
  have h2 : ¬ p false 2 4 := fun t => c18249 h t _x16 _x19 _x31
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c13 h h2 t)
  have h4 : p false 2 5 := Classical.byContradiction (fun t => c18200 h t _x16 _x19 _x31)
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h6 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h7 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h8 : ¬ p true 1 6 := fun t => c461 h h1 h7 h5 t _x31 h6
  have h9 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h8)
  have h10 : ¬ p true 3 6 := fun t => c18258 h t h7 _x16 _x19 _x31
  have h11 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h10)
  have h12 : ¬ p true 1 3 := fun t => c18263 h t h11 h9 h7 h3 h4 h6 _x31
  have h13 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h12)
  have h14 : ¬ p false 0 1 := fun t => c18262 h h12 t _x2 _x16 _x19 _x31
  have h15 : p true 0 1 := Classical.byContradiction (fun t => c1 h h14 t)
  have h16 : ¬ p true 4 6 := fun t => c413 h h7 h15 _x31 h6 t h5
  have h17 : ¬ p true 5 6 := fun t => c415 h h1 h15 _x31 t h5 h3
  have h18 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h16)
  have h19 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h17)
  exact c776 h h13 h0 h4 h19 h18 _x16
theorem c18265 (_x22 : p true 0 1) (_x23 : p true 0 2) (_x16 : p false 3 4) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c18200 h t _x16 _x19 _x31)
  have h3 : ¬ p false 2 4 := fun t => c18249 h t _x16 _x19 _x31
  have h4 : p true 2 4 := Classical.byContradiction (fun t => c13 h h3 t)
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h6 : p true 0 4 := Classical.byContradiction (fun t => c18255 h t _x16 _x19 _x31)
  have h7 : ¬ p true 1 6 := fun t => c461 h h6 _x23 h5 t _x31 h1
  have h8 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h7)
  have h9 : ¬ p true 3 6 := fun t => c18258 h t _x23 _x16 _x19 _x31
  have h10 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h9)
  have h11 : ¬ p true 1 3 := fun t => c18263 h t h10 h8 _x23 h4 h2 h1 _x31
  have h12 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h11)
  have h13 : p false 0 2 := Classical.byContradiction (fun t => c18264 h t _x16 _x19 _x31)
  have h14 : ¬ p true 0 6 := fun t => c411 h t _x22 _x31 h1 h4 h5
  have h15 : ¬ p true 4 6 := fun t => c413 h _x23 _x22 _x31 h1 t h5
  have h16 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h14)
  have h17 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h15)
  exact c190 h h16 h13 h0 h12 _x16 h17
theorem c18266 (_x23 : p true 0 2) (_x16 : p false 3 4) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c18264 h t _x16 _x19 _x31)
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c18255 h t _x16 _x19 _x31)
  have h3 : ¬ p false 2 4 := fun t => c18249 h t _x16 _x19 _x31
  have h4 : p true 2 4 := Classical.byContradiction (fun t => c13 h h3 t)
  have h5 : p false 2 5 := Classical.byContradiction (fun t => c18200 h t _x16 _x19 _x31)
  have h6 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h7 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h8 : ¬ p true 1 6 := fun t => c461 h h2 _x23 h6 t _x31 h7
  have h9 : ¬ p true 3 6 := fun t => c18258 h t _x23 _x16 _x19 _x31
  have h10 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h8)
  have h11 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h9)
  have h12 : ¬ p true 1 3 := fun t => c18263 h t h11 h10 _x23 h4 h5 h7 _x31
  have h13 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h12)
  have h14 : ¬ p true 0 1 := fun t => c18265 h t _x23 _x16 _x19 _x31
  have h15 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h14)
  have h16 : ¬ p true 4 6 := fun t => c18261 h t h12 h15 _x23 _x16 _x19 _x31
  have h17 : ¬ p false 3 5 := fun t => c304 h h1 h15 h10 h11 t h5
  have h18 : ¬ p false 5 6 := fun t => c284 h h1 h15 h13 h11 t h5
  have h19 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h16)
  have h20 : p true 3 5 := Classical.byContradiction (fun t => c17 h h17 t)
  have h21 : p true 5 6 := Classical.byContradiction (fun t => c21 h h18 t)
  have h22 : ¬ p false 0 3 := fun t => c200 h t h1 h0 h10 h19 _x16
  have h23 : ¬ p true 0 3 := fun t => c697 h h2 t h20 h21 h6 h4
  exact c3 h h22 h23
theorem c18267 (_x11 : p false 1 6) (_x42 : p true 5 6) (_x20 : p false 4 6) (_x2 : p false 0 2) (_x25 : p true 0 4) (_x34 : p true 2 4) (_x14 : p false 2 5) (_x16 : p false 3 4) (_x36 : p true 2 6) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 3 5 := fun t => c766 h _x11 h0 _x14 t _x16 _x20
  have h2 : ¬ p false 0 3 := fun t => c200 h t _x2 h0 _x11 _x20 _x16
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h h1 t)
  have h4 : p true 0 3 := Classical.byContradiction (fun t => c3 h h2 t)
  exact c697 h _x25 h4 h3 _x42 _x36 _x34
theorem c18268 (_x8 : p false 1 3) (_x20 : p false 4 6) (_x1 : p false 0 1) (_x16 : p false 3 4) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c18264 h t _x16 _x19 _x31)
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c18255 h t _x16 _x19 _x31)
  have h3 : ¬ p false 2 4 := fun t => c18249 h t _x16 _x19 _x31
  have h4 : p true 2 4 := Classical.byContradiction (fun t => c13 h h3 t)
  have h5 : p false 2 5 := Classical.byContradiction (fun t => c18200 h t _x16 _x19 _x31)
  have h6 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h7 : ¬ p false 5 6 := fun t => c776 h _x8 h0 h5 t _x20 _x16
  have h8 : ¬ p false 0 6 := fun t => c190 h t h1 h0 _x8 _x16 _x20
  have h9 : ¬ p false 2 6 := fun t => c160 h h1 _x1 _x8 _x16 _x20 t
  have h10 : p true 5 6 := Classical.byContradiction (fun t => c21 h h7 t)
  have h11 : ¬ p false 1 6 := fun t => c18267 h t h10 _x20 h1 h2 h4 h5 _x16 h6
  have h12 : p true 1 6 := Classical.byContradiction (fun t => c11 h h11 t)
  have h13 : ¬ p true 0 5 := fun t => c481 h t h2 h4 h6 h12 _x31
  have h14 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h13)
  have h15 : ¬ p false 0 4 := fun t => c138 h h14 t _x16 _x8 h0 h5
  have h16 : p false 1 4 := Classical.byContradiction (fun t => c1830 h h15 t h3 _x19 h8 h11 h9 h7)
  have h17 : ¬ p false 3 5 := fun t => c52 h h1 _x1 h16 _x16 t h5
  have h18 : ¬ p false 0 3 := fun t => c122 h h14 t _x16 h16 h0 h5
  have h19 : p true 3 5 := Classical.byContradiction (fun t => c17 h h17 t)
  have h20 : p true 0 3 := Classical.byContradiction (fun t => c3 h h18 t)
  exact c697 h h2 h20 h19 h10 h6 h4
theorem c18269 (_x11 : ¬ p false 1 6) (_x18 : p false 3 6) (_x29 : p true 1 3) (_x20 : p false 4 6) (_x1 : p false 0 1) (_x2 : p false 0 2) (_x25 : p true 0 4) (_x13 : ¬ p false 2 4) (_x14 : p false 2 5) (_x16 : p false 3 4) (_x36 : p true 2 6) (_x19 : ¬ p false 4 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h4 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h5 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h6 : ¬ p true 3 5 := fun t => c815 h h5 _x29 t h4 h3 _x36
  have h7 : ¬ p true 0 3 := fun t => c233 h _x25 t _x29 h5 _x36 h3
  have h8 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h6)
  have h9 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h7)
  have h10 : ¬ p false 0 4 := fun t => c30 h t _x1 h0 _x14 h8 _x16
  have h11 : ¬ p false 1 4 := fun t => c768 h t h0 _x14 h8 _x18 _x20
  have h12 : ¬ p false 0 6 := fun t => c266 h t _x1 h0 _x14 h8 _x18
  have h13 : ¬ p false 2 6 := fun t => c662 h h2 _x2 t _x20 _x16 h8
  have h14 : ¬ p false 5 6 := fun t => c268 h h9 _x1 h0 _x14 t _x18
  exact c1830 h h10 h11 _x13 _x19 h12 _x11 h13 h14
theorem c18270 (_x20 : p false 4 6) (_x1 : p false 0 1) (_x16 : p false 3 4) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c18264 h t _x16 _x19 _x31)
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c18255 h t _x16 _x19 _x31)
  have h3 : ¬ p false 2 4 := fun t => c18249 h t _x16 _x19 _x31
  have h4 : p true 2 4 := Classical.byContradiction (fun t => c13 h h3 t)
  have h5 : p false 2 5 := Classical.byContradiction (fun t => c18200 h t _x16 _x19 _x31)
  have h6 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h7 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h8 : ¬ p false 1 3 := fun t => c18268 h t _x20 _x1 _x16 _x19 _x31
  have h9 : p true 1 3 := Classical.byContradiction (fun t => c8 h h8 t)
  have h10 : ¬ p true 3 6 := fun t => c819 h _x31 h9 t h6 h4 h7
  have h11 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h10)
  have h12 : p false 1 6 := Classical.byContradiction (fun t => c18269 h t h11 h9 _x20 _x1 h1 h2 h3 h5 _x16 h6 _x19)
  have h13 : ¬ p false 3 5 := fun t => c766 h h12 h0 h5 t _x16 _x20
  have h14 : ¬ p false 2 3 := fun t => c188 h h1 _x1 h12 _x20 _x16 t
  have h15 : p true 3 5 := Classical.byContradiction (fun t => c17 h h13 t)
  have h16 : p true 0 6 := Classical.byContradiction (fun t => c11418 h h13 t h9)
  have h17 : p true 2 3 := Classical.byContradiction (fun t => c12 h h14 t)
  exact c725 h h16 h2 h7 h15 h17 h6
theorem c18271 (_x29 : p true 1 3) (_x17 : ¬ p false 3 5) (_x16 : p false 3 4) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c18264 h t _x16 _x19 _x31)
  have h2 : ¬ p false 2 4 := fun t => c18249 h t _x16 _x19 _x31
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c13 h h2 t)
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h5 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h6 : ¬ p true 3 6 := fun t => c819 h _x31 _x29 t h4 h3 h5
  have h7 : p false 1 4 := Classical.byContradiction (fun t => c13058 h t h2 _x29 _x17)
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h9 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h6)
  exact c194 h h8 h1 h0 h7 _x16 h9
theorem c18272 (_x39 : ¬ p true 3 6) (_x8 : p false 1 3) (_x17 : ¬ p false 3 5) (_x38 : p true 3 5) (_x11 : p false 1 6) (_x20 : ¬ p false 4 6) (_x1 : p false 0 1) (_x2 : p false 0 2) (_x25 : p true 0 4) (_x13 : ¬ p false 2 4) (_x14 : p false 2 5) (_x16 : p false 3 4) (_x36 : p true 2 6) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h4 : ¬ p false 5 6 := fun t => c284 h _x2 _x1 _x8 h3 t _x14
  have h5 : ¬ p false 0 4 := fun t => c198 h t _x2 h0 _x11 h3 _x16
  have h6 : p true 5 6 := Classical.byContradiction (fun t => c21 h h4 t)
  have h7 : ¬ p true 0 1 := fun t => c415 h _x25 t _x31 h6 _x36 h2
  have h8 : ¬ p true 0 3 := fun t => c697 h _x25 t _x38 h6 _x36 h2
  have h9 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h8)
  have h10 : ¬ p false 0 5 := fun t => c366 h t h9 h3 _x11 h0 _x14
  have h11 : ¬ p false 1 5 := fun t => c332 h h9 _x2 _x14 t _x11 h3
  have h12 : p true 0 5 := Classical.byContradiction (fun t => c5 h h10 t)
  have h13 : p false 1 4 := Classical.byContradiction (fun t => c1779 h h5 t _x13 _x20 h10 h11 _x17 h4)
  have h14 : ¬ p true 1 6 := fun t => c481 h h12 _x25 h2 _x36 t _x31
  have h15 : ¬ p true 1 2 := fun t => c489 h h12 _x25 h1 _x36 t _x31
  have h16 : ¬ p false 0 6 := fun t => c194 h t _x2 h0 h13 _x16 h3
  have h17 : p true 0 6 := Classical.byContradiction (fun t => c6 h h16 t)
  have h18 : ¬ p true 1 4 := fun t => c493 h h17 h12 _x31 t h2 _x36
  have h19 : ¬ p true 3 4 := fun t => c737 h h17 h12 _x38 t h2 _x36
  exact c8147 h h8 h18 h14 h19 h7 h15 _x36 _x39 _x25 h1 h12
theorem c18273 (_x17 : ¬ p false 3 5) (_x38 : p true 3 5) (_x11 : p false 1 6) (_x1 : p false 0 1) (_x16 : p false 3 4) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 4 6 := fun t => c18270 h t _x1 _x16 _x19 _x31
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c18264 h t _x16 _x19 _x31)
  have h3 : p true 0 4 := Classical.byContradiction (fun t => c18255 h t _x16 _x19 _x31)
  have h4 : ¬ p false 2 4 := fun t => c18249 h t _x16 _x19 _x31
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c13 h h4 t)
  have h6 : p false 2 5 := Classical.byContradiction (fun t => c18200 h t _x16 _x19 _x31)
  have h7 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h8 : ¬ p true 1 3 := fun t => c18271 h t _x17 _x16 _x19 _x31
  have h9 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h8)
  have h10 : p true 3 6 := Classical.byContradiction (fun t => c18272 h t h9 _x17 _x38 _x11 h1 _x1 h2 h3 h4 h6 _x16 h7 _x31)
  have h11 : ¬ p true 0 5 := fun t => c713 h t h3 h5 h7 h10 _x38
  have h12 : ¬ p true 1 4 := fun t => c833 h _x31 t h5 h7 h10 _x38
  have h13 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h11)
  have h14 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h12)
  have h15 : ¬ p false 0 4 := fun t => c138 h h13 t _x16 h9 h0 h6
  have h16 : ¬ p false 0 3 := fun t => c122 h h13 t _x16 h14 h0 h6
  have h17 : ¬ p false 2 3 := fun t => c50 h h13 _x1 h14 _x16 t h6
  have h18 : p true 0 3 := Classical.byContradiction (fun t => c3 h h16 t)
  have h19 : p false 3 6 := Classical.byContradiction (fun t => c1618 h h16 h17 _x17 t h15 h4 _x19 h1)
  have h20 : ¬ p false 5 6 := fun t => c11290 h h19 _x11 h17 h6 h1 h15 t h2 _x19 h0 _x17 h4 h13
  have h21 : ¬ p true 5 6 := fun t => c697 h h3 h18 _x38 t h7 h5
  exact c21 h h20 h21
theorem c18274 (_x38 : p true 3 5) (_x11 : p false 1 6) (_x1 : p false 0 1) (_x16 : p false 3 4) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 0 2 := Classical.byContradiction (fun t => c18264 h t _x16 _x19 _x31)
  have h1 : ¬ p false 2 4 := fun t => c18249 h t _x16 _x19 _x31
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c13 h h1 t)
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c18200 h t _x16 _x19 _x31)
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h5 : p false 3 5 := Classical.byContradiction (fun t => c18273 h t _x38 _x11 _x1 _x16 _x19 _x31)
  have h6 : ¬ p false 1 4 := fun t => c52 h h0 _x1 t _x16 h5 h3
  have h7 : ¬ p false 3 6 := fun t => c304 h h0 _x1 _x11 t h5 h3
  have h8 : p true 1 4 := Classical.byContradiction (fun t => c9 h h6 t)
  have h9 : p true 3 6 := Classical.byContradiction (fun t => c18 h h7 t)
  exact c833 h _x31 h8 h2 h4 h9 _x38
theorem c18275 (_x11 : p false 1 6) (_x1 : p false 0 1) (_x16 : p false 3 4) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c18264 h t _x16 _x19 _x31)
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c18255 h t _x16 _x19 _x31)
  have h3 : ¬ p false 2 4 := fun t => c18249 h t _x16 _x19 _x31
  have h4 : p true 2 4 := Classical.byContradiction (fun t => c13 h h3 t)
  have h5 : p false 2 5 := Classical.byContradiction (fun t => c18200 h t _x16 _x19 _x31)
  have h6 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h7 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h8 : ¬ p true 3 5 := fun t => c18274 h t _x11 _x1 _x16 _x19 _x31
  have h9 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h8)
  have h10 : ¬ p false 0 4 := fun t => c30 h t _x1 h0 h5 h9 _x16
  have h11 : ¬ p false 1 4 := fun t => c52 h h1 _x1 t _x16 h9 h5
  have h12 : ¬ p false 3 6 := fun t => c304 h h1 _x1 _x11 t h9 h5
  have h13 : p true 1 4 := Classical.byContradiction (fun t => c9 h h11 t)
  have h14 : p true 3 6 := Classical.byContradiction (fun t => c18 h h12 t)
  have h15 : ¬ p true 1 3 := fun t => c819 h _x31 t h14 h6 h4 h7
  have h16 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h15)
  have h17 : ¬ p false 0 6 := fun t => c334 h t h1 h5 h9 h16 _x11
  have h18 : p true 0 6 := Classical.byContradiction (fun t => c6 h h17 t)
  have h19 : ¬ p true 1 2 := fun t => c483 h h18 h2 h7 _x31 t h6
  have h20 : ¬ p true 0 1 := fun t => c411 h h18 t _x31 h7 h4 h6
  have h21 : ¬ p true 0 5 := fun t => c493 h h18 t _x31 h13 h4 h6
  have h22 : ¬ p true 2 5 := fun t => c471 h h18 h2 h13 _x31 t h6
  have h23 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h21)
  have h24 : ¬ p false 2 6 := fun t => c338 h h23 h1 t _x11 h16 h9
  have h25 : p false 5 6 := Classical.byContradiction (fun t => c1828 h h10 h11 h3 _x19 h17 h24 h12 t)
  have h26 : ¬ p false 0 3 := fun t => c336 h t h1 h5 h25 _x11 h16
  have h27 : p true 0 3 := Classical.byContradiction (fun t => c3 h h26 t)
  have h28 : ¬ p true 1 6 := fun t => c581 h h2 h27 h14 t _x31 h7
  have h29 : ¬ p true 5 6 := fun t => c585 h h2 h27 h14 t _x31 h13
  exact c1355 h h20 h19 h15 h28 h21 h22 h8 h29
theorem c18276 (_x21 : p false 5 6) (_x18 : ¬ p false 3 6) (_x12 : p false 2 3) (_x3 : p false 0 3) (_x8 : p false 1 3) (_x9 : ¬ p false 1 4) (_x4 : ¬ p false 0 4) (_x17 : p false 3 5) (_x11 : ¬ p false 1 6) (_x1 : p false 0 1) (_x13 : ¬ p false 2 4) (_x14 : p false 2 5) (_x19 : ¬ p false 4 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 0 6 := fun t => c274 h t _x1 _x8 _x12 _x14 _x21
  have h2 : ¬ p false 2 6 := fun t => c272 h _x3 _x1 h0 t _x21 _x17
  exact c1831 h _x4 _x9 _x13 _x19 h1 _x11 h2 _x18
theorem c18277 (_x18 : ¬ p false 3 6) (_x12 : p false 2 3) (_x3 : p false 0 3) (_x8 : p false 1 3) (_x9 : ¬ p false 1 4) (_x4 : ¬ p false 0 4) (_x17 : p false 3 5) (_x5 : p false 0 5) (_x11 : ¬ p false 1 6) (_x1 : p false 0 1) (_x13 : ¬ p false 2 4) (_x14 : p false 2 5) (_x19 : ¬ p false 4 5) : False := by
  have h0 : ¬ p false 5 6 := fun t => c18276 h t _x18 _x12 _x3 _x8 _x9 _x4 _x17 _x11 _x1 _x13 _x14 _x19
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c1827 h _x4 _x9 _x13 _x19 _x11 t _x18 h0)
  exact c17829 h _x5 _x9 _x3 _x4 h0 _x17 _x1 _x14 _x8 h1 _x19
theorem c18278 (_x39 : p true 3 6) (_x17 : p false 3 5) (_x1 : p false 0 1) (_x16 : p false 3 4) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c18264 h t _x16 _x19 _x31)
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c18200 h t _x16 _x19 _x31)
  have h3 : ¬ p false 1 4 := fun t => c52 h h1 _x1 t _x16 _x17 h2
  have h4 : ¬ p false 0 4 := fun t => c30 h t _x1 h0 h2 _x17 _x16
  have h5 : ¬ p false 2 4 := fun t => c18249 h t _x16 _x19 _x31
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c13 h h5 t)
  have h7 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h8 : p true 0 4 := Classical.byContradiction (fun t => c18255 h t _x16 _x19 _x31)
  have h9 : ¬ p false 1 6 := fun t => c18275 h t _x1 _x16 _x19 _x31
  have h10 : p true 1 6 := Classical.byContradiction (fun t => c11 h h9 t)
  have h11 : ¬ p true 0 5 := fun t => c481 h t h8 h6 h7 h10 _x31
  have h12 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h11)
  have h13 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h14 : ¬ p true 1 3 := fun t => c819 h _x31 t _x39 h7 h6 h13
  have h15 : ¬ p true 0 3 := fun t => c581 h h8 t _x39 h10 _x31 h13
  have h16 : ¬ p true 2 3 := fun t => c859 h h10 _x31 h13 h6 t _x39
  have h17 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h14)
  have h18 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h15)
  have h19 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h16)
  have h20 : p false 3 6 := Classical.byContradiction (fun t => c18277 h t h19 h18 h17 h3 h4 _x17 h12 h9 _x1 h5 h2 _x19)
  have h21 : ¬ p false 5 6 := fun t => c284 h h1 _x1 h17 h20 t h2
  have h22 : ¬ p false 2 6 := fun t => c282 h h12 _x1 h17 h20 t h2
  have h23 : ¬ p false 0 6 := fun t => c374 h t h12 h2 h0 h17 h20
  exact c17295 h h3 h12 h5 h18 h21 _x19 h2 h22 h23 h4
theorem c18279 (_x17 : p false 3 5) (_x1 : p false 0 1) (_x16 : p false 3 4) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 2 4 := fun t => c18249 h t _x16 _x19 _x31
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c13 h h1 t)
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c18255 h t _x16 _x19 _x31)
  have h5 : ¬ p false 1 6 := fun t => c18275 h t _x1 _x16 _x19 _x31
  have h6 : p true 1 6 := Classical.byContradiction (fun t => c11 h h5 t)
  have h7 : ¬ p true 0 5 := fun t => c481 h t h4 h2 h3 h6 _x31
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h7)
  have h9 : ¬ p false 4 6 := fun t => c18270 h t _x1 _x16 _x19 _x31
  have h10 : p true 4 6 := Classical.byContradiction (fun t => c20 h h9 t)
  have h11 : p false 0 2 := Classical.byContradiction (fun t => c18264 h t _x16 _x19 _x31)
  have h12 : p false 2 5 := Classical.byContradiction (fun t => c18200 h t _x16 _x19 _x31)
  have h13 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h14 : ¬ p false 0 4 := fun t => c30 h t _x1 h0 h12 _x17 _x16
  have h15 : ¬ p false 1 4 := fun t => c52 h h11 _x1 t _x16 _x17 h12
  have h16 : ¬ p true 3 6 := fun t => c18278 h t _x17 _x1 _x16 _x19 _x31
  have h17 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h16)
  have h18 : ¬ p false 0 6 := fun t => c266 h t _x1 h0 h12 _x17 h17
  have h19 : ¬ p false 2 6 := fun t => c270 h h8 _x1 h0 t h17 _x17
  have h20 : p false 5 6 := Classical.byContradiction (fun t => c1830 h h14 h15 h1 _x19 h18 h5 h19 t)
  have h21 : ¬ p false 1 3 := fun t => c312 h h8 h11 h0 t h17 h20
  have h22 : ¬ p false 2 3 := fun t => c264 h h8 _x1 h0 t h17 h20
  have h23 : p true 1 3 := Classical.byContradiction (fun t => c8 h h21 t)
  have h24 : p true 2 3 := Classical.byContradiction (fun t => c12 h h22 t)
  exact c799 h _x31 h23 h24 h3 h10 h13
theorem c18280 (_x1 : p false 0 1) (_x16 : p false 3 4) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c18264 h t _x16 _x19 _x31)
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c18255 h t _x16 _x19 _x31)
  have h3 : ¬ p false 2 4 := fun t => c18249 h t _x16 _x19 _x31
  have h4 : p true 2 4 := Classical.byContradiction (fun t => c13 h h3 t)
  have h5 : p false 2 5 := Classical.byContradiction (fun t => c18200 h t _x16 _x19 _x31)
  have h6 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h7 : ¬ p false 4 6 := fun t => c18270 h t _x1 _x16 _x19 _x31
  have h8 : p true 4 6 := Classical.byContradiction (fun t => c20 h h7 t)
  have h9 : ¬ p false 1 6 := fun t => c18275 h t _x1 _x16 _x19 _x31
  have h10 : p true 1 6 := Classical.byContradiction (fun t => c11 h h9 t)
  have h11 : ¬ p true 0 5 := fun t => c481 h t h2 h4 h6 h10 _x31
  have h12 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h11)
  have h13 : ¬ p false 3 5 := fun t => c18279 h t _x1 _x16 _x19 _x31
  have h14 : p true 3 5 := Classical.byContradiction (fun t => c17 h h13 t)
  have h15 : ¬ p true 1 3 := fun t => c18271 h t h13 _x16 _x19 _x31
  have h16 : ¬ p true 0 3 := fun t => c573 h h2 t h14 _x31 h10 h8
  have h17 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h15)
  have h18 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h16)
  have h19 : ¬ p false 0 4 := fun t => c138 h h12 t _x16 h17 h0 h5
  have h20 : ¬ p false 1 4 := fun t => c122 h h12 h18 _x16 t h0 h5
  have h21 : p true 1 4 := Classical.byContradiction (fun t => c9 h h20 t)
  have h22 : ¬ p true 3 6 := fun t => c833 h _x31 h21 h4 h6 t h14
  have h23 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h22)
  have h24 : ¬ p false 5 6 := fun t => c284 h h1 _x1 h17 h23 t h5
  have h25 : ¬ p false 2 6 := fun t => c282 h h12 _x1 h17 h23 t h5
  have h26 : ¬ p false 0 6 := fun t => c374 h t h12 h5 h0 h17 h23
  exact c17295 h h20 h12 h3 h18 h24 _x19 h5 h25 h26 h19
theorem c18281 (_x17 : ¬ p false 3 5) (_x16 : p false 3 4) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h2 : ¬ p false 2 4 := fun t => c18249 h t _x16 _x19 _x31
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c13 h h2 t)
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c18255 h t _x16 _x19 _x31)
  have h5 : ¬ p false 0 1 := fun t => c18280 h t _x16 _x19 _x31
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h h5 t)
  have h7 : ¬ p true 5 6 := fun t => c415 h h4 h6 _x31 t h1 h3
  have h8 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h7)
  have h9 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h10 : ¬ p true 0 6 := fun t => c411 h t h6 _x31 h9 h3 h1
  have h11 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h10)
  have h12 : ¬ p true 0 2 := fun t => c18266 h t _x16 _x19 _x31
  have h13 : p false 2 5 := Classical.byContradiction (fun t => c18200 h t _x16 _x19 _x31)
  have h14 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h15 : ¬ p true 1 3 := fun t => c18271 h t _x17 _x16 _x19 _x31
  have h16 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h15)
  have h17 : ¬ p false 4 6 := fun t => c776 h h16 h0 h13 h8 t _x16
  have h18 : ¬ p false 0 3 := fun t => c346 h h11 t h16 h0 h13 h8
  have h19 : p true 4 6 := Classical.byContradiction (fun t => c20 h h17 t)
  have h20 : p true 0 3 := Classical.byContradiction (fun t => c3 h h18 t)
  have h21 : ¬ p true 2 5 := fun t => c409 h h4 h6 _x31 t h1 h19
  have h22 : ¬ p true 3 6 := fun t => c529 h h4 h6 _x31 h14 t h19
  have h23 : ¬ p true 1 2 := fun t => c127 h h4 h20 h14 _x31 t h3
  have h24 : p true 1 6 := Classical.byContradiction (fun t => c6925 h h23 h7 h10 h22 _x31 h6 h12 h20 h9 h21 t)
  exact c573 h h4 h20 h14 _x31 h24 h19
theorem c18282 (_x16 : p false 3 4) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c18200 h t _x16 _x19 _x31)
  have h4 : ¬ p false 2 4 := fun t => c18249 h t _x16 _x19 _x31
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c13 h h4 t)
  have h6 : p true 0 4 := Classical.byContradiction (fun t => c18255 h t _x16 _x19 _x31)
  have h7 : p false 0 2 := Classical.byContradiction (fun t => c18264 h t _x16 _x19 _x31)
  have h8 : ¬ p false 0 1 := fun t => c18280 h t _x16 _x19 _x31
  have h9 : p true 0 1 := Classical.byContradiction (fun t => c1 h h8 t)
  have h10 : ¬ p true 0 6 := fun t => c411 h t h9 _x31 h2 h5 h1
  have h11 : ¬ p true 5 6 := fun t => c415 h h6 h9 _x31 t h1 h5
  have h12 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h10)
  have h13 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h11)
  have h14 : p false 3 5 := Classical.byContradiction (fun t => c18281 h t _x16 _x19 _x31)
  have h15 : ¬ p false 4 6 := fun t => c646 h h12 h7 h3 h14 _x16 t
  have h16 : ¬ p false 1 3 := fun t => c310 h h12 h7 h0 t h14 h13
  have h17 : p true 4 6 := Classical.byContradiction (fun t => c20 h h15 t)
  have h18 : p true 1 3 := Classical.byContradiction (fun t => c8 h h16 t)
  have h19 : ¬ p true 0 5 := fun t => c10284 h t h18
  have h20 : ¬ p true 3 6 := fun t => c819 h _x31 h18 t h1 h5 h2
  have h21 : ¬ p true 2 3 := fun t => c799 h _x31 h18 t h1 h17 h2
  have h22 : p false 0 3 := Classical.byContradiction (fun t => c11931 h t h10 h18)
  have h23 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h19)
  have h24 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h20)
  have h25 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h21)
  have h26 : ¬ p false 1 5 := fun t => c354 h h12 h22 h25 h0 t h13
  have h27 : ¬ p false 0 4 := fun t => c654 h t h7 h3 h13 h24 _x16
  exact c7507 h h16 h8 h27 h15 h25 h22 h26 h23 _x19 h13 h4
theorem c18283 (_x41 : p true 4 6) (_x18 : p false 3 6) (_x6 : p false 0 6) (_x21 : p false 5 6) (_x8 : ¬ p false 1 3) (_x14 : p false 2 5) (_x17 : p false 3 5) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 0 1 := fun t => c266 h _x6 t h0 _x14 _x17 _x18
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h h1 t)
  have h3 : p true 1 3 := Classical.byContradiction (fun t => c8 h _x8 t)
  have h4 : ¬ p true 0 5 := fun t => c10284 h t h3
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h4)
  have h6 : ¬ p false 3 4 := fun t => c18282 h t _x19 _x31
  have h7 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h8 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h9 : ¬ p true 0 2 := fun t => c413 h t h2 _x31 h8 _x41 h7
  have h10 : ¬ p true 2 3 := fun t => c799 h _x31 h3 t h7 _x41 h8
  have h11 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h9)
  have h12 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h10)
  have h13 : ¬ p false 1 6 := fun t => c318 h h5 h11 h0 t _x18 _x17
  have h14 : ¬ p false 1 5 := fun t => c314 h _x6 h11 h0 t _x17 _x18
  have h15 : ¬ p false 2 4 := fun t => c13077 h t h11 h5 _x6 _x14 _x17 h0 _x18
  exact c17403 h h6 h12 _x21 h13 h1 _x8 h14 h15 _x17 h11 _x19
theorem c18284 (_x2 : p false 0 2) (_x20 : p false 4 6) (_x18 : p false 3 6) (_x6 : p false 0 6) (_x8 : ¬ p false 1 3) (_x14 : p false 2 5) (_x17 : p false 3 5) (_x16 : ¬ p false 3 4) (_x19 : ¬ p false 4 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 0 1 := fun t => c266 h _x6 t h0 _x14 _x17 _x18
  have h2 : p true 1 3 := Classical.byContradiction (fun t => c8 h _x8 t)
  have h3 : ¬ p true 0 5 := fun t => c10284 h t h2
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h5 : ¬ p false 1 6 := fun t => c318 h h4 _x2 h0 t _x18 _x17
  have h6 : ¬ p false 1 5 := fun t => c314 h _x6 _x2 h0 t _x17 _x18
  have h7 : ¬ p false 2 4 := fun t => c13077 h t _x2 h4 _x6 _x14 _x17 h0 _x18
  have h8 : ¬ p false 0 4 := fun t => c648 h t _x2 _x14 _x17 _x18 _x20
  exact c1271 h h1 _x8 h6 h5 h8 h7 _x16 _x19
theorem c18285 (_x18 : p false 3 6) (_x6 : p false 0 6) (_x21 : p false 5 6) (_x8 : ¬ p false 1 3) (_x14 : p false 2 5) (_x17 : p false 3 5) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 1 3 := Classical.byContradiction (fun t => c8 h _x8 t)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t h1
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : ¬ p false 3 4 := fun t => c18282 h t _x19 _x31
  have h5 : p true 3 4 := Classical.byContradiction (fun t => c16 h h4 t)
  have h6 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h7 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h8 : ¬ p false 0 1 := fun t => c266 h _x6 t h0 _x14 _x17 _x18
  have h9 : p true 0 1 := Classical.byContradiction (fun t => c1 h h8 t)
  have h10 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t h8)
  have h11 : ¬ p true 4 6 := fun t => c18283 h t _x18 _x6 _x21 _x8 _x14 _x17 _x19 _x31
  have h12 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h11)
  have h13 : ¬ p false 0 2 := fun t => c18284 h t h12 _x18 _x6 _x8 _x14 _x17 h4 _x19
  have h14 : p true 0 2 := Classical.byContradiction (fun t => c2 h h13 t)
  have h15 : ¬ p true 1 6 := fun t => c461 h h10 h14 h6 t _x31 h7
  have h16 : ¬ p true 2 3 := fun t => c69 h h14 h9 _x31 h7 h5 t
  have h17 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h15)
  have h18 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h16)
  exact c380 h _x6 h3 _x17 h18 h0 h17
theorem c18286 (_x6 : p false 0 6) (_x21 : p false 5 6) (_x8 : ¬ p false 1 3) (_x14 : p false 2 5) (_x17 : p false 3 5) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 1 3 := Classical.byContradiction (fun t => c8 h _x8 t)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h4 : ¬ p false 3 6 := fun t => c18285 h t _x6 _x21 _x8 _x14 _x17 _x19 _x31
  have h5 : p true 3 6 := Classical.byContradiction (fun t => c18 h h4 t)
  have h6 : ¬ p true 2 4 := fun t => c819 h _x31 h1 h5 h2 t h3
  have h7 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h6)
  have h8 : p true 0 6 := Classical.byContradiction (fun t => c10884 h h6 t h1)
  have h9 : ¬ p true 0 4 := fun t => c603 h h8 t h3 _x31 h1 h5
  have h10 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h9)
  have h11 : p false 0 1 := Classical.byContradiction (fun t => c16879 h h9 t)
  have h12 : ¬ p false 4 6 := fun t => c388 h h10 h11 h0 _x14 _x21 t
  have h13 : ¬ p false 2 3 := fun t => c706 h _x6 h10 h7 t _x17 _x21
  have h14 : p true 4 6 := Classical.byContradiction (fun t => c20 h h12 t)
  have h15 : p true 2 3 := Classical.byContradiction (fun t => c12 h h13 t)
  exact c799 h _x31 h1 h15 h2 h14 h3
theorem c18287 (_x39 : p true 3 6) (_x27 : p true 0 6) (_x21 : p false 5 6) (_x29 : p true 1 3) (_x14 : p false 2 5) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h2 : ¬ p false 3 4 := fun t => c18282 h t _x19 _x31
  have h3 : p true 3 4 := Classical.byContradiction (fun t => c16 h h2 t)
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h5 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h6 : ¬ p true 2 4 := fun t => c819 h _x31 _x29 _x39 h4 t h5
  have h7 : ¬ p true 1 2 := fun t => c779 h _x31 t h4 _x39 h3 h5
  have h8 : ¬ p true 0 4 := fun t => c603 h _x27 t h5 _x31 _x29 _x39
  have h9 : ¬ p true 0 1 := fun t => c531 h _x27 t _x31 h5 h3 _x39
  have h10 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h6)
  have h11 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h8)
  have h12 : p false 0 1 := Classical.byContradiction (fun t => c16879 h h8 t)
  have h13 : ¬ p false 4 6 := fun t => c388 h h11 h12 h0 _x14 _x21 t
  have h14 : p true 4 6 := Classical.byContradiction (fun t => c20 h h13 t)
  have h15 : ¬ p true 2 3 := fun t => c799 h _x31 _x29 t h4 h14 h5
  have h16 : ¬ p true 2 5 := fun t => c809 h _x31 _x29 h3 h14 h4 t
  have h17 : ¬ p true 0 3 := fun t => c18206 h _x29 h14 t h10 h5 _x31
  exact c961 h h9 h17 h8 h1 h7 h15 h6 h16
theorem c18288 (_x41 : p true 4 6) (_x21 : p false 5 6) (_x8 : ¬ p false 1 3) (_x14 : p false 2 5) (_x17 : p false 3 5) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 1 3 := Classical.byContradiction (fun t => c8 h _x8 t)
  have h2 : ¬ p false 0 6 := fun t => c18286 h t _x21 _x8 _x14 _x17 _x19 _x31
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c6 h h2 t)
  have h4 : ¬ p true 3 6 := fun t => c18287 h t h3 _x21 h1 _x14 _x19 _x31
  have h5 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h4)
  have h6 : ¬ p true 0 5 := fun t => c10284 h t h1
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h6)
  have h8 : ¬ p false 3 4 := fun t => c18282 h t _x19 _x31
  have h9 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h10 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h11 : ¬ p true 2 3 := fun t => c799 h _x31 h1 t h9 _x41 h10
  have h12 : ¬ p true 0 3 := fun t => c555 h h3 t h1 _x31 h10 _x41
  have h13 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h11)
  have h14 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h12)
  have h15 : ¬ p false 1 6 := fun t => c356 h h7 h14 h13 h0 t _x21
  have h16 : ¬ p false 0 1 := fun t => c264 h h7 t h0 h13 h5 _x21
  have h17 : p true 1 6 := Classical.byContradiction (fun t => c11 h h15 t)
  have h18 : p true 0 1 := Classical.byContradiction (fun t => c1 h h16 t)
  have h19 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t h16)
  have h20 : ¬ p true 0 2 := fun t => c461 h h19 t h9 h17 _x31 h10
  have h21 : ¬ p true 2 4 := fun t => c411 h h3 h18 _x31 h10 t h9
  have h22 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h20)
  have h23 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h21)
  have h24 : ¬ p false 4 6 := fun t => c642 h h7 h22 h23 t h5 _x17
  have h25 : ¬ p false 1 5 := fun t => c316 h h14 h22 h0 t _x21 h5
  exact c17399 h h24 h8 h15 h14 h25 _x8 _x21 _x14 h5 _x19
theorem c18289 (_x1 : ¬ p false 0 1) (_x30 : p true 1 4) (_x41 : ¬ p true 4 6) (_x39 : ¬ p true 3 6) (_x27 : p true 0 6) (_x29 : p true 1 3) (_x17 : p false 3 5) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h1 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : ¬ p false 3 4 := fun t => c18282 h t _x19 _x31
  have h5 : p true 3 4 := Classical.byContradiction (fun t => c16 h h4 t)
  have h6 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h7 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h8 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h9 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h10 : ¬ p true 5 6 := fun t => c503 h _x27 h8 _x29 h5 h7 t
  have h11 : ¬ p true 2 4 := fun t => c411 h _x27 h8 _x31 h7 t h6
  have h12 : ¬ p true 2 5 := fun t => c399 h _x27 h8 _x30 h7 t h6
  have h13 : ¬ p true 2 3 := fun t => c171 h _x27 h8 _x30 h5 t h6
  have h14 : ¬ p true 1 2 := fun t => c483 h _x27 h9 h7 _x31 t h6
  have h15 : p true 1 6 := Classical.byContradiction (fun t => c1587 h h14 h13 h11 h12 t _x39 _x41 h10)
  have h16 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h11)
  have h17 : ¬ p true 0 2 := fun t => c461 h h9 t h6 h15 _x31 h7
  have h18 : ¬ p false 0 2 := fun t => c642 h h3 t h16 h0 h1 _x17
  exact c2 h h18 h17
theorem c18290 (_x21 : p false 5 6) (_x8 : ¬ p false 1 3) (_x14 : p false 2 5) (_x17 : p false 3 5) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 1 3 := Classical.byContradiction (fun t => c8 h _x8 t)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t h1
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h5 : ¬ p false 0 6 := fun t => c18286 h t _x21 _x8 _x14 _x17 _x19 _x31
  have h6 : p true 0 6 := Classical.byContradiction (fun t => c6 h h5 t)
  have h7 : ¬ p true 3 6 := fun t => c18287 h t h6 _x21 h1 _x14 _x19 _x31
  have h8 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h7)
  have h9 : ¬ p true 4 6 := fun t => c18288 h t _x21 _x8 _x14 _x17 _x19 _x31
  have h10 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h9)
  have h11 : ¬ p false 1 4 := fun t => c768 h t h0 _x14 _x17 h8 h10
  have h12 : p true 1 4 := Classical.byContradiction (fun t => c9 h h11 t)
  have h13 : p false 0 1 := Classical.byContradiction (fun t => c18289 h t h12 h9 h7 h6 h1 _x17 _x19 _x31)
  have h14 : ¬ p false 2 4 := fun t => c384 h h3 h13 h0 t h10 _x21
  have h15 : ¬ p false 0 3 := fun t => c268 h t h13 h0 _x14 _x21 h8
  have h16 : p true 2 4 := Classical.byContradiction (fun t => c13 h h14 t)
  have h17 : p true 0 3 := Classical.byContradiction (fun t => c3 h h15 t)
  exact c231 h h6 h17 h1 h12 h16 h4
theorem c18291 (_x8 : ¬ p false 1 3) (_x14 : p false 2 5) (_x17 : p false 3 5) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p false 3 4 := fun t => c18282 h t _x19 _x31
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c16 h h0 t)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h4 : p true 1 3 := Classical.byContradiction (fun t => c8 h _x8 t)
  have h5 : ¬ p true 0 5 := fun t => c10284 h t h4
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h5)
  have h7 : ¬ p false 5 6 := fun t => c18290 h t _x8 _x14 _x17 _x19 _x31
  have h8 : p true 5 6 := Classical.byContradiction (fun t => c21 h h7 t)
  have h9 : ¬ p true 2 4 := fun t => c805 h _x31 h4 h1 t h2 h8
  have h10 : ¬ p true 1 2 := fun t => c789 h h4 t h2 h8 h3 h1
  have h11 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h9)
  have h12 : p true 0 6 := Classical.byContradiction (fun t => c10884 h h9 t h4)
  have h13 : ¬ p true 1 6 := fun t => c13332 h h2 t h9 h8 h1 _x31 h4 h3
  have h14 : ¬ p true 0 1 := fun t => c503 h h12 t h4 h1 h3 h8
  have h15 : ¬ p true 0 4 := fun t => c595 h h12 t h1 h4 _x31 h8
  have h16 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h13)
  have h17 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h14)
  have h18 : ¬ p false 4 6 := fun t => c422 h h6 h17 h16 t h11 _x14
  have h19 : p true 4 6 := Classical.byContradiction (fun t => c20 h h18 t)
  have h20 : ¬ p true 2 3 := fun t => c799 h _x31 h4 t h2 h19 h3
  have h21 : ¬ p true 2 5 := fun t => c809 h _x31 h4 h1 h19 h2 t
  have h22 : ¬ p true 0 3 := fun t => c555 h h12 t h4 _x31 h3 h19
  exact c3219 h h14 h15 h22 h20 _x31 h10 h9 h1 h19 h21 h4
theorem c18292 (_x29 : p true 1 3) (_x25 : p true 0 4) (_x13 : p false 2 4) (_x42 : p true 5 6) (_x37 : p true 3 4) (_x31 : p true 1 5) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c11192 h _x13 t _x29)
  exact c595 h h0 _x25 _x37 _x29 _x31 _x42
theorem c18293 (_x11 : p false 1 6) (_x2 : p false 0 2) (_x9 : ¬ p false 1 4) (_x15 : ¬ p false 2 6) (_x3 : p false 0 3) (_x5 : p false 0 5) (_x4 : ¬ p false 0 4) (_x21 : ¬ p false 5 6) (_x8 : p false 1 3) (_x14 : p false 2 5) (_x17 : p false 3 5) (_x16 : ¬ p false 3 4) (_x19 : ¬ p false 4 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 0 6 := fun t => c334 h t _x2 _x14 _x17 _x8 _x11
  have h2 : ¬ p false 3 6 := fun t => c366 h _x5 _x3 t _x11 h0 _x14
  exact c1823 h _x4 _x9 _x16 _x19 h1 _x15 h2 _x21
theorem c18294 (_x3 : p false 0 3) (_x5 : p false 0 5) (_x13 : p false 2 4) (_x21 : ¬ p false 5 6) (_x1 : p false 0 1) (_x14 : p false 2 5) (_x17 : p false 3 5) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c18291 h t _x14 _x17 _x19 _x31)
  have h2 : ¬ p false 0 4 := fun t => c42 h t _x1 h1 _x17 _x14 _x13
  have h3 : p true 0 4 := Classical.byContradiction (fun t => c4 h h2 t)
  have h4 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h5 : ¬ p false 3 4 := fun t => c18282 h t _x19 _x31
  have h6 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h7 : ¬ p false 2 6 := fun t => c17535 h _x3 _x14 _x1 _x17 _x13 h2 _x5 h1 t _x19
  have h8 : ¬ p false 1 4 := fun t => c48 h _x3 _x1 t _x13 _x14 _x17
  have h9 : p true 1 4 := Classical.byContradiction (fun t => c9 h h8 t)
  have h10 : ¬ p true 0 2 := fun t => c465 h h3 t h6 h4 _x31 h9
  have h11 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h10)
  have h12 : ¬ p false 1 6 := fun t => c18293 h t h11 h8 h7 _x3 _x5 h2 _x21 h1 _x14 _x17 h5 _x19
  have h13 : p false 0 6 := Classical.byContradiction (fun t => c1825 h h2 h8 h5 _x19 t h12 h7 _x21)
  have h14 : p false 3 6 := Classical.byContradiction (fun t => c12560 h _x21 h12 _x17 t h7 h5 h8 h2 h11 _x1 h1)
  exact c13077 h _x13 h11 _x5 h13 _x14 _x17 h0 h14
theorem c18295 (_x24 : p true 0 3) (_x34 : ¬ p true 2 4) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x25 : p true 0 4) (_x42 : p true 5 6) (_x41 : p true 4 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p false 3 4 := fun t => c18282 h t _x19 _x31
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c16 h h0 t)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h4 : ¬ p true 2 3 := fun t => c681 h _x25 _x24 t h2 _x42 h3
  have h5 : ¬ p true 1 6 := fun t => c567 h _x27 _x24 h1 h3 _x31 t
  have h6 : ¬ p true 1 4 := fun t => c563 h _x27 _x24 h1 t _x31 _x42
  have h7 : ¬ p true 2 5 := fun t => c687 h _x27 _x24 h1 h3 t h2
  have h8 : ¬ p true 0 2 := fun t => c669 h _x24 t h2 _x42 h3 h1
  have h9 : ¬ p true 0 1 := fun t => c537 h _x24 t _x31 _x42 _x41 h1
  exact c1206 h h9 _x29 h6 h5 h8 h4 _x34 h7
theorem c18296 (_x34 : ¬ p true 2 4) (_x27 : p true 0 6) (_x13 : p false 2 4) (_x21 : ¬ p false 5 6) (_x1 : p false 0 1) (_x41 : p true 4 6) (_x14 : p false 2 5) (_x17 : p false 3 5) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p false 3 4 := fun t => c18282 h t _x19 _x31
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c16 h h0 t)
  have h2 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c18291 h t _x14 _x17 _x19 _x31)
  have h4 : ¬ p false 0 4 := fun t => c42 h t _x1 h3 _x17 _x14 _x13
  have h5 : p true 0 4 := Classical.byContradiction (fun t => c4 h h4 t)
  have h6 : ¬ p true 1 3 := fun t => c18292 h t h5 _x13 h2 h1 _x31
  have h7 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h8 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h9 : ¬ p true 0 3 := fun t => c18295 h t _x34 _x27 h6 h5 h2 _x41 _x19 _x31
  have h10 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h9)
  have h11 : ¬ p false 1 4 := fun t => c48 h h10 _x1 t _x13 _x14 _x17
  have h12 : ¬ p false 0 5 := fun t => c18294 h h10 t _x13 _x21 _x1 _x14 _x17 _x19 _x31
  have h13 : p true 1 4 := Classical.byContradiction (fun t => c9 h h11 t)
  have h14 : p true 0 5 := Classical.byContradiction (fun t => c5 h h12 t)
  have h15 : ¬ p true 0 2 := fun t => c465 h h5 t h7 h2 _x31 h13
  have h16 : ¬ p true 2 5 := fun t => c471 h _x27 h5 h13 _x31 t h7
  have h17 : ¬ p true 3 6 := fun t => c613 h _x27 h14 _x31 h13 h1 t
  have h18 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h15)
  have h19 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h17)
  have h20 : ¬ p true 1 6 := fun t => c17170 h t h17 h13 h16 h6 _x34 h8 _x31 h7 _x27 h5
  have h21 : ¬ p false 1 6 := fun t => c304 h h18 _x1 t h19 _x17 _x14
  exact c11 h h21 h20
theorem c18297 (_x3 : p false 0 3) (_x34 : p true 2 4) (_x27 : p true 0 6) (_x13 : p false 2 4) (_x21 : ¬ p false 5 6) (_x1 : p false 0 1) (_x14 : p false 2 5) (_x17 : p false 3 5) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h1 : ¬ p false 1 4 := fun t => c48 h _x3 _x1 t _x13 _x14 _x17
  have h2 : ¬ p false 0 5 := fun t => c18294 h _x3 t _x13 _x21 _x1 _x14 _x17 _x19 _x31
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c9 h h1 t)
  have h4 : p true 0 5 := Classical.byContradiction (fun t => c5 h h2 t)
  exact c493 h _x27 h4 _x31 h3 _x34 h0
theorem c18298 (_x27 : p true 0 6) (_x13 : p false 2 4) (_x21 : ¬ p false 5 6) (_x1 : p false 0 1) (_x41 : p true 4 6) (_x14 : p false 2 5) (_x17 : p false 3 5) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c18291 h t _x14 _x17 _x19 _x31)
  have h1 : ¬ p false 0 4 := fun t => c42 h t _x1 h0 _x17 _x14 _x13
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c4 h h1 t)
  have h3 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h4 : ¬ p false 3 4 := fun t => c18282 h t _x19 _x31
  have h5 : p true 3 4 := Classical.byContradiction (fun t => c16 h h4 t)
  have h6 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h7 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h8 : p true 2 4 := Classical.byContradiction (fun t => c18296 h t _x27 _x13 _x21 _x1 _x41 _x14 _x17 _x19 _x31)
  have h9 : ¬ p false 0 3 := fun t => c18297 h t h8 _x27 _x13 _x21 _x1 _x14 _x17 _x19 _x31
  have h10 : p true 0 3 := Classical.byContradiction (fun t => c3 h h9 t)
  have h11 : ¬ p true 2 3 := fun t => c681 h h2 h10 t h6 h3 h7
  have h12 : ¬ p true 1 4 := fun t => c563 h _x27 h10 h5 t _x31 h3
  have h13 : ¬ p true 0 5 := fun t => c685 h t h10 h5 h8 h6 h3
  have h14 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h11)
  have h15 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h12)
  have h16 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h13)
  exact c46 h h16 _x1 h15 _x13 h14 _x17
theorem c18299 (_x24 : p true 0 3) (_x39 : p true 3 6) (_x6 : p false 0 6) (_x25 : p true 0 4) (_x42 : p true 5 6) (_x14 : p false 2 5) (_x17 : p false 3 5) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c18291 h t _x14 _x17 _x19 _x31)
  have h1 : ¬ p false 3 4 := fun t => c18282 h t _x19 _x31
  have h2 : p true 3 4 := Classical.byContradiction (fun t => c16 h h1 t)
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h4 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h5 : ¬ p true 0 2 := fun t => c669 h _x24 t h3 _x42 h4 h2
  have h6 : ¬ p true 1 6 := fun t => c581 h _x25 _x24 _x39 t _x31 h4
  have h7 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h5)
  have h8 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h6)
  exact c334 h _x6 h7 _x14 _x17 h0 h8
theorem c18300 (_x13 : p false 2 4) (_x21 : ¬ p false 5 6) (_x1 : p false 0 1) (_x41 : p true 4 6) (_x14 : p false 2 5) (_x17 : p false 3 5) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c18291 h t _x14 _x17 _x19 _x31)
  have h3 : ¬ p false 3 4 := fun t => c18282 h t _x19 _x31
  have h4 : ¬ p false 0 4 := fun t => c42 h t _x1 h2 _x17 _x14 _x13
  have h5 : p true 0 4 := Classical.byContradiction (fun t => c4 h h4 t)
  have h6 : ¬ p true 0 6 := fun t => c18298 h t _x13 _x21 _x1 _x41 _x14 _x17 _x19 _x31
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h6)
  have h8 : ¬ p false 3 6 := fun t => c266 h h7 _x1 h0 _x14 _x17 t
  have h9 : ¬ p false 2 6 := fun t => c278 h h7 _x1 h2 _x17 _x14 t
  have h10 : p true 3 6 := Classical.byContradiction (fun t => c18 h h8 t)
  have h11 : ¬ p true 0 3 := fun t => c18299 h t h10 h7 h5 h1 _x14 _x17 _x19 _x31
  have h12 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h11)
  have h13 : ¬ p false 1 4 := fun t => c48 h h12 _x1 t _x13 _x14 _x17
  have h14 : ¬ p false 1 6 := fun t => c364 h h7 h12 _x17 _x14 h0 t
  exact c1822 h h4 h13 h3 _x19 h14 h9 h8 _x21
theorem c18301 (_x6 : p false 0 6) (_x3 : p false 0 3) (_x13 : ¬ p false 2 4) (_x21 : ¬ p false 5 6) (_x1 : p false 0 1) (_x8 : p false 1 3) (_x14 : p false 2 5) (_x17 : p false 3 5) (_x16 : ¬ p false 3 4) (_x19 : ¬ p false 4 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 3 6 := fun t => c266 h _x6 _x1 h0 _x14 _x17 t
  have h2 : ¬ p false 2 6 := fun t => c278 h _x6 _x1 _x8 _x17 _x14 t
  have h3 : ¬ p false 1 6 := fun t => c364 h _x6 _x3 _x17 _x14 h0 t
  have h4 : p false 1 4 := Classical.byContradiction (fun t => c1812 h t _x13 _x16 _x19 h3 h2 h1 _x21)
  have h5 : p false 0 4 := Classical.byContradiction (fun t => c1817 h t _x13 _x16 _x19 h3 h2 h1 _x21)
  exact c128 h h5 _x3 _x17 _x14 h0 h4
theorem c18302 (_x11 : ¬ p false 1 6) (_x6 : ¬ p false 0 6) (_x3 : p false 0 3) (_x13 : ¬ p false 2 4) (_x21 : ¬ p false 5 6) (_x1 : p false 0 1) (_x8 : p false 1 3) (_x14 : p false 2 5) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h2 : ¬ p false 3 4 := fun t => c18282 h t _x19 _x31
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h4 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h5 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h6 : ¬ p true 0 2 := fun t => c447 h h0 t h1 h4 _x31 h5
  have h7 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h6)
  have h8 : p true 0 4 := Classical.byContradiction (fun t => c17407 h t _x3 h7)
  have h9 : ¬ p false 0 4 := fun t => c4881 h t _x3 _x1 h7
  have h10 : ¬ p true 0 5 := fun t => c481 h t h8 h1 h3 h5 _x31
  have h11 : p false 3 6 := Classical.byContradiction (fun t => c1819 h h9 _x13 h2 _x19 _x6 _x11 t _x21)
  have h12 : p false 2 6 := Classical.byContradiction (fun t => c1820 h h9 _x13 h2 _x19 _x6 _x11 t _x21)
  have h13 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h10)
  exact c282 h h13 _x1 _x8 h11 h12 _x14
theorem c18303 (_x18 : p false 3 6) (_x24 : ¬ p true 0 3) (_x21 : ¬ p false 5 6) (_x1 : p false 0 1) (_x41 : p true 4 6) (_x14 : p false 2 5) (_x17 : p false 3 5) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c18291 h t _x14 _x17 _x19 _x31)
  have h2 : ¬ p false 2 4 := fun t => c18300 h t _x21 _x1 _x41 _x14 _x17 _x19 _x31
  have h3 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h4 : ¬ p false 3 4 := fun t => c18282 h t _x19 _x31
  have h5 : ¬ p false 0 6 := fun t => c18301 h t h3 h2 _x21 _x1 h1 _x14 _x17 h4 _x19
  have h6 : p false 1 6 := Classical.byContradiction (fun t => c18302 h t h5 h3 h2 _x21 _x1 h1 _x14 _x19 _x31)
  have h7 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h8 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h9 : p true 2 4 := Classical.byContradiction (fun t => c13 h h2 t)
  have h10 : p true 0 6 := Classical.byContradiction (fun t => c6 h h5 t)
  have h11 : ¬ p true 0 1 := fun t => c411 h h10 t _x31 h8 h9 h7
  have h12 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h13 : p true 3 4 := Classical.byContradiction (fun t => c16 h h4 t)
  have h14 : ¬ p false 0 2 := fun t => c304 h t _x1 h6 _x18 _x17 _x14
  have h15 : ¬ p false 0 5 := fun t => c366 h t h3 _x18 h6 h0 _x14
  have h16 : p true 0 2 := Classical.byContradiction (fun t => c2 h h14 t)
  have h17 : p true 0 5 := Classical.byContradiction (fun t => c5 h h15 t)
  have h18 : ¬ p true 1 4 := fun t => c443 h h10 h16 h9 t _x31 h12
  have h19 : ¬ p true 1 6 := fun t => c447 h h10 h16 h9 h8 _x31 t
  have h20 : ¬ p true 3 5 := fun t => c635 h h10 h16 h9 h13 t h12
  have h21 : ¬ p true 1 2 := fun t => c435 h h10 h16 t _x31 h8 _x41
  have h22 : ¬ p true 2 3 := fun t => c623 h h10 h16 t h13 h8 h12
  have h23 : ¬ p true 3 6 := fun t => c659 h h17 h16 h7 t h13 h8
  exact c1254 h h11 h21 h18 h19 _x24 h22 h20 h23
theorem c18304 (_x24 : ¬ p true 0 3) (_x21 : ¬ p false 5 6) (_x1 : p false 0 1) (_x41 : p true 4 6) (_x14 : p false 2 5) (_x17 : p false 3 5) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 2 4 := fun t => c18300 h t _x21 _x1 _x41 _x14 _x17 _x19 _x31
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c18291 h t _x14 _x17 _x19 _x31)
  have h3 : ¬ p false 3 4 := fun t => c18282 h t _x19 _x31
  have h4 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h5 : ¬ p false 0 6 := fun t => c18301 h t h4 h1 _x21 _x1 h2 _x14 _x17 h3 _x19
  have h6 : p false 1 6 := Classical.byContradiction (fun t => c18302 h t h5 h4 h1 _x21 _x1 h2 _x14 _x19 _x31)
  have h7 : ¬ p false 2 6 := fun t => c300 h h4 _x1 h6 t _x14 _x17
  have h8 : ¬ p false 3 6 := fun t => c18303 h t _x24 _x21 _x1 _x41 _x14 _x17 _x19 _x31
  have h9 : p false 1 4 := Classical.byContradiction (fun t => c1813 h t h1 h3 _x19 h5 h7 h8 _x21)
  have h10 : p false 0 4 := Classical.byContradiction (fun t => c1818 h t h1 h3 _x19 h5 h7 h8 _x21)
  exact c128 h h10 h4 _x17 _x14 h0 h9
theorem c18305 (_x11 : p false 1 6) (_x5 : p false 0 5) (_x2 : p false 0 2) (_x13 : ¬ p false 2 4) (_x21 : ¬ p false 5 6) (_x8 : p false 1 3) (_x14 : p false 2 5) (_x17 : p false 3 5) (_x16 : ¬ p false 3 4) (_x19 : ¬ p false 4 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 0 6 := fun t => c334 h t _x2 _x14 _x17 _x8 _x11
  have h2 : ¬ p false 2 6 := fun t => c338 h _x5 _x2 t _x11 _x8 _x17
  have h3 : ¬ p false 3 6 := fun t => c318 h _x5 _x2 h0 _x11 t _x17
  have h4 : p false 1 4 := Classical.byContradiction (fun t => c1813 h t _x13 _x16 _x19 h1 h2 h3 _x21)
  have h5 : p false 0 4 := Classical.byContradiction (fun t => c1818 h t _x13 _x16 _x19 h1 h2 h3 _x21)
  exact c102 h h5 _x2 _x14 _x17 _x8 h4
theorem c18306 (_x21 : ¬ p false 5 6) (_x1 : p false 0 1) (_x41 : p true 4 6) (_x14 : p false 2 5) (_x17 : p false 3 5) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c18291 h t _x14 _x17 _x19 _x31)
  have h2 : ¬ p false 3 4 := fun t => c18282 h t _x19 _x31
  have h3 : p true 3 4 := Classical.byContradiction (fun t => c16 h h2 t)
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h5 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h6 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h7 : ¬ p false 2 4 := fun t => c18300 h t _x21 _x1 _x41 _x14 _x17 _x19 _x31
  have h8 : p true 2 4 := Classical.byContradiction (fun t => c13 h h7 t)
  have h9 : p true 0 3 := Classical.byContradiction (fun t => c18304 h t _x21 _x1 _x41 _x14 _x17 _x19 _x31)
  have h10 : ¬ p true 0 2 := fun t => c669 h h9 t h4 h6 h5 h3
  have h11 : ¬ p true 0 5 := fun t => c685 h t h9 h3 h8 h4 h6
  have h12 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h10)
  have h13 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h11)
  have h14 : ¬ p false 1 6 := fun t => c18305 h t h13 h12 h7 _x21 h1 _x14 _x17 h2 _x19
  have h15 : p true 1 6 := Classical.byContradiction (fun t => c11 h h14 t)
  have h16 : ¬ p true 2 3 := fun t => c861 h h15 _x31 h5 h3 t h4
  have h17 : ¬ p true 0 6 := fun t => c567 h t h9 h3 h5 _x31 h15
  have h18 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h16)
  have h19 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h17)
  have h20 : ¬ p false 3 6 := fun t => c266 h h19 _x1 h0 _x14 _x17 t
  have h21 : ¬ p false 2 6 := fun t => c278 h h19 _x1 h1 _x17 _x14 t
  have h22 : p false 0 4 := Classical.byContradiction (fun t => c1817 h t h7 h2 _x19 h14 h21 h20 _x21)
  exact c11918 h h18 h21 _x1 h2 h22 h20 h0 _x17 h7 h19 h13
theorem c18307 (_x4 : p false 0 4) (_x15 : ¬ p false 2 6) (_x18 : ¬ p false 3 6) (_x3 : p false 0 3) (_x6 : ¬ p false 0 6) (_x11 : ¬ p false 1 6) (_x1 : p false 0 1) (_x8 : p false 1 3) (_x14 : p false 2 5) (_x17 : p false 3 5) (_x16 : ¬ p false 3 4) (_x19 : ¬ p false 4 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 2 4 := fun t => c42 h _x4 _x1 _x8 _x17 _x14 t
  have h2 : ¬ p false 1 4 := fun t => c128 h _x4 _x3 _x17 _x14 h0 t
  exact c1816 h h2 h1 _x16 _x19 _x6 _x11 _x15 _x18
end A5.SevenCert
