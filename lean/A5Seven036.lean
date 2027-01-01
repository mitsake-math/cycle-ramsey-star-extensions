import A5Seven035
namespace A5.SevenCert
variable {p : Coloring} (h : Bad p)
include h
theorem c8109 (_x2 : p false 0 2) (_x7 : ¬ p false 1 2) (_x11 : p false 1 6) (_x36 : ¬ p true 2 6) (_x25 : p true 0 4) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c8105 h t _x36 _x25 _x31 _x41 _x26 _x29)
  have h2 : ¬ p true 3 6 := fun t => c609 h _x26 _x25 _x41 t _x29 _x31
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h2)
  have h4 : ¬ p false 3 4 := fun t => c8107 h t _x2 h0 _x11 _x36 _x25 _x31 _x41 _x26 _x29
  have h5 : p true 3 4 := Classical.byContradiction (fun t => c16 h h4 t)
  have h6 : ¬ p true 0 6 := fun t => c611 h t _x26 _x31 _x29 h5 _x41
  have h7 : ¬ p true 2 5 := fun t => c139 h _x26 _x25 h5 _x29 h0 t
  have h8 : ¬ p true 2 3 := fun t => c141 h _x26 _x25 h5 t h0 _x31
  have h9 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h6)
  have h10 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h7)
  have h11 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h8)
  have h12 : ¬ p false 4 5 := fun t => c454 h h9 _x2 h10 t h1 _x11
  have h13 : ¬ p false 0 4 := fun t => c208 h t _x2 h11 h3 _x11 h1
  have h14 : ¬ p true 3 5 := fun t => c8108 h t _x2 h0 _x11 _x36 _x25 _x31 _x41 _x26 _x29
  have h15 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h14)
  have h16 : ¬ p false 0 1 := fun t => c304 h _x2 t _x11 h3 h15 h10
  have h17 : ¬ p false 1 3 := fun t => c334 h h9 _x2 h10 h15 t _x11
  have h18 : ¬ p false 1 5 := fun t => c326 h h9 _x2 h11 h15 t _x11
  have h19 : ¬ p false 2 4 := fun t => c830 h _x11 h1 t h10 h15 h3
  exact c1286 h h16 _x7 h17 h18 h13 h19 h4 h12
theorem c8110 (_x14 : p false 2 5) (_x17 : p false 3 5) (_x23 : p true 0 2) (_x11 : p false 1 6) (_x9 : p false 1 4) (_x15 : p false 2 6) (_x18 : p false 3 6) (_x31 : p true 1 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 3 4 := fun t => c838 h _x11 _x9 t _x17 _x14 _x15
  have h1 : ¬ p false 2 4 := fun t => c830 h _x11 _x9 t _x14 _x17 _x18
  have h2 : p true 3 4 := Classical.byContradiction (fun t => c16 h h0 t)
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c13 h h1 t)
  exact c95 h _x26 _x23 h3 h2 _x29 _x31
theorem c8111 (_x34 : p true 2 4) (_x38 : ¬ p true 3 5) (_x35 : p true 2 5) (_x42 : ¬ p true 5 6) (_x28 : p true 1 2) (_x36 : ¬ p true 2 6) (_x25 : p true 0 4) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 3 4 := fun t => c139 h _x26 _x25 t _x29 _x28 _x35
  have h1 : ¬ p true 1 6 := fun t => c487 h _x26 _x25 _x41 t _x28 _x35
  have h2 : ¬ p true 2 3 := fun t => c137 h _x26 _x25 _x34 t _x29 _x31
  have h3 : ¬ p true 0 3 := fun t => c113 h _x25 t _x29 _x31 _x35 _x34
  have h4 : ¬ p true 0 6 := fun t => c491 h t _x26 _x31 _x28 _x34 _x41
  exact c1745 h h3 h2 h0 _x38 h4 h1 _x36 _x42
theorem c8112 (_x34 : ¬ p true 2 4) (_x37 : ¬ p true 3 4) (_x32 : ¬ p true 1 6) (_x17 : p false 3 5) (_x42 : ¬ p true 5 6) (_x23 : p true 0 2) (_x11 : p false 1 6) (_x9 : p false 1 4) (_x36 : ¬ p true 2 6) (_x39 : ¬ p true 3 6) (_x25 : p true 0 4) (_x31 : p true 1 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h2 : ¬ p false 2 5 := fun t => c8110 h t _x17 _x23 _x11 _x9 h1 h0 _x31 _x26 _x29
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h h2 t)
  have h4 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h5 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h6 : ¬ p false 2 3 := fun t => c826 h _x11 _x9 h5 t _x17 h4
  have h7 : p true 2 3 := Classical.byContradiction (fun t => c12 h h6 t)
  have h8 : ¬ p true 4 5 := fun t => c85 h _x25 _x23 h7 _x29 _x31 t
  have h9 : ¬ p true 1 4 := fun t => c133 h _x26 _x25 t _x29 h7 h3
  exact c1837 h h9 _x34 _x37 h8 _x32 _x36 _x39 _x42
theorem c8113 (_x17 : p false 3 5) (_x7 : ¬ p false 1 2) (_x11 : p false 1 6) (_x36 : ¬ p true 2 6) (_x25 : p true 0 4) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : ¬ p false 0 2 := fun t => c8109 h t _x7 _x11 _x36 _x25 _x31 _x41 _x26 _x29
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h h1 t)
  have h3 : ¬ p true 5 6 := fun t => c437 h _x25 h2 h0 _x31 t _x41
  have h4 : p false 1 4 := Classical.byContradiction (fun t => c8105 h t _x36 _x25 _x31 _x41 _x26 _x29)
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h6 : ¬ p true 3 6 := fun t => c609 h _x26 _x25 _x41 t _x29 _x31
  have h7 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h6)
  have h8 : ¬ p false 2 5 := fun t => c8110 h t _x17 h2 _x11 h4 h5 h7 _x31 _x26 _x29
  have h9 : p true 2 5 := Classical.byContradiction (fun t => c14 h h8 t)
  have h10 : ¬ p true 1 6 := fun t => c487 h _x26 _x25 _x41 t h0 h9
  have h11 : ¬ p true 3 4 := fun t => c139 h _x26 _x25 t _x29 h0 h9
  have h12 : p true 2 4 := Classical.byContradiction (fun t => c8112 h t h11 h10 _x17 h3 h2 _x11 h4 _x36 h6 _x25 _x31 _x26 _x29)
  have h13 : ¬ p true 3 5 := fun t => c135 h _x26 _x25 h12 h0 _x29 t
  exact c8111 h h12 h13 h9 h3 h0 _x36 _x25 _x31 _x41 _x26 _x29
theorem c8114 (_x7 : ¬ p false 1 2) (_x11 : p false 1 6) (_x36 : ¬ p true 2 6) (_x25 : p true 0 4) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 3 6 := fun t => c609 h _x26 _x25 _x41 t _x29 _x31
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : ¬ p false 0 2 := fun t => c8109 h t _x7 _x11 _x36 _x25 _x31 _x41 _x26 _x29
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c2 h h2 t)
  have h4 : ¬ p true 5 6 := fun t => c437 h _x25 h3 h1 _x31 t _x41
  have h5 : ¬ p false 3 5 := fun t => c8113 h t _x7 _x11 _x36 _x25 _x31 _x41 _x26 _x29
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h h5 t)
  have h7 : ¬ p true 1 6 := fun t => c607 h _x26 _x25 _x41 t _x29 h6
  have h8 : ¬ p true 2 4 := fun t => c135 h _x26 _x25 t h1 _x29 h6
  have h9 : ¬ p true 3 4 := fun t => c79 h _x25 h3 h1 _x31 h6 t
  have h10 : ¬ p true 4 5 := fun t => c73 h _x25 h3 h1 _x29 h6 t
  have h11 : ¬ p true 1 4 := fun t => c8100 h h6 h3 _x7 t _x25 _x41 _x26 _x29
  exact c1837 h h11 h8 h9 h10 h7 _x36 h0 h4
theorem c8116 (_x38 : p true 3 5) (_x23 : p true 0 2) (_x34 : ¬ p true 2 4) (_x37 : ¬ p true 3 4) (_x36 : ¬ p true 2 6) (_x25 : p true 0 4) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 3 6 := fun t => c609 h _x26 _x25 _x41 t _x29 _x31
  have h1 : ¬ p true 1 6 := fun t => c607 h _x26 _x25 _x41 t _x29 _x38
  have h2 : ¬ p false 2 3 := fun t => c5792 h t _x29 _x38 _x23
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c12 h h2 t)
  have h4 : ¬ p true 1 4 := fun t => c89 h _x25 _x23 h3 _x38 _x31 t
  have h5 : ¬ p true 4 5 := fun t => c85 h _x25 _x23 h3 _x29 _x31 t
  have h6 : ¬ p true 5 6 := fun t => c629 h _x25 _x23 h3 _x38 t _x41
  exact c1837 h h4 _x34 _x37 h5 h1 _x36 h0 h6
theorem c8117 (_x23 : p true 0 2) (_x34 : ¬ p true 2 4) (_x37 : ¬ p true 3 4) (_x11 : p false 1 6) (_x36 : ¬ p true 2 6) (_x25 : p true 0 4) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h2 : p false 1 2 := Classical.byContradiction (fun t => c8114 h t _x11 _x36 _x25 _x31 _x41 _x26 _x29)
  have h3 : p false 1 4 := Classical.byContradiction (fun t => c8105 h t _x36 _x25 _x31 _x41 _x26 _x29)
  have h4 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h5 : ¬ p true 3 6 := fun t => c609 h _x26 _x25 _x41 t _x29 _x31
  have h6 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h5)
  have h7 : ¬ p true 3 5 := fun t => c8116 h t _x23 _x34 _x37 _x36 _x25 _x31 _x41 _x26 _x29
  have h8 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h7)
  have h9 : ¬ p false 5 6 := fun t => c786 h h3 h2 h4 t h8 h1
  have h10 : ¬ p false 2 5 := fun t => c8110 h t h8 _x23 _x11 h3 h4 h6 _x31 _x26 _x29
  have h11 : ¬ p false 4 5 := fun t => c780 h h3 h2 h4 h6 h8 t
  have h12 : ¬ p false 1 5 := fun t => c832 h t h3 h0 h4 h6 h8
  have h13 : p true 5 6 := Classical.byContradiction (fun t => c21 h h9 t)
  have h14 : ¬ p true 0 3 := fun t => c557 h _x25 t _x29 _x31 h13 _x41
  have h15 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h14)
  have h16 : ¬ p false 0 4 := fun t => c248 h t h15 h6 h4 h2 h3
  have h17 : ¬ p false 0 6 := fun t => c244 h t h15 h1 h0 h2 _x11
  have h18 : ¬ p false 0 1 := fun t => c180 h h15 t _x11 h4 h0 h1
  have h19 : ¬ p false 0 2 := fun t => c220 h h15 t h4 _x11 h3 h1
  exact c1074 h h18 h19 h16 h17 h12 h10 h11 h9
theorem c8118 (_x2 : p false 0 2) (_x16 : p false 3 4) (_x7 : p false 1 2) (_x11 : p false 1 6) (_x9 : p false 1 4) (_x15 : p false 2 6) (_x18 : p false 3 6) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 0 6 := fun t => c194 h t _x2 _x7 _x9 _x16 _x18
  have h1 : ¬ p false 0 3 := fun t => c220 h t _x2 _x15 _x11 _x9 _x16
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c6 h h0 t)
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t h0 _x29)
  have h4 : p true 0 3 := Classical.byContradiction (fun t => c3 h h1 t)
  have h5 : ¬ p true 4 5 := fun t => c555 h h2 h4 _x29 _x31 t _x41
  have h6 : ¬ p false 4 5 := fun t => c780 h _x9 _x7 _x15 _x18 h3 t
  exact c19 h h6 h5
theorem c8119 (_x37 : ¬ p true 3 4) (_x11 : p false 1 6) (_x36 : ¬ p true 2 6) (_x25 : p true 0 4) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c8114 h t _x11 _x36 _x25 _x31 _x41 _x26 _x29)
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c8105 h t _x36 _x25 _x31 _x41 _x26 _x29)
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h3 : ¬ p true 3 6 := fun t => c609 h _x26 _x25 _x41 t _x29 _x31
  have h4 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h3)
  have h5 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h6 : ¬ p false 0 2 := fun t => c8118 h t h5 h0 _x11 h1 h2 h4 _x31 _x41 _x29
  have h7 : p true 0 2 := Classical.byContradiction (fun t => c2 h h6 t)
  have h8 : p true 2 4 := Classical.byContradiction (fun t => c8117 h h7 t _x37 _x11 _x36 _x25 _x31 _x41 _x26 _x29)
  have h9 : ¬ p true 1 6 := fun t => c449 h _x26 h7 h8 _x41 t _x31
  have h10 : ¬ p true 2 3 := fun t => c137 h _x26 _x25 h8 t _x29 _x31
  have h11 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h10)
  have h12 : ¬ p true 3 5 := fun t => c5792 h h11 _x29 t h7
  have h13 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h12)
  have h14 : ¬ p false 5 6 := fun t => c786 h h1 h0 h2 t h13 h5
  have h15 : ¬ p false 2 5 := fun t => c8110 h t h13 h7 _x11 h1 h2 h4 _x31 _x26 _x29
  have h16 : p true 5 6 := Classical.byContradiction (fun t => c21 h h14 t)
  have h17 : p true 2 5 := Classical.byContradiction (fun t => c14 h h15 t)
  have h18 : ¬ p true 0 3 := fun t => c557 h _x25 t _x29 _x31 h16 _x41
  have h19 : ¬ p true 1 2 := fun t => c437 h _x25 h7 t _x31 h16 _x41
  have h20 : ¬ p true 0 1 := fun t => c417 h h7 t _x31 h16 _x41 h8
  have h21 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h18)
  have h22 : p true 1 4 := Classical.byContradiction (fun t => c1254 h h20 h19 t h9 h18 h10 h12 h3)
  have h23 : ¬ p false 0 6 := fun t => c242 h t h21 h5 h1 h0 h2
  have h24 : ¬ p true 0 6 := fun t => c451 h t h7 h17 _x31 h22 _x41
  exact c6 h h23 h24
theorem c8120 (_x23 : p true 0 2) (_x37 : p true 3 4) (_x7 : p false 1 2) (_x11 : p false 1 6) (_x9 : p false 1 4) (_x25 : p true 0 4) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 6 := fun t => c611 h t _x26 _x31 _x29 _x37 _x41
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h0)
  have h2 : ¬ p true 3 6 := fun t => c609 h _x26 _x25 _x41 t _x29 _x31
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h2)
  have h4 : ¬ p true 2 5 := fun t => c99 h _x25 _x23 t _x31 _x29 _x37
  have h5 : ¬ p true 2 4 := fun t => c95 h _x26 _x23 t _x37 _x29 _x31
  have h6 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h4)
  have h7 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h5)
  have h8 : ¬ p false 3 5 := fun t => c830 h _x11 _x9 h7 h6 t h3
  have h9 : ¬ p false 0 5 := fun t => c496 h h1 t h6 h7 _x9 _x11
  have h10 : p true 3 5 := Classical.byContradiction (fun t => c17 h h8 t)
  have h11 : ¬ p false 2 3 := fun t => c5792 h t _x29 h10 _x23
  have h12 : ¬ p false 0 4 := fun t => c5827 h t h1 h6 h7 _x11 _x25 _x37 _x29 _x23 h10
  have h13 : p true 2 3 := Classical.byContradiction (fun t => c12 h h11 t)
  have h14 : ¬ p true 5 6 := fun t => c625 h _x26 _x23 h13 _x37 _x41 t
  have h15 : ¬ p true 4 5 := fun t => c85 h _x25 _x23 h13 _x29 _x31 t
  have h16 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h14)
  have h17 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h15)
  have h18 : ¬ p false 3 4 := fun t => c774 h _x9 _x7 h6 h16 h3 t
  have h19 : ¬ p false 0 1 := fun t => c394 h h1 t _x9 h7 h6 h16
  have h20 : ¬ p false 1 3 := fun t => c824 h _x9 t h3 h16 h6 h7
  have h21 : ¬ p false 0 2 := fun t => c454 h h1 t h6 h17 _x9 _x11
  exact c5845 h h20 _x7 h18 h21 h17 h12 h9 h19 h7 _x11 h11
theorem c8121 (_x34 : ¬ p true 2 4) (_x28 : ¬ p true 1 2) (_x32 : ¬ p true 1 6) (_x23 : ¬ p true 0 2) (_x27 : ¬ p true 0 6) (_x37 : p true 3 4) (_x7 : p false 1 2) (_x11 : p false 1 6) (_x9 : p false 1 4) (_x39 : ¬ p true 3 6) (_x25 : p true 0 4) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h3 : ¬ p false 3 4 := fun t => c194 h h1 h2 _x7 _x9 t h0
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h5 : ¬ p false 0 3 := fun t => c212 h t h2 h4 _x9 _x11 h0
  have h6 : ¬ p false 1 3 := fun t => c210 h h1 h2 h4 _x9 t h0
  have h7 : p true 0 3 := Classical.byContradiction (fun t => c3 h h5 t)
  have h8 : ¬ p true 5 6 := fun t => c557 h _x25 h7 _x29 _x31 t _x41
  have h9 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h8)
  have h10 : p true 2 3 := Classical.byContradiction (fun t => c1610 h _x23 _x28 t _x34 _x27 _x32 _x39 h8)
  have h11 : p true 2 5 := Classical.byContradiction (fun t => c1600 h _x23 _x28 _x34 t _x27 _x32 _x39 h8)
  have h12 : ¬ p false 0 5 := fun t => c444 h t h2 h4 _x9 _x11 h9
  have h13 : ¬ p false 4 5 := fun t => c430 h h1 h2 _x7 _x9 t h9
  have h14 : ¬ p false 1 5 := fun t => c442 h h1 h2 h4 _x9 t h9
  have h15 : ¬ p true 0 1 := fun t => c59 h _x25 t _x31 h11 h10 _x37
  have h16 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h15)
  have h17 : ¬ p false 2 3 := fun t => c166 h h1 h16 _x9 h4 t h0
  have h18 : ¬ p false 2 5 := fun t => c394 h h1 h16 _x9 h4 t h9
  exact c1686 h h5 h6 h17 h3 h12 h14 h18 h13
theorem c8122 (_x42 : ¬ p true 5 6) (_x17 : ¬ p false 3 5) (_x11 : p false 1 6) (_x36 : ¬ p true 2 6) (_x25 : p true 0 4) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 3 6 := fun t => c609 h _x26 _x25 _x41 t _x29 _x31
  have h1 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h0)
  have h2 : p false 1 4 := Classical.byContradiction (fun t => c8105 h t _x36 _x25 _x31 _x41 _x26 _x29)
  have h3 : p false 1 2 := Classical.byContradiction (fun t => c8114 h t _x11 _x36 _x25 _x31 _x41 _x26 _x29)
  have h4 : p true 3 4 := Classical.byContradiction (fun t => c8119 h t _x11 _x36 _x25 _x31 _x41 _x26 _x29)
  have h5 : ¬ p true 0 2 := fun t => c8120 h t h4 h3 _x11 h2 _x25 _x31 _x41 _x26 _x29
  have h6 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h5)
  have h7 : ¬ p true 0 6 := fun t => c611 h t _x26 _x31 _x29 h4 _x41
  have h8 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h9 : ¬ p true 1 6 := fun t => c607 h _x26 _x25 _x41 t _x29 h8
  have h10 : ¬ p true 1 2 := fun t => c8108 h h8 h6 t _x11 _x36 _x25 _x31 _x41 _x26 _x29
  have h11 : p true 2 4 := Classical.byContradiction (fun t => c8121 h t h10 h9 h5 h7 h4 h3 _x11 h2 h0 _x25 _x31 _x41 _x29)
  have h12 : ¬ p true 2 3 := fun t => c137 h _x26 _x25 h11 t _x29 _x31
  have h13 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h12)
  have h14 : ¬ p false 0 4 := fun t => c208 h t h6 h13 h1 _x11 h2
  have h15 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h7)
  have h16 : ¬ p false 3 4 := fun t => c194 h h15 h6 h3 h2 t h1
  have h17 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h18 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h19 : p true 2 5 := Classical.byContradiction (fun t => c1605 h h5 h10 h12 t h7 h9 h0 _x42)
  have h20 : ¬ p true 0 3 := fun t => c8090 h t h9 h7 h10 h5 h12 h19 h0 _x25 _x31 _x41 _x29
  have h21 : ¬ p true 0 1 := fun t => c39 h _x26 t _x29 h4 h11 h19
  have h22 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h20)
  have h23 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h21)
  have h24 : ¬ p false 0 5 := fun t => c356 h t h22 h13 h3 _x11 h18
  have h25 : ¬ p false 2 4 := fun t => c212 h h22 h6 t h2 _x11 h1
  have h26 : ¬ p false 1 5 := fun t => c354 h h15 h22 h13 h3 t h18
  have h27 : ¬ p false 4 6 := fun t => c174 h h22 h23 h2 t h17 h13
  have h28 : ¬ p false 2 5 := fun t => c306 h h22 h23 _x11 h18 t h13
  exact c1771 h h14 h25 h16 h27 h24 h26 h28 _x17
theorem c8123 (_x21 : p false 5 6) (_x14 : ¬ p false 2 5) (_x20 : ¬ p false 4 6) (_x13 : ¬ p false 2 4) (_x3 : p false 0 3) (_x4 : ¬ p false 0 4) (_x12 : p false 2 3) (_x17 : ¬ p false 3 5) (_x16 : ¬ p false 3 4) (_x6 : p false 0 6) (_x7 : p false 1 2) (_x11 : p false 1 6) : False := by
  have h0 : ¬ p false 0 5 := fun t => c356 h t _x3 _x12 _x7 _x11 _x21
  have h1 : ¬ p false 1 5 := fun t => c354 h _x6 _x3 _x12 _x7 t _x21
  exact c1771 h _x4 _x13 _x16 _x20 h0 h1 _x14 _x17
theorem c8124 (_x14 : ¬ p false 2 5) (_x20 : ¬ p false 4 6) (_x13 : ¬ p false 2 4) (_x3 : p false 0 3) (_x4 : ¬ p false 0 4) (_x12 : p false 2 3) (_x17 : ¬ p false 3 5) (_x16 : ¬ p false 3 4) (_x2 : p false 0 2) (_x6 : p false 0 6) (_x7 : p false 1 2) (_x11 : p false 1 6) (_x18 : p false 3 6) : False := by
  have h0 : ¬ p false 5 6 := fun t => c8123 h t _x14 _x20 _x13 _x3 _x4 _x12 _x17 _x16 _x6 _x7 _x11
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c1768 h _x4 _x13 _x16 _x20 t _x14 _x17 h0)
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c1767 h _x4 _x13 _x16 _x20 t _x14 _x17 h0)
  exact c328 h h1 _x2 _x12 _x18 _x11 h2
theorem c8125 (_x17 : ¬ p false 3 5) (_x11 : p false 1 6) (_x36 : ¬ p true 2 6) (_x25 : p true 0 4) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c8114 h t _x11 _x36 _x25 _x31 _x41 _x26 _x29)
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c8105 h t _x36 _x25 _x31 _x41 _x26 _x29)
  have h2 : ¬ p true 3 6 := fun t => c609 h _x26 _x25 _x41 t _x29 _x31
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h2)
  have h4 : p true 3 4 := Classical.byContradiction (fun t => c8119 h t _x11 _x36 _x25 _x31 _x41 _x26 _x29)
  have h5 : ¬ p true 0 6 := fun t => c611 h t _x26 _x31 _x29 h4 _x41
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h5)
  have h7 : ¬ p true 0 2 := fun t => c8120 h t h4 h0 _x11 h1 _x25 _x31 _x41 _x26 _x29
  have h8 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h7)
  have h9 : ¬ p false 3 4 := fun t => c194 h h6 h8 h0 h1 t h3
  have h10 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h11 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h12 : ¬ p true 1 6 := fun t => c607 h _x26 _x25 _x41 t _x29 h11
  have h13 : ¬ p true 1 2 := fun t => c8108 h h11 h8 t _x11 _x36 _x25 _x31 _x41 _x26 _x29
  have h14 : p true 2 4 := Classical.byContradiction (fun t => c8121 h t h13 h12 h7 h5 h4 h0 _x11 h1 h2 _x25 _x31 _x41 _x29)
  have h15 : ¬ p true 2 3 := fun t => c137 h _x26 _x25 h14 t _x29 _x31
  have h16 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h15)
  have h17 : ¬ p false 0 4 := fun t => c208 h t h8 h16 h3 _x11 h1
  have h18 : p true 5 6 := Classical.byContradiction (fun t => c8122 h t _x17 _x11 _x36 _x25 _x31 _x41 _x26 _x29)
  have h19 : ¬ p true 0 3 := fun t => c557 h _x25 t _x29 _x31 h18 _x41
  have h20 : ¬ p true 0 1 := fun t => c509 h _x25 t _x29 h11 h18 _x41
  have h21 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h19)
  have h22 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h20)
  have h23 : ¬ p false 2 4 := fun t => c212 h h21 h8 t h1 _x11 h3
  have h24 : ¬ p false 4 6 := fun t => c174 h h21 h22 h1 t h10 h16
  have h25 : p false 2 5 := Classical.byContradiction (fun t => c8124 h t h24 h23 h21 h17 h16 _x17 h9 h8 h6 h0 _x11 h3)
  have h26 : p false 0 5 := Classical.byContradiction (fun t => c7133 h _x29 h16 h25 h22 h1 h24 h21 _x17 t h8)
  exact c366 h h26 h21 h3 _x11 h0 h25
theorem c8126 (_x14 : p false 2 5) (_x40 : p true 4 5) (_x17 : p false 3 5) (_x23 : ¬ p true 0 2) (_x37 : p true 3 4) (_x7 : p false 1 2) (_x11 : p false 1 6) (_x9 : p false 1 4) (_x39 : ¬ p true 3 6) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 6 := fun t => c611 h t _x26 _x31 _x29 _x37 _x41
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h0)
  have h2 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h3 : ¬ p false 2 4 := fun t => c830 h _x11 _x9 t _x14 _x17 h2
  have h4 : ¬ p false 0 1 := fun t => c266 h h1 t _x7 _x14 _x17 h2
  have h5 : ¬ p false 0 3 := fun t => c364 h h1 t _x17 _x14 _x7 _x11
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c13 h h3 t)
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c1 h h4 t)
  have h8 : p true 0 3 := Classical.byContradiction (fun t => c3 h h5 t)
  have h9 : ¬ p true 5 6 := fun t => c505 h _x26 h7 _x29 _x37 _x41 t
  have h10 : ¬ p true 2 5 := fun t => c39 h _x26 h7 _x29 _x37 h6 t
  have h11 : ¬ p true 1 6 := fun t => c569 h _x26 h8 _x37 _x41 t _x31
  have h12 : ¬ p true 1 2 := fun t => c125 h _x26 h8 _x37 h6 t _x31
  exact c6925 h h12 h9 h0 _x39 _x31 h7 _x23 h8 _x40 h10 h11
theorem c8127 (_x13 : ¬ p false 2 4) (_x14 : ¬ p false 2 5) (_x10 : ¬ p false 1 5) (_x17 : p false 3 5) (_x16 : ¬ p false 3 4) (_x2 : p false 0 2) (_x37 : p true 3 4) (_x7 : p false 1 2) (_x11 : p false 1 6) (_x9 : p false 1 4) (_x15 : p false 2 6) (_x18 : p false 3 6) (_x25 : p true 0 4) (_x31 : p true 1 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : ¬ p false 0 5 := fun t => c318 h t _x2 _x7 _x11 _x18 _x17
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h3 : ¬ p true 2 3 := fun t => c137 h _x26 _x25 h2 t _x29 _x31
  have h4 : ¬ p true 0 3 := fun t => c113 h _x25 t _x29 _x31 h0 h2
  have h5 : ¬ p true 0 1 := fun t => c39 h _x26 t _x29 _x37 h2 h0
  have h6 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h3)
  have h7 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h4)
  have h8 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h5)
  have h9 : ¬ p false 0 4 := fun t => c208 h t _x2 h6 _x18 _x11 _x9
  have h10 : ¬ p false 5 6 := fun t => c320 h h7 _x2 _x7 _x11 t _x17
  have h11 : ¬ p false 4 6 := fun t => c174 h h7 h8 _x9 t _x15 h6
  exact c1770 h h9 _x13 _x16 h11 h1 _x10 _x14 h10
theorem c8128 (_x11 : p false 1 6) (_x36 : ¬ p true 2 6) (_x25 : p true 0 4) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 1 4 := Classical.byContradiction (fun t => c8105 h t _x36 _x25 _x31 _x41 _x26 _x29)
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h2 : ¬ p true 3 6 := fun t => c609 h _x26 _x25 _x41 t _x29 _x31
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h2)
  have h4 : p false 1 2 := Classical.byContradiction (fun t => c8114 h t _x11 _x36 _x25 _x31 _x41 _x26 _x29)
  have h5 : p true 3 4 := Classical.byContradiction (fun t => c8119 h t _x11 _x36 _x25 _x31 _x41 _x26 _x29)
  have h6 : ¬ p true 0 6 := fun t => c611 h t _x26 _x31 _x29 h5 _x41
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h6)
  have h8 : ¬ p true 0 2 := fun t => c8120 h t h5 h4 _x11 h0 _x25 _x31 _x41 _x26 _x29
  have h9 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h8)
  have h10 : ¬ p false 3 4 := fun t => c194 h h7 h9 h4 h0 t h3
  have h11 : p false 3 5 := Classical.byContradiction (fun t => c8125 h t _x11 _x36 _x25 _x31 _x41 _x26 _x29)
  have h12 : ¬ p false 4 5 := fun t => c780 h h0 h4 h1 h3 h11 t
  have h13 : ¬ p false 0 5 := fun t => c318 h t h9 h4 _x11 h3 h11
  have h14 : ¬ p false 1 5 := fun t => c314 h h7 h9 h4 t h11 h3
  have h15 : p true 4 5 := Classical.byContradiction (fun t => c19 h h12 t)
  have h16 : ¬ p false 2 5 := fun t => c8126 h t h15 h11 h8 h5 h4 _x11 h0 h2 _x31 _x41 _x26 _x29
  have h17 : p false 2 4 := Classical.byContradiction (fun t => c8127 h t h16 h14 h11 h10 h9 h5 h4 _x11 h0 h1 h3 _x25 _x31 _x26 _x29)
  have h18 : ¬ p false 0 3 := fun t => c212 h t h9 h17 h0 _x11 h3
  have h19 : ¬ p false 1 3 := fun t => c210 h h7 h9 h17 h0 t h3
  have h20 : p true 0 3 := Classical.byContradiction (fun t => c3 h h18 t)
  have h21 : p false 2 3 := Classical.byContradiction (fun t => c1686 h h18 h19 t h10 h13 h14 h16 h12)
  have h22 : ¬ p true 5 6 := fun t => c557 h _x25 h20 _x29 _x31 t _x41
  have h23 : ¬ p false 5 6 := fun t => c826 h _x11 h0 h17 h21 h11 t
  exact c21 h h23 h22
theorem c8129 (_x35 : p true 2 5) (_x1 : ¬ p false 0 1) (_x10 : ¬ p false 1 5) (_x16 : ¬ p false 3 4) (_x6 : p false 0 6) (_x4 : ¬ p false 0 4) (_x3 : p false 0 3) (_x19 : ¬ p false 4 5) (_x7 : p false 1 2) (_x17 : p false 3 5) (_x11 : ¬ p false 1 6) (_x25 : p true 0 4) (_x31 : p true 1 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h2 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h3 : ¬ p true 5 6 := fun t => c597 h _x26 _x25 h2 _x29 h1 t
  have h4 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h3)
  have h5 : ¬ p true 0 2 := fun t => c99 h _x25 t _x35 _x31 _x29 h2
  have h6 : ¬ p true 2 4 := fun t => c39 h _x26 h0 _x29 h2 t _x35
  have h7 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h5)
  have h8 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h6)
  have h9 : ¬ p false 4 6 := fun t => c644 h _x3 h7 h8 t h4 _x17
  have h10 : ¬ p false 1 3 := fun t => c310 h _x6 h7 _x7 t _x17 h4
  exact c1268 h _x1 h10 _x10 _x11 _x4 _x16 _x19 h9
theorem c8130 (_x6 : p false 0 6) (_x3 : p false 0 3) (_x7 : p false 1 2) (_x17 : p false 3 5) (_x11 : ¬ p false 1 6) (_x9 : p false 1 4) (_x15 : p false 2 6) (_x18 : p false 3 6) (_x25 : p true 0 4) (_x31 : p true 1 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 0 4 := fun t => c248 h t _x3 _x18 _x15 _x7 _x9
  have h1 : ¬ p false 4 5 := fun t => c780 h _x9 _x7 _x15 _x18 _x17 t
  have h2 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h3 : ¬ p false 3 4 := fun t => c242 h _x6 _x3 t _x9 _x7 _x15
  have h4 : ¬ p false 1 5 := fun t => c362 h _x6 _x3 _x17 t _x7 _x15
  have h5 : p true 3 4 := Classical.byContradiction (fun t => c16 h h3 t)
  have h6 : ¬ p true 5 6 := fun t => c597 h _x26 _x25 h5 _x29 h2 t
  have h7 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h6)
  have h8 : ¬ p false 0 1 := fun t => c272 h _x3 t _x7 _x15 h7 _x17
  have h9 : ¬ p true 2 5 := fun t => c8129 h t h8 h4 h3 _x6 h0 _x3 h1 _x7 _x17 _x11 _x25 _x31 _x26 _x29
  have h10 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h9)
  have h11 : ¬ p false 4 6 := fun t => c768 h _x9 _x7 h10 _x17 _x18 t
  exact c7816 h h4 h8 _x11 h10 h11 h0 h3 h1 h7 _x3 _x6
theorem c8131 (_x35 : ¬ p true 2 5) (_x7 : p false 1 2) (_x36 : ¬ p true 2 6) (_x25 : p true 0 4) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 3 6 := fun t => c609 h _x26 _x25 _x41 t _x29 _x31
  have h1 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h0)
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h3 : p false 1 4 := Classical.byContradiction (fun t => c8105 h t _x36 _x25 _x31 _x41 _x26 _x29)
  have h4 : ¬ p false 1 6 := fun t => c8128 h t _x36 _x25 _x31 _x41 _x26 _x29
  have h5 : p true 1 6 := Classical.byContradiction (fun t => c11 h h4 t)
  have h6 : ¬ p true 3 5 := fun t => c607 h _x26 _x25 _x41 h5 _x29 t
  have h7 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h6)
  have h8 : ¬ p false 4 5 := fun t => c780 h h3 _x7 h2 h1 h7 t
  have h9 : p true 4 5 := Classical.byContradiction (fun t => c19 h h8 t)
  have h10 : ¬ p true 0 3 := fun t => c559 h _x26 t _x29 h5 _x41 h9
  have h11 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h10)
  have h12 : ¬ p false 0 6 := fun t => c8130 h t h11 _x7 h7 h4 h3 h2 h1 _x25 _x31 _x26 _x29
  have h13 : p true 0 6 := Classical.byContradiction (fun t => c6 h h12 t)
  have h14 : ¬ p true 3 4 := fun t => c611 h h13 _x26 _x31 _x29 t _x41
  have h15 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h14)
  have h16 : ¬ p true 0 2 := fun t => c8056 h t h9 _x35 h10 _x36 h14 h6 h5 h0 _x31 _x41 _x26
  have h17 : p true 2 4 := Classical.byContradiction (fun t => c8071 h h16 t h10 h5 _x35 _x36 h15 _x25 _x31 _x41 _x26 _x29 h7)
  have h18 : p true 1 2 := Classical.byContradiction (fun t => c1448 h h16 t _x35 _x36 h10 h14 h6 h0)
  exact c501 h h13 _x26 h9 h17 h18 h5
theorem c8132 (_x7 : p false 1 2) (_x36 : ¬ p true 2 6) (_x25 : p true 0 4) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 1 6 := fun t => c8128 h t _x36 _x25 _x31 _x41 _x26 _x29
  have h1 : p true 1 6 := Classical.byContradiction (fun t => c11 h h0 t)
  have h2 : ¬ p true 3 5 := fun t => c607 h _x26 _x25 _x41 h1 _x29 t
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h2)
  have h4 : p false 1 4 := Classical.byContradiction (fun t => c8105 h t _x36 _x25 _x31 _x41 _x26 _x29)
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h6 : ¬ p true 3 6 := fun t => c609 h _x26 _x25 _x41 t _x29 _x31
  have h7 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h6)
  have h8 : ¬ p false 4 5 := fun t => c780 h h4 _x7 h5 h7 h3 t
  have h9 : p true 4 5 := Classical.byContradiction (fun t => c19 h h8 t)
  have h10 : ¬ p true 0 3 := fun t => c559 h _x26 t _x29 h1 _x41 h9
  have h11 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h10)
  have h12 : ¬ p false 0 6 := fun t => c8130 h t h11 _x7 h3 h0 h4 h5 h7 _x25 _x31 _x26 _x29
  have h13 : p true 0 6 := Classical.byContradiction (fun t => c6 h h12 t)
  have h14 : ¬ p true 3 4 := fun t => c611 h h13 _x26 _x31 _x29 t _x41
  have h15 : p true 2 5 := Classical.byContradiction (fun t => c8131 h t _x7 _x36 _x25 _x31 _x41 _x26 _x29)
  have h16 : ¬ p true 0 2 := fun t => c453 h _x25 t h15 _x31 h1 _x41
  have h17 : ¬ p true 1 2 := fun t => c487 h _x26 _x25 _x41 h1 t h15
  have h18 : p true 2 4 := Classical.byContradiction (fun t => c1453 h h16 h17 t _x36 h10 h14 h2 h6)
  exact c479 h h13 _x25 h18 h15 _x31 h1
theorem c8133 (_x23 : ¬ p true 0 2) (_x37 : ¬ p true 3 4) (_x24 : ¬ p true 0 3) (_x36 : ¬ p true 2 6) (_x25 : p true 0 4) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 3 6 := fun t => c609 h _x26 _x25 _x41 t _x29 _x31
  have h1 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h0)
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h3 : ¬ p false 1 6 := fun t => c8128 h t _x36 _x25 _x31 _x41 _x26 _x29
  have h4 : p true 1 6 := Classical.byContradiction (fun t => c11 h h3 t)
  have h5 : ¬ p false 1 2 := fun t => c8132 h t _x36 _x25 _x31 _x41 _x26 _x29
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h h5 t)
  have h7 : ¬ p true 2 5 := fun t => c487 h _x26 _x25 _x41 h4 h6 t
  have h8 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h7)
  have h9 : p false 1 4 := Classical.byContradiction (fun t => c8105 h t _x36 _x25 _x31 _x41 _x26 _x29)
  have h10 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h11 : ¬ p false 1 5 := fun t => c840 h t h9 h10 h1 h2 h8
  have h12 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h13 : ¬ p true 3 5 := fun t => c607 h _x26 _x25 _x41 h4 _x29 t
  have h14 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h13)
  have h15 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h16 : p true 2 4 := Classical.byContradiction (fun t => c1443 h _x23 t h7 _x36 _x24 _x37 h13 h0)
  have h17 : ¬ p false 0 1 := fun t => c172 h h15 t h9 h10 h1 h2
  have h18 : ¬ p true 2 3 := fun t => c137 h _x26 _x25 h16 t _x29 _x31
  have h19 : ¬ p true 5 6 := fun t => c477 h _x26 _x25 h16 h6 h4 t
  have h20 : ¬ p true 0 6 := fun t => c491 h t _x26 _x31 h6 h16 _x41
  have h21 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h18)
  have h22 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h19)
  have h23 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h20)
  have h24 : ¬ p false 0 4 := fun t => c714 h h23 t h10 h21 h8 h22
  have h25 : ¬ p false 1 3 := fun t => c5050 h h14 h3 h23 h12 h21 h8 t h22 _x36
  have h26 : ¬ p false 2 4 := fun t => c634 h h23 h15 t h10 h14 h22
  have h27 : ¬ p false 4 5 := fun t => c668 h h12 h15 h2 h22 t h10
  have h28 : ¬ p false 4 6 := fun t => c656 h h12 h15 h8 h22 t h10
  exact c1284 h h17 h5 h25 h11 h24 h26 h27 h28
theorem c8134 (_x37 : ¬ p true 3 4) (_x24 : ¬ p true 0 3) (_x36 : ¬ p true 2 6) (_x25 : p true 0 4) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h1 : ¬ p false 1 6 := fun t => c8128 h t _x36 _x25 _x31 _x41 _x26 _x29
  have h2 : p true 1 6 := Classical.byContradiction (fun t => c11 h h1 t)
  have h3 : ¬ p false 1 2 := fun t => c8132 h t _x36 _x25 _x31 _x41 _x26 _x29
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h h3 t)
  have h5 : ¬ p true 2 5 := fun t => c487 h _x26 _x25 _x41 h2 h4 t
  have h6 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h5)
  have h7 : ¬ p true 3 5 := fun t => c607 h _x26 _x25 _x41 h2 _x29 t
  have h8 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h7)
  have h9 : p false 1 4 := Classical.byContradiction (fun t => c8105 h t _x36 _x25 _x31 _x41 _x26 _x29)
  have h10 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h11 : ¬ p true 3 6 := fun t => c609 h _x26 _x25 _x41 t _x29 _x31
  have h12 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h11)
  have h13 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h14 : ¬ p false 1 5 := fun t => c840 h t h9 h13 h12 h10 h6
  have h15 : p true 0 2 := Classical.byContradiction (fun t => c8133 h t _x37 _x24 _x36 _x25 _x31 _x41 _x26 _x29)
  have h16 : ¬ p true 2 4 := fun t => c449 h _x26 h15 t _x41 h2 _x31
  have h17 : ¬ p true 4 5 := fun t => c439 h _x26 h15 h4 h2 _x41 t
  have h18 : ¬ p true 5 6 := fun t => c437 h _x25 h15 h4 _x31 t _x41
  have h19 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h16)
  have h20 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h17)
  have h21 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h18)
  have h22 : ¬ p false 1 3 := fun t => c816 h h9 t h8 h21 h10 h19
  have h23 : ¬ p false 0 4 := fun t => c696 h t h0 h8 h21 h10 h19
  have h24 : ¬ p false 0 6 := fun t => c686 h t h0 h13 h20 h6 h10
  have h25 : ¬ p false 0 5 := fun t => c698 h t h0 h12 h10 h19 h20
  have h26 : ¬ p false 0 2 := fun t => c640 h h0 t h19 h20 h21 h12
  exact c869 h h26 h23 h25 h24 h3 h22 h14 h1
theorem c8135 (_x24 : ¬ p true 0 3) (_x36 : ¬ p true 2 6) (_x25 : p true 0 4) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 1 6 := fun t => c8128 h t _x36 _x25 _x31 _x41 _x26 _x29
  have h1 : p true 1 6 := Classical.byContradiction (fun t => c11 h h0 t)
  have h2 : ¬ p false 1 2 := fun t => c8132 h t _x36 _x25 _x31 _x41 _x26 _x29
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h h2 t)
  have h4 : ¬ p true 2 5 := fun t => c487 h _x26 _x25 _x41 h1 h3 t
  have h5 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h4)
  have h6 : ¬ p true 3 5 := fun t => c607 h _x26 _x25 _x41 h1 _x29 t
  have h7 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h6)
  have h8 : p false 1 4 := Classical.byContradiction (fun t => c8105 h t _x36 _x25 _x31 _x41 _x26 _x29)
  have h9 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h10 : ¬ p true 3 6 := fun t => c609 h _x26 _x25 _x41 t _x29 _x31
  have h11 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h10)
  have h12 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h13 : p true 3 4 := Classical.byContradiction (fun t => c8134 h t _x24 _x36 _x25 _x31 _x41 _x26 _x29)
  have h14 : ¬ p true 0 6 := fun t => c611 h t _x26 _x31 _x29 h13 _x41
  have h15 : ¬ p true 5 6 := fun t => c597 h _x26 _x25 h13 _x29 h1 t
  have h16 : ¬ p true 2 3 := fun t => c141 h _x26 _x25 h13 t h3 _x31
  have h17 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h14)
  have h18 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h15)
  have h19 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h16)
  have h20 : ¬ p false 1 3 := fun t => c5050 h h7 h0 h17 h12 h19 h5 t h18 _x36
  have h21 : p false 3 4 := Classical.byContradiction (fun t => c8035 h h5 h19 h0 t _x25 _x31 _x41 _x26 _x29 h7)
  have h22 : ¬ p false 1 5 := fun t => c840 h t h8 h21 h11 h9 h5
  have h23 : ¬ p false 0 4 := fun t => c718 h h17 t h21 h7 h5 h9
  have h24 : ¬ p false 4 5 := fun t => c686 h h17 h12 h21 t h5 h9
  have h25 : ¬ p false 2 4 := fun t => c682 h h17 h12 h21 t h5 h18
  have h26 : p true 4 5 := Classical.byContradiction (fun t => c19 h h24 t)
  have h27 : ¬ p false 0 2 := fun t => c7498 h h0 h2 h20 h23 h12 h22 h5 t h24 h18 h25
  have h28 : ¬ p true 0 2 := fun t => c71 h _x26 t h3 _x29 h13 h26
  exact c2 h h27 h28
theorem c8136 (_x2 : p false 0 2) (_x8 : ¬ p false 1 3) (_x10 : ¬ p false 1 5) (_x19 : p false 4 5) (_x16 : p false 3 4) (_x21 : p false 5 6) (_x14 : p false 2 5) (_x7 : ¬ p false 1 2) (_x11 : ¬ p false 1 6) (_x15 : p false 2 6) (_x18 : p false 3 6) : False := by
  have h0 : ¬ p false 0 6 := fun t => c650 h t _x2 _x14 _x19 _x16 _x18
  have h1 : ¬ p false 0 5 := fun t => c658 h t _x2 _x15 _x18 _x16 _x19
  have h2 : ¬ p false 0 3 := fun t => c668 h t _x2 _x15 _x21 _x19 _x16
  have h3 : ¬ p false 0 4 := fun t => c654 h t _x2 _x14 _x21 _x18 _x16
  exact c864 h h2 h3 h1 h0 _x7 _x8 _x10 _x11
theorem c8137 (_x3 : ¬ p false 0 3) (_x6 : ¬ p false 0 6) (_x13 : p false 2 4) (_x2 : ¬ p false 0 2) (_x8 : ¬ p false 1 3) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) (_x17 : p false 3 5) (_x11 : ¬ p false 1 6) (_x15 : p false 2 6) (_x18 : p false 3 6) : False := by
  have h0 : p false 0 4 := Classical.byContradiction (fun t => c879 h _x2 _x3 t _x6 _x7 _x8 _x10 _x11)
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c874 h _x2 _x3 t _x6 _x7 _x8 _x10 _x11)
  exact c712 h h1 h0 _x13 _x15 _x18 _x17
theorem c8138 (_x6 : ¬ p false 0 6) (_x13 : p false 2 4) (_x2 : ¬ p false 0 2) (_x8 : ¬ p false 1 3) (_x10 : ¬ p false 1 5) (_x19 : p false 4 5) (_x14 : p false 2 5) (_x7 : ¬ p false 1 2) (_x17 : p false 3 5) (_x11 : ¬ p false 1 6) (_x15 : p false 2 6) (_x18 : p false 3 6) : False := by
  have h0 : p false 0 3 := Classical.byContradiction (fun t => c8137 h t _x6 _x13 _x2 _x8 _x10 _x7 _x17 _x11 _x15 _x18)
  have h1 : ¬ p false 0 5 := fun t => c698 h t h0 _x18 _x15 _x13 _x19
  have h2 : ¬ p false 0 4 := fun t => c700 h t h0 _x18 _x15 _x14 _x19
  exact c869 h _x2 h2 h1 _x6 _x7 _x8 _x10 _x11
theorem c8139 (_x36 : ¬ p true 2 6) (_x25 : p true 0 4) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 3 6 := fun t => c609 h _x26 _x25 _x41 t _x29 _x31
  have h1 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h0)
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h3 : p false 1 4 := Classical.byContradiction (fun t => c8105 h t _x36 _x25 _x31 _x41 _x26 _x29)
  have h4 : ¬ p false 1 6 := fun t => c8128 h t _x36 _x25 _x31 _x41 _x26 _x29
  have h5 : p true 1 6 := Classical.byContradiction (fun t => c11 h h4 t)
  have h6 : ¬ p true 3 5 := fun t => c607 h _x26 _x25 _x41 h5 _x29 t
  have h7 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h6)
  have h8 : ¬ p false 1 2 := fun t => c8132 h t _x36 _x25 _x31 _x41 _x26 _x29
  have h9 : p true 1 2 := Classical.byContradiction (fun t => c7 h h8 t)
  have h10 : ¬ p true 2 5 := fun t => c487 h _x26 _x25 _x41 h5 h9 t
  have h11 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h10)
  have h12 : p true 0 3 := Classical.byContradiction (fun t => c8135 h t _x36 _x25 _x31 _x41 _x26 _x29)
  have h13 : ¬ p true 5 6 := fun t => c557 h _x25 h12 _x29 _x31 t _x41
  have h14 : ¬ p true 3 4 := fun t => c569 h _x26 h12 t _x41 h5 _x31
  have h15 : ¬ p true 4 5 := fun t => c559 h _x26 h12 _x29 h5 _x41 t
  have h16 : ¬ p true 2 3 := fun t => c237 h _x25 h12 t h9 h5 _x41
  have h17 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h13)
  have h18 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h14)
  have h19 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h15)
  have h20 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h16)
  have h21 : ¬ p false 1 5 := fun t => c840 h t h3 h18 h1 h2 h11
  have h22 : ¬ p false 1 3 := fun t => c820 h h3 t h1 h2 h11 h19
  have h23 : ¬ p false 0 2 := fun t => c8136 h t h22 h21 h19 h18 h17 h11 h8 h4 h2 h1
  have h24 : p true 0 2 := Classical.byContradiction (fun t => c2 h h23 t)
  have h25 : ¬ p true 2 4 := fun t => c449 h _x26 h24 t _x41 h5 _x31
  have h26 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h25)
  have h27 : p false 0 6 := Classical.byContradiction (fun t => c8138 h t h26 h23 h22 h21 h19 h11 h8 h7 h4 h2 h1)
  have h28 : ¬ p false 0 4 := fun t => c718 h h27 t h18 h7 h11 h2
  have h29 : ¬ p false 0 3 := fun t => c686 h h27 t h18 h19 h11 h2
  have h30 : ¬ p false 0 5 := fun t => c740 h h27 t h19 h18 h20 h2
  exact c884 h h23 h29 h28 h30 h8 h22 h21 h4
theorem c8140 (_x24 : p true 0 3) (_x11 : ¬ p false 1 6) (_x25 : p true 0 4) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h1 : ¬ p true 3 5 := fun t => c607 h _x26 _x25 _x41 h0 _x29 t
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h1)
  have h3 : p false 1 4 := Classical.byContradiction (fun t => c8069 h _x11 _x25 _x31 _x41 _x26 t _x29 h2)
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c8139 h t _x25 _x31 _x41 _x26 _x29)
  have h5 : ¬ p true 1 2 := fun t => c489 h _x26 _x25 _x41 h4 t _x31
  have h6 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h5)
  have h7 : ¬ p true 3 6 := fun t => c609 h _x26 _x25 _x41 t _x29 _x31
  have h8 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h7)
  have h9 : ¬ p true 5 6 := fun t => c557 h _x25 _x24 _x29 _x31 t _x41
  have h10 : ¬ p true 3 4 := fun t => c569 h _x26 _x24 t _x41 h0 _x31
  have h11 : ¬ p true 2 5 := fun t => c353 h _x26 _x24 _x29 h0 h4 t
  have h12 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h9)
  have h13 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h10)
  have h14 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h11)
  exact c774 h h3 h6 h14 h12 h8 h13
theorem c8141 (_x16 : p false 3 4) (_x15 : ¬ p false 2 6) (_x6 : p false 0 6) (_x3 : p false 0 3) (_x9 : p false 1 4) (_x13 : p false 2 4) (_x17 : p false 3 5) (_x11 : ¬ p false 1 6) (_x7 : p false 1 2) (_x36 : p true 2 6) (_x18 : p false 3 6) (_x25 : p true 0 4) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h1 : ¬ p false 0 2 := fun t => c194 h _x6 t _x7 _x9 _x16 _x18
  have h2 : ¬ p false 0 1 := fun t => c146 h _x6 t _x7 _x13 _x16 _x18
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c2 h h1 t)
  have h4 : ¬ p true 4 5 := fun t => c461 h _x25 h3 _x36 h0 _x31 t
  have h5 : ¬ p true 2 5 := fun t => c453 h _x25 h3 t _x31 h0 _x41
  have h6 : ¬ p true 2 3 := fun t => c205 h _x25 h3 t _x29 h0 _x41
  have h7 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h4)
  have h8 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h5)
  have h9 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h6)
  have h10 : ¬ p false 5 6 := fun t => c752 h _x9 _x7 h9 _x18 t h7
  have h11 : ¬ p false 0 5 := fun t => c114 h t _x3 h9 _x7 _x9 h7
  have h12 : ¬ p false 0 4 := fun t => c722 h _x6 t h7 h8 h9 _x18
  have h13 : ¬ p false 4 6 := fun t => c768 h _x9 _x7 h8 _x17 _x18 t
  exact c1124 h h2 h1 h12 h11 _x11 _x15 h13 h10
theorem c8142 (_x6 : p false 0 6) (_x11 : ¬ p false 1 6) (_x25 : p true 0 4) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 3 := fun t => c8140 h t _x11 _x25 _x31 _x41 _x26 _x29
  have h1 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h0)
  have h2 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h3 : ¬ p true 3 5 := fun t => c607 h _x26 _x25 _x41 h2 _x29 t
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h3)
  have h5 : p false 1 4 := Classical.byContradiction (fun t => c8069 h _x11 _x25 _x31 _x41 _x26 t _x29 h4)
  have h6 : p true 2 6 := Classical.byContradiction (fun t => c8139 h t _x25 _x31 _x41 _x26 _x29)
  have h7 : ¬ p true 2 4 := fun t => c481 h _x26 _x25 t h6 h2 _x31
  have h8 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h7)
  have h9 : ¬ p true 1 2 := fun t => c489 h _x26 _x25 _x41 h6 t _x31
  have h10 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h9)
  have h11 : ¬ p true 3 6 := fun t => c609 h _x26 _x25 _x41 t _x29 _x31
  have h12 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h11)
  have h13 : ¬ p false 2 6 := fun t => c8130 h _x6 h1 h10 h4 _x11 h5 t h12 _x25 _x31 _x26 _x29
  have h14 : ¬ p false 3 4 := fun t => c8141 h t h13 _x6 h1 h5 h8 h4 _x11 h10 h6 h12 _x25 _x31 _x41 _x29
  have h15 : p true 3 4 := Classical.byContradiction (fun t => c16 h h14 t)
  have h16 : ¬ p true 2 5 := fun t => c809 h _x31 _x29 h15 _x41 h6 t
  have h17 : ¬ p true 5 6 := fun t => c597 h _x26 _x25 h15 _x29 h2 t
  have h18 : ¬ p true 0 2 := fun t => c219 h _x25 t h6 h2 _x29 h15
  have h19 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h16)
  have h20 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h17)
  have h21 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h18)
  have h22 : ¬ p false 4 6 := fun t => c768 h h5 h10 h19 h4 h12 t
  have h23 : ¬ p false 0 1 := fun t => c266 h _x6 t h10 h19 h4 h12
  have h24 : ¬ p false 0 4 := fun t => c710 h _x6 t h8 h19 h4 h12
  have h25 : ¬ p false 4 5 := fun t => c430 h _x6 h21 h10 h5 t h20
  have h26 : ¬ p false 1 5 := fun t => c316 h h1 h21 h10 t h20 h12
  exact c7816 h h26 h23 _x11 h19 h22 h24 h14 h25 h20 h1 _x6
theorem c8143 (_x14 : p false 2 5) (_x37 : ¬ p true 3 4) (_x24 : ¬ p true 0 3) (_x9 : p false 1 4) (_x34 : ¬ p true 2 4) (_x38 : ¬ p true 3 5) (_x11 : ¬ p false 1 6) (_x28 : ¬ p true 1 2) (_x36 : p true 2 6) (_x39 : ¬ p true 3 6) (_x25 : p true 0 4) (_x31 : p true 1 5) (_x41 : p true 4 6) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h1 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h4 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h5 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h6 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h7 : ¬ p false 4 6 := fun t => c768 h _x9 h5 _x14 h3 h6 t
  have h8 : ¬ p false 0 4 := fun t => c128 h t h1 h3 _x14 h5 _x9
  have h9 : ¬ p false 0 1 := fun t => c48 h h1 t _x9 h2 _x14 h3
  have h10 : ¬ p false 0 5 := fun t => c122 h t h1 h0 _x9 h5 _x14
  have h11 : ¬ p false 5 6 := fun t => c774 h _x9 h5 _x14 t h6 h0
  have h12 : p true 0 1 := Classical.byContradiction (fun t => c1 h h9 t)
  have h13 : ¬ p true 2 5 := fun t => c409 h _x25 h12 _x31 t _x36 _x41
  have h14 : p true 0 2 := Classical.byContradiction (fun t => c1458 h t _x28 _x34 h13 _x24 _x37 _x38 _x39)
  have h15 : ¬ p true 4 5 := fun t => c461 h _x25 h14 _x36 h4 _x31 t
  have h16 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h15)
  have h17 : ¬ p false 2 6 := fun t => c780 h _x9 h5 t h6 h3 h16
  have h18 : ¬ p false 0 2 := fun t => c76 h h1 t h5 _x9 h16 h3
  exact c1124 h h9 h18 h8 h10 _x11 h17 h7 h11
theorem c8144 (_x11 : ¬ p false 1 6) (_x25 : p true 0 4) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c8139 h t _x25 _x31 _x41 _x26 _x29)
  have h1 : ¬ p true 1 2 := fun t => c489 h _x26 _x25 _x41 h0 t _x31
  have h2 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h1)
  have h3 : ¬ p true 3 6 := fun t => c609 h _x26 _x25 _x41 t _x29 _x31
  have h4 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h3)
  have h5 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h6 : ¬ p true 3 5 := fun t => c607 h _x26 _x25 _x41 h5 _x29 t
  have h7 : ¬ p true 2 4 := fun t => c481 h _x26 _x25 t h0 h5 _x31
  have h8 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h6)
  have h9 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h7)
  have h10 : p false 1 4 := Classical.byContradiction (fun t => c8069 h _x11 _x25 _x31 _x41 _x26 t _x29 h8)
  have h11 : ¬ p true 0 3 := fun t => c8140 h t _x11 _x25 _x31 _x41 _x26 _x29
  have h12 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h11)
  have h13 : ¬ p false 0 6 := fun t => c8142 h t _x11 _x25 _x31 _x41 _x26 _x29
  have h14 : p true 0 6 := Classical.byContradiction (fun t => c6 h h13 t)
  have h15 : ¬ p true 3 4 := fun t => c611 h h14 _x26 _x31 _x29 t _x41
  have h16 : ¬ p true 2 3 := fun t => c373 h h14 _x26 _x31 _x29 t h0
  have h17 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h15)
  have h18 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h16)
  have h19 : ¬ p false 2 5 := fun t => c8143 h t h15 h11 h10 h7 h6 _x11 h1 h0 h3 _x25 _x31 _x41
  have h20 : p true 2 5 := Classical.byContradiction (fun t => c14 h h19 t)
  have h21 : ¬ p true 0 1 := fun t => c409 h _x25 t _x31 h20 h0 _x41
  have h22 : ¬ p true 0 2 := fun t => c453 h _x25 t h20 _x31 h5 _x41
  have h23 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h21)
  have h24 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h22)
  have h25 : ¬ p false 0 5 := fun t => c46 h t h23 h10 h9 h18 h8
  have h26 : ¬ p false 2 6 := fun t => c168 h h12 h23 h10 h9 t h4
  have h27 : ¬ p false 4 5 := fun t => c28 h h12 h23 h2 h9 t h8
  have h28 : ¬ p false 1 5 := fun t => c64 h h24 h23 t h8 h17 h9
  have h29 : ¬ p false 4 6 := fun t => c148 h h12 h23 h2 h9 t h4
  exact c4676 h h26 h10 h29 _x11 h2 h28 h19 h27 h17 h25 h24
theorem c8145 (_x32 : p true 1 6) (_x35 : p true 2 5) (_x3 : p false 0 3) (_x9 : p false 1 4) (_x11 : p false 1 6) (_x36 : p true 2 6) (_x18 : p false 3 6) (_x25 : p true 0 4) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) : False := by
  have h0 : ¬ p true 2 4 := fun t => c481 h _x26 _x25 t _x36 _x32 _x31
  have h1 : ¬ p true 0 2 := fun t => c453 h _x25 t _x35 _x31 _x32 _x41
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h0)
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h1)
  exact c212 h _x3 h3 h2 _x9 _x11 _x18
theorem c8146 (_x2 : p false 0 2) (_x32 : ¬ p true 1 6) (_x37 : ¬ p true 3 4) (_x22 : ¬ p true 0 1) (_x14 : ¬ p false 2 5) (_x16 : p false 3 4) (_x3 : p false 0 3) (_x9 : p false 1 4) (_x11 : p false 1 6) (_x28 : ¬ p true 1 2) (_x36 : p true 2 6) (_x18 : p false 3 6) (_x25 : p true 0 4) (_x31 : p true 1 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h3 : ¬ p false 0 6 := fun t => c194 h t _x2 h2 _x9 _x16 _x18
  have h4 : ¬ p false 2 6 := fun t => c220 h _x3 _x2 t _x11 _x9 _x16
  have h5 : ¬ p false 4 6 := fun t => c196 h _x3 _x2 h2 _x9 t _x18
  have h6 : p true 0 6 := Classical.byContradiction (fun t => c6 h h3 t)
  have h7 : ¬ p true 3 5 := fun t => c4960 h t h5 _x14 h4 _x3 _x2 h0
  have h8 : ¬ p true 2 3 := fun t => c373 h h6 _x26 _x31 _x29 t _x36
  have h9 : ¬ p true 0 3 := fun t => c351 h h6 t _x29 _x31 h1 _x36
  have h10 : ¬ p true 1 4 := fun t => c471 h h6 _x25 t _x31 h1 _x36
  exact c1256 h _x22 _x28 h10 _x32 h9 h8 _x37 h7
theorem c8147 (_x24 : ¬ p true 0 3) (_x30 : ¬ p true 1 4) (_x32 : ¬ p true 1 6) (_x37 : ¬ p true 3 4) (_x22 : ¬ p true 0 1) (_x28 : ¬ p true 1 2) (_x36 : p true 2 6) (_x39 : ¬ p true 3 6) (_x25 : p true 0 4) (_x41 : p true 4 6) (_x26 : p true 0 5) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c1253 h _x22 _x28 _x30 _x32 _x24 _x37 t _x39)
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c1255 h _x22 _x28 _x30 _x32 _x24 t _x37 _x39)
  exact c727 h _x26 _x25 _x41 _x36 h1 h0
theorem c8148 (_x14 : ¬ p false 2 5) (_x16 : p false 3 4) (_x3 : p false 0 3) (_x9 : p false 1 4) (_x25 : p true 0 4) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 1 6 := Classical.byContradiction (fun t => c8144 h t _x25 _x31 _x41 _x26 _x29)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c8139 h t _x25 _x31 _x41 _x26 _x29)
  have h2 : ¬ p true 1 2 := fun t => c489 h _x26 _x25 _x41 h1 t _x31
  have h3 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h2)
  have h4 : ¬ p true 3 6 := fun t => c609 h _x26 _x25 _x41 t _x29 _x31
  have h5 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h4)
  have h6 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h7 : ¬ p true 0 1 := fun t => c409 h _x25 t _x31 h6 h1 _x41
  have h8 : ¬ p true 3 4 := fun t => c809 h _x31 _x29 t _x41 h1 h6
  have h9 : ¬ p true 1 6 := fun t => c8145 h t h6 _x3 _x9 h0 h1 h5 _x25 _x31 _x41 _x26
  have h10 : ¬ p false 0 2 := fun t => c8146 h t h9 h8 h7 _x14 _x16 _x3 _x9 h0 h2 h1 h5 _x25 _x31 _x26 _x29
  have h11 : p true 0 2 := Classical.byContradiction (fun t => c2 h h10 t)
  have h12 : ¬ p true 1 4 := fun t => c463 h _x26 h11 h1 _x41 t _x31
  have h13 : p true 0 3 := Classical.byContradiction (fun t => c8147 h t h12 h9 h8 h7 h2 h1 h4 _x25 _x41 _x26)
  have h14 : ¬ p true 5 6 := fun t => c557 h _x25 h13 _x29 _x31 t _x41
  have h15 : ¬ p true 2 4 := fun t => c113 h _x25 h13 _x29 _x31 h6 t
  have h16 : ¬ p true 3 5 := fun t => c693 h _x25 h13 t h6 h1 _x41
  have h17 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h14)
  have h18 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h15)
  have h19 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h16)
  exact c754 h h0 h3 h18 _x16 h19 h17
theorem c8149 (_x35 : p true 2 5) (_x16 : p false 3 4) (_x3 : p false 0 3) (_x9 : p false 1 4) (_x25 : p true 0 4) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c8139 h t _x25 _x31 _x41 _x26 _x29)
  have h1 : ¬ p true 3 6 := fun t => c609 h _x26 _x25 _x41 t _x29 _x31
  have h2 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h1)
  have h3 : p false 1 6 := Classical.byContradiction (fun t => c8144 h t _x25 _x31 _x41 _x26 _x29)
  have h4 : ¬ p true 1 2 := fun t => c489 h _x26 _x25 _x41 h0 t _x31
  have h5 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h4)
  have h6 : p false 2 5 := Classical.byContradiction (fun t => c8148 h t _x16 _x3 _x9 _x25 _x31 _x41 _x26 _x29)
  have h7 : ¬ p false 4 5 := fun t => c770 h h3 h5 h6 t _x16 h2
  have h8 : p true 4 5 := Classical.byContradiction (fun t => c19 h h7 t)
  have h9 : ¬ p true 2 3 := fun t => c799 h _x31 _x29 t h0 _x41 h8
  have h10 : ¬ p false 5 6 := fun t => c774 h _x9 h5 h6 t h2 _x16
  have h11 : p true 5 6 := Classical.byContradiction (fun t => c21 h h10 t)
  have h12 : ¬ p true 0 3 := fun t => c557 h _x25 t _x29 _x31 h11 _x41
  have h13 : ¬ p true 0 1 := fun t => c409 h _x25 t _x31 _x35 h0 _x41
  have h14 : ¬ p true 3 4 := fun t => c809 h _x31 _x29 t _x41 h0 _x35
  have h15 : ¬ p true 1 6 := fun t => c8145 h t _x35 _x3 _x9 h3 h0 h2 _x25 _x31 _x41 _x26
  have h16 : p true 1 4 := Classical.byContradiction (fun t => c1255 h h13 h4 t h15 h12 h9 h14 h1)
  have h17 : ¬ p true 0 2 := fun t => c463 h _x26 t h0 _x41 h16 _x31
  have h18 : ¬ p true 0 6 := fun t => c471 h t _x25 h16 _x31 _x35 h0
  have h19 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h17)
  have h20 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h18)
  exact c194 h h20 h19 h5 _x9 _x16 h2
theorem c8150 (_x22 : ¬ p true 0 1) (_x37 : ¬ p true 3 4) (_x32 : ¬ p true 1 6) (_x14 : p false 2 5) (_x16 : p false 3 4) (_x9 : p false 1 4) (_x25 : p true 0 4) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c8139 h t _x25 _x31 _x41 _x26 _x29)
  have h1 : ¬ p true 3 6 := fun t => c609 h _x26 _x25 _x41 t _x29 _x31
  have h2 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h1)
  have h3 : p false 1 6 := Classical.byContradiction (fun t => c8144 h t _x25 _x31 _x41 _x26 _x29)
  have h4 : ¬ p true 1 2 := fun t => c489 h _x26 _x25 _x41 h0 t _x31
  have h5 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h4)
  have h6 : ¬ p false 4 5 := fun t => c770 h h3 h5 _x14 t _x16 h2
  have h7 : p true 4 5 := Classical.byContradiction (fun t => c19 h h6 t)
  have h8 : ¬ p true 2 3 := fun t => c799 h _x31 _x29 t h0 _x41 h7
  have h9 : ¬ p false 5 6 := fun t => c774 h _x9 h5 _x14 t h2 _x16
  have h10 : p true 5 6 := Classical.byContradiction (fun t => c21 h h9 t)
  have h11 : ¬ p true 0 3 := fun t => c557 h _x25 t _x29 _x31 h10 _x41
  have h12 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h13 : p true 1 4 := Classical.byContradiction (fun t => c1255 h _x22 h4 t _x32 h11 h8 _x37 h1)
  have h14 : ¬ p true 0 2 := fun t => c463 h _x26 t h0 _x41 h13 _x31
  have h15 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h14)
  have h16 : ¬ p false 0 6 := fun t => c194 h t h15 h5 _x9 _x16 h2
  have h17 : ¬ p false 3 5 := fun t => c304 h h15 h12 h3 h2 t _x14
  exact c6727 h h17 h16 _x29
theorem c8151 (_x37 : ¬ p true 3 4) (_x32 : ¬ p true 1 6) (_x35 : ¬ p true 2 5) (_x14 : p false 2 5) (_x16 : p false 3 4) (_x9 : p false 1 4) (_x25 : p true 0 4) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 3 6 := fun t => c609 h _x26 _x25 _x41 t _x29 _x31
  have h1 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h0)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c8139 h t _x25 _x31 _x41 _x26 _x29)
  have h3 : ¬ p true 1 2 := fun t => c489 h _x26 _x25 _x41 h2 t _x31
  have h4 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h3)
  have h5 : ¬ p false 5 6 := fun t => c774 h _x9 h4 _x14 t h1 _x16
  have h6 : p true 5 6 := Classical.byContradiction (fun t => c21 h h5 t)
  have h7 : ¬ p true 0 3 := fun t => c557 h _x25 t _x29 _x31 h6 _x41
  have h8 : p false 1 6 := Classical.byContradiction (fun t => c8144 h t _x25 _x31 _x41 _x26 _x29)
  have h9 : ¬ p false 4 5 := fun t => c770 h h8 h4 _x14 t _x16 h1
  have h10 : p true 4 5 := Classical.byContradiction (fun t => c19 h h9 t)
  have h11 : p true 0 1 := Classical.byContradiction (fun t => c8150 h t _x37 _x32 _x14 _x16 _x9 _x25 _x31 _x41 _x26 _x29)
  have h12 : ¬ p true 3 5 := fun t => c509 h _x25 h11 _x29 t h6 _x41
  have h13 : ¬ p true 2 4 := fun t => c415 h _x25 h11 _x31 h6 h2 t
  have h14 : ¬ p true 0 2 := fun t => c413 h t h11 _x31 h10 _x41 h2
  exact c8040 h h13 h10 h14 _x35 h7 _x37 h11 h12 h0 _x41 _x26
theorem c8152 (_x32 : ¬ p true 1 6) (_x35 : ¬ p true 2 5) (_x14 : p false 2 5) (_x16 : p false 3 4) (_x9 : p false 1 4) (_x25 : p true 0 4) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 3 6 := fun t => c609 h _x26 _x25 _x41 t _x29 _x31
  have h1 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h0)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c8139 h t _x25 _x31 _x41 _x26 _x29)
  have h3 : ¬ p true 1 2 := fun t => c489 h _x26 _x25 _x41 h2 t _x31
  have h4 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h3)
  have h5 : ¬ p false 5 6 := fun t => c774 h _x9 h4 _x14 t h1 _x16
  have h6 : p true 5 6 := Classical.byContradiction (fun t => c21 h h5 t)
  have h7 : p false 1 6 := Classical.byContradiction (fun t => c8144 h t _x25 _x31 _x41 _x26 _x29)
  have h8 : p true 3 4 := Classical.byContradiction (fun t => c8151 h t _x32 _x35 _x14 _x16 _x9 _x25 _x31 _x41 _x26 _x29)
  have h9 : ¬ p true 0 6 := fun t => c611 h t _x26 _x31 _x29 h8 _x41
  have h10 : ¬ p true 0 2 := fun t => c8120 h t h8 h4 h7 _x9 _x25 _x31 _x41 _x26 _x29
  have h11 : ¬ p true 2 4 := fun t => c805 h _x31 _x29 h8 t h2 h6
  exact c8121 h h11 h3 _x32 h10 h9 h8 h4 h7 _x9 h0 _x25 _x31 _x41 _x29
theorem c8153 (_x16 : p false 3 4) (_x3 : p false 0 3) (_x9 : p false 1 4) (_x25 : p true 0 4) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 1 6 := Classical.byContradiction (fun t => c8144 h t _x25 _x31 _x41 _x26 _x29)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c8139 h t _x25 _x31 _x41 _x26 _x29)
  have h2 : ¬ p true 1 2 := fun t => c489 h _x26 _x25 _x41 h1 t _x31
  have h3 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h2)
  have h4 : ¬ p true 3 6 := fun t => c609 h _x26 _x25 _x41 t _x29 _x31
  have h5 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h4)
  have h6 : p false 2 5 := Classical.byContradiction (fun t => c8148 h t _x16 _x3 _x9 _x25 _x31 _x41 _x26 _x29)
  have h7 : ¬ p false 5 6 := fun t => c774 h _x9 h3 h6 t h5 _x16
  have h8 : ¬ p false 4 5 := fun t => c770 h h0 h3 h6 t _x16 h5
  have h9 : p true 5 6 := Classical.byContradiction (fun t => c21 h h7 t)
  have h10 : p true 4 5 := Classical.byContradiction (fun t => c19 h h8 t)
  have h11 : ¬ p true 0 3 := fun t => c557 h _x25 t _x29 _x31 h9 _x41
  have h12 : ¬ p true 2 5 := fun t => c8149 h t _x16 _x3 _x9 _x25 _x31 _x41 _x26 _x29
  have h13 : p true 1 6 := Classical.byContradiction (fun t => c8152 h t h12 h6 _x16 _x9 _x25 _x31 _x41 _x26 _x29)
  have h14 : ¬ p true 3 5 := fun t => c607 h _x26 _x25 _x41 h13 _x29 t
  have h15 : ¬ p true 2 4 := fun t => c481 h _x26 _x25 t h1 h13 _x31
  have h16 : ¬ p true 3 4 := fun t => c597 h _x26 _x25 t _x29 h13 h9
  have h17 : ¬ p true 0 2 := fun t => c461 h _x25 t h1 h13 _x31 h10
  exact c1458 h h17 h2 h15 h12 h11 h16 h14 h4
theorem c8154 (_x3 : p false 0 3) (_x9 : p false 1 4) (_x25 : p true 0 4) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 1 6 := Classical.byContradiction (fun t => c8144 h t _x25 _x31 _x41 _x26 _x29)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c8139 h t _x25 _x31 _x41 _x26 _x29)
  have h2 : ¬ p true 1 2 := fun t => c489 h _x26 _x25 _x41 h1 t _x31
  have h3 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h2)
  have h4 : ¬ p true 3 6 := fun t => c609 h _x26 _x25 _x41 t _x29 _x31
  have h5 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h4)
  have h6 : ¬ p false 3 4 := fun t => c8153 h t _x3 _x9 _x25 _x31 _x41 _x26 _x29
  have h7 : p true 3 4 := Classical.byContradiction (fun t => c16 h h6 t)
  have h8 : ¬ p true 0 6 := fun t => c611 h t _x26 _x31 _x29 h7 _x41
  have h9 : ¬ p true 2 5 := fun t => c809 h _x31 _x29 h7 _x41 h1 t
  have h10 : ¬ p true 0 2 := fun t => c8120 h t h7 h3 h0 _x9 _x25 _x31 _x41 _x26 _x29
  have h11 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h8)
  have h12 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h9)
  have h13 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h10)
  have h14 : ¬ p false 3 5 := fun t => c364 h h11 _x3 t h12 h3 h0
  have h15 : ¬ p false 2 4 := fun t => c212 h _x3 h13 t _x9 h0 h5
  have h16 : ¬ p false 4 5 := fun t => c454 h h11 h13 h12 t _x9 h0
  have h17 : p true 3 5 := Classical.byContradiction (fun t => c17 h h14 t)
  have h18 : p true 2 4 := Classical.byContradiction (fun t => c13 h h15 t)
  have h19 : p true 4 5 := Classical.byContradiction (fun t => c19 h h16 t)
  have h20 : ¬ p true 1 6 := fun t => c607 h _x26 _x25 _x41 t _x29 h17
  have h21 : ¬ p true 5 6 := fun t => c805 h _x31 _x29 h7 h18 h1 t
  exact c6922 h _x29 _x31 h18 h10 h21 h2 h8 h1 _x41 h19 h9 h20
theorem c8155 (_x37 : p true 3 4) (_x32 : ¬ p true 1 6) (_x9 : p false 1 4) (_x25 : p true 0 4) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 0 3 := fun t => c8154 h t _x9 _x25 _x31 _x41 _x26 _x29
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c3 h h0 t)
  have h2 : ¬ p true 5 6 := fun t => c557 h _x25 h1 _x29 _x31 t _x41
  have h3 : p false 1 6 := Classical.byContradiction (fun t => c8144 h t _x25 _x31 _x41 _x26 _x29)
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c8139 h t _x25 _x31 _x41 _x26 _x29)
  have h5 : ¬ p true 1 2 := fun t => c489 h _x26 _x25 _x41 h4 t _x31
  have h6 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h5)
  have h7 : ¬ p true 3 6 := fun t => c609 h _x26 _x25 _x41 t _x29 _x31
  have h8 : ¬ p true 0 6 := fun t => c611 h t _x26 _x31 _x29 _x37 _x41
  have h9 : ¬ p true 2 5 := fun t => c809 h _x31 _x29 _x37 _x41 h4 t
  have h10 : ¬ p true 0 2 := fun t => c8120 h t _x37 h6 h3 _x9 _x25 _x31 _x41 _x26 _x29
  have h11 : p true 2 4 := Classical.byContradiction (fun t => c1600 h h10 h5 t h9 h8 _x32 h7 h2)
  have h12 : p true 2 3 := Classical.byContradiction (fun t => c1605 h h10 h5 t h9 h8 _x32 h7 h2)
  exact c137 h _x26 _x25 h11 h12 _x29 _x31
theorem c8156 (_x16 : p false 3 4) (_x24 : p true 0 3) (_x9 : p false 1 4) (_x7 : p false 1 2) (_x36 : p true 2 6) (_x18 : p false 3 6) (_x25 : p true 0 4) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 5 6 := fun t => c557 h _x25 _x24 _x29 _x31 t _x41
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h0)
  have h2 : ¬ p false 2 5 := fun t => c774 h _x9 _x7 t h1 _x18 _x16
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h h2 t)
  have h4 : ¬ p true 0 1 := fun t => c409 h _x25 t _x31 h3 _x36 _x41
  have h5 : ¬ p true 3 5 := fun t => c693 h _x25 _x24 t h3 _x36 _x41
  have h6 : ¬ p true 0 6 := fun t => c351 h t _x24 _x29 _x31 h3 _x36
  have h7 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h4)
  have h8 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h5)
  have h9 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h6)
  exact c514 h h9 h7 _x9 _x16 h8 h1
theorem c8157 (_x9 : p false 1 4) (_x25 : p true 0 4) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c8139 h t _x25 _x31 _x41 _x26 _x29)
  have h1 : ¬ p true 1 2 := fun t => c489 h _x26 _x25 _x41 h0 t _x31
  have h2 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h1)
  have h3 : ¬ p true 3 6 := fun t => c609 h _x26 _x25 _x41 t _x29 _x31
  have h4 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h3)
  have h5 : ¬ p false 0 3 := fun t => c8154 h t _x9 _x25 _x31 _x41 _x26 _x29
  have h6 : p true 0 3 := Classical.byContradiction (fun t => c3 h h5 t)
  have h7 : ¬ p false 3 4 := fun t => c8156 h t h6 _x9 h2 h0 h4 _x25 _x31 _x41 _x29
  have h8 : p true 3 4 := Classical.byContradiction (fun t => c16 h h7 t)
  have h9 : ¬ p true 1 6 := fun t => c569 h _x26 h6 h8 _x41 t _x31
  exact c8155 h h8 h9 _x9 _x25 _x31 _x41 _x26 _x29
theorem c8158 (_x37 : p true 3 4) (_x25 : p true 0 4) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 1 4 := fun t => c8157 h t _x25 _x31 _x41 _x26 _x29
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c9 h h0 t)
  have h2 : p false 1 6 := Classical.byContradiction (fun t => c8144 h t _x25 _x31 _x41 _x26 _x29)
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c8139 h t _x25 _x31 _x41 _x26 _x29)
  have h4 : ¬ p true 1 2 := fun t => c489 h _x26 _x25 _x41 h3 t _x31
  have h5 : ¬ p true 2 5 := fun t => c809 h _x31 _x29 _x37 _x41 h3 t
  have h6 : ¬ p false 3 5 := fun t => c8015 h h5 h4 h2 _x37 _x25 _x31 _x41 _x26 h1 _x29 t
  exact c8099 h h6 h5 h0 _x25 _x31 _x41 _x26 _x29
theorem c8159 (_x24 : p true 0 3) (_x35 : ¬ p true 2 5) (_x25 : p true 0 4) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 3 6 := fun t => c609 h _x26 _x25 _x41 t _x29 _x31
  have h1 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h0)
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c8139 h t _x25 _x31 _x41 _x26 _x29)
  have h4 : ¬ p false 1 4 := fun t => c8157 h t _x25 _x31 _x41 _x26 _x29
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c9 h h4 t)
  have h6 : ¬ p true 0 2 := fun t => c463 h _x26 t h3 _x41 h5 _x31
  have h7 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h6)
  have h8 : p false 1 6 := Classical.byContradiction (fun t => c8144 h t _x25 _x31 _x41 _x26 _x29)
  have h9 : p false 3 5 := Classical.byContradiction (fun t => c8099 h t _x35 h4 _x25 _x31 _x41 _x26 _x29)
  have h10 : ¬ p false 0 1 := fun t => c304 h h7 t h8 h1 h9 h2
  have h11 : p true 0 1 := Classical.byContradiction (fun t => c1 h h10 t)
  have h12 : ¬ p true 3 4 := fun t => c8158 h t _x25 _x31 _x41 _x26 _x29
  have h13 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h12)
  have h14 : ¬ p true 1 2 := fun t => c489 h _x26 _x25 _x41 h3 t _x31
  have h15 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h14)
  have h16 : ¬ p false 4 5 := fun t => c770 h h8 h15 h2 t h13 h1
  have h17 : p true 4 5 := Classical.byContradiction (fun t => c19 h h16 t)
  have h18 : ¬ p true 5 6 := fun t => c557 h _x25 _x24 _x29 _x31 t _x41
  have h19 : ¬ p true 1 6 := fun t => c559 h _x26 _x24 _x29 t _x41 h17
  have h20 : ¬ p true 0 6 := fun t => c555 h t _x24 _x29 _x31 h17 _x41
  exact c6925 h h14 h18 h20 h0 _x31 h11 h6 _x24 h17 _x35 h19
theorem c8160 (_x35 : ¬ p true 2 5) (_x25 : p true 0 4) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 3 4 := fun t => c8158 h t _x25 _x31 _x41 _x26 _x29
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c8139 h t _x25 _x31 _x41 _x26 _x29)
  have h2 : ¬ p false 1 4 := fun t => c8157 h t _x25 _x31 _x41 _x26 _x29
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c9 h h2 t)
  have h4 : ¬ p true 0 2 := fun t => c463 h _x26 t h1 _x41 h3 _x31
  have h5 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h4)
  have h6 : p false 1 6 := Classical.byContradiction (fun t => c8144 h t _x25 _x31 _x41 _x26 _x29)
  have h7 : ¬ p true 1 2 := fun t => c489 h _x26 _x25 _x41 h1 t _x31
  have h8 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h7)
  have h9 : ¬ p true 3 6 := fun t => c609 h _x26 _x25 _x41 t _x29 _x31
  have h10 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h9)
  have h11 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h12 : p false 3 5 := Classical.byContradiction (fun t => c8099 h t _x35 h2 _x25 _x31 _x41 _x26 _x29)
  have h13 : ¬ p false 0 1 := fun t => c304 h h5 t h6 h10 h12 h11
  have h14 : p true 0 1 := Classical.byContradiction (fun t => c1 h h13 t)
  have h15 : ¬ p true 0 3 := fun t => c8159 h t _x35 _x25 _x31 _x41 _x26 _x29
  have h16 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h15)
  have h17 : ¬ p false 5 6 := fun t => c320 h h16 h5 h8 h6 t h12
  have h18 : p true 5 6 := Classical.byContradiction (fun t => c21 h h17 t)
  have h19 : ¬ p true 3 5 := fun t => c509 h _x25 h14 _x29 t h18 _x41
  have h20 : ¬ p true 2 4 := fun t => c415 h _x25 h14 _x31 h18 h1 t
  exact c1458 h h4 h7 h20 _x35 h15 h0 h19 h9
theorem c8161 (_x25 : p true 0 4) (_x31 : p true 1 5) (_x29 : p true 1 3) (_x26 : p true 0 5) (_x41 : p true 4 6) : False := by
  have h0 : ¬ p true 3 6 := fun t => c609 h _x26 _x25 _x41 t _x29 _x31
  have h1 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h0)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c8139 h t _x25 _x31 _x41 _x26 _x29)
  have h3 : ¬ p true 1 2 := fun t => c489 h _x26 _x25 _x41 h2 t _x31
  have h4 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h3)
  have h5 : p false 1 6 := Classical.byContradiction (fun t => c8144 h t _x25 _x31 _x41 _x26 _x29)
  have h6 : ¬ p false 1 4 := fun t => c8157 h t _x25 _x31 _x41 _x26 _x29
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c9 h h6 t)
  have h8 : ¬ p true 0 2 := fun t => c463 h _x26 t h2 _x41 h7 _x31
  have h9 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h8)
  have h10 : ¬ p true 3 4 := fun t => c8158 h t _x25 _x31 _x41 _x26 _x29
  have h11 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h10)
  have h12 : ¬ p false 0 4 := fun t => c198 h t h9 h4 h5 h1 h11
  have h13 : p true 2 5 := Classical.byContradiction (fun t => c8160 h t _x25 _x31 _x41 _x26 _x29)
  have h14 : ¬ p true 0 1 := fun t => c409 h _x25 t _x31 h13 h2 _x41
  have h15 : ¬ p true 2 3 := fun t => c133 h _x26 _x25 h7 _x29 t h13
  have h16 : ¬ p true 3 5 := fun t => c813 h h7 _x29 t h13 h2 _x41
  have h17 : ¬ p true 0 6 := fun t => c471 h t _x25 h7 _x31 h13 h2
  have h18 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h14)
  have h19 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h15)
  have h20 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h16)
  have h21 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h17)
  have h22 : ¬ p false 2 4 := fun t => c184 h h9 h18 h5 h1 h11 t
  have h23 : ¬ p false 4 6 := fun t => c188 h h9 h18 h5 t h11 h19
  have h24 : ¬ p false 0 5 := fun t => c380 h h21 t h20 h19 h4 h5
  have h25 : ¬ p false 2 5 := fun t => c304 h h9 h18 h5 h1 h20 t
  have h26 : ¬ p false 5 6 := fun t => c262 h h21 h18 h4 h19 h20 t
  have h27 : ¬ p false 1 5 := fun t => c314 h h21 h9 h4 t h20 h1
  exact c1780 h h12 h6 h22 h23 h24 h27 h25 h26
theorem c8162 (_x36 : p true 2 6) (_x24 : p true 0 3) (_x2 : p false 0 2) (_x18 : p false 3 6) (_x7 : p false 1 2) (_x35 : p true 2 5) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 4 := fun t => c8161 h t _x31 _x29 _x26 _x41
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h0)
  have h2 : ¬ p true 3 4 := fun t => c809 h _x31 _x29 t _x41 _x36 _x35
  have h3 : ¬ p true 1 6 := fun t => c353 h _x26 _x24 _x29 t _x36 _x35
  have h4 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h2)
  have h5 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h3)
  exact c198 h h1 _x2 _x7 h5 _x18 h4
theorem c8163 (_x30 : p true 1 4) (_x11 : p false 1 6) (_x6 : p false 0 6) (_x15 : p false 2 6) (_x2 : p false 0 2) (_x1 : p false 0 1) (_x18 : p false 3 6) (_x7 : p false 1 2) (_x35 : p true 2 5) (_x4 : p false 0 4) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 3 4 := fun t => c150 h _x4 _x1 _x7 _x15 _x18 t
  have h1 : ¬ p false 0 3 := fun t => c4881 h _x4 t _x1 _x2
  have h2 : p true 0 3 := Classical.byContradiction (fun t => c3 h h1 t)
  have h3 : ¬ p true 5 6 := fun t => c553 h _x26 h2 _x29 _x30 _x41 t
  have h4 : ¬ p true 2 4 := fun t => c111 h _x26 h2 _x29 _x30 t _x35
  have h5 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h3)
  have h6 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h4)
  have h7 : ¬ p false 4 5 := fun t => c428 h _x2 _x1 _x11 h5 t h6
  have h8 : ¬ p false 1 5 := fun t => c414 h _x4 _x1 t h5 _x15 h6
  have h9 : ¬ p false 0 5 := fun t => c476 h t _x4 h6 _x7 _x11 h5
  have h10 : ¬ p false 2 5 := fun t => c426 h _x4 _x1 _x11 h5 t h6
  have h11 : ¬ p false 2 3 := fun t => c182 h _x4 _x1 _x11 _x18 t h6
  have h12 : ¬ p false 1 3 := fun t => c254 h _x6 _x4 h6 _x7 t _x18
  exact c1686 h h1 h12 h11 h0 h9 h8 h10 h7
theorem c8164 (_x21 : p false 5 6) (_x14 : ¬ p false 2 5) (_x8 : ¬ p false 1 3) (_x12 : ¬ p false 2 3) (_x9 : p false 1 4) (_x6 : p false 0 6) (_x16 : ¬ p false 3 4) (_x15 : p false 2 6) (_x3 : ¬ p false 0 3) (_x2 : p false 0 2) (_x7 : p false 1 2) (_x4 : p false 0 4) : False := by
  have h0 : ¬ p false 4 5 := fun t => c430 h _x6 _x2 _x7 _x9 t _x21
  have h1 : ¬ p false 1 5 := fun t => c464 h _x4 _x2 _x15 _x21 t _x9
  have h2 : ¬ p false 0 5 := fun t => c468 h t _x4 _x9 _x7 _x15 _x21
  exact c1686 h _x3 _x8 _x12 _x16 h2 h1 _x14 h0
theorem c8165 (_x14 : ¬ p false 2 5) (_x8 : ¬ p false 1 3) (_x12 : ¬ p false 2 3) (_x9 : p false 1 4) (_x11 : p false 1 6) (_x6 : p false 0 6) (_x16 : ¬ p false 3 4) (_x15 : p false 2 6) (_x2 : p false 0 2) (_x1 : p false 0 1) (_x7 : p false 1 2) (_x4 : p false 0 4) (_x41 : p true 4 6) (_x26 : p true 0 5) : False := by
  have h0 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h1 : ¬ p false 0 3 := fun t => c4881 h _x4 t _x1 _x2
  have h2 : p true 0 3 := Classical.byContradiction (fun t => c3 h h1 t)
  have h3 : ¬ p false 5 6 := fun t => c8164 h t _x14 _x8 _x12 _x9 _x6 _x16 _x15 h1 _x2 _x7 _x4
  have h4 : p true 5 6 := Classical.byContradiction (fun t => c21 h h3 t)
  have h5 : ¬ p true 2 4 := fun t => c673 h _x26 h2 h0 t _x41 h4
  have h6 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h5)
  have h7 : p false 1 5 := Classical.byContradiction (fun t => c2195 h _x1 _x11 _x15 _x14 _x7 t h6 _x4 _x6 _x2 _x9)
  have h8 : ¬ p false 0 5 := fun t => c492 h _x6 t h7 _x9 h6 _x15
  have h9 : ¬ p false 4 5 := fun t => c410 h _x6 _x1 h7 t h6 _x15
  exact c1683 h h1 _x8 _x12 _x16 h8 _x14 h9 h3
theorem c8166 (_x2 : p false 0 2) (_x1 : p false 0 1) (_x18 : p false 3 6) (_x7 : p false 1 2) (_x35 : p true 2 5) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 4 := fun t => c8161 h t _x31 _x29 _x26 _x41
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h0)
  have h2 : ¬ p false 0 3 := fun t => c4881 h h1 t _x1 _x2
  have h3 : p true 0 3 := Classical.byContradiction (fun t => c3 h h2 t)
  have h4 : ¬ p true 2 6 := fun t => c8162 h t h3 _x2 _x18 _x7 _x35 _x31 _x41 _x26 _x29
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h4)
  have h6 : ¬ p false 3 4 := fun t => c150 h h1 _x1 _x7 h5 _x18 t
  have h7 : p true 3 4 := Classical.byContradiction (fun t => c16 h h6 t)
  have h8 : ¬ p true 0 6 := fun t => c611 h t _x26 _x31 _x29 h7 _x41
  have h9 : ¬ p true 1 6 := fun t => c569 h _x26 h3 h7 _x41 t _x31
  have h10 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h8)
  have h11 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h9)
  have h12 : ¬ p true 1 4 := fun t => c8163 h t h11 h10 h5 _x2 _x1 _x18 _x7 _x35 h1 _x41 _x26 _x29
  have h13 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h12)
  have h14 : ¬ p false 2 3 := fun t => c208 h h1 _x2 t _x18 h11 h13
  have h15 : ¬ p false 1 3 := fun t => c222 h h1 _x2 h5 _x18 t h13
  have h16 : p false 2 5 := Classical.byContradiction (fun t => c8165 h t h15 h14 h13 h11 h10 h6 h5 _x2 _x1 _x7 h1 _x41 _x26)
  have h17 : ¬ p false 1 5 := fun t => c470 h h10 h1 h13 t h16 h5
  have h18 : ¬ p false 0 5 := fun t => c472 h t h1 h13 h11 h5 h16
  have h19 : ¬ p false 4 5 := fun t => c484 h h10 h1 t h16 _x7 h11
  have h20 : ¬ p false 5 6 := fun t => c456 h h1 _x2 h16 t h11 h13
  exact c1684 h h2 h15 h14 h6 h18 h17 h19 h20
theorem c8167 (_x11 : p false 1 6) (_x13 : p false 2 4) (_x6 : p false 0 6) (_x15 : p false 2 6) (_x23 : p true 0 2) (_x1 : p false 0 1) (_x18 : p false 3 6) (_x7 : p false 1 2) (_x35 : p true 2 5) (_x4 : p false 0 4) (_x31 : p true 1 5) (_x41 : p true 4 6) : False := by
  have h0 : ¬ p false 1 3 := fun t => c254 h _x6 _x4 _x13 _x7 t _x18
  have h1 : ¬ p false 3 4 := fun t => c150 h _x4 _x1 _x7 _x15 _x18 t
  have h2 : p true 3 4 := Classical.byContradiction (fun t => c16 h h1 t)
  have h3 : ¬ p false 0 3 := fun t => c246 h _x4 t _x18 _x11 _x7 _x13
  have h4 : ¬ p false 2 3 := fun t => c182 h _x4 _x1 _x11 _x18 t _x13
  have h5 : p true 0 3 := Classical.byContradiction (fun t => c3 h h3 t)
  have h6 : ¬ p true 1 4 := fun t => c101 h h5 _x23 _x35 _x31 t h2
  have h7 : ¬ p true 5 6 := fun t => c657 h h5 _x23 _x35 t _x41 h2
  have h8 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h6)
  have h9 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h7)
  have h10 : ¬ p false 2 5 := fun t => c466 h _x6 _x4 h8 _x7 t h9
  have h11 : ¬ p false 0 5 := fun t => c468 h t _x4 h8 _x7 _x15 h9
  have h12 : ¬ p false 1 5 := fun t => c414 h _x4 _x1 t h9 _x15 _x13
  have h13 : ¬ p false 4 5 := fun t => c392 h _x4 _x1 _x7 _x15 h9 t
  exact c1686 h h3 h0 h4 h1 h11 h12 h10 h13
theorem c8168 (_x36 : ¬ p true 2 6) (_x22 : ¬ p true 0 1) (_x18 : p false 3 6) (_x28 : ¬ p true 1 2) (_x35 : p true 2 5) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h2 : ¬ p false 0 2 := fun t => c8166 h t h1 _x18 h0 _x35 _x31 _x41 _x26 _x29
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c2 h h2 t)
  have h4 : ¬ p true 0 4 := fun t => c8161 h t _x31 _x29 _x26 _x41
  have h5 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h4)
  have h6 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h7 : ¬ p false 3 4 := fun t => c150 h h5 h1 h0 h6 _x18 t
  have h8 : p true 3 4 := Classical.byContradiction (fun t => c16 h h7 t)
  have h9 : ¬ p true 0 6 := fun t => c611 h t _x26 _x31 _x29 h8 _x41
  have h10 : ¬ p true 2 4 := fun t => c95 h _x26 h3 t h8 _x29 _x31
  have h11 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h9)
  have h12 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h10)
  have h13 : ¬ p false 1 6 := fun t => c8167 h t h12 h11 h6 h3 h1 _x18 h0 _x35 h5 _x31 _x41
  have h14 : p true 1 6 := Classical.byContradiction (fun t => c11 h h13 t)
  have h15 : ¬ p true 2 3 := fun t => c851 h h14 _x31 _x35 t h8 _x41
  have h16 : ¬ p true 0 3 := fun t => c569 h _x26 t h8 _x41 h14 _x31
  exact c955 h _x22 h16 h4 h9 _x28 h15 h10 _x36
theorem c8169 (_x11 : ¬ p false 1 6) (_x36 : p true 2 6) (_x1 : p false 0 1) (_x18 : p false 3 6) (_x7 : p false 1 2) (_x35 : p true 2 5) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 4 := fun t => c8161 h t _x31 _x29 _x26 _x41
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h0)
  have h2 : ¬ p true 3 4 := fun t => c809 h _x31 _x29 t _x41 _x36 _x35
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h2)
  have h4 : ¬ p false 2 6 := fun t => c150 h h1 _x1 _x7 t _x18 h3
  have h5 : ¬ p false 0 2 := fun t => c8166 h t _x1 _x18 _x7 _x35 _x31 _x41 _x26 _x29
  have h6 : p true 0 2 := Classical.byContradiction (fun t => c2 h h5 t)
  have h7 : ¬ p true 1 4 := fun t => c463 h _x26 h6 _x36 _x41 t _x31
  have h8 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h7)
  have h9 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h10 : ¬ p true 3 5 := fun t => c339 h _x26 h6 _x36 h9 _x29 t
  have h11 : ¬ p true 0 3 := fun t => c353 h _x26 t _x29 h9 _x36 _x35
  have h12 : ¬ p true 2 4 := fun t => c449 h _x26 h6 t _x41 h9 _x31
  have h13 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h10)
  have h14 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h11)
  have h15 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h12)
  have h16 : ¬ p false 4 5 := fun t => c28 h h14 _x1 _x7 h15 t h13
  have h17 : ¬ p false 2 5 := fun t => c128 h h1 h14 h13 t _x7 h8
  have h18 : ¬ p false 0 5 := fun t => c26 h t _x1 _x7 h15 h3 h13
  have h19 : ¬ p false 1 5 := fun t => c126 h h1 h14 h13 t _x7 h15
  have h20 : ¬ p false 4 6 := fun t => c148 h h14 _x1 _x7 h15 t _x18
  have h21 : ¬ p false 0 6 := fun t => c146 h t _x1 _x7 h15 h3 _x18
  exact c1880 h h18 h19 h17 h16 h21 _x11 h4 h20
theorem c8170 (_x27 : p true 0 6) (_x22 : ¬ p true 0 1) (_x39 : ¬ p true 3 6) (_x28 : ¬ p true 1 2) (_x35 : p true 2 5) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h1 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c8168 h t _x22 h1 _x28 _x35 _x31 _x41 _x26 _x29)
  have h4 : p false 1 6 := Classical.byContradiction (fun t => c8169 h t h3 h2 h1 h0 _x35 _x31 _x41 _x26 _x29)
  have h5 : ¬ p false 0 2 := fun t => c8166 h t h2 h1 h0 _x35 _x31 _x41 _x26 _x29
  have h6 : p true 0 2 := Classical.byContradiction (fun t => c2 h h5 t)
  have h7 : ¬ p true 1 4 := fun t => c463 h _x26 h6 h3 _x41 t _x31
  have h8 : ¬ p true 3 4 := fun t => c809 h _x31 _x29 t _x41 h3 _x35
  have h9 : ¬ p true 0 4 := fun t => c8161 h t _x31 _x29 _x26 _x41
  have h10 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h9)
  have h11 : ¬ p true 2 3 := fun t => c373 h _x27 _x26 _x31 _x29 t h3
  have h12 : ¬ p true 0 3 := fun t => c351 h _x27 t _x29 _x31 _x35 h3
  have h13 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h11)
  have h14 : p true 1 6 := Classical.byContradiction (fun t => c1255 h _x22 _x28 h7 t h12 h11 h8 _x39)
  have h15 : ¬ p false 2 4 := fun t => c182 h h10 h2 h4 h1 h13 t
  have h16 : ¬ p true 2 4 := fun t => c449 h _x26 h6 t _x41 h14 _x31
  exact c13 h h15 h16
theorem c8171 (_x22 : ¬ p true 0 1) (_x39 : ¬ p true 3 6) (_x28 : ¬ p true 1 2) (_x35 : p true 2 5) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h1 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h2 : ¬ p true 0 4 := fun t => c8161 h t _x31 _x29 _x26 _x41
  have h3 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h2)
  have h4 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h5 : ¬ p false 0 2 := fun t => c8166 h t h4 h0 h1 _x35 _x31 _x41 _x26 _x29
  have h6 : p true 0 2 := Classical.byContradiction (fun t => c2 h h5 t)
  have h7 : p true 2 6 := Classical.byContradiction (fun t => c8168 h t _x22 h0 _x28 _x35 _x31 _x41 _x26 _x29)
  have h8 : ¬ p true 3 4 := fun t => c809 h _x31 _x29 t _x41 h7 _x35
  have h9 : ¬ p true 1 4 := fun t => c463 h _x26 h6 h7 _x41 t _x31
  have h10 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h8)
  have h11 : p false 1 6 := Classical.byContradiction (fun t => c8169 h t h7 h4 h0 h1 _x35 _x31 _x41 _x26 _x29)
  have h12 : ¬ p true 0 6 := fun t => c8170 h t _x22 _x39 _x28 _x35 _x31 _x41 _x26 _x29
  have h13 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h12)
  have h14 : ¬ p false 2 4 := fun t => c146 h h13 h4 h1 t h10 h0
  have h15 : ¬ p false 2 3 := fun t => c260 h h13 h3 h10 t h1 h11
  have h16 : p true 2 4 := Classical.byContradiction (fun t => c13 h h14 t)
  have h17 : p true 2 3 := Classical.byContradiction (fun t => c12 h h15 t)
  have h18 : ¬ p true 1 6 := fun t => c449 h _x26 h6 h16 _x41 t _x31
  have h19 : ¬ p true 5 6 := fun t => c793 h _x31 _x29 h17 h16 _x41 t
  have h20 : ¬ p true 4 5 := fun t => c799 h _x31 _x29 h17 h7 _x41 t
  exact c1849 h h2 h9 h8 h20 h12 h18 _x39 h19
theorem c8172 (_x38 : p true 3 5) (_x40 : ¬ p true 4 5) (_x37 : ¬ p true 3 4) (_x30 : ¬ p true 1 4) (_x36 : p true 2 6) (_x23 : p true 0 2) (_x22 : p true 0 1) (_x39 : ¬ p true 3 6) (_x35 : p true 2 5) (_x25 : ¬ p true 0 4) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 5 6 := fun t => c281 h _x23 _x22 _x29 _x38 t _x36
  have h1 : ¬ p true 1 6 := fun t => c339 h _x26 _x23 _x36 t _x29 _x38
  have h2 : ¬ p true 0 6 := fun t => c279 h t _x22 _x29 _x38 _x35 _x36
  exact c1849 h _x25 _x30 _x37 _x40 h2 h1 _x39 h0
theorem c8173 (_x34 : p true 2 4) (_x40 : ¬ p true 4 5) (_x37 : ¬ p true 3 4) (_x30 : ¬ p true 1 4) (_x23 : p true 0 2) (_x22 : p true 0 1) (_x39 : ¬ p true 3 6) (_x35 : p true 2 5) (_x25 : ¬ p true 0 4) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) : False := by
  have h0 : ¬ p true 1 6 := fun t => c449 h _x26 _x23 _x34 _x41 t _x31
  have h1 : ¬ p true 0 6 := fun t => c407 h t _x22 _x31 _x35 _x34 _x41
  have h2 : ¬ p true 5 6 := fun t => c417 h _x23 _x22 _x31 t _x41 _x34
  exact c1849 h _x25 _x30 _x37 _x40 h1 h0 _x39 h2
theorem c8174 (_x36 : p true 2 6) (_x23 : p true 0 2) (_x22 : p true 0 1) (_x39 : ¬ p true 3 6) (_x7 : p false 1 2) (_x35 : p true 2 5) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h1 : ¬ p true 0 4 := fun t => c8161 h t _x31 _x29 _x26 _x41
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h1)
  have h3 : ¬ p true 1 4 := fun t => c403 h _x26 _x22 t _x41 _x36 _x35
  have h4 : ¬ p true 3 4 := fun t => c809 h _x31 _x29 t _x41 _x36 _x35
  have h5 : ¬ p true 4 5 := fun t => c413 h _x23 _x22 _x31 t _x41 _x36
  have h6 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h3)
  have h7 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h5)
  have h8 : ¬ p true 3 5 := fun t => c8172 h t h5 h4 h3 _x36 _x23 _x22 _x39 _x35 h1 _x26 _x29
  have h9 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h8)
  have h10 : ¬ p false 2 6 := fun t => c780 h h6 _x7 t h0 h9 h7
  have h11 : ¬ p true 2 4 := fun t => c8173 h t h5 h4 h3 _x23 _x22 _x39 _x35 h1 _x31 _x41 _x26
  have h12 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h11)
  have h13 : ¬ p false 1 6 := fun t => c758 h t _x7 h12 h7 h9 h0
  have h14 : p true 1 6 := Classical.byContradiction (fun t => c11 h h13 t)
  have h15 : ¬ p false 0 1 := fun t => c8169 h h13 _x36 t h0 _x7 _x35 _x31 _x41 _x26 _x29
  have h16 : ¬ p true 0 3 := fun t => c353 h _x26 t _x29 h14 _x36 _x35
  have h17 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h16)
  have h18 : p true 2 3 := Classical.byContradiction (fun t => c1646 h h16 t h8 _x39 h1 h3 h11 h5)
  have h19 : ¬ p false 1 5 := fun t => c126 h h2 h17 h9 t _x7 h12
  have h20 : ¬ p false 0 2 := fun t => c76 h h17 t _x7 h6 h7 h9
  have h21 : ¬ p false 2 5 := fun t => c128 h h2 h17 h9 t _x7 h6
  have h22 : ¬ p true 5 6 := fun t => c325 h _x26 _x23 h18 _x29 h14 t
  have h23 : ¬ p true 0 6 := fun t => c377 h t _x26 _x35 h18 _x29 h14
  have h24 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h22)
  have h25 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h23)
  have h26 : ¬ p false 2 3 := fun t => c752 h h6 _x7 t h0 h24 h7
  have h27 : ¬ p false 1 3 := fun t => c586 h h25 h2 h6 t h9 h24
  exact c1174 h h15 h27 h19 h13 h20 h26 h21 h10
theorem c8175 (_x42 : p true 5 6) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x23 : p true 0 2) (_x22 : p true 0 1) (_x18 : p false 3 6) (_x7 : p false 1 2) (_x35 : p true 2 5) (_x4 : p false 0 4) (_x41 : p true 4 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 3 := fun t => c337 h t _x23 _x35 _x42 _x32 _x29
  have h1 : ¬ p true 1 4 := fun t => c405 h _x23 _x22 t _x41 _x42 _x35
  have h2 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h0)
  have h3 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h1)
  exact c248 h _x4 h2 _x18 _x15 _x7 h3
theorem c8176 (_x27 : ¬ p true 0 6) (_x42 : ¬ p true 5 6) (_x40 : ¬ p true 4 5) (_x34 : ¬ p true 2 4) (_x32 : p true 1 6) (_x36 : ¬ p true 2 6) (_x22 : p true 0 1) (_x39 : ¬ p true 3 6) (_x35 : p true 2 5) (_x25 : ¬ p true 0 4) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h4 : p true 3 4 := Classical.byContradiction (fun t => c1843 h _x25 _x34 t _x40 _x27 _x36 _x39 _x42)
  have h5 : ¬ p true 3 5 := fun t => c543 h _x26 _x22 _x32 _x41 h4 t
  have h6 : ¬ p true 2 3 := fun t => c851 h _x32 _x31 _x35 t h4 _x41
  have h7 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h5)
  have h8 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h6)
  exact c724 h h3 h2 h0 h7 h8 h1
theorem c8177 (_x32 : p true 1 6) (_x23 : p true 0 2) (_x22 : p true 0 1) (_x39 : ¬ p true 3 6) (_x7 : p false 1 2) (_x35 : p true 2 5) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 2 6 := fun t => c8174 h t _x23 _x22 _x39 _x7 _x35 _x31 _x41 _x26 _x29
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h0)
  have h2 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h3 : ¬ p true 0 4 := fun t => c8161 h t _x31 _x29 _x26 _x41
  have h4 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h3)
  have h5 : ¬ p true 2 4 := fun t => c449 h _x26 _x23 t _x41 _x32 _x31
  have h6 : ¬ p true 4 5 := fun t => c425 h _x23 _x22 _x32 _x41 t _x35
  have h7 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h6)
  have h8 : ¬ p true 5 6 := fun t => c8175 h t _x32 h1 _x23 _x22 h2 _x7 _x35 h4 _x41 _x29
  have h9 : p true 0 6 := Classical.byContradiction (fun t => c8176 h t h8 h6 h5 _x32 h0 _x22 _x39 _x35 h3 _x31 _x41 _x26)
  have h10 : ¬ p true 1 4 := fun t => c451 h h9 _x23 _x35 _x31 t _x41
  have h11 : ¬ p true 3 5 := fun t => c335 h h9 _x23 _x35 t _x29 _x32
  have h12 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h10)
  have h13 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h11)
  exact c780 h h12 _x7 h1 h2 h13 h7
theorem c8178 (_x27 : p true 0 6) (_x23 : p true 0 2) (_x22 : p true 0 1) (_x39 : ¬ p true 3 6) (_x7 : p false 1 2) (_x35 : p true 2 5) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 1 6 := fun t => c8177 h t _x23 _x22 _x39 _x7 _x35 _x31 _x41 _x26 _x29
  have h1 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h0)
  have h2 : ¬ p true 2 6 := fun t => c8174 h t _x23 _x22 _x39 _x7 _x35 _x31 _x41 _x26 _x29
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h2)
  have h4 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h5 : ¬ p true 0 4 := fun t => c8161 h t _x31 _x29 _x26 _x41
  have h6 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h5)
  have h7 : ¬ p true 3 4 := fun t => c611 h _x27 _x26 _x31 _x29 t _x41
  have h8 : ¬ p true 1 4 := fun t => c451 h _x27 _x23 _x35 _x31 t _x41
  have h9 : ¬ p true 2 4 := fun t => c407 h _x27 _x22 _x31 _x35 t _x41
  have h10 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h7)
  have h11 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h8)
  have h12 : p true 5 6 := Classical.byContradiction (fun t => c1857 h h5 h8 h9 h7 h0 h2 _x39 t)
  have h13 : ¬ p false 0 3 := fun t => c248 h h6 t h4 h3 _x7 h11
  have h14 : ¬ p true 2 3 := fun t => c323 h _x27 _x23 t _x29 _x31 h12
  have h15 : p true 0 3 := Classical.byContradiction (fun t => c3 h h13 t)
  have h16 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h14)
  have h17 : ¬ p true 4 5 := fun t => c555 h _x27 h15 _x29 _x31 t _x41
  have h18 : ¬ p false 0 6 := fun t => c260 h t h6 h10 h16 _x7 h1
  have h19 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h17)
  have h20 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t h18 _x29)
  exact c780 h h11 _x7 h3 h4 h20 h19
theorem c8179 (_x42 : p true 5 6) (_x27 : ¬ p true 0 6) (_x32 : ¬ p true 1 6) (_x36 : ¬ p true 2 6) (_x23 : p true 0 2) (_x22 : p true 0 1) (_x39 : ¬ p true 3 6) (_x35 : p true 2 5) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 4 := fun t => c8161 h t _x31 _x29 _x26 _x41
  have h1 : ¬ p true 3 4 := fun t => c505 h _x26 _x22 _x29 t _x41 _x42
  have h2 : ¬ p true 2 4 := fun t => c417 h _x23 _x22 _x31 _x42 _x41 t
  have h3 : ¬ p true 1 4 := fun t => c405 h _x23 _x22 t _x41 _x42 _x35
  exact c1861 h h0 h3 h2 h1 _x27 _x32 _x36 _x39
theorem c8180 (_x30 : ¬ p true 1 4) (_x34 : ¬ p true 2 4) (_x42 : ¬ p true 5 6) (_x27 : ¬ p true 0 6) (_x36 : ¬ p true 2 6) (_x23 : p true 0 2) (_x22 : p true 0 1) (_x39 : ¬ p true 3 6) (_x35 : p true 2 5) (_x25 : ¬ p true 0 4) (_x29 : p true 1 3) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c1853 h _x25 _x30 _x34 t _x27 _x36 _x39 _x42)
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c1858 h _x25 _x30 _x34 t _x27 _x36 _x39 _x42)
  exact c41 h _x23 _x22 _x29 h1 h0 _x35
theorem c8181 (_x34 : ¬ p true 2 4) (_x42 : ¬ p true 5 6) (_x27 : ¬ p true 0 6) (_x32 : ¬ p true 1 6) (_x36 : ¬ p true 2 6) (_x23 : p true 0 2) (_x22 : p true 0 1) (_x39 : ¬ p true 3 6) (_x7 : p false 1 2) (_x35 : p true 2 5) (_x25 : ¬ p true 0 4) (_x31 : p true 1 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h1 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h4 : ¬ p false 0 3 := fun t => c246 h h2 t h1 h0 _x7 h3
  have h5 : p true 0 3 := Classical.byContradiction (fun t => c3 h h4 t)
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c8180 h t _x34 _x42 _x27 _x36 _x23 _x22 _x39 _x35 _x25 _x29)
  have h7 : ¬ p true 4 5 := fun t => c105 h h5 _x23 _x35 t h6 _x29
  have h8 : ¬ p true 3 4 := fun t => c101 h h5 _x23 _x35 _x31 h6 t
  exact c1842 h _x25 _x34 h8 h7 _x32 _x36 _x39 _x42
theorem c8182 (_x23 : p true 0 2) (_x22 : p true 0 1) (_x39 : ¬ p true 3 6) (_x7 : p false 1 2) (_x35 : p true 2 5) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h1 : ¬ p true 0 4 := fun t => c8161 h t _x31 _x29 _x26 _x41
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h1)
  have h3 : ¬ p true 2 6 := fun t => c8174 h t _x23 _x22 _x39 _x7 _x35 _x31 _x41 _x26 _x29
  have h4 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h3)
  have h5 : ¬ p true 1 6 := fun t => c8177 h t _x23 _x22 _x39 _x7 _x35 _x31 _x41 _x26 _x29
  have h6 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h5)
  have h7 : ¬ p true 0 6 := fun t => c8178 h t _x23 _x22 _x39 _x7 _x35 _x31 _x41 _x26 _x29
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h7)
  have h9 : ¬ p true 5 6 := fun t => c8179 h t h7 h5 h3 _x23 _x22 _x39 _x35 _x31 _x41 _x26 _x29
  have h10 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h9)
  have h11 : p true 2 4 := Classical.byContradiction (fun t => c8181 h t h9 h7 h5 h3 _x23 _x22 _x39 _x7 _x35 h1 _x31 _x29)
  have h12 : ¬ p true 3 4 := fun t => c95 h _x26 _x23 h11 t _x29 _x31
  have h13 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h12)
  have h14 : ¬ p false 0 1 := fun t => c150 h h2 t _x7 h4 h0 h13
  have h15 : ¬ p false 0 2 := fun t => c198 h h2 t _x7 h6 h0 h13
  have h16 : ¬ p false 2 3 := fun t => c260 h h8 h2 h13 t _x7 h6
  have h17 : p true 2 3 := Classical.byContradiction (fun t => c12 h h16 t)
  have h18 : ¬ p true 4 5 := fun t => c35 h _x26 _x22 _x29 h17 h11 t
  have h19 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h18)
  have h20 : p true 1 4 := Classical.byContradiction (fun t => c1847 h h1 t h12 h18 h5 h3 _x39 h9)
  have h21 : ¬ p true 3 5 := fun t => c6051 h h11 h18 _x39 _x31 h3 h5 h9 h1 _x26 _x23 t _x29
  have h22 : ¬ p false 2 5 := fun t => c770 h h6 _x7 t h19 h13 h0
  have h23 : ¬ p false 1 5 := fun t => c778 h t _x7 h4 h0 h13 h19
  have h24 : ¬ p true 0 3 := fun t => c111 h _x26 t _x29 h20 h11 _x35
  have h25 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h21)
  have h26 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h24)
  have h27 : ¬ p false 1 4 := fun t => c780 h t _x7 h4 h0 h25 h19
  have h28 : ¬ p false 2 4 := fun t => c758 h h6 _x7 t h19 h25 h0
  exact c7454 h h14 h26 h22 h23 h16 h15 h2 h19 h10 h28 h27
theorem c8183 (_x32 : ¬ p true 1 6) (_x39 : ¬ p true 3 6) (_x28 : ¬ p true 1 2) (_x35 : p true 2 5) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c8171 h t _x39 _x28 _x35 _x31 _x41 _x26 _x29)
  have h2 : ¬ p true 0 2 := fun t => c8182 h t h1 _x39 h0 _x35 _x31 _x41 _x26 _x29
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h2)
  have h4 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h5 : ¬ p true 0 4 := fun t => c8161 h t _x31 _x29 _x26 _x41
  have h6 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h5)
  have h7 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h8 : ¬ p false 3 4 := fun t => c198 h h6 h3 h0 h7 h4 t
  have h9 : p true 3 4 := Classical.byContradiction (fun t => c16 h h8 t)
  have h10 : ¬ p true 0 6 := fun t => c611 h t _x26 _x31 _x29 h9 _x41
  have h11 : ¬ p true 2 4 := fun t => c39 h _x26 h1 _x29 h9 t _x35
  have h12 : ¬ p true 5 6 := fun t => c505 h _x26 h1 _x29 h9 _x41 t
  have h13 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h10)
  have h14 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h11)
  have h15 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h12)
  have h16 : p true 2 3 := Classical.byContradiction (fun t => c1610 h h2 _x28 t h11 h10 _x32 _x39 h12)
  have h17 : ¬ p false 0 3 := fun t => c246 h h6 t h4 h7 h0 h14
  have h18 : ¬ p false 1 3 := fun t => c254 h h13 h6 h14 h0 t h4
  have h19 : ¬ p false 0 5 := fun t => c476 h t h6 h14 h0 h7 h15
  have h20 : ¬ p false 1 5 := fun t => c474 h h13 h6 h14 h0 t h15
  have h21 : ¬ p false 4 5 := fun t => c440 h h6 h3 h0 h7 h15 t
  have h22 : ¬ p true 1 4 := fun t => c51 h _x26 h1 t h9 h16 _x35
  have h23 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h22)
  have h24 : ¬ p false 2 3 := fun t => c250 h h13 h6 h23 h0 t h4
  have h25 : ¬ p false 2 5 := fun t => c466 h h13 h6 h23 h0 t h15
  exact c1686 h h17 h18 h24 h8 h19 h20 h25 h21
theorem c8184 (_x42 : ¬ p true 5 6) (_x27 : ¬ p true 0 6) (_x36 : ¬ p true 2 6) (_x32 : p true 1 6) (_x22 : p true 0 1) (_x39 : ¬ p true 3 6) (_x7 : p false 1 2) (_x35 : p true 2 5) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 4 := fun t => c8161 h t _x31 _x29 _x26 _x41
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h0)
  have h2 : ¬ p true 2 4 := fun t => c423 h _x26 _x22 _x32 _x41 t _x35
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h2)
  have h4 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h6 : ¬ p false 1 3 := fun t => c254 h h5 h1 h3 _x7 t h4
  have h7 : ¬ p true 0 2 := fun t => c8182 h t _x22 _x39 _x7 _x35 _x31 _x41 _x26 _x29
  have h8 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h7)
  have h9 : ¬ p false 0 1 := fun t => c8166 h h8 t h4 _x7 _x35 _x31 _x41 _x26 _x29
  have h10 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h11 : p true 4 5 := Classical.byContradiction (fun t => c8176 h _x27 _x42 t h2 _x32 _x36 _x22 _x39 _x35 h0 _x31 _x41 _x26)
  have h12 : ¬ p true 2 3 := fun t => c795 h _x32 _x29 t _x35 h11 _x41
  have h13 : ¬ p true 0 3 := fun t => c559 h _x26 t _x29 _x32 _x41 h11
  have h14 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h12)
  have h15 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h13)
  have h16 : ¬ p false 1 4 := fun t => c250 h h5 h1 t _x7 h14 h4
  have h17 : ¬ p false 3 5 := fun t => c706 h h5 h1 h3 h14 t h10
  have h18 : ¬ p false 4 5 := fun t => c632 h h1 h8 h14 h4 h10 t
  have h19 : ¬ p false 0 5 := fun t => c708 h t h1 h3 h14 h4 h10
  have h20 : ¬ p false 1 6 := fun t => c246 h h1 h15 h4 t _x7 h3
  have h21 : ¬ p false 2 5 := fun t => c704 h h1 h15 h4 h10 t h3
  exact c1321 h h9 h6 h16 h20 h19 h21 h17 h18
theorem c8185 (_x14 : ¬ p false 2 5) (_x19 : ¬ p false 4 5) (_x12 : p false 2 3) (_x3 : p false 0 3) (_x9 : ¬ p false 1 4) (_x11 : ¬ p false 1 6) (_x16 : p false 3 4) (_x8 : ¬ p false 1 3) (_x6 : p false 0 6) (_x15 : p false 2 6) (_x13 : p false 2 4) (_x1 : ¬ p false 0 1) (_x18 : p false 3 6) (_x4 : p false 0 4) (_x41 : p true 4 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 5 := Classical.byContradiction (fun t => c7856 h _x14 _x4 _x41 _x16 _x12 _x18 _x3 _x29 _x9 t)
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c5730 h _x14 t _x8 _x1 _x9 _x6 _x15 _x11 _x13 _x19 _x16)
  exact c706 h _x6 _x4 _x13 _x12 h0 h1
theorem c8186 (_x19 : ¬ p false 4 5) (_x12 : p false 2 3) (_x38 : p true 3 5) (_x3 : p false 0 3) (_x9 : ¬ p false 1 4) (_x11 : ¬ p false 1 6) (_x16 : p false 3 4) (_x8 : ¬ p false 1 3) (_x6 : p false 0 6) (_x15 : p false 2 6) (_x13 : p false 2 4) (_x32 : p true 1 6) (_x1 : ¬ p false 0 1) (_x18 : p false 3 6) (_x4 : p false 0 4) (_x41 : p true 4 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c8185 h t _x19 _x12 _x3 _x9 _x11 _x16 _x8 _x6 _x15 _x13 _x1 _x18 _x4 _x41 _x29)
  have h2 : ¬ p false 5 6 := fun t => c714 h _x6 _x4 _x16 _x12 h1 t
  have h3 : ¬ p false 0 5 := fun t => c5742 h h1 _x32 _x4 _x6 t h0 _x18 _x16 _x29 _x38
  have h4 : ¬ p false 3 5 := fun t => c718 h _x6 _x4 _x16 t h1 _x15
  exact c7750 h _x1 _x11 _x19 h2 _x16 _x4 _x15 h1 h3 _x6 _x9 h4
theorem c8187 (_x27 : ¬ p true 0 6) (_x36 : ¬ p true 2 6) (_x39 : ¬ p true 3 6) (_x28 : ¬ p true 1 2) (_x35 : p true 2 5) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c8171 h t _x39 _x28 _x35 _x31 _x41 _x26 _x29)
  have h2 : p true 1 6 := Classical.byContradiction (fun t => c8183 h t _x39 _x28 _x35 _x31 _x41 _x26 _x29)
  have h3 : ¬ p true 2 4 := fun t => c423 h _x26 h1 h2 _x41 t _x35
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h3)
  have h5 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h6 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h7 : ¬ p true 0 2 := fun t => c8182 h t h1 _x39 h5 _x35 _x31 _x41 _x26 _x29
  have h8 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h7)
  have h9 : ¬ p false 0 1 := fun t => c8166 h h8 t h6 h5 _x35 _x31 _x41 _x26 _x29
  have h10 : ¬ p true 0 4 := fun t => c8161 h t _x31 _x29 _x26 _x41
  have h11 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h10)
  have h12 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h13 : ¬ p false 1 3 := fun t => c254 h h12 h11 h4 h5 t h6
  have h14 : p true 5 6 := Classical.byContradiction (fun t => c8184 h t _x27 _x36 h2 h1 _x39 h5 _x35 _x31 _x41 _x26 _x29)
  have h15 : ¬ p true 3 4 := fun t => c505 h _x26 h1 _x29 t _x41 h14
  have h16 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h15)
  have h17 : ¬ p false 1 6 := fun t => c198 h h11 h8 h5 t h6 h16
  have h18 : ¬ p false 1 4 := fun t => c194 h h12 h8 h5 t h16 h6
  have h19 : p true 1 4 := Classical.byContradiction (fun t => c9 h h18 t)
  have h20 : ¬ p true 0 3 := fun t => c553 h _x26 t _x29 h19 _x41 h14
  have h21 : ¬ p true 2 3 := fun t => c797 h h19 _x29 t _x35 h14 _x41
  have h22 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h20)
  have h23 : p true 3 5 := Classical.byContradiction (fun t => c1453 h h7 _x28 h3 _x36 h20 h15 t _x39)
  have h24 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h21)
  have h25 : p false 4 5 := Classical.byContradiction (fun t => c8186 h t h24 h23 h22 h18 h17 h16 h13 h12 h0 h4 h2 h9 h6 h11 _x41 _x29)
  have h26 : ¬ p false 2 5 := fun t => c5728 h t _x26 h0 h25 h6 h16 h19 h22 h5 h24 _x29 h23
  have h27 : ¬ p false 3 5 := fun t => c660 h h11 h8 h0 h6 t h25
  exact c7856 h h26 h11 _x41 h16 h24 h6 h22 _x29 h18 h27
theorem c8188 (_x30 : p true 1 4) (_x37 : ¬ p true 3 4) (_x27 : p true 0 6) (_x36 : ¬ p true 2 6) (_x32 : p true 1 6) (_x23 : ¬ p true 0 2) (_x39 : ¬ p true 3 6) (_x28 : ¬ p true 1 2) (_x4 : p false 0 4) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h2 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h3 : ¬ p true 3 5 := fun t => c615 h _x27 _x26 t _x29 _x30 _x41
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h3)
  have h5 : p true 0 3 := Classical.byContradiction (fun t => c8047 h _x23 _x28 t _x36 _x37 _x27 h3 _x32 _x39 _x26 _x30)
  have h6 : ¬ p false 4 5 := fun t => c660 h _x4 h1 h0 h2 h4 t
  have h7 : ¬ p true 4 5 := fun t => c559 h _x26 h5 _x29 _x32 _x41 t
  exact c19 h h6 h7
theorem c8189 (_x36 : ¬ p true 2 6) (_x39 : ¬ p true 3 6) (_x28 : ¬ p true 1 2) (_x35 : p true 2 5) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 6 := Classical.byContradiction (fun t => c8183 h t _x39 _x28 _x35 _x31 _x41 _x26 _x29)
  have h1 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c8171 h t _x39 _x28 _x35 _x31 _x41 _x26 _x29)
  have h3 : ¬ p true 0 2 := fun t => c8182 h t h2 _x39 h1 _x35 _x31 _x41 _x26 _x29
  have h4 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h5 : ¬ p true 0 4 := fun t => c8161 h t _x31 _x29 _x26 _x41
  have h6 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h5)
  have h7 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h8 : p true 0 6 := Classical.byContradiction (fun t => c8187 h t _x36 _x39 _x28 _x35 _x31 _x41 _x26 _x29)
  have h9 : ¬ p true 3 4 := fun t => c611 h h8 _x26 _x31 _x29 t _x41
  have h10 : ¬ p true 2 3 := fun t => c377 h h8 _x26 _x35 t _x29 h0
  have h11 : ¬ p true 1 4 := fun t => c8188 h t h9 h8 _x36 h0 h3 _x39 _x28 h6 _x41 _x26 _x29
  have h12 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h11)
  have h13 : p true 4 5 := Classical.byContradiction (fun t => c1506 h h3 _x28 h10 _x36 h5 h11 h9 t)
  have h14 : ¬ p false 0 3 := fun t => c248 h h6 t h4 h7 h1 h12
  have h15 : ¬ p true 0 3 := fun t => c559 h _x26 t _x29 h0 _x41 h13
  exact c3 h h14 h15
theorem c8190 (_x39 : ¬ p true 3 6) (_x28 : ¬ p true 1 2) (_x35 : p true 2 5) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h1 : ¬ p true 0 4 := fun t => c8161 h t _x31 _x29 _x26 _x41
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h1)
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c8171 h t _x39 _x28 _x35 _x31 _x41 _x26 _x29)
  have h5 : ¬ p true 0 2 := fun t => c8182 h t h4 _x39 h0 _x35 _x31 _x41 _x26 _x29
  have h6 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h5)
  have h7 : p true 1 6 := Classical.byContradiction (fun t => c8183 h t _x39 _x28 _x35 _x31 _x41 _x26 _x29)
  have h8 : ¬ p true 2 4 := fun t => c423 h _x26 h4 h7 _x41 t _x35
  have h9 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h8)
  have h10 : p true 2 6 := Classical.byContradiction (fun t => c8189 h t _x39 _x28 _x35 _x31 _x41 _x26 _x29)
  have h11 : ¬ p true 0 3 := fun t => c353 h _x26 t _x29 h7 h10 _x35
  have h12 : ¬ p true 1 4 := fun t => c403 h _x26 h4 t _x41 h10 _x35
  have h13 : ¬ p true 3 4 := fun t => c809 h _x31 _x29 t _x41 h10 _x35
  have h14 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h11)
  have h15 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h12)
  have h16 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h13)
  have h17 : ¬ p false 1 6 := fun t => c246 h h2 h14 h3 t h0 h9
  have h18 : ¬ p false 4 6 := fun t => c196 h h14 h6 h0 h15 t h3
  have h19 : ¬ p false 2 6 := fun t => c248 h h2 h14 h3 t h0 h15
  have h20 : ¬ p false 0 6 := fun t => c194 h t h6 h0 h15 h16 h3
  have h21 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t h20 _x29)
  have h22 : ¬ p false 0 5 := fun t => c74 h t h6 h0 h15 h16 h21
  have h23 : ¬ p false 1 5 := fun t => c78 h h2 h6 h0 t h21 h16
  have h24 : ¬ p false 4 5 := fun t => c76 h h14 h6 h0 h15 t h21
  have h25 : ¬ p false 2 5 := fun t => c128 h h2 h14 h21 t h0 h15
  exact c4676 h h19 h15 h18 h17 h0 h23 h25 h24 h16 h22 h6
theorem c8191 (_x36 : p true 2 6) (_x18 : p false 3 6) (_x28 : ¬ p true 1 2) (_x35 : p true 2 5) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 6 := Classical.byContradiction (fun t => c8190 h t _x28 _x35 _x31 _x41 _x26 _x29)
  have h1 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h2 : ¬ p true 0 2 := fun t => c343 h _x26 t _x36 h0 _x29 _x31
  have h3 : ¬ p true 0 1 := fun t => c283 h _x26 t _x29 h0 _x36 _x35
  have h4 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h2)
  have h5 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h3)
  exact c8166 h h4 h5 _x18 h1 _x35 _x31 _x41 _x26 _x29
theorem c8192 (_x9 : p false 1 4) (_x18 : p false 3 6) (_x28 : ¬ p true 1 2) (_x35 : p true 2 5) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 6 := Classical.byContradiction (fun t => c8190 h t _x28 _x35 _x31 _x41 _x26 _x29)
  have h1 : ¬ p true 2 6 := fun t => c8191 h t _x18 _x28 _x35 _x31 _x41 _x26 _x29
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c8168 h h1 t _x18 _x28 _x35 _x31 _x41 _x26 _x29)
  have h3 : ¬ p true 4 5 := fun t => c511 h _x26 h2 _x29 h0 _x41 t
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h3)
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h1)
  have h6 : ¬ p true 2 4 := fun t => c823 h _x31 _x29 h0 _x41 t _x35
  have h7 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h8 : ¬ p true 0 4 := fun t => c8161 h t _x31 _x29 _x26 _x41
  have h9 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h8)
  have h10 : ¬ p false 0 3 := fun t => c248 h h9 t _x18 h5 h7 _x9
  have h11 : p true 0 3 := Classical.byContradiction (fun t => c3 h h10 t)
  have h12 : ¬ p true 1 4 := fun t => c583 h _x26 h11 h0 _x41 t _x31
  have h13 : ¬ p false 3 5 := fun t => c780 h _x9 h7 h5 _x18 t h4
  have h14 : p false 0 6 := Classical.byContradiction (fun t => c6727 h h13 t _x29)
  have h15 : ¬ p false 2 3 := fun t => c250 h h14 h9 _x9 h7 t _x18
  have h16 : p true 2 3 := Classical.byContradiction (fun t => c12 h h15 t)
  have h17 : ¬ p true 0 6 := fun t => c287 h t h2 _x31 _x35 h16 h0
  have h18 : ¬ p true 1 6 := fun t => c303 h _x26 h2 t h0 h16 _x35
  have h19 : p true 5 6 := Classical.byContradiction (fun t => c1855 h h8 h12 h6 h3 h17 h18 h1 t)
  have h20 : ¬ p true 0 2 := fun t => c297 h t h2 _x31 h19 h0 h16
  have h21 : ¬ p true 3 4 := fun t => c505 h _x26 h2 _x29 t _x41 h19
  have h22 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h20)
  have h23 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h21)
  exact c194 h h14 h22 h7 _x9 h23 _x18
theorem c8193 (_x18 : p false 3 6) (_x28 : ¬ p true 1 2) (_x35 : p true 2 5) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 6 := Classical.byContradiction (fun t => c8190 h t _x28 _x35 _x31 _x41 _x26 _x29)
  have h1 : ¬ p true 2 4 := fun t => c823 h _x31 _x29 h0 _x41 t _x35
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h1)
  have h3 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h4 : ¬ p true 0 4 := fun t => c8161 h t _x31 _x29 _x26 _x41
  have h5 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h4)
  have h6 : ¬ p true 2 6 := fun t => c8191 h t _x18 _x28 _x35 _x31 _x41 _x26 _x29
  have h7 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h6)
  have h8 : p true 0 1 := Classical.byContradiction (fun t => c8168 h h6 t _x18 _x28 _x35 _x31 _x41 _x26 _x29)
  have h9 : ¬ p true 4 5 := fun t => c511 h _x26 h8 _x29 h0 _x41 t
  have h10 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h9)
  have h11 : ¬ p false 1 4 := fun t => c8192 h t _x18 _x28 _x35 _x31 _x41 _x26 _x29
  have h12 : p true 1 4 := Classical.byContradiction (fun t => c9 h h11 t)
  have h13 : ¬ p true 0 3 := fun t => c583 h _x26 t h0 _x41 h12 _x31
  have h14 : ¬ p true 2 3 := fun t => c849 h _x31 h12 _x41 h0 t _x35
  have h15 : ¬ p true 3 5 := fun t => c523 h _x26 h8 h12 _x41 h0 t
  have h16 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h13)
  have h17 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h14)
  have h18 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h15)
  have h19 : ¬ p false 1 6 := fun t => c246 h h5 h16 _x18 t h3 h2
  have h20 : ¬ p false 5 6 := fun t => c680 h h5 h16 h17 h7 t h10
  have h21 : ¬ p false 0 2 := fun t => c660 h h5 t h7 _x18 h18 h10
  have h22 : p true 1 6 := Classical.byContradiction (fun t => c11 h h19 t)
  have h23 : p true 5 6 := Classical.byContradiction (fun t => c21 h h20 t)
  have h24 : p true 0 2 := Classical.byContradiction (fun t => c2 h h21 t)
  exact c8175 h h23 h22 h7 h24 h8 _x18 h3 _x35 h5 _x41 _x29
theorem c8194 (_x30 : p true 1 4) (_x21 : p false 5 6) (_x19 : p false 4 5) (_x15 : p false 2 6) (_x39 : p true 3 6) (_x35 : p true 2 5) (_x4 : p false 0 4) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) : False := by
  have h0 : ¬ p true 0 3 := fun t => c583 h _x26 t _x39 _x41 _x30 _x31
  have h1 : ¬ p true 2 3 := fun t => c849 h _x31 _x30 _x41 _x39 t _x35
  have h2 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h0)
  have h3 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h1)
  exact c680 h _x4 h2 h3 _x15 _x21 _x19
theorem c8195 (_x22 : p true 0 1) (_x23 : p true 0 2) (_x36 : ¬ p true 2 6) (_x39 : p true 3 6) (_x35 : p true 2 5) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 6 := fun t => c331 h t _x23 _x35 _x31 _x29 _x39
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h0)
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h3 : ¬ p true 2 4 := fun t => c823 h _x31 _x29 _x39 _x41 t _x35
  have h4 : ¬ p true 0 4 := fun t => c8161 h t _x31 _x29 _x26 _x41
  have h5 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h4)
  have h6 : ¬ p true 4 5 := fun t => c511 h _x26 _x22 _x29 _x39 _x41 t
  have h7 : ¬ p true 5 6 := fun t => c285 h _x23 _x22 _x29 _x39 t _x35
  have h8 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h6)
  have h9 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h7)
  have h10 : ¬ p true 1 4 := fun t => c8194 h t h9 h8 h2 _x39 _x35 h5 _x31 _x41 _x26
  have h11 : p true 1 6 := Classical.byContradiction (fun t => c1855 h h4 h10 h3 h6 h0 t _x36 h7)
  have h12 : ¬ p true 2 3 := fun t => c303 h _x26 _x22 h11 _x39 t _x35
  have h13 : ¬ p true 3 5 := fun t => c305 h _x23 _x22 h11 _x39 t _x35
  have h14 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h12)
  have h15 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h13)
  exact c724 h h1 h5 h8 h15 h14 h2
theorem c8196 (_x12 : p false 2 3) (_x19 : p false 4 5) (_x1 : p false 0 1) (_x23 : p true 0 2) (_x39 : p true 3 6) (_x7 : p false 1 2) (_x4 : p false 0 4) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 3 5 := fun t => c5786 h _x39 _x12 _x29 _x23 t
  have h1 : ¬ p false 3 5 := fun t => c24 h _x4 _x1 _x7 _x12 t _x19
  exact c17 h h1 h0
theorem c8197 (_x19 : p false 4 5) (_x9 : p false 1 4) (_x1 : p false 0 1) (_x6 : p false 0 6) (_x23 : p true 0 2) (_x15 : p false 2 6) (_x18 : ¬ p false 3 6) (_x13 : p false 2 4) (_x39 : p true 3 6) (_x7 : p false 1 2) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 4 := fun t => c8161 h t _x31 _x29 _x26 _x41
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h0)
  have h2 : ¬ p false 1 5 := fun t => c482 h _x6 h1 _x19 t _x7 _x15
  have h3 : ¬ p false 5 6 := fun t => c392 h h1 _x1 _x7 _x15 t _x19
  have h4 : ¬ p false 0 5 := fun t => c498 h _x6 t _x19 _x9 _x7 _x15
  have h5 : ¬ p false 2 5 := fun t => c398 h _x6 _x1 _x9 _x19 t _x15
  have h6 : p true 5 6 := Classical.byContradiction (fun t => c21 h h3 t)
  have h7 : ¬ p false 2 3 := fun t => c8196 h t _x19 _x1 _x23 _x39 _x7 h1 _x29
  have h8 : p true 2 3 := Classical.byContradiction (fun t => c12 h h7 t)
  have h9 : ¬ p true 1 6 := fun t => c329 h _x26 _x23 h8 _x39 t _x31
  have h10 : ¬ p true 3 4 := fun t => c625 h _x26 _x23 h8 t _x41 h6
  have h11 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h9)
  have h12 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h10)
  have h13 : ¬ p false 1 3 := fun t => c158 h _x6 _x1 t h12 _x13 _x15
  have h14 : ¬ p false 0 3 := fun t => c244 h _x6 t h12 _x13 _x7 h11
  exact c1680 h h14 h13 h7 _x18 h4 h2 h5 h3
theorem c8198 (_x40 : p true 4 5) (_x22 : ¬ p true 0 1) (_x27 : ¬ p true 0 6) (_x23 : p true 0 2) (_x36 : ¬ p true 2 6) (_x34 : ¬ p true 2 4) (_x39 : p true 3 6) (_x28 : ¬ p true 1 2) (_x35 : p true 2 5) (_x25 : ¬ p true 0 4) (_x41 : p true 4 6) (_x26 : p true 0 5) : False := by
  have h0 : ¬ p true 2 3 := fun t => c631 h _x26 _x23 t _x39 _x41 _x40
  have h1 : ¬ p true 0 3 := fun t => c653 h t _x23 _x35 _x40 _x41 _x39
  exact c955 h _x22 h1 _x25 _x27 _x28 h0 _x34 _x36
theorem c8199 (_x23 : p true 0 2) (_x36 : ¬ p true 2 6) (_x28 : ¬ p true 1 2) (_x35 : p true 2 5) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h1 : ¬ p false 3 6 := fun t => c8193 h t _x28 _x35 _x31 _x41 _x26 _x29
  have h2 : p true 3 6 := Classical.byContradiction (fun t => c8190 h t _x28 _x35 _x31 _x41 _x26 _x29)
  have h3 : ¬ p true 2 4 := fun t => c823 h _x31 _x29 h2 _x41 t _x35
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h3)
  have h5 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h6 : ¬ p true 0 4 := fun t => c8161 h t _x31 _x29 _x26 _x41
  have h7 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h6)
  have h8 : ¬ p true 0 6 := fun t => c331 h t _x23 _x35 _x31 _x29 h2
  have h9 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h8)
  have h10 : ¬ p true 0 1 := fun t => c8195 h t _x23 _x36 h2 _x35 _x31 _x41 _x26 _x29
  have h11 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h10)
  have h12 : ¬ p true 4 5 := fun t => c8198 h t h10 h8 _x23 _x36 h3 h2 _x28 _x35 h6 _x41 _x26
  have h13 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h12)
  have h14 : ¬ p false 5 6 := fun t => c392 h h7 h11 h5 h0 t h13
  have h15 : ¬ p false 2 3 := fun t => c8196 h t h13 h11 _x23 h2 h5 h7 _x29
  have h16 : ¬ p false 1 4 := fun t => c8197 h h13 t h11 h9 _x23 h0 h1 h4 h2 h5 _x31 _x41 _x26 _x29
  have h17 : p true 5 6 := Classical.byContradiction (fun t => c21 h h14 t)
  have h18 : p true 2 3 := Classical.byContradiction (fun t => c12 h h15 t)
  have h19 : p true 1 4 := Classical.byContradiction (fun t => c9 h h16 t)
  exact c797 h h19 _x29 h18 _x35 h17 _x41
theorem c8200 (_x6 : p false 0 6) (_x1 : p false 0 1) (_x9 : p false 1 4) (_x19 : p false 4 5) (_x2 : p false 0 2) (_x15 : p false 2 6) (_x18 : ¬ p false 3 6) (_x13 : p false 2 4) (_x7 : p false 1 2) (_x4 : p false 0 4) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) : False := by
  have h0 : ¬ p false 0 3 := fun t => c4881 h _x4 t _x1 _x2
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c3 h h0 t)
  have h2 : ¬ p false 5 6 := fun t => c400 h _x2 _x1 _x9 _x19 t _x15
  have h3 : ¬ p false 1 5 := fun t => c482 h _x6 _x4 _x19 t _x7 _x15
  have h4 : ¬ p false 0 5 := fun t => c498 h _x6 t _x19 _x9 _x7 _x15
  have h5 : ¬ p false 2 5 := fun t => c398 h _x6 _x1 _x9 _x19 t _x15
  have h6 : ¬ p false 1 6 := fun t => c2195 h _x1 t _x15 h5 _x7 h3 _x13 _x4 _x6 _x2 _x9
  have h7 : p true 1 6 := Classical.byContradiction (fun t => c11 h h6 t)
  have h8 : ¬ p true 3 4 := fun t => c569 h _x26 h1 t _x41 h7 _x31
  have h9 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h8)
  have h10 : ¬ p false 2 3 := fun t => c170 h _x6 _x1 _x9 h9 t _x15
  have h11 : ¬ p false 1 3 := fun t => c158 h _x6 _x1 t h9 _x13 _x15
  exact c1680 h h0 h11 h10 _x18 h4 h3 h5 h2
theorem c8201 (_x1 : p false 0 1) (_x33 : p true 2 3) (_x19 : p false 4 5) (_x36 : ¬ p true 2 6) (_x28 : ¬ p true 1 2) (_x35 : p true 2 5) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 6 := Classical.byContradiction (fun t => c8190 h t _x28 _x35 _x31 _x41 _x26 _x29)
  have h1 : ¬ p true 1 4 := fun t => c849 h _x31 t _x41 h0 _x33 _x35
  have h2 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h1)
  have h3 : ¬ p true 0 2 := fun t => c8199 h t _x36 _x28 _x35 _x31 _x41 _x26 _x29
  have h4 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h3)
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h6 : ¬ p false 3 6 := fun t => c8193 h t _x28 _x35 _x31 _x41 _x26 _x29
  have h7 : ¬ p true 2 4 := fun t => c823 h _x31 _x29 h0 _x41 t _x35
  have h8 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h7)
  have h9 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h10 : ¬ p true 0 4 := fun t => c8161 h t _x31 _x29 _x26 _x41
  have h11 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h10)
  have h12 : ¬ p false 0 3 := fun t => c4881 h h11 t _x1 h4
  have h13 : ¬ p false 0 6 := fun t => c8200 h t _x1 h2 _x19 h4 h5 h6 h8 h9 h11 _x31 _x41 _x26
  have h14 : p true 0 6 := Classical.byContradiction (fun t => c6 h h13 t)
  have h15 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t h13 _x29)
  have h16 : ¬ p true 3 4 := fun t => c611 h h14 _x26 _x31 _x29 t _x41
  have h17 : ¬ p true 1 6 := fun t => c377 h h14 _x26 _x35 _x33 _x29 t
  have h18 : ¬ p false 2 3 := fun t => c24 h h11 _x1 h9 t h15 _x19
  have h19 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h16)
  have h20 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h17)
  have h21 : p false 2 5 := Classical.byContradiction (fun t => c6337 h h20 h19 h5 _x1 h12 h2 _x19 t h18 h4)
  exact c52 h h4 _x1 h2 h19 h15 h21
theorem c8202 (_x33 : p true 2 3) (_x19 : p false 4 5) (_x36 : ¬ p true 2 6) (_x28 : ¬ p true 1 2) (_x35 : p true 2 5) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 2 := fun t => c8199 h t _x36 _x28 _x35 _x31 _x41 _x26 _x29
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h0)
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h3 : ¬ p false 3 6 := fun t => c8193 h t _x28 _x35 _x31 _x41 _x26 _x29
  have h4 : p true 3 6 := Classical.byContradiction (fun t => c8190 h t _x28 _x35 _x31 _x41 _x26 _x29)
  have h5 : ¬ p true 2 4 := fun t => c823 h _x31 _x29 h4 _x41 t _x35
  have h6 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h5)
  have h7 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h8 : ¬ p true 0 4 := fun t => c8161 h t _x31 _x29 _x26 _x41
  have h9 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h8)
  have h10 : ¬ p true 1 4 := fun t => c849 h _x31 t _x41 h4 _x33 _x35
  have h11 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h10)
  have h12 : ¬ p false 0 1 := fun t => c8201 h t _x33 _x19 _x36 _x28 _x35 _x31 _x41 _x26 _x29
  have h13 : p true 0 1 := Classical.byContradiction (fun t => c1 h h12 t)
  have h14 : ¬ p true 4 5 := fun t => c511 h _x26 h13 _x29 h4 _x41 t
  have h15 : ¬ p true 0 6 := fun t => c287 h t h13 _x31 _x35 _x33 h4
  have h16 : ¬ p true 1 6 := fun t => c303 h _x26 h13 t h4 _x33 _x35
  have h17 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h15)
  have h18 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h16)
  have h19 : p true 5 6 := Classical.byContradiction (fun t => c1855 h h8 h10 h5 h14 h15 h16 _x36 t)
  have h20 : ¬ p false 5 6 := fun t => c430 h h17 h1 h7 h11 _x19 t
  have h21 : ¬ p false 1 5 := fun t => c482 h h17 h9 _x19 t h7 h2
  have h22 : ¬ p false 0 5 := fun t => c498 h h17 t _x19 h11 h7 h2
  have h23 : ¬ p false 2 5 := fun t => c484 h h17 h9 _x19 t h7 h18
  have h24 : ¬ p true 3 4 := fun t => c505 h _x26 h13 _x29 t _x41 h19
  have h25 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h24)
  have h26 : ¬ p false 2 3 := fun t => c260 h h17 h9 h25 t h7 h18
  have h27 : ¬ p false 1 3 := fun t => c218 h h9 h1 h2 h18 t h25
  have h28 : ¬ p false 0 3 := fun t => c244 h h17 t h25 h6 h7 h18
  exact c1680 h h28 h27 h26 h3 h22 h21 h23 h20
theorem c8203 (_x6 : p false 0 6) (_x22 : p true 0 1) (_x33 : ¬ p true 2 3) (_x19 : p false 4 5) (_x23 : ¬ p true 0 2) (_x36 : ¬ p true 2 6) (_x39 : p true 3 6) (_x28 : ¬ p true 1 2) (_x25 : ¬ p true 0 4) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 4 5 := fun t => c511 h _x26 _x22 _x29 _x39 _x41 t
  have h1 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h4 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h5 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h6 : ¬ p false 3 5 := fun t => c724 h _x6 h5 _x19 t h1 h3
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c17 h h6 t)
  have h8 : ¬ p true 1 4 := fun t => c523 h _x26 _x22 t _x41 _x39 h7
  have h9 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h8)
  have h10 : p true 3 4 := Classical.byContradiction (fun t => c1506 h _x23 _x28 _x33 _x36 _x25 h8 t h0)
  have h11 : ¬ p false 5 6 := fun t => c430 h _x6 h2 h4 h9 _x19 t
  have h12 : ¬ p true 5 6 := fun t => c505 h _x26 _x22 _x29 h10 _x41 t
  exact c21 h h11 h12
theorem c8204 (_x22 : p true 0 1) (_x33 : ¬ p true 2 3) (_x19 : p false 4 5) (_x23 : ¬ p true 0 2) (_x36 : ¬ p true 2 6) (_x18 : ¬ p false 3 6) (_x39 : p true 3 6) (_x28 : ¬ p true 1 2) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h3 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h4 : ¬ p true 0 4 := fun t => c8161 h t _x31 _x29 _x26 _x41
  have h5 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h4)
  have h6 : ¬ p true 4 5 := fun t => c511 h _x26 _x22 _x29 _x39 _x41 t
  have h7 : ¬ p false 0 6 := fun t => c8203 h t _x22 _x33 _x19 _x23 _x36 _x39 _x28 h4 _x41 _x26 _x29
  have h8 : p true 0 6 := Classical.byContradiction (fun t => c6 h h7 t)
  have h9 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t h7 _x29)
  have h10 : ¬ p true 3 4 := fun t => c611 h h8 _x26 _x31 _x29 t _x41
  have h11 : ¬ p false 0 1 := fun t => c24 h h5 t h3 h0 h9 _x19
  have h12 : ¬ p false 1 3 := fun t => c72 h h5 h1 h3 t h9 _x19
  have h13 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h10)
  have h14 : p true 1 4 := Classical.byContradiction (fun t => c1506 h _x23 _x28 _x33 _x36 h4 t h10 h6)
  have h15 : ¬ p false 1 5 := fun t => c78 h h5 h1 h3 t h9 h13
  have h16 : ¬ p false 5 6 := fun t => c666 h h5 h1 h2 t h9 h13
  have h17 : ¬ p true 0 3 := fun t => c583 h _x26 t _x39 _x41 h14 _x31
  have h18 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h17)
  have h19 : ¬ p false 1 4 := fun t => c76 h h18 h1 h3 t _x19 h9
  have h20 : ¬ p false 4 6 := fun t => c664 h h18 h1 h2 t _x19 h9
  exact c1368 h h11 h12 h19 h15 h7 _x18 h20 h16
theorem c8205 (_x19 : p false 4 5) (_x36 : ¬ p true 2 6) (_x28 : ¬ p true 1 2) (_x35 : p true 2 5) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 2 := fun t => c8199 h t _x36 _x28 _x35 _x31 _x41 _x26 _x29
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h0)
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h3 : ¬ p false 3 6 := fun t => c8193 h t _x28 _x35 _x31 _x41 _x26 _x29
  have h4 : p true 3 6 := Classical.byContradiction (fun t => c8190 h t _x28 _x35 _x31 _x41 _x26 _x29)
  have h5 : ¬ p true 2 4 := fun t => c823 h _x31 _x29 h4 _x41 t _x35
  have h6 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h5)
  have h7 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h8 : ¬ p true 0 4 := fun t => c8161 h t _x31 _x29 _x26 _x41
  have h9 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h8)
  have h10 : ¬ p true 2 3 := fun t => c8202 h t _x19 _x36 _x28 _x35 _x31 _x41 _x26 _x29
  have h11 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h10)
  have h12 : ¬ p true 0 1 := fun t => c8204 h t h10 _x19 h0 _x36 h3 h4 _x28 _x31 _x41 _x26 _x29
  have h13 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h12)
  have h14 : ¬ p false 0 3 := fun t => c4881 h h9 t h13 h1
  have h15 : ¬ p false 3 5 := fun t => c24 h h9 h13 h7 h11 t _x19
  have h16 : p true 0 3 := Classical.byContradiction (fun t => c3 h h14 t)
  have h17 : p false 0 6 := Classical.byContradiction (fun t => c6727 h h15 t _x29)
  have h18 : ¬ p true 1 4 := fun t => c583 h _x26 h16 h4 _x41 t _x31
  have h19 : ¬ p false 1 4 := fun t => c8200 h h17 h13 t _x19 h1 h2 h3 h6 h7 h9 _x31 _x41 _x26
  exact c9 h h19 h18
theorem c8206 (_x12 : p false 2 3) (_x11 : p false 1 6) (_x6 : p false 0 6) (_x9 : p false 1 4) (_x1 : p false 0 1) (_x19 : ¬ p false 4 5) (_x2 : p false 0 2) (_x15 : p false 2 6) (_x18 : ¬ p false 3 6) (_x13 : p false 2 4) (_x7 : p false 1 2) (_x4 : p false 0 4) : False := by
  have h0 : ¬ p false 0 3 := fun t => c4881 h _x4 t _x1 _x2
  have h1 : ¬ p false 1 3 := fun t => c252 h _x6 _x4 _x9 t _x12 _x15
  have h2 : ¬ p false 3 4 := fun t => c170 h _x6 _x1 _x9 t _x12 _x15
  have h3 : ¬ p false 2 5 := fun t => c2042 h _x6 _x12 _x13 _x2 _x11 _x9 _x4 t
  have h4 : p false 1 5 := Classical.byContradiction (fun t => c2195 h _x1 _x11 _x15 h3 _x7 t _x13 _x4 _x6 _x2 _x9)
  have h5 : ¬ p false 0 5 := fun t => c492 h _x6 t h4 _x9 _x13 _x15
  have h6 : ¬ p false 5 6 := fun t => c464 h _x4 _x2 _x15 t h4 _x9
  exact c1673 h h0 h1 h2 _x18 h5 h3 _x19 h6
theorem c8207 (_x10 : p false 1 5) (_x16 : ¬ p false 3 4) (_x21 : ¬ p false 5 6) (_x12 : ¬ p false 2 3) (_x6 : p false 0 6) (_x9 : p false 1 4) (_x3 : ¬ p false 0 3) (_x19 : ¬ p false 4 5) (_x15 : p false 2 6) (_x18 : ¬ p false 3 6) (_x13 : p false 2 4) (_x4 : p false 0 4) : False := by
  have h0 : ¬ p false 0 5 := fun t => c492 h _x6 t _x10 _x9 _x13 _x15
  have h1 : ¬ p false 2 5 := fun t => c470 h _x6 _x4 _x9 _x10 t _x15
  exact c1668 h _x3 _x12 _x16 _x18 h0 h1 _x19 _x21
theorem c8208 (_x16 : ¬ p false 3 4) (_x21 : ¬ p false 5 6) (_x12 : ¬ p false 2 3) (_x11 : p false 1 6) (_x6 : p false 0 6) (_x9 : p false 1 4) (_x3 : ¬ p false 0 3) (_x19 : ¬ p false 4 5) (_x15 : p false 2 6) (_x18 : ¬ p false 3 6) (_x13 : p false 2 4) (_x4 : p false 0 4) : False := by
  have h0 : ¬ p false 1 5 := fun t => c8207 h t _x16 _x21 _x12 _x6 _x9 _x3 _x19 _x15 _x18 _x13 _x4
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c1667 h _x3 _x12 _x16 _x18 h0 t _x19 _x21)
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c1669 h _x3 _x12 _x16 _x18 t h0 _x19 _x21)
  exact c472 h h2 _x4 _x9 _x11 _x15 h1
theorem c8209 (_x10 : ¬ p false 1 5) (_x8 : ¬ p false 1 3) (_x21 : ¬ p false 5 6) (_x12 : ¬ p false 2 3) (_x11 : p false 1 6) (_x9 : p false 1 4) (_x3 : ¬ p false 0 3) (_x19 : ¬ p false 4 5) (_x15 : p false 2 6) (_x18 : ¬ p false 3 6) (_x4 : p false 0 4) : False := by
  have h0 : p false 2 5 := Classical.byContradiction (fun t => c1677 h _x3 _x8 _x12 _x18 _x10 t _x19 _x21)
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c1679 h _x3 _x8 _x12 _x18 t _x10 _x19 _x21)
  exact c472 h h1 _x4 _x9 _x11 _x15 h0
theorem c8210 (_x21 : ¬ p false 5 6) (_x11 : p false 1 6) (_x6 : p false 0 6) (_x9 : p false 1 4) (_x1 : p false 0 1) (_x19 : ¬ p false 4 5) (_x2 : p false 0 2) (_x15 : p false 2 6) (_x18 : ¬ p false 3 6) (_x13 : p false 2 4) (_x7 : p false 1 2) (_x4 : p false 0 4) : False := by
  have h0 : ¬ p false 2 3 := fun t => c8206 h t _x11 _x6 _x9 _x1 _x19 _x2 _x15 _x18 _x13 _x7 _x4
  have h1 : ¬ p false 0 3 := fun t => c4881 h _x4 t _x1 _x2
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c8208 h t _x21 h0 _x11 _x6 _x9 h1 _x19 _x15 _x18 _x13 _x4)
  have h3 : ¬ p false 1 3 := fun t => c158 h _x6 _x1 t h2 _x13 _x15
  have h4 : p false 1 5 := Classical.byContradiction (fun t => c8209 h t h3 _x21 h0 _x11 _x9 h1 _x19 _x15 _x18 _x4)
  have h5 : ¬ p false 0 5 := fun t => c492 h _x6 t h4 _x9 _x13 _x15
  have h6 : ¬ p false 2 5 := fun t => c470 h _x6 _x4 _x9 h4 t _x15
  exact c2177 h h3 h0 h1 _x19 _x7 h5 h6 _x21 _x6 _x2 _x9
theorem c8211 (_x11 : p false 1 6) (_x6 : p false 0 6) (_x4 : p false 0 4) (_x9 : p false 1 4) (_x1 : p false 0 1) (_x19 : ¬ p false 4 5) (_x2 : p false 0 2) (_x15 : p false 2 6) (_x18 : ¬ p false 3 6) (_x13 : p false 2 4) (_x7 : p false 1 2) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c8210 h t _x11 _x6 _x9 _x1 _x19 _x2 _x15 _x18 _x13 _x7 _x4)
  have h1 : ¬ p false 1 5 := fun t => c474 h _x6 _x4 _x13 _x7 t h0
  have h2 : ¬ p false 2 5 := fun t => c426 h _x4 _x1 _x11 h0 t _x13
  exact c2195 h _x1 _x11 _x15 h2 _x7 h1 _x13 _x4 _x6 _x2 _x9
theorem c8212 (_x36 : ¬ p true 2 6) (_x28 : ¬ p true 1 2) (_x35 : p true 2 5) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 3 6 := fun t => c8193 h t _x28 _x35 _x31 _x41 _x26 _x29
  have h1 : p true 3 6 := Classical.byContradiction (fun t => c8190 h t _x28 _x35 _x31 _x41 _x26 _x29)
  have h2 : ¬ p true 2 4 := fun t => c823 h _x31 _x29 h1 _x41 t _x35
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h2)
  have h4 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h5 : ¬ p true 0 4 := fun t => c8161 h t _x31 _x29 _x26 _x41
  have h6 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h5)
  have h7 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h8 : ¬ p true 0 2 := fun t => c8199 h t _x36 _x28 _x35 _x31 _x41 _x26 _x29
  have h9 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h8)
  have h10 : ¬ p false 4 5 := fun t => c8205 h t _x36 _x28 _x35 _x31 _x41 _x26 _x29
  have h11 : p true 4 5 := Classical.byContradiction (fun t => c19 h h10 t)
  have h12 : ¬ p true 0 1 := fun t => c511 h _x26 t _x29 h1 _x41 h11
  have h13 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h12)
  have h14 : ¬ p false 0 3 := fun t => c4881 h h6 t h13 h9
  have h15 : p true 0 3 := Classical.byContradiction (fun t => c3 h h14 t)
  have h16 : ¬ p true 1 4 := fun t => c583 h _x26 h15 h1 _x41 t _x31
  have h17 : ¬ p true 0 6 := fun t => c555 h t h15 _x29 _x31 h11 _x41
  have h18 : ¬ p true 1 6 := fun t => c559 h _x26 h15 _x29 t _x41 h11
  have h19 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h16)
  have h20 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h17)
  have h21 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h18)
  exact c8211 h h21 h20 h6 h19 h13 h10 h9 h7 h0 h3 h4
theorem c8213 (_x28 : ¬ p true 1 2) (_x35 : p true 2 5) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 4 := fun t => c8161 h t _x31 _x29 _x26 _x41
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h0)
  have h2 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h3 : p true 3 6 := Classical.byContradiction (fun t => c8190 h t _x28 _x35 _x31 _x41 _x26 _x29)
  have h4 : ¬ p true 2 4 := fun t => c823 h _x31 _x29 h3 _x41 t _x35
  have h5 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h4)
  have h6 : ¬ p false 3 6 := fun t => c8193 h t _x28 _x35 _x31 _x41 _x26 _x29
  have h7 : p true 2 6 := Classical.byContradiction (fun t => c8212 h t _x28 _x35 _x31 _x41 _x26 _x29)
  have h8 : ¬ p true 0 2 := fun t => c343 h _x26 t h7 h3 _x29 _x31
  have h9 : ¬ p true 0 1 := fun t => c283 h _x26 t _x29 h3 h7 _x35
  have h10 : ¬ p true 3 4 := fun t => c809 h _x31 _x29 t _x41 h7 _x35
  have h11 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h8)
  have h12 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h9)
  have h13 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h10)
  have h14 : ¬ p false 0 3 := fun t => c4881 h h1 t h12 h11
  have h15 : p true 0 3 := Classical.byContradiction (fun t => c3 h h14 t)
  have h16 : ¬ p true 1 6 := fun t => c353 h _x26 h15 _x29 t h7 _x35
  have h17 : ¬ p true 0 6 := fun t => c351 h t h15 _x29 _x31 _x35 h7
  have h18 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h16)
  have h19 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h17)
  have h20 : ¬ p false 2 3 := fun t => c260 h h19 h1 h13 t h2 h18
  have h21 : ¬ p false 1 3 := fun t => c214 h h19 h11 h5 h13 t h18
  have h22 : p true 2 3 := Classical.byContradiction (fun t => c12 h h20 t)
  have h23 : ¬ p true 4 5 := fun t => c799 h _x31 _x29 h22 h7 _x41 t
  have h24 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h23)
  have h25 : ¬ p false 5 6 := fun t => c382 h h19 h12 h2 h5 h24 t
  have h26 : ¬ p false 2 5 := fun t => c484 h h19 h1 h24 t h2 h18
  have h27 : ¬ p false 0 5 := fun t => c500 h h19 t h24 h5 h2 h18
  have h28 : ¬ p false 1 5 := fun t => c446 h h19 h11 h5 h24 t h18
  exact c1680 h h14 h21 h20 h6 h27 h28 h26 h25
theorem c8214 (_x1 : p false 0 1) (_x2 : p false 0 2) (_x6 : p false 0 6) (_x7 : p false 1 2) (_x19 : p false 4 5) (_x35 : p true 2 5) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c8213 h t _x35 _x31 _x41 _x26 _x29)
  have h1 : ¬ p true 0 4 := fun t => c8161 h t _x31 _x29 _x26 _x41
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h1)
  have h3 : ¬ p false 3 6 := fun t => c8166 h _x2 _x1 t _x7 _x35 _x31 _x41 _x26 _x29
  have h4 : ¬ p false 0 3 := fun t => c4881 h h2 t _x1 _x2
  have h5 : p true 3 6 := Classical.byContradiction (fun t => c18 h h3 t)
  have h6 : p true 0 3 := Classical.byContradiction (fun t => c3 h h4 t)
  have h7 : ¬ p true 2 4 := fun t => c823 h _x31 _x29 h5 _x41 t _x35
  have h8 : ¬ p true 1 4 := fun t => c583 h _x26 h6 h5 _x41 t _x31
  have h9 : ¬ p true 2 6 := fun t => c369 h _x26 h6 h5 t h0 _x31
  have h10 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h7)
  have h11 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h8)
  have h12 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h9)
  exact c8200 h _x6 _x1 h11 _x19 _x2 h12 h3 h10 _x7 h2 _x31 _x41 _x26
theorem c8215 (_x24 : p true 0 3) (_x36 : ¬ p true 2 6) (_x27 : ¬ p true 0 6) (_x34 : ¬ p true 2 4) (_x40 : ¬ p true 4 5) (_x39 : p true 3 6) (_x22 : p true 0 1) (_x28 : p true 1 2) (_x35 : p true 2 5) (_x25 : ¬ p true 0 4) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) : False := by
  have h0 : ¬ p true 1 6 := fun t => c367 h _x26 _x24 _x39 t _x28 _x35
  have h1 : ¬ p true 1 4 := fun t => c583 h _x26 _x24 _x39 _x41 t _x31
  have h2 : ¬ p true 5 6 := fun t => c269 h _x24 _x22 _x28 _x35 t _x39
  exact c1855 h _x25 h1 _x34 _x40 _x27 h0 _x36 h2
theorem c8216 (_x39 : p true 3 6) (_x2 : p false 0 2) (_x6 : p false 0 6) (_x7 : p false 1 2) (_x19 : p false 4 5) (_x35 : p true 2 5) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 0 1 := fun t => c8214 h t _x2 _x6 _x7 _x19 _x35 _x31 _x41 _x26 _x29
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h h0 t)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c8213 h t _x35 _x31 _x41 _x26 _x29)
  have h3 : ¬ p true 0 4 := fun t => c8161 h t _x31 _x29 _x26 _x41
  have h4 : ¬ p true 4 5 := fun t => c773 h _x29 h2 _x35 t _x41 _x39
  have h5 : ¬ p true 2 4 := fun t => c823 h _x31 _x29 _x39 _x41 t _x35
  have h6 : ¬ p true 0 6 := fun t => c375 h t _x26 _x35 h2 _x29 _x39
  have h7 : ¬ p true 2 6 := fun t => c283 h _x26 h1 _x29 _x39 t _x35
  have h8 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h5)
  have h9 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h7)
  have h10 : ¬ p true 0 3 := fun t => c8215 h t h7 h6 h5 h4 _x39 h1 h2 _x35 h3 _x31 _x41 _x26
  have h11 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h10)
  have h12 : ¬ p false 3 5 := fun t => c694 h _x6 h11 t _x19 h8 h9
  have h13 : p false 1 4 := Classical.byContradiction (fun t => c7932 h h2 _x29 t h12)
  have h14 : ¬ p false 5 6 := fun t => c430 h _x6 _x2 _x7 h13 _x19 t
  have h15 : ¬ p false 3 4 := fun t => c242 h _x6 h11 t h13 _x7 h9
  have h16 : p true 5 6 := Classical.byContradiction (fun t => c21 h h14 t)
  have h17 : p true 3 4 := Classical.byContradiction (fun t => c16 h h15 t)
  exact c505 h _x26 h1 _x29 h17 _x41 h16
theorem c8217 (_x15 : p false 2 6) (_x39 : ¬ p true 3 6) (_x22 : p true 0 1) (_x2 : p false 0 2) (_x6 : p false 0 6) (_x7 : p false 1 2) (_x19 : p false 4 5) (_x28 : p true 1 2) (_x4 : p false 0 4) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h1 : ¬ p false 3 5 := fun t => c660 h _x4 _x2 _x15 h0 t _x19
  have h2 : p false 1 4 := Classical.byContradiction (fun t => c7870 h _x39 _x28 _x29 t h1)
  have h3 : ¬ p false 0 3 := fun t => c248 h _x4 t h0 _x15 _x7 h2
  have h4 : ¬ p false 5 6 := fun t => c430 h _x6 _x2 _x7 h2 _x19 t
  have h5 : ¬ p false 3 4 := fun t => c194 h _x6 _x2 _x7 h2 t h0
  have h6 : p true 0 3 := Classical.byContradiction (fun t => c3 h h3 t)
  have h7 : p true 5 6 := Classical.byContradiction (fun t => c21 h h4 t)
  have h8 : p true 3 4 := Classical.byContradiction (fun t => c16 h h5 t)
  exact c537 h h6 _x22 _x31 h7 _x41 h8
theorem c8218 (_x2 : p false 0 2) (_x6 : p false 0 6) (_x7 : p false 1 2) (_x19 : p false 4 5) (_x35 : p true 2 5) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c8213 h t _x35 _x31 _x41 _x26 _x29)
  have h1 : ¬ p true 0 4 := fun t => c8161 h t _x31 _x29 _x26 _x41
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h1)
  have h3 : ¬ p false 0 1 := fun t => c8214 h t _x2 _x6 _x7 _x19 _x35 _x31 _x41 _x26 _x29
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h h3 t)
  have h5 : ¬ p true 3 6 := fun t => c8216 h t _x2 _x6 _x7 _x19 _x35 _x31 _x41 _x26 _x29
  have h6 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h5)
  have h7 : ¬ p false 2 6 := fun t => c8217 h t h5 h4 _x2 _x6 _x7 _x19 h0 h2 _x31 _x41 _x29
  have h8 : p true 2 6 := Classical.byContradiction (fun t => c15 h h7 t)
  have h9 : ¬ p true 3 4 := fun t => c809 h _x31 _x29 t _x41 h8 _x35
  have h10 : ¬ p true 1 4 := fun t => c403 h _x26 h4 t _x41 h8 _x35
  have h11 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h9)
  have h12 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h10)
  exact c194 h _x6 _x2 _x7 h12 h11 h6
theorem c8219 (_x36 : p true 2 6) (_x18 : p false 3 6) (_x6 : p false 0 6) (_x7 : p false 1 2) (_x19 : p false 4 5) (_x35 : p true 2 5) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 0 2 := fun t => c8218 h t _x6 _x7 _x19 _x35 _x31 _x41 _x26 _x29
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c2 h h0 t)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c8213 h t _x35 _x31 _x41 _x26 _x29)
  have h3 : ¬ p true 0 4 := fun t => c8161 h t _x31 _x29 _x26 _x41
  have h4 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h3)
  have h5 : ¬ p true 3 6 := fun t => c343 h _x26 h1 _x36 t _x29 _x31
  have h6 : ¬ p true 3 4 := fun t => c809 h _x31 _x29 t _x41 _x36 _x35
  have h7 : ¬ p true 1 4 := fun t => c463 h _x26 h1 _x36 _x41 t _x31
  have h8 : ¬ p true 0 1 := fun t => c8182 h h1 t h5 _x7 _x35 _x31 _x41 _x26 _x29
  have h9 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h6)
  have h10 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h7)
  have h11 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h8)
  have h12 : ¬ p false 2 3 := fun t => c250 h _x6 h4 h10 _x7 t _x18
  have h13 : ¬ p false 3 5 := fun t => c518 h _x6 h11 h10 _x19 t _x18
  have h14 : ¬ p false 2 4 := fun t => c146 h _x6 h11 _x7 t h9 _x18
  have h15 : p true 2 3 := Classical.byContradiction (fun t => c12 h h12 t)
  have h16 : p true 3 5 := Classical.byContradiction (fun t => c17 h h13 t)
  have h17 : p true 2 4 := Classical.byContradiction (fun t => c13 h h14 t)
  have h18 : ¬ p true 0 6 := fun t => c735 h t _x26 h16 h15 h17 _x41
  have h19 : ¬ p true 4 5 := fun t => c799 h _x31 _x29 h15 _x36 _x41 t
  have h20 : ¬ p true 1 6 := fun t => c339 h _x26 h1 _x36 t _x29 h16
  have h21 : ¬ p true 5 6 := fun t => c765 h _x29 h2 h17 _x41 t h16
  exact c1849 h h3 h7 h6 h19 h18 h20 h5 h21
theorem c8220 (_x1 : p false 0 1) (_x15 : p false 2 6) (_x18 : p false 3 6) (_x7 : p false 1 2) (_x19 : p false 4 5) (_x28 : p true 1 2) (_x35 : p true 2 5) (_x4 : p false 0 4) (_x41 : p true 4 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 3 4 := fun t => c150 h _x4 _x1 _x7 _x15 _x18 t
  have h1 : ¬ p false 5 6 := fun t => c392 h _x4 _x1 _x7 _x15 t _x19
  have h2 : p true 3 4 := Classical.byContradiction (fun t => c16 h h0 t)
  have h3 : p true 5 6 := Classical.byContradiction (fun t => c21 h h1 t)
  exact c777 h _x29 _x28 _x35 h3 _x41 h2
theorem c8221 (_x18 : p false 3 6) (_x6 : p false 0 6) (_x7 : p false 1 2) (_x19 : p false 4 5) (_x35 : p true 2 5) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 0 2 := fun t => c8218 h t _x6 _x7 _x19 _x35 _x31 _x41 _x26 _x29
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c2 h h0 t)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c8213 h t _x35 _x31 _x41 _x26 _x29)
  have h3 : ¬ p true 0 4 := fun t => c8161 h t _x31 _x29 _x26 _x41
  have h4 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h3)
  have h5 : ¬ p true 2 6 := fun t => c8219 h t _x18 _x6 _x7 _x19 _x35 _x31 _x41 _x26 _x29
  have h6 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h5)
  have h7 : ¬ p false 0 1 := fun t => c8220 h t h6 _x18 _x7 _x19 h2 _x35 h4 _x41 _x29
  have h8 : p true 0 1 := Classical.byContradiction (fun t => c1 h h7 t)
  have h9 : p true 3 6 := Classical.byContradiction (fun t => c8182 h h1 h8 t _x7 _x35 _x31 _x41 _x26 _x29)
  exact c8195 h h8 h1 h5 h9 _x35 _x31 _x41 _x26 _x29
theorem c8222 (_x6 : p false 0 6) (_x7 : p false 1 2) (_x19 : p false 4 5) (_x35 : p true 2 5) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c8213 h t _x35 _x31 _x41 _x26 _x29)
  have h1 : ¬ p false 0 2 := fun t => c8218 h t _x6 _x7 _x19 _x35 _x31 _x41 _x26 _x29
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h h1 t)
  have h3 : ¬ p false 3 6 := fun t => c8221 h t _x6 _x7 _x19 _x35 _x31 _x41 _x26 _x29
  have h4 : p true 3 6 := Classical.byContradiction (fun t => c18 h h3 t)
  have h5 : ¬ p true 2 4 := fun t => c823 h _x31 _x29 h4 _x41 t _x35
  have h6 : ¬ p true 2 6 := fun t => c343 h _x26 h2 t h4 _x29 _x31
  have h7 : ¬ p true 5 6 := fun t => c313 h _x26 h2 h0 _x29 h4 t
  have h8 : ¬ p true 0 1 := fun t => c8195 h t h2 h6 h4 _x35 _x31 _x41 _x26 _x29
  have h9 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h5)
  have h10 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h7)
  have h11 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h8)
  exact c382 h _x6 h11 _x7 h9 _x19 h10
theorem c8223 (_x7 : p false 1 2) (_x19 : p false 4 5) (_x35 : p true 2 5) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c8213 h t _x35 _x31 _x41 _x26 _x29)
  have h1 : ¬ p true 0 4 := fun t => c8161 h t _x31 _x29 _x26 _x41
  have h2 : ¬ p false 0 6 := fun t => c8222 h t _x7 _x19 _x35 _x31 _x41 _x26 _x29
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c6 h h2 t)
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t h2 _x29)
  have h5 : ¬ p true 3 6 := fun t => c375 h h3 _x26 _x35 h0 _x29 t
  have h6 : ¬ p true 2 4 := fun t => c491 h h3 _x26 _x31 h0 t _x41
  have h7 : ¬ p true 1 4 := fun t => c495 h h3 _x26 _x35 h0 t _x41
  have h8 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h5)
  have h9 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h6)
  have h10 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h7)
  have h11 : ¬ p false 1 6 := fun t => c758 h t _x7 h9 _x19 h4 h8
  have h12 : ¬ p false 2 6 := fun t => c780 h h10 _x7 t h8 h4 _x19
  have h13 : p true 1 6 := Classical.byContradiction (fun t => c11 h h11 t)
  have h14 : p true 2 6 := Classical.byContradiction (fun t => c15 h h12 t)
  have h15 : ¬ p true 0 3 := fun t => c353 h _x26 t _x29 h13 h14 _x35
  have h16 : ¬ p true 2 3 := fun t => c377 h h3 _x26 _x35 t _x29 h13
  have h17 : ¬ p true 3 5 := fun t => c379 h h3 _x26 t _x29 h0 h14
  have h18 : ¬ p false 0 1 := fun t => c8169 h h11 h14 t h8 _x7 _x35 _x31 _x41 _x26 _x29
  have h19 : p true 4 5 := Classical.byContradiction (fun t => c1646 h h15 h16 h17 h5 h1 h7 h6 t)
  have h20 : p true 0 1 := Classical.byContradiction (fun t => c1 h h18 t)
  exact c387 h h3 h20 h0 _x35 h19 _x41
theorem c8224 (_x27 : p true 0 6) (_x22 : p true 0 1) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 1 4 := fun t => c403 h _x26 _x22 t _x41 _x36 _x35
  have h1 : ¬ p true 3 6 := fun t => c283 h _x26 _x22 _x29 t _x36 _x35
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c8213 h t _x35 _x31 _x41 _x26 _x29)
  have h3 : ¬ p true 4 5 := fun t => c391 h _x26 _x22 h2 _x36 _x41 t
  have h4 : ¬ p true 0 4 := fun t => c8161 h t _x31 _x29 _x26 _x41
  have h5 : ¬ p true 2 4 := fun t => c491 h _x27 _x26 _x31 h2 t _x41
  have h6 : ¬ p true 2 3 := fun t => c373 h _x27 _x26 _x31 _x29 t _x36
  have h7 : ¬ p true 0 3 := fun t => c351 h _x27 t _x29 _x31 _x35 _x36
  have h8 : ¬ p true 3 5 := fun t => c379 h _x27 _x26 t _x29 h2 _x36
  exact c1646 h h7 h6 h8 h1 h4 h0 h5 h3
theorem c8225 (_x38 : ¬ p true 3 5) (_x33 : ¬ p true 2 3) (_x34 : ¬ p true 2 4) (_x6 : p false 0 6) (_x30 : ¬ p true 1 4) (_x39 : ¬ p true 3 6) (_x40 : ¬ p true 4 5) (_x36 : p true 2 6) (_x28 : p true 1 2) (_x25 : ¬ p true 0 4) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h4 : p true 0 3 := Classical.byContradiction (fun t => c1646 h t _x33 _x38 _x39 _x25 _x30 _x34 _x40)
  have h5 : ¬ p false 5 6 := fun t => c706 h _x6 h2 h1 h0 h3 t
  have h6 : ¬ p true 5 6 := fun t => c349 h _x26 h4 _x29 _x28 _x36 t
  exact c21 h h5 h6
theorem c8226 (_x33 : ¬ p true 2 3) (_x34 : ¬ p true 2 4) (_x1 : ¬ p false 0 1) (_x6 : p false 0 6) (_x30 : ¬ p true 1 4) (_x39 : ¬ p true 3 6) (_x40 : ¬ p true 4 5) (_x36 : p true 2 6) (_x18 : p false 3 6) (_x7 : ¬ p false 1 2) (_x19 : p false 4 5) (_x28 : p true 1 2) (_x25 : ¬ p true 0 4) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h3 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h4 : ¬ p false 2 5 := fun t => c722 h _x6 h2 _x19 t h3 _x18
  have h5 : ¬ p false 0 5 := fun t => c738 h _x6 t _x19 h0 h3 _x18
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c8225 h t _x33 _x34 _x6 _x30 _x39 _x40 _x36 _x28 _x25 _x26 _x29)
  have h7 : ¬ p true 0 2 := fun t => c5354 h _x41 _x7 h3 _x29 t h6
  have h8 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h7)
  have h9 : ¬ p false 1 3 := fun t => c210 h _x6 h8 h0 h1 t _x18
  have h10 : ¬ p false 3 5 := fun t => c638 h _x6 h8 h0 _x19 t _x18
  have h11 : ¬ p false 1 6 := fun t => c208 h h2 h8 h3 _x18 t h1
  have h12 : ¬ p false 5 6 := fun t => c632 h h2 h8 h3 _x18 t _x19
  exact c1330 h _x1 _x7 h9 h11 h5 h4 h10 h12
theorem c8227 (_x34 : ¬ p true 2 4) (_x1 : ¬ p false 0 1) (_x27 : ¬ p true 0 6) (_x22 : p true 0 1) (_x37 : ¬ p true 3 4) (_x36 : p true 2 6) (_x18 : p false 3 6) (_x7 : ¬ p false 1 2) (_x19 : p false 4 5) (_x28 : p true 1 2) (_x35 : p true 2 5) (_x25 : ¬ p true 0 4) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h1 : ¬ p true 1 4 := fun t => c403 h _x26 _x22 t _x41 _x36 _x35
  have h2 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h1)
  have h3 : ¬ p true 3 6 := fun t => c283 h _x26 _x22 _x29 t _x36 _x35
  have h4 : ¬ p true 4 5 := fun t => c391 h _x26 _x22 _x28 _x36 _x41 t
  have h5 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h6 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h7 : p true 2 3 := Classical.byContradiction (fun t => c8226 h t _x34 _x1 h0 h1 h3 h4 _x36 _x18 _x7 _x19 _x28 _x25 _x41 _x26 _x29)
  have h8 : ¬ p true 5 6 := fun t => c277 h _x26 _x22 _x29 h7 _x36 t
  have h9 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h8)
  have h10 : p true 1 6 := Classical.byContradiction (fun t => c1839 h h1 _x34 _x37 h4 _x27 t h3 h8)
  have h11 : ¬ p true 0 3 := fun t => c353 h _x26 t _x29 h10 _x36 _x35
  have h12 : ¬ p true 3 5 := fun t => c299 h _x26 _x22 h10 _x36 h7 t
  have h13 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h11)
  have h14 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h12)
  have h15 : ¬ p false 2 6 := fun t => c694 h h0 h13 h14 _x19 h6 t
  have h16 : ¬ p false 1 6 := fun t => c576 h h5 h13 h14 h9 t h2
  have h17 : ¬ p false 2 3 := fun t => c670 h h0 h13 t h6 _x19 h9
  have h18 : ¬ p false 0 2 := fun t => c640 h h13 t h6 _x19 h9 _x18
  have h19 : ¬ p false 1 5 := fun t => c584 h h5 h13 _x18 h9 t h2
  have h20 : ¬ p false 2 5 := fun t => c704 h h5 h13 _x18 h9 t h6
  have h21 : ¬ p false 1 3 := fun t => c550 h h0 h13 t h2 _x19 h9
  exact c1174 h _x1 h21 h19 h16 h18 h17 h20 h15
theorem c8228 (_x34 : p true 2 4) (_x27 : ¬ p true 0 6) (_x30 : ¬ p true 1 4) (_x39 : ¬ p true 3 6) (_x40 : ¬ p true 4 5) (_x22 : p true 0 1) (_x37 : ¬ p true 3 4) (_x28 : p true 1 2) (_x35 : p true 2 5) (_x25 : ¬ p true 0 4) (_x41 : p true 4 6) (_x26 : p true 0 5) : False := by
  have h0 : ¬ p true 1 6 := fun t => c423 h _x26 _x22 t _x41 _x34 _x35
  have h1 : ¬ p true 5 6 := fun t => c385 h _x26 _x22 _x28 _x34 _x41 t
  exact c1849 h _x25 _x30 _x37 _x40 _x27 h0 _x39 h1
theorem c8229 (_x22 : p true 0 1) (_x36 : p true 2 6) (_x18 : p false 3 6) (_x19 : p false 4 5) (_x35 : p true 2 5) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 3 4 := fun t => c809 h _x31 _x29 t _x41 _x36 _x35
  have h1 : ¬ p false 1 2 := fun t => c8223 h t _x19 _x35 _x31 _x41 _x26 _x29
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c8213 h t _x35 _x31 _x41 _x26 _x29)
  have h3 : ¬ p true 0 4 := fun t => c8161 h t _x31 _x29 _x26 _x41
  have h4 : ¬ p true 4 5 := fun t => c391 h _x26 _x22 h2 _x36 _x41 t
  have h5 : ¬ p true 3 6 := fun t => c283 h _x26 _x22 _x29 t _x36 _x35
  have h6 : ¬ p true 1 4 := fun t => c403 h _x26 _x22 t _x41 _x36 _x35
  have h7 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h6)
  have h8 : ¬ p true 0 6 := fun t => c8224 h t _x22 _x36 _x35 _x31 _x41 _x26 _x29
  have h9 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h8)
  have h10 : ¬ p true 2 4 := fun t => c8228 h t h8 h6 h5 h4 _x22 h0 h2 _x35 h3 _x41 _x26
  have h11 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h10)
  have h12 : p false 0 1 := Classical.byContradiction (fun t => c8227 h h10 t h8 _x22 h0 _x36 _x18 h1 _x19 h2 _x35 h3 _x41 _x26 _x29)
  have h13 : ¬ p false 2 3 := fun t => c166 h h9 h12 h7 h11 t _x18
  have h14 : ¬ p false 3 5 := fun t => c518 h h9 h12 h7 _x19 t _x18
  have h15 : p true 2 3 := Classical.byContradiction (fun t => c12 h h13 t)
  have h16 : p true 3 5 := Classical.byContradiction (fun t => c17 h h14 t)
  have h17 : ¬ p true 5 6 := fun t => c277 h _x26 _x22 _x29 h15 _x36 t
  have h18 : ¬ p true 1 6 := fun t => c299 h _x26 _x22 t _x36 h15 h16
  exact c1839 h h6 h10 h0 h4 h8 h18 h5 h17
theorem c8230 (_x32 : p true 1 6) (_x40 : ¬ p true 4 5) (_x33 : p true 2 3) (_x38 : p true 3 5) (_x30 : ¬ p true 1 4) (_x34 : ¬ p true 2 4) (_x22 : ¬ p true 0 1) (_x37 : ¬ p true 3 4) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x31 : p true 1 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c3485 h t _x22 _x31 _x30 _x40 _x33 _x37 _x32 _x29 _x34 _x36 _x35)
  exact c339 h _x26 h0 _x36 _x32 _x29 _x38
theorem c8231 (_x27 : ¬ p true 0 6) (_x30 : ¬ p true 1 4) (_x34 : ¬ p true 2 4) (_x39 : ¬ p true 3 6) (_x36 : p true 2 6) (_x18 : p false 3 6) (_x19 : p false 4 5) (_x35 : p true 2 5) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h2 : ¬ p true 0 1 := fun t => c8229 h t _x36 _x18 _x19 _x35 _x31 _x41 _x26 _x29
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h2)
  have h4 : ¬ p true 3 4 := fun t => c809 h _x31 _x29 t _x41 _x36 _x35
  have h5 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h4)
  have h6 : ¬ p false 1 2 := fun t => c8223 h t _x19 _x35 _x31 _x41 _x26 _x29
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c8213 h t _x35 _x31 _x41 _x26 _x29)
  have h8 : ¬ p true 0 4 := fun t => c8161 h t _x31 _x29 _x26 _x41
  have h9 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h10 : ¬ p false 1 5 := fun t => c530 h h9 h3 t _x19 h5 _x18
  have h11 : ¬ p false 3 5 := fun t => c518 h h9 h3 h0 _x19 t _x18
  have h12 : ¬ p false 2 3 := fun t => c166 h h9 h3 h0 h1 t _x18
  have h13 : p true 3 5 := Classical.byContradiction (fun t => c17 h h11 t)
  have h14 : p true 2 3 := Classical.byContradiction (fun t => c12 h h12 t)
  have h15 : ¬ p true 4 5 := fun t => c785 h _x29 h7 _x36 _x41 t h13
  have h16 : ¬ p true 1 6 := fun t => c8230 h t h15 h14 h13 _x30 _x34 h2 h4 _x36 _x35 _x31 _x26 _x29
  have h17 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h16)
  have h18 : p true 5 6 := Classical.byContradiction (fun t => c1859 h h8 _x30 _x34 h4 _x27 h16 _x39 t)
  have h19 : ¬ p false 0 5 := fun t => c538 h t h3 h17 _x18 h5 _x19
  have h20 : ¬ p false 0 2 := fun t => c184 h t h3 h17 _x18 h5 h1
  have h21 : ¬ p true 0 3 := fun t => c349 h _x26 t _x29 h7 _x36 h18
  have h22 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h21)
  have h23 : ¬ p false 2 6 := fun t => c168 h h22 h3 h0 h1 t _x18
  have h24 : ¬ p false 5 6 := fun t => c520 h h22 h3 h0 _x19 t _x18
  exact c1530 h h20 h6 h12 h23 h19 h10 h11 h24
theorem c8232 (_x30 : ¬ p true 1 4) (_x34 : ¬ p true 2 4) (_x39 : ¬ p true 3 6) (_x36 : p true 2 6) (_x18 : p false 3 6) (_x19 : p false 4 5) (_x35 : p true 2 5) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : ¬ p true 0 1 := fun t => c8229 h t _x36 _x18 _x19 _x35 _x31 _x41 _x26 _x29
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h1)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c8213 h t _x35 _x31 _x41 _x26 _x29)
  have h4 : ¬ p true 0 4 := fun t => c8161 h t _x31 _x29 _x26 _x41
  have h5 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h4)
  have h6 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h7 : p true 0 6 := Classical.byContradiction (fun t => c8231 h t _x30 _x34 _x39 _x36 _x18 _x19 _x35 _x31 _x41 _x26 _x29)
  have h8 : ¬ p true 2 3 := fun t => c373 h h7 _x26 _x31 _x29 t _x36
  have h9 : ¬ p true 0 3 := fun t => c351 h h7 t _x29 _x31 _x35 _x36
  have h10 : ¬ p true 3 5 := fun t => c379 h h7 _x26 t _x29 h3 _x36
  have h11 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h9)
  have h12 : p true 4 5 := Classical.byContradiction (fun t => c1646 h h9 h8 h10 _x39 h4 _x30 _x34 t)
  have h13 : ¬ p false 2 6 := fun t => c168 h h11 h2 h6 h0 t _x18
  have h14 : ¬ p false 0 2 := fun t => c4875 h h13 h5 h11 t h2
  have h15 : ¬ p true 0 2 := fun t => c435 h h7 t h3 _x31 h12 _x41
  exact c2 h h14 h15
theorem c8233 (_x34 : ¬ p true 2 4) (_x39 : ¬ p true 3 6) (_x36 : p true 2 6) (_x18 : p false 3 6) (_x19 : p false 4 5) (_x35 : p true 2 5) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c8213 h t _x35 _x31 _x41 _x26 _x29)
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c8232 h t _x34 _x39 _x36 _x18 _x19 _x35 _x31 _x41 _x26 _x29)
  have h3 : ¬ p true 0 6 := fun t => c495 h t _x26 _x35 h0 h2 _x41
  have h4 : ¬ p true 0 2 := fun t => c463 h _x26 t _x36 _x41 h2 _x31
  have h5 : ¬ p true 3 5 := fun t => c813 h h2 _x29 t _x35 _x36 _x41
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h3)
  have h7 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h4)
  have h8 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h5)
  exact c638 h h6 h7 h1 _x19 h8 _x18
theorem c8234 (_x30 : p true 1 4) (_x34 : p true 2 4) (_x1 : p false 0 1) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 4 := fun t => c8161 h t _x31 _x29 _x26 _x41
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h0)
  have h2 : ¬ p true 0 2 := fun t => c463 h _x26 t _x36 _x41 _x30 _x31
  have h3 : ¬ p true 0 3 := fun t => c111 h _x26 t _x29 _x30 _x34 _x35
  have h4 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h2)
  have h5 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h3)
  exact c4853 h _x34 h1 h5 h4 _x1
theorem c8235 (_x39 : ¬ p true 3 6) (_x36 : p true 2 6) (_x18 : p false 3 6) (_x19 : p false 4 5) (_x35 : p true 2 5) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 1 := fun t => c8229 h t _x36 _x18 _x19 _x35 _x31 _x41 _x26 _x29
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h0)
  have h2 : ¬ p true 3 4 := fun t => c809 h _x31 _x29 t _x41 _x36 _x35
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c8213 h t _x35 _x31 _x41 _x26 _x29)
  have h4 : ¬ p true 0 4 := fun t => c8161 h t _x31 _x29 _x26 _x41
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c8233 h t _x39 _x36 _x18 _x19 _x35 _x31 _x41 _x26 _x29)
  have h6 : ¬ p true 0 6 := fun t => c491 h t _x26 _x31 h3 h5 _x41
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h6)
  have h8 : ¬ p true 1 4 := fun t => c8234 h t h5 h1 _x36 _x35 _x31 _x41 _x26 _x29
  have h9 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h8)
  have h10 : ¬ p false 3 5 := fun t => c518 h h7 h1 h9 _x19 t _x18
  have h11 : p true 3 5 := Classical.byContradiction (fun t => c17 h h10 t)
  have h12 : ¬ p true 4 5 := fun t => c785 h _x29 h3 _x36 _x41 t h11
  have h13 : ¬ p true 5 6 := fun t => c765 h _x29 h3 h5 _x41 t h11
  have h14 : ¬ p true 1 6 := fun t => c811 h t _x29 h11 _x35 h5 _x41
  exact c1849 h h4 h8 h2 h12 h6 h14 _x39 h13
theorem c8236 (_x36 : p true 2 6) (_x18 : p false 3 6) (_x19 : p false 4 5) (_x35 : p true 2 5) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c8213 h t _x35 _x31 _x41 _x26 _x29)
  have h1 : ¬ p true 0 4 := fun t => c8161 h t _x31 _x29 _x26 _x41
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h1)
  have h3 : ¬ p true 0 1 := fun t => c8229 h t _x36 _x18 _x19 _x35 _x31 _x41 _x26 _x29
  have h4 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h3)
  have h5 : p true 3 6 := Classical.byContradiction (fun t => c8235 h t _x36 _x18 _x19 _x35 _x31 _x41 _x26 _x29)
  have h6 : ¬ p true 0 2 := fun t => c343 h _x26 t _x36 h5 _x29 _x31
  have h7 : ¬ p true 0 3 := fun t => c369 h _x26 t h5 _x36 h0 _x31
  have h8 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h6)
  have h9 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h7)
  exact c4881 h h2 h9 h4 h8
theorem c8237 (_x2 : p false 0 2) (_x1 : p false 0 1) (_x13 : p false 2 4) (_x39 : p true 3 6) (_x15 : p false 2 6) (_x18 : p false 3 6) (_x19 : p false 4 5) (_x28 : p true 1 2) (_x35 : p true 2 5) (_x4 : p false 0 4) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 1 3 := fun t => c162 h _x4 _x1 t _x18 _x15 _x13
  have h1 : ¬ p true 0 6 := fun t => c375 h t _x26 _x35 _x28 _x29 _x39
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h1)
  have h3 : ¬ p false 1 5 := fun t => c410 h h2 _x1 t _x19 _x13 _x15
  have h4 : ¬ p false 0 3 := fun t => c4881 h _x4 t _x1 _x2
  have h5 : ¬ p false 3 5 := fun t => c660 h _x4 _x2 _x15 _x18 t _x19
  have h6 : p true 0 3 := Classical.byContradiction (fun t => c3 h h4 t)
  have h7 : p false 1 4 := Classical.byContradiction (fun t => c7932 h _x28 _x29 t h5)
  have h8 : ¬ p true 1 6 := fun t => c367 h _x26 h6 _x39 t _x28 _x35
  have h9 : ¬ p false 2 3 := fun t => c166 h h2 _x1 h7 _x13 t _x18
  have h10 : ¬ p false 2 5 := fun t => c398 h h2 _x1 h7 _x19 t _x15
  have h11 : ¬ p false 3 4 := fun t => c172 h _x2 _x1 h7 t _x18 _x15
  have h12 : ¬ p false 5 6 := fun t => c400 h _x2 _x1 h7 _x19 t _x15
  have h13 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h8)
  have h14 : p false 0 5 := Classical.byContradiction (fun t => c1685 h h4 h0 h9 h11 t h3 h10 h12)
  exact c418 h h14 _x1 h13 _x15 _x13 _x19
theorem c8238 (_x1 : p false 0 1) (_x39 : p true 3 6) (_x18 : p false 3 6) (_x19 : p false 4 5) (_x35 : p true 2 5) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c8213 h t _x35 _x31 _x41 _x26 _x29)
  have h1 : ¬ p true 0 6 := fun t => c375 h t _x26 _x35 h0 _x29 _x39
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h1)
  have h3 : ¬ p true 2 4 := fun t => c823 h _x31 _x29 _x39 _x41 t _x35
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h3)
  have h5 : ¬ p true 4 5 := fun t => c773 h _x29 h0 _x35 t _x41 _x39
  have h6 : ¬ p true 2 6 := fun t => c8236 h t _x18 _x19 _x35 _x31 _x41 _x26 _x29
  have h7 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h6)
  have h8 : ¬ p true 0 4 := fun t => c8161 h t _x31 _x29 _x26 _x41
  have h9 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h8)
  have h10 : ¬ p false 0 2 := fun t => c8237 h t _x1 h4 _x39 h7 _x18 _x19 h0 _x35 h9 _x26 _x29
  have h11 : p true 0 2 := Classical.byContradiction (fun t => c2 h h10 t)
  have h12 : ¬ p true 5 6 := fun t => c313 h _x26 h11 h0 _x29 _x39 t
  have h13 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h12)
  have h14 : ¬ p true 1 4 := fun t => c8194 h t h13 _x19 h7 _x39 _x35 h9 _x31 _x41 _x26
  have h15 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h14)
  have h16 : p true 1 6 := Classical.byContradiction (fun t => c1855 h h8 h14 h3 h5 h1 t h6 h12)
  have h17 : ¬ p false 3 5 := fun t => c518 h h2 _x1 h15 _x19 t _x18
  have h18 : ¬ p true 3 5 := fun t => c319 h _x26 h11 h0 h16 _x39 t
  exact c17 h h17 h18
theorem c8239 (_x39 : p true 3 6) (_x18 : p false 3 6) (_x19 : p false 4 5) (_x35 : p true 2 5) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 2 6 := fun t => c8236 h t _x18 _x19 _x35 _x31 _x41 _x26 _x29
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h0)
  have h2 : ¬ p false 1 2 := fun t => c8223 h t _x19 _x35 _x31 _x41 _x26 _x29
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c8213 h t _x35 _x31 _x41 _x26 _x29)
  have h4 : ¬ p true 0 4 := fun t => c8161 h t _x31 _x29 _x26 _x41
  have h5 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h4)
  have h6 : ¬ p true 4 5 := fun t => c773 h _x29 h3 _x35 t _x41 _x39
  have h7 : ¬ p true 2 4 := fun t => c823 h _x31 _x29 _x39 _x41 t _x35
  have h8 : ¬ p true 0 6 := fun t => c375 h t _x26 _x35 h3 _x29 _x39
  have h9 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h7)
  have h10 : ¬ p false 0 1 := fun t => c8238 h t _x39 _x18 _x19 _x35 _x31 _x41 _x26 _x29
  have h11 : p true 0 1 := Classical.byContradiction (fun t => c1 h h10 t)
  have h12 : ¬ p true 0 2 := fun t => c8195 h h11 t h0 _x39 _x35 _x31 _x41 _x26 _x29
  have h13 : ¬ p true 0 3 := fun t => c8215 h t h0 h8 h7 h6 _x39 h11 h3 _x35 h4 _x31 _x41 _x26
  have h14 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h12)
  have h15 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h13)
  have h16 : ¬ p false 3 5 := fun t => c660 h h5 h14 h1 _x18 t _x19
  have h17 : ¬ p false 5 6 := fun t => c640 h h15 h14 h9 _x19 t _x18
  have h18 : ¬ p false 2 5 := fun t => c700 h h5 h15 _x18 h1 t _x19
  have h19 : ¬ p false 0 5 := fun t => c698 h t h15 _x18 h1 h9 _x19
  have h20 : p false 1 4 := Classical.byContradiction (fun t => c7932 h h3 _x29 t h16)
  have h21 : ¬ p false 1 3 := fun t => c222 h h5 h14 h1 _x18 t h20
  have h22 : ¬ p false 1 6 := fun t => c212 h h15 h14 h9 h20 t _x18
  exact c1330 h h10 h2 h21 h22 h19 h18 h16 h17
theorem c8240 (_x21 : ¬ p false 5 6) (_x34 : ¬ p true 2 4) (_x2 : p false 0 2) (_x1 : ¬ p false 0 1) (_x18 : p false 3 6) (_x19 : p false 4 5) (_x35 : p true 2 5) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : ¬ p true 2 6 := fun t => c8236 h t _x18 _x19 _x35 _x31 _x41 _x26 _x29
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h1)
  have h3 : ¬ p true 0 4 := fun t => c8161 h t _x31 _x29 _x26 _x41
  have h4 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h3)
  have h5 : ¬ p true 3 6 := fun t => c8239 h t _x18 _x19 _x35 _x31 _x41 _x26 _x29
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c8213 h t _x35 _x31 _x41 _x26 _x29)
  have h7 : ¬ p false 3 5 := fun t => c660 h h4 _x2 h2 _x18 t _x19
  have h8 : p false 1 4 := Classical.byContradiction (fun t => c7870 h h5 h6 _x29 t h7)
  have h9 : ¬ p false 1 3 := fun t => c222 h h4 _x2 h2 _x18 t h8
  have h10 : p false 0 6 := Classical.byContradiction (fun t => c6727 h h7 t _x29)
  have h11 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h12 : ¬ p false 1 2 := fun t => c8223 h t _x19 _x35 _x31 _x41 _x26 _x29
  have h13 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h14 : ¬ p true 3 4 := fun t => c505 h _x26 h11 _x29 t _x41 h13
  have h15 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h14)
  have h16 : ¬ p false 0 5 := fun t => c658 h t _x2 h2 _x18 h15 _x19
  have h17 : ¬ p false 2 5 := fun t => c650 h h10 _x2 t _x19 h15 _x18
  have h18 : p false 1 6 := Classical.byContradiction (fun t => c1330 h _x1 h12 h9 t h16 h17 h7 _x21)
  have h19 : ¬ p false 2 3 := fun t => c208 h h4 _x2 t _x18 h18 h8
  have h20 : ¬ p false 0 3 := fun t => c212 h t _x2 h0 h8 h18 _x18
  have h21 : p true 2 3 := Classical.byContradiction (fun t => c12 h h19 t)
  have h22 : ¬ p true 1 4 := fun t => c7793 h h18 h19 _x35 h16 h20 _x34 h6 h0 _x29 t h7
  have h23 : p true 0 3 := Classical.byContradiction (fun t => c3 h h20 t)
  have h24 : ¬ p true 0 6 := fun t => c355 h t h23 h21 h6 _x31 h13
  have h25 : ¬ p true 1 6 := fun t => c357 h _x26 h23 h21 h6 t h13
  exact c1861 h h3 h22 _x34 h14 h24 h25 h1 h5
theorem c8241 (_x32 : ¬ p true 1 6) (_x30 : ¬ p true 1 4) (_x27 : ¬ p true 0 6) (_x33 : p true 2 3) (_x34 : ¬ p true 2 4) (_x22 : p true 0 1) (_x39 : ¬ p true 3 6) (_x36 : ¬ p true 2 6) (_x28 : p true 1 2) (_x25 : ¬ p true 0 4) (_x26 : p true 0 5) : False := by
  have h0 : p true 3 4 := Classical.byContradiction (fun t => c1861 h _x25 _x30 _x34 t _x27 _x32 _x36 _x39)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c1856 h _x25 _x30 _x34 t _x27 _x32 _x36 _x39)
  exact c23 h _x26 _x22 _x28 _x33 h0 h1
theorem c8242 (_x32 : p true 1 6) (_x24 : p true 0 3) (_x33 : p true 2 3) (_x34 : ¬ p true 2 4) (_x38 : p true 3 5) (_x39 : ¬ p true 3 6) (_x36 : ¬ p true 2 6) (_x35 : p true 2 5) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c8213 h t _x35 _x31 _x41 _x26 _x29)
  have h1 : ¬ p true 0 4 := fun t => c8161 h t _x31 _x29 _x26 _x41
  have h2 : ¬ p true 3 4 := fun t => c569 h _x26 _x24 t _x41 _x32 _x31
  have h3 : ¬ p true 4 5 := fun t => c559 h _x26 _x24 _x29 _x32 _x41 t
  have h4 : ¬ p true 5 6 := fun t => c357 h _x26 _x24 _x33 h0 _x32 t
  exact c7788 h _x36 h4 _x39 h3 h2 h1 _x35 _x24 _x34 h0 _x38
theorem c8243 (_x34 : ¬ p true 2 4) (_x2 : p false 0 2) (_x1 : ¬ p false 0 1) (_x18 : p false 3 6) (_x19 : p false 4 5) (_x35 : p true 2 5) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 3 6 := fun t => c8239 h t _x18 _x19 _x35 _x31 _x41 _x26 _x29
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c8213 h t _x35 _x31 _x41 _x26 _x29)
  have h2 : ¬ p true 2 6 := fun t => c8236 h t _x18 _x19 _x35 _x31 _x41 _x26 _x29
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h2)
  have h4 : ¬ p true 0 4 := fun t => c8161 h t _x31 _x29 _x26 _x41
  have h5 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h4)
  have h6 : ¬ p false 3 5 := fun t => c660 h h5 _x2 h3 _x18 t _x19
  have h7 : p false 1 4 := Classical.byContradiction (fun t => c7870 h h0 h1 _x29 t h6)
  have h8 : p true 3 5 := Classical.byContradiction (fun t => c17 h h6 t)
  have h9 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h10 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h11 : p false 5 6 := Classical.byContradiction (fun t => c8240 h t _x34 _x2 _x1 _x18 _x19 _x35 _x31 _x41 _x26 _x29)
  have h12 : ¬ p false 2 3 := fun t => c632 h h5 _x2 t _x18 h11 _x19
  have h13 : ¬ p false 0 3 := fun t => c640 h t _x2 h10 _x19 h11 _x18
  have h14 : p true 2 3 := Classical.byContradiction (fun t => c12 h h12 t)
  have h15 : p true 0 3 := Classical.byContradiction (fun t => c3 h h13 t)
  have h16 : ¬ p true 1 6 := fun t => c8242 h t h15 h14 _x34 h8 h0 h2 _x35 _x31 _x41 _x26 _x29
  have h17 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h16)
  have h18 : ¬ p false 0 5 := fun t => c444 h t _x2 h10 h7 h17 h11
  have h19 : ¬ p true 1 4 := fun t => c7793 h h17 h12 _x35 h18 h13 _x34 h1 h10 _x29 t h6
  have h20 : p true 0 6 := Classical.byContradiction (fun t => c8241 h h16 h19 t h14 _x34 h9 h0 h2 h1 h4 _x26)
  have h21 : ¬ p true 3 4 := fun t => c611 h h20 _x26 _x31 _x29 t _x41
  have h22 : p true 4 5 := Classical.byContradiction (fun t => c6549 h _x35 _x31 h21 t h2 h1 h16 h19 h15 h9 h8 h20 _x29)
  exact c387 h h20 h9 h1 _x35 h22 _x41
theorem c8244 (_x2 : p false 0 2) (_x1 : ¬ p false 0 1) (_x18 : p false 3 6) (_x19 : p false 4 5) (_x35 : p true 2 5) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : ¬ p true 3 6 := fun t => c8239 h t _x18 _x19 _x35 _x31 _x41 _x26 _x29
  have h2 : ¬ p true 2 6 := fun t => c8236 h t _x18 _x19 _x35 _x31 _x41 _x26 _x29
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h2)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c8213 h t _x35 _x31 _x41 _x26 _x29)
  have h5 : ¬ p true 0 4 := fun t => c8161 h t _x31 _x29 _x26 _x41
  have h6 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h5)
  have h7 : ¬ p false 3 5 := fun t => c660 h h6 _x2 h3 _x18 t _x19
  have h8 : p true 3 5 := Classical.byContradiction (fun t => c17 h h7 t)
  have h9 : p false 1 4 := Classical.byContradiction (fun t => c7870 h h1 h4 _x29 t h7)
  have h10 : p true 2 4 := Classical.byContradiction (fun t => c8243 h t _x2 _x1 _x18 _x19 _x35 _x31 _x41 _x26 _x29)
  have h11 : ¬ p true 3 4 := fun t => c39 h _x26 h0 _x29 t h10 _x35
  have h12 : ¬ p true 1 6 := fun t => c423 h _x26 h0 t _x41 h10 _x35
  have h13 : ¬ p true 5 6 := fun t => c385 h _x26 h0 h4 h10 _x41 t
  have h14 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h11)
  have h15 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h12)
  have h16 : ¬ p false 2 3 := fun t => c208 h h6 _x2 t _x18 h15 h9
  have h17 : ¬ p false 0 3 := fun t => c220 h t _x2 h3 h15 h9 h14
  have h18 : p true 2 3 := Classical.byContradiction (fun t => c12 h h16 t)
  have h19 : p true 0 3 := Classical.byContradiction (fun t => c3 h h17 t)
  have h20 : ¬ p true 1 4 := fun t => c47 h _x26 h0 t h10 h18 h8
  exact c5194 h h10 h0 h2 h1 _x31 h12 h19 h13 h11 h20 h4 h8
theorem c8245 (_x38 : p true 3 5) (_x42 : ¬ p true 5 6) (_x32 : ¬ p true 1 6) (_x34 : p true 2 4) (_x23 : p true 0 2) (_x22 : p true 0 1) (_x39 : ¬ p true 3 6) (_x36 : ¬ p true 2 6) (_x25 : ¬ p true 0 4) (_x31 : p true 1 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 4 5 := fun t => c45 h _x23 _x22 _x29 _x38 t _x34
  exact c6051 h _x34 h0 _x39 _x31 _x36 _x32 _x42 _x25 _x26 _x23 _x38 _x29
theorem c8246 (_x34 : p true 2 4) (_x1 : ¬ p false 0 1) (_x18 : p false 3 6) (_x19 : p false 4 5) (_x35 : p true 2 5) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 0 2 := fun t => c8244 h t _x1 _x18 _x19 _x35 _x31 _x41 _x26 _x29
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c2 h h0 t)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : ¬ p true 3 6 := fun t => c8239 h t _x18 _x19 _x35 _x31 _x41 _x26 _x29
  have h4 : ¬ p true 2 6 := fun t => c8236 h t _x18 _x19 _x35 _x31 _x41 _x26 _x29
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h4)
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c8213 h t _x35 _x31 _x41 _x26 _x29)
  have h7 : ¬ p true 0 4 := fun t => c8161 h t _x31 _x29 _x26 _x41
  have h8 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h7)
  have h9 : ¬ p true 3 4 := fun t => c39 h _x26 h2 _x29 t _x34 _x35
  have h10 : ¬ p true 1 6 := fun t => c423 h _x26 h2 t _x41 _x34 _x35
  have h11 : ¬ p true 0 6 := fun t => c491 h t _x26 _x31 h6 _x34 _x41
  have h12 : ¬ p true 5 6 := fun t => c385 h _x26 h2 h6 _x34 _x41 t
  have h13 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h9)
  have h14 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h10)
  have h15 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h11)
  have h16 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h12)
  have h17 : ¬ p true 3 5 := fun t => c8245 h t h12 h10 _x34 h1 h2 h3 h4 h7 _x31 _x26 _x29
  have h18 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h17)
  have h19 : ¬ p false 2 3 := fun t => c724 h h15 h8 _x19 h18 t h5
  have h20 : ¬ p false 2 5 := fun t => c718 h h15 h8 h13 h18 t h5
  have h21 : ¬ p false 1 5 := fun t => c598 h h15 h8 h13 h18 t h14
  have h22 : p true 2 3 := Classical.byContradiction (fun t => c12 h h19 t)
  have h23 : ¬ p true 4 5 := fun t => c35 h _x26 h2 _x29 h22 _x34 t
  have h24 : p true 1 4 := Classical.byContradiction (fun t => c1848 h h7 t h9 h23 h11 h4 h3 h12)
  have h25 : ¬ p true 0 3 := fun t => c111 h _x26 t _x29 h24 _x34 _x35
  have h26 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h25)
  have h27 : ¬ p false 2 4 := fun t => c694 h h15 h26 h18 _x19 t h5
  have h28 : ¬ p false 1 4 := fun t => c574 h h15 h26 h18 _x19 t h14
  exact c7454 h _x1 h26 h20 h21 h19 h0 h8 _x19 h16 h27 h28
theorem c8247 (_x40 : ¬ p true 4 5) (_x24 : p true 0 3) (_x42 : ¬ p true 5 6) (_x32 : ¬ p true 1 6) (_x34 : ¬ p true 2 4) (_x23 : p true 0 2) (_x39 : ¬ p true 3 6) (_x36 : ¬ p true 2 6) (_x35 : p true 2 5) (_x25 : ¬ p true 0 4) (_x31 : p true 1 5) : False := by
  have h0 : p true 3 4 := Classical.byContradiction (fun t => c1842 h _x25 _x34 t _x40 _x32 _x36 _x39 _x42)
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c1852 h _x25 t _x34 _x40 _x32 _x36 _x39 _x42)
  exact c101 h _x24 _x23 _x35 _x31 h1 h0
theorem c8248 (_x42 : ¬ p true 5 6) (_x32 : ¬ p true 1 6) (_x17 : p false 3 5) (_x34 : ¬ p true 2 4) (_x23 : p true 0 2) (_x39 : ¬ p true 3 6) (_x36 : ¬ p true 2 6) (_x28 : p true 1 2) (_x35 : p true 2 5) (_x25 : ¬ p true 0 4) (_x31 : p true 1 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h3 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h4 : ¬ p false 0 3 := fun t => c696 h h2 t _x17 h3 h1 h0
  have h5 : p true 0 3 := Classical.byContradiction (fun t => c3 h h4 t)
  have h6 : p true 4 5 := Classical.byContradiction (fun t => c8247 h t h5 _x42 _x32 _x34 _x23 _x39 _x36 _x35 _x25 _x31)
  have h7 : ¬ p true 3 4 := fun t => c71 h _x26 _x23 _x28 _x29 t h6
  have h8 : ¬ p true 1 4 := fun t => c105 h h5 _x23 _x35 h6 t _x29
  exact c1857 h _x25 h8 _x34 h7 _x32 _x36 _x39 _x42
theorem c8249 (_x32 : ¬ p true 1 6) (_x17 : p false 3 5) (_x34 : ¬ p true 2 4) (_x23 : p true 0 2) (_x22 : p true 0 1) (_x39 : ¬ p true 3 6) (_x36 : ¬ p true 2 6) (_x35 : p true 2 5) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c8213 h t _x35 _x31 _x41 _x26 _x29)
  have h1 : ¬ p true 0 4 := fun t => c8161 h t _x31 _x29 _x26 _x41
  have h2 : p true 5 6 := Classical.byContradiction (fun t => c8248 h t _x32 _x17 _x34 _x23 _x39 _x36 h0 _x35 h1 _x31 _x26 _x29)
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c8179 h h2 t _x32 _x36 _x23 _x22 _x39 _x35 _x31 _x41 _x26 _x29)
  have h4 : ¬ p true 1 4 := fun t => c433 h _x26 _x23 h0 t _x41 h2
  have h5 : ¬ p true 4 5 := fun t => c387 h h3 _x22 h0 _x35 t _x41
  have h6 : ¬ p true 0 3 := fun t => c347 h h3 t _x29 h0 _x35 h2
  have h7 : ¬ p true 2 3 := fun t => c323 h h3 _x23 t _x29 _x31 h2
  have h8 : p true 3 5 := Classical.byContradiction (fun t => c1646 h h6 h7 t _x39 h1 h4 _x34 h5)
  exact c311 h h3 _x23 h0 _x29 h8 h2
theorem c8250 (_x42 : p true 5 6) (_x32 : p true 1 6) (_x34 : ¬ p true 2 4) (_x23 : p true 0 2) (_x39 : ¬ p true 3 6) (_x7 : ¬ p false 1 2) (_x28 : p true 1 2) (_x35 : p true 2 5) (_x25 : ¬ p true 0 4) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 4 5 := fun t => c439 h _x26 _x23 _x28 _x32 _x41 t
  have h1 : ¬ p true 0 3 := fun t => c337 h t _x23 _x35 _x42 _x32 _x29
  have h2 : ¬ p true 1 4 := fun t => c433 h _x26 _x23 _x28 t _x41 _x42
  have h3 : ¬ p true 2 3 := fun t => c325 h _x26 _x23 t _x29 _x32 _x42
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c1646 h h1 h3 t _x39 _x25 h2 _x34 h0)
  have h5 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h3)
  exact c5354 h _x41 _x7 h5 _x29 _x23 h4
theorem c8251 (_x17 : p false 3 5) (_x1 : ¬ p false 0 1) (_x18 : p false 3 6) (_x19 : p false 4 5) (_x35 : p true 2 5) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 2 4 := fun t => c8246 h t _x1 _x18 _x19 _x35 _x31 _x41 _x26 _x29
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h0)
  have h2 : ¬ p false 0 2 := fun t => c8244 h t _x1 _x18 _x19 _x35 _x31 _x41 _x26 _x29
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c2 h h2 t)
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h5 : ¬ p true 3 6 := fun t => c8239 h t _x18 _x19 _x35 _x31 _x41 _x26 _x29
  have h6 : ¬ p true 2 6 := fun t => c8236 h t _x18 _x19 _x35 _x31 _x41 _x26 _x29
  have h7 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h6)
  have h8 : ¬ p false 1 2 := fun t => c8223 h t _x19 _x35 _x31 _x41 _x26 _x29
  have h9 : p true 1 2 := Classical.byContradiction (fun t => c8213 h t _x35 _x31 _x41 _x26 _x29)
  have h10 : ¬ p true 0 4 := fun t => c8161 h t _x31 _x29 _x26 _x41
  have h11 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h10)
  have h12 : p true 1 6 := Classical.byContradiction (fun t => c8249 h t _x17 h0 h3 h4 h5 h6 _x35 _x31 _x41 _x26 _x29)
  have h13 : ¬ p true 4 5 := fun t => c439 h _x26 h3 h9 h12 _x41 t
  have h14 : ¬ p true 5 6 := fun t => c8250 h t h12 h0 h3 h5 h8 h9 _x35 h10 _x41 _x26 _x29
  have h15 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h14)
  have h16 : p true 0 6 := Classical.byContradiction (fun t => c8176 h t h14 h13 h0 h12 h6 h4 h5 _x35 h10 _x31 _x41 _x26)
  have h17 : ¬ p false 0 3 := fun t => c696 h h11 t _x17 h15 h7 h1
  have h18 : ¬ p true 1 4 := fun t => c495 h h16 _x26 _x35 h9 t _x41
  have h19 : ¬ p true 2 3 := fun t => c377 h h16 _x26 _x35 t _x29 h12
  have h20 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h18)
  have h21 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h19)
  have h22 : ¬ p false 1 3 := fun t => c816 h h20 t _x17 h15 h7 h1
  have h23 : ¬ p false 1 5 := fun t => c832 h t h20 h1 h7 _x18 _x17
  have h24 : ¬ p false 1 6 := fun t => c844 h t h20 _x19 _x17 h21 h7
  have h25 : ¬ p false 0 6 := fun t => c724 h t h11 _x19 _x17 h21 h7
  exact c8137 h h17 h25 h1 h2 h22 h23 h8 _x17 h24 h7 _x18
theorem c8252 (_x32 : p true 1 6) (_x38 : p true 3 5) (_x34 : ¬ p true 2 4) (_x23 : p true 0 2) (_x22 : p true 0 1) (_x39 : ¬ p true 3 6) (_x36 : ¬ p true 2 6) (_x7 : ¬ p false 1 2) (_x35 : p true 2 5) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c8213 h t _x35 _x31 _x41 _x26 _x29)
  have h1 : ¬ p true 0 4 := fun t => c8161 h t _x31 _x29 _x26 _x41
  have h2 : ¬ p true 4 5 := fun t => c439 h _x26 _x23 h0 _x32 _x41 t
  have h3 : ¬ p true 5 6 := fun t => c8250 h t _x32 _x34 _x23 _x39 _x7 h0 _x35 h1 _x41 _x26 _x29
  have h4 : ¬ p true 0 6 := fun t => c335 h t _x23 _x35 _x38 _x29 _x32
  exact c8176 h h4 h3 h2 _x34 _x32 _x36 _x22 _x39 _x35 h1 _x31 _x41 _x26
theorem c8253 (_x40 : ¬ p true 4 5) (_x42 : ¬ p true 5 6) (_x32 : ¬ p true 1 6) (_x33 : p true 2 3) (_x38 : p true 3 5) (_x34 : ¬ p true 2 4) (_x23 : p true 0 2) (_x22 : p true 0 1) (_x39 : ¬ p true 3 6) (_x36 : ¬ p true 2 6) (_x35 : p true 2 5) (_x25 : ¬ p true 0 4) (_x31 : p true 1 5) : False := by
  have h0 : p true 3 4 := Classical.byContradiction (fun t => c7692 h _x42 t _x35 _x33 _x31 _x22 _x32 _x36 _x40 _x25 _x34)
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c1852 h _x25 t _x34 _x40 _x32 _x36 _x39 _x42)
  exact c53 h _x23 _x22 h1 h0 _x38 _x35
theorem c8254 (_x42 : ¬ p true 5 6) (_x32 : ¬ p true 1 6) (_x33 : p true 2 3) (_x38 : p true 3 5) (_x34 : ¬ p true 2 4) (_x23 : p true 0 2) (_x22 : p true 0 1) (_x39 : ¬ p true 3 6) (_x36 : ¬ p true 2 6) (_x28 : p true 1 2) (_x35 : p true 2 5) (_x25 : ¬ p true 0 4) (_x31 : p true 1 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c8253 h t _x42 _x32 _x33 _x38 _x34 _x23 _x22 _x39 _x36 _x35 _x25 _x31)
  have h1 : ¬ p true 3 4 := fun t => c71 h _x26 _x23 _x28 _x29 t h0
  have h2 : ¬ p true 1 4 := fun t => c7804 h _x23 h0 _x26 _x29 t _x38
  exact c1857 h _x25 h2 _x34 h1 _x32 _x36 _x39 _x42
theorem c8255 (_x1 : ¬ p false 0 1) (_x18 : p false 3 6) (_x19 : p false 4 5) (_x35 : p true 2 5) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 3 6 := fun t => c8239 h t _x18 _x19 _x35 _x31 _x41 _x26 _x29
  have h1 : ¬ p true 2 6 := fun t => c8236 h t _x18 _x19 _x35 _x31 _x41 _x26 _x29
  have h2 : ¬ p false 1 2 := fun t => c8223 h t _x19 _x35 _x31 _x41 _x26 _x29
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c8213 h t _x35 _x31 _x41 _x26 _x29)
  have h4 : ¬ p true 0 4 := fun t => c8161 h t _x31 _x29 _x26 _x41
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h6 : ¬ p false 0 2 := fun t => c8244 h t _x1 _x18 _x19 _x35 _x31 _x41 _x26 _x29
  have h7 : p true 0 2 := Classical.byContradiction (fun t => c2 h h6 t)
  have h8 : ¬ p true 2 4 := fun t => c8246 h t _x1 _x18 _x19 _x35 _x31 _x41 _x26 _x29
  have h9 : ¬ p false 3 5 := fun t => c8251 h t _x1 _x18 _x19 _x35 _x31 _x41 _x26 _x29
  have h10 : p true 3 5 := Classical.byContradiction (fun t => c17 h h9 t)
  have h11 : ¬ p false 2 3 := fun t => c5354 h _x41 h2 t _x29 h7 h10
  have h12 : p true 2 3 := Classical.byContradiction (fun t => c12 h h11 t)
  have h13 : ¬ p true 1 6 := fun t => c8252 h t h10 h8 h7 h5 h0 h1 h2 _x35 _x31 _x41 _x26 _x29
  have h14 : p true 5 6 := Classical.byContradiction (fun t => c8254 h t h13 h12 h10 h8 h7 h5 h0 h1 h3 _x35 h4 _x31 _x26 _x29)
  have h15 : p true 0 6 := Classical.byContradiction (fun t => c8179 h h14 t h13 h1 h7 h5 h0 _x35 _x31 _x41 _x26 _x29)
  exact c311 h h15 h7 h3 _x29 h10 h14
theorem c8256 (_x23 : p true 0 2) (_x30 : ¬ p true 1 4) (_x24 : p true 0 3) (_x38 : p true 3 5) (_x32 : ¬ p true 1 6) (_x34 : ¬ p true 2 4) (_x39 : ¬ p true 3 6) (_x36 : ¬ p true 2 6) (_x28 : p true 1 2) (_x25 : ¬ p true 0 4) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c5299 h _x32 _x34 t _x31 _x24 _x25 _x36 _x30 _x28 _x29 _x23 _x38)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c5355 h _x30 _x25 _x39 _x32 _x24 _x36 _x34 _x31 t _x28 _x29 _x23)
  exact c435 h h1 _x23 _x28 _x31 h0 _x41
theorem c8257 (_x32 : ¬ p true 1 6) (_x34 : ¬ p true 2 4) (_x1 : p false 0 1) (_x39 : ¬ p true 3 6) (_x36 : ¬ p true 2 6) (_x18 : p false 3 6) (_x19 : p false 4 5) (_x28 : p true 1 2) (_x35 : p true 2 5) (_x25 : ¬ p true 0 4) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h3 : ¬ p false 1 3 := fun t => c162 h h1 _x1 t _x18 h0 h2
  have h4 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h5 : ¬ p false 3 5 := fun t => c540 h h1 _x1 h4 _x18 t _x19
  have h6 : ¬ p false 2 3 := fun t => c182 h h1 _x1 h4 _x18 t h2
  have h7 : ¬ p false 2 5 := fun t => c420 h h1 _x1 h4 h0 t _x19
  have h8 : ¬ p false 0 5 := fun t => c418 h t _x1 h4 h0 h2 _x19
  have h9 : p true 3 5 := Classical.byContradiction (fun t => c17 h h5 t)
  have h10 : p false 0 6 := Classical.byContradiction (fun t => c6727 h h5 t _x29)
  have h11 : p false 1 4 := Classical.byContradiction (fun t => c7870 h _x39 _x28 _x29 t h5)
  have h12 : ¬ p false 1 5 := fun t => c410 h h10 _x1 t _x19 h2 h0
  have h13 : ¬ p false 0 3 := fun t => c168 h t _x1 h11 h2 h0 _x18
  have h14 : p true 0 3 := Classical.byContradiction (fun t => c3 h h13 t)
  have h15 : ¬ p true 1 4 := fun t => c7793 h h4 h6 _x35 h8 h13 _x34 _x28 h2 _x29 t h5
  have h16 : ¬ p true 0 2 := fun t => c8256 h t h15 h14 h9 _x32 _x34 _x39 _x36 _x28 _x25 _x31 _x41 _x29
  have h17 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h16)
  have h18 : ¬ p false 3 4 := fun t => c184 h h17 _x1 h4 _x18 t h2
  have h19 : ¬ p false 5 6 := fun t => c428 h h17 _x1 h4 t _x19 h2
  exact c1685 h h13 h3 h6 h18 h8 h12 h7 h19
theorem c8258 (_x2 : p false 0 2) (_x34 : ¬ p true 2 4) (_x18 : p false 3 6) (_x19 : p false 4 5) (_x35 : p true 2 5) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 4 := fun t => c8161 h t _x31 _x29 _x26 _x41
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c8213 h t _x35 _x31 _x41 _x26 _x29)
  have h2 : ¬ p true 2 6 := fun t => c8236 h t _x18 _x19 _x35 _x31 _x41 _x26 _x29
  have h3 : ¬ p true 3 6 := fun t => c8239 h t _x18 _x19 _x35 _x31 _x41 _x26 _x29
  have h4 : p false 0 1 := Classical.byContradiction (fun t => c8255 h t _x18 _x19 _x35 _x31 _x41 _x26 _x29)
  have h5 : p true 1 6 := Classical.byContradiction (fun t => c8257 h t _x34 h4 h3 h2 _x18 _x19 h1 _x35 h0 _x31 _x41 _x29)
  have h6 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h7 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h2)
  have h8 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h0)
  have h9 : ¬ p false 0 3 := fun t => c4881 h h8 t h4 _x2
  have h10 : ¬ p false 3 5 := fun t => c660 h h8 _x2 h7 _x18 t _x19
  have h11 : p true 0 3 := Classical.byContradiction (fun t => c3 h h9 t)
  have h12 : p true 3 5 := Classical.byContradiction (fun t => c17 h h10 t)
  have h13 : p false 0 6 := Classical.byContradiction (fun t => c6727 h h10 t _x29)
  have h14 : p false 1 4 := Classical.byContradiction (fun t => c7870 h h3 h1 _x29 t h10)
  have h15 : ¬ p true 2 3 := fun t => c8242 h h5 h11 t _x34 h12 h3 h2 _x35 _x31 _x41 _x26 _x29
  have h16 : ¬ p false 2 3 := fun t => c166 h h13 h4 h14 h6 t _x18
  exact c12 h h16 h15
theorem c8259 (_x38 : p true 3 5) (_x42 : ¬ p true 5 6) (_x40 : ¬ p true 4 5) (_x23 : p true 0 2) (_x32 : p true 1 6) (_x34 : ¬ p true 2 4) (_x39 : ¬ p true 3 6) (_x36 : ¬ p true 2 6) (_x28 : p true 1 2) (_x35 : p true 2 5) (_x25 : ¬ p true 0 4) (_x41 : p true 4 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 6 := fun t => c335 h t _x23 _x35 _x38 _x29 _x32
  have h1 : ¬ p true 3 4 := fun t => c767 h _x32 _x28 _x35 _x38 t _x41
  exact c1843 h _x25 _x34 h1 _x40 h0 _x36 _x39 _x42
theorem c8260 (_x34 : ¬ p true 2 4) (_x18 : p false 3 6) (_x19 : p false 4 5) (_x35 : p true 2 5) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c8255 h t _x18 _x19 _x35 _x31 _x41 _x26 _x29)
  have h1 : ¬ p true 3 6 := fun t => c8239 h t _x18 _x19 _x35 _x31 _x41 _x26 _x29
  have h2 : ¬ p true 2 6 := fun t => c8236 h t _x18 _x19 _x35 _x31 _x41 _x26 _x29
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h2)
  have h4 : ¬ p false 1 2 := fun t => c8223 h t _x19 _x35 _x31 _x41 _x26 _x29
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c8213 h t _x35 _x31 _x41 _x26 _x29)
  have h6 : ¬ p true 0 4 := fun t => c8161 h t _x31 _x29 _x26 _x41
  have h7 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h6)
  have h8 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h9 : ¬ p false 1 3 := fun t => c162 h h7 h0 t _x18 h3 h8
  have h10 : p true 1 6 := Classical.byContradiction (fun t => c8257 h t _x34 h0 h1 h2 _x18 _x19 h5 _x35 h6 _x31 _x41 _x29)
  have h11 : ¬ p false 0 2 := fun t => c8258 h t _x34 _x18 _x19 _x35 _x31 _x41 _x26 _x29
  have h12 : p true 0 2 := Classical.byContradiction (fun t => c2 h h11 t)
  have h13 : ¬ p true 4 5 := fun t => c439 h _x26 h12 h5 h10 _x41 t
  have h14 : ¬ p true 5 6 := fun t => c8250 h t h10 _x34 h12 h1 h4 h5 _x35 h6 _x41 _x26 _x29
  have h15 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h14)
  have h16 : ¬ p false 1 5 := fun t => c414 h h7 h0 t h15 h3 h8
  have h17 : ¬ p true 3 5 := fun t => c8259 h t h14 h13 h12 h10 _x34 h1 h2 h5 _x35 h6 _x41 _x29
  have h18 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h17)
  have h19 : ¬ p false 1 6 := fun t => c540 h h7 h0 t _x18 h18 _x19
  have h20 : ¬ p false 0 3 := fun t => c696 h h7 t h18 h15 h3 h8
  have h21 : p false 0 6 := Classical.byContradiction (fun t => c8137 h h20 t h8 h11 h9 h16 h4 h18 h19 h3 _x18)
  have h22 : p true 0 3 := Classical.byContradiction (fun t => c3 h h20 t)
  have h23 : ¬ p false 2 3 := fun t => c724 h h21 h7 _x19 h18 t h3
  have h24 : ¬ p true 3 4 := fun t => c569 h _x26 h22 t _x41 h10 _x31
  have h25 : p true 2 3 := Classical.byContradiction (fun t => c12 h h23 t)
  have h26 : p true 0 6 := Classical.byContradiction (fun t => c1843 h h6 _x34 h24 h13 t h2 h1 h14)
  exact c377 h h26 _x26 _x35 h25 _x29 h10
theorem c8261 (_x32 : p true 1 6) (_x18 : p false 3 6) (_x19 : p false 4 5) (_x35 : p true 2 5) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 4 := Classical.byContradiction (fun t => c8260 h t _x18 _x19 _x35 _x31 _x41 _x26 _x29)
  have h1 : ¬ p true 2 6 := fun t => c8236 h t _x18 _x19 _x35 _x31 _x41 _x26 _x29
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h1)
  have h3 : ¬ p true 0 4 := fun t => c8161 h t _x31 _x29 _x26 _x41
  have h4 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h3)
  have h5 : ¬ p true 0 2 := fun t => c449 h _x26 t h0 _x41 _x32 _x31
  have h6 : ¬ p true 3 5 := fun t => c811 h _x32 _x29 t _x35 h0 _x41
  have h7 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h5)
  have h8 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h6)
  exact c660 h h4 h7 h2 _x18 h8 _x19
theorem c8262 (_x18 : p false 3 6) (_x19 : p false 4 5) (_x35 : p true 2 5) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c8213 h t _x35 _x31 _x41 _x26 _x29)
  have h1 : ¬ p true 0 4 := fun t => c8161 h t _x31 _x29 _x26 _x41
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h1)
  have h3 : ¬ p true 2 6 := fun t => c8236 h t _x18 _x19 _x35 _x31 _x41 _x26 _x29
  have h4 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h3)
  have h5 : ¬ p true 3 6 := fun t => c8239 h t _x18 _x19 _x35 _x31 _x41 _x26 _x29
  have h6 : p false 0 1 := Classical.byContradiction (fun t => c8255 h t _x18 _x19 _x35 _x31 _x41 _x26 _x29)
  have h7 : p true 2 4 := Classical.byContradiction (fun t => c8260 h t _x18 _x19 _x35 _x31 _x41 _x26 _x29)
  have h8 : ¬ p true 0 6 := fun t => c491 h t _x26 _x31 h0 h7 _x41
  have h9 : ¬ p true 1 6 := fun t => c8261 h t _x18 _x19 _x35 _x31 _x41 _x26 _x29
  have h10 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h9)
  have h11 : ¬ p false 3 5 := fun t => c540 h h2 h6 h10 _x18 t _x19
  have h12 : p true 3 5 := Classical.byContradiction (fun t => c17 h h11 t)
  have h13 : p false 1 4 := Classical.byContradiction (fun t => c7870 h h5 h0 _x29 t h11)
  have h14 : ¬ p true 5 6 := fun t => c765 h _x29 h0 h7 _x41 t h12
  have h15 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h14)
  have h16 : ¬ p false 0 2 := fun t => c400 h t h6 h13 _x19 h15 h4
  have h17 : ¬ p false 0 3 := fun t => c520 h t h6 h13 _x19 h15 _x18
  have h18 : p true 0 2 := Classical.byContradiction (fun t => c2 h h16 t)
  have h19 : p true 0 3 := Classical.byContradiction (fun t => c3 h h17 t)
  have h20 : ¬ p true 3 4 := fun t => c95 h _x26 h18 h7 t _x29 _x31
  have h21 : p true 1 4 := Classical.byContradiction (fun t => c5202 h h5 h1 h9 h19 h3 _x31 h8 h20 t _x29 h18)
  exact c91 h _x26 h18 h7 h21 _x29 h12
theorem c8263 (_x23 : p true 0 2) (_x32 : ¬ p true 1 6) (_x19 : p false 4 5) (_x35 : p true 2 5) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c8213 h t _x35 _x31 _x41 _x26 _x29)
  have h1 : ¬ p false 3 6 := fun t => c8262 h t _x19 _x35 _x31 _x41 _x26 _x29
  have h2 : p true 3 6 := Classical.byContradiction (fun t => c18 h h1 t)
  have h3 : ¬ p true 0 6 := fun t => c375 h t _x26 _x35 h0 _x29 h2
  have h4 : ¬ p true 2 4 := fun t => c823 h _x31 _x29 h2 _x41 t _x35
  have h5 : ¬ p true 4 5 := fun t => c773 h _x29 h0 _x35 t _x41 h2
  have h6 : ¬ p true 0 4 := fun t => c8161 h t _x31 _x29 _x26 _x41
  have h7 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h6)
  have h8 : ¬ p true 2 6 := fun t => c343 h _x26 _x23 t h2 _x29 _x31
  have h9 : ¬ p true 5 6 := fun t => c313 h _x26 _x23 h0 _x29 h2 t
  have h10 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h8)
  have h11 : p true 1 4 := Classical.byContradiction (fun t => c1855 h h6 t h4 h5 h3 _x32 h8 h9)
  have h12 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h9)
  exact c8194 h h11 h12 _x19 h10 h2 _x35 h7 _x31 _x41 _x26
theorem c8264 (_x42 : ¬ p true 5 6) (_x36 : ¬ p true 2 6) (_x15 : p false 2 6) (_x32 : ¬ p true 1 6) (_x27 : ¬ p true 0 6) (_x34 : ¬ p true 2 4) (_x40 : ¬ p true 4 5) (_x39 : p true 3 6) (_x19 : p false 4 5) (_x35 : p true 2 5) (_x25 : ¬ p true 0 4) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) : False := by
  have h0 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c1855 h _x25 t _x34 _x40 _x27 _x32 _x36 _x42)
  exact c8194 h h2 h1 _x19 _x15 _x39 _x35 h0 _x31 _x41 _x26
theorem c8265 (_x21 : p false 5 6) (_x37 : ¬ p true 3 4) (_x15 : p false 2 6) (_x2 : p false 0 2) (_x11 : p false 1 6) (_x6 : p false 0 6) (_x34 : ¬ p true 2 4) (_x40 : ¬ p true 4 5) (_x19 : p false 4 5) (_x28 : p true 1 2) (_x35 : p true 2 5) (_x25 : ¬ p true 0 4) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h3 : ¬ p false 3 5 := fun t => c666 h h2 _x2 _x15 _x21 t h0
  have h4 : ¬ p false 0 3 := fun t => c668 h t _x2 _x15 _x21 _x19 h0
  have h5 : ¬ p false 0 1 := fun t => c428 h _x2 t _x11 _x21 _x19 h1
  have h6 : ¬ p false 2 3 := fun t => c622 h _x6 _x2 t h0 _x19 _x21
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c17 h h3 t)
  have h8 : p true 0 3 := Classical.byContradiction (fun t => c3 h h4 t)
  have h9 : p true 0 1 := Classical.byContradiction (fun t => c1 h h5 t)
  have h10 : p true 2 3 := Classical.byContradiction (fun t => c12 h h6 t)
  exact c7790 h h9 _x40 h7 h10 _x37 _x25 _x35 _x26 h8 _x34 _x28 _x29
theorem c8266 (_x9 : p false 1 4) (_x21 : ¬ p false 5 6) (_x8 : ¬ p false 1 3) (_x16 : p false 3 4) (_x15 : p false 2 6) (_x10 : ¬ p false 1 5) (_x2 : p false 0 2) (_x11 : p false 1 6) (_x6 : p false 0 6) (_x18 : ¬ p false 3 6) (_x19 : p false 4 5) : False := by
  have h0 : ¬ p false 0 3 := fun t => c220 h t _x2 _x15 _x11 _x9 _x16
  have h1 : ¬ p false 2 5 := fun t => c454 h _x6 _x2 t _x19 _x9 _x11
  have h2 : ¬ p false 0 5 := fun t => c458 h t _x2 _x15 _x11 _x9 _x19
  have h3 : ¬ p false 2 3 := fun t => c206 h _x6 _x2 t _x16 _x9 _x11
  exact c1680 h h0 _x8 h3 _x18 h2 _x10 h1 _x21
theorem c8267 (_x9 : ¬ p false 1 4) (_x15 : p false 2 6) (_x6 : p false 0 6) (_x13 : p false 2 4) (_x39 : p true 3 6) (_x19 : p false 4 5) (_x28 : p true 1 2) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c7932 h _x28 _x29 _x9 t)
  have h2 : ¬ p true 0 3 := fun t => c583 h _x26 t _x39 _x41 h0 _x31
  have h3 : ¬ p false 0 3 := fun t => c694 h _x6 t h1 _x19 _x13 _x15
  exact c3 h h3 h2
theorem c8268 (_x21 : ¬ p false 5 6) (_x9 : p false 1 4) (_x15 : p false 2 6) (_x2 : p false 0 2) (_x11 : p false 1 6) (_x6 : p false 0 6) (_x13 : p false 2 4) (_x18 : ¬ p false 3 6) (_x19 : p false 4 5) (_x28 : p true 1 2) (_x35 : p true 2 5) (_x41 : p true 4 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 1 5 := fun t => c446 h _x6 _x2 _x13 _x19 t _x11
  have h1 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h2 : ¬ p true 3 4 := fun t => c777 h _x29 _x28 _x35 h1 _x41 t
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h2)
  have h4 : ¬ p false 1 3 := fun t => c214 h _x6 _x2 _x13 h3 t _x11
  exact c8266 h _x9 _x21 h4 h3 _x15 h0 _x2 _x11 _x6 _x18 _x19
theorem c8269 (_x15 : p false 2 6) (_x32 : ¬ p true 1 6) (_x19 : p false 4 5) (_x35 : p true 2 5) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 2 := fun t => c8263 h t _x32 _x19 _x35 _x31 _x41 _x26 _x29
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h0)
  have h2 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c8213 h t _x35 _x31 _x41 _x26 _x29)
  have h4 : ¬ p false 3 6 := fun t => c8262 h t _x19 _x35 _x31 _x41 _x26 _x29
  have h5 : p true 3 6 := Classical.byContradiction (fun t => c18 h h4 t)
  have h6 : ¬ p true 0 6 := fun t => c375 h t _x26 _x35 h3 _x29 h5
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h6)
  have h8 : ¬ p true 2 4 := fun t => c823 h _x31 _x29 h5 _x41 t _x35
  have h9 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h8)
  have h10 : ¬ p true 4 5 := fun t => c773 h _x29 h3 _x35 t _x41 h5
  have h11 : ¬ p true 0 4 := fun t => c8161 h t _x31 _x29 _x26 _x41
  have h12 : p false 1 4 := Classical.byContradiction (fun t => c8267 h t _x15 h7 h9 h5 _x19 h3 _x31 _x41 _x26 _x29)
  have h13 : p false 5 6 := Classical.byContradiction (fun t => c8268 h t h12 _x15 h1 h2 h7 h9 h4 _x19 h3 _x35 _x41 _x29)
  have h14 : p true 3 4 := Classical.byContradiction (fun t => c8265 h h13 t _x15 h1 h2 h7 h8 h10 _x19 h3 _x35 h11 _x26 _x29)
  have h15 : ¬ p true 2 6 := fun t => c809 h _x31 _x29 h14 _x41 t _x35
  have h16 : ¬ p true 5 6 := fun t => c777 h _x29 h3 _x35 t _x41 h14
  exact c8264 h h16 h15 _x15 _x32 h6 h8 h10 h5 _x19 _x35 h11 _x31 _x41 _x26
theorem c8270 (_x32 : ¬ p true 1 6) (_x19 : p false 4 5) (_x35 : p true 2 5) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 3 6 := fun t => c8262 h t _x19 _x35 _x31 _x41 _x26 _x29
  have h1 : p true 3 6 := Classical.byContradiction (fun t => c18 h h0 t)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c8213 h t _x35 _x31 _x41 _x26 _x29)
  have h3 : ¬ p true 0 4 := fun t => c8161 h t _x31 _x29 _x26 _x41
  have h4 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h3)
  have h5 : ¬ p true 0 2 := fun t => c8263 h t _x32 _x19 _x35 _x31 _x41 _x26 _x29
  have h6 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h5)
  have h7 : ¬ p false 2 6 := fun t => c8269 h t _x32 _x19 _x35 _x31 _x41 _x26 _x29
  have h8 : p true 2 6 := Classical.byContradiction (fun t => c15 h h7 t)
  have h9 : ¬ p true 0 3 := fun t => c369 h _x26 t h1 h8 h2 _x31
  have h10 : ¬ p true 0 1 := fun t => c283 h _x26 t _x29 h1 h8 _x35
  have h11 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h9)
  have h12 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h10)
  exact c4875 h h7 h4 h11 h6 h12
theorem c8271 (_x36 : p true 2 6) (_x3 : p false 0 3) (_x39 : p true 3 6) (_x35 : p true 2 5) (_x4 : p false 0 4) (_x31 : p true 1 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 2 := fun t => c343 h _x26 t _x36 _x39 _x29 _x31
  have h1 : ¬ p true 0 1 := fun t => c283 h _x26 t _x29 _x39 _x36 _x35
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h0)
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h1)
  exact c4881 h _x4 _x3 h3 h2
theorem c8272 (_x19 : p false 4 5) (_x35 : p true 2 5) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c8213 h t _x35 _x31 _x41 _x26 _x29)
  have h1 : ¬ p true 0 4 := fun t => c8161 h t _x31 _x29 _x26 _x41
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h1)
  have h3 : ¬ p false 3 6 := fun t => c8262 h t _x19 _x35 _x31 _x41 _x26 _x29
  have h4 : p true 3 6 := Classical.byContradiction (fun t => c18 h h3 t)
  have h5 : ¬ p true 2 4 := fun t => c823 h _x31 _x29 h4 _x41 t _x35
  have h6 : ¬ p true 0 6 := fun t => c375 h t _x26 _x35 h0 _x29 h4
  have h7 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h5)
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h6)
  have h9 : p true 1 6 := Classical.byContradiction (fun t => c8270 h t _x19 _x35 _x31 _x41 _x26 _x29)
  have h10 : ¬ p true 0 3 := fun t => c367 h _x26 t h4 h9 h0 _x35
  have h11 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h10)
  have h12 : ¬ p true 2 6 := fun t => c8271 h t h11 h4 _x35 h2 _x31 _x26 _x29
  have h13 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h12)
  have h14 : p false 1 4 := Classical.byContradiction (fun t => c8267 h t h13 h8 h7 h4 _x19 h0 _x31 _x41 _x26 _x29)
  have h15 : ¬ p false 3 5 := fun t => c694 h h8 h11 t _x19 h7 h13
  have h16 : p true 3 5 := Classical.byContradiction (fun t => c17 h h15 t)
  have h17 : ¬ p true 1 4 := fun t => c769 h t h0 _x35 h16 h4 _x41
  have h18 : ¬ p true 0 2 := fun t => c319 h _x26 t h0 h9 h4 h16
  have h19 : ¬ p true 3 4 := fun t => c767 h h9 h0 _x35 h16 t _x41
  have h20 : p true 0 1 := Classical.byContradiction (fun t => c4856 h h0 h10 h18 h17 t h4 _x41 _x35 h5 _x29 h19 _x26)
  have h21 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h18)
  have h22 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h19)
  have h23 : ¬ p true 2 3 := fun t => c303 h _x26 h20 h9 h4 t _x35
  have h24 : p false 0 5 := Classical.byContradiction (fun t => c7101 h h0 h7 h15 t h9 h16 h4 h21 h14 _x41 _x19 h8 h11)
  have h25 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h23)
  exact c740 h h8 h24 _x19 h22 h25 h13
theorem c8273 (_x5 : p false 0 5) (_x17 : ¬ p false 3 5) (_x16 : p false 3 4) (_x7 : ¬ p false 1 2) (_x8 : ¬ p false 1 3) (_x11 : ¬ p false 1 6) (_x12 : p false 2 3) (_x13 : p false 2 4) (_x6 : p false 0 6) (_x1 : ¬ p false 0 1) (_x15 : p false 2 6) (_x18 : p false 3 6) (_x19 : ¬ p false 4 5) (_x4 : p false 0 4) : False := by
  have h0 : ¬ p false 5 6 := fun t => c716 h _x5 _x4 _x16 _x12 _x15 t
  have h1 : ¬ p false 2 5 := fun t => c732 h _x6 _x5 t _x13 _x16 _x18
  exact c1327 h _x1 _x7 _x8 _x11 h1 _x17 _x19 h0
theorem c8274 (_x17 : ¬ p false 3 5) (_x16 : p false 3 4) (_x7 : ¬ p false 1 2) (_x8 : ¬ p false 1 3) (_x11 : ¬ p false 1 6) (_x12 : p false 2 3) (_x13 : p false 2 4) (_x6 : p false 0 6) (_x1 : ¬ p false 0 1) (_x2 : p false 0 2) (_x15 : p false 2 6) (_x18 : p false 3 6) (_x19 : ¬ p false 4 5) (_x4 : p false 0 4) : False := by
  have h0 : ¬ p false 0 5 := fun t => c8273 h t _x17 _x16 _x7 _x8 _x11 _x12 _x13 _x6 _x1 _x15 _x18 _x19 _x4
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c6479 h _x7 _x11 h0 t _x1 _x4 _x15 _x18 _x19 _x2 _x17)
  have h2 : p false 5 6 := Classical.byContradiction (fun t => c1328 h _x1 _x7 _x8 _x11 h0 _x17 _x19 t)
  exact c714 h _x6 _x4 _x16 _x12 h1 h2
theorem c8275 (_x16 : p false 3 4) (_x7 : ¬ p false 1 2) (_x4 : p false 0 4) (_x8 : ¬ p false 1 3) (_x11 : ¬ p false 1 6) (_x12 : p false 2 3) (_x13 : p false 2 4) (_x6 : p false 0 6) (_x1 : ¬ p false 0 1) (_x2 : p false 0 2) (_x15 : p false 2 6) (_x18 : p false 3 6) (_x19 : ¬ p false 4 5) : False := by
  have h0 : p false 3 5 := Classical.byContradiction (fun t => c8274 h t _x16 _x7 _x8 _x11 _x12 _x13 _x6 _x1 _x2 _x15 _x18 _x19 _x4)
  have h1 : ¬ p false 5 6 := fun t => c634 h _x6 _x2 _x13 _x16 h0 t
  have h2 : ¬ p false 0 5 := fun t => c712 h t _x4 _x13 _x15 _x18 h0
  have h3 : ¬ p false 2 5 := fun t => c710 h _x6 _x4 _x13 t h0 _x18
  exact c1329 h _x1 _x7 _x8 _x11 h2 h3 _x19 h1
theorem c8276 (_x37 : p true 3 4) (_x32 : p true 1 6) (_x22 : p true 0 1) (_x3 : p false 0 3) (_x15 : p false 2 6) (_x28 : p true 1 2) (_x35 : p true 2 5) (_x4 : p false 0 4) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 2 4 := fun t => c423 h _x26 _x22 _x32 _x41 t _x35
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h0)
  have h2 : ¬ p true 5 6 := fun t => c777 h _x29 _x28 _x35 t _x41 _x37
  have h3 : ¬ p true 3 5 := fun t => c543 h _x26 _x22 _x32 _x41 _x37 t
  have h4 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h2)
  have h5 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h3)
  exact c696 h _x4 _x3 h5 h4 _x15 h1
theorem c8277 (_x9 : p false 1 4) (_x14 : ¬ p false 2 5) (_x5 : ¬ p false 0 5) (_x21 : ¬ p false 5 6) (_x12 : p false 2 3) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x15 : p false 2 6) (_x18 : p false 3 6) (_x19 : ¬ p false 4 5) (_x4 : p false 0 4) : False := by
  have h0 : ¬ p false 0 1 := fun t => c4881 h _x4 _x3 t _x2
  have h1 : ¬ p false 1 6 := fun t => c208 h _x4 _x2 _x12 _x18 t _x9
  have h2 : ¬ p false 1 3 := fun t => c222 h _x4 _x2 _x15 _x18 t _x9
  have h3 : ¬ p false 1 2 := fun t => c248 h _x4 _x3 _x18 _x15 t _x9
  exact c1329 h h0 h3 h2 h1 _x5 _x14 _x19 _x21
theorem c8278 (_x11 : ¬ p false 1 6) (_x9 : ¬ p false 1 4) (_x14 : ¬ p false 2 5) (_x5 : ¬ p false 0 5) (_x21 : ¬ p false 5 6) (_x13 : p false 2 4) (_x6 : p false 0 6) (_x1 : ¬ p false 0 1) (_x18 : p false 3 6) (_x19 : ¬ p false 4 5) (_x4 : p false 0 4) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c1324 h _x1 t _x9 _x11 _x5 _x14 _x19 _x21)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c1319 h _x1 t _x9 _x11 _x5 _x14 _x19 _x21)
  exact c254 h _x6 _x4 _x13 h0 h1 _x18
theorem c8279 (_x17 : p false 3 5) (_x16 : p false 3 4) (_x12 : p false 2 3) (_x13 : p false 2 4) (_x6 : p false 0 6) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x15 : p false 2 6) (_x18 : p false 3 6) (_x19 : ¬ p false 4 5) (_x4 : p false 0 4) : False := by
  have h0 : ¬ p false 0 1 := fun t => c4881 h _x4 _x3 t _x2
  have h1 : ¬ p false 5 6 := fun t => c634 h _x6 _x2 _x13 _x16 _x17 t
  have h2 : ¬ p false 0 5 := fun t => c712 h t _x4 _x13 _x15 _x18 _x17
  have h3 : ¬ p false 2 5 := fun t => c710 h _x6 _x4 _x13 t _x17 _x18
  have h4 : ¬ p false 1 4 := fun t => c8277 h t h3 h2 h1 _x12 _x3 _x2 _x15 _x18 _x19 _x4
  have h5 : p false 1 6 := Classical.byContradiction (fun t => c8278 h t h4 h3 h2 h1 _x13 _x6 h0 _x18 _x19 _x4)
  have h6 : ¬ p false 1 2 := fun t => c246 h _x4 _x3 _x18 h5 t _x13
  have h7 : ¬ p false 1 3 := fun t => c232 h _x4 _x3 t h5 _x15 _x13
  exact c1334 h h0 h6 h7 h4 h2 h3 _x19 h1
theorem c8280 (_x32 : p true 1 6) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x15 : p false 2 6) (_x19 : ¬ p false 4 5) (_x28 : p true 1 2) (_x35 : p true 2 5) (_x4 : p false 0 4) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h1 : ¬ p false 0 1 := fun t => c4881 h _x4 _x3 t _x2
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h h1 t)
  have h3 : ¬ p true 0 6 := fun t => c387 h t h2 _x28 _x35 h0 _x41
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h3)
  have h5 : ¬ p true 3 6 := fun t => c773 h _x29 _x28 _x35 h0 _x41 t
  have h6 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h5)
  have h7 : ¬ p true 2 4 := fun t => c423 h _x26 h2 _x32 _x41 t _x35
  have h8 : ¬ p true 2 3 := fun t => c795 h _x32 _x29 t _x35 h0 _x41
  have h9 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h7)
  have h10 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h8)
  have h11 : ¬ p true 3 4 := fun t => c8276 h t _x32 h2 _x3 _x15 _x28 _x35 _x4 _x41 _x26 _x29
  have h12 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h11)
  have h13 : ¬ p false 3 5 := fun t => c8279 h t h12 h10 h9 h4 _x3 _x2 _x15 h6 _x19 _x4
  have h14 : p true 3 5 := Classical.byContradiction (fun t => c17 h h13 t)
  have h15 : p false 1 4 := Classical.byContradiction (fun t => c7870 h h5 _x28 _x29 t h13)
  have h16 : ¬ p false 1 6 := fun t => c5205 h t _x3 _x26 _x15 h4 h15 _x28 h10 _x29 h14
  have h17 : ¬ p false 1 3 := fun t => c222 h _x4 _x2 _x15 h6 t h15
  have h18 : ¬ p false 1 2 := fun t => c248 h _x4 _x3 h6 _x15 t h15
  exact c8275 h h12 h18 _x4 h17 h16 h10 h9 h4 h1 _x2 _x15 h6 _x19
theorem c8281 (_x13 : p false 2 4) (_x11 : p false 1 6) (_x6 : p false 0 6) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x15 : p false 2 6) (_x18 : p false 3 6) (_x19 : ¬ p false 4 5) (_x28 : p true 1 2) (_x4 : p false 0 4) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 0 1 := fun t => c4881 h _x4 _x3 t _x2
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h2 : ¬ p false 1 2 := fun t => c246 h _x4 _x3 _x18 _x11 t _x13
  have h3 : ¬ p false 1 3 := fun t => c232 h _x4 _x3 t _x11 _x15 _x13
  have h4 : ¬ p false 1 4 := fun t => c212 h _x3 _x2 _x13 t _x11 _x18
  have h5 : p false 3 5 := Classical.byContradiction (fun t => c7905 h h1 _x28 _x29 h4 t)
  have h6 : ¬ p false 0 5 := fun t => c712 h t _x4 _x13 _x15 _x18 h5
  have h7 : ¬ p false 5 6 := fun t => c696 h _x4 _x3 h5 t _x15 _x13
  have h8 : ¬ p false 2 5 := fun t => c710 h _x6 _x4 _x13 t h5 _x18
  exact c1334 h h0 h2 h3 h4 h6 h8 _x19 h7
theorem c8282 (_x3 : p false 0 3) (_x2 : p false 0 2) (_x15 : p false 2 6) (_x19 : ¬ p false 4 5) (_x28 : p true 1 2) (_x35 : p true 2 5) (_x4 : p false 0 4) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h1 : ¬ p true 3 6 := fun t => c773 h _x29 _x28 _x35 h0 _x41 t
  have h2 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h1)
  have h3 : ¬ p false 0 1 := fun t => c4881 h _x4 _x3 t _x2
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h h3 t)
  have h5 : ¬ p true 0 6 := fun t => c387 h t h4 _x28 _x35 h0 _x41
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h5)
  have h7 : ¬ p true 1 6 := fun t => c8280 h t _x3 _x2 _x15 _x19 _x28 _x35 _x4 _x41 _x26 _x29
  have h8 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h7)
  have h9 : ¬ p false 2 4 := fun t => c8281 h t h8 h6 _x3 _x2 _x15 h2 _x19 _x28 _x4 _x29
  have h10 : p true 2 4 := Classical.byContradiction (fun t => c13 h h9 t)
  have h11 : ¬ p true 2 3 := fun t => c35 h _x26 h4 _x29 t h10 h0
  have h12 : ¬ p true 3 4 := fun t => c39 h _x26 h4 _x29 t h10 _x35
  have h13 : ¬ p true 5 6 := fun t => c385 h _x26 h4 _x28 h10 _x41 t
  have h14 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h11)
  have h15 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h12)
  have h16 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h13)
  have h17 : ¬ p false 1 4 := fun t => c240 h _x4 _x3 h14 _x15 h8 t
  have h18 : ¬ p false 3 5 := fun t => c666 h _x4 _x2 _x15 h16 t h15
  exact c7809 h h8 _x19 h15 _x2 _x15 h16 _x3 _x29 h17 h18
theorem c8283 (_x9 : p false 1 4) (_x36 : ¬ p true 2 6) (_x27 : ¬ p true 0 6) (_x2 : p false 0 2) (_x15 : p false 2 6) (_x19 : ¬ p false 4 5) (_x28 : p true 1 2) (_x35 : p true 2 5) (_x25 : ¬ p true 0 4) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h3 : ¬ p false 0 3 := fun t => c8282 h t _x2 _x15 _x19 _x28 _x35 h2 _x41 _x26 _x29
  have h4 : p true 0 3 := Classical.byContradiction (fun t => c3 h h3 t)
  have h5 : ¬ p true 1 6 := fun t => c559 h _x26 h4 _x29 t _x41 h1
  have h6 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h5)
  have h7 : ¬ p true 2 4 := fun t => c107 h _x26 h4 _x29 _x28 t h1
  have h8 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h7)
  have h9 : ¬ p true 3 6 := fun t => c773 h _x29 _x28 _x35 h1 _x41 t
  have h10 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h9)
  have h11 : ¬ p false 2 3 := fun t => c208 h h2 _x2 t h10 h6 _x9
  have h12 : ¬ p false 1 3 := fun t => c222 h h2 _x2 _x15 h10 t _x9
  have h13 : p true 2 3 := Classical.byContradiction (fun t => c12 h h11 t)
  have h14 : ¬ p true 1 4 := fun t => c115 h _x26 h4 h13 _x28 t h1
  have h15 : p true 3 4 := Classical.byContradiction (fun t => c1861 h _x25 h14 h7 t _x27 h5 _x36 h9)
  have h16 : ¬ p true 0 1 := fun t => c8241 h h5 h14 _x27 h13 h7 t h9 _x36 _x28 _x25 _x26
  have h17 : ¬ p true 5 6 := fun t => c777 h _x29 _x28 _x35 t _x41 h15
  have h18 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h16)
  have h19 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h17)
  have h20 : ¬ p false 2 5 := fun t => c426 h h2 h18 h6 h19 t h8
  have h21 : ¬ p false 3 4 := fun t => c184 h _x2 h18 h6 h10 t h8
  have h22 : ¬ p false 1 5 := fun t => c442 h h0 _x2 h8 _x9 t h19
  have h23 : ¬ p false 0 5 := fun t => c444 h t _x2 h8 _x9 h6 h19
  exact c1686 h h3 h12 h11 h21 h23 h22 h20 _x19
theorem c8284 (_x9 : ¬ p false 1 4) (_x24 : p true 0 3) (_x2 : p false 0 2) (_x15 : p false 2 6) (_x40 : p true 4 5) (_x28 : p true 1 2) (_x35 : p true 2 5) (_x4 : p false 0 4) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c7905 h _x40 _x28 _x29 _x9 t)
  have h2 : ¬ p true 3 4 := fun t => c123 h _x26 _x24 t h0 _x28 _x35
  have h3 : ¬ p true 5 6 := fun t => c553 h _x26 _x24 _x29 h0 _x41 t
  have h4 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h2)
  have h5 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h3)
  exact c666 h _x4 _x2 _x15 h5 h1 h4
theorem c8285 (_x2 : p false 0 2) (_x15 : p false 2 6) (_x35 : p true 2 5) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c8213 h t _x35 _x31 _x41 _x26 _x29)
  have h1 : ¬ p false 4 5 := fun t => c8272 h t _x35 _x31 _x41 _x26 _x29
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c19 h h1 t)
  have h3 : ¬ p true 3 6 := fun t => c773 h _x29 h0 _x35 h2 _x41 t
  have h4 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h3)
  have h5 : ¬ p true 0 4 := fun t => c8161 h t _x31 _x29 _x26 _x41
  have h6 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h5)
  have h7 : ¬ p false 0 3 := fun t => c8282 h t _x2 _x15 h1 h0 _x35 h6 _x41 _x26 _x29
  have h8 : p true 0 3 := Classical.byContradiction (fun t => c3 h h7 t)
  have h9 : ¬ p true 1 6 := fun t => c559 h _x26 h8 _x29 t _x41 h2
  have h10 : ¬ p true 0 6 := fun t => c555 h t h8 _x29 _x31 h2 _x41
  have h11 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h9)
  have h12 : p false 1 4 := Classical.byContradiction (fun t => c8284 h t h8 _x2 _x15 h2 h0 _x35 h6 _x41 _x26 _x29)
  have h13 : ¬ p false 2 3 := fun t => c208 h h6 _x2 t h4 h11 h12
  have h14 : p true 2 6 := Classical.byContradiction (fun t => c8283 h h12 t h10 _x2 _x15 h1 h0 _x35 h5 _x41 _x26 _x29)
  have h15 : p true 2 3 := Classical.byContradiction (fun t => c12 h h13 t)
  exact c799 h _x31 _x29 h15 h14 _x41 h2
theorem c8286 (_x24 : p true 0 3) (_x27 : ¬ p true 0 6) (_x32 : ¬ p true 1 6) (_x23 : p true 0 2) (_x39 : ¬ p true 3 6) (_x40 : p true 4 5) (_x28 : p true 1 2) (_x35 : p true 2 5) (_x25 : ¬ p true 0 4) (_x31 : p true 1 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 3 4 := fun t => c71 h _x26 _x23 _x28 _x29 t _x40
  have h1 : ¬ p true 2 4 := fun t => c97 h _x24 _x23 t _x40 _x31 _x29
  have h2 : ¬ p true 1 4 := fun t => c105 h _x24 _x23 _x35 _x40 t _x29
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c5355 h h2 _x25 _x39 _x32 _x24 t h1 _x31 _x27 _x28 _x29 _x23)
  have h4 : p true 5 6 := Classical.byContradiction (fun t => c1859 h _x25 h2 h1 h0 _x27 _x32 _x39 t)
  exact c349 h _x26 _x24 _x29 _x28 h3 h4
theorem c8287 (_x36 : p true 2 6) (_x6 : p false 0 6) (_x16 : p false 3 4) (_x23 : p true 0 2) (_x15 : p false 2 6) (_x40 : p true 4 5) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 2 3 := fun t => c799 h _x31 _x29 t _x36 _x41 _x40
  have h1 : ¬ p true 0 1 := fun t => c413 h _x23 t _x31 _x40 _x41 _x36
  have h2 : ¬ p true 1 4 := fun t => c463 h _x26 _x23 _x36 _x41 t _x31
  have h3 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h0)
  have h4 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h1)
  have h5 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h2)
  exact c170 h _x6 h4 h5 _x16 h3 _x15
theorem c8288 (_x30 : ¬ p true 1 4) (_x15 : p false 2 6) (_x35 : p true 2 5) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 4 5 := fun t => c8272 h t _x35 _x31 _x41 _x26 _x29
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c19 h h0 t)
  have h2 : ¬ p false 0 2 := fun t => c8285 h t _x15 _x35 _x31 _x41 _x26 _x29
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c2 h h2 t)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c8213 h t _x35 _x31 _x41 _x26 _x29)
  have h5 : ¬ p true 3 4 := fun t => c71 h _x26 h3 h4 _x29 t h1
  have h6 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h5)
  have h7 : ¬ p true 0 6 := fun t => c435 h t h3 h4 _x31 h1 _x41
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h7)
  have h9 : ¬ p true 2 6 := fun t => c8287 h t h8 h6 h3 _x15 h1 _x31 _x41 _x26 _x29
  have h10 : ¬ p true 0 4 := fun t => c8161 h t _x31 _x29 _x26 _x41
  have h11 : ¬ p true 3 6 := fun t => c773 h _x29 h4 _x35 h1 _x41 t
  have h12 : ¬ p true 1 6 := fun t => c439 h _x26 h3 h4 t _x41 h1
  have h13 : ¬ p true 0 3 := fun t => c8286 h t h7 h12 h3 h11 h1 h4 _x35 h10 _x31 _x26 _x29
  have h14 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h13)
  have h15 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h12)
  have h16 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h11)
  have h17 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h10)
  have h18 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h19 : p true 2 4 := Classical.byContradiction (fun t => c1861 h h10 _x30 t h5 h7 h12 h9 h11)
  have h20 : ¬ p false 1 2 := fun t => c248 h h17 h14 h16 _x15 t h18
  have h21 : ¬ p false 2 3 := fun t => c240 h h17 h14 t _x15 h15 h18
  have h22 : p true 2 3 := Classical.byContradiction (fun t => c12 h h21 t)
  have h23 : ¬ p true 0 1 := fun t => c35 h _x26 t _x29 h22 h19 h1
  have h24 : ¬ p true 5 6 := fun t => c793 h _x31 _x29 h22 h19 _x41 t
  have h25 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h23)
  have h26 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h24)
  have h27 : ¬ p false 2 4 := fun t => c180 h h14 h25 h15 _x15 t h6
  have h28 : ¬ p false 3 5 := fun t => c514 h h8 h25 h18 h6 t h26
  have h29 : ¬ p false 0 5 := fun t => c516 h t h25 h18 h6 h16 h26
  have h30 : ¬ p false 1 5 := fun t => c584 h h17 h14 h16 h26 t h18
  exact c1536 h h2 h20 h21 h27 h29 h30 h28 h0
theorem c8289 (_x15 : p false 2 6) (_x35 : p true 2 5) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c8213 h t _x35 _x31 _x41 _x26 _x29)
  have h1 : ¬ p false 4 5 := fun t => c8272 h t _x35 _x31 _x41 _x26 _x29
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c19 h h1 t)
  have h3 : ¬ p true 3 6 := fun t => c773 h _x29 h0 _x35 h2 _x41 t
  have h4 : ¬ p true 0 4 := fun t => c8161 h t _x31 _x29 _x26 _x41
  have h5 : ¬ p false 0 2 := fun t => c8285 h t _x15 _x35 _x31 _x41 _x26 _x29
  have h6 : p true 0 2 := Classical.byContradiction (fun t => c2 h h5 t)
  have h7 : ¬ p true 1 6 := fun t => c439 h _x26 h6 h0 t _x41 h2
  have h8 : ¬ p true 3 4 := fun t => c71 h _x26 h6 h0 _x29 t h2
  have h9 : ¬ p true 0 6 := fun t => c435 h t h6 h0 _x31 h2 _x41
  have h10 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h8)
  have h11 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h9)
  have h12 : ¬ p true 0 3 := fun t => c8286 h t h9 h7 h6 h3 h2 h0 _x35 h4 _x31 _x26 _x29
  have h13 : ¬ p true 2 6 := fun t => c8287 h t h11 h10 h6 _x15 h2 _x31 _x41 _x26 _x29
  have h14 : p true 1 4 := Classical.byContradiction (fun t => c8288 h t _x15 _x35 _x31 _x41 _x26 _x29)
  have h15 : ¬ p true 3 5 := fun t => c7804 h h6 h2 _x26 _x29 h14 t
  have h16 : ¬ p true 5 6 := fun t => c433 h _x26 h6 h0 h14 _x41 t
  have h17 : ¬ p true 2 3 := fun t => c83 h _x26 h6 t _x29 h14 h2
  exact c1745 h h12 h17 h8 h15 h9 h7 h13 h16
theorem c8290 (_x2 : ¬ p false 0 2) (_x17 : p false 3 5) (_x12 : p false 2 3) (_x16 : p false 3 4) (_x15 : ¬ p false 2 6) (_x18 : p false 3 6) (_x19 : ¬ p false 4 5) (_x28 : p true 1 2) (_x4 : p false 0 4) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h2 : ¬ p true 0 1 := fun t => c391 h _x26 t _x28 h1 _x41 h0
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h2)
  have h4 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h5 : ¬ p true 1 6 := fun t => c439 h _x26 h4 _x28 t _x41 h0
  have h6 : ¬ p true 0 6 := fun t => c435 h t h4 _x28 _x31 h0 _x41
  have h7 : ¬ p true 1 4 := fun t => c463 h _x26 h4 h1 _x41 t _x31
  have h8 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h5)
  have h9 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h6)
  have h10 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h7)
  have h11 : ¬ p false 1 2 := fun t => c260 h h9 _x4 _x16 _x12 t h8
  have h12 : ¬ p false 2 4 := fun t => c182 h _x4 h3 h8 _x18 _x12 t
  have h13 : ¬ p false 1 5 := fun t => c598 h h9 _x4 _x16 _x17 t h8
  have h14 : ¬ p false 5 6 := fun t => c546 h _x4 h3 h8 t _x17 _x16
  have h15 : ¬ p false 0 5 := fun t => c616 h h9 t _x17 _x16 h10 h8
  exact c1524 h _x2 h11 h12 _x15 h15 h13 _x19 h14
theorem c8291 (_x35 : p true 2 5) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 4 := fun t => c8161 h t _x31 _x29 _x26 _x41
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h0)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c8213 h t _x35 _x31 _x41 _x26 _x29)
  have h3 : ¬ p false 4 5 := fun t => c8272 h t _x35 _x31 _x41 _x26 _x29
  have h4 : p true 4 5 := Classical.byContradiction (fun t => c19 h h3 t)
  have h5 : ¬ p true 3 6 := fun t => c773 h _x29 h2 _x35 h4 _x41 t
  have h6 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h5)
  have h7 : ¬ p false 2 6 := fun t => c8289 h t _x35 _x31 _x41 _x26 _x29
  have h8 : p true 2 6 := Classical.byContradiction (fun t => c15 h h7 t)
  have h9 : ¬ p true 3 4 := fun t => c809 h _x31 _x29 t _x41 h8 _x35
  have h10 : ¬ p true 2 3 := fun t => c799 h _x31 _x29 t h8 _x41 h4
  have h11 : ¬ p true 0 1 := fun t => c391 h _x26 t h2 h8 _x41 h4
  have h12 : ¬ p true 3 5 := fun t => c785 h _x29 h2 h8 _x41 h4 t
  have h13 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h9)
  have h14 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h10)
  have h15 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h11)
  have h16 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h12)
  have h17 : p false 0 2 := Classical.byContradiction (fun t => c8290 h t h16 h14 h13 h7 h6 h3 h2 h1 _x31 _x41 _x26)
  have h18 : ¬ p false 0 3 := fun t => c4875 h h7 h1 t h17 h15
  have h19 : p true 0 3 := Classical.byContradiction (fun t => c3 h h18 t)
  have h20 : ¬ p true 1 6 := fun t => c353 h _x26 h19 _x29 t h8 _x35
  have h21 : ¬ p true 0 6 := fun t => c351 h t h19 _x29 _x31 _x35 h8
  have h22 : ¬ p true 0 2 := fun t => c8286 h h19 h21 h20 t h5 h4 h2 _x35 h0 _x31 _x26 _x29
  exact c1002 h h11 h22 h0 h21 h10 h9 h12 h5
theorem c8292 (_x28 : p true 1 2) (_x15 : ¬ p false 2 6) (_x42 : p true 5 6) (_x36 : p true 2 6) (_x40 : p true 4 5) (_x2 : p false 0 2) (_x4 : p false 0 4) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 1 := fun t => c391 h _x26 t _x28 _x36 _x41 _x40
  have h1 : ¬ p true 0 3 := fun t => c349 h _x26 t _x29 _x28 _x36 _x42
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h0)
  have h3 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h1)
  exact c4875 h _x15 _x4 h3 _x2 h2
theorem c8293 (_x7 : p false 1 2) (_x16 : p false 3 4) (_x36 : p true 2 6) (_x6 : p false 0 6) (_x40 : p true 4 5) (_x2 : p false 0 2) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 2 3 := fun t => c799 h _x31 _x29 t _x36 _x41 _x40
  have h1 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h0)
  have h2 : ¬ p true 0 4 := fun t => c8161 h t _x31 _x29 _x26 _x41
  have h3 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h2)
  have h4 : ¬ p true 2 5 := fun t => c8291 h t _x31 _x41 _x26 _x29
  have h5 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h4)
  have h6 : ¬ p false 5 6 := fun t => c714 h _x6 h3 _x16 h1 h5 t
  have h7 : ¬ p false 1 6 := fun t => c260 h _x6 h3 _x16 h1 _x7 t
  have h8 : p true 1 6 := Classical.byContradiction (fun t => c11 h h7 t)
  have h9 : ¬ p true 0 3 := fun t => c559 h _x26 t _x29 h8 _x41 _x40
  have h10 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h9)
  have h11 : ¬ p false 0 1 := fun t => c4881 h h3 h10 t _x2
  have h12 : p true 0 1 := Classical.byContradiction (fun t => c1 h h11 t)
  have h13 : ¬ p true 2 4 := fun t => c419 h _x26 h12 h8 _x36 t _x40
  have h14 : ¬ p true 3 6 := fun t => c511 h _x26 h12 _x29 t _x41 _x40
  have h15 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h13)
  have h16 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h14)
  have h17 : ¬ p false 0 5 := fun t => c732 h _x6 t h5 h15 _x16 h16
  have h18 : ¬ p false 1 3 := fun t => c254 h _x6 h3 h15 _x7 t h16
  have h19 : ¬ p false 3 5 := fun t => c710 h _x6 h3 h15 h5 t h16
  have h20 : ¬ p false 4 5 := fun t => c722 h _x6 h3 t h5 h1 h16
  have h21 : ¬ p false 1 4 := fun t => c194 h _x6 _x2 _x7 t _x16 h16
  exact c1318 h h11 h18 h21 h7 h17 h19 h20 h6
theorem c8294 (_x16 : p false 3 4) (_x36 : p true 2 6) (_x6 : p false 0 6) (_x40 : p true 4 5) (_x2 : p false 0 2) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 2 3 := fun t => c799 h _x31 _x29 t _x36 _x41 _x40
  have h1 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h0)
  have h2 : ¬ p true 2 5 := fun t => c8291 h t _x31 _x41 _x26 _x29
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h2)
  have h4 : ¬ p true 0 4 := fun t => c8161 h t _x31 _x29 _x26 _x41
  have h5 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h4)
  have h6 : ¬ p false 5 6 := fun t => c714 h _x6 h5 _x16 h1 h3 t
  have h7 : p true 5 6 := Classical.byContradiction (fun t => c21 h h6 t)
  have h8 : ¬ p false 1 2 := fun t => c8293 h t _x16 _x36 _x6 _x40 _x2 _x31 _x41 _x26 _x29
  have h9 : p true 1 2 := Classical.byContradiction (fun t => c7 h h8 t)
  have h10 : ¬ p true 3 5 := fun t => c785 h _x29 h9 _x36 _x41 _x40 t
  have h11 : p false 2 6 := Classical.byContradiction (fun t => c8292 h h9 t h7 _x36 _x40 _x2 h5 _x41 _x26 _x29)
  have h12 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h10)
  exact c718 h _x6 h5 _x16 h12 h3 h11
theorem c8295 (_x28 : p true 1 2) (_x36 : p true 2 6) (_x6 : p false 0 6) (_x40 : p true 4 5) (_x2 : p false 0 2) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 3 4 := fun t => c8294 h t _x36 _x6 _x40 _x2 _x31 _x41 _x26 _x29
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c16 h h0 t)
  have h2 : ¬ p true 2 3 := fun t => c799 h _x31 _x29 t _x36 _x41 _x40
  have h3 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h2)
  have h4 : ¬ p true 2 5 := fun t => c8291 h t _x31 _x41 _x26 _x29
  have h5 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h4)
  have h6 : ¬ p true 0 4 := fun t => c8161 h t _x31 _x29 _x26 _x41
  have h7 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h6)
  have h8 : ¬ p true 0 1 := fun t => c391 h _x26 t _x28 _x36 _x41 _x40
  have h9 : ¬ p true 3 5 := fun t => c785 h _x29 _x28 _x36 _x41 _x40 t
  have h10 : ¬ p true 3 6 := fun t => c779 h _x31 _x28 _x36 t h1 _x40
  have h11 : ¬ p true 5 6 := fun t => c789 h _x29 _x28 _x36 t _x40 h1
  have h12 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h8)
  have h13 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h9)
  have h14 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h10)
  have h15 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h11)
  have h16 : ¬ p false 1 5 := fun t => c286 h _x6 h12 t h5 h3 h14
  have h17 : ¬ p false 4 6 := fun t => c648 h h7 _x2 h5 h13 h14 t
  have h18 : ¬ p false 1 2 := fun t => c266 h _x6 h12 t h5 h13 h14
  have h19 : ¬ p false 2 4 := fun t => c710 h _x6 h7 t h5 h13 h14
  have h20 : ¬ p false 4 5 := fun t => c722 h _x6 h7 t h5 h3 h14
  have h21 : ¬ p false 1 6 := fun t => c304 h _x2 h12 t h14 h13 h5
  have h22 : ¬ p false 1 3 := fun t => c284 h _x2 h12 t h14 h15 h5
  exact c1262 h h18 h22 h16 h21 h19 h0 h20 h17
theorem c8296 (_x17 : p false 3 5) (_x21 : p false 5 6) (_x28 : ¬ p true 1 2) (_x37 : p true 3 4) (_x36 : p true 2 6) (_x27 : ¬ p true 0 6) (_x40 : p true 4 5) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h2 : ¬ p true 0 4 := fun t => c8161 h t _x31 _x29 _x26 _x41
  have h3 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h2)
  have h4 : ¬ p true 2 5 := fun t => c8291 h t _x31 _x41 _x26 _x29
  have h5 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h4)
  have h6 : ¬ p false 1 4 := fun t => c466 h h1 h3 t h0 h5 _x21
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c9 h h6 t)
  have h8 : ¬ p true 0 2 := fun t => c463 h _x26 t _x36 _x41 h7 _x31
  have h9 : ¬ p true 2 3 := fun t => c799 h _x31 _x29 t _x36 _x41 _x40
  have h10 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h9)
  have h11 : ¬ p false 0 1 := fun t => c262 h h1 t h0 h10 _x17 _x21
  have h12 : ¬ p false 2 4 := fun t => c706 h h1 h3 t h10 _x17 _x21
  have h13 : p true 0 1 := Classical.byContradiction (fun t => c1 h h11 t)
  have h14 : p true 2 4 := Classical.byContradiction (fun t => c13 h h12 t)
  have h15 : ¬ p true 3 6 := fun t => c511 h _x26 h13 _x29 t _x41 _x40
  have h16 : ¬ p true 5 6 := fun t => c505 h _x26 h13 _x29 _x37 _x41 t
  have h17 : ¬ p true 1 6 := fun t => c419 h _x26 h13 t _x36 h14 _x40
  exact c1605 h h8 _x28 h9 h4 _x27 h17 h15 h16
theorem c8297 (_x22 : p true 0 1) (_x42 : ¬ p true 5 6) (_x38 : p true 3 5) (_x23 : ¬ p true 0 2) (_x28 : ¬ p true 1 2) (_x37 : p true 3 4) (_x33 : ¬ p true 2 3) (_x27 : ¬ p true 0 6) (_x40 : p true 4 5) (_x35 : ¬ p true 2 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 3 6 := fun t => c511 h _x26 _x22 _x29 t _x41 _x40
  have h1 : ¬ p true 1 6 := fun t => c543 h _x26 _x22 t _x41 _x37 _x38
  exact c1605 h _x23 _x28 _x33 _x35 _x27 h1 h0 _x42
theorem c8298 (_x1 : p false 0 1) (_x13 : p false 2 4) (_x21 : p false 5 6) (_x37 : p true 3 4) (_x40 : p true 4 5) (_x2 : p false 0 2) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 2 5 := fun t => c8291 h t _x31 _x41 _x26 _x29
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h0)
  have h2 : ¬ p true 0 4 := fun t => c8161 h t _x31 _x29 _x26 _x41
  have h3 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h2)
  have h4 : ¬ p false 0 3 := fun t => c4639 h _x37 h3 t _x2 _x1
  have h5 : ¬ p false 1 6 := fun t => c426 h h3 _x1 t _x21 h1 _x13
  have h6 : p true 0 3 := Classical.byContradiction (fun t => c3 h h4 t)
  have h7 : p true 1 6 := Classical.byContradiction (fun t => c11 h h5 t)
  exact c559 h _x26 h6 _x29 h7 _x41 _x40
theorem c8299 (_x21 : p false 5 6) (_x36 : p true 2 6) (_x27 : ¬ p true 0 6) (_x40 : p true 4 5) (_x2 : p false 0 2) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h1 : ¬ p true 1 2 := fun t => c8295 h t _x36 h0 _x40 _x2 _x31 _x41 _x26 _x29
  have h2 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h1)
  have h3 : ¬ p false 3 4 := fun t => c8294 h t _x36 h0 _x40 _x2 _x31 _x41 _x26 _x29
  have h4 : p true 3 4 := Classical.byContradiction (fun t => c16 h h3 t)
  have h5 : ¬ p true 2 3 := fun t => c799 h _x31 _x29 t _x36 _x41 _x40
  have h6 : ¬ p true 2 5 := fun t => c8291 h t _x31 _x41 _x26 _x29
  have h7 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h6)
  have h8 : ¬ p true 0 4 := fun t => c8161 h t _x31 _x29 _x26 _x41
  have h9 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h8)
  have h10 : ¬ p false 1 4 := fun t => c466 h h0 h9 t h2 h7 _x21
  have h11 : p true 1 4 := Classical.byContradiction (fun t => c9 h h10 t)
  have h12 : ¬ p true 0 2 := fun t => c463 h _x26 t _x36 _x41 h11 _x31
  have h13 : ¬ p false 3 5 := fun t => c8296 h t _x21 h1 h4 _x36 _x27 _x40 _x31 _x41 _x26 _x29
  have h14 : p true 3 5 := Classical.byContradiction (fun t => c17 h h13 t)
  have h15 : p false 2 4 := Classical.byContradiction (fun t => c7543 h t _x29 h10 h13)
  have h16 : ¬ p false 0 1 := fun t => c8298 h t h15 _x21 h4 _x40 _x2 _x31 _x41 _x26 _x29
  have h17 : p true 0 1 := Classical.byContradiction (fun t => c1 h h16 t)
  have h18 : ¬ p true 5 6 := fun t => c505 h _x26 h17 _x29 h4 _x41 t
  exact c8297 h h17 h18 h14 h12 h1 h4 h5 _x27 _x40 h6 _x41 _x26 _x29
theorem c8300 (_x36 : p true 2 6) (_x27 : ¬ p true 0 6) (_x40 : p true 4 5) (_x2 : p false 0 2) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h1 : ¬ p true 2 5 := fun t => c8291 h t _x31 _x41 _x26 _x29
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h1)
  have h3 : ¬ p true 0 4 := fun t => c8161 h t _x31 _x29 _x26 _x41
  have h4 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h3)
  have h5 : ¬ p true 2 3 := fun t => c799 h _x31 _x29 t _x36 _x41 _x40
  have h6 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h5)
  have h7 : ¬ p false 3 4 := fun t => c8294 h t _x36 h0 _x40 _x2 _x31 _x41 _x26 _x29
  have h8 : p true 3 4 := Classical.byContradiction (fun t => c16 h h7 t)
  have h9 : ¬ p true 1 2 := fun t => c8295 h t _x36 h0 _x40 _x2 _x31 _x41 _x26 _x29
  have h10 : ¬ p false 5 6 := fun t => c8299 h t _x36 _x27 _x40 _x2 _x31 _x41 _x26 _x29
  have h11 : p true 5 6 := Classical.byContradiction (fun t => c21 h h10 t)
  have h12 : ¬ p true 2 4 := fun t => c805 h _x31 _x29 h8 t _x36 h11
  have h13 : ¬ p true 0 1 := fun t => c505 h _x26 t _x29 h8 _x41 h11
  have h14 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h12)
  have h15 : p true 0 3 := Classical.byContradiction (fun t => c3219 h h13 h3 t h5 _x31 h9 h12 h8 _x41 h1 _x29)
  have h16 : ¬ p true 1 6 := fun t => c559 h _x26 h15 _x29 t _x41 _x40
  have h17 : ¬ p true 1 4 := fun t => c553 h _x26 h15 _x29 t _x41 h11
  have h18 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h16)
  have h19 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h17)
  exact c2042 h h0 h6 h14 _x2 h18 h19 h4 h2
theorem c8301 (_x13 : p false 2 4) (_x9 : p false 1 4) (_x21 : ¬ p false 5 6) (_x11 : p false 1 6) (_x1 : p false 0 1) (_x37 : p true 3 4) (_x15 : p false 2 6) (_x6 : p false 0 6) (_x2 : p false 0 2) (_x14 : p false 2 5) (_x4 : p false 0 4) (_x31 : p true 1 5) (_x41 : p true 4 6) : False := by
  have h0 : ¬ p false 0 5 := fun t => c472 h t _x4 _x9 _x11 _x15 _x14
  have h1 : ¬ p false 1 5 := fun t => c470 h _x6 _x4 _x9 t _x14 _x15
  have h2 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h3 : ¬ p false 4 5 := fun t => c420 h _x4 _x1 _x11 _x15 _x14 t
  have h4 : ¬ p false 0 3 := fun t => c4639 h _x37 _x4 t _x2 _x1
  have h5 : ¬ p false 2 3 := fun t => c2042 h _x6 t _x13 _x2 _x11 _x9 _x4 _x14
  have h6 : p true 2 3 := Classical.byContradiction (fun t => c12 h h5 t)
  have h7 : ¬ p true 1 2 := fun t => c745 h _x31 t h6 _x37 _x41 h2
  have h8 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h7)
  have h9 : p false 3 6 := Classical.byContradiction (fun t => c8211 h _x11 _x6 _x4 _x9 _x1 h3 _x2 _x15 t _x13 h8)
  have h10 : ¬ p false 3 4 := fun t => c198 h _x4 _x2 h8 _x11 h9 t
  have h11 : ¬ p false 1 3 := fun t => c254 h _x6 _x4 _x13 h8 t h9
  exact c1684 h h4 h11 h5 h10 h0 h1 h3 _x21
theorem c8302 (_x21 : ¬ p false 5 6) (_x1 : p false 0 1) (_x37 : p true 3 4) (_x27 : ¬ p true 0 6) (_x40 : p true 4 5) (_x2 : p false 0 2) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 4 := fun t => c8161 h t _x31 _x29 _x26 _x41
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h0)
  have h2 : ¬ p true 2 6 := fun t => c8300 h t _x27 _x40 _x2 _x31 _x41 _x26 _x29
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h2)
  have h4 : ¬ p true 2 5 := fun t => c8291 h t _x31 _x41 _x26 _x29
  have h5 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h4)
  have h6 : ¬ p false 0 3 := fun t => c4639 h _x37 h1 t _x2 _x1
  have h7 : p true 0 3 := Classical.byContradiction (fun t => c3 h h6 t)
  have h8 : ¬ p true 1 6 := fun t => c559 h _x26 h7 _x29 t _x41 _x40
  have h9 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h8)
  have h10 : ¬ p false 4 5 := fun t => c420 h h1 _x1 h9 h3 h5 t
  have h11 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h12 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h13 : ¬ p true 1 4 := fun t => c553 h _x26 h7 _x29 t _x41 h12
  have h14 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h13)
  have h15 : ¬ p false 1 5 := fun t => c470 h h11 h1 h14 t h5 h3
  have h16 : ¬ p false 0 5 := fun t => c472 h t h1 h14 h9 h3 h5
  have h17 : ¬ p false 2 4 := fun t => c8301 h t h14 _x21 h9 _x1 _x37 h3 h11 _x2 h5 h1 _x31 _x41
  have h18 : p true 2 4 := Classical.byContradiction (fun t => c13 h h17 t)
  have h19 : ¬ p true 1 2 := fun t => c107 h _x26 h7 _x29 t h18 _x40
  have h20 : ¬ p true 2 3 := fun t => c673 h _x26 h7 t h18 _x41 h12
  have h21 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h19)
  have h22 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h20)
  have h23 : ¬ p false 3 4 := fun t => c260 h h11 h1 t h22 h21 h9
  have h24 : ¬ p false 3 6 := fun t => c250 h h11 h1 h14 h21 h22 t
  have h25 : ¬ p false 1 3 := fun t => c252 h h11 h1 h14 t h22 h3
  exact c1674 h h6 h25 h23 h24 h16 h15 h10 _x21
theorem c8303 (_x1 : p false 0 1) (_x37 : p true 3 4) (_x27 : ¬ p true 0 6) (_x40 : p true 4 5) (_x2 : p false 0 2) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 2 5 := fun t => c8291 h t _x31 _x41 _x26 _x29
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h0)
  have h2 : ¬ p true 0 4 := fun t => c8161 h t _x31 _x29 _x26 _x41
  have h3 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h2)
  have h4 : ¬ p false 0 3 := fun t => c4639 h _x37 h3 t _x2 _x1
  have h5 : p true 0 3 := Classical.byContradiction (fun t => c3 h h4 t)
  have h6 : ¬ p true 1 6 := fun t => c559 h _x26 h5 _x29 t _x41 _x40
  have h7 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h6)
  have h8 : p false 5 6 := Classical.byContradiction (fun t => c8302 h t _x1 _x37 _x27 _x40 _x2 _x31 _x41 _x26 _x29)
  have h9 : ¬ p false 1 4 := fun t => c456 h h3 _x2 h1 h8 h7 t
  have h10 : ¬ p false 2 4 := fun t => c426 h h3 _x1 h7 h8 h1 t
  have h11 : p true 1 4 := Classical.byContradiction (fun t => c9 h h9 t)
  have h12 : p true 2 4 := Classical.byContradiction (fun t => c13 h h10 t)
  have h13 : ¬ p true 5 6 := fun t => c553 h _x26 h5 _x29 h11 _x41 t
  have h14 : ¬ p true 0 2 := fun t => c97 h h5 t h12 _x40 _x31 _x29
  have h15 : ¬ p true 1 2 := fun t => c107 h _x26 h5 _x29 t h12 _x40
  have h16 : ¬ p true 2 3 := fun t => c119 h _x26 h5 t h12 h11 _x31
  exact c7292 h _x27 h16 _x26 h6 h5 h13 _x31 h0 h14 h15 h11
theorem c8304 (_x28 : ¬ p true 1 2) (_x20 : ¬ p false 4 6) (_x17 : p false 3 5) (_x19 : ¬ p false 4 5) (_x23 : ¬ p true 0 2) (_x13 : ¬ p false 2 4) (_x16 : ¬ p false 3 4) (_x42 : ¬ p true 5 6) (_x1 : ¬ p false 0 1) (_x27 : ¬ p true 0 6) (_x40 : p true 4 5) (_x2 : p false 0 2) (_x35 : ¬ p true 2 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h2 : ¬ p true 2 3 := fun t => c35 h _x26 h0 _x29 t h1 _x40
  have h3 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h4 : ¬ p true 3 6 := fun t => c511 h _x26 h0 _x29 t _x41 _x40
  have h5 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h4)
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h7 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h8 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h9 : p true 1 6 := Classical.byContradiction (fun t => c1605 h _x23 _x28 h2 _x35 _x27 t h4 _x42)
  have h10 : ¬ p false 1 3 := fun t => c310 h h6 _x2 h8 t _x17 h3
  have h11 : ¬ p false 1 5 := fun t => c314 h h6 _x2 h8 t _x17 h5
  have h12 : ¬ p true 0 3 := fun t => c559 h _x26 t _x29 h9 _x41 _x40
  have h13 : p false 1 6 := Classical.byContradiction (fun t => c1267 h _x1 h10 h11 t _x13 _x16 _x19 _x20)
  have h14 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h12)
  exact c364 h h6 h14 _x17 h7 h8 h13
theorem c8305 (_x11 : p false 1 6) (_x3 : p false 0 3) (_x20 : ¬ p false 4 6) (_x17 : p false 3 5) (_x19 : ¬ p false 4 5) (_x13 : ¬ p false 2 4) (_x16 : ¬ p false 3 4) (_x18 : p false 3 6) (_x1 : ¬ p false 0 1) (_x6 : p false 0 6) (_x2 : p false 0 2) (_x14 : p false 2 5) : False := by
  have h0 : ¬ p false 1 2 := fun t => c364 h _x6 _x3 _x17 _x14 t _x11
  have h1 : ¬ p false 1 5 := fun t => c332 h _x3 _x2 _x14 t _x11 _x18
  have h2 : ¬ p false 1 3 := fun t => c334 h _x6 _x2 _x14 _x17 t _x11
  exact c1282 h _x1 h0 h2 h1 _x13 _x16 _x19 _x20
theorem c8306 (_x17 : p false 3 5) (_x13 : ¬ p false 2 4) (_x37 : p true 3 4) (_x27 : ¬ p true 0 6) (_x40 : p true 4 5) (_x2 : p false 0 2) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 0 1 := fun t => c8303 h t _x37 _x27 _x40 _x2 _x31 _x41 _x26 _x29
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h h0 t)
  have h2 : ¬ p true 3 6 := fun t => c511 h _x26 h1 _x29 t _x41 _x40
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h2)
  have h4 : ¬ p true 2 5 := fun t => c8291 h t _x31 _x41 _x26 _x29
  have h5 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h4)
  have h6 : ¬ p true 0 4 := fun t => c8161 h t _x31 _x29 _x26 _x41
  have h7 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h6)
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h9 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h10 : ¬ p true 2 3 := fun t => c35 h _x26 h1 _x29 t h9 _x40
  have h11 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h10)
  have h12 : ¬ p false 4 5 := fun t => c722 h h8 h7 t h5 h11 h3
  have h13 : ¬ p true 0 2 := fun t => c95 h _x26 t h9 _x37 _x29 _x31
  have h14 : ¬ p true 5 6 := fun t => c505 h _x26 h1 _x29 _x37 _x41 t
  have h15 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h14)
  have h16 : ¬ p false 3 4 := fun t => c654 h h7 _x2 h5 h15 h3 t
  have h17 : ¬ p true 2 6 := fun t => c8300 h t _x27 _x40 _x2 _x31 _x41 _x26 _x29
  have h18 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h17)
  have h19 : ¬ p false 4 6 := fun t => c628 h h7 _x2 h11 _x17 h15 t
  have h20 : p true 1 2 := Classical.byContradiction (fun t => c8304 h t h19 _x17 h12 h13 _x13 h16 h14 h0 _x27 _x40 _x2 h4 _x41 _x26 _x29)
  have h21 : ¬ p true 0 3 := fun t => c107 h _x26 t _x29 h20 h9 _x40
  have h22 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h21)
  have h23 : ¬ p false 1 6 := fun t => c8305 h t h22 h19 _x17 h12 _x13 h16 h3 h0 h8 _x2 h5
  have h24 : ¬ p false 1 3 := fun t => c5050 h _x17 h23 h8 h22 h11 h5 t h15 h17
  have h25 : p false 1 2 := Classical.byContradiction (fun t => c8034 h h24 h18 _x17 t h5 h11 h22 h15 h23 h8 h16 h3 _x31 _x26 _x29)
  have h26 : p false 1 5 := Classical.byContradiction (fun t => c1267 h h0 h24 t h23 _x13 h16 h12 h19)
  exact c314 h h8 _x2 h25 h26 _x17 h3
theorem c8307 (_x13 : ¬ p false 2 4) (_x37 : p true 3 4) (_x27 : ¬ p true 0 6) (_x40 : p true 4 5) (_x2 : p false 0 2) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 0 1 := fun t => c8303 h t _x37 _x27 _x40 _x2 _x31 _x41 _x26 _x29
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h h0 t)
  have h2 : ¬ p true 3 6 := fun t => c511 h _x26 h1 _x29 t _x41 _x40
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h2)
  have h4 : ¬ p true 5 6 := fun t => c505 h _x26 h1 _x29 _x37 _x41 t
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h6 : ¬ p true 2 5 := fun t => c8291 h t _x31 _x41 _x26 _x29
  have h7 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h6)
  have h8 : ¬ p true 0 4 := fun t => c8161 h t _x31 _x29 _x26 _x41
  have h9 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h8)
  have h10 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h11 : ¬ p true 0 2 := fun t => c95 h _x26 t h10 _x37 _x29 _x31
  have h12 : ¬ p true 2 3 := fun t => c35 h _x26 h1 _x29 t h10 _x40
  have h13 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h12)
  have h14 : ¬ p false 4 5 := fun t => c722 h h5 h9 t h7 h13 h3
  have h15 : ¬ p false 3 5 := fun t => c8306 h t _x13 _x37 _x27 _x40 _x2 _x31 _x41 _x26 _x29
  have h16 : p true 3 5 := Classical.byContradiction (fun t => c17 h h15 t)
  have h17 : ¬ p true 1 2 := fun t => c7488 h _x26 _x37 h9 _x2 h14 _x40 t h10 _x29 h16
  exact c8297 h h1 h4 h16 h11 h17 _x37 h12 _x27 _x40 h6 _x41 _x26 _x29
theorem c8308 (_x37 : p true 3 4) (_x27 : ¬ p true 0 6) (_x40 : p true 4 5) (_x2 : p false 0 2) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h1 : ¬ p true 2 5 := fun t => c8291 h t _x31 _x41 _x26 _x29
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h1)
  have h3 : ¬ p true 0 4 := fun t => c8161 h t _x31 _x29 _x26 _x41
  have h4 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h3)
  have h5 : ¬ p false 0 1 := fun t => c8303 h t _x37 _x27 _x40 _x2 _x31 _x41 _x26 _x29
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h h5 t)
  have h7 : ¬ p true 3 6 := fun t => c511 h _x26 h6 _x29 t _x41 _x40
  have h8 : ¬ p true 5 6 := fun t => c505 h _x26 h6 _x29 _x37 _x41 t
  have h9 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h7)
  have h10 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h8)
  have h11 : p false 2 4 := Classical.byContradiction (fun t => c8307 h t _x37 _x27 _x40 _x2 _x31 _x41 _x26 _x29)
  have h12 : ¬ p false 3 5 := fun t => c710 h h0 h4 h11 h2 t h9
  have h13 : ¬ p false 0 3 := fun t => c704 h h4 t h9 h10 h2 h11
  have h14 : p true 3 5 := Classical.byContradiction (fun t => c17 h h12 t)
  have h15 : p true 0 3 := Classical.byContradiction (fun t => c3 h h13 t)
  have h16 : ¬ p true 0 2 := fun t => c5561 h _x40 _x31 _x41 _x37 h6 h15 _x29 t h14
  have h17 : ¬ p true 1 6 := fun t => c543 h _x26 h6 t _x41 _x37 h14
  have h18 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h17)
  have h19 : p true 1 2 := Classical.byContradiction (fun t => c6925 h t h8 _x27 h7 _x31 h6 h16 h15 _x40 h1 h17)
  have h20 : ¬ p false 1 4 := fun t => c456 h h4 _x2 h2 h10 h18 t
  exact c7794 h h13 h19 _x29 h20 h12
theorem c8309 (_x28 : p true 1 2) (_x19 : ¬ p false 4 5) (_x5 : ¬ p false 0 5) (_x21 : ¬ p false 5 6) (_x18 : p false 3 6) (_x13 : p false 2 4) (_x17 : ¬ p false 3 5) (_x16 : p false 3 4) (_x36 : ¬ p true 2 6) (_x27 : ¬ p true 0 6) (_x40 : p true 4 5) (_x2 : p false 0 2) (_x25 : ¬ p true 0 4) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h4 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h5 : p false 1 4 := Classical.byContradiction (fun t => c7905 h _x40 _x28 _x29 t _x17)
  have h6 : ¬ p true 2 4 := fun t => c765 h _x29 _x28 t _x41 h0 h1
  have h7 : ¬ p false 1 3 := fun t => c222 h h4 _x2 h2 _x18 t h5
  have h8 : ¬ p false 0 1 := fun t => c172 h _x2 t h5 _x16 _x18 h2
  have h9 : ¬ p false 1 2 := fun t => c194 h h3 _x2 t h5 _x16 _x18
  have h10 : p true 0 1 := Classical.byContradiction (fun t => c1 h h8 t)
  have h11 : p false 1 6 := Classical.byContradiction (fun t => c1328 h h8 h9 h7 t _x5 _x17 _x19 _x21)
  have h12 : ¬ p true 3 6 := fun t => c511 h _x26 h10 _x29 t _x41 _x40
  have h13 : ¬ p false 2 3 := fun t => c208 h h4 _x2 t _x18 h11 h5
  have h14 : ¬ p false 0 3 := fun t => c8281 h _x13 h11 h3 t _x2 h2 _x18 _x19 _x28 h4 _x29
  have h15 : p true 2 3 := Classical.byContradiction (fun t => c12 h h13 t)
  have h16 : p true 0 3 := Classical.byContradiction (fun t => c3 h h14 t)
  have h17 : ¬ p true 1 6 := fun t => c747 h t _x28 h15 h1 _x40 _x41
  have h18 : ¬ p true 1 4 := fun t => c115 h _x26 h16 h15 _x28 t _x40
  exact c8241 h h17 h18 _x27 h15 h6 h10 h12 _x36 _x28 _x25 _x26
end A5.SevenCert
