import A5Seven067
namespace A5.SevenCert
variable {p : Coloring} (h : Bad p)
include h
theorem c14839 (_x27 : p true 0 6) (_x25 : p true 0 4) (_x17 : ¬ p false 3 5) (_x22 : ¬ p true 0 1) (_x34 : ¬ p true 2 4) (_x42 : p true 5 6) (_x3 : p false 0 3) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h2 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : ¬ p true 4 5 := fun t => c14837 h t _x27 _x25 h0 _x22 _x34 _x42 _x3 _x30 _x37 _x29 _x28
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h4)
  have h6 : ¬ p false 2 3 := fun t => c14838 h t _x27 _x25 h0 _x22 _x34 _x42 _x3 _x30 _x37 _x29 _x28
  have h7 : p true 2 3 := Classical.byContradiction (fun t => c12 h h6 t)
  have h8 : ¬ p true 2 5 := fun t => c715 h _x27 _x25 _x37 h7 t _x42
  have h9 : ¬ p true 1 6 := fun t => c261 h _x27 _x25 _x37 h7 _x28 t
  have h10 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h8)
  have h11 : ¬ p false 0 5 := fun t => c110 h t _x3 h3 h2 h1 h10
  have h12 : ¬ p false 0 2 := fun t => c104 h _x3 t h10 h5 h2 h3
  have h13 : p true 0 5 := Classical.byContradiction (fun t => c5 h h11 t)
  have h14 : p true 0 2 := Classical.byContradiction (fun t => c2 h h12 t)
  have h15 : ¬ p true 4 6 := fun t => c625 h h13 h14 h7 _x37 t _x42
  have h16 : ¬ p true 2 6 := fun t => c717 h h13 _x25 _x37 h7 t _x42
  have h17 : ¬ p true 1 5 := fun t => c141 h h13 _x25 _x37 h7 _x28 t
  have h18 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h15)
  have h19 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h16)
  have h20 : ¬ p false 1 5 := fun t => c14689 h _x27 t h9 h7 h18 _x17 _x22 _x42 h16 h19 _x34 _x25 _x30 _x37 _x29
  exact c10 h h20 h17
theorem c14840 (_x34 : ¬ p true 2 4) (_x42 : p true 5 6) (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p true 0 3 := fun t => c14780 h t _x30 _x29 _x7
  have h1 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h0)
  have h2 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h3 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h6 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h7 : ¬ p true 0 1 := fun t => c14809 h t _x34 _x42 _x30 _x29 _x7
  have h8 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h7)
  have h9 : ¬ p false 3 5 := fun t => c14823 h t _x34 _x42 _x30 _x29 _x7
  have h10 : p true 3 5 := Classical.byContradiction (fun t => c17 h h9 t)
  have h11 : p true 0 4 := Classical.byContradiction (fun t => c14834 h t _x34 _x42 _x30 _x29 _x7)
  have h12 : ¬ p true 0 6 := fun t => c14839 h t h11 h9 h7 _x34 _x42 h1 _x30 h3 _x29 h5
  have h13 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h12)
  have h14 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 h12)
  have h15 : ¬ p false 2 6 := fun t => c230 h h13 h1 h4 h2 h6 t
  have h16 : ¬ p false 2 3 := fun t => c154 h h13 h8 h4 t h6 h14
  have h17 : p true 2 6 := Classical.byContradiction (fun t => c15 h h15 t)
  have h18 : p true 2 3 := Classical.byContradiction (fun t => c12 h h16 t)
  have h19 : ¬ p true 0 2 := fun t => c667 h h11 t h17 _x42 h10 h3
  have h20 : ¬ p true 0 5 := fun t => c717 h t h11 h3 h18 h17 _x42
  have h21 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h19)
  have h22 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h20)
  have h23 : ¬ p false 1 6 := fun t => c216 h h1 h21 h6 h14 t h4
  have h24 : ¬ p false 2 5 := fun t => c110 h h22 h1 h4 h2 h6 t
  have h25 : p true 1 6 := Classical.byContradiction (fun t => c11 h h23 t)
  have h26 : p true 2 5 := Classical.byContradiction (fun t => c14 h h24 t)
  have h27 : ¬ p true 4 5 := fun t => c743 h h25 h5 h18 h3 t _x42
  have h28 : ¬ p true 4 6 := fun t => c767 h h25 h5 h26 h10 h3 t
  exact c1059 h h7 h19 h0 h20 _x30 _x34 h27 h28
theorem c14841 (_x41 : p true 4 6) (_x12 : p false 2 3) (_x13 : p false 2 4) (_x22 : p true 0 1) (_x17 : p false 3 5) (_x34 : p true 2 4) (_x42 : p true 5 6) (_x3 : p false 0 3) (_x9 : p false 1 4) (_x8 : p false 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 0 5 := fun t => c385 h t _x22 _x28 _x34 _x41 _x42
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h0)
  have h2 : ¬ p false 0 2 := fun t => c90 h h1 t _x13 _x9 _x8 _x17
  have h3 : ¬ p false 1 5 := fun t => c118 h h1 _x3 _x12 _x13 _x9 t
  have h4 : p true 0 2 := Classical.byContradiction (fun t => c2 h h2 t)
  have h5 : p true 1 5 := Classical.byContradiction (fun t => c10 h h3 t)
  exact c417 h h4 _x22 h5 _x42 _x41 _x34
theorem c14842 (_x41 : ¬ p true 4 6) (_x40 : ¬ p true 4 5) (_x39 : ¬ p true 3 6) (_x22 : p true 0 1) (_x27 : p true 0 6) (_x25 : ¬ p true 0 4) (_x42 : p true 5 6) (_x24 : ¬ p true 0 3) (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p true 2 3 := Classical.byContradiction (fun t => c1654 h _x24 _x29 t _x39 _x25 _x30 _x40 _x41)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c1649 h _x24 _x29 t _x39 _x25 _x30 _x40 _x41)
  exact c263 h _x27 _x22 _x28 h0 h1 _x42
theorem c14843 (_x22 : p true 0 1) (_x27 : p true 0 6) (_x25 : ¬ p true 0 4) (_x17 : p false 3 5) (_x42 : p true 5 6) (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c14840 h t _x42 _x30 _x29 _x7)
  have h2 : ¬ p true 0 3 := fun t => c14780 h t _x30 _x29 _x7
  have h3 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h2)
  have h4 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h5 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h8 : ¬ p true 3 6 := fun t => c147 h _x27 _x22 h7 h1 h5 t
  have h9 : ¬ p true 4 5 := fun t => c383 h _x27 _x22 h7 h1 t _x42
  have h10 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h8)
  have h11 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h9)
  have h12 : p true 4 6 := Classical.byContradiction (fun t => c14842 h t h9 h8 _x22 _x27 _x25 _x42 h2 _x30 _x29 h7)
  have h13 : ¬ p true 0 5 := fun t => c385 h t _x22 h7 h1 h12 _x42
  have h14 : ¬ p true 2 3 := fun t => c143 h _x27 _x22 h7 t h5 h12
  have h15 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h13)
  have h16 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h14)
  have h17 : ¬ p false 2 5 := fun t => c132 h h15 h0 h4 h6 h16 t
  have h18 : ¬ p false 0 6 := fun t => c618 h t h15 h11 h4 h6 h10
  have h19 : ¬ p false 1 6 := fun t => c592 h h15 h0 h4 t h10 _x17
  have h20 : ¬ p false 5 6 := fun t => c588 h h15 h0 h4 h6 h10 t
  have h21 : ¬ p false 0 2 := fun t => c82 h h15 t h16 h6 h4 h11
  have h22 : ¬ p false 2 4 := fun t => c14841 h h12 h16 t _x22 _x17 h1 _x42 h3 h4 h6 h7
  have h23 : p true 2 5 := Classical.byContradiction (fun t => c14 h h17 t)
  have h24 : p false 4 6 := Classical.byContradiction (fun t => c1574 h h21 _x7 h22 h17 h18 h19 t h20)
  have h25 : ¬ p true 1 5 := fun t => c407 h _x27 _x22 t h23 h1 h12
  have h26 : ¬ p false 1 5 := fun t => c582 h h15 h3 h10 h24 h4 t
  exact c10 h h26 h25
theorem c14844 (_x40 : p true 4 5) (_x35 : p true 2 5) (_x13 : p false 2 4) (_x23 : p true 0 2) (_x1 : p false 0 1) (_x27 : p true 0 6) (_x4 : p false 0 4) (_x17 : p false 3 5) (_x34 : p true 2 4) (_x42 : p true 5 6) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 2 3 := fun t => c623 h _x27 _x23 t _x37 _x40 _x42
  have h1 : ¬ p true 3 6 := fun t => c651 h _x27 _x23 _x35 _x40 _x37 t
  have h2 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h0)
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h1)
  have h4 : ¬ p false 1 5 := fun t => c62 h _x4 _x1 t _x17 h2 _x13
  have h5 : ¬ p false 1 6 := fun t => c182 h _x4 _x1 t h3 h2 _x13
  have h6 : p true 1 5 := Classical.byContradiction (fun t => c10 h h4 t)
  have h7 : p true 1 6 := Classical.byContradiction (fun t => c11 h h5 t)
  exact c447 h _x27 _x23 _x34 _x40 h6 h7
theorem c14845 (_x12 : p false 2 3) (_x13 : p false 2 4) (_x1 : p false 0 1) (_x27 : p true 0 6) (_x25 : ¬ p true 0 4) (_x17 : p false 3 5) (_x34 : p true 2 4) (_x42 : p true 5 6) (_x24 : ¬ p true 0 3) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h1 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h2 : ¬ p false 0 2 := fun t => c4881 h h0 h1 _x1 t
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c2 h h2 t)
  have h4 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h5 : ¬ p false 2 5 := fun t => c48 h h1 _x1 h4 _x13 t _x17
  have h6 : p true 2 5 := Classical.byContradiction (fun t => c14 h h5 t)
  have h7 : ¬ p true 4 5 := fun t => c14844 h t h6 _x13 h3 _x1 _x27 h0 _x17 _x34 _x42 _x37
  have h8 : ¬ p true 3 5 := fun t => c635 h _x27 h3 _x34 _x37 t _x42
  have h9 : ¬ p false 1 5 := fun t => c62 h h0 _x1 t _x17 _x12 _x13
  have h10 : ¬ p false 0 5 := fun t => c46 h t _x1 h4 _x13 _x12 _x17
  have h11 : p true 1 5 := Classical.byContradiction (fun t => c10 h h9 t)
  have h12 : p true 0 5 := Classical.byContradiction (fun t => c5 h h10 t)
  have h13 : ¬ p true 3 6 := fun t => c757 h h11 _x28 _x34 _x37 t _x42
  have h14 : ¬ p true 4 6 := fun t => c491 h _x27 h12 h11 _x28 _x34 t
  exact c1649 h _x24 _x29 h8 h13 _x25 _x30 h7 h14
theorem c14846 (_x41 : ¬ p true 4 6) (_x40 : ¬ p true 4 5) (_x13 : p false 2 4) (_x38 : ¬ p true 3 5) (_x1 : p false 0 1) (_x27 : p true 0 6) (_x25 : ¬ p true 0 4) (_x17 : p false 3 5) (_x34 : p true 2 4) (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h2 : ¬ p true 0 3 := fun t => c14780 h t _x30 _x29 _x7
  have h3 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h2)
  have h4 : ¬ p false 2 5 := fun t => c48 h h3 _x1 h1 _x13 t _x17
  have h5 : p true 2 5 := Classical.byContradiction (fun t => c14 h h4 t)
  have h6 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h7 : ¬ p false 0 2 := fun t => c4881 h h6 h3 _x1 t
  have h8 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h9 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h10 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h11 : p true 3 6 := Classical.byContradiction (fun t => c1649 h h2 _x29 _x38 t _x25 _x30 _x40 _x41)
  have h12 : ¬ p false 5 6 := fun t => c524 h h3 _x1 h1 h10 t _x17
  have h13 : ¬ p false 1 6 := fun t => c544 h h3 _x1 t h10 h0 _x17
  have h14 : ¬ p true 0 5 := fun t => c733 h _x27 t h5 _x34 h8 h11
  have h15 : ¬ p false 0 5 := fun t => c14813 h t h13 h12 h10 h0 h7 h4 _x17 _x1 _x13 h1 h9 _x7
  exact c5 h h15 h14
theorem c14847 (_x20 : p false 4 6) (_x5 : p false 0 5) (_x19 : p false 4 5) (_x13 : p false 2 4) (_x2 : ¬ p false 0 2) (_x1 : p false 0 1) (_x17 : p false 3 5) (_x3 : p false 0 3) (_x9 : p false 1 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 2 5 := fun t => c48 h _x3 _x1 _x9 _x13 t _x17
  have h1 : ¬ p false 5 6 := fun t => c524 h _x3 _x1 _x9 _x20 t _x17
  have h2 : ¬ p false 1 6 := fun t => c544 h _x3 _x1 t _x20 _x19 _x17
  exact c14813 h _x5 h2 h1 _x20 _x19 _x2 h0 _x17 _x1 _x13 _x9 _x8 _x7
theorem c14848 (_x13 : p false 2 4) (_x27 : p true 0 6) (_x25 : ¬ p true 0 4) (_x17 : p false 3 5) (_x42 : p true 5 6) (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c14840 h t _x42 _x30 _x29 _x7)
  have h2 : ¬ p true 0 3 := fun t => c14780 h t _x30 _x29 _x7
  have h3 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h2)
  have h4 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h5 : ¬ p true 0 1 := fun t => c14843 h t _x27 _x25 _x17 _x42 _x30 _x29 _x7
  have h6 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h5)
  have h7 : ¬ p false 0 2 := fun t => c4881 h h4 h3 h6 t
  have h8 : p true 0 2 := Classical.byContradiction (fun t => c2 h h7 t)
  have h9 : ¬ p true 3 5 := fun t => c635 h _x27 h8 h1 h0 t _x42
  have h10 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h11 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h12 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h13 : ¬ p false 2 5 := fun t => c48 h h3 h6 h10 _x13 t _x17
  have h14 : p true 2 5 := Classical.byContradiction (fun t => c14 h h13 t)
  have h15 : ¬ p true 4 5 := fun t => c14844 h t h14 _x13 h8 h6 _x27 h4 _x17 h1 _x42 h0
  have h16 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h15)
  have h17 : ¬ p false 2 3 := fun t => c14845 h t _x13 h6 _x27 _x25 _x17 h1 _x42 h2 _x30 h0 _x29 h12
  have h18 : p true 2 3 := Classical.byContradiction (fun t => c12 h h17 t)
  have h19 : p true 4 6 := Classical.byContradiction (fun t => c14846 h t h15 _x13 h9 h6 _x27 _x25 _x17 h1 _x30 _x29 _x7)
  have h20 : ¬ p true 0 5 := fun t => c731 h _x27 t h14 h18 h0 h19
  have h21 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h20)
  have h22 : ¬ p false 4 6 := fun t => c14847 h t h21 h16 _x13 h7 h6 _x17 h3 h10 h11 _x7
  have h23 : ¬ p false 1 6 := fun t => c14817 h t h17 h21 h22 h16 h7 h4 h13 _x17 h3 h10 _x7
  have h24 : p false 0 6 := Classical.byContradiction (fun t => c14815 h t h23 h17 h22 h16 h7 h13 h6 h3 h10 _x7)
  have h25 : ¬ p true 2 6 := fun t => c14816 h h23 t h17 h22 h16 h4 h13 _x17 h6 _x30 _x29 _x7
  have h26 : ¬ p false 2 6 := fun t => c230 h h24 h3 h11 h10 _x13 t
  exact c15 h h26 h25
theorem c14849 (_x26 : p true 0 5) (_x15 : ¬ p false 2 6) (_x20 : p false 4 6) (_x40 : p true 4 5) (_x1 : p false 0 1) (_x27 : p true 0 6) (_x4 : p false 0 4) (_x17 : p false 3 5) (_x34 : p true 2 4) (_x3 : p false 0 3) (_x9 : p false 1 4) (_x37 : p true 3 4) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h1 : ¬ p false 5 6 := fun t => c524 h _x3 _x1 _x9 _x20 t _x17
  have h2 : ¬ p false 0 2 := fun t => c4881 h _x4 _x3 _x1 t
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c2 h h2 t)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : ¬ p true 3 6 := fun t => c659 h _x26 h3 h0 t _x37 _x40
  have h6 : ¬ p true 1 6 := fun t => c501 h _x27 _x26 _x40 _x34 h4 t
  have h7 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h5)
  have h8 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h6)
  have h9 : ¬ p false 1 5 := fun t => c528 h _x4 _x1 t _x17 h7 _x20
  have h10 : ¬ p false 0 5 := fun t => c522 h t _x1 _x9 _x20 h7 _x17
  exact c13953 h h1 _x1 _x7 _x3 h2 _x20 h8 h10 h9 _x15
theorem c14850 (_x20 : p false 4 6) (_x12 : p false 2 3) (_x40 : p true 4 5) (_x13 : ¬ p false 2 4) (_x1 : p false 0 1) (_x27 : p true 0 6) (_x4 : p false 0 4) (_x17 : p false 3 5) (_x34 : p true 2 4) (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p true 0 3 := fun t => c14780 h t _x30 _x29 _x7
  have h1 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h0)
  have h2 : ¬ p false 0 2 := fun t => c4881 h _x4 h1 _x1 t
  have h3 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h4 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h6 : ¬ p false 5 6 := fun t => c524 h h1 _x1 h3 _x20 t _x17
  have h7 : ¬ p false 2 6 := fun t => c174 h h1 _x1 h3 _x20 t _x12
  have h8 : ¬ p true 0 5 := fun t => c14849 h t h7 _x20 _x40 _x1 _x27 _x4 _x17 _x34 h1 h3 h4 _x7
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h8)
  have h10 : ¬ p false 2 5 := fun t => c132 h h9 _x4 h3 h5 _x12 t
  have h11 : ¬ p false 0 6 := fun t => c614 h t h9 _x17 h5 h3 _x20
  have h12 : ¬ p false 1 6 := fun t => c606 h h9 _x4 _x20 t h5 _x17
  have h13 : ¬ p false 3 6 := fun t => c522 h h9 _x1 h3 _x20 t _x17
  exact c1575 h h2 _x7 _x13 h10 h11 h12 h13 h6
theorem c14851 (_x40 : p true 4 5) (_x13 : ¬ p false 2 4) (_x22 : ¬ p true 0 1) (_x27 : p true 0 6) (_x4 : p false 0 4) (_x17 : p false 3 5) (_x42 : p true 5 6) (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c14840 h t _x42 _x30 _x29 _x7)
  have h2 : ¬ p true 0 3 := fun t => c14780 h t _x30 _x29 _x7
  have h3 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h2)
  have h4 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h5 : ¬ p false 0 2 := fun t => c4881 h _x4 h3 h4 t
  have h6 : p true 0 2 := Classical.byContradiction (fun t => c2 h h5 t)
  have h7 : ¬ p true 3 5 := fun t => c635 h _x27 h6 h1 h0 t _x42
  have h8 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h9 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h10 : ¬ p true 2 3 := fun t => c623 h _x27 h6 t h0 _x40 _x42
  have h11 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h10)
  have h12 : ¬ p false 4 6 := fun t => c14850 h t h11 _x40 _x13 h4 _x27 _x4 _x17 h1 _x30 _x29 _x7
  have h13 : p true 4 6 := Classical.byContradiction (fun t => c20 h h12 t)
  have h14 : ¬ p true 1 5 := fun t => c435 h _x27 h6 h9 t _x40 h13
  have h15 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h14)
  have h16 : ¬ p false 2 5 := fun t => c120 h _x4 h3 h11 t h15 h8
  have h17 : p true 2 5 := Classical.byContradiction (fun t => c14 h h16 t)
  have h18 : ¬ p true 3 6 := fun t => c651 h _x27 h6 h17 _x40 h0 t
  have h19 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h18)
  have h20 : ¬ p true 0 5 := fun t => c8595 h h2 _x22 _x27 _x30 h7 _x40 h18 h1 h10 h14 t
  have h21 : ¬ p false 0 6 := fun t => c590 h t _x4 h8 h15 _x17 h19
  have h22 : ¬ p false 5 6 := fun t => c584 h _x4 h3 h19 t h15 h8
  have h23 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h20)
  have h24 : p false 1 6 := Classical.byContradiction (fun t => c1574 h h5 _x7 _x13 h16 h21 t h12 h22)
  exact c592 h h23 _x4 h8 h24 h19 _x17
theorem c14852 (_x26 : p true 0 5) (_x41 : p true 4 6) (_x14 : ¬ p false 2 5) (_x19 : p false 4 5) (_x13 : ¬ p false 2 4) (_x1 : p false 0 1) (_x27 : p true 0 6) (_x4 : p false 0 4) (_x17 : p false 3 5) (_x34 : p true 2 4) (_x42 : p true 5 6) (_x3 : p false 0 3) (_x9 : p false 1 4) (_x37 : p true 3 4) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 0 2 := fun t => c4881 h _x4 _x3 _x1 t
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c2 h h0 t)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : ¬ p true 1 5 := fun t => c491 h _x27 _x26 t h2 _x34 _x41
  have h4 : ¬ p true 3 6 := fun t => c637 h _x26 h1 _x34 _x37 t _x42
  have h5 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h3)
  have h6 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h4)
  have h7 : ¬ p false 4 6 := fun t => c528 h _x4 _x1 h5 _x17 h6 t
  have h8 : ¬ p false 0 6 := fun t => c590 h t _x4 _x9 h5 _x17 h6
  have h9 : ¬ p false 5 6 := fun t => c584 h _x4 _x3 h6 t h5 _x9
  have h10 : ¬ p false 1 6 := fun t => c540 h _x4 _x1 t h6 _x17 _x19
  exact c1574 h h0 _x7 _x13 _x14 h8 h10 h7 h9
theorem c14853 (_x20 : p false 4 6) (_x5 : p false 0 5) (_x14 : ¬ p false 2 5) (_x19 : p false 4 5) (_x13 : ¬ p false 2 4) (_x2 : ¬ p false 0 2) (_x1 : p false 0 1) (_x17 : p false 3 5) (_x3 : p false 0 3) (_x9 : p false 1 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 5 6 := fun t => c524 h _x3 _x1 _x9 _x20 t _x17
  have h1 : ¬ p false 0 6 := fun t => c506 h t _x1 _x8 _x17 _x19 _x20
  have h2 : ¬ p false 1 6 := fun t => c544 h _x3 _x1 t _x20 _x19 _x17
  have h3 : ¬ p false 3 6 := fun t => c510 h _x5 _x1 _x8 t _x20 _x19
  exact c1575 h _x2 _x7 _x13 _x14 h1 h2 h3 h0
theorem c14854 (_x11 : ¬ p false 1 6) (_x5 : p false 0 5) (_x14 : ¬ p false 2 5) (_x19 : p false 4 5) (_x13 : ¬ p false 2 4) (_x1 : p false 0 1) (_x4 : p false 0 4) (_x17 : p false 3 5) (_x3 : p false 0 3) (_x9 : p false 1 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 0 2 := fun t => c4881 h _x4 _x3 _x1 t
  have h1 : ¬ p false 4 6 := fun t => c14853 h t _x5 _x14 _x19 _x13 h0 _x1 _x17 _x3 _x9 _x8 _x7
  have h2 : p false 5 6 := Classical.byContradiction (fun t => c14053 h _x11 h1 _x9 _x13 _x14 _x19 h0 t _x5 _x8 _x7)
  have h3 : ¬ p false 0 6 := fun t => c586 h t _x4 _x9 _x8 _x17 h2
  have h4 : ¬ p false 3 6 := fun t => c520 h _x3 _x1 _x9 _x19 h2 t
  exact c1576 h h0 _x7 _x13 _x14 h3 _x11 h4 h1
theorem c14855 (_x5 : p false 0 5) (_x14 : ¬ p false 2 5) (_x19 : p false 4 5) (_x13 : ¬ p false 2 4) (_x1 : p false 0 1) (_x4 : p false 0 4) (_x17 : p false 3 5) (_x3 : p false 0 3) (_x9 : p false 1 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 0 2 := fun t => c4881 h _x4 _x3 _x1 t
  have h1 : ¬ p false 4 6 := fun t => c14853 h t _x5 _x14 _x19 _x13 h0 _x1 _x17 _x3 _x9 _x8 _x7
  have h2 : p false 1 6 := Classical.byContradiction (fun t => c14854 h t _x5 _x14 _x19 _x13 _x1 _x4 _x17 _x3 _x9 _x8 _x7)
  have h3 : ¬ p false 5 6 := fun t => c576 h _x4 _x3 _x17 t h2 _x9
  have h4 : ¬ p false 3 6 := fun t => c540 h _x4 _x1 h2 t _x17 _x19
  have h5 : ¬ p false 0 6 := fun t => c574 h t _x3 _x17 _x19 _x9 h2
  exact c1573 h h0 _x7 _x13 _x14 h5 h4 h1 h3
theorem c14856 (_x14 : ¬ p false 2 5) (_x27 : p true 0 6) (_x25 : ¬ p true 0 4) (_x17 : p false 3 5) (_x42 : p true 5 6) (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h1 : ¬ p true 0 1 := fun t => c14843 h t _x27 _x25 _x17 _x42 _x30 _x29 _x7
  have h2 : ¬ p false 2 4 := fun t => c14848 h t _x27 _x25 _x17 _x42 _x30 _x29 _x7
  have h3 : ¬ p true 4 5 := fun t => c14851 h t h2 h1 _x27 h0 _x17 _x42 _x30 _x29 _x7
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h3)
  have h5 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c14840 h t _x42 _x30 _x29 _x7)
  have h7 : ¬ p true 0 3 := fun t => c14780 h t _x30 _x29 _x7
  have h8 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h7)
  have h9 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h1)
  have h10 : ¬ p false 0 2 := fun t => c4881 h h0 h8 h9 t
  have h11 : p true 0 2 := Classical.byContradiction (fun t => c2 h h10 t)
  have h12 : ¬ p true 3 5 := fun t => c635 h _x27 h11 h6 h5 t _x42
  have h13 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h14 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h15 : ¬ p false 0 5 := fun t => c14855 h t _x14 h4 h2 h9 h0 _x17 h8 h13 h14 _x7
  have h16 : p true 0 5 := Classical.byContradiction (fun t => c5 h h15 t)
  have h17 : ¬ p true 3 6 := fun t => c637 h h16 h11 h6 h5 t _x42
  have h18 : ¬ p true 4 6 := fun t => c14852 h h16 t _x14 h4 h2 h9 _x27 h0 _x17 h6 _x42 h8 h13 h5 _x7
  exact c1649 h h7 _x29 h12 h17 _x25 _x30 h3 h18
theorem c14857 (_x41 : ¬ p true 4 6) (_x27 : p true 0 6) (_x25 : ¬ p true 0 4) (_x17 : p false 3 5) (_x42 : p true 5 6) (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p true 0 1 := fun t => c14843 h t _x27 _x25 _x17 _x42 _x30 _x29 _x7
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h0)
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h3 : ¬ p false 2 4 := fun t => c14848 h t _x27 _x25 _x17 _x42 _x30 _x29 _x7
  have h4 : ¬ p true 4 5 := fun t => c14851 h t h3 h0 _x27 h2 _x17 _x42 _x30 _x29 _x7
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h4)
  have h6 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h7 : ¬ p true 0 3 := fun t => c14780 h t _x30 _x29 _x7
  have h8 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h7)
  have h9 : p false 2 5 := Classical.byContradiction (fun t => c14856 h t _x27 _x25 _x17 _x42 _x30 _x29 _x7)
  have h10 : ¬ p false 2 3 := fun t => c54 h h8 h1 h6 h5 h9 t
  have h11 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h12 : p true 2 4 := Classical.byContradiction (fun t => c14840 h t _x42 _x30 _x29 _x7)
  have h13 : ¬ p false 0 2 := fun t => c4881 h h2 h8 h1 t
  have h14 : p true 0 2 := Classical.byContradiction (fun t => c2 h h13 t)
  have h15 : ¬ p true 3 5 := fun t => c635 h _x27 h14 h12 h11 t _x42
  have h16 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h17 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h18 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h19 : p true 3 6 := Classical.byContradiction (fun t => c1649 h h7 _x29 h15 t _x25 _x30 h4 _x41)
  have h20 : ¬ p false 5 6 := fun t => c524 h h8 h1 h6 h18 t _x17
  have h21 : ¬ p false 0 6 := fun t => c506 h t h1 h16 _x17 h5 h18
  have h22 : ¬ p false 1 6 := fun t => c544 h h8 h1 t h18 h5 _x17
  have h23 : ¬ p true 1 5 := fun t => c757 h t h17 h12 h11 h19 _x42
  have h24 : p false 3 6 := Classical.byContradiction (fun t => c1585 h h13 _x7 h10 h3 h21 h22 t h20)
  have h25 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h23)
  exact c528 h h2 h1 h25 _x17 h24 h18
theorem c14858 (_x20 : p false 4 6) (_x5 : p false 0 5) (_x12 : ¬ p false 2 3) (_x19 : p false 4 5) (_x13 : ¬ p false 2 4) (_x2 : ¬ p false 0 2) (_x1 : p false 0 1) (_x17 : p false 3 5) (_x3 : p false 0 3) (_x9 : p false 1 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 5 6 := fun t => c524 h _x3 _x1 _x9 _x20 t _x17
  have h1 : ¬ p false 0 6 := fun t => c506 h t _x1 _x8 _x17 _x19 _x20
  have h2 : ¬ p false 1 6 := fun t => c544 h _x3 _x1 t _x20 _x19 _x17
  have h3 : ¬ p false 3 6 := fun t => c510 h _x5 _x1 _x8 t _x20 _x19
  exact c1585 h _x2 _x7 _x12 _x13 h1 h2 h3 h0
theorem c14859 (_x6 : ¬ p false 0 6) (_x11 : ¬ p false 1 6) (_x20 : ¬ p false 4 6) (_x10 : p false 1 5) (_x12 : ¬ p false 2 3) (_x13 : ¬ p false 2 4) (_x2 : ¬ p false 0 2) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x9 : p false 1 4) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 3 6 := Classical.byContradiction (fun t => c1586 h _x2 _x7 _x12 _x13 _x6 _x11 t _x20)
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c1584 h _x2 _x7 _x12 _x13 _x6 _x11 _x20 t)
  exact c584 h _x4 _x3 h0 h1 _x10 _x9
theorem c14860 (_x11 : ¬ p false 1 6) (_x20 : ¬ p false 4 6) (_x10 : p false 1 5) (_x12 : ¬ p false 2 3) (_x19 : p false 4 5) (_x13 : ¬ p false 2 4) (_x1 : p false 0 1) (_x4 : p false 0 4) (_x17 : p false 3 5) (_x3 : p false 0 3) (_x9 : p false 1 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 0 2 := fun t => c4881 h _x4 _x3 _x1 t
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c14859 h t _x11 _x20 _x10 _x12 _x13 h0 _x4 _x3 _x9 _x7)
  have h2 : ¬ p false 5 6 := fun t => c586 h h1 _x4 _x9 _x8 _x17 t
  have h3 : ¬ p false 3 6 := fun t => c518 h h1 _x1 _x9 _x19 _x17 t
  exact c1582 h h0 _x7 _x12 _x13 _x11 h3 _x20 h2
theorem c14861 (_x27 : p true 0 6) (_x25 : ¬ p true 0 4) (_x17 : p false 3 5) (_x42 : p true 5 6) (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h1 : ¬ p true 0 3 := fun t => c14780 h t _x30 _x29 _x7
  have h2 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h1)
  have h3 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h4 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h7 : ¬ p true 0 1 := fun t => c14843 h t _x27 _x25 _x17 _x42 _x30 _x29 _x7
  have h8 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h7)
  have h9 : ¬ p false 0 2 := fun t => c4881 h h0 h2 h8 t
  have h10 : p true 0 2 := Classical.byContradiction (fun t => c2 h h9 t)
  have h11 : ¬ p false 2 4 := fun t => c14848 h t _x27 _x25 _x17 _x42 _x30 _x29 _x7
  have h12 : ¬ p true 4 5 := fun t => c14851 h t h11 h7 _x27 h0 _x17 _x42 _x30 _x29 _x7
  have h13 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h12)
  have h14 : p false 2 5 := Classical.byContradiction (fun t => c14856 h t _x27 _x25 _x17 _x42 _x30 _x29 _x7)
  have h15 : ¬ p false 2 3 := fun t => c54 h h2 h8 h3 h13 h14 t
  have h16 : p true 2 3 := Classical.byContradiction (fun t => c12 h h15 t)
  have h17 : p true 4 6 := Classical.byContradiction (fun t => c14857 h t _x27 _x25 _x17 _x42 _x30 _x29 _x7)
  have h18 : ¬ p true 0 5 := fun t => c625 h t h10 h16 h4 h17 _x42
  have h19 : ¬ p true 1 5 := fun t => c745 h t h6 h16 h4 h17 _x42
  have h20 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h18)
  have h21 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h19)
  have h22 : ¬ p false 4 6 := fun t => c14858 h t h20 h15 h13 h11 h9 h8 _x17 h2 h3 h5 _x7
  have h23 : p false 1 6 := Classical.byContradiction (fun t => c14860 h t h22 h21 h15 h13 h11 h8 h0 _x17 h2 h3 h5 _x7)
  have h24 : ¬ p false 5 6 := fun t => c576 h h0 h2 _x17 t h23 h3
  have h25 : ¬ p false 3 6 := fun t => c540 h h0 h8 h23 t _x17 h13
  have h26 : ¬ p false 0 6 := fun t => c574 h t h2 _x17 h13 h3 h23
  exact c1583 h h9 _x7 h15 h11 h26 h25 h22 h24
theorem c14862 (_x12 : p false 2 3) (_x23 : p true 0 2) (_x13 : p false 2 4) (_x40 : p true 4 5) (_x20 : p false 4 6) (_x6 : p false 0 6) (_x34 : p true 2 4) (_x42 : p true 5 6) (_x3 : p false 0 3) (_x9 : p false 1 4) (_x8 : p false 1 3) : False := by
  have h0 : ¬ p false 0 1 := fun t => c154 h _x6 t _x8 _x12 _x13 _x20
  have h1 : ¬ p false 1 6 := fun t => c238 h _x6 _x3 _x12 _x13 _x9 t
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h h0 t)
  have h3 : p true 1 6 := Classical.byContradiction (fun t => c11 h h1 t)
  exact c429 h _x23 h2 h3 _x42 _x40 _x34
theorem c14863 (_x13 : p false 2 4) (_x40 : p true 4 5) (_x5 : ¬ p false 0 5) (_x10 : ¬ p false 1 5) (_x21 : ¬ p false 5 6) (_x20 : p false 4 6) (_x6 : p false 0 6) (_x42 : p true 5 6) (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 2 4 := Classical.byContradiction (fun t => c14840 h t _x42 _x30 _x29 _x7)
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h4 : ¬ p true 3 6 := fun t => c757 h h3 h2 h0 h1 t _x42
  have h5 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h4)
  have h6 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h7 : ¬ p true 0 3 := fun t => c14780 h t _x30 _x29 _x7
  have h8 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h7)
  have h9 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h10 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h11 : ¬ p false 2 6 := fun t => c230 h _x6 h8 h10 h9 _x13 t
  have h12 : ¬ p false 0 2 := fun t => c210 h _x6 t _x13 h9 h10 h5
  have h13 : p true 0 2 := Classical.byContradiction (fun t => c2 h h12 t)
  have h14 : ¬ p false 2 3 := fun t => c14862 h t h13 _x13 _x40 _x20 _x6 h0 _x42 h8 h9 h10
  have h15 : p true 2 3 := Classical.byContradiction (fun t => c12 h h14 t)
  have h16 : ¬ p false 0 1 := fun t => c12443 h _x21 h14 h9 h11 _x5 h5 h12 _x10 t _x7 _x6
  have h17 : ¬ p true 0 1 := fun t => c23 h h6 t h2 h15 h1 _x40
  exact c1 h h16 h17
theorem c14864 (_x12 : p false 2 3) (_x13 : ¬ p false 2 4) (_x40 : p true 4 5) (_x18 : p false 3 6) (_x10 : ¬ p false 1 5) (_x20 : p false 4 6) (_x6 : p false 0 6) (_x4 : p false 0 4) (_x17 : p false 3 5) (_x34 : p true 2 4) (_x42 : p true 5 6) (_x9 : p false 1 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 0 5 := fun t => c614 h _x6 t _x17 _x8 _x9 _x20
  have h1 : ¬ p false 5 6 := fun t => c586 h _x6 _x4 _x9 _x8 _x17 t
  have h2 : ¬ p false 2 6 := fun t => c252 h _x6 _x4 _x9 _x8 _x12 t
  have h3 : ¬ p false 0 2 := fun t => c202 h _x6 t _x12 _x8 _x9 _x20
  have h4 : ¬ p false 0 1 := fun t => c12441 h h1 _x13 _x9 h2 h0 _x18 h3 _x10 t _x7 _x6
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c1524 h h3 _x7 _x13 h2 h0 _x10 t h1)
  have h6 : p true 0 2 := Classical.byContradiction (fun t => c2 h h3 t)
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c1 h h4 t)
  have h8 : ¬ p false 1 6 := fun t => c604 h _x6 _x4 h5 _x17 _x8 t
  have h9 : ¬ p true 1 6 := fun t => c429 h h6 h7 t _x42 _x40 _x34
  exact c11 h h8 h9
theorem c14865 (_x40 : p true 4 5) (_x25 : ¬ p true 0 4) (_x17 : p false 3 5) (_x42 : p true 5 6) (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 2 4 := Classical.byContradiction (fun t => c14840 h t _x42 _x30 _x29 _x7)
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : ¬ p true 0 6 := fun t => c14861 h t _x25 _x17 _x42 _x30 _x29 _x7
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h3)
  have h5 : ¬ p true 0 3 := fun t => c14780 h t _x30 _x29 _x7
  have h6 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h5)
  have h7 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h8 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 h3)
  have h9 : ¬ p false 1 5 := fun t => c570 h h4 h6 _x17 t h7 h8
  have h10 : p true 1 5 := Classical.byContradiction (fun t => c10 h h9 t)
  have h11 : ¬ p true 3 6 := fun t => c757 h h10 h2 h0 h1 t _x42
  have h12 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h11)
  have h13 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h14 : ¬ p false 0 5 := fun t => c614 h h4 t _x17 h13 h7 h8
  have h15 : p true 0 5 := Classical.byContradiction (fun t => c5 h h14 t)
  have h16 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h17 : ¬ p false 5 6 := fun t => c586 h h4 h16 h7 h13 _x17 t
  have h18 : ¬ p false 2 4 := fun t => c14863 h t _x40 h14 h9 h17 h8 h4 _x42 _x30 _x29 _x7
  have h19 : ¬ p false 2 3 := fun t => c14864 h t h18 _x40 h12 h9 h8 h4 h16 _x17 h0 _x42 h7 h13 _x7
  have h20 : p true 2 3 := Classical.byContradiction (fun t => c12 h h19 t)
  have h21 : ¬ p true 1 6 := fun t => c743 h t h2 h20 h1 _x40 _x42
  have h22 : ¬ p true 0 1 := fun t => c23 h h15 t h2 h20 h1 _x40
  have h23 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h21)
  have h24 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h22)
  have h25 : ¬ p false 4 5 := fun t => c544 h h6 h24 h23 h8 t _x17
  have h26 : ¬ p false 0 2 := fun t => c4881 h h16 h6 h24 t
  exact c1534 h h26 _x7 h19 h18 h14 h9 h25 h17
theorem c14866 (_x25 : ¬ p true 0 4) (_x17 : p false 3 5) (_x42 : p true 5 6) (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 2 4 := Classical.byContradiction (fun t => c14840 h t _x42 _x30 _x29 _x7)
  have h1 : ¬ p true 0 3 := fun t => c14780 h t _x30 _x29 _x7
  have h2 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h1)
  have h3 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h4 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h7 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h8 : ¬ p true 0 6 := fun t => c14861 h t _x25 _x17 _x42 _x30 _x29 _x7
  have h9 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h8)
  have h10 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 h8)
  have h11 : ¬ p false 1 5 := fun t => c570 h h9 h2 _x17 t h3 h10
  have h12 : ¬ p false 0 5 := fun t => c614 h h9 t _x17 h5 h3 h10
  have h13 : p true 1 5 := Classical.byContradiction (fun t => c10 h h11 t)
  have h14 : p true 0 5 := Classical.byContradiction (fun t => c5 h h12 t)
  have h15 : ¬ p true 3 6 := fun t => c757 h h13 h6 h0 h4 t _x42
  have h16 : ¬ p true 4 5 := fun t => c14865 h t _x25 _x17 _x42 _x30 _x29 _x7
  have h17 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h16)
  have h18 : ¬ p false 1 6 := fun t => c604 h h9 h7 h17 _x17 h5 t
  have h19 : p true 1 6 := Classical.byContradiction (fun t => c11 h h18 t)
  have h20 : ¬ p true 4 6 := fun t => c13334 h h6 h19 h0 t _x42 h13 h14 h4
  have h21 : ¬ p true 3 5 := fun t => c755 h h19 h6 h0 h4 t _x42
  exact c1649 h h1 _x29 h21 h15 _x25 _x30 h16 h20
theorem c14867 (_x13 : p false 2 4) (_x27 : p true 0 6) (_x40 : p true 4 5) (_x25 : p true 0 4) (_x17 : p false 3 5) (_x34 : p true 2 4) (_x42 : p true 5 6) (_x24 : ¬ p true 0 3) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 0 1 := fun t => c383 h _x27 t _x28 _x34 _x40 _x42
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h0)
  have h2 : ¬ p true 1 5 := fun t => c475 h _x27 _x25 _x34 _x28 t _x42
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h2)
  have h4 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h5 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h6 : ¬ p false 0 2 := fun t => c92 h h4 t _x13 h5 h3 _x17
  have h7 : ¬ p false 2 5 := fun t => c48 h h4 h1 h5 _x13 t _x17
  have h8 : p true 0 2 := Classical.byContradiction (fun t => c2 h h6 t)
  have h9 : p true 2 5 := Classical.byContradiction (fun t => c14 h h7 t)
  have h10 : ¬ p true 3 5 := fun t => c635 h _x27 h8 _x34 _x37 t _x42
  have h11 : ¬ p true 2 3 := fun t => c623 h _x27 h8 t _x37 _x40 _x42
  have h12 : ¬ p true 1 6 := fun t => c441 h _x25 h8 _x28 t _x42 _x40
  have h13 : ¬ p true 3 6 := fun t => c655 h _x25 h8 h9 _x42 t _x37
  exact c1244 h h0 _x30 h2 h12 _x24 h11 h10 h13
theorem c14868 (_x20 : p false 4 6) (_x2 : p false 0 2) (_x12 : p false 2 3) (_x4 : ¬ p false 0 4) (_x13 : ¬ p false 2 4) (_x1 : p false 0 1) (_x10 : p false 1 5) (_x27 : p true 0 6) (_x17 : p false 3 5) (_x34 : p true 2 4) (_x3 : p false 0 3) (_x9 : p false 1 4) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p false 4 5 := fun t => c56 h _x2 _x1 _x9 t _x17 _x12
  have h1 : ¬ p false 5 6 := fun t => c524 h _x3 _x1 _x9 _x20 t _x17
  have h2 : ¬ p false 0 6 := fun t => c570 h t _x3 _x17 _x10 _x9 _x20
  have h3 : ¬ p false 2 6 := fun t => c846 h _x10 _x9 _x20 t _x12 _x17
  have h4 : ¬ p false 3 6 := fun t => c176 h _x2 _x1 _x9 _x20 t _x12
  have h5 : p false 3 4 := Classical.byContradiction (fun t => c1818 h _x4 _x13 t h0 h2 h3 h4 h1)
  have h6 : p true 3 6 := Classical.byContradiction (fun t => c18 h h4 t)
  have h7 : ¬ p false 2 5 := fun t => c52 h _x2 _x1 _x9 h5 _x17 t
  have h8 : ¬ p false 0 5 := fun t => c86 h t _x2 _x12 h5 _x9 _x10
  have h9 : p true 2 5 := Classical.byContradiction (fun t => c14 h h7 t)
  have h10 : p true 0 5 := Classical.byContradiction (fun t => c5 h h8 t)
  exact c733 h _x27 h10 h9 _x34 _x37 h6
theorem c14869 (_x26 : p true 0 5) (_x2 : p false 0 2) (_x12 : p false 2 3) (_x4 : ¬ p false 0 4) (_x27 : p true 0 6) (_x40 : p true 4 5) (_x25 : p true 0 4) (_x17 : p false 3 5) (_x34 : p true 2 4) (_x42 : p true 5 6) (_x24 : ¬ p true 0 3) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 0 1 := fun t => c383 h _x27 t _x28 _x34 _x40 _x42
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h0)
  have h2 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h3 : ¬ p false 4 5 := fun t => c56 h _x2 h1 h2 t _x17 _x12
  have h4 : ¬ p false 2 4 := fun t => c14867 h t _x27 _x40 _x25 _x17 _x34 _x42 _x24 _x30 _x37 _x28
  have h5 : ¬ p true 1 5 := fun t => c475 h _x27 _x25 _x34 _x28 t _x42
  have h6 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h5)
  have h7 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h8 : ¬ p true 1 6 := fun t => c477 h _x26 _x25 _x34 _x28 t _x42
  have h9 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h8)
  have h10 : ¬ p false 0 6 := fun t => c326 h t _x2 _x12 _x17 h6 h9
  have h11 : ¬ p false 5 6 := fun t => c308 h _x2 h1 h9 t _x17 _x12
  have h12 : ¬ p false 2 6 := fun t => c340 h h7 _x2 t h9 h6 _x17
  have h13 : p true 2 6 := Classical.byContradiction (fun t => c15 h h12 t)
  have h14 : ¬ p true 2 3 := fun t => c717 h _x26 _x25 _x37 t h13 _x42
  have h15 : ¬ p true 2 5 := fun t => c14820 h h13 _x40 _x26 h14 _x27 _x25 t h0 _x24 _x30 _x37 _x28
  have h16 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h15)
  have h17 : ¬ p false 3 6 := fun t => c332 h h7 _x2 h16 h6 h9 t
  have h18 : ¬ p false 3 4 := fun t => c52 h _x2 h1 h2 t _x17 h16
  exact c1818 h _x4 h4 h18 h3 h10 h12 h17 h11
theorem c14870 (_x18 : p false 3 6) (_x6 : ¬ p false 0 6) (_x14 : p false 2 5) (_x11 : ¬ p false 1 6) (_x16 : ¬ p false 3 4) (_x5 : p false 0 5) (_x19 : ¬ p false 4 5) (_x2 : p false 0 2) (_x12 : p false 2 3) (_x4 : ¬ p false 0 4) (_x13 : ¬ p false 2 4) (_x1 : p false 0 1) (_x10 : p false 1 5) (_x8 : p false 1 3) : False := by
  have h0 : ¬ p false 2 6 := fun t => c282 h _x5 _x1 _x8 _x18 t _x14
  have h1 : ¬ p false 5 6 := fun t => c296 h _x2 _x1 _x10 t _x18 _x12
  exact c1820 h _x4 _x13 _x16 _x19 _x6 _x11 h0 h1
theorem c14871 (_x6 : ¬ p false 0 6) (_x14 : p false 2 5) (_x11 : ¬ p false 1 6) (_x16 : ¬ p false 3 4) (_x5 : p false 0 5) (_x19 : ¬ p false 4 5) (_x2 : p false 0 2) (_x12 : p false 2 3) (_x4 : ¬ p false 0 4) (_x13 : ¬ p false 2 4) (_x1 : p false 0 1) (_x10 : p false 1 5) (_x17 : p false 3 5) (_x8 : p false 1 3) : False := by
  have h0 : ¬ p false 3 6 := fun t => c14870 h t _x6 _x14 _x11 _x16 _x5 _x19 _x2 _x12 _x4 _x13 _x1 _x10 _x8
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c1821 h _x4 _x13 _x16 _x19 _x6 _x11 t h0)
  have h2 : p false 5 6 := Classical.byContradiction (fun t => c1819 h _x4 _x13 _x16 _x19 _x6 _x11 h0 t)
  exact c280 h _x2 _x1 _x8 _x17 h2 h1
theorem c14872 (_x11 : ¬ p false 1 6) (_x5 : p false 0 5) (_x41 : p true 4 6) (_x2 : p false 0 2) (_x12 : p false 2 3) (_x4 : ¬ p false 0 4) (_x13 : ¬ p false 2 4) (_x1 : p false 0 1) (_x31 : ¬ p true 1 5) (_x27 : p true 0 6) (_x40 : p true 4 5) (_x25 : p true 0 4) (_x17 : p false 3 5) (_x9 : p false 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h1 : ¬ p false 3 4 := fun t => c86 h _x5 _x2 _x12 t _x9 h0
  have h2 : ¬ p false 4 5 := fun t => c56 h _x2 _x1 _x9 t _x17 _x12
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h5 : ¬ p true 2 5 := fun t => c485 h _x27 _x25 _x40 t _x28 h4
  have h6 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h5)
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c14871 h t h6 _x11 h1 _x5 h2 _x2 _x12 _x4 _x13 _x1 h0 _x17 h3)
  have h8 : ¬ p false 2 6 := fun t => c290 h h7 _x1 h0 _x17 _x12 t
  exact c12543 h h6 _x31 h8 _x9 _x37 _x12 _x4 _x2 h0 _x1 _x41 _x28 _x29 h7
theorem c14873 (_x2 : p false 0 2) (_x12 : p false 2 3) (_x4 : ¬ p false 0 4) (_x27 : p true 0 6) (_x40 : p true 4 5) (_x25 : p true 0 4) (_x17 : p false 3 5) (_x34 : p true 2 4) (_x42 : p true 5 6) (_x24 : ¬ p true 0 3) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p false 2 4 := fun t => c14867 h t _x27 _x40 _x25 _x17 _x34 _x42 _x24 _x30 _x37 _x28
  have h1 : ¬ p true 0 1 := fun t => c383 h _x27 t _x28 _x34 _x40 _x42
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h1)
  have h3 : ¬ p true 1 5 := fun t => c475 h _x27 _x25 _x34 _x28 t _x42
  have h4 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h3)
  have h5 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h6 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h7 : ¬ p false 4 5 := fun t => c56 h _x2 h2 h6 t _x17 _x12
  have h8 : ¬ p false 4 6 := fun t => c14868 h t _x2 _x12 _x4 h0 h2 h4 _x27 _x17 _x34 h5 h6 _x37
  have h9 : p true 4 6 := Classical.byContradiction (fun t => c20 h h8 t)
  have h10 : ¬ p true 0 5 := fun t => c14869 h t _x2 _x12 _x4 _x27 _x40 _x25 _x17 _x34 _x42 _x24 _x30 _x37 _x28
  have h11 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h10)
  have h12 : ¬ p false 3 4 := fun t => c86 h h11 _x2 _x12 t h6 h4
  have h13 : p false 1 6 := Classical.byContradiction (fun t => c14872 h t h11 h9 _x2 _x12 _x4 h0 h2 h3 _x27 _x40 _x25 _x17 h6 _x37 _x29 _x28)
  have h14 : ¬ p false 2 6 := fun t => c298 h h11 h2 h13 t _x12 _x17
  have h15 : ¬ p false 0 6 := fun t => c326 h t _x2 _x12 _x17 h4 h13
  have h16 : ¬ p false 5 6 := fun t => c308 h _x2 h2 h13 t _x17 _x12
  have h17 : ¬ p false 3 6 := fun t => c328 h h11 _x2 _x12 t h13 h4
  exact c1818 h _x4 h0 h12 h7 h15 h14 h17 h16
theorem c14874 (_x12 : p false 2 3) (_x4 : ¬ p false 0 4) (_x27 : p true 0 6) (_x40 : p true 4 5) (_x25 : p true 0 4) (_x17 : p false 3 5) (_x34 : p true 2 4) (_x42 : p true 5 6) (_x24 : ¬ p true 0 3) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p false 2 4 := fun t => c14867 h t _x27 _x40 _x25 _x17 _x34 _x42 _x24 _x30 _x37 _x28
  have h1 : ¬ p true 0 1 := fun t => c383 h _x27 t _x28 _x34 _x40 _x42
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h1)
  have h3 : ¬ p true 1 5 := fun t => c475 h _x27 _x25 _x34 _x28 t _x42
  have h4 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h3)
  have h5 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h6 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h7 : ¬ p false 0 2 := fun t => c14873 h t _x12 _x4 _x27 _x40 _x25 _x17 _x34 _x42 _x24 _x30 _x37 _x29 _x28
  have h8 : p true 0 2 := Classical.byContradiction (fun t => c2 h h7 t)
  have h9 : ¬ p true 3 5 := fun t => c635 h _x27 h8 _x34 _x37 t _x42
  have h10 : ¬ p true 2 3 := fun t => c623 h _x27 h8 t _x37 _x40 _x42
  have h11 : ¬ p true 1 6 := fun t => c441 h _x25 h8 _x28 t _x42 _x40
  have h12 : p true 3 6 := Classical.byContradiction (fun t => c1244 h h1 _x30 h3 h11 _x24 h10 h9 t)
  have h13 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h11)
  have h14 : ¬ p true 0 5 := fun t => c637 h t h8 _x34 _x37 h12 _x42
  have h15 : ¬ p true 2 5 := fun t => c651 h _x27 h8 t _x40 _x37 h12
  have h16 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h14)
  have h17 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h15)
  have h18 : ¬ p false 3 4 := fun t => c14313 h h6 _x40 h12 h17 h2 h5 h16 _x25 _x42 h4 t
  have h19 : ¬ p false 2 6 := fun t => c298 h h16 h2 h13 t _x12 _x17
  have h20 : ¬ p false 3 6 := fun t => c302 h h16 h2 h13 t _x12 h17
  have h21 : ¬ p false 4 5 := fun t => c54 h h5 h2 h6 t h17 _x12
  have h22 : ¬ p false 0 6 := fun t => c358 h t h5 _x12 h17 h4 h13
  have h23 : ¬ p false 5 6 := fun t => c306 h h5 h2 h13 t h17 _x12
  exact c1818 h _x4 h0 h18 h21 h22 h19 h20 h23
theorem c14875 (_x27 : p true 0 6) (_x40 : p true 4 5) (_x17 : p false 3 5) (_x42 : p true 5 6) (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c14866 h t _x17 _x42 _x30 _x29 _x7)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c14840 h t _x42 _x30 _x29 _x7)
  have h2 : ¬ p true 0 3 := fun t => c14780 h t _x30 _x29 _x7
  have h3 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h2)
  have h4 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h5 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h8 : ¬ p true 1 5 := fun t => c475 h _x27 h0 h1 h7 t _x42
  have h9 : ¬ p true 0 1 := fun t => c383 h _x27 t h7 h1 _x40 _x42
  have h10 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h8)
  have h11 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h9)
  have h12 : ¬ p false 2 4 := fun t => c14867 h t _x27 _x40 h0 _x17 h1 _x42 h2 _x30 h5 h7
  have h13 : ¬ p false 0 4 := fun t => c14851 h _x40 h12 h9 _x27 t _x17 _x42 _x30 _x29 _x7
  have h14 : ¬ p false 2 3 := fun t => c14874 h t h13 _x27 _x40 h0 _x17 h1 _x42 h2 _x30 h5 _x29 h7
  have h15 : p true 2 3 := Classical.byContradiction (fun t => c12 h h14 t)
  have h16 : ¬ p true 2 5 := fun t => c715 h _x27 h0 h5 h15 t _x42
  have h17 : ¬ p true 1 6 := fun t => c261 h _x27 h0 h5 h15 h7 t
  have h18 : ¬ p true 0 2 := fun t => c623 h _x27 t h15 h5 _x40 _x42
  have h19 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h16)
  have h20 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h17)
  have h21 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h18)
  have h22 : ¬ p false 0 6 := fun t => c334 h t h21 h19 _x17 h6 h20
  have h23 : ¬ p false 5 6 := fun t => c336 h h3 h21 h19 t h20 h6
  have h24 : ¬ p false 3 6 := fun t => c332 h h3 h21 h19 h10 h20 t
  have h25 : ¬ p false 2 6 := fun t => c300 h h3 h11 h20 t h19 _x17
  have h26 : ¬ p false 3 4 := fun t => c52 h h21 h11 h4 t _x17 h19
  have h27 : ¬ p false 4 5 := fun t => c104 h h3 h21 h19 t h4 h6
  exact c1818 h h13 h12 h26 h27 h22 h25 h24 h23
theorem c14876 (_x40 : p true 4 5) (_x17 : p false 3 5) (_x42 : p true 5 6) (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c14866 h t _x17 _x42 _x30 _x29 _x7)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c14840 h t _x42 _x30 _x29 _x7)
  have h2 : ¬ p true 0 3 := fun t => c14780 h t _x30 _x29 _x7
  have h3 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h2)
  have h4 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h5 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h8 : ¬ p true 0 6 := fun t => c14875 h t _x40 _x17 _x42 _x30 _x29 _x7
  have h9 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h8)
  have h10 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 h8)
  have h11 : ¬ p false 1 5 := fun t => c570 h h9 h3 _x17 t h4 h10
  have h12 : ¬ p false 0 5 := fun t => c614 h h9 t _x17 h6 h4 h10
  have h13 : p true 1 5 := Classical.byContradiction (fun t => c10 h h11 t)
  have h14 : p true 0 5 := Classical.byContradiction (fun t => c5 h h12 t)
  have h15 : ¬ p true 3 6 := fun t => c757 h h13 h7 h1 h5 t _x42
  have h16 : ¬ p true 2 3 := fun t => c141 h h14 h0 h5 t h7 h13
  have h17 : ¬ p true 1 6 := fun t => c477 h h14 h0 h1 h7 t _x42
  have h18 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h15)
  have h19 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h16)
  have h20 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h17)
  have h21 : ¬ p false 0 2 := fun t => c202 h h9 t h19 h6 h4 h10
  have h22 : ¬ p false 4 5 := fun t => c574 h h9 h3 _x17 t h4 h20
  have h23 : p true 0 2 := Classical.byContradiction (fun t => c2 h h21 t)
  have h24 : ¬ p true 3 5 := fun t => c79 h h0 h23 h7 h13 t h5
  have h25 : ¬ p true 4 6 := fun t => c437 h h0 h23 h7 h13 _x42 t
  have h26 : p true 2 6 := Classical.byContradiction (fun t => c1756 h h2 _x29 h16 h24 h8 h17 t h25)
  have h27 : ¬ p true 0 1 := fun t => c393 h h0 t h7 h26 _x42 _x40
  have h28 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h27)
  have h29 : ¬ p false 5 6 := fun t => c524 h h3 h28 h4 h10 t _x17
  exact c9976 h h19 h22 h12 h4 h29 h11 h9 _x7 h21 h3 h28 h18 h10
theorem c14877 (_x12 : p false 2 3) (_x13 : p false 2 4) (_x18 : p false 3 6) (_x22 : p true 0 1) (_x10 : p false 1 5) (_x27 : p true 0 6) (_x40 : ¬ p true 4 5) (_x25 : p true 0 4) (_x17 : p false 3 5) (_x42 : p true 5 6) (_x24 : ¬ p true 0 3) (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h2 : ¬ p false 0 2 := fun t => c92 h h0 t _x13 h1 _x10 _x17
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c2 h h2 t)
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h5 : ¬ p false 0 5 := fun t => c118 h t h0 _x12 _x13 h1 _x10
  have h6 : ¬ p false 2 5 := fun t => c13075 h _x13 _x12 t _x10 _x18 h0 _x17 h1
  have h7 : ¬ p false 1 6 := fun t => c858 h t _x10 h4 _x13 _x12 _x18
  have h8 : p true 0 5 := Classical.byContradiction (fun t => c5 h h5 t)
  have h9 : p true 2 5 := Classical.byContradiction (fun t => c14 h h6 t)
  have h10 : p true 1 6 := Classical.byContradiction (fun t => c11 h h7 t)
  exact c14214 h h10 h3 _x40 _x22 h9 _x24 _x30 h8 _x25 _x42 _x27 _x29 _x28
theorem c14878 (_x13 : p false 2 4) (_x18 : p false 3 6) (_x22 : p true 0 1) (_x10 : p false 1 5) (_x27 : p true 0 6) (_x40 : ¬ p true 4 5) (_x25 : p true 0 4) (_x17 : p false 3 5) (_x42 : p true 5 6) (_x24 : ¬ p true 0 3) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : ¬ p false 2 6 := fun t => c832 h _x10 h1 _x13 t _x18 _x17
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c15 h h3 t)
  have h5 : ¬ p false 2 3 := fun t => c14877 h t _x13 _x18 _x22 _x10 _x27 _x40 _x25 _x17 _x42 _x24 _x30 _x29 _x28
  have h6 : p true 2 3 := Classical.byContradiction (fun t => c12 h h5 t)
  have h7 : ¬ p true 2 5 := fun t => c715 h _x27 _x25 _x37 h6 t _x42
  have h8 : ¬ p true 0 5 := fun t => c717 h t _x25 _x37 h6 h4 _x42
  have h9 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h7)
  have h10 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h8)
  exact c110 h h10 h0 h2 h1 _x13 h9
theorem c14879 (_x5 : ¬ p false 0 5) (_x12 : p false 2 3) (_x13 : ¬ p false 2 4) (_x18 : p false 3 6) (_x1 : ¬ p false 0 1) (_x10 : p false 1 5) (_x19 : p false 4 5) (_x25 : p true 0 4) (_x17 : p false 3 5) (_x34 : p true 2 4) (_x42 : p true 5 6) (_x3 : p false 0 3) (_x9 : p false 1 4) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h3 : ¬ p true 1 6 := fun t => c477 h h2 _x25 _x34 h1 t _x42
  have h4 : ¬ p true 4 6 := fun t => c385 h h2 h0 h1 _x34 t _x42
  have h5 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h3)
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h4)
  have h7 : ¬ p false 0 4 := fun t => c572 h t _x3 _x17 _x10 h5 h6
  have h8 : ¬ p false 0 6 := fun t => c574 h t _x3 _x17 _x19 _x9 h5
  have h9 : ¬ p false 2 6 := fun t => c844 h h5 _x9 _x19 _x17 _x12 t
  have h10 : ¬ p false 2 5 := fun t => c842 h h5 _x9 _x19 t _x12 _x18
  exact c918 h _x1 h7 _x5 h8 _x7 _x13 h10 h9
theorem c14880 (_x32 : p true 1 6) (_x22 : p true 0 1) (_x27 : p true 0 6) (_x40 : ¬ p true 4 5) (_x25 : p true 0 4) (_x34 : p true 2 4) (_x42 : p true 5 6) (_x24 : ¬ p true 0 3) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 3 6 := fun t => c147 h _x27 _x22 _x28 _x34 _x37 t
  have h1 : ¬ p true 1 5 := fun t => c475 h _x27 _x25 _x34 _x28 t _x42
  have h2 : ¬ p true 2 3 := fun t => c261 h _x27 _x25 _x37 t _x28 _x32
  have h3 : ¬ p true 0 5 := fun t => c477 h t _x25 _x34 _x28 _x32 _x42
  have h4 : ¬ p true 2 5 := fun t => c427 h _x25 _x22 _x32 _x42 t _x34
  exact c1706 h _x24 _x29 h2 h0 h3 h1 h4 _x40
theorem c14881 (_x1 : ¬ p false 0 1) (_x27 : p true 0 6) (_x17 : p false 3 5) (_x42 : p true 5 6) (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 2 4 := Classical.byContradiction (fun t => c14840 h t _x42 _x30 _x29 _x7)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c14866 h t _x17 _x42 _x30 _x29 _x7)
  have h3 : ¬ p true 1 5 := fun t => c475 h _x27 h2 h0 h1 t _x42
  have h4 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h3)
  have h5 : ¬ p true 4 5 := fun t => c14876 h t _x17 _x42 _x30 _x29 _x7
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h5)
  have h7 : ¬ p true 0 3 := fun t => c14780 h t _x30 _x29 _x7
  have h8 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h7)
  have h9 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h10 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h11 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h12 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h13 : ¬ p true 3 6 := fun t => c147 h _x27 h12 h1 h0 h10 t
  have h14 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h13)
  have h15 : ¬ p false 2 4 := fun t => c14878 h t h14 h12 h4 _x27 h5 h2 _x17 _x42 h7 _x30 h10 _x29 h1
  have h16 : ¬ p true 1 6 := fun t => c14880 h t h12 _x27 h5 h2 h0 _x42 h7 h10 _x29 h1
  have h17 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h16)
  have h18 : ¬ p false 0 6 := fun t => c574 h t h8 _x17 h6 h9 h17
  have h19 : ¬ p false 0 5 := fun t => c578 h t h8 h14 h17 h9 h6
  have h20 : ¬ p false 0 4 := fun t => c580 h t h8 h14 h17 h4 h6
  have h21 : p true 0 5 := Classical.byContradiction (fun t => c5 h h19 t)
  have h22 : ¬ p false 2 3 := fun t => c14879 h h19 t h15 h14 _x1 h4 h6 h2 _x17 h0 _x42 h8 h9 _x7
  have h23 : ¬ p true 4 6 := fun t => c385 h h21 h12 h1 h0 t _x42
  have h24 : p false 2 5 := Classical.byContradiction (fun t => c921 h _x1 h20 h19 h18 _x7 h22 h15 t)
  have h25 : p false 2 6 := Classical.byContradiction (fun t => c920 h _x1 h20 h19 h18 _x7 h22 h15 t)
  have h26 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h23)
  exact c812 h h9 h11 _x17 h24 h25 h26
theorem c14882 (_x22 : p true 0 1) (_x1 : p false 0 1) (_x27 : p true 0 6) (_x40 : ¬ p true 4 5) (_x25 : p true 0 4) (_x34 : p true 2 4) (_x42 : p true 5 6) (_x24 : ¬ p true 0 3) (_x9 : p false 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 1 5 := fun t => c475 h _x27 _x25 _x34 _x28 t _x42
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h0)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h3 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h4 : ¬ p true 3 6 := fun t => c147 h _x27 _x22 _x28 _x34 _x37 t
  have h5 : ¬ p true 1 6 := fun t => c14880 h t _x22 _x27 _x40 _x25 _x34 _x42 _x24 _x37 _x29 _x28
  have h6 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h4)
  have h7 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h5)
  have h8 : ¬ p false 4 6 := fun t => c532 h h3 _x1 h1 h2 t h6
  have h9 : ¬ p false 0 5 := fun t => c578 h t h3 h6 h7 _x9 h2
  have h10 : p true 4 6 := Classical.byContradiction (fun t => c20 h h8 t)
  have h11 : p true 0 5 := Classical.byContradiction (fun t => c5 h h9 t)
  exact c385 h h11 _x22 _x28 _x34 h10 _x42
theorem c14884 (_x12 : p false 2 3) (_x32 : ¬ p true 1 6) (_x22 : ¬ p true 0 1) (_x1 : p false 0 1) (_x31 : ¬ p true 1 5) (_x27 : p true 0 6) (_x19 : p false 4 5) (_x25 : p true 0 4) (_x17 : p false 3 5) (_x42 : p true 5 6) (_x24 : ¬ p true 0 3) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h1 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h2 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h3 : ¬ p false 2 5 := fun t => c54 h h1 _x1 h2 _x19 t _x12
  have h4 : ¬ p false 0 2 := fun t => c56 h t _x1 h2 _x19 _x17 _x12
  have h5 : ¬ p false 2 6 := fun t => c844 h h0 h2 _x19 _x17 _x12 t
  have h6 : p true 2 5 := Classical.byContradiction (fun t => c14 h h3 t)
  have h7 : p true 0 2 := Classical.byContradiction (fun t => c2 h h4 t)
  have h8 : p true 2 6 := Classical.byContradiction (fun t => c15 h h5 t)
  have h9 : ¬ p true 3 5 := fun t => c719 h _x27 _x25 _x37 t h6 h8
  have h10 : ¬ p true 2 3 := fun t => c715 h _x27 _x25 _x37 t h6 _x42
  have h11 : ¬ p true 3 6 := fun t => c655 h _x25 h7 h6 _x42 t _x37
  exact c1244 h _x22 _x30 _x31 _x32 _x24 h10 h9 h11
theorem c14885 (_x26 : p true 0 5) (_x22 : ¬ p true 0 1) (_x1 : p false 0 1) (_x27 : p true 0 6) (_x19 : p false 4 5) (_x25 : p true 0 4) (_x17 : p false 3 5) (_x34 : p true 2 4) (_x42 : p true 5 6) (_x24 : ¬ p true 0 3) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 1 5 := fun t => c475 h _x27 _x25 _x34 _x28 t _x42
  have h1 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h2 : ¬ p true 1 6 := fun t => c477 h _x26 _x25 _x34 _x28 t _x42
  have h3 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h2)
  have h4 : ¬ p false 4 6 := fun t => c544 h h1 _x1 h3 t _x19 _x17
  have h5 : p true 4 6 := Classical.byContradiction (fun t => c20 h h4 t)
  have h6 : ¬ p false 2 3 := fun t => c14884 h t h2 _x22 _x1 h0 _x27 _x19 _x25 _x17 _x42 _x24 _x30 _x37
  have h7 : p true 2 3 := Classical.byContradiction (fun t => c12 h h6 t)
  have h8 : ¬ p true 3 5 := fun t => c707 h _x27 _x25 _x34 h7 t _x42
  have h9 : ¬ p true 2 5 := fun t => c715 h _x27 _x25 _x37 h7 t _x42
  have h10 : ¬ p true 3 6 := fun t => c709 h _x26 _x25 _x34 h7 t _x42
  have h11 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h9)
  have h12 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h10)
  exact c8544 h h2 h10 _x24 _x42 _x30 h12 h11 _x22 h8 h1 h7 h0 h5 _x26
theorem c14886 (_x12 : p false 2 3) (_x27 : p true 0 6) (_x17 : p false 3 5) (_x42 : p true 5 6) (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h2 : ¬ p true 0 3 := fun t => c14780 h t _x30 _x29 _x7
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c14840 h t _x42 _x30 _x29 _x7)
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c14866 h t _x17 _x42 _x30 _x29 _x7)
  have h5 : ¬ p true 4 5 := fun t => c14876 h t _x17 _x42 _x30 _x29 _x7
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h5)
  have h7 : p false 0 1 := Classical.byContradiction (fun t => c14881 h t _x27 _x17 _x42 _x30 _x29 _x7)
  have h8 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h9 : ¬ p true 0 1 := fun t => c14882 h t h7 _x27 h5 h4 h3 _x42 h2 h8 h1 _x29 h0
  have h10 : ¬ p true 0 5 := fun t => c14885 h t h9 h7 _x27 h6 h4 _x17 h3 _x42 h2 _x30 h1 h0
  have h11 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h10)
  have h12 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h2)
  have h13 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h14 : ¬ p false 2 4 := fun t => c46 h h11 h7 h8 t _x12 _x17
  have h15 : ¬ p false 2 5 := fun t => c54 h h12 h7 h8 h6 t _x12
  have h16 : ¬ p false 0 2 := fun t => c56 h t h7 h8 h6 _x17 _x12
  have h17 : p true 2 5 := Classical.byContradiction (fun t => c14 h h15 t)
  have h18 : ¬ p false 4 6 := fun t => c14853 h t h11 h15 h6 h14 h16 h7 _x17 h12 h8 h13 _x7
  have h19 : p true 0 2 := Classical.byContradiction (fun t => c2 h h16 t)
  have h20 : ¬ p true 3 6 := fun t => c655 h h4 h19 h17 _x42 t h1
  have h21 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h20)
  have h22 : ¬ p false 5 6 := fun t => c520 h h12 h7 h8 h6 t h21
  have h23 : ¬ p false 1 6 := fun t => c578 h h11 h12 h21 t h8 h6
  exact c14053 h h23 h18 h8 h14 h15 h6 h16 h22 h11 h13 _x7
theorem c14887 (_x27 : p true 0 6) (_x17 : p false 3 5) (_x42 : p true 5 6) (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p true 4 5 := fun t => c14876 h t _x17 _x42 _x30 _x29 _x7
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h0)
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c14866 h t _x17 _x42 _x30 _x29 _x7)
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c14840 h t _x42 _x30 _x29 _x7)
  have h4 : ¬ p true 0 3 := fun t => c14780 h t _x30 _x29 _x7
  have h5 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h6 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h8 : p false 0 1 := Classical.byContradiction (fun t => c14881 h t _x27 _x17 _x42 _x30 _x29 _x7)
  have h9 : ¬ p true 0 1 := fun t => c14882 h t h8 _x27 h0 h2 h3 _x42 h4 h5 h6 _x29 h7
  have h10 : ¬ p true 0 5 := fun t => c14885 h t h9 h8 _x27 h1 h2 _x17 h3 _x42 h4 _x30 h6 h7
  have h11 : ¬ p false 2 3 := fun t => c14886 h t _x27 _x17 _x42 _x30 _x29 _x7
  have h12 : p true 2 3 := Classical.byContradiction (fun t => c12 h h11 t)
  have h13 : ¬ p true 3 5 := fun t => c707 h _x27 h2 h3 h12 t _x42
  have h14 : ¬ p true 2 5 := fun t => c715 h _x27 h2 h6 h12 t _x42
  have h15 : ¬ p true 1 6 := fun t => c261 h _x27 h2 h6 h12 h7 t
  exact c1346 h h9 _x29 _x30 h15 h10 h14 h13 h0
theorem c14888 (_x17 : p false 3 5) (_x42 : p true 5 6) (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 2 4 := Classical.byContradiction (fun t => c14840 h t _x42 _x30 _x29 _x7)
  have h1 : ¬ p true 0 3 := fun t => c14780 h t _x30 _x29 _x7
  have h2 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h1)
  have h3 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h6 : p true 0 4 := Classical.byContradiction (fun t => c14866 h t _x17 _x42 _x30 _x29 _x7)
  have h7 : ¬ p true 4 5 := fun t => c14876 h t _x17 _x42 _x30 _x29 _x7
  have h8 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h7)
  have h9 : ¬ p true 0 6 := fun t => c14887 h t _x17 _x42 _x30 _x29 _x7
  have h10 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h9)
  have h11 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 h9)
  have h12 : ¬ p false 1 6 := fun t => c574 h h10 h2 _x17 h8 h3 t
  have h13 : ¬ p false 0 5 := fun t => c614 h h10 t _x17 h4 h3 h11
  have h14 : p true 1 6 := Classical.byContradiction (fun t => c11 h h12 t)
  have h15 : p true 0 5 := Classical.byContradiction (fun t => c5 h h13 t)
  exact c477 h h15 h6 h0 h5 h14 _x42
theorem c14889 (_x27 : p true 0 6) (_x25 : ¬ p true 0 4) (_x38 : p true 3 5) (_x34 : p true 2 4) (_x42 : p true 5 6) (_x24 : ¬ p true 0 3) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h1 : ¬ p true 1 6 := fun t => c755 h t _x28 _x34 _x37 _x38 _x42
  have h2 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h3 : ¬ p true 0 2 := fun t => c635 h _x27 t _x34 _x37 _x38 _x42
  have h4 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h3)
  have h5 : ¬ p false 0 1 := fun t => c4881 h h0 h2 t h4
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h h5 t)
  have h7 : ¬ p true 3 6 := fun t => c147 h _x27 h6 _x28 _x34 _x37 t
  have h8 : ¬ p true 4 5 := fun t => c383 h _x27 h6 _x28 _x34 t _x42
  have h9 : p true 4 6 := Classical.byContradiction (fun t => c14842 h t h8 h7 h6 _x27 _x25 _x42 _x24 _x30 _x29 _x28)
  have h10 : ¬ p true 0 5 := fun t => c27 h t h6 _x28 _x34 _x37 _x38
  have h11 : ¬ p true 1 5 := fun t => c527 h _x27 h6 t _x38 _x37 h9
  exact c907 h h3 _x24 _x25 h10 _x29 _x30 h11 h1
theorem c14890 (_x22 : p true 0 1) (_x25 : ¬ p true 0 4) (_x42 : p true 5 6) (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h2 : ¬ p true 0 3 := fun t => c14780 h t _x30 _x29 _x7
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c14840 h t _x42 _x30 _x29 _x7)
  have h4 : ¬ p false 3 5 := fun t => c14888 h t _x42 _x30 _x29 _x7
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17 h h4 t)
  have h6 : ¬ p true 0 6 := fun t => c14889 h t _x25 h5 h3 _x42 h2 _x30 h1 _x29 h0
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 h6)
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h6)
  have h9 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h10 : ¬ p true 1 6 := fun t => c755 h t h0 h3 h1 h5 _x42
  have h11 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h10)
  have h12 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h2)
  have h13 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h14 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h15 : ¬ p true 0 5 := fun t => c27 h t _x22 h0 h3 h1 h5
  have h16 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h15)
  have h17 : p true 1 5 := Classical.byContradiction (fun t => c887 h h2 _x25 h15 h6 _x29 _x30 t h10)
  have h18 : ¬ p false 4 5 := fun t => c558 h h16 h12 h14 h11 h7 t
  have h19 : ¬ p false 5 6 := fun t => c552 h h16 h12 h14 h13 h7 t
  have h20 : ¬ p true 3 6 := fun t => c757 h h17 h0 h3 h1 t _x42
  have h21 : ¬ p true 0 2 := fun t => c65 h t _x22 h17 h5 h1 h3
  have h22 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h20)
  have h23 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h21)
  have h24 : ¬ p false 1 5 := fun t => c582 h h16 h12 h22 h7 h13 t
  have h25 : ¬ p false 2 3 := fun t => c208 h h9 h23 t h22 h11 h13
  exact c12712 h h13 h19 h18 h22 h24 h9 h25 h4 h23 _x7 h14 h8
theorem c14891 (_x12 : p false 2 3) (_x5 : ¬ p false 0 5) (_x19 : ¬ p false 4 5) (_x40 : p true 4 5) (_x1 : p false 0 1) (_x20 : p false 4 6) (_x6 : p false 0 6) (_x4 : p false 0 4) (_x17 : ¬ p false 3 5) (_x34 : p true 2 4) (_x42 : p true 5 6) (_x3 : p false 0 3) (_x9 : p false 1 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 0 2 := fun t => c4881 h _x4 _x3 _x1 t
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c2 h h0 t)
  have h2 : ¬ p false 2 4 := fun t => c14862 h _x12 h1 t _x40 _x20 _x6 _x34 _x42 _x3 _x9 _x8
  have h3 : ¬ p false 2 6 := fun t => c174 h _x3 _x1 _x9 _x20 t _x12
  have h4 : p false 1 5 := Classical.byContradiction (fun t => c1526 h h0 _x7 h2 h3 _x5 t _x17 _x19)
  have h5 : p false 5 6 := Classical.byContradiction (fun t => c1523 h h0 _x7 h2 h3 _x5 _x17 _x19 t)
  exact c556 h _x4 _x3 _x8 h4 h5 _x20
theorem c14892 (_x5 : ¬ p false 0 5) (_x19 : ¬ p false 4 5) (_x40 : p true 4 5) (_x25 : ¬ p true 0 4) (_x42 : p true 5 6) (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p true 0 3 := fun t => c14780 h t _x30 _x29 _x7
  have h1 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h0)
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h3 : ¬ p true 0 1 := fun t => c14890 h t _x25 _x42 _x30 _x29 _x7
  have h4 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h3)
  have h5 : ¬ p false 0 2 := fun t => c4881 h h2 h1 h4 t
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h7 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h8 : p true 2 4 := Classical.byContradiction (fun t => c14840 h t _x42 _x30 _x29 _x7)
  have h9 : ¬ p false 3 5 := fun t => c14888 h t _x42 _x30 _x29 _x7
  have h10 : p true 3 5 := Classical.byContradiction (fun t => c17 h h9 t)
  have h11 : ¬ p true 0 6 := fun t => c14889 h t _x25 h10 h8 _x42 h0 _x30 h7 _x29 h6
  have h12 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 h11)
  have h13 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h11)
  have h14 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h15 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h16 : ¬ p false 2 3 := fun t => c14891 h t _x5 _x19 _x40 h4 h12 h13 h2 h9 h8 _x42 h1 h14 h15 _x7
  have h17 : p false 2 6 := Classical.byContradiction (fun t => c14833 h _x40 h16 t h11 h5 _x25 h9 _x42 _x30 _x29 _x7)
  have h18 : ¬ p false 2 4 := fun t => c230 h h13 h1 h15 h14 t h17
  have h19 : p false 1 5 := Classical.byContradiction (fun t => c1536 h h5 _x7 h16 h18 _x5 t h9 _x19)
  have h20 : p false 5 6 := Classical.byContradiction (fun t => c1533 h h5 _x7 h16 h18 _x5 h9 _x19 t)
  exact c556 h h2 h1 h15 h19 h20 h12
theorem c14893 (_x19 : ¬ p false 4 5) (_x18 : p false 3 6) (_x40 : p true 4 5) (_x25 : ¬ p true 0 4) (_x42 : p true 5 6) (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p true 0 3 := fun t => c14780 h t _x30 _x29 _x7
  have h1 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h0)
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h3 : ¬ p true 0 1 := fun t => c14890 h t _x25 _x42 _x30 _x29 _x7
  have h4 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h3)
  have h5 : ¬ p false 0 2 := fun t => c4881 h h2 h1 h4 t
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h7 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h8 : p true 2 4 := Classical.byContradiction (fun t => c14840 h t _x42 _x30 _x29 _x7)
  have h9 : ¬ p false 3 5 := fun t => c14888 h t _x42 _x30 _x29 _x7
  have h10 : p true 3 5 := Classical.byContradiction (fun t => c17 h h9 t)
  have h11 : ¬ p true 0 6 := fun t => c14889 h t _x25 h10 h8 _x42 h0 _x30 h7 _x29 h6
  have h12 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 h11)
  have h13 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h11)
  have h14 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h15 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h16 : p false 0 5 := Classical.byContradiction (fun t => c14892 h t _x19 _x40 _x25 _x42 _x30 _x29 _x7)
  have h17 : ¬ p false 5 6 := fun t => c552 h h16 h1 h15 h14 h12 t
  have h18 : ¬ p false 1 5 := fun t => c582 h h16 h1 _x18 h12 h14 t
  have h19 : ¬ p false 2 3 := fun t => c12445 h t h9 h17 _x19 h14 _x18 h5 h2 h18 h4 _x7 h15 h13
  have h20 : p false 2 6 := Classical.byContradiction (fun t => c14833 h _x40 h19 t h11 h5 _x25 h9 _x42 _x30 _x29 _x7)
  exact c14610 h _x18 h4 h19 h20 h9 h16 h12 h2 h14 h15 _x7
theorem c14894 (_x18 : p false 3 6) (_x40 : p true 4 5) (_x25 : ¬ p true 0 4) (_x42 : p true 5 6) (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p true 0 3 := fun t => c14780 h t _x30 _x29 _x7
  have h1 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h0)
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h3 : ¬ p true 0 1 := fun t => c14890 h t _x25 _x42 _x30 _x29 _x7
  have h4 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h3)
  have h5 : ¬ p false 0 2 := fun t => c4881 h h2 h1 h4 t
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h7 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h8 : p true 2 4 := Classical.byContradiction (fun t => c14840 h t _x42 _x30 _x29 _x7)
  have h9 : ¬ p false 3 5 := fun t => c14888 h t _x42 _x30 _x29 _x7
  have h10 : p true 3 5 := Classical.byContradiction (fun t => c17 h h9 t)
  have h11 : ¬ p true 0 6 := fun t => c14889 h t _x25 h10 h8 _x42 h0 _x30 h7 _x29 h6
  have h12 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 h11)
  have h13 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h11)
  have h14 : ¬ p true 1 6 := fun t => c755 h t h6 h8 h7 h10 _x42
  have h15 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h14)
  have h16 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h17 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h18 : p false 4 5 := Classical.byContradiction (fun t => c14893 h t _x18 _x40 _x25 _x42 _x30 _x29 _x7)
  have h19 : ¬ p false 1 5 := fun t => c580 h h2 h1 _x18 h15 t h18
  have h20 : ¬ p false 5 6 := fun t => c560 h h2 h1 h17 h15 t h18
  have h21 : ¬ p false 0 5 := fun t => c558 h t h1 h17 h15 h12 h18
  have h22 : ¬ p false 2 4 := fun t => c14863 h t _x40 h21 h19 h20 h12 h13 _x42 _x30 _x29 _x7
  have h23 : ¬ p false 2 3 := fun t => c12454 h h15 h20 h18 h21 t h16 h1 h5 h2 h19 _x7 h17 h13
  exact c1535 h h5 _x7 h23 h22 h21 h19 h9 h20
theorem c14895 (_x39 : p true 3 6) (_x23 : p true 0 2) (_x27 : ¬ p true 0 6) (_x25 : ¬ p true 0 4) (_x32 : ¬ p true 1 6) (_x34 : p true 2 4) (_x42 : p true 5 6) (_x24 : ¬ p true 0 3) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 1 5 := fun t => c757 h t _x28 _x34 _x37 _x39 _x42
  have h1 : ¬ p true 0 5 := fun t => c637 h t _x23 _x34 _x37 _x39 _x42
  exact c887 h _x24 _x25 h1 _x27 _x29 _x30 h0 _x32
theorem c14896 (_x25 : ¬ p true 0 4) (_x42 : p true 5 6) (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 2 4 := Classical.byContradiction (fun t => c14840 h t _x42 _x30 _x29 _x7)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h3 : ¬ p false 3 5 := fun t => c14888 h t _x42 _x30 _x29 _x7
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h h3 t)
  have h5 : ¬ p true 1 6 := fun t => c755 h t h1 h0 h2 h4 _x42
  have h6 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h5)
  have h7 : ¬ p true 0 3 := fun t => c14780 h t _x30 _x29 _x7
  have h8 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h7)
  have h9 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h10 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h11 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h12 : ¬ p true 0 6 := fun t => c14889 h t _x25 h4 h0 _x42 h7 _x30 h2 _x29 h1
  have h13 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h12)
  have h14 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 h12)
  have h15 : ¬ p true 0 1 := fun t => c14890 h t _x25 _x42 _x30 _x29 _x7
  have h16 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h15)
  have h17 : ¬ p false 0 2 := fun t => c4881 h h11 h8 h16 t
  have h18 : p true 0 2 := Classical.byContradiction (fun t => c2 h h17 t)
  have h19 : ¬ p true 3 6 := fun t => c14895 h t h18 h12 _x25 h5 h0 _x42 h7 _x30 h2 _x29 h1
  have h20 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h19)
  have h21 : ¬ p true 4 5 := fun t => c14894 h h20 t _x25 _x42 _x30 _x29 _x7
  have h22 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h21)
  have h23 : ¬ p false 1 5 := fun t => c580 h h11 h8 h20 h6 t h22
  have h24 : ¬ p false 5 6 := fun t => c560 h h11 h8 h10 h6 t h22
  have h25 : ¬ p false 0 5 := fun t => c558 h t h8 h10 h6 h14 h22
  have h26 : p false 2 6 := Classical.byContradiction (fun t => c13433 h h25 h23 h3 h24 h16 t h17 h14 h13 h10 _x7)
  have h27 : ¬ p false 2 3 := fun t => c12454 h h6 h24 h22 h25 t h9 h8 h17 h11 h23 _x7 h10 h13
  have h28 : ¬ p false 2 4 := fun t => c230 h h13 h8 h10 h9 t h26
  exact c1535 h h17 _x7 h27 h28 h25 h23 h3 h24
theorem c14897 (_x5 : ¬ p false 0 5) (_x22 : ¬ p true 0 1) (_x40 : p true 4 5) (_x31 : ¬ p true 1 5) (_x27 : p true 0 6) (_x25 : p true 0 4) (_x32 : ¬ p true 1 6) (_x17 : ¬ p false 3 5) (_x34 : p true 2 4) (_x42 : p true 5 6) (_x3 : p false 0 3) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : ¬ p true 0 2 := fun t => c635 h _x27 t _x34 _x37 h0 _x42
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h1)
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h4 : ¬ p false 0 4 := fun t => c4881 h t _x3 h3 h2
  have h5 : ¬ p true 2 3 := fun t => c707 h _x27 _x25 _x34 t h0 _x42
  have h6 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h5)
  have h7 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h8 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h9 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h10 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h11 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h12 : ¬ p true 2 6 := fun t => c737 h _x27 h11 h0 _x37 _x34 t
  have h13 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h12)
  have h14 : p true 2 5 := Classical.byContradiction (fun t => c1204 h _x22 _x29 _x30 _x32 h1 h5 t h12)
  have h15 : ¬ p false 4 6 := fun t => c174 h _x3 h3 h9 t h13 h6
  have h16 : ¬ p false 5 6 := fun t => c344 h _x3 h2 h13 t h7 h10
  have h17 : ¬ p false 3 4 := fun t => c220 h _x3 h2 h13 h8 h9 t
  have h18 : ¬ p true 3 6 := fun t => c733 h _x27 h11 h14 _x34 _x37 t
  have h19 : p true 4 6 := Classical.byContradiction (fun t => c20 h h15 t)
  have h20 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h18)
  have h21 : ¬ p false 2 5 := fun t => c13806 h t _x42 _x31 h19 _x3 _x22 _x40 _x25 _x34 h3 h7 h11 _x32 h13 _x27
  have h22 : ¬ p false 2 4 := fun t => c14836 h h20 h8 _x25 h0 h3 t _x42 _x3 h9 _x37
  exact c1768 h h4 h22 h17 h15 _x5 h21 _x17 h16
theorem c14898 (_x40 : p true 4 5) (_x27 : p true 0 6) (_x25 : p true 0 4) (_x17 : ¬ p false 3 5) (_x34 : p true 2 4) (_x42 : p true 5 6) (_x3 : p false 0 3) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : ¬ p true 2 3 := fun t => c707 h _x27 _x25 _x34 t h0 _x42
  have h2 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h1)
  have h3 : ¬ p true 0 2 := fun t => c635 h _x27 t _x34 _x37 h0 _x42
  have h4 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h3)
  have h5 : ¬ p true 1 5 := fun t => c475 h _x27 _x25 _x34 _x28 t _x42
  have h6 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h5)
  have h7 : ¬ p true 1 6 := fun t => c755 h t _x28 _x34 _x37 h0 _x42
  have h8 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h7)
  have h9 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h10 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h11 : ¬ p true 0 1 := fun t => c383 h _x27 t _x28 _x34 _x40 _x42
  have h12 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h11)
  have h13 : ¬ p false 0 4 := fun t => c4881 h t _x3 h12 h4
  have h14 : p false 0 5 := Classical.byContradiction (fun t => c14897 h t h11 _x40 h5 _x27 _x25 h7 _x17 _x34 _x42 _x3 _x30 _x37 _x29)
  have h15 : ¬ p false 2 6 := fun t => c360 h h14 _x3 h2 t h8 h6
  have h16 : ¬ p false 3 6 := fun t => c328 h h14 h4 h2 t h8 h6
  have h17 : ¬ p false 3 4 := fun t => c86 h h14 h4 h2 t h9 h6
  have h18 : ¬ p false 5 6 := fun t => c324 h h14 h4 h2 h10 h8 t
  have h19 : ¬ p false 2 4 := fun t => c118 h h14 _x3 h2 t h9 h6
  have h20 : p true 2 6 := Classical.byContradiction (fun t => c15 h h15 t)
  have h21 : ¬ p true 2 5 := fun t => c719 h _x27 _x25 _x37 h0 t h20
  have h22 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h21)
  have h23 : ¬ p false 4 5 := fun t => c82 h h14 h4 h2 h10 h9 t
  have h24 : p false 0 6 := Classical.byContradiction (fun t => c1818 h h13 h19 h17 h23 t h15 h16 h18)
  exact c358 h h24 _x3 h2 h22 h6 h8
theorem c14899 (_x27 : p true 0 6) (_x25 : p true 0 4) (_x17 : ¬ p false 3 5) (_x34 : p true 2 4) (_x42 : p true 5 6) (_x3 : p false 0 3) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : ¬ p true 1 6 := fun t => c755 h t _x28 _x34 _x37 h0 _x42
  have h2 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h1)
  have h3 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h5 : ¬ p true 1 5 := fun t => c475 h _x27 _x25 _x34 _x28 t _x42
  have h6 : ¬ p true 0 2 := fun t => c635 h _x27 t _x34 _x37 h0 _x42
  have h7 : ¬ p true 2 3 := fun t => c707 h _x27 _x25 _x34 t h0 _x42
  have h8 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h5)
  have h9 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h6)
  have h10 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h7)
  have h11 : ¬ p true 4 5 := fun t => c14898 h t _x27 _x25 _x17 _x34 _x42 _x3 _x30 _x37 _x29 _x28
  have h12 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h11)
  have h13 : ¬ p false 0 4 := fun t => c84 h t h9 h10 h4 h8 h12
  have h14 : ¬ p false 2 4 := fun t => c96 h _x3 h9 t h12 h8 h4
  have h15 : ¬ p false 2 5 := fun t => c104 h _x3 h9 t h12 h3 h4
  have h16 : ¬ p false 0 5 := fun t => c82 h t h9 h10 h4 h3 h12
  have h17 : p true 2 5 := Classical.byContradiction (fun t => c14 h h15 t)
  have h18 : ¬ p true 2 6 := fun t => c719 h _x27 _x25 _x37 h0 h17 t
  have h19 : ¬ p true 0 1 := fun t => c31 h _x25 t _x28 h17 h0 _x37
  have h20 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h18)
  have h21 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h19)
  have h22 : ¬ p false 4 6 := fun t => c174 h _x3 h21 h3 t h20 h10
  have h23 : ¬ p false 5 6 := fun t => c800 h h3 h4 h10 h20 t h12
  have h24 : ¬ p false 3 4 := fun t => c860 h h2 h8 h12 t h10 h20
  exact c1768 h h13 h14 h24 h22 h16 h15 _x17 h23
theorem c14900 (_x22 : p true 0 1) (_x40 : p true 4 5) (_x25 : p true 0 4) (_x38 : p true 3 5) (_x34 : p true 2 4) (_x42 : p true 5 6) (_x3 : p false 0 3) (_x37 : p true 3 4) (_x8 : p false 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 1 6 := fun t => c755 h t _x28 _x34 _x37 _x38 _x42
  have h1 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h0)
  have h2 : ¬ p true 2 6 := fun t => c393 h _x25 _x22 _x28 t _x42 _x40
  have h3 : ¬ p true 0 5 := fun t => c27 h t _x22 _x28 _x34 _x37 _x38
  have h4 : ¬ p true 2 5 := fun t => c31 h _x25 _x22 _x28 t _x38 _x37
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h2)
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h7 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h4)
  exact c352 h h6 _x3 _x8 h1 h5 h7
theorem c14901 (_x12 : p false 2 3) (_x1 : p false 0 1) (_x20 : p false 4 6) (_x6 : p false 0 6) (_x25 : p true 0 4) (_x38 : p true 3 5) (_x42 : p true 5 6) (_x3 : p false 0 3) (_x9 : p false 1 4) (_x37 : p true 3 4) (_x8 : p false 1 3) : False := by
  have h0 : ¬ p false 0 2 := fun t => c202 h _x6 t _x12 _x8 _x9 _x20
  have h1 : ¬ p false 2 6 := fun t => c174 h _x3 _x1 _x9 _x20 t _x12
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h h0 t)
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c15 h h1 t)
  exact c667 h _x25 h2 h3 _x42 _x38 _x37
theorem c14902 (_x26 : p true 0 5) (_x22 : ¬ p true 0 1) (_x20 : p false 4 6) (_x27 : ¬ p true 0 6) (_x25 : p true 0 4) (_x38 : p true 3 5) (_x34 : p true 2 4) (_x42 : p true 5 6) (_x3 : p false 0 3) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h4 : ¬ p false 2 3 := fun t => c14901 h t h3 _x20 h2 _x25 _x38 _x42 _x3 h1 _x37 h0
  have h5 : p true 2 3 := Classical.byContradiction (fun t => c12 h h4 t)
  have h6 : ¬ p true 1 5 := fun t => c141 h _x26 _x25 _x37 h5 _x28 t
  have h7 : ¬ p true 2 6 := fun t => c717 h _x26 _x25 _x37 h5 t _x42
  have h8 : ¬ p true 3 6 := fun t => c709 h _x26 _x25 _x34 h5 t _x42
  have h9 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h7)
  have h10 : p true 4 6 := Classical.byContradiction (fun t => c1396 h _x22 _x29 _x30 h6 _x27 h7 h8 t)
  have h11 : ¬ p false 0 2 := fun t => c224 h _x3 t h9 _x20 h1 h0
  have h12 : ¬ p true 0 2 := fun t => c629 h _x25 t h5 _x38 _x42 h10
  exact c2 h h11 h12
theorem c14903 (_x2 : p false 0 2) (_x22 : ¬ p true 0 1) (_x42 : p true 5 6) (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p true 0 3 := fun t => c14780 h t _x30 _x29 _x7
  have h1 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h0)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h4 : p true 2 4 := Classical.byContradiction (fun t => c14840 h t _x42 _x30 _x29 _x7)
  have h5 : ¬ p false 3 5 := fun t => c14888 h t _x42 _x30 _x29 _x7
  have h6 : p true 0 4 := Classical.byContradiction (fun t => c14896 h t _x42 _x30 _x29 _x7)
  have h7 : ¬ p true 0 6 := fun t => c14899 h t h6 h5 h4 _x42 h1 _x30 h3 _x29 h2
  have h8 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 h7)
  have h9 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h10 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h11 : p true 3 5 := Classical.byContradiction (fun t => c17 h h5 t)
  have h12 : ¬ p true 0 5 := fun t => c14902 h t _x22 h8 h7 h6 h11 h4 _x42 h1 _x30 h3 _x29 h2
  have h13 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h12)
  have h14 : ¬ p false 5 6 := fun t => c552 h h13 h1 h10 h9 h8 t
  have h15 : ¬ p true 1 6 := fun t => c755 h t h2 h4 h3 h11 _x42
  have h16 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h15)
  have h17 : ¬ p false 4 5 := fun t => c558 h h13 h1 h10 h16 h8 t
  have h18 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h7)
  have h19 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h20 : ¬ p false 2 3 := fun t => c14901 h t h19 h8 h18 h6 h11 _x42 h1 h9 h3 h10
  have h21 : ¬ p false 2 4 := fun t => c216 h h1 _x2 t h8 h16 h10
  have h22 : ¬ p false 2 6 := fun t => c224 h h1 _x2 t h8 h9 h10
  have h23 : p true 2 6 := Classical.byContradiction (fun t => c15 h h22 t)
  have h24 : p false 1 5 := Classical.byContradiction (fun t => c1512 h _x7 h20 h21 h22 t h5 h17 h14)
  have h25 : ¬ p true 0 2 := fun t => c667 h h6 t h23 _x42 h11 h3
  have h26 : ¬ p false 3 6 := fun t => c582 h h13 h1 t h8 h9 h24
  have h27 : ¬ p true 3 6 := fun t => c2983 h h15 _x30 h25 h7 h12 _x29 h0 _x42 h4 t h3
  exact c18 h h26 h27
theorem c14904 (_x40 : p true 4 5) (_x42 : p true 5 6) (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h2 : ¬ p true 0 3 := fun t => c14780 h t _x30 _x29 _x7
  have h3 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h2)
  have h4 : p true 2 4 := Classical.byContradiction (fun t => c14840 h t _x42 _x30 _x29 _x7)
  have h5 : ¬ p false 3 5 := fun t => c14888 h t _x42 _x30 _x29 _x7
  have h6 : p true 0 4 := Classical.byContradiction (fun t => c14896 h t _x42 _x30 _x29 _x7)
  have h7 : ¬ p true 0 6 := fun t => c14899 h t h6 h5 h4 _x42 h3 _x30 h1 _x29 h0
  have h8 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 h7)
  have h9 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h7)
  have h10 : p true 3 5 := Classical.byContradiction (fun t => c17 h h5 t)
  have h11 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h12 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h13 : ¬ p true 0 1 := fun t => c14900 h t _x40 h6 h10 h4 _x42 h3 h1 h12 h0
  have h14 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h13)
  have h15 : ¬ p false 2 3 := fun t => c14901 h t h14 h8 h9 h6 h10 _x42 h3 h11 h1 h12
  have h16 : p true 2 3 := Classical.byContradiction (fun t => c12 h h15 t)
  have h17 : ¬ p false 0 2 := fun t => c14903 h t h13 _x42 _x30 _x29 _x7
  have h18 : p true 0 2 := Classical.byContradiction (fun t => c2 h h17 t)
  have h19 : ¬ p true 1 5 := fun t => c79 h h6 h18 h0 t h10 h1
  have h20 : ¬ p true 2 6 := fun t => c667 h h6 h18 t _x42 h10 h1
  have h21 : ¬ p true 4 6 := fun t => c629 h h6 h18 h16 h10 _x42 t
  have h22 : ¬ p true 3 6 := fun t => c633 h h6 h18 h16 t _x42 _x40
  exact c1396 h h13 _x29 _x30 h19 h7 h20 h22 h21
theorem c14905 (_x42 : p true 5 6) (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p true 0 3 := fun t => c14780 h t _x30 _x29 _x7
  have h1 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h0)
  have h2 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c14840 h t _x42 _x30 _x29 _x7)
  have h6 : ¬ p false 3 5 := fun t => c14888 h t _x42 _x30 _x29 _x7
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c17 h h6 t)
  have h8 : ¬ p true 1 6 := fun t => c755 h t h4 h5 h2 h7 _x42
  have h9 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h8)
  have h10 : p true 0 4 := Classical.byContradiction (fun t => c14896 h t _x42 _x30 _x29 _x7)
  have h11 : ¬ p true 0 6 := fun t => c14899 h t h10 h6 h5 _x42 h1 _x30 h2 _x29 h4
  have h12 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 h11)
  have h13 : ¬ p true 4 5 := fun t => c14904 h t _x42 _x30 _x29 _x7
  have h14 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h13)
  have h15 : ¬ p false 0 5 := fun t => c558 h t h1 h3 h9 h12 h14
  have h16 : p true 0 5 := Classical.byContradiction (fun t => c5 h h15 t)
  have h17 : ¬ p true 0 1 := fun t => c27 h h16 t h4 h5 h2 h7
  exact c14902 h h16 h17 h12 h11 h10 h7 h5 _x42 h1 _x30 h2 _x29 h4
theorem c14906 (_x22 : p true 0 1) (_x17 : p false 3 5) (_x40 : p true 4 5) (_x34 : ¬ p true 2 4) (_x25 : ¬ p true 0 4) (_x21 : p false 5 6) (_x24 : ¬ p true 0 3) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h2 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h3 : ¬ p false 2 6 := fun t => c816 h h2 h0 _x17 _x21 t h1
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c15 h h3 t)
  have h5 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h6 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h7 : ¬ p false 1 6 := fun t => c576 h h6 h5 _x17 _x21 t h2
  have h8 : p true 1 6 := Classical.byContradiction (fun t => c11 h h7 t)
  have h9 : ¬ p true 0 5 := fun t => c14801 h _x40 _x25 t h4 _x22 _x34 _x24 _x30 _x37 _x29 _x28
  have h10 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h9)
  have h11 : ¬ p false 0 2 := fun t => c90 h h10 t h1 h2 h0 _x17
  have h12 : ¬ p false 4 6 := fun t => c552 h h10 h5 h0 h2 t _x21
  have h13 : ¬ p false 2 5 := fun t => c110 h h10 h5 h0 h2 h1 t
  have h14 : p true 0 2 := Classical.byContradiction (fun t => c2 h h11 t)
  have h15 : p true 4 6 := Classical.byContradiction (fun t => c20 h h12 t)
  have h16 : p true 2 5 := Classical.byContradiction (fun t => c14 h h13 t)
  exact c425 h h14 _x22 h8 h15 _x40 h16
theorem c14907 (_x17 : p false 3 5) (_x40 : p true 4 5) (_x34 : ¬ p true 2 4) (_x25 : ¬ p true 0 4) (_x21 : p false 5 6) (_x24 : ¬ p true 0 3) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h2 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h3 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h5 : ¬ p false 0 6 := fun t => c586 h t h1 h3 h4 _x17 _x21
  have h6 : p true 0 6 := Classical.byContradiction (fun t => c6 h h5 t)
  have h7 : ¬ p true 0 1 := fun t => c14906 h t _x17 _x40 _x34 _x25 _x21 _x24 _x30 _x37 _x29 _x28
  have h8 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h7)
  have h9 : ¬ p false 4 6 := fun t => c524 h h2 h8 h3 t _x21 _x17
  have h10 : ¬ p false 0 2 := fun t => c4881 h h1 h2 h8 t
  have h11 : ¬ p false 2 5 := fun t => c48 h h2 h8 h3 h0 t _x17
  have h12 : p true 4 6 := Classical.byContradiction (fun t => c20 h h9 t)
  have h13 : p true 0 2 := Classical.byContradiction (fun t => c2 h h10 t)
  have h14 : p true 2 5 := Classical.byContradiction (fun t => c14 h h11 t)
  have h15 : ¬ p true 1 5 := fun t => c435 h h6 h13 _x28 t _x40 h12
  have h16 : ¬ p true 3 6 := fun t => c651 h h6 h13 h14 _x40 _x37 t
  have h17 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h15)
  have h18 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h16)
  exact c584 h h1 h2 h18 _x21 h17 h3
theorem c14909 (_x5 : p false 0 5) (_x22 : p true 0 1) (_x27 : p true 0 6) (_x40 : p true 4 5) (_x13 : p false 2 4) (_x21 : p false 5 6) (_x3 : p false 0 3) (_x9 : p false 1 4) (_x8 : p false 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p false 4 6 := fun t => c552 h _x5 _x3 _x8 _x9 t _x21
  have h1 : ¬ p false 2 5 := fun t => c110 h _x5 _x3 _x8 _x9 _x13 t
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c20 h h0 t)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h h1 t)
  exact c387 h _x27 _x22 _x28 h3 _x40 h2
theorem c14910 (_x22 : p true 0 1) (_x27 : p true 0 6) (_x40 : p true 4 5) (_x34 : ¬ p true 2 4) (_x25 : ¬ p true 0 4) (_x21 : p false 5 6) (_x24 : ¬ p true 0 3) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p false 3 5 := fun t => c14907 h t _x40 _x34 _x25 _x21 _x24 _x30 _x37 _x29 _x28
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h h0 t)
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h3 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h4 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h6 : ¬ p false 0 5 := fun t => c14909 h t _x22 _x27 _x40 h2 _x21 h3 h4 h5 _x28
  have h7 : p true 0 5 := Classical.byContradiction (fun t => c5 h h6 t)
  have h8 : ¬ p true 2 3 := fun t => c23 h h7 _x22 _x28 t _x37 _x40
  have h9 : p true 2 5 := Classical.byContradiction (fun t => c14798 h _x25 t h8 h1 _x27 _x22 _x34 _x24 _x30 _x37 _x29 _x28)
  have h10 : ¬ p true 3 6 := fun t => c267 h _x27 _x22 _x28 h9 h1 t
  have h11 : ¬ p true 4 6 := fun t => c387 h _x27 _x22 _x28 h9 _x40 t
  exact c1655 h _x24 _x29 h8 h10 _x25 _x30 _x34 h11
theorem c14911 (_x26 : p true 0 5) (_x1 : p false 0 1) (_x27 : p true 0 6) (_x38 : p true 3 5) (_x40 : p true 4 5) (_x34 : ¬ p true 2 4) (_x25 : ¬ p true 0 4) (_x24 : ¬ p true 0 3) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h2 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : p true 2 3 := Classical.byContradiction (fun t => c14825 h _x26 t _x40 _x25 _x38 _x1 _x34 _x24 _x30 _x37 _x29 _x28)
  have h5 : ¬ p true 1 6 := fun t => c381 h _x27 _x26 _x38 h4 _x28 t
  have h6 : ¬ p true 2 6 := fun t => c741 h _x27 _x26 _x40 _x37 h4 t
  have h7 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h5)
  have h8 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h6)
  exact c232 h h1 h2 h3 h7 h8 h0
theorem c14912 (_x27 : p true 0 6) (_x40 : p true 4 5) (_x34 : ¬ p true 2 4) (_x25 : ¬ p true 0 4) (_x21 : p false 5 6) (_x24 : ¬ p true 0 3) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p false 3 5 := fun t => c14907 h t _x40 _x34 _x25 _x21 _x24 _x30 _x37 _x29 _x28
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h h0 t)
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h3 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h4 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h5 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h7 : ¬ p true 0 1 := fun t => c14910 h t _x27 _x40 _x34 _x25 _x21 _x24 _x30 _x37 _x29 _x28
  have h8 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h7)
  have h9 : ¬ p false 0 2 := fun t => c4881 h h3 h4 h8 t
  have h10 : p true 0 2 := Classical.byContradiction (fun t => c2 h h9 t)
  have h11 : ¬ p true 0 5 := fun t => c14911 h t h8 _x27 h1 _x40 _x34 _x25 _x24 _x30 _x37 _x29 _x28
  have h12 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h11)
  have h13 : ¬ p false 4 6 := fun t => c552 h h12 h4 h6 h5 t _x21
  have h14 : ¬ p false 2 5 := fun t => c110 h h12 h4 h6 h5 h2 t
  have h15 : p true 4 6 := Classical.byContradiction (fun t => c20 h h13 t)
  have h16 : p true 2 5 := Classical.byContradiction (fun t => c14 h h14 t)
  exact c647 h _x27 h10 h16 h1 _x37 h15
theorem c14913 (_x40 : p true 4 5) (_x34 : ¬ p true 2 4) (_x25 : ¬ p true 0 4) (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h2 : ¬ p true 5 6 := fun t => c14905 h t _x30 _x29 _x7
  have h3 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h2)
  have h4 : ¬ p true 0 3 := fun t => c14780 h t _x30 _x29 _x7
  have h5 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h4)
  have h6 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h7 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h9 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h10 : ¬ p false 3 5 := fun t => c14907 h t _x40 _x34 _x25 h3 h4 _x30 h7 _x29 h9
  have h11 : ¬ p true 0 6 := fun t => c14912 h t _x40 _x34 _x25 h3 h4 _x30 h7 _x29 h9
  have h12 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h11)
  have h13 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 h11)
  have h14 : ¬ p false 4 5 := fun t => c550 h h12 h5 h8 h6 t h3
  have h15 : ¬ p false 2 6 := fun t => c230 h h12 h5 h8 h6 h0 t
  have h16 : ¬ p false 0 5 := fun t => c552 h t h5 h8 h6 h13 h3
  have h17 : ¬ p false 1 5 := fun t => c556 h h1 h5 h8 t h3 h13
  have h18 : p true 2 6 := Classical.byContradiction (fun t => c15 h h15 t)
  have h19 : p true 0 5 := Classical.byContradiction (fun t => c5 h h16 t)
  have h20 : ¬ p true 0 1 := fun t => c14801 h _x40 _x25 h19 h18 t _x34 h4 _x30 h7 _x29 h9
  have h21 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h20)
  have h22 : ¬ p false 0 2 := fun t => c4881 h h1 h5 h21 t
  have h23 : ¬ p false 2 3 := fun t => c154 h h12 h21 h8 t h0 h13
  exact c1531 h h22 _x7 h23 h15 h16 h17 h10 h14
theorem c14914 (_x26 : p true 0 5) (_x36 : p true 2 6) (_x22 : p true 0 1) (_x40 : ¬ p true 4 5) (_x34 : ¬ p true 2 4) (_x25 : ¬ p true 0 4) (_x42 : ¬ p true 5 6) (_x24 : ¬ p true 0 3) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h2 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h3 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h5 : ¬ p false 1 6 := fun t => c560 h h3 h1 h0 t h2 h4
  have h6 : p true 1 6 := Classical.byContradiction (fun t => c11 h h5 t)
  have h7 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h8 : ¬ p false 0 6 := fun t => c550 h t h1 h0 h7 h4 h2
  have h9 : p true 0 6 := Classical.byContradiction (fun t => c6 h h8 t)
  have h10 : p true 2 3 := Classical.byContradiction (fun t => c13907 h _x30 _x24 t _x25 _x34 _x40 _x22 _x26 _x36 _x29 _x28)
  have h11 : ¬ p true 3 5 := fun t => c381 h h9 _x26 t h10 _x28 h6
  have h12 : ¬ p true 4 6 := fun t => c143 h h9 _x22 _x28 h10 _x37 t
  have h13 : p true 3 6 := Classical.byContradiction (fun t => c1651 h _x24 _x29 h11 t _x25 _x30 _x34 _x40)
  have h14 : ¬ p true 2 5 := fun t => c303 h _x26 _x22 h6 h13 h10 t
  have h15 : ¬ p true 1 5 := fun t => c371 h h9 _x26 t _x28 h10 h13
  exact c1802 h _x25 _x30 _x34 h12 h15 h14 h11 _x42
theorem c14915 (_x17 : p false 3 5) (_x22 : p true 0 1) (_x40 : ¬ p true 4 5) (_x34 : ¬ p true 2 4) (_x25 : ¬ p true 0 4) (_x42 : ¬ p true 5 6) (_x24 : ¬ p true 0 3) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h2 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h3 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h5 : ¬ p false 1 6 := fun t => c560 h h3 h1 h0 t h2 h4
  have h6 : p true 1 6 := Classical.byContradiction (fun t => c11 h h5 t)
  have h7 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h8 : ¬ p false 0 6 := fun t => c550 h t h1 h0 h7 h4 h2
  have h9 : p true 0 6 := Classical.byContradiction (fun t => c6 h h8 t)
  have h10 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h11 : ¬ p false 2 6 := fun t => c816 h h7 h0 _x17 h2 t h10
  have h12 : p true 2 6 := Classical.byContradiction (fun t => c15 h h11 t)
  have h13 : ¬ p true 0 5 := fun t => c14914 h t h12 _x22 _x40 _x34 _x25 _x42 _x24 _x30 _x37 _x29 _x28
  have h14 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h13)
  have h15 : ¬ p false 0 2 := fun t => c90 h h14 t h10 h7 h0 _x17
  have h16 : ¬ p false 4 6 := fun t => c552 h h14 h1 h0 h7 t h2
  have h17 : ¬ p false 3 6 := fun t => c588 h h14 h3 h7 h0 t h2
  have h18 : ¬ p false 2 5 := fun t => c110 h h14 h1 h0 h7 h10 t
  have h19 : p true 0 2 := Classical.byContradiction (fun t => c2 h h15 t)
  have h20 : p true 4 6 := Classical.byContradiction (fun t => c20 h h16 t)
  have h21 : p true 3 6 := Classical.byContradiction (fun t => c18 h h17 t)
  have h22 : p true 2 5 := Classical.byContradiction (fun t => c14 h h18 t)
  have h23 : ¬ p true 2 3 := fun t => c143 h h9 _x22 _x28 t _x37 h20
  have h24 : ¬ p true 3 5 := fun t => c305 h h19 _x22 h6 h21 t h22
  exact c1661 h _x24 _x29 h23 h24 _x25 _x30 _x34 _x40
theorem c14916 (_x26 : p true 0 5) (_x38 : p true 3 5) (_x22 : p true 0 1) (_x32 : p true 1 6) (_x27 : p true 0 6) (_x40 : ¬ p true 4 5) (_x34 : ¬ p true 2 4) (_x25 : ¬ p true 0 4) (_x24 : ¬ p true 0 3) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 4 6 := fun t => c543 h _x26 _x22 _x32 t _x37 _x38
  have h1 : ¬ p true 2 3 := fun t => c381 h _x27 _x26 _x38 t _x28 _x32
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14798 h _x25 t h1 _x38 _x27 _x22 _x34 _x24 _x30 _x37 _x29 _x28)
  exact c14213 h h1 _x34 _x40 h0 _x22 h2 _x24 _x30 _x27 _x29 _x28
theorem c14917 (_x22 : p true 0 1) (_x40 : ¬ p true 4 5) (_x34 : ¬ p true 2 4) (_x25 : ¬ p true 0 4) (_x42 : ¬ p true 5 6) (_x24 : ¬ p true 0 3) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h2 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h3 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h5 : ¬ p false 1 6 := fun t => c560 h h3 h1 h0 t h2 h4
  have h6 : p true 1 6 := Classical.byContradiction (fun t => c11 h h5 t)
  have h7 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h8 : ¬ p false 0 6 := fun t => c550 h t h1 h0 h7 h4 h2
  have h9 : p true 0 6 := Classical.byContradiction (fun t => c6 h h8 t)
  have h10 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h11 : ¬ p false 3 5 := fun t => c14915 h t _x22 _x40 _x34 _x25 _x42 _x24 _x30 _x37 _x29 _x28
  have h12 : p true 3 5 := Classical.byContradiction (fun t => c17 h h11 t)
  have h13 : ¬ p true 0 5 := fun t => c14916 h t h12 _x22 h6 h9 _x40 _x34 _x25 _x24 _x30 _x37 _x29 _x28
  have h14 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h13)
  have h15 : ¬ p false 4 6 := fun t => c552 h h14 h1 h0 h7 t h2
  have h16 : ¬ p false 2 5 := fun t => c110 h h14 h1 h0 h7 h10 t
  have h17 : p true 4 6 := Classical.byContradiction (fun t => c20 h h15 t)
  have h18 : p true 2 5 := Classical.byContradiction (fun t => c14 h h16 t)
  exact c767 h h6 _x28 h18 h12 _x37 h17
theorem c14918 (_x17 : p false 3 5) (_x34 : ¬ p true 2 4) (_x25 : ¬ p true 0 4) (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p true 0 3 := fun t => c14780 h t _x30 _x29 _x7
  have h1 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h0)
  have h2 : ¬ p true 5 6 := fun t => c14905 h t _x30 _x29 _x7
  have h3 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h2)
  have h4 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h5 : ¬ p true 4 5 := fun t => c14913 h t _x34 _x25 _x30 _x29 _x7
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h5)
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h8 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h9 : ¬ p true 0 1 := fun t => c14917 h t h5 _x34 _x25 h2 h0 _x30 h8 _x29 h7
  have h10 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h9)
  have h11 : ¬ p false 3 6 := fun t => c520 h h1 h10 h4 h6 h3 t
  have h12 : p true 3 6 := Classical.byContradiction (fun t => c18 h h11 t)
  have h13 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h14 : ¬ p false 0 2 := fun t => c4881 h h13 h1 h10 t
  have h15 : p true 0 2 := Classical.byContradiction (fun t => c2 h h14 t)
  have h16 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h17 : ¬ p false 0 6 := fun t => c550 h t h1 h16 h4 h6 h3
  have h18 : p true 0 6 := Classical.byContradiction (fun t => c6 h h17 t)
  have h19 : ¬ p false 1 6 := fun t => c560 h h13 h1 h16 t h3 h6
  have h20 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h21 : ¬ p false 2 6 := fun t => c816 h h4 h16 _x17 h3 t h20
  have h22 : ¬ p false 4 6 := fun t => c524 h h1 h10 h4 t h3 _x17
  have h23 : ¬ p false 2 5 := fun t => c48 h h1 h10 h4 h20 t _x17
  have h24 : p true 2 6 := Classical.byContradiction (fun t => c15 h h21 t)
  have h25 : p true 4 6 := Classical.byContradiction (fun t => c20 h h22 t)
  have h26 : p false 2 3 := Classical.byContradiction (fun t => c14816 h h19 h24 t h22 h6 h13 h23 _x17 h10 _x30 _x29 _x7)
  have h27 : p true 2 5 := Classical.byContradiction (fun t => c14 h h23 t)
  have h28 : ¬ p false 0 5 := fun t => c34 h t h10 h16 h26 h20 h6
  have h29 : ¬ p false 1 5 := fun t => c62 h h13 h10 t _x17 h26 h20
  have h30 : ¬ p true 3 5 := fun t => c647 h h18 h15 h27 t h8 h25
  have h31 : p true 0 5 := Classical.byContradiction (fun t => c5 h h28 t)
  have h32 : p true 1 5 := Classical.byContradiction (fun t => c10 h h29 t)
  have h33 : p true 2 3 := Classical.byContradiction (fun t => c1661 h h0 _x29 t h30 _x25 _x30 _x34 h5)
  exact c371 h h18 h31 h32 h7 h33 h12
theorem c14919 (_x34 : ¬ p true 2 4) (_x25 : ¬ p true 0 4) (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h1 : ¬ p true 5 6 := fun t => c14905 h t _x30 _x29 _x7
  have h2 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h1)
  have h3 : ¬ p true 0 3 := fun t => c14780 h t _x30 _x29 _x7
  have h4 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h3)
  have h5 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h6 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h8 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h9 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h10 : ¬ p true 4 5 := fun t => c14913 h t _x34 _x25 _x30 _x29 _x7
  have h11 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h10)
  have h12 : ¬ p false 0 6 := fun t => c550 h t h4 h7 h5 h11 h2
  have h13 : ¬ p false 1 6 := fun t => c560 h h0 h4 h7 t h2 h11
  have h14 : p true 0 6 := Classical.byContradiction (fun t => c6 h h12 t)
  have h15 : ¬ p true 0 1 := fun t => c14917 h t h10 _x34 _x25 h1 h3 _x30 h6 _x29 h8
  have h16 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h15)
  have h17 : ¬ p false 0 2 := fun t => c4881 h h0 h4 h16 t
  have h18 : ¬ p false 3 6 := fun t => c520 h h4 h16 h5 h11 h2 t
  have h19 : p true 0 2 := Classical.byContradiction (fun t => c2 h h17 t)
  have h20 : p true 3 6 := Classical.byContradiction (fun t => c18 h h18 t)
  have h21 : ¬ p false 3 5 := fun t => c14918 h t _x34 _x25 _x30 _x29 _x7
  have h22 : p true 3 5 := Classical.byContradiction (fun t => c17 h h21 t)
  have h23 : ¬ p true 1 5 := fun t => c315 h h14 h19 h8 t h22 h20
  have h24 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h23)
  have h25 : ¬ p false 2 3 := fun t => c66 h h4 h16 h24 h11 h9 t
  have h26 : ¬ p false 4 6 := fun t => c556 h h0 h4 h7 h24 h2 t
  have h27 : ¬ p false 2 5 := fun t => c112 h h0 h4 h7 h24 t h9
  exact c14815 h h12 h13 h25 h26 h11 h17 h27 h16 h4 h5 _x7
theorem c14920 (_x17 : p false 3 5) (_x27 : p true 0 6) (_x40 : p true 4 5) (_x34 : p true 2 4) (_x4 : p false 0 4) (_x21 : p false 5 6) (_x3 : p false 0 3) (_x9 : p false 1 4) (_x37 : p true 3 4) (_x8 : p false 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p false 0 6 := fun t => c586 h t _x4 _x9 _x8 _x17 _x21
  have h1 : ¬ p false 1 6 := fun t => c576 h _x4 _x3 _x17 _x21 t _x9
  have h2 : p true 1 6 := Classical.byContradiction (fun t => c11 h h1 t)
  have h3 : ¬ p true 0 5 := fun t => c501 h _x27 t _x40 _x34 _x28 h2
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h5 : ¬ p false 3 6 := fun t => c588 h h4 _x4 _x9 _x8 t _x21
  have h6 : p true 3 6 := Classical.byContradiction (fun t => c18 h h5 t)
  have h7 : ¬ p true 0 1 := fun t => c147 h _x27 t _x28 _x34 _x37 h6
  have h8 : ¬ p true 2 5 := fun t => c771 h h2 _x28 t _x40 _x37 h6
  have h9 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h7)
  have h10 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h8)
  have h11 : ¬ p false 2 3 := fun t => c132 h h4 _x4 _x9 _x8 t h10
  exact c8548 h _x4 h11 _x9 _x21 h5 h10 h9 _x17 h0 _x3
theorem c14921 (_x22 : p true 0 1) (_x38 : p true 3 5) (_x27 : p true 0 6) (_x34 : p true 2 4) (_x4 : p false 0 4) (_x21 : p false 5 6) (_x9 : p false 1 4) (_x37 : p true 3 4) (_x8 : p false 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 3 6 := fun t => c147 h _x27 _x22 _x28 _x34 _x37 t
  have h1 : ¬ p true 0 5 := fun t => c27 h t _x22 _x28 _x34 _x37 _x38
  have h2 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h0)
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  exact c588 h h3 _x4 _x9 _x8 h2 _x21
theorem c14922 (_x27 : p true 0 6) (_x40 : p true 4 5) (_x25 : ¬ p true 0 4) (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 2 4 := Classical.byContradiction (fun t => c14919 h t _x25 _x30 _x29 _x7)
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h2 : ¬ p true 5 6 := fun t => c14905 h t _x30 _x29 _x7
  have h3 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h2)
  have h4 : ¬ p true 0 3 := fun t => c14780 h t _x30 _x29 _x7
  have h5 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h4)
  have h6 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h7 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h9 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h10 : ¬ p false 3 5 := fun t => c14920 h t _x27 _x40 h0 h1 h3 h5 h6 h7 h8 h9
  have h11 : p true 3 5 := Classical.byContradiction (fun t => c17 h h10 t)
  have h12 : ¬ p true 0 1 := fun t => c14921 h t h11 _x27 h0 h1 h3 h6 h7 h8 h9
  have h13 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h12)
  have h14 : ¬ p false 0 2 := fun t => c4881 h h1 h5 h13 t
  have h15 : p true 0 2 := Classical.byContradiction (fun t => c2 h h14 t)
  have h16 : ¬ p true 3 6 := fun t => c639 h _x27 h15 h0 _x40 h11 t
  have h17 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h16)
  have h18 : ¬ p false 0 5 := fun t => c588 h t h1 h6 h8 h17 h3
  have h19 : ¬ p false 1 5 := fun t => c584 h h1 h5 h17 h3 t h6
  have h20 : p true 0 5 := Classical.byContradiction (fun t => c5 h h18 t)
  have h21 : ¬ p true 1 6 := fun t => c501 h _x27 h20 _x40 h0 h9 t
  have h22 : ¬ p true 2 6 := fun t => c737 h _x27 h20 h11 h7 h0 t
  have h23 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h21)
  have h24 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h22)
  have h25 : ¬ p false 2 3 := fun t => c240 h h1 h5 t h24 h23 h6
  exact c12518 h h17 h10 h6 h25 h1 h24 h3 h14 h19 h13 _x7 h8
theorem c14923 (_x13 : p false 2 4) (_x2 : ¬ p false 0 2) (_x1 : p false 0 1) (_x10 : ¬ p false 1 5) (_x5 : ¬ p false 0 5) (_x19 : ¬ p false 4 5) (_x17 : ¬ p false 3 5) (_x20 : p false 4 6) (_x6 : p false 0 6) (_x3 : p false 0 3) (_x9 : p false 1 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 2 6 := fun t => c230 h _x6 _x3 _x8 _x9 _x13 t
  have h1 : ¬ p false 2 3 := fun t => c154 h _x6 _x1 _x8 t _x13 _x20
  exact c1531 h _x2 _x7 h1 h0 _x5 _x10 _x17 _x19
theorem c14924 (_x27 : ¬ p true 0 6) (_x25 : ¬ p true 0 4) (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 2 4 := Classical.byContradiction (fun t => c14919 h t _x25 _x30 _x29 _x7)
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h2 : ¬ p true 5 6 := fun t => c14905 h t _x30 _x29 _x7
  have h3 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h2)
  have h4 : ¬ p true 0 3 := fun t => c14780 h t _x30 _x29 _x7
  have h5 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h4)
  have h6 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h7 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h9 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h10 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h11 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 _x27)
  have h12 : ¬ p false 3 5 := fun t => c586 h h10 h1 h6 h8 t h3
  have h13 : ¬ p false 4 5 := fun t => c550 h h10 h5 h8 h6 t h3
  have h14 : ¬ p false 0 5 := fun t => c552 h t h5 h8 h6 h11 h3
  have h15 : ¬ p false 1 5 := fun t => c556 h h1 h5 h8 t h3 h11
  have h16 : p true 3 5 := Classical.byContradiction (fun t => c17 h h12 t)
  have h17 : p true 0 5 := Classical.byContradiction (fun t => c5 h h14 t)
  have h18 : ¬ p true 0 1 := fun t => c27 h h17 t h9 h0 h7 h16
  have h19 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h18)
  have h20 : ¬ p false 0 2 := fun t => c4881 h h1 h5 h19 t
  have h21 : ¬ p false 2 4 := fun t => c14923 h t h20 h19 h15 h14 h13 h12 h11 h10 h5 h6 h8 _x7
  have h22 : p false 2 3 := Classical.byContradiction (fun t => c1536 h h20 _x7 t h21 h14 h15 h12 h13)
  have h23 : p false 2 6 := Classical.byContradiction (fun t => c1526 h h20 _x7 h21 t h14 h15 h12 h13)
  exact c13325 h h23 h11 h21 h1 h22 h19 _x7
theorem c14925 (_x22 : p true 0 1) (_x40 : ¬ p true 4 5) (_x27 : p true 0 6) (_x34 : p true 2 4) (_x25 : ¬ p true 0 4) (_x21 : p false 5 6) (_x24 : ¬ p true 0 3) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h1 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h2 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : ¬ p true 3 6 := fun t => c147 h _x27 _x22 _x28 _x34 _x37 t
  have h5 : ¬ p true 3 5 := fun t => c14921 h _x22 t _x27 _x34 h0 _x21 h2 _x37 h3 _x28
  have h6 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h4)
  have h7 : p true 4 6 := Classical.byContradiction (fun t => c1649 h _x24 _x29 h5 h4 _x25 _x30 _x40 t)
  have h8 : ¬ p false 0 5 := fun t => c588 h t h0 h2 h3 h6 _x21
  have h9 : ¬ p false 1 5 := fun t => c584 h h0 h1 h6 _x21 t h2
  have h10 : p true 0 5 := Classical.byContradiction (fun t => c5 h h8 t)
  have h11 : p true 1 5 := Classical.byContradiction (fun t => c10 h h9 t)
  exact c491 h _x27 h10 h11 _x28 _x34 h7
theorem c14926 (_x26 : p true 0 5) (_x17 : p false 3 5) (_x39 : p true 3 6) (_x2 : ¬ p false 0 2) (_x1 : p false 0 1) (_x11 : ¬ p false 1 6) (_x6 : ¬ p false 0 6) (_x27 : p true 0 6) (_x34 : p true 2 4) (_x21 : p false 5 6) (_x3 : p false 0 3) (_x9 : p false 1 4) (_x37 : p true 3 4) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 4 6 := fun t => c524 h _x3 _x1 _x9 t _x21 _x17
  have h1 : ¬ p true 2 5 := fun t => c733 h _x27 _x26 t _x34 _x37 _x39
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h1)
  have h3 : ¬ p false 2 4 := fun t => c48 h _x3 _x1 _x9 t h2 _x17
  exact c14443 h _x11 h3 _x1 h0 _x2 h2 _x26 _x6 _x9 _x3 _x21 _x7
theorem c14927 (_x13 : p false 2 4) (_x5 : p false 0 5) (_x20 : ¬ p false 4 6) (_x17 : p false 3 5) (_x2 : ¬ p false 0 2) (_x1 : p false 0 1) (_x11 : ¬ p false 1 6) (_x6 : ¬ p false 0 6) (_x19 : p false 4 5) (_x3 : p false 0 3) (_x9 : p false 1 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 2 5 := fun t => c110 h _x5 _x3 _x8 _x9 _x13 t
  have h1 : ¬ p false 2 3 := fun t => c46 h _x5 _x1 _x9 _x13 t _x17
  exact c14815 h _x6 _x11 h1 _x20 _x19 _x2 h0 _x1 _x3 _x9 _x7
theorem c14928 (_x17 : p false 3 5) (_x25 : ¬ p true 0 4) (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p true 0 3 := fun t => c14780 h t _x30 _x29 _x7
  have h1 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h0)
  have h2 : ¬ p true 5 6 := fun t => c14905 h t _x30 _x29 _x7
  have h3 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h2)
  have h4 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h5 : p true 0 6 := Classical.byContradiction (fun t => c14924 h t _x25 _x30 _x29 _x7)
  have h6 : ¬ p true 4 5 := fun t => c14922 h h5 t _x25 _x30 _x29 _x7
  have h7 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h6)
  have h8 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h9 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h10 : p true 2 4 := Classical.byContradiction (fun t => c14919 h t _x25 _x30 _x29 _x7)
  have h11 : ¬ p true 0 1 := fun t => c14925 h t h6 h5 h10 _x25 h3 h0 _x30 h9 _x29 h8
  have h12 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h11)
  have h13 : ¬ p false 3 6 := fun t => c520 h h1 h12 h4 h7 h3 t
  have h14 : p true 3 6 := Classical.byContradiction (fun t => c18 h h13 t)
  have h15 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h16 : ¬ p false 0 2 := fun t => c4881 h h15 h1 h12 t
  have h17 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h18 : ¬ p false 1 6 := fun t => c560 h h15 h1 h17 t h3 h7
  have h19 : ¬ p false 0 6 := fun t => c550 h t h1 h17 h4 h7 h3
  have h20 : ¬ p false 4 6 := fun t => c524 h h1 h12 h4 t h3 _x17
  have h21 : ¬ p true 0 5 := fun t => c14926 h t _x17 h14 h16 h12 h18 h19 h5 h10 h3 h1 h4 h9 _x7
  have h22 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h21)
  have h23 : ¬ p false 2 4 := fun t => c14927 h t h22 h20 _x17 h16 h12 h18 h19 h7 h1 h4 h17 _x7
  have h24 : p false 2 3 := Classical.byContradiction (fun t => c1586 h h16 _x7 t h23 h19 h18 h13 h20)
  have h25 : p false 2 5 := Classical.byContradiction (fun t => c14855 h h22 t h7 h23 h12 h15 _x17 h1 h4 h17 _x7)
  exact c132 h h22 h15 h4 h17 h24 h25
theorem c14929 (_x25 : ¬ p true 0 4) (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p true 5 6 := fun t => c14905 h t _x30 _x29 _x7
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h0)
  have h2 : ¬ p true 0 3 := fun t => c14780 h t _x30 _x29 _x7
  have h3 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h2)
  have h4 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h5 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h8 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h9 : p true 2 4 := Classical.byContradiction (fun t => c14919 h t _x25 _x30 _x29 _x7)
  have h10 : p true 0 6 := Classical.byContradiction (fun t => c14924 h t _x25 _x30 _x29 _x7)
  have h11 : ¬ p true 4 5 := fun t => c14922 h h10 t _x25 _x30 _x29 _x7
  have h12 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h11)
  have h13 : ¬ p false 0 6 := fun t => c550 h t h3 h6 h4 h12 h1
  have h14 : ¬ p false 1 6 := fun t => c560 h h8 h3 h6 t h1 h12
  have h15 : p true 1 6 := Classical.byContradiction (fun t => c11 h h14 t)
  have h16 : ¬ p true 0 1 := fun t => c14925 h t h11 h10 h9 _x25 h1 h2 _x30 h5 _x29 h7
  have h17 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h16)
  have h18 : ¬ p false 0 2 := fun t => c4881 h h8 h3 h17 t
  have h19 : ¬ p false 3 6 := fun t => c520 h h3 h17 h4 h12 h1 t
  have h20 : p true 0 2 := Classical.byContradiction (fun t => c2 h h18 t)
  have h21 : p true 3 6 := Classical.byContradiction (fun t => c18 h h19 t)
  have h22 : ¬ p false 3 5 := fun t => c14928 h t _x25 _x30 _x29 _x7
  have h23 : p true 3 5 := Classical.byContradiction (fun t => c17 h h22 t)
  have h24 : ¬ p true 1 5 := fun t => c315 h h10 h20 h7 t h23 h21
  have h25 : ¬ p true 0 5 := fun t => c319 h t h20 h7 h15 h21 h23
  have h26 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h24)
  have h27 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h25)
  have h28 : ¬ p false 4 6 := fun t => c556 h h8 h3 h6 h26 h1 t
  have h29 : p true 4 6 := Classical.byContradiction (fun t => c20 h h28 t)
  have h30 : ¬ p true 2 5 := fun t => c767 h h15 h7 t h23 h5 h29
  have h31 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h30)
  have h32 : ¬ p false 2 4 := fun t => c110 h h27 h3 h6 h4 t h31
  have h33 : ¬ p false 2 3 := fun t => c132 h h27 h8 h4 h6 t h31
  exact c1586 h h18 _x7 h33 h32 h13 h14 h19 h28
theorem c14930 (_x17 : p false 3 5) (_x26 : p true 0 5) (_x40 : p true 4 5) (_x27 : p true 0 6) (_x13 : p false 2 4) (_x25 : p true 0 4) (_x21 : p false 5 6) (_x3 : p false 0 3) (_x9 : p false 1 4) (_x37 : p true 3 4) (_x8 : p false 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p false 2 6 := fun t => c816 h _x9 _x8 _x17 _x21 t _x13
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c15 h h0 t)
  have h2 : ¬ p true 1 5 := fun t => c483 h _x27 _x25 _x40 t _x28 h1
  have h3 : ¬ p true 2 3 := fun t => c741 h _x27 _x26 _x40 _x37 t h1
  have h4 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h2)
  have h5 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h3)
  have h6 : ¬ p false 0 2 := fun t => c92 h _x3 t _x13 _x9 h4 _x17
  have h7 : ¬ p false 3 6 := fun t => c828 h h4 _x9 _x13 h5 t _x21
  have h8 : ¬ p false 1 6 := fun t => c826 h t _x9 _x13 h5 _x17 _x21
  have h9 : p true 0 2 := Classical.byContradiction (fun t => c2 h h6 t)
  have h10 : p true 3 6 := Classical.byContradiction (fun t => c18 h h7 t)
  have h11 : p true 1 6 := Classical.byContradiction (fun t => c11 h h8 t)
  exact c199 h _x25 h9 _x28 h11 h10 _x37
theorem c14931 (_x22 : p true 0 1) (_x38 : p true 3 5) (_x26 : p true 0 5) (_x40 : p true 4 5) (_x27 : p true 0 6) (_x34 : ¬ p true 2 4) (_x25 : p true 0 4) (_x21 : p false 5 6) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : ¬ p true 2 5 := fun t => c31 h _x25 _x22 _x28 t _x38 _x37
  have h4 : ¬ p true 2 3 := fun t => c25 h _x25 _x22 _x28 t _x38 _x40
  have h5 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h3)
  have h6 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h4)
  have h7 : ¬ p false 3 6 := fun t => c824 h h1 h2 t _x21 h5 h0
  have h8 : ¬ p false 4 6 := fun t => c796 h h1 h2 h6 h5 _x21 t
  have h9 : p true 3 6 := Classical.byContradiction (fun t => c18 h h7 t)
  have h10 : p true 4 6 := Classical.byContradiction (fun t => c20 h h8 t)
  have h11 : ¬ p true 2 6 := fun t => c151 h _x25 _x22 _x28 t h9 _x37
  exact c14565 h _x22 _x38 _x34 h11 _x26 h3 h10 _x27 _x30 _x37 _x29 _x28
theorem c14932 (_x4 : p false 0 4) (_x1 : p false 0 1) (_x38 : p true 3 5) (_x26 : p true 0 5) (_x13 : p false 2 4) (_x25 : p true 0 4) (_x21 : p false 5 6) (_x3 : p false 0 3) (_x37 : p true 3 4) (_x8 : p false 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p false 0 2 := fun t => c4881 h _x4 _x3 _x1 t
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c2 h h0 t)
  have h2 : ¬ p true 1 5 := fun t => c79 h _x25 h1 _x28 t _x38 _x37
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h2)
  have h4 : ¬ p false 2 6 := fun t => c414 h _x4 _x1 h3 _x21 t _x13
  have h5 : ¬ p false 4 6 := fun t => c556 h _x4 _x3 _x8 h3 _x21 t
  have h6 : p true 2 6 := Classical.byContradiction (fun t => c15 h h4 t)
  have h7 : p true 4 6 := Classical.byContradiction (fun t => c20 h h5 t)
  exact c663 h _x26 h1 h6 h7 _x37 _x38
theorem c14933 (_x2 : p false 0 2) (_x20 : p false 4 6) (_x1 : p false 0 1) (_x38 : p true 3 5) (_x27 : p true 0 6) (_x25 : p true 0 4) (_x21 : p false 5 6) (_x3 : p false 0 3) (_x9 : p false 1 4) (_x37 : p true 3 4) (_x8 : p false 1 3) : False := by
  have h0 : ¬ p false 2 5 := fun t => c404 h _x2 _x1 _x9 _x20 _x21 t
  have h1 : ¬ p false 2 6 := fun t => c224 h _x3 _x2 t _x20 _x9 _x8
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h h0 t)
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c15 h h1 t)
  exact c719 h _x27 _x25 _x37 _x38 h2 h3
theorem c14934 (_x20 : p false 4 6) (_x22 : ¬ p true 0 1) (_x5 : ¬ p false 0 5) (_x40 : p true 4 5) (_x27 : p true 0 6) (_x13 : p false 2 4) (_x25 : p true 0 4) (_x42 : ¬ p true 5 6) (_x3 : p false 0 3) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h2 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h3 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h4 : ¬ p false 3 5 := fun t => c14930 h t h2 _x40 _x27 _x13 _x25 h1 _x3 h3 _x37 h0 _x28
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17 h h4 t)
  have h6 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h7 : ¬ p false 0 4 := fun t => c14932 h t h6 h5 h2 _x13 _x25 h1 _x3 _x37 h0 _x28
  have h8 : ¬ p false 0 2 := fun t => c14933 h t _x20 h6 h5 _x27 _x25 h1 _x3 h3 _x37 h0
  have h9 : p true 0 2 := Classical.byContradiction (fun t => c2 h h8 t)
  have h10 : ¬ p true 1 5 := fun t => c79 h _x25 h9 _x28 t h5 _x37
  have h11 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h10)
  have h12 : ¬ p false 2 3 := fun t => c792 h h11 h0 t _x13 _x20 h1
  have h13 : ¬ p false 3 4 := fun t => c536 h _x3 h6 h11 h1 _x20 t
  have h14 : p true 2 3 := Classical.byContradiction (fun t => c12 h h12 t)
  have h15 : ¬ p false 2 5 := fun t => c14703 h t h8 h7 h13 h12 _x5 h6 h4 h1 _x13 h3 h0
  have h16 : ¬ p true 2 6 := fun t => c725 h _x27 _x25 _x40 h5 h14 t
  have h17 : p true 2 5 := Classical.byContradiction (fun t => c14 h h15 t)
  exact c14705 h h17 _x40 _x29 h9 h10 h14 _x22 h5 _x42 h16 _x25 _x30
theorem c14935 (_x35 : p true 2 5) (_x39 : p true 3 6) (_x41 : p true 4 6) (_x22 : ¬ p true 0 1) (_x38 : p true 3 5) (_x40 : p true 4 5) (_x27 : p true 0 6) (_x34 : ¬ p true 2 4) (_x25 : p true 0 4) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 2 6 := fun t => c719 h _x27 _x25 _x37 _x38 _x35 t
  have h1 : ¬ p true 1 6 := fun t => c485 h _x27 _x25 _x40 _x35 _x28 t
  have h2 : ¬ p true 2 3 := fun t => c723 h _x27 _x25 _x40 _x35 t _x39
  exact c13795 h h0 _x34 _x30 _x39 h2 _x41 _x22 _x25 _x38 h1 _x29
theorem c14936 (_x39 : p true 3 6) (_x2 : p false 0 2) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x40 : p true 4 5) (_x27 : p true 0 6) (_x34 : ¬ p true 2 4) (_x25 : p true 0 4) (_x21 : p false 5 6) (_x3 : p false 0 3) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h3 : ¬ p false 3 5 := fun t => c14930 h t _x26 _x40 _x27 h2 _x25 _x21 _x3 h1 _x37 h0 _x28
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h h3 t)
  have h5 : ¬ p true 0 1 := fun t => c14931 h t h4 _x26 _x40 _x27 _x34 _x25 _x21 _x30 _x37 _x29 _x28
  have h6 : ¬ p true 2 5 := fun t => c14935 h t _x39 _x41 h5 h4 _x40 _x27 _x34 _x25 _x30 _x37 _x29 _x28
  have h7 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h6)
  have h8 : ¬ p false 1 6 := fun t => c336 h _x3 _x2 h7 _x21 t h0
  have h9 : p true 1 6 := Classical.byContradiction (fun t => c11 h h8 t)
  have h10 : ¬ p true 2 3 := fun t => c261 h _x27 _x25 _x37 t _x28 h9
  have h11 : ¬ p true 1 5 := fun t => c599 h _x27 _x25 _x37 h4 t h9
  have h12 : ¬ p true 0 2 := fun t => c319 h _x26 t _x28 h9 _x39 h4
  exact c1211 h h5 _x29 _x30 h11 h12 h10 _x34 h6
theorem c14937 (_x2 : p false 0 2) (_x20 : ¬ p false 4 6) (_x5 : ¬ p false 0 5) (_x40 : p true 4 5) (_x27 : p true 0 6) (_x34 : ¬ p true 2 4) (_x25 : p true 0 4) (_x21 : p false 5 6) (_x3 : p false 0 3) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h5 : ¬ p false 3 5 := fun t => c14930 h t h1 _x40 _x27 h4 _x25 _x21 _x3 h3 _x37 h2 _x28
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h h5 t)
  have h7 : ¬ p true 0 1 := fun t => c14931 h t h6 h1 _x40 _x27 _x34 _x25 _x21 _x30 _x37 _x29 _x28
  have h8 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h7)
  have h9 : ¬ p true 3 6 := fun t => c14936 h t _x2 h0 h1 _x40 _x27 _x34 _x25 _x21 _x3 _x30 _x37 _x29 _x28
  have h10 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h9)
  have h11 : ¬ p false 4 5 := fun t => c520 h _x3 h8 h3 t _x21 h10
  have h12 : ¬ p false 0 6 := fun t => c210 h t _x2 h4 h3 h2 h10
  have h13 : ¬ p false 2 5 := fun t => c824 h h3 h2 h10 _x21 t h4
  have h14 : ¬ p false 2 6 := fun t => c168 h _x3 h8 h3 h4 t h10
  have h15 : ¬ p false 1 6 := fun t => c212 h _x3 _x2 h4 h3 t h10
  exact c1870 h _x5 h13 h5 h11 h12 h15 h14 _x20
theorem c14938 (_x5 : ¬ p false 0 5) (_x40 : p true 4 5) (_x27 : p true 0 6) (_x34 : ¬ p true 2 4) (_x25 : p true 0 4) (_x42 : ¬ p true 5 6) (_x3 : p false 0 3) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h2 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h5 : ¬ p false 3 5 := fun t => c14930 h t h4 _x40 _x27 h0 _x25 h1 _x3 h2 _x37 h3 _x28
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h h5 t)
  have h7 : ¬ p true 0 1 := fun t => c14931 h t h6 h4 _x40 _x27 _x34 _x25 h1 _x30 _x37 _x29 _x28
  have h8 : ¬ p false 4 6 := fun t => c14934 h t h7 _x5 _x40 _x27 h0 _x25 _x42 _x3 _x30 _x37 _x29 _x28
  have h9 : p true 4 6 := Classical.byContradiction (fun t => c20 h h8 t)
  have h10 : ¬ p false 0 2 := fun t => c14937 h t h8 _x5 _x40 _x27 _x34 _x25 h1 _x3 _x30 _x37 _x29 _x28
  have h11 : p true 0 2 := Classical.byContradiction (fun t => c2 h h10 t)
  have h12 : ¬ p true 1 5 := fun t => c79 h _x25 h11 _x28 t h6 _x37
  have h13 : ¬ p true 1 6 := fun t => c439 h h4 h11 _x28 t h9 _x40
  have h14 : ¬ p true 2 5 := fun t => c647 h _x27 h11 t h6 _x37 h9
  have h15 : ¬ p true 2 3 := fun t => c627 h _x27 h11 t h6 _x40 h9
  have h16 : ¬ p true 2 6 := fun t => c663 h h4 h11 t h9 _x37 h6
  exact c1187 h _x29 _x30 h12 h13 h15 _x34 h14 h16
theorem c14939 (_x40 : p true 4 5) (_x27 : p true 0 6) (_x34 : ¬ p true 2 4) (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c14929 h t _x30 _x29 _x7)
  have h2 : ¬ p true 5 6 := fun t => c14905 h t _x30 _x29 _x7
  have h3 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h2)
  have h4 : ¬ p true 0 3 := fun t => c14780 h t _x30 _x29 _x7
  have h5 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h4)
  have h6 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h7 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h9 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h10 : p false 0 5 := Classical.byContradiction (fun t => c14938 h t _x40 _x27 _x34 h1 h2 h5 _x30 h7 _x29 h9)
  have h11 : ¬ p false 4 6 := fun t => c552 h h10 h5 h8 h6 t h3
  have h12 : ¬ p true 0 1 := fun t => c14909 h h10 t _x27 _x40 h0 h3 h5 h6 h8 h9
  have h13 : ¬ p false 2 5 := fun t => c110 h h10 h5 h8 h6 h0 t
  have h14 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h12)
  have h15 : p true 2 5 := Classical.byContradiction (fun t => c14 h h13 t)
  have h16 : ¬ p false 2 6 := fun t => c396 h h10 h14 h6 h0 t h3
  have h17 : ¬ p true 1 6 := fun t => c485 h _x27 h1 _x40 h15 h9 t
  have h18 : p true 2 6 := Classical.byContradiction (fun t => c15 h h16 t)
  have h19 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h17)
  have h20 : ¬ p true 1 5 := fun t => c483 h _x27 h1 _x40 t h9 h18
  have h21 : ¬ p true 3 5 := fun t => c719 h _x27 h1 h7 t h15 h18
  have h22 : ¬ p false 3 4 := fun t => c564 h h10 h5 t h6 h19 h3
  have h23 : ¬ p false 0 2 := fun t => c444 h h10 t h0 h6 h19 h3
  have h24 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h20)
  have h25 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h21)
  have h26 : p true 0 2 := Classical.byContradiction (fun t => c2 h h23 t)
  have h27 : ¬ p false 2 3 := fun t => c118 h h10 h5 t h0 h6 h24
  have h28 : ¬ p false 0 4 := fun t => c576 h t h5 h25 h3 h19 h6
  have h29 : ¬ p true 3 6 := fun t => c651 h _x27 h26 h15 _x40 h7 t
  have h30 : p false 4 5 := Classical.byContradiction (fun t => c1463 h _x7 h27 h13 h16 h28 h22 t h11)
  have h31 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h29)
  exact c520 h h5 h14 h6 h30 h3 h31
theorem c14940 (_x15 : ¬ p false 2 6) (_x22 : p true 0 1) (_x5 : ¬ p false 0 5) (_x40 : ¬ p true 4 5) (_x34 : ¬ p true 2 4) (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h1 : ¬ p true 5 6 := fun t => c14905 h t _x30 _x29 _x7
  have h2 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h1)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : ¬ p true 0 3 := fun t => c14780 h t _x30 _x29 _x7
  have h5 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h4)
  have h6 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h7 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h8 : ¬ p false 0 6 := fun t => c550 h t h5 h3 h6 h7 h2
  have h9 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h10 : p true 0 4 := Classical.byContradiction (fun t => c14929 h t _x30 _x29 _x7)
  have h11 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h12 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h13 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h14 : ¬ p true 3 6 := fun t => c151 h h10 _x22 h12 h13 t h11
  have h15 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h14)
  have h16 : ¬ p false 0 1 := fun t => c520 h h5 t h6 h7 h2 h15
  have h17 : ¬ p false 2 5 := fun t => c824 h h6 h3 h15 h2 t h9
  have h18 : p true 2 5 := Classical.byContradiction (fun t => c14 h h17 t)
  have h19 : ¬ p true 3 5 := fun t => c31 h h10 _x22 h12 h18 t h11
  have h20 : p true 4 6 := Classical.byContradiction (fun t => c1647 h h4 _x29 h19 h14 _x30 _x34 _x40 t)
  have h21 : ¬ p false 1 6 := fun t => c14438 h h16 t h20 h17 _x5 h8 h5 h2 _x15 h3 _x7
  have h22 : ¬ p true 1 6 := fun t => c487 h h0 h10 h20 t h12 h18
  exact c11 h h21 h22
theorem c14941 (_x22 : p true 0 1) (_x5 : ¬ p false 0 5) (_x27 : p true 0 6) (_x34 : ¬ p true 2 4) (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p true 4 5 := fun t => c14939 h t _x27 _x34 _x30 _x29 _x7
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h0)
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h3 : p true 0 4 := Classical.byContradiction (fun t => c14929 h t _x30 _x29 _x7)
  have h4 : ¬ p true 5 6 := fun t => c14905 h t _x30 _x29 _x7
  have h5 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h4)
  have h6 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h7 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h9 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h10 : p false 2 6 := Classical.byContradiction (fun t => c14940 h t _x22 _x5 h0 _x34 _x30 _x29 _x7)
  have h11 : ¬ p false 2 3 := fun t => c800 h h6 h8 t h10 h5 h1
  have h12 : ¬ p false 4 6 := fun t => c14699 h t _x22 h5 h10 h2 h3 h6 _x29 _x7
  have h13 : p true 2 3 := Classical.byContradiction (fun t => c12 h h11 t)
  have h14 : p true 4 6 := Classical.byContradiction (fun t => c20 h h12 t)
  exact c143 h _x27 _x22 h9 h13 h7 h14
theorem c14942 (_x17 : p false 3 5) (_x39 : p true 3 6) (_x1 : p false 0 1) (_x26 : p true 0 5) (_x13 : p false 2 4) (_x25 : p true 0 4) (_x21 : p false 5 6) (_x3 : p false 0 3) (_x9 : p false 1 4) (_x37 : p true 3 4) (_x8 : p false 1 3) : False := by
  have h0 : ¬ p false 2 6 := fun t => c816 h _x9 _x8 _x17 _x21 t _x13
  have h1 : ¬ p false 2 5 := fun t => c48 h _x3 _x1 _x9 _x13 t _x17
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h h0 t)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h h1 t)
  exact c721 h _x26 _x25 _x37 _x39 h2 h3
theorem c14943 (_x20 : p false 4 6) (_x1 : p false 0 1) (_x5 : ¬ p false 0 5) (_x19 : p false 4 5) (_x27 : p true 0 6) (_x13 : p false 2 4) (_x25 : p true 0 4) (_x21 : p false 5 6) (_x3 : p false 0 3) (_x9 : p false 1 4) (_x37 : p true 3 4) (_x8 : p false 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h1 : ¬ p false 3 6 := fun t => c520 h _x3 _x1 _x9 _x19 _x21 t
  have h2 : p true 3 6 := Classical.byContradiction (fun t => c18 h h1 t)
  have h3 : ¬ p false 3 5 := fun t => c14942 h t h2 _x1 h0 _x13 _x25 _x21 _x3 _x9 _x37 _x8
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h h3 t)
  have h5 : ¬ p false 0 4 := fun t => c14932 h t _x1 h4 h0 _x13 _x25 _x21 _x3 _x37 _x8 _x28
  have h6 : ¬ p false 0 6 := fun t => c550 h t _x3 _x8 _x9 _x19 _x21
  have h7 : ¬ p false 0 2 := fun t => c14933 h t _x20 _x1 h4 _x27 _x25 _x21 _x3 _x9 _x37 _x8
  have h8 : p true 0 2 := Classical.byContradiction (fun t => c2 h h7 t)
  have h9 : ¬ p true 1 6 := fun t => c199 h _x25 h8 _x28 t h2 _x37
  have h10 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h9)
  have h11 : ¬ p false 2 3 := fun t => c186 h _x3 _x1 h10 _x20 _x13 t
  have h12 : ¬ p false 3 4 := fun t => c548 h _x3 _x1 h10 _x21 _x19 t
  exact c962 h h7 h5 _x5 h6 h11 h12 h3 h1
theorem c14944 (_x2 : p false 0 2) (_x20 : ¬ p false 4 6) (_x17 : ¬ p false 3 5) (_x1 : p false 0 1) (_x5 : ¬ p false 0 5) (_x19 : p false 4 5) (_x13 : p false 2 4) (_x21 : p false 5 6) (_x3 : p false 0 3) (_x9 : p false 1 4) (_x8 : p false 1 3) : False := by
  have h0 : ¬ p false 0 6 := fun t => c550 h t _x3 _x8 _x9 _x19 _x21
  have h1 : ¬ p false 1 6 := fun t => c428 h _x2 _x1 t _x21 _x19 _x13
  have h2 : ¬ p false 2 5 := fun t => c104 h _x3 _x2 t _x19 _x9 _x8
  have h3 : ¬ p false 1 5 := fun t => c96 h _x3 _x2 _x13 _x19 t _x8
  have h4 : ¬ p false 2 6 := fun t => c400 h _x2 _x1 _x9 _x19 _x21 t
  exact c1885 h _x5 h3 h2 _x17 h0 h1 h4 _x20
theorem c14945 (_x5 : ¬ p false 0 5) (_x27 : p true 0 6) (_x34 : ¬ p true 2 4) (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p true 4 5 := fun t => c14939 h t _x27 _x34 _x30 _x29 _x7
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h0)
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h3 : p true 0 4 := Classical.byContradiction (fun t => c14929 h t _x30 _x29 _x7)
  have h4 : ¬ p true 5 6 := fun t => c14905 h t _x30 _x29 _x7
  have h5 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h4)
  have h6 : ¬ p true 0 3 := fun t => c14780 h t _x30 _x29 _x7
  have h7 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h6)
  have h8 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h9 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h10 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h11 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h12 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h13 : ¬ p true 0 1 := fun t => c14941 h t _x5 _x27 _x34 _x30 _x29 _x7
  have h14 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h13)
  have h15 : ¬ p false 3 6 := fun t => c520 h h7 h14 h8 h1 h5 t
  have h16 : p true 3 6 := Classical.byContradiction (fun t => c18 h h15 t)
  have h17 : ¬ p false 3 5 := fun t => c14942 h t h16 h14 h12 h2 h3 h5 h7 h8 h9 h10
  have h18 : p true 3 5 := Classical.byContradiction (fun t => c17 h h17 t)
  have h19 : ¬ p false 0 4 := fun t => c14932 h t h14 h18 h12 h2 h3 h5 h7 h9 h10 h11
  have h20 : ¬ p false 4 6 := fun t => c14943 h t h14 _x5 h1 _x27 h2 h3 h5 h7 h8 h9 h10 h11
  have h21 : p true 4 6 := Classical.byContradiction (fun t => c20 h h20 t)
  have h22 : ¬ p false 0 2 := fun t => c14944 h t h20 h17 h14 _x5 h1 h2 h5 h7 h8 h10
  have h23 : p true 0 2 := Classical.byContradiction (fun t => c2 h h22 t)
  have h24 : ¬ p true 1 6 := fun t => c199 h h3 h23 h11 t h16 h9
  have h25 : ¬ p true 2 5 := fun t => c647 h _x27 h23 t h18 h9 h21
  have h26 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h24)
  have h27 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h25)
  have h28 : ¬ p false 2 3 := fun t => c790 h h26 h10 t h2 h1 h5
  have h29 : ¬ p false 3 4 := fun t => c548 h h7 h14 h26 h5 h1 t
  exact c14703 h h27 h22 h19 h29 h28 _x5 h14 h17 h5 h2 h8 h10
theorem c14946 (_x22 : p true 0 1) (_x5 : p false 0 5) (_x19 : p false 4 5) (_x27 : p true 0 6) (_x13 : p false 2 4) (_x25 : p true 0 4) (_x21 : p false 5 6) (_x3 : p false 0 3) (_x9 : p false 1 4) (_x37 : p true 3 4) (_x8 : p false 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p false 2 5 := fun t => c110 h _x5 _x3 _x8 _x9 _x13 t
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h h0 t)
  have h2 : ¬ p false 4 6 := fun t => c552 h _x5 _x3 _x8 _x9 t _x21
  have h3 : p true 4 6 := Classical.byContradiction (fun t => c20 h h2 t)
  have h4 : ¬ p true 2 3 := fun t => c143 h _x27 _x22 _x28 t _x37 h3
  have h5 : ¬ p true 3 5 := fun t => c31 h _x25 _x22 _x28 h1 t _x37
  have h6 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h4)
  have h7 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h5)
  have h8 : ¬ p false 0 2 := fun t => c82 h _x5 t h6 _x8 _x9 _x19
  have h9 : ¬ p false 1 6 := fun t => c826 h t _x9 _x13 h6 h7 _x21
  have h10 : ¬ p false 1 5 := fun t => c118 h _x5 _x3 h6 _x13 _x9 t
  have h11 : p true 0 2 := Classical.byContradiction (fun t => c2 h h8 t)
  have h12 : p true 1 6 := Classical.byContradiction (fun t => c11 h h9 t)
  have h13 : p true 1 5 := Classical.byContradiction (fun t => c10 h h10 t)
  exact c453 h _x25 h11 h1 h13 h12 h3
theorem c14947 (_x27 : p true 0 6) (_x34 : ¬ p true 2 4) (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c14929 h t _x30 _x29 _x7)
  have h2 : ¬ p true 5 6 := fun t => c14905 h t _x30 _x29 _x7
  have h3 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h2)
  have h4 : ¬ p true 0 3 := fun t => c14780 h t _x30 _x29 _x7
  have h5 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h4)
  have h6 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h7 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h9 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h10 : ¬ p true 4 5 := fun t => c14939 h t _x27 _x34 _x30 _x29 _x7
  have h11 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h10)
  have h12 : p false 0 5 := Classical.byContradiction (fun t => c14945 h t _x27 _x34 _x30 _x29 _x7)
  have h13 : ¬ p false 4 6 := fun t => c552 h h12 h5 h8 h6 t h3
  have h14 : ¬ p false 2 5 := fun t => c110 h h12 h5 h8 h6 h0 t
  have h15 : p true 2 5 := Classical.byContradiction (fun t => c14 h h14 t)
  have h16 : ¬ p true 0 1 := fun t => c14946 h t h12 h11 _x27 h0 h1 h3 h5 h6 h7 h8 h9
  have h17 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h16)
  have h18 : ¬ p false 2 6 := fun t => c396 h h12 h17 h6 h0 t h3
  have h19 : ¬ p false 3 6 := fun t => c520 h h5 h17 h6 h11 h3 t
  have h20 : p true 2 6 := Classical.byContradiction (fun t => c15 h h18 t)
  have h21 : ¬ p false 0 2 := fun t => c5002 h h19 h13 h14 h18 h5 t h17
  have h22 : p true 3 6 := Classical.byContradiction (fun t => c18 h h19 t)
  have h23 : ¬ p true 3 5 := fun t => c719 h _x27 h1 h7 t h15 h20
  have h24 : p true 0 2 := Classical.byContradiction (fun t => c2 h h21 t)
  have h25 : ¬ p true 0 5 := fun t => c721 h t h1 h7 h22 h20 h15
  have h26 : ¬ p true 1 6 := fun t => c199 h h1 h24 h9 t h22 h7
  exact c1343 h h16 _x29 _x30 h26 h25 h23 h10 h2
theorem c14948 (_x22 : p true 0 1) (_x20 : p false 4 6) (_x6 : p false 0 6) (_x13 : p false 2 4) (_x25 : p true 0 4) (_x21 : p false 5 6) (_x3 : p false 0 3) (_x9 : p false 1 4) (_x37 : p true 3 4) (_x8 : p false 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p false 0 5 := fun t => c552 h t _x3 _x8 _x9 _x20 _x21
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c5 h h0 t)
  have h2 : ¬ p false 2 6 := fun t => c230 h _x6 _x3 _x8 _x9 _x13 t
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c15 h h2 t)
  have h4 : ¬ p false 4 5 := fun t => c550 h _x6 _x3 _x8 _x9 t _x21
  have h5 : p true 4 5 := Classical.byContradiction (fun t => c19 h h4 t)
  have h6 : ¬ p true 2 3 := fun t => c23 h h1 _x22 _x28 t _x37 h5
  have h7 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h6)
  have h8 : ¬ p false 2 5 := fun t => c796 h _x9 _x8 h7 t _x21 _x20
  have h9 : ¬ p false 1 6 := fun t => c238 h _x6 _x3 h7 _x13 _x9 t
  have h10 : p true 2 5 := Classical.byContradiction (fun t => c14 h h8 t)
  have h11 : p true 1 6 := Classical.byContradiction (fun t => c11 h h9 t)
  exact c421 h _x25 _x22 h11 h3 h10 h5
theorem c14949 (_x34 : ¬ p true 2 4) (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c14929 h t _x30 _x29 _x7)
  have h1 : ¬ p true 5 6 := fun t => c14905 h t _x30 _x29 _x7
  have h2 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h1)
  have h3 : ¬ p true 0 3 := fun t => c14780 h t _x30 _x29 _x7
  have h4 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h3)
  have h5 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h6 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h8 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h9 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h10 : ¬ p true 0 6 := fun t => c14947 h t _x34 _x30 _x29 _x7
  have h11 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h10)
  have h12 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 h10)
  have h13 : ¬ p false 2 6 := fun t => c230 h h11 h4 h7 h5 h9 t
  have h14 : ¬ p false 0 5 := fun t => c552 h t h4 h7 h5 h12 h2
  have h15 : p true 2 6 := Classical.byContradiction (fun t => c15 h h13 t)
  have h16 : p true 0 5 := Classical.byContradiction (fun t => c5 h h14 t)
  have h17 : ¬ p true 0 1 := fun t => c14948 h t h12 h11 h9 h0 h2 h4 h5 h6 h7 h8
  have h18 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h17)
  have h19 : ¬ p false 2 3 := fun t => c154 h h11 h18 h7 t h9 h12
  have h20 : ¬ p false 2 5 := fun t => c394 h h11 h18 h5 h9 t h2
  have h21 : ¬ p false 3 5 := fun t => c524 h h4 h18 h5 h12 h2 t
  have h22 : p true 2 3 := Classical.byContradiction (fun t => c12 h h19 t)
  have h23 : p true 2 5 := Classical.byContradiction (fun t => c14 h h20 t)
  have h24 : p true 3 5 := Classical.byContradiction (fun t => c17 h h21 t)
  have h25 : ¬ p true 1 5 := fun t => c141 h h16 h0 h6 h22 h8 t
  have h26 : ¬ p true 3 6 := fun t => c721 h h16 h0 h6 t h15 h23
  have h27 : ¬ p true 4 6 := fun t => c727 h h16 h0 t h15 h22 h24
  exact c1393 h h17 _x29 _x30 h25 h10 h26 h27 h1
theorem c14951 (_x12 : ¬ p false 2 3) (_x1 : ¬ p false 0 1) (_x6 : ¬ p false 0 6) (_x15 : ¬ p false 2 6) (_x14 : ¬ p false 2 5) (_x17 : p false 3 5) (_x5 : ¬ p false 0 5) (_x27 : p true 0 6) (_x25 : p true 0 4) (_x21 : p false 5 6) (_x3 : p false 0 3) (_x9 : p false 1 4) (_x37 : p true 3 4) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c919 h _x1 t _x5 _x6 _x7 _x12 _x14 _x15)
  have h3 : ¬ p true 1 6 := fun t => c261 h _x27 _x25 _x37 h1 h0 t
  have h4 : ¬ p false 1 6 := fun t => c576 h h2 _x3 _x17 _x21 t _x9
  exact c11 h h4 h3
theorem c14952 (_x13 : p false 2 4) (_x17 : p false 3 5) (_x5 : ¬ p false 0 5) (_x18 : p false 3 6) (_x27 : p true 0 6) (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c14949 h t _x30 _x29 _x7)
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c14929 h t _x30 _x29 _x7)
  have h3 : ¬ p true 5 6 := fun t => c14905 h t _x30 _x29 _x7
  have h4 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h3)
  have h5 : ¬ p true 0 3 := fun t => c14780 h t _x30 _x29 _x7
  have h6 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h5)
  have h7 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h8 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h9 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h10 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h11 : ¬ p false 2 5 := fun t => c824 h h7 h9 _x18 h4 t _x13
  have h12 : ¬ p true 4 5 := fun t => c14930 h _x17 h0 t _x27 _x13 h2 h4 h6 h7 h8 h9 h10
  have h13 : ¬ p false 2 6 := fun t => c816 h h7 h9 _x17 h4 t _x13
  have h14 : p true 2 5 := Classical.byContradiction (fun t => c14 h h11 t)
  have h15 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h12)
  have h16 : ¬ p false 0 6 := fun t => c550 h t h6 h9 h7 h15 h4
  have h17 : ¬ p false 0 1 := fun t => c520 h h6 t h7 h15 h4 _x18
  have h18 : p false 2 3 := Classical.byContradiction (fun t => c14951 h t h17 h16 h13 h11 _x17 _x5 _x27 h2 h4 h6 h7 h8 _x7)
  have h19 : ¬ p false 1 5 := fun t => c828 h t h7 _x13 h18 _x18 h4
  have h20 : ¬ p false 1 6 := fun t => c790 h t h9 h18 _x13 h15 h4
  have h21 : p true 1 5 := Classical.byContradiction (fun t => c10 h h19 t)
  have h22 : p true 1 6 := Classical.byContradiction (fun t => c11 h h20 t)
  exact c479 h _x27 h2 h1 h14 h21 h22
theorem c14953 (_x20 : p false 4 6) (_x40 : p true 4 5) (_x5 : ¬ p false 0 5) (_x22 : p true 0 1) (_x27 : p true 0 6) (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h3 : ¬ p true 2 3 := fun t => c23 h h0 _x22 h1 t h2 _x40
  have h4 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h3)
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c14949 h t _x30 _x29 _x7)
  have h6 : ¬ p true 1 6 := fun t => c501 h _x27 h0 _x40 h5 h1 t
  have h7 : ¬ p true 3 5 := fun t => c27 h h0 _x22 h1 h5 h2 t
  have h8 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h7)
  have h9 : ¬ p true 3 6 := fun t => c147 h _x27 _x22 h1 h5 h2 t
  have h10 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h9)
  have h11 : p true 0 4 := Classical.byContradiction (fun t => c14929 h t _x30 _x29 _x7)
  have h12 : ¬ p true 5 6 := fun t => c14905 h t _x30 _x29 _x7
  have h13 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h12)
  have h14 : ¬ p true 0 3 := fun t => c14780 h t _x30 _x29 _x7
  have h15 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h14)
  have h16 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h17 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h18 : ¬ p false 0 1 := fun t => c524 h h15 t h16 _x20 h13 h8
  have h19 : ¬ p false 2 5 := fun t => c796 h h16 h17 h4 t h13 _x20
  have h20 : p true 2 5 := Classical.byContradiction (fun t => c14 h h19 t)
  have h21 : ¬ p true 4 6 := fun t => c387 h _x27 _x22 h1 h20 _x40 t
  have h22 : p true 2 6 := Classical.byContradiction (fun t => c1752 h h14 _x29 h3 h7 h6 t h21 h12)
  have h23 : ¬ p true 1 5 := fun t => c483 h _x27 h11 _x40 t h1 h22
  have h24 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h23)
  have h25 : ¬ p false 2 6 := fun t => c846 h h24 h16 _x20 t h4 h8
  have h26 : p false 0 6 := Classical.byContradiction (fun t => c8922 h h13 h19 h25 h4 _x7 _x5 h18 t h15 h16 h10 h24)
  exact c570 h h26 h15 h8 h24 h16 _x20
theorem c14954 (_x40 : p true 4 5) (_x5 : ¬ p false 0 5) (_x22 : p true 0 1) (_x27 : p true 0 6) (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c14949 h t _x30 _x29 _x7)
  have h3 : ¬ p true 3 6 := fun t => c147 h _x27 _x22 h1 h2 h0 t
  have h4 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h3)
  have h5 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h6 : ¬ p true 3 5 := fun t => c27 h h5 _x22 h1 h2 h0 t
  have h7 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h6)
  have h8 : ¬ p false 2 4 := fun t => c14952 h t h7 _x5 h4 _x27 _x30 _x29 _x7
  have h9 : ¬ p true 5 6 := fun t => c14905 h t _x30 _x29 _x7
  have h10 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h9)
  have h11 : ¬ p true 0 3 := fun t => c14780 h t _x30 _x29 _x7
  have h12 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h11)
  have h13 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h14 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h15 : ¬ p true 2 3 := fun t => c23 h h5 _x22 h1 t h0 _x40
  have h16 : ¬ p true 1 6 := fun t => c501 h _x27 h5 _x40 h2 h1 t
  have h17 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h15)
  have h18 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h16)
  have h19 : ¬ p false 4 6 := fun t => c14953 h t _x40 _x5 _x22 _x27 _x30 _x29 _x7
  have h20 : p true 4 6 := Classical.byContradiction (fun t => c20 h h19 t)
  have h21 : ¬ p true 2 5 := fun t => c387 h _x27 _x22 h1 t _x40 h20
  have h22 : ¬ p true 1 5 := fun t => c491 h _x27 h5 t h1 h2 h20
  have h23 : ¬ p true 2 6 := fun t => c391 h h5 _x22 h1 t h20 _x40
  have h24 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h21)
  have h25 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h22)
  have h26 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h23)
  have h27 : ¬ p false 0 2 := fun t => c336 h h12 t h24 h10 h18 h14
  have h28 : ¬ p false 0 1 := fun t => c306 h h12 t h18 h10 h24 h17
  have h29 : ¬ p false 4 5 := fun t => c842 h h18 h13 t h24 h17 h4
  have h30 : ¬ p false 3 4 := fun t => c838 h h18 h13 t h7 h24 h26
  have h31 : ¬ p false 0 6 := fun t => c358 h t h12 h17 h24 h25 h18
  exact c1022 h h28 h27 _x5 h31 h8 h30 h29 h19
theorem c14955 (_x12 : p false 2 3) (_x14 : ¬ p false 2 5) (_x20 : p false 4 6) (_x19 : p false 4 5) (_x17 : p false 3 5) (_x5 : ¬ p false 0 5) (_x18 : p false 3 6) (_x34 : p true 2 4) (_x25 : p true 0 4) (_x21 : p false 5 6) (_x3 : p false 0 3) (_x9 : p false 1 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 0 1 := fun t => c520 h _x3 t _x9 _x19 _x21 _x18
  have h1 : ¬ p false 0 6 := fun t => c550 h t _x3 _x8 _x9 _x19 _x21
  have h2 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h3 : ¬ p false 2 6 := fun t => c800 h _x9 _x8 _x12 t _x21 _x19
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c15 h h3 t)
  have h5 : ¬ p false 1 6 := fun t => c14723 h _x5 _x12 _x7 _x18 _x19 _x21 _x9 _x20 t _x17 h3 _x8
  have h6 : ¬ p false 1 5 := fun t => c8922 h _x21 _x14 h3 _x12 _x7 _x5 h0 h1 _x3 _x9 _x18 t
  have h7 : p true 1 6 := Classical.byContradiction (fun t => c11 h h5 t)
  have h8 : p true 1 5 := Classical.byContradiction (fun t => c10 h h6 t)
  exact c481 h h2 _x25 _x34 h4 h7 h8
theorem c14956 (_x14 : ¬ p false 2 5) (_x20 : p false 4 6) (_x19 : p false 4 5) (_x17 : p false 3 5) (_x5 : ¬ p false 0 5) (_x18 : p false 3 6) (_x27 : p true 0 6) (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p true 0 3 := fun t => c14780 h t _x30 _x29 _x7
  have h1 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h0)
  have h2 : ¬ p true 5 6 := fun t => c14905 h t _x30 _x29 _x7
  have h3 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h2)
  have h4 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h5 : ¬ p false 0 1 := fun t => c520 h h1 t h4 _x19 h3 _x18
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h7 : ¬ p false 0 6 := fun t => c550 h t h1 h6 h4 _x19 h3
  have h8 : ¬ p false 2 4 := fun t => c14952 h t _x17 _x5 _x18 _x27 _x30 _x29 _x7
  have h9 : p true 2 4 := Classical.byContradiction (fun t => c14949 h t _x30 _x29 _x7)
  have h10 : p true 0 4 := Classical.byContradiction (fun t => c14929 h t _x30 _x29 _x7)
  have h11 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h12 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h13 : ¬ p false 2 3 := fun t => c14955 h t _x14 _x20 _x19 _x17 _x5 _x18 h9 h10 h3 h1 h4 h6 _x7
  have h14 : p true 2 3 := Classical.byContradiction (fun t => c12 h h13 t)
  have h15 : p false 0 4 := Classical.byContradiction (fun t => c921 h h5 t _x5 h7 _x7 h13 h8 _x14)
  have h16 : ¬ p true 1 6 := fun t => c261 h _x27 h10 h11 h14 h12 t
  have h17 : ¬ p false 1 6 := fun t => c576 h h15 h1 _x17 h3 t h4
  exact c11 h h17 h16
theorem c14957 (_x20 : p false 4 6) (_x19 : p false 4 5) (_x17 : p false 3 5) (_x5 : ¬ p false 0 5) (_x18 : p false 3 6) (_x27 : p true 0 6) (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p true 0 3 := fun t => c14780 h t _x30 _x29 _x7
  have h1 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h0)
  have h2 : ¬ p true 5 6 := fun t => c14905 h t _x30 _x29 _x7
  have h3 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h2)
  have h4 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h5 : ¬ p false 0 1 := fun t => c520 h h1 t h4 _x19 h3 _x18
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h7 : ¬ p false 0 6 := fun t => c550 h t h1 h6 h4 _x19 h3
  have h8 : ¬ p false 2 4 := fun t => c14952 h t _x17 _x5 _x18 _x27 _x30 _x29 _x7
  have h9 : p true 0 4 := Classical.byContradiction (fun t => c14929 h t _x30 _x29 _x7)
  have h10 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h11 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h12 : p false 2 5 := Classical.byContradiction (fun t => c14956 h t _x20 _x19 _x17 _x5 _x18 _x27 _x30 _x29 _x7)
  have h13 : ¬ p false 2 6 := fun t => c812 h h4 h6 _x17 h12 t _x20
  have h14 : ¬ p false 2 3 := fun t => c796 h h4 h6 t h12 h3 _x20
  have h15 : p true 2 3 := Classical.byContradiction (fun t => c12 h h14 t)
  have h16 : p false 0 4 := Classical.byContradiction (fun t => c920 h h5 t _x5 h7 _x7 h14 h8 h13)
  have h17 : ¬ p true 1 6 := fun t => c261 h _x27 h9 h10 h15 h11 t
  have h18 : ¬ p false 1 6 := fun t => c576 h h16 h1 _x17 h3 t h4
  exact c11 h h18 h17
theorem c14958 (_x5 : ¬ p false 0 5) (_x22 : p true 0 1) (_x27 : p true 0 6) (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c14949 h t _x30 _x29 _x7)
  have h3 : ¬ p true 3 6 := fun t => c147 h _x27 _x22 h1 h2 h0 t
  have h4 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h3)
  have h5 : ¬ p true 5 6 := fun t => c14905 h t _x30 _x29 _x7
  have h6 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h5)
  have h7 : ¬ p true 0 3 := fun t => c14780 h t _x30 _x29 _x7
  have h8 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h7)
  have h9 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h10 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h11 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h12 : ¬ p true 3 5 := fun t => c27 h h11 _x22 h1 h2 h0 t
  have h13 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h12)
  have h14 : ¬ p false 2 4 := fun t => c14952 h t h13 _x5 h4 _x27 _x30 _x29 _x7
  have h15 : ¬ p true 4 5 := fun t => c14954 h t _x5 _x22 _x27 _x30 _x29 _x7
  have h16 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h15)
  have h17 : ¬ p false 0 6 := fun t => c550 h t h8 h10 h9 h16 h6
  have h18 : ¬ p false 0 1 := fun t => c520 h h8 t h9 h16 h6 h4
  have h19 : ¬ p false 4 6 := fun t => c14957 h t h16 h13 _x5 h4 _x27 _x30 _x29 _x7
  have h20 : p true 4 6 := Classical.byContradiction (fun t => c20 h h19 t)
  have h21 : ¬ p true 1 5 := fun t => c491 h _x27 h11 t h1 h2 h20
  have h22 : ¬ p true 2 3 := fun t => c143 h _x27 _x22 h1 t h0 h20
  have h23 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h21)
  have h24 : p true 2 5 := Classical.byContradiction (fun t => c1702 h h7 _x29 h22 h3 h21 t h15 h5)
  have h25 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h22)
  have h26 : ¬ p false 0 4 := fun t => c584 h t h8 h4 h6 h23 h9
  have h27 : ¬ p true 1 6 := fun t => c423 h h11 _x22 t h20 h2 h24
  have h28 : ¬ p false 2 6 := fun t => c800 h h9 h10 h25 t h6 h16
  have h29 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h27)
  have h30 : p false 2 5 := Classical.byContradiction (fun t => c918 h h18 h26 _x5 h17 _x7 h14 t h28)
  exact c842 h h29 h9 h16 h30 h25 h4
theorem c14959 (_x26 : p true 0 5) (_x40 : p true 4 5) (_x12 : p false 2 3) (_x41 : p true 4 6) (_x5 : p false 0 5) (_x22 : p true 0 1) (_x27 : p true 0 6) (_x34 : p true 2 4) (_x3 : p false 0 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 1 5 := fun t => c491 h _x27 _x26 t _x28 _x34 _x41
  have h1 : ¬ p true 1 6 := fun t => c501 h _x27 _x26 _x40 _x34 _x28 t
  have h2 : ¬ p true 2 6 := fun t => c391 h _x26 _x22 _x28 t _x41 _x40
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h0)
  have h4 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h1)
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h2)
  exact c360 h _x5 _x3 _x12 h5 h4 h3
theorem c14960 (_x40 : p true 4 5) (_x22 : p true 0 1) (_x27 : p true 0 6) (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h2 : ¬ p true 0 3 := fun t => c14780 h t _x30 _x29 _x7
  have h3 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h2)
  have h4 : ¬ p true 5 6 := fun t => c14905 h t _x30 _x29 _x7
  have h5 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h4)
  have h6 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c14958 h t _x22 _x27 _x30 _x29 _x7)
  have h9 : ¬ p false 4 6 := fun t => c552 h h8 h3 h7 h6 t h5
  have h10 : p true 4 6 := Classical.byContradiction (fun t => c20 h h9 t)
  have h11 : ¬ p true 2 3 := fun t => c143 h _x27 _x22 h0 t h1 h10
  have h12 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h11)
  have h13 : p true 2 4 := Classical.byContradiction (fun t => c14949 h t _x30 _x29 _x7)
  have h14 : ¬ p true 3 6 := fun t => c147 h _x27 _x22 h0 h13 h1 t
  have h15 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h14)
  have h16 : ¬ p false 0 4 := fun t => c588 h h8 t h6 h7 h15 h5
  have h17 : p true 0 4 := Classical.byContradiction (fun t => c14929 h t _x30 _x29 _x7)
  have h18 : ¬ p false 2 4 := fun t => c14909 h h8 _x22 _x27 _x40 t h5 h3 h6 h7 h0
  have h19 : ¬ p true 2 5 := fun t => c387 h _x27 _x22 h0 t _x40 h10
  have h20 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h19)
  have h21 : ¬ p true 0 5 := fun t => c14959 h t _x40 h12 h10 h8 _x22 _x27 h13 h3 h0
  have h22 : p true 1 5 := Classical.byContradiction (fun t => c1705 h h2 _x29 h11 h14 h21 t h19 h4)
  have h23 : ¬ p true 2 6 := fun t => c483 h _x27 h17 _x40 h22 h0 t
  have h24 : ¬ p true 3 5 := fun t => c527 h _x27 _x22 h22 t h1 h10
  have h25 : ¬ p true 0 2 := fun t => c435 h _x27 t h0 h22 _x40 h10
  have h26 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h23)
  have h27 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h25)
  have h28 : ¬ p false 0 1 := fun t => c276 h h8 t h7 h12 h26 h5
  have h29 : ¬ p false 1 6 := fun t => c352 h h8 h3 h7 t h26 h20
  have h30 : ¬ p false 1 5 := fun t => c342 h h8 h27 h26 h15 h7 t
  have h31 : p false 4 5 := Classical.byContradiction (fun t => c1274 h h28 _x7 h30 h29 h16 h18 t h9)
  have h32 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h24)
  exact c11645 h h15 h26 h28 h3 h27 _x7 h31 h32 h18 h8
theorem c14961 (_x22 : p true 0 1) (_x27 : p true 0 6) (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 2 4 := Classical.byContradiction (fun t => c14949 h t _x30 _x29 _x7)
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c14929 h t _x30 _x29 _x7)
  have h2 : ¬ p true 5 6 := fun t => c14905 h t _x30 _x29 _x7
  have h3 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h2)
  have h4 : ¬ p true 0 3 := fun t => c14780 h t _x30 _x29 _x7
  have h5 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h4)
  have h6 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h7 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h9 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h10 : ¬ p true 3 6 := fun t => c147 h _x27 _x22 h9 h0 h7 t
  have h11 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h10)
  have h12 : p false 0 5 := Classical.byContradiction (fun t => c14958 h t _x22 _x27 _x30 _x29 _x7)
  have h13 : ¬ p false 4 6 := fun t => c552 h h12 h5 h8 h6 t h3
  have h14 : p true 4 6 := Classical.byContradiction (fun t => c20 h h13 t)
  have h15 : ¬ p true 2 3 := fun t => c143 h _x27 _x22 h9 t h7 h14
  have h16 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h15)
  have h17 : ¬ p true 4 5 := fun t => c14960 h t _x22 _x27 _x30 _x29 _x7
  have h18 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h17)
  have h19 : ¬ p false 1 6 := fun t => c578 h h12 h5 h11 t h6 h18
  have h20 : ¬ p false 0 2 := fun t => c82 h h12 t h16 h8 h6 h18
  have h21 : ¬ p false 2 6 := fun t => c800 h h6 h8 h16 t h3 h18
  have h22 : p true 1 6 := Classical.byContradiction (fun t => c11 h h19 t)
  have h23 : p true 0 2 := Classical.byContradiction (fun t => c2 h h20 t)
  have h24 : p true 2 6 := Classical.byContradiction (fun t => c15 h h21 t)
  have h25 : p true 0 5 := Classical.byContradiction (fun t => c12348 h h2 h15 h22 h23 h17 t h10 h1 h4 h14 _x29)
  have h26 : ¬ p true 2 5 := fun t => c423 h h25 _x22 h22 h14 h0 t
  have h27 : ¬ p true 1 5 := fun t => c13000 h h25 _x30 t h15 h22 h24 h1 h23 h9 _x29
  exact c1702 h h4 _x29 h15 h10 h27 h26 h17 h2
theorem c14962 (_x20 : p false 4 6) (_x26 : p true 0 5) (_x40 : p true 4 5) (_x22 : ¬ p true 0 1) (_x27 : p true 0 6) (_x34 : p true 2 4) (_x25 : p true 0 4) (_x42 : ¬ p true 5 6) (_x3 : p false 0 3) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h2 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : ¬ p false 3 5 := fun t => c524 h _x3 h0 h2 _x20 h1 t
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17 h h4 t)
  have h6 : ¬ p true 2 6 := fun t => c737 h _x27 _x26 h5 _x37 _x34 t
  have h7 : ¬ p false 0 2 := fun t => c14933 h t _x20 h0 h5 _x27 _x25 h1 _x3 h2 _x37 h3
  have h8 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h6)
  have h9 : p true 0 2 := Classical.byContradiction (fun t => c2 h h7 t)
  have h10 : ¬ p false 2 3 := fun t => c174 h _x3 h0 h2 _x20 h8 t
  have h11 : ¬ p true 3 6 := fun t => c639 h _x27 h9 _x34 _x40 h5 t
  have h12 : ¬ p true 1 5 := fun t => c79 h _x25 h9 _x28 t h5 _x37
  have h13 : p true 2 3 := Classical.byContradiction (fun t => c12 h h10 t)
  have h14 : p true 4 6 := Classical.byContradiction (fun t => c1392 h _x22 _x29 _x30 h12 h6 h11 t _x42)
  exact c735 h _x27 _x26 h5 h13 _x34 h14
theorem c14963 (_x12 : p false 2 3) (_x10 : p false 1 5) (_x41 : p true 4 6) (_x11 : p false 1 6) (_x26 : p true 0 5) (_x40 : p true 4 5) (_x22 : ¬ p true 0 1) (_x27 : p true 0 6) (_x25 : p true 0 4) (_x21 : p false 5 6) (_x24 : ¬ p true 0 3) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x28 : p true 1 2) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h1 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h2 : ¬ p false 2 5 := fun t => c306 h h1 h0 _x11 _x21 t _x12
  have h3 : ¬ p false 2 6 := fun t => c294 h h1 h0 _x10 _x21 t _x12
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c14 h h2 t)
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c15 h h3 t)
  have h6 : p true 2 3 := Classical.byContradiction (fun t => c14820 h h5 _x40 _x26 t _x27 _x25 h4 _x22 _x24 _x30 _x37 _x28)
  exact c731 h _x27 _x26 h4 h6 _x37 _x41
theorem c14964 (_x26 : p true 0 5) (_x40 : p true 4 5) (_x22 : ¬ p true 0 1) (_x27 : p true 0 6) (_x34 : p true 2 4) (_x25 : p true 0 4) (_x42 : ¬ p true 5 6) (_x24 : ¬ p true 0 3) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h2 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h3 : ¬ p true 1 6 := fun t => c501 h _x27 _x26 _x40 _x34 _x28 t
  have h4 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h3)
  have h5 : ¬ p false 4 6 := fun t => c14962 h t _x26 _x40 _x22 _x27 _x34 _x25 _x42 h2 _x30 _x37 _x29 _x28
  have h6 : p true 4 6 := Classical.byContradiction (fun t => c20 h h5 t)
  have h7 : ¬ p true 1 5 := fun t => c491 h _x27 _x26 t _x28 _x34 h6
  have h8 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h7)
  have h9 : ¬ p false 2 3 := fun t => c14963 h t h8 h6 h4 _x26 _x40 _x22 _x27 _x25 h1 _x24 _x30 _x37 _x28
  have h10 : p true 2 3 := Classical.byContradiction (fun t => c12 h h9 t)
  have h11 : ¬ p true 3 5 := fun t => c735 h _x27 _x26 t h10 _x34 h6
  have h12 : ¬ p true 2 6 := fun t => c741 h _x27 _x26 _x40 _x37 h10 t
  have h13 : ¬ p true 2 5 := fun t => c731 h _x27 _x26 t h10 _x37 h6
  have h14 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h12)
  have h15 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h13)
  have h16 : ¬ p false 3 5 := fun t => c300 h h2 h0 h4 h14 h15 t
  exact c17 h h16 h11
theorem c14965 (_x11 : ¬ p false 1 6) (_x4 : ¬ p false 0 4) (_x17 : p false 3 5) (_x12 : p false 2 3) (_x26 : ¬ p true 0 5) (_x40 : p true 4 5) (_x1 : p false 0 1) (_x27 : p true 0 6) (_x25 : p true 0 4) (_x42 : ¬ p true 5 6) (_x24 : ¬ p true 0 3) (_x9 : p false 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h1 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h2 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : ¬ p false 2 6 := fun t => c276 h h0 _x1 h3 _x12 t h2
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c15 h h4 t)
  have h6 : ¬ p true 1 5 := fun t => c483 h _x27 _x25 _x40 t _x28 h5
  have h7 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h6)
  have h8 : ¬ p false 2 4 := fun t => c118 h h0 h1 _x12 t _x9 h7
  have h9 : ¬ p false 4 6 := fun t => c552 h h0 h1 h3 _x9 t h2
  have h10 : p true 4 6 := Classical.byContradiction (fun t => c20 h h9 t)
  have h11 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h12 : ¬ p false 0 2 := fun t => c14872 h _x11 h0 h10 t _x12 _x4 h8 _x1 h6 _x27 _x40 _x25 _x17 _x9 _x37 _x29 _x28
  have h13 : ¬ p true 2 3 := fun t => c261 h _x27 _x25 _x37 t _x28 h11
  have h14 : ¬ p true 2 5 := fun t => c485 h _x27 _x25 _x40 t _x28 h11
  have h15 : p true 0 2 := Classical.byContradiction (fun t => c2 h h12 t)
  have h16 : p true 3 6 := Classical.byContradiction (fun t => c1705 h _x24 _x29 h13 t _x26 h6 h14 _x42)
  exact c199 h _x25 h15 _x28 h11 h16 _x37
theorem c14966 (_x17 : p false 3 5) (_x12 : p false 2 3) (_x40 : p true 4 5) (_x27 : p true 0 6) (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h2 : ¬ p true 0 3 := fun t => c14780 h t _x30 _x29 _x7
  have h3 : ¬ p true 5 6 := fun t => c14905 h t _x30 _x29 _x7
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c14929 h t _x30 _x29 _x7)
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c14949 h t _x30 _x29 _x7)
  have h6 : ¬ p true 0 1 := fun t => c14961 h t _x27 _x30 _x29 _x7
  have h7 : ¬ p true 0 5 := fun t => c14964 h t _x40 h6 _x27 h5 h4 h3 h2 _x30 h1 _x29 h0
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h7)
  have h9 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h3)
  have h10 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h11 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h6)
  have h12 : ¬ p false 2 6 := fun t => c276 h h8 h11 h10 _x12 t h9
  have h13 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h2)
  have h14 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h15 : ¬ p false 4 6 := fun t => c552 h h8 h13 h10 h14 t h9
  have h16 : ¬ p false 0 4 := fun t => c14920 h _x17 _x27 _x40 h5 t h9 h13 h14 h1 h10 h0
  have h17 : p false 1 6 := Classical.byContradiction (fun t => c14965 h t h16 _x17 _x12 h7 _x40 h11 _x27 h4 h3 h2 h14 h1 _x29 h0)
  have h18 : ¬ p false 3 4 := fun t => c564 h h8 h13 t h14 h17 h9
  have h19 : ¬ p false 0 2 := fun t => c324 h h8 t _x12 h10 h17 h9
  have h20 : ¬ p false 2 5 := fun t => c306 h h13 h11 h17 h9 t _x12
  have h21 : p false 4 5 := Classical.byContradiction (fun t => c1473 h h19 _x7 h20 h12 h16 h18 t h15)
  have h22 : p true 0 2 := Classical.byContradiction (fun t => c2 h h19 t)
  have h23 : p true 2 5 := Classical.byContradiction (fun t => c14 h h20 t)
  have h24 : ¬ p false 3 6 := fun t => c520 h h13 h11 h14 h21 h9 t
  have h25 : ¬ p true 3 6 := fun t => c651 h _x27 h22 h23 _x40 h1 t
  exact c18 h h24 h25
theorem c14967 (_x12 : p false 2 3) (_x40 : p true 4 5) (_x27 : p true 0 6) (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h2 : ¬ p true 0 3 := fun t => c14780 h t _x30 _x29 _x7
  have h3 : ¬ p true 5 6 := fun t => c14905 h t _x30 _x29 _x7
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c14929 h t _x30 _x29 _x7)
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c14949 h t _x30 _x29 _x7)
  have h6 : ¬ p true 0 1 := fun t => c14961 h t _x27 _x30 _x29 _x7
  have h7 : ¬ p true 0 5 := fun t => c14964 h t _x40 h6 _x27 h5 h4 h3 h2 _x30 h1 _x29 h0
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h7)
  have h9 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h6)
  have h10 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h3)
  have h11 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h2)
  have h12 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h13 : ¬ p false 2 6 := fun t => c276 h h8 h9 h12 _x12 t h10
  have h14 : p true 2 6 := Classical.byContradiction (fun t => c15 h h13 t)
  have h15 : ¬ p true 1 5 := fun t => c483 h _x27 h4 _x40 t h0 h14
  have h16 : ¬ p false 3 5 := fun t => c14966 h t _x12 _x40 _x27 _x30 _x29 _x7
  have h17 : p true 3 5 := Classical.byContradiction (fun t => c17 h h16 t)
  have h18 : ¬ p true 2 5 := fun t => c719 h _x27 h4 h1 h17 t h14
  have h19 : ¬ p true 2 3 := fun t => c725 h _x27 h4 _x40 h17 t h14
  have h20 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h18)
  have h21 : p true 3 6 := Classical.byContradiction (fun t => c1705 h h2 _x29 h19 t h7 h15 h18 h3)
  have h22 : ¬ p false 1 6 := fun t => c306 h h11 h9 t h10 h20 _x12
  have h23 : ¬ p true 1 6 := fun t => c759 h t h0 h5 _x40 h17 h21
  exact c11 h h22 h23
theorem c14968 (_x15 : ¬ p false 2 6) (_x4 : ¬ p false 0 4) (_x40 : p true 4 5) (_x27 : p true 0 6) (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p true 0 3 := fun t => c14780 h t _x30 _x29 _x7
  have h1 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h0)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h4 : ¬ p true 5 6 := fun t => c14905 h t _x30 _x29 _x7
  have h5 : p true 0 4 := Classical.byContradiction (fun t => c14929 h t _x30 _x29 _x7)
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c14949 h t _x30 _x29 _x7)
  have h7 : ¬ p true 0 1 := fun t => c14961 h t _x27 _x30 _x29 _x7
  have h8 : ¬ p true 0 5 := fun t => c14964 h t _x40 h7 _x27 h6 h5 h4 h0 _x30 h3 _x29 h2
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h8)
  have h10 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h11 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h4)
  have h12 : ¬ p false 2 3 := fun t => c14967 h t _x40 _x27 _x30 _x29 _x7
  have h13 : p true 2 3 := Classical.byContradiction (fun t => c12 h h12 t)
  have h14 : ¬ p true 1 6 := fun t => c261 h _x27 h5 h3 h13 h2 t
  have h15 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h14)
  have h16 : ¬ p false 3 4 := fun t => c564 h h9 h1 t h10 h15 h11
  have h17 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h18 : ¬ p false 4 6 := fun t => c552 h h9 h1 h17 h10 t h11
  have h19 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h7)
  have h20 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h21 : ¬ p true 3 5 := fun t => c725 h _x27 h5 _x40 t h13 h20
  have h22 : p true 2 5 := Classical.byContradiction (fun t => c1345 h h7 _x29 _x30 h14 h8 t h21 h4)
  have h23 : ¬ p true 3 6 := fun t => c723 h _x27 h5 _x40 h22 h13 t
  have h24 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h23)
  have h25 : ¬ p false 4 5 := fun t => c520 h h1 h19 h10 t h11 h24
  have h26 : p false 2 5 := Classical.byContradiction (fun t => c1463 h _x7 h12 t _x15 _x4 h16 h25 h18)
  have h27 : p false 0 2 := Classical.byContradiction (fun t => c1478 h t _x7 h12 _x15 _x4 h16 h25 h18)
  exact c336 h h1 h27 h26 h11 h15 h17
theorem c14969 (_x17 : p false 3 5) (_x40 : p true 4 5) (_x27 : p true 0 6) (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p true 0 3 := fun t => c14780 h t _x30 _x29 _x7
  have h1 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h0)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h4 : ¬ p true 5 6 := fun t => c14905 h t _x30 _x29 _x7
  have h5 : p true 0 4 := Classical.byContradiction (fun t => c14929 h t _x30 _x29 _x7)
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c14949 h t _x30 _x29 _x7)
  have h7 : ¬ p true 0 1 := fun t => c14961 h t _x27 _x30 _x29 _x7
  have h8 : ¬ p true 0 5 := fun t => c14964 h t _x40 h7 _x27 h6 h5 h4 h0 _x30 h3 _x29 h2
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h8)
  have h10 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h11 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h4)
  have h12 : ¬ p false 2 3 := fun t => c14967 h t _x40 _x27 _x30 _x29 _x7
  have h13 : p true 2 3 := Classical.byContradiction (fun t => c12 h h12 t)
  have h14 : ¬ p true 1 6 := fun t => c261 h _x27 h5 h3 h13 h2 t
  have h15 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h14)
  have h16 : ¬ p false 3 4 := fun t => c564 h h9 h1 t h10 h15 h11
  have h17 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h18 : ¬ p false 4 6 := fun t => c552 h h9 h1 h17 h10 t h11
  have h19 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h7)
  have h20 : ¬ p false 0 4 := fun t => c14920 h _x17 _x27 _x40 h6 t h11 h1 h10 h3 h17 h2
  have h21 : p false 2 6 := Classical.byContradiction (fun t => c14968 h t h20 _x40 _x27 _x30 _x29 _x7)
  have h22 : ¬ p false 2 5 := fun t => c352 h h9 h1 h17 h15 h21 t
  have h23 : ¬ p false 0 2 := fun t => c280 h t h19 h17 _x17 h11 h21
  have h24 : p true 2 5 := Classical.byContradiction (fun t => c14 h h22 t)
  have h25 : p false 4 5 := Classical.byContradiction (fun t => c1483 h h23 _x7 h12 h22 h20 h16 t h18)
  have h26 : ¬ p true 3 6 := fun t => c723 h _x27 h5 _x40 h24 h13 t
  have h27 : ¬ p false 3 6 := fun t => c520 h h1 h19 h10 h25 h11 t
  exact c18 h h27 h26
theorem c14970 (_x40 : p true 4 5) (_x27 : p true 0 6) (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p true 0 1 := fun t => c14961 h t _x27 _x30 _x29 _x7
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c14949 h t _x30 _x29 _x7)
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c14929 h t _x30 _x29 _x7)
  have h3 : ¬ p true 5 6 := fun t => c14905 h t _x30 _x29 _x7
  have h4 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h3)
  have h5 : ¬ p true 0 3 := fun t => c14780 h t _x30 _x29 _x7
  have h6 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h5)
  have h7 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h8 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h9 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h10 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h11 : ¬ p true 0 5 := fun t => c14964 h t _x40 h0 _x27 h1 h2 h3 h5 _x30 h8 _x29 h10
  have h12 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h11)
  have h13 : ¬ p false 4 6 := fun t => c552 h h12 h6 h9 h7 t h4
  have h14 : p true 4 6 := Classical.byContradiction (fun t => c20 h h13 t)
  have h15 : ¬ p false 2 3 := fun t => c14967 h t _x40 _x27 _x30 _x29 _x7
  have h16 : p true 2 3 := Classical.byContradiction (fun t => c12 h h15 t)
  have h17 : ¬ p true 1 6 := fun t => c261 h _x27 h2 h8 h16 h10 t
  have h18 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h17)
  have h19 : ¬ p false 3 5 := fun t => c14969 h t _x40 _x27 _x30 _x29 _x7
  have h20 : p true 3 5 := Classical.byContradiction (fun t => c17 h h19 t)
  have h21 : ¬ p true 2 6 := fun t => c725 h _x27 h2 _x40 h20 h16 t
  have h22 : ¬ p true 0 2 := fun t => c627 h _x27 t h16 h20 _x40 h14
  have h23 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h21)
  have h24 : p true 3 6 := Classical.byContradiction (fun t => c1155 h h0 h22 h5 h11 h17 h21 t h3)
  have h25 : ¬ p false 2 5 := fun t => c352 h h12 h6 h9 h18 h23 t
  have h26 : ¬ p true 2 5 := fun t => c711 h _x27 h2 h1 t h20 h24
  exact c14 h h25 h26
theorem c14971 (_x5 : ¬ p false 0 5) (_x40 : ¬ p true 4 5) (_x22 : ¬ p true 0 1) (_x27 : p true 0 6) (_x34 : p true 2 4) (_x25 : p true 0 4) (_x42 : ¬ p true 5 6) (_x3 : p false 0 3) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h4 : ¬ p false 3 6 := fun t => c520 h _x3 h2 h1 h3 h0 t
  have h5 : p true 3 6 := Classical.byContradiction (fun t => c18 h h4 t)
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h7 : ¬ p false 0 6 := fun t => c550 h t _x3 h6 h1 h3 h0
  have h8 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h9 : ¬ p true 2 5 := fun t => c733 h _x27 h8 t _x34 _x37 h5
  have h10 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h9)
  have h11 : ¬ p false 2 3 := fun t => c54 h _x3 h2 h1 h3 h10 t
  have h12 : ¬ p false 0 2 := fun t => c104 h _x3 t h10 h3 h1 h6
  have h13 : p true 2 3 := Classical.byContradiction (fun t => c12 h h11 t)
  have h14 : ¬ p true 1 6 := fun t => c261 h _x27 _x25 _x37 h13 _x28 t
  have h15 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h14)
  have h16 : p true 3 5 := Classical.byContradiction (fun t => c1342 h _x22 _x29 _x30 h14 h9 t _x40 _x42)
  have h17 : ¬ p false 0 4 := fun t => c560 h t _x3 h6 h15 h0 h3
  have h18 : ¬ p false 3 4 := fun t => c548 h _x3 h2 h15 h0 h3 t
  have h19 : ¬ p true 4 6 := fun t => c735 h _x27 h8 h16 h13 _x34 t
  have h20 : p false 3 5 := Classical.byContradiction (fun t => c962 h h12 h17 _x5 h7 h11 h18 t h4)
  have h21 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h19)
  exact c524 h _x3 h2 h1 h21 h0 h20
theorem c14972 (_x26 : p true 0 5) (_x40 : ¬ p true 4 5) (_x22 : ¬ p true 0 1) (_x27 : p true 0 6) (_x34 : p true 2 4) (_x25 : p true 0 4) (_x42 : ¬ p true 5 6) (_x3 : p false 0 3) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c14971 h t _x40 _x22 _x27 _x34 _x25 _x42 _x3 _x30 _x37 _x29 _x28)
  have h4 : ¬ p false 4 6 := fun t => c552 h h3 _x3 h2 h1 t h0
  have h5 : p true 4 6 := Classical.byContradiction (fun t => c20 h h4 t)
  have h6 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h7 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h8 : ¬ p false 3 6 := fun t => c520 h _x3 h6 h1 h7 h0 t
  have h9 : p true 3 6 := Classical.byContradiction (fun t => c18 h h8 t)
  have h10 : ¬ p true 2 5 := fun t => c733 h _x27 _x26 t _x34 _x37 h9
  have h11 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h10)
  have h12 : ¬ p false 2 3 := fun t => c54 h _x3 h6 h1 h7 h11 t
  have h13 : p true 2 3 := Classical.byContradiction (fun t => c12 h h12 t)
  have h14 : ¬ p true 1 6 := fun t => c261 h _x27 _x25 _x37 h13 _x28 t
  have h15 : ¬ p true 3 5 := fun t => c735 h _x27 _x26 t h13 _x34 h5
  exact c1342 h _x22 _x29 _x30 h14 h10 h15 _x40 _x42
theorem c14973 (_x12 : p false 2 3) (_x26 : ¬ p true 0 5) (_x5 : p false 0 5) (_x40 : ¬ p true 4 5) (_x22 : ¬ p true 0 1) (_x27 : p true 0 6) (_x25 : p true 0 4) (_x42 : ¬ p true 5 6) (_x3 : p false 0 3) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : ¬ p false 4 6 := fun t => c552 h _x5 _x3 h2 h1 t h0
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c20 h h3 t)
  have h5 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h7 : ¬ p false 3 6 := fun t => c520 h _x3 h5 h1 h6 h0 t
  have h8 : p true 3 6 := Classical.byContradiction (fun t => c18 h h7 t)
  have h9 : ¬ p false 2 5 := fun t => c54 h _x3 h5 h1 h6 t _x12
  have h10 : ¬ p false 0 2 := fun t => c82 h _x5 t _x12 h2 h1 h6
  have h11 : p true 2 5 := Classical.byContradiction (fun t => c14 h h9 t)
  have h12 : p true 0 2 := Classical.byContradiction (fun t => c2 h h10 t)
  have h13 : ¬ p true 3 5 := fun t => c647 h _x27 h12 h11 t _x37 h4
  have h14 : ¬ p true 1 6 := fun t => c199 h _x25 h12 _x28 t h8 _x37
  exact c1343 h _x22 _x29 _x30 h14 _x26 h13 _x40 _x42
theorem c14974 (_x27 : p true 0 6) (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 2 4 := Classical.byContradiction (fun t => c14949 h t _x30 _x29 _x7)
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c14929 h t _x30 _x29 _x7)
  have h2 : ¬ p true 5 6 := fun t => c14905 h t _x30 _x29 _x7
  have h3 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h2)
  have h4 : ¬ p true 0 3 := fun t => c14780 h t _x30 _x29 _x7
  have h5 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h4)
  have h6 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h7 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h8 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h9 : ¬ p true 0 1 := fun t => c14961 h t _x27 _x30 _x29 _x7
  have h10 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h9)
  have h11 : ¬ p true 4 5 := fun t => c14970 h t _x27 _x30 _x29 _x7
  have h12 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h11)
  have h13 : ¬ p false 3 6 := fun t => c520 h h5 h10 h6 h12 h3 t
  have h14 : p true 3 6 := Classical.byContradiction (fun t => c18 h h13 t)
  have h15 : p false 0 5 := Classical.byContradiction (fun t => c14971 h t h11 h9 _x27 h0 h1 h2 h5 _x30 h7 _x29 h8)
  have h16 : ¬ p true 0 5 := fun t => c14972 h t h11 h9 _x27 h0 h1 h2 h5 _x30 h7 _x29 h8
  have h17 : ¬ p false 2 3 := fun t => c14973 h t h16 h15 h11 h9 _x27 h1 h2 h5 _x30 h7 _x29 h8
  have h18 : p true 2 3 := Classical.byContradiction (fun t => c12 h h17 t)
  have h19 : ¬ p true 1 6 := fun t => c261 h _x27 h1 h7 h18 h8 t
  have h20 : p true 2 5 := Classical.byContradiction (fun t => c1344 h h9 _x29 _x30 h19 h16 t h11 h2)
  have h21 : p true 3 5 := Classical.byContradiction (fun t => c1343 h h9 _x29 _x30 h19 h16 t h11 h2)
  exact c711 h _x27 h1 h0 h20 h21 h14
theorem c14976 (_x32 : p true 1 6) (_x38 : ¬ p true 3 5) (_x33 : ¬ p true 2 3) (_x22 : p true 0 1) (_x23 : p true 0 2) (_x26 : p true 0 5) (_x40 : p true 4 5) (_x27 : ¬ p true 0 6) (_x34 : p true 2 4) (_x42 : ¬ p true 5 6) (_x24 : ¬ p true 0 3) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 2 6 := fun t => c419 h _x26 _x22 _x32 t _x34 _x40
  have h1 : ¬ p true 4 6 := fun t => c439 h _x26 _x23 _x28 _x32 t _x40
  exact c1753 h _x24 _x29 _x33 _x38 _x27 h0 h1 _x42
theorem c14977 (_x22 : p true 0 1) (_x12 : p false 2 3) (_x20 : p false 4 6) (_x27 : ¬ p true 0 6) (_x34 : p true 2 4) (_x25 : p true 0 4) (_x42 : ¬ p true 5 6) (_x24 : ¬ p true 0 3) (_x9 : p false 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h2 : ¬ p false 0 2 := fun t => c202 h h1 t _x12 h0 _x9 _x20
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c2 h h2 t)
  have h4 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h5 : ¬ p false 2 5 := fun t => c796 h _x9 h0 _x12 t h4 _x20
  have h6 : p true 2 5 := Classical.byContradiction (fun t => c14 h h5 t)
  have h7 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h8 : ¬ p false 0 5 := fun t => c552 h t h7 h0 _x9 _x20 h4
  have h9 : p true 0 5 := Classical.byContradiction (fun t => c5 h h8 t)
  have h10 : ¬ p false 4 5 := fun t => c550 h h1 h7 h0 _x9 t h4
  have h11 : p true 4 5 := Classical.byContradiction (fun t => c19 h h10 t)
  have h12 : ¬ p true 2 3 := fun t => c23 h h9 _x22 _x28 t _x37 h11
  have h13 : ¬ p true 3 5 := fun t => c27 h h9 _x22 _x28 _x34 _x37 t
  have h14 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h13)
  have h15 : ¬ p false 1 5 := fun t => c570 h h1 h7 h14 t _x9 _x20
  have h16 : p true 1 5 := Classical.byContradiction (fun t => c10 h h15 t)
  have h17 : ¬ p true 1 6 := fun t => c14976 h t h13 h12 _x22 h3 h9 h11 _x27 _x34 _x42 _x24 _x29 _x28
  have h18 : p true 4 6 := Classical.byContradiction (fun t => c1754 h _x24 _x29 h12 h13 _x27 h17 t _x42)
  have h19 : p true 2 6 := Classical.byContradiction (fun t => c12171 h h17 h11 h12 _x42 t _x25 h6 _x12 h14 _x22 _x28 _x29 _x27)
  exact c489 h h9 _x25 h18 h19 _x28 h16
theorem c14978 (_x12 : p false 2 3) (_x20 : p false 4 6) (_x27 : ¬ p true 0 6) (_x34 : p true 2 4) (_x25 : p true 0 4) (_x42 : ¬ p true 5 6) (_x24 : ¬ p true 0 3) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h2 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : ¬ p false 0 5 := fun t => c552 h t h0 h3 h2 _x20 h1
  have h5 : p true 0 5 := Classical.byContradiction (fun t => c5 h h4 t)
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h7 : ¬ p false 0 2 := fun t => c202 h h6 t _x12 h3 h2 _x20
  have h8 : p true 0 2 := Classical.byContradiction (fun t => c2 h h7 t)
  have h9 : ¬ p true 0 1 := fun t => c14977 h t _x12 _x20 _x27 _x34 _x25 _x42 _x24 h2 _x37 _x29 _x28
  have h10 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h9)
  have h11 : ¬ p false 3 5 := fun t => c524 h h0 h10 h2 _x20 h1 t
  have h12 : ¬ p false 2 6 := fun t => c174 h h0 h10 h2 _x20 t _x12
  have h13 : p true 3 5 := Classical.byContradiction (fun t => c17 h h11 t)
  have h14 : p true 2 6 := Classical.byContradiction (fun t => c15 h h12 t)
  have h15 : ¬ p true 1 5 := fun t => c79 h _x25 h8 _x28 t h13 _x37
  have h16 : ¬ p true 3 6 := fun t => c713 h h5 _x25 _x34 h14 t h13
  have h17 : ¬ p true 4 6 := fun t => c663 h h5 h8 h14 t _x37 h13
  exact c1393 h h9 _x29 _x30 h15 _x27 h16 h17 _x42
theorem c14980 (_x39 : p true 3 6) (_x22 : ¬ p true 0 1) (_x31 : ¬ p true 1 5) (_x33 : p true 2 3) (_x20 : p false 4 6) (_x27 : ¬ p true 0 6) (_x34 : p true 2 4) (_x25 : p true 0 4) (_x42 : ¬ p true 5 6) (_x3 : p false 0 3) (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h3 : ¬ p false 3 5 := fun t => c570 h h0 _x3 t h2 h1 _x20
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h h3 t)
  have h5 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h7 : ¬ p false 0 5 := fun t => c552 h t _x3 h6 h1 _x20 h5
  have h8 : p true 0 5 := Classical.byContradiction (fun t => c5 h h7 t)
  have h9 : ¬ p false 4 5 := fun t => c550 h h0 _x3 h6 h1 t h5
  have h10 : p true 4 5 := Classical.byContradiction (fun t => c19 h h9 t)
  have h11 : ¬ p true 2 6 := fun t => c713 h h8 _x25 _x34 t _x39 h4
  have h12 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h11)
  have h13 : p true 4 6 := Classical.byContradiction (fun t => c1394 h _x22 _x29 _x30 _x31 _x27 h11 t _x42)
  have h14 : ¬ p false 0 2 := fun t => c224 h _x3 t h12 _x20 h1 h6
  have h15 : ¬ p true 0 2 := fun t => c631 h h8 t _x33 _x39 h13 h10
  exact c2 h h14 h15
theorem c14981 (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h4 : ¬ p true 0 3 := fun t => c14780 h t _x30 _x29 _x7
  have h5 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h4)
  have h6 : ¬ p true 5 6 := fun t => c14905 h t _x30 _x29 _x7
  have h7 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h6)
  have h8 : p true 0 4 := Classical.byContradiction (fun t => c14929 h t _x30 _x29 _x7)
  have h9 : p true 2 4 := Classical.byContradiction (fun t => c14949 h t _x30 _x29 _x7)
  have h10 : ¬ p true 0 6 := fun t => c14974 h t _x30 _x29 _x7
  have h11 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h10)
  have h12 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 h10)
  have h13 : ¬ p false 4 5 := fun t => c550 h h11 h5 h1 h3 t h7
  have h14 : ¬ p false 0 5 := fun t => c552 h t h5 h1 h3 h12 h7
  have h15 : p true 4 5 := Classical.byContradiction (fun t => c19 h h13 t)
  have h16 : p true 0 5 := Classical.byContradiction (fun t => c5 h h14 t)
  have h17 : ¬ p false 2 3 := fun t => c14978 h t h12 h10 h9 h8 h6 h4 _x30 h0 _x29 h2
  have h18 : p true 2 3 := Classical.byContradiction (fun t => c12 h h17 t)
  have h19 : ¬ p true 1 5 := fun t => c141 h h16 h8 h0 h18 h2 t
  have h20 : ¬ p true 0 1 := fun t => c23 h h16 t h2 h18 h0 h15
  have h21 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h19)
  have h22 : ¬ p false 3 5 := fun t => c570 h h11 h5 t h21 h3 h12
  have h23 : p true 3 5 := Classical.byContradiction (fun t => c17 h h22 t)
  have h24 : ¬ p true 3 6 := fun t => c14980 h t h20 h19 h18 h12 h10 h9 h8 h6 h5 _x30 _x29
  have h25 : p true 4 6 := Classical.byContradiction (fun t => c1393 h h20 _x29 _x30 h19 h10 h24 t h6)
  have h26 : p true 2 6 := Classical.byContradiction (fun t => c1395 h h20 _x29 _x30 h19 h10 t h24 h6)
  exact c727 h h16 h8 h25 h26 h18 h23
theorem c14982 (_x4 : p false 0 4) (_x26 : p true 0 5) (_x9 : p false 1 4) (_x40 : p true 4 5) (_x13 : p false 2 4) (_x3 : p false 0 3) (_x27 : p true 0 6) (_x30 : p true 1 4) (_x37 : p true 3 4) (_x8 : p false 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 2 6 := fun t => c499 h _x27 _x26 _x40 _x30 _x28 t
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h0)
  have h2 : ¬ p false 1 6 := fun t => c232 h _x4 _x3 _x8 t h1 _x13
  have h3 : p true 1 6 := Classical.byContradiction (fun t => c11 h h2 t)
  have h4 : ¬ p true 3 5 := fun t => c617 h _x27 _x26 t _x37 _x30 h3
  have h5 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h4)
  have h6 : ¬ p false 5 6 := fun t => c816 h _x9 _x8 h5 t h1 _x13
  have h7 : p true 5 6 := Classical.byContradiction (fun t => c21 h h6 t)
  have h8 : ¬ p true 0 2 := fun t => c431 h _x27 t _x28 _x30 _x40 h7
  have h9 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h8)
  have h10 : ¬ p false 2 5 := fun t => c102 h _x4 h9 t h5 _x8 _x9
  have h11 : ¬ p false 3 6 := fun t => c222 h _x4 h9 h1 t _x8 _x9
  have h12 : p true 2 5 := Classical.byContradiction (fun t => c14 h h10 t)
  have h13 : p true 3 6 := Classical.byContradiction (fun t => c18 h h11 t)
  exact c775 h _x30 _x28 h12 h7 h13 _x37
theorem c14983 (_x22 : p true 0 1) (_x23 : ¬ p true 0 2) (_x35 : ¬ p true 2 5) (_x42 : p true 5 6) (_x36 : ¬ p true 2 6) (_x26 : p true 0 5) (_x9 : p false 1 4) (_x34 : ¬ p true 2 4) (_x27 : p true 0 6) (_x30 : p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) : False := by
  have h0 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h2 : ¬ p true 3 5 := fun t => c515 h _x27 _x22 _x30 _x37 t _x42
  have h3 : ¬ p true 3 6 := fun t => c517 h _x26 _x22 _x30 _x37 t _x42
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h2)
  have h5 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h3)
  have h6 : p true 0 3 := Classical.byContradiction (fun t => c1444 h _x23 _x34 _x35 _x36 t _x29 h2 h3)
  have h7 : ¬ p false 1 6 := fun t => c830 h t _x9 h1 h0 h4 h5
  have h8 : ¬ p true 1 6 := fun t => c565 h _x26 h6 _x37 _x30 t _x42
  exact c11 h h7 h8
theorem c14984 (_x42 : p true 5 6) (_x26 : p true 0 5) (_x9 : p false 1 4) (_x40 : p true 4 5) (_x34 : ¬ p true 2 4) (_x3 : p false 0 3) (_x27 : p true 0 6) (_x30 : p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h2 : ¬ p false 0 4 := fun t => c14982 h t _x26 _x9 _x40 h1 _x3 _x27 _x30 _x37 h0 _x28
  have h3 : p true 0 4 := Classical.byContradiction (fun t => c4 h h2 t)
  have h4 : ¬ p true 2 6 := fun t => c499 h _x27 _x26 _x40 _x30 _x28 t
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h4)
  have h6 : ¬ p true 2 5 := fun t => c467 h _x27 h3 _x30 _x28 t _x42
  have h7 : ¬ p true 0 2 := fun t => c431 h _x27 t _x28 _x30 _x40 _x42
  have h8 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h6)
  have h9 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h7)
  have h10 : ¬ p false 4 6 := fun t => c224 h _x3 h9 h5 t _x9 h0
  have h11 : p true 4 6 := Classical.byContradiction (fun t => c20 h h10 t)
  have h12 : ¬ p true 0 1 := fun t => c14983 h t h7 h6 _x42 h4 _x26 _x9 _x34 _x27 _x30 _x37 _x29
  have h13 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h12)
  have h14 : ¬ p false 3 6 := fun t => c168 h _x3 h13 _x9 h1 h5 t
  have h15 : ¬ p false 3 5 := fun t => c48 h _x3 h13 _x9 h1 h8 t
  have h16 : p true 3 6 := Classical.byContradiction (fun t => c18 h h14 t)
  have h17 : p true 3 5 := Classical.byContradiction (fun t => c17 h h15 t)
  exact c2332 h _x37 h17 _x42 h11 _x40 h16
theorem c14985 (_x26 : p true 0 5) (_x9 : p false 1 4) (_x40 : p true 4 5) (_x34 : ¬ p true 2 4) (_x3 : p false 0 3) (_x27 : p true 0 6) (_x30 : p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : ¬ p true 2 6 := fun t => c499 h _x27 _x26 _x40 _x30 _x28 t
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h2)
  have h4 : ¬ p true 5 6 := fun t => c14984 h t _x26 _x9 _x40 _x34 _x3 _x27 _x30 _x37 _x29 _x28
  have h5 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h4)
  have h6 : ¬ p false 3 5 := fun t => c816 h _x9 h1 t h5 h3 h0
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c17 h h6 t)
  have h8 : ¬ p true 0 2 := fun t => c75 h _x26 t _x28 _x30 _x37 h7
  have h9 : ¬ p true 1 6 := fun t => c617 h _x27 _x26 h7 _x37 _x30 t
  have h10 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h8)
  have h11 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h9)
  have h12 : ¬ p false 4 6 := fun t => c224 h _x3 h10 h3 t _x9 h1
  have h13 : ¬ p false 2 5 := fun t => c336 h _x3 h10 t h5 h11 h1
  have h14 : p true 4 6 := Classical.byContradiction (fun t => c20 h h12 t)
  have h15 : p true 2 5 := Classical.byContradiction (fun t => c14 h h13 t)
  exact c495 h _x27 _x26 h15 _x28 _x30 h14
theorem c14986 (_x42 : p true 5 6) (_x5 : p false 0 5) (_x9 : p false 1 4) (_x40 : p true 4 5) (_x13 : p false 2 4) (_x3 : p false 0 3) (_x27 : p true 0 6) (_x30 : p true 1 4) (_x37 : p true 3 4) (_x8 : p false 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p false 2 5 := fun t => c110 h _x5 _x3 _x8 _x9 _x13 t
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h h0 t)
  have h2 : ¬ p true 0 4 := fun t => c467 h _x27 t _x30 _x28 h1 _x42
  have h3 : ¬ p true 0 2 := fun t => c431 h _x27 t _x28 _x30 _x40 _x42
  have h4 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h2)
  have h5 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h3)
  have h6 : ¬ p false 0 1 := fun t => c4881 h h4 _x3 t h5
  have h7 : ¬ p false 3 5 := fun t => c90 h _x5 h5 _x13 _x9 _x8 t
  have h8 : p true 0 1 := Classical.byContradiction (fun t => c1 h h6 t)
  have h9 : p true 3 5 := Classical.byContradiction (fun t => c17 h h7 t)
  exact c515 h _x27 h8 _x30 _x37 h9 _x42
theorem c14987 (_x4 : p false 0 4) (_x1 : p false 0 1) (_x21 : p false 5 6) (_x5 : p false 0 5) (_x9 : p false 1 4) (_x3 : p false 0 3) (_x27 : p true 0 6) (_x30 : p true 1 4) (_x37 : p true 3 4) (_x8 : p false 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p false 3 6 := fun t => c588 h _x5 _x4 _x9 _x8 t _x21
  have h1 : ¬ p false 0 2 := fun t => c4881 h _x4 _x3 _x1 t
  have h2 : p true 3 6 := Classical.byContradiction (fun t => c18 h h0 t)
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c2 h h1 t)
  exact c195 h _x27 h3 _x28 _x30 _x37 h2
theorem c14988 (_x9 : p false 1 4) (_x40 : p true 4 5) (_x34 : ¬ p true 2 4) (_x3 : p false 0 3) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h2 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : ¬ p true 0 5 := fun t => c14985 h t _x9 _x40 _x34 _x3 _x27 h1 h2 _x29 h4
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h5)
  have h7 : ¬ p false 2 5 := fun t => c110 h h6 _x3 h3 _x9 h0 t
  have h8 : p true 2 5 := Classical.byContradiction (fun t => c14 h h7 t)
  have h9 : ¬ p true 5 6 := fun t => c14986 h t h6 _x9 _x40 h0 _x3 _x27 h1 h2 h3 h4
  have h10 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h9)
  have h11 : ¬ p false 4 6 := fun t => c552 h h6 _x3 h3 _x9 t h10
  have h12 : ¬ p true 0 1 := fun t => c14909 h h6 t _x27 _x40 h0 h10 _x3 _x9 h3 h4
  have h13 : p true 4 6 := Classical.byContradiction (fun t => c20 h h11 t)
  have h14 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h12)
  have h15 : ¬ p false 2 6 := fun t => c396 h h6 h14 _x9 h0 t h10
  have h16 : p true 2 6 := Classical.byContradiction (fun t => c15 h h15 t)
  have h17 : ¬ p true 1 5 := fun t => c13308 h _x27 t h16 h1 h8 _x40 h13 h4 _x29
  have h18 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h17)
  have h19 : ¬ p false 2 3 := fun t => c118 h h6 _x3 t h0 _x9 h18
  have h20 : p true 2 3 := Classical.byContradiction (fun t => c12 h h19 t)
  have h21 : ¬ p false 0 4 := fun t => c14987 h t h14 h10 h6 _x9 _x3 _x27 h1 h2 h3 h4
  have h22 : p true 0 4 := Classical.byContradiction (fun t => c4 h h21 t)
  have h23 : ¬ p true 1 6 := fun t => c485 h _x27 h22 _x40 h8 h4 t
  have h24 : ¬ p true 3 6 := fun t => c251 h _x27 h22 h1 h4 h20 t
  have h25 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h23)
  have h26 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h24)
  have h27 : ¬ p false 3 4 := fun t => c564 h h6 _x3 t _x9 h25 h10
  have h28 : ¬ p false 4 5 := fun t => c578 h h6 _x3 h26 h25 _x9 t
  exact c6864 h h19 h7 h11 _x7 h28 h27 h21 h6 h26 h3 h18
theorem c14989 (_x4 : p false 0 4) (_x23 : ¬ p true 0 2) (_x42 : p true 5 6) (_x36 : ¬ p true 2 6) (_x26 : p true 0 5) (_x34 : ¬ p true 2 4) (_x3 : p false 0 3) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h4 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h7 : ¬ p false 0 1 := fun t => c4881 h _x4 _x3 t h0
  have h8 : ¬ p false 1 6 := fun t => c232 h _x4 _x3 h5 t h1 h2
  have h9 : p true 0 1 := Classical.byContradiction (fun t => c1 h h7 t)
  have h10 : p true 1 6 := Classical.byContradiction (fun t => c11 h h8 t)
  have h11 : ¬ p true 3 5 := fun t => c515 h _x27 h9 h3 h4 t _x42
  have h12 : ¬ p true 3 6 := fun t => c517 h _x26 h9 h3 h4 t _x42
  have h13 : ¬ p true 0 3 := fun t => c565 h _x26 t h4 h3 h10 _x42
  have h14 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h11)
  have h15 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h12)
  have h16 : p true 2 5 := Classical.byContradiction (fun t => c1444 h _x23 _x34 t _x36 h13 _x29 h11 h12)
  have h17 : ¬ p false 5 6 := fun t => c696 h _x4 _x3 h14 t h1 h2
  have h18 : ¬ p false 0 5 := fun t => c712 h t _x4 h2 h1 h15 h14
  have h19 : ¬ p false 4 5 := fun t => c660 h _x4 h0 h1 h15 h14 t
  have h20 : ¬ p true 4 6 := fun t => c495 h _x27 _x26 h16 h6 h3 t
  have h21 : p false 2 5 := Classical.byContradiction (fun t => c13469 h t h17 h18 h8 _x3 h19 h0 h7 h1 _x27 h5 _x7)
  have h22 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h20)
  exact c648 h _x4 h0 h21 h14 h15 h22
theorem c14990 (_x22 : p true 0 1) (_x35 : ¬ p true 2 5) (_x23 : ¬ p true 0 2) (_x42 : p true 5 6) (_x36 : ¬ p true 2 6) (_x26 : p true 0 5) (_x34 : ¬ p true 2 4) (_x3 : p false 0 3) (_x27 : p true 0 6) (_x30 : p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) : False := by
  have h0 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h2 : ¬ p true 3 5 := fun t => c515 h _x27 _x22 _x30 _x37 t _x42
  have h3 : ¬ p true 3 6 := fun t => c517 h _x26 _x22 _x30 _x37 t _x42
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h2)
  have h5 : p true 0 3 := Classical.byContradiction (fun t => c1444 h _x23 _x34 _x35 _x36 t _x29 h2 h3)
  have h6 : ¬ p true 1 6 := fun t => c565 h _x26 h5 _x37 _x30 t _x42
  have h7 : ¬ p true 1 5 := fun t => c563 h _x27 h5 _x37 _x30 t _x42
  have h8 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h6)
  have h9 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h7)
  exact c340 h _x3 h0 h1 h8 h9 h4
theorem c14991 (_x38 : ¬ p true 3 5) (_x35 : ¬ p true 2 5) (_x4 : ¬ p false 0 4) (_x23 : ¬ p true 0 2) (_x42 : p true 5 6) (_x36 : ¬ p true 2 6) (_x26 : p true 0 5) (_x9 : ¬ p false 1 4) (_x34 : ¬ p true 2 4) (_x3 : p false 0 3) (_x27 : p true 0 6) (_x30 : p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) : False := by
  have h0 : ¬ p true 0 1 := fun t => c14990 h t _x35 _x23 _x42 _x36 _x26 _x34 _x3 _x27 _x30 _x37 _x29
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h0)
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h4 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h5 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h7 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h8 : ¬ p false 5 6 := fun t => c280 h h3 h1 h6 h7 t h4
  have h9 : ¬ p false 4 5 := fun t => c44 h h3 h1 h6 h7 t h5
  have h10 : ¬ p false 0 6 := fun t => c278 h t h1 h6 h7 h2 h4
  have h11 : ¬ p false 1 6 := fun t => c300 h _x3 h1 t h4 h2 h7
  have h12 : p true 1 6 := Classical.byContradiction (fun t => c11 h h11 t)
  have h13 : ¬ p true 0 3 := fun t => c565 h _x26 t _x37 _x30 h12 _x42
  have h14 : p true 3 6 := Classical.byContradiction (fun t => c1444 h _x23 _x34 _x35 _x36 h13 _x29 _x38 t)
  have h15 : ¬ p true 1 5 := fun t => c613 h _x27 _x26 t _x30 _x37 h14
  have h16 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h15)
  have h17 : ¬ p false 3 4 := fun t => c60 h _x3 h1 h16 h2 h5 t
  have h18 : ¬ p false 3 6 := fun t => c292 h h3 h1 h16 h7 t h4
  exact c1824 h _x4 _x9 h17 h9 h10 h11 h18 h8
theorem c14992 (_x42 : p true 5 6) (_x26 : p true 0 5) (_x40 : p true 4 5) (_x34 : ¬ p true 2 4) (_x3 : p false 0 3) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h2 : ¬ p true 2 6 := fun t => c499 h _x27 _x26 _x40 h1 h0 t
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h2)
  have h4 : ¬ p false 1 4 := fun t => c14988 h t _x40 _x34 _x3 _x27 _x29 _x7
  have h5 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h6 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h8 : ¬ p true 0 2 := fun t => c431 h _x27 t h0 h1 _x40 _x42
  have h9 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h8)
  have h10 : ¬ p false 0 4 := fun t => c14989 h t h8 _x42 h2 _x26 _x34 _x3 _x27 _x29 _x7
  have h11 : p true 0 4 := Classical.byContradiction (fun t => c4 h h10 t)
  have h12 : ¬ p true 2 5 := fun t => c467 h _x27 h11 h1 h0 t _x42
  have h13 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h12)
  have h14 : ¬ p true 0 1 := fun t => c14990 h t h12 h8 _x42 h2 _x26 _x34 _x3 _x27 h1 h6 _x29
  have h15 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h14)
  have h16 : p true 3 5 := Classical.byContradiction (fun t => c14991 h t h12 h10 h8 _x42 h2 _x26 h4 _x34 _x3 _x27 h1 h6 _x29)
  have h17 : ¬ p true 2 3 := fun t => c131 h _x26 h11 h1 h0 t h16
  have h18 : ¬ p true 1 6 := fun t => c617 h _x27 _x26 h16 h6 h1 t
  have h19 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h18)
  have h20 : p true 1 5 := Classical.byContradiction (fun t => c13813 h h1 h17 _x42 t h14 _x40 h11 _x26 h18 _x27 _x29 h0)
  have h21 : ¬ p false 0 5 := fun t => c352 h t _x3 h7 h19 h3 h13
  have h22 : ¬ p false 5 6 := fun t => c336 h _x3 h9 h13 t h19 h7
  have h23 : ¬ p false 3 5 := fun t => c300 h _x3 h15 h19 h3 h13 t
  have h24 : ¬ p false 4 6 := fun t => c216 h _x3 h9 h5 t h19 h7
  have h25 : ¬ p false 3 4 := fun t => c180 h _x3 h15 h19 h3 h5 t
  have h26 : ¬ p true 3 6 := fun t => c591 h _x27 h11 h1 h20 h16 t
  have h27 : ¬ p false 3 6 := fun t => c8092 h h21 h22 h24 h25 h10 _x3 h19 h23 h9 h4 t
  exact c18 h h27 h26
theorem c14993 (_x4 : p false 0 4) (_x21 : p false 5 6) (_x15 : p false 2 6) (_x26 : p true 0 5) (_x13 : p false 2 4) (_x3 : p false 0 3) (_x27 : p true 0 6) (_x30 : p true 1 4) (_x37 : p true 3 4) (_x8 : p false 1 3) : False := by
  have h0 : ¬ p false 1 6 := fun t => c232 h _x4 _x3 _x8 t _x15 _x13
  have h1 : ¬ p false 3 5 := fun t => c696 h _x4 _x3 t _x21 _x15 _x13
  have h2 : p true 1 6 := Classical.byContradiction (fun t => c11 h h0 t)
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h h1 t)
  exact c617 h _x27 _x26 h3 _x37 _x30 h2
theorem c14994 (_x39 : p true 3 6) (_x21 : p false 5 6) (_x15 : p false 2 6) (_x26 : p true 0 5) (_x3 : p false 0 3) (_x27 : p true 0 6) (_x30 : p true 1 4) (_x37 : p true 3 4) (_x8 : p false 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 0 2 := fun t => c195 h _x27 t _x28 _x30 _x37 _x39
  have h1 : ¬ p true 1 5 := fun t => c613 h _x27 _x26 t _x30 _x37 _x39
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h0)
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h1)
  exact c344 h _x3 h2 _x15 _x21 h3 _x8
theorem c14995 (_x2 : p false 0 2) (_x35 : ¬ p true 2 5) (_x32 : p true 1 6) (_x38 : ¬ p true 3 5) (_x39 : ¬ p true 3 6) (_x21 : p false 5 6) (_x36 : ¬ p true 2 6) (_x26 : p true 0 5) (_x40 : p true 4 5) (_x34 : ¬ p true 2 4) (_x3 : p false 0 3) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : ¬ p false 4 6 := fun t => c644 h _x3 _x2 h2 t _x21 h0
  have h5 : ¬ p false 1 5 := fun t => c344 h _x3 _x2 h1 _x21 t h3
  have h6 : p true 4 6 := Classical.byContradiction (fun t => c20 h h4 t)
  have h7 : p true 1 5 := Classical.byContradiction (fun t => c10 h h5 t)
  have h8 : ¬ p true 0 2 := fun t => c439 h _x26 t _x28 _x32 h6 _x40
  have h9 : ¬ p true 0 3 := fun t => c569 h _x26 t _x37 h6 _x32 h7
  exact c1444 h h8 _x34 _x35 _x36 h9 _x29 _x38 _x39
theorem c14996 (_x32 : p true 1 6) (_x12 : p false 2 3) (_x38 : ¬ p true 3 5) (_x26 : p true 0 5) (_x40 : p true 4 5) (_x34 : ¬ p true 2 4) (_x3 : p false 0 3) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h4 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h5 : ¬ p true 2 6 := fun t => c499 h _x27 _x26 _x40 h4 h1 t
  have h6 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h5)
  have h7 : ¬ p true 5 6 := fun t => c14992 h t _x26 _x40 _x34 _x3 _x27 _x29 _x7
  have h8 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h7)
  have h9 : ¬ p true 3 6 := fun t => c14994 h t h8 h6 _x26 _x3 _x27 h4 h3 h2 h1
  have h10 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h9)
  have h11 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h12 : ¬ p false 0 4 := fun t => c14993 h t h8 h6 _x26 h11 _x3 _x27 h4 h3 h2
  have h13 : p true 0 4 := Classical.byContradiction (fun t => c4 h h12 t)
  have h14 : ¬ p false 1 4 := fun t => c14988 h t _x40 _x34 _x3 _x27 _x29 _x7
  have h15 : ¬ p true 2 5 := fun t => c485 h _x27 h13 _x40 t h1 _x32
  have h16 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h15)
  have h17 : ¬ p false 0 2 := fun t => c14995 h t h15 _x32 _x38 h9 h8 h5 _x26 _x40 _x34 _x3 h3 _x29 h1
  have h18 : p true 0 2 := Classical.byContradiction (fun t => c2 h h17 t)
  have h19 : ¬ p true 4 6 := fun t => c439 h _x26 h18 h1 _x32 t _x40
  have h20 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h19)
  have h21 : ¬ p false 0 5 := fun t => c672 h t _x3 _x12 h11 h20 h8
  have h22 : ¬ p false 1 6 := fun t => c810 h t h2 h0 h16 h11 h20
  have h23 : ¬ p false 0 6 := fun t => c690 h t _x3 h0 h16 h11 h20
  have h24 : ¬ p false 1 5 := fun t => c822 h t h2 h10 h20 h11 h16
  exact c868 h h17 h12 h21 h23 _x7 h14 h24 h22
theorem c14997 (_x35 : p true 2 5) (_x32 : ¬ p true 1 6) (_x33 : ¬ p true 2 3) (_x38 : ¬ p true 3 5) (_x42 : ¬ p true 5 6) (_x36 : ¬ p true 2 6) (_x26 : p true 0 5) (_x27 : p true 0 6) (_x30 : p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 0 3 := fun t => c123 h _x26 t _x37 _x30 _x28 _x35
  have h1 : ¬ p true 4 6 := fun t => c495 h _x27 _x26 _x35 _x28 _x30 t
  exact c1752 h h0 _x29 _x33 _x38 _x32 _x36 h1 _x42
theorem c14998 (_x33 : ¬ p true 2 3) (_x38 : ¬ p true 3 5) (_x26 : p true 0 5) (_x40 : p true 4 5) (_x34 : ¬ p true 2 4) (_x3 : p false 0 3) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h1 : ¬ p true 5 6 := fun t => c14992 h t _x26 _x40 _x34 _x3 _x27 _x29 _x7
  have h2 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h1)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h5 : ¬ p true 2 6 := fun t => c499 h _x27 _x26 _x40 h4 h3 t
  have h6 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h5)
  have h7 : ¬ p false 1 4 := fun t => c14988 h t _x40 _x34 _x3 _x27 _x29 _x7
  have h8 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h9 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h10 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h11 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h12 : ¬ p true 1 6 := fun t => c14996 h t h11 _x38 _x26 _x40 _x34 _x3 _x27 _x29 _x7
  have h13 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h12)
  have h14 : ¬ p false 4 5 := fun t => c790 h h13 h10 h11 h8 t h2
  have h15 : ¬ p true 2 5 := fun t => c14997 h t h12 _x33 _x38 h1 h5 _x26 _x27 h4 h9 _x29 h3
  have h16 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h15)
  have h17 : ¬ p false 0 5 := fun t => c352 h t _x3 h10 h13 h6 h16
  have h18 : ¬ p false 0 2 := fun t => c336 h _x3 t h16 h2 h13 h10
  have h19 : ¬ p false 0 1 := fun t => c300 h _x3 t h13 h6 h16 h0
  have h20 : ¬ p false 3 4 := fun t => c802 h h13 h10 t h8 h16 h2
  have h21 : ¬ p false 4 6 := fun t => c810 h h13 h10 h0 h16 h8 t
  have h22 : p true 0 2 := Classical.byContradiction (fun t => c2 h h18 t)
  have h23 : p false 0 6 := Classical.byContradiction (fun t => c1023 h h19 h18 h17 t h7 h20 h14 h21)
  have h24 : p true 4 6 := Classical.byContradiction (fun t => c20 h h21 t)
  have h25 : ¬ p false 1 5 := fun t => c350 h h23 _x3 h10 t h16 h6
  have h26 : ¬ p true 1 5 := fun t => c435 h _x27 h22 h3 t _x40 h24
  exact c10 h h25 h26
theorem c14999 (_x38 : ¬ p true 3 5) (_x26 : p true 0 5) (_x40 : p true 4 5) (_x34 : ¬ p true 2 4) (_x3 : p false 0 3) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h4 : ¬ p true 2 6 := fun t => c499 h _x27 _x26 _x40 h3 h0 t
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h4)
  have h6 : ¬ p true 5 6 := fun t => c14992 h t _x26 _x40 _x34 _x3 _x27 _x29 _x7
  have h7 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h6)
  have h8 : ¬ p true 3 6 := fun t => c14994 h t h7 h5 _x26 _x3 _x27 h3 h2 h1 h0
  have h9 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h8)
  have h10 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h11 : ¬ p false 0 4 := fun t => c14993 h t h7 h5 _x26 h10 _x3 _x27 h3 h2 h1
  have h12 : p true 0 4 := Classical.byContradiction (fun t => c4 h h11 t)
  have h13 : ¬ p false 1 4 := fun t => c14988 h t _x40 _x34 _x3 _x27 _x29 _x7
  have h14 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h15 : p true 2 3 := Classical.byContradiction (fun t => c14998 h t _x38 _x26 _x40 _x34 _x3 _x27 _x29 _x7)
  have h16 : ¬ p true 1 5 := fun t => c141 h _x26 h12 h2 h15 h0 t
  have h17 : ¬ p true 0 1 := fun t => c23 h _x26 t h0 h15 h2 _x40
  have h18 : ¬ p true 1 6 := fun t => c261 h _x27 h12 h2 h15 h0 t
  have h19 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h16)
  have h20 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h17)
  have h21 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h18)
  have h22 : ¬ p false 4 5 := fun t => c818 h h19 h1 h9 h5 h10 t
  have h23 : ¬ p false 3 4 := fun t => c804 h h19 h1 t h10 h5 h7
  have h24 : ¬ p false 0 2 := fun t => c292 h t h20 h19 h14 h9 h5
  have h25 : ¬ p false 2 5 := fun t => c300 h _x3 h20 h21 h5 t h14
  have h26 : ¬ p false 2 3 := fun t => c294 h _x3 h20 h19 h7 h5 t
  have h27 : ¬ p false 4 6 := fun t => c11988 h h9 h26 h5 h13 h23 h19 t h11 h20 h25 _x7 _x3 h14
  exact c1482 h h24 _x7 h26 h25 h13 h23 h22 h27
theorem c15000 (_x26 : p true 0 5) (_x40 : p true 4 5) (_x34 : ¬ p true 2 4) (_x3 : p false 0 3) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h2 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : ¬ p true 5 6 := fun t => c14992 h t _x26 _x40 _x34 _x3 _x27 _x29 _x7
  have h6 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h5)
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c14999 h t _x26 _x40 _x34 _x3 _x27 _x29 _x7)
  have h8 : ¬ p true 0 2 := fun t => c75 h _x26 t h4 h1 h2 h7
  have h9 : ¬ p true 1 6 := fun t => c617 h _x27 _x26 h7 h2 h1 t
  have h10 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h8)
  have h11 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h9)
  have h12 : ¬ p false 2 5 := fun t => c336 h _x3 h10 t h6 h11 h3
  have h13 : ¬ p false 4 6 := fun t => c216 h _x3 h10 h0 t h11 h3
  have h14 : p true 2 5 := Classical.byContradiction (fun t => c14 h h12 t)
  have h15 : p true 4 6 := Classical.byContradiction (fun t => c20 h h13 t)
  exact c495 h _x27 _x26 h14 h4 h1 h15
theorem c15001 (_x10 : ¬ p false 1 5) (_x1 : ¬ p false 0 1) (_x4 : p false 0 4) (_x21 : ¬ p false 5 6) (_x17 : p false 3 5) (_x2 : p false 0 2) (_x5 : p false 0 5) (_x9 : ¬ p false 1 4) (_x40 : p true 4 5) (_x13 : p false 2 4) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h2 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h3 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h4 : ¬ p true 3 6 := fun t => c531 h _x27 h0 h3 _x40 h2 t
  have h5 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h4)
  have h6 : ¬ p false 2 6 := fun t => c712 h _x5 _x4 _x13 t h5 _x17
  have h7 : ¬ p false 4 6 := fun t => c642 h _x5 _x2 _x13 t h5 _x17
  have h8 : p true 2 6 := Classical.byContradiction (fun t => c15 h h6 t)
  have h9 : p false 0 6 := Classical.byContradiction (fun t => c1374 h _x1 _x7 _x9 _x10 t h6 h7 _x21)
  have h10 : ¬ p true 2 5 := fun t => c399 h _x27 h0 h1 _x40 t h8
  have h11 : ¬ p false 2 5 := fun t => c710 h h9 _x4 _x13 t _x17 h5
  exact c14 h h11 h10
theorem c15002 (_x25 : ¬ p true 0 4) (_x21 : ¬ p false 5 6) (_x17 : p false 3 5) (_x42 : p true 5 6) (_x26 : ¬ p true 0 5) (_x9 : ¬ p false 1 4) (_x40 : p true 4 5) (_x13 : p false 2 4) (_x3 : p false 0 3) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h2 : ¬ p true 0 2 := fun t => c431 h _x27 t h0 h1 _x40 _x42
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h2)
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h5 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h7 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h8 : ¬ p false 0 1 := fun t => c4881 h h7 _x3 t h3
  have h9 : p true 0 1 := Classical.byContradiction (fun t => c1 h h8 t)
  have h10 : p false 1 5 := Classical.byContradiction (fun t => c15001 h t h8 h7 _x21 _x17 h3 h4 _x9 _x40 _x13 _x27 _x29 _x7)
  have h11 : ¬ p false 2 5 := fun t => c112 h h7 _x3 h6 h10 t _x13
  have h12 : ¬ p false 2 3 := fun t => c136 h h4 h7 _x13 t h6 h10
  have h13 : p true 2 5 := Classical.byContradiction (fun t => c14 h h11 t)
  have h14 : p true 2 3 := Classical.byContradiction (fun t => c12 h h12 t)
  have h15 : ¬ p true 3 6 := fun t => c775 h h1 h0 h13 _x42 t h5
  have h16 : ¬ p true 4 6 := fun t => c387 h _x27 h9 h0 h13 _x40 t
  have h17 : ¬ p true 0 3 := fun t => c33 h t h9 h0 h13 _x40 h5
  have h18 : ¬ p true 2 6 := fun t => c399 h _x27 h9 h1 _x40 h13 t
  have h19 : ¬ p true 1 6 := fun t => c835 h t h1 h5 h14 h13 _x42
  exact c1141 h h2 h17 _x25 _x26 h19 h18 h15 h16
theorem c15003 (_x22 : p true 0 1) (_x35 : ¬ p true 2 5) (_x25 : p true 0 4) (_x21 : ¬ p false 5 6) (_x38 : ¬ p true 3 5) (_x23 : ¬ p true 0 2) (_x42 : p true 5 6) (_x5 : p false 0 5) (_x9 : ¬ p false 1 4) (_x40 : p true 4 5) (_x34 : ¬ p true 2 4) (_x3 : p false 0 3) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h5 : ¬ p true 2 6 := fun t => c393 h _x25 _x22 _x28 t _x42 _x40
  have h6 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h5)
  have h7 : ¬ p false 1 6 := fun t => c338 h _x5 h2 h6 t h4 h1
  have h8 : p true 1 6 := Classical.byContradiction (fun t => c11 h h7 t)
  have h9 : ¬ p true 0 3 := fun t => c549 h t _x22 h8 _x42 _x40 _x37
  have h10 : p true 3 6 := Classical.byContradiction (fun t => c1444 h _x23 _x34 _x35 h5 h9 _x29 _x38 t)
  have h11 : ¬ p true 1 5 := fun t => c535 h _x25 _x22 t _x42 h10 _x37
  have h12 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h11)
  have h13 : ¬ p false 0 4 := fun t => c112 h t _x3 h4 h12 h0 h3
  have h14 : ¬ p false 3 4 := fun t => c94 h _x5 h2 h3 t h4 h12
  have h15 : ¬ p false 4 5 := fun t => c96 h _x3 h2 h3 t h12 h4
  have h16 : ¬ p false 0 6 := fun t => c350 h t _x3 h4 h12 h0 h6
  have h17 : ¬ p false 3 6 := fun t => c342 h _x5 h2 h6 t h4 h12
  exact c1824 h h13 _x9 h14 h15 h16 h7 h17 _x21
theorem c15005 (_x11 : ¬ p false 1 6) (_x15 : ¬ p false 2 6) (_x10 : p false 1 5) (_x16 : ¬ p false 3 4) (_x19 : ¬ p false 4 5) (_x4 : ¬ p false 0 4) (_x14 : p false 2 5) (_x21 : ¬ p false 5 6) (_x2 : p false 0 2) (_x9 : ¬ p false 1 4) (_x8 : p false 1 3) : False := by
  have h0 : p false 3 6 := Classical.byContradiction (fun t => c1822 h _x4 _x9 _x16 _x19 _x11 _x15 t _x21)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c1825 h _x4 _x9 _x16 _x19 t _x11 _x15 _x21)
  exact c330 h h1 _x2 _x14 _x10 _x8 h0
theorem c15006 (_x15 : ¬ p false 2 6) (_x10 : p false 1 5) (_x12 : p false 2 3) (_x16 : ¬ p false 3 4) (_x19 : ¬ p false 4 5) (_x4 : ¬ p false 0 4) (_x1 : p false 0 1) (_x14 : p false 2 5) (_x21 : ¬ p false 5 6) (_x2 : p false 0 2) (_x5 : p false 0 5) (_x9 : ¬ p false 1 4) (_x8 : p false 1 3) : False := by
  have h0 : p false 1 6 := Classical.byContradiction (fun t => c15005 h t _x15 _x10 _x16 _x19 _x4 _x14 _x21 _x2 _x9 _x8)
  have h1 : ¬ p false 0 6 := fun t => c376 h t _x5 _x14 _x12 _x8 h0
  have h2 : ¬ p false 3 6 := fun t => c302 h _x5 _x1 h0 t _x12 _x14
  exact c1823 h _x4 _x9 _x16 _x19 h1 _x15 h2 _x21
theorem c15007 (_x15 : p false 2 6) (_x16 : ¬ p false 3 4) (_x19 : ¬ p false 4 5) (_x4 : ¬ p false 0 4) (_x1 : p false 0 1) (_x14 : p false 2 5) (_x21 : ¬ p false 5 6) (_x17 : p false 3 5) (_x2 : p false 0 2) (_x5 : p false 0 5) (_x9 : ¬ p false 1 4) (_x8 : p false 1 3) : False := by
  have h0 : ¬ p false 1 6 := fun t => c338 h _x5 _x2 _x15 t _x8 _x17
  have h1 : ¬ p false 3 6 := fun t => c282 h _x5 _x1 _x8 t _x15 _x14
  have h2 : ¬ p false 0 6 := fun t => c278 h t _x1 _x8 _x17 _x14 _x15
  exact c1824 h _x4 _x9 _x16 _x19 h2 h0 h1 _x21
theorem c15008 (_x21 : ¬ p false 5 6) (_x38 : ¬ p true 3 5) (_x42 : p true 5 6) (_x40 : p true 4 5) (_x34 : ¬ p true 2 4) (_x3 : p false 0 3) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h3 : ¬ p true 0 2 := fun t => c431 h _x27 t h1 h2 _x40 _x42
  have h4 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h3)
  have h5 : ¬ p true 0 5 := fun t => c15000 h t _x40 _x34 _x3 _x27 _x29 _x7
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h5)
  have h7 : ¬ p false 1 4 := fun t => c14988 h t _x40 _x34 _x3 _x27 _x29 _x7
  have h8 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h9 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h10 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h11 : p true 0 4 := Classical.byContradiction (fun t => c15002 h t _x21 h0 _x42 h5 h7 _x40 h8 _x3 _x27 _x29 _x7)
  have h12 : ¬ p true 2 5 := fun t => c467 h _x27 h11 h2 h1 t _x42
  have h13 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h12)
  have h14 : ¬ p true 0 1 := fun t => c15003 h t h12 h11 _x21 _x38 h3 _x42 h6 h7 _x40 _x34 _x3 h9 _x29 h1
  have h15 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h14)
  have h16 : ¬ p false 0 4 := fun t => c42 h t h15 h10 h0 h13 h8
  have h17 : ¬ p false 4 5 := fun t => c44 h h4 h15 h10 h0 t h8
  have h18 : ¬ p false 3 4 := fun t => c38 h h6 h15 h10 t h8 h13
  have h19 : ¬ p false 2 6 := fun t => c15007 h t h18 h17 h16 h15 h13 _x21 h0 h4 h6 h7 h10
  have h20 : p true 2 6 := Classical.byContradiction (fun t => c15 h h19 t)
  have h21 : ¬ p true 1 5 := fun t => c483 h _x27 h11 _x40 t h1 h20
  have h22 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h21)
  have h23 : ¬ p false 2 3 := fun t => c15006 h h19 h22 t h18 h17 h16 h15 h13 _x21 h4 h6 h7 h10
  have h24 : p false 1 6 := Classical.byContradiction (fun t => c15005 h t h19 h22 h18 h17 h16 h13 _x21 h4 h7 h10)
  have h25 : p true 2 3 := Classical.byContradiction (fun t => c12 h h23 t)
  have h26 : ¬ p false 3 6 := fun t => c304 h h4 h15 h24 t h0 h13
  have h27 : ¬ p true 3 6 := fun t => c753 h h2 h1 h25 t _x42 _x40
  exact c18 h h26 h27
theorem c15009 (_x4 : p false 0 4) (_x21 : p false 5 6) (_x17 : p false 3 5) (_x2 : p false 0 2) (_x5 : p false 0 5) (_x9 : ¬ p false 1 4) (_x13 : p false 2 4) (_x3 : p false 0 3) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 4 6 := fun t => c644 h _x3 _x2 _x13 t _x21 _x17
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h2 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : ¬ p false 2 6 := fun t => c696 h _x4 _x3 _x17 _x21 t _x13
  have h5 : ¬ p false 0 1 := fun t => c4881 h _x4 _x3 t _x2
  have h6 : p true 2 6 := Classical.byContradiction (fun t => c15 h h4 t)
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c1 h h5 t)
  have h8 : ¬ p true 2 3 := fun t => c171 h _x27 h7 h1 h2 t h6
  have h9 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h8)
  have h10 : ¬ p false 0 6 := fun t => c706 h t _x4 _x13 h9 _x17 _x21
  have h11 : ¬ p false 3 6 := fun t => c708 h _x5 _x4 _x13 h9 t _x21
  have h12 : ¬ p false 1 5 := fun t => c136 h _x5 _x4 _x13 h9 h3 t
  exact c1376 h h5 _x7 _x9 h12 h10 h4 h11 h0
theorem c15010 (_x22 : p true 0 1) (_x35 : ¬ p true 2 5) (_x25 : p true 0 4) (_x21 : p false 5 6) (_x38 : ¬ p true 3 5) (_x2 : p false 0 2) (_x42 : p true 5 6) (_x40 : p true 4 5) (_x34 : ¬ p true 2 4) (_x3 : p false 0 3) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h2 : ¬ p false 1 6 := fun t => c336 h _x3 _x2 h1 _x21 t h0
  have h3 : p true 1 6 := Classical.byContradiction (fun t => c11 h h2 t)
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h5 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h6 : ¬ p false 4 6 := fun t => c644 h _x3 _x2 h4 t _x21 h5
  have h7 : p true 4 6 := Classical.byContradiction (fun t => c20 h h6 t)
  have h8 : ¬ p true 2 6 := fun t => c393 h _x25 _x22 _x28 t _x42 _x40
  have h9 : ¬ p true 0 3 := fun t => c549 h t _x22 h3 _x42 _x40 _x37
  have h10 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h8)
  have h11 : ¬ p true 1 5 := fun t => c14793 h t _x38 h7 h8 _x25 _x35 _x22 _x34 _x42 h9 _x37 _x29 _x28
  have h12 : ¬ p false 1 5 := fun t => c344 h _x3 _x2 h10 _x21 t h0
  exact c10 h h12 h11
theorem c15011 (_x38 : ¬ p true 3 5) (_x42 : p true 5 6) (_x40 : p true 4 5) (_x34 : ¬ p true 2 4) (_x3 : p false 0 3) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h2 : ¬ p true 0 2 := fun t => c431 h _x27 t h0 h1 _x40 _x42
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h2)
  have h4 : ¬ p true 0 5 := fun t => c15000 h t _x40 _x34 _x3 _x27 _x29 _x7
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h4)
  have h6 : ¬ p false 1 4 := fun t => c14988 h t _x40 _x34 _x3 _x27 _x29 _x7
  have h7 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h8 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h9 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h10 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h11 : p false 5 6 := Classical.byContradiction (fun t => c15008 h t _x38 _x42 _x40 _x34 _x3 _x27 _x29 _x7)
  have h12 : ¬ p false 0 4 := fun t => c15009 h t h11 h10 h3 h5 h6 h7 _x3 _x27 _x29 _x7
  have h13 : p true 0 4 := Classical.byContradiction (fun t => c4 h h12 t)
  have h14 : ¬ p true 2 5 := fun t => c467 h _x27 h13 h1 h0 t _x42
  have h15 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h14)
  have h16 : ¬ p false 1 6 := fun t => c336 h _x3 h3 h15 h11 t h9
  have h17 : p true 1 6 := Classical.byContradiction (fun t => c11 h h16 t)
  have h18 : ¬ p true 2 3 := fun t => c261 h _x27 h13 h8 t h0 h17
  have h19 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h18)
  have h20 : ¬ p true 0 1 := fun t => c15010 h t h14 h13 h11 _x38 h3 _x42 _x40 _x34 _x3 h8 _x29 h0
  have h21 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h20)
  have h22 : ¬ p false 2 6 := fun t => c280 h h3 h21 h9 h10 h11 t
  have h23 : ¬ p false 3 6 := fun t => c284 h h3 h21 h9 t h11 h15
  have h24 : ¬ p false 4 5 := fun t => c44 h h3 h21 h9 h10 t h7
  have h25 : ¬ p false 0 6 := fun t => c274 h t h21 h9 h19 h15 h11
  have h26 : ¬ p false 3 4 := fun t => c38 h h5 h21 h9 t h7 h15
  exact c1826 h h12 h6 h26 h24 h25 h16 h22 h23
theorem c15012 (_x42 : p true 5 6) (_x40 : p true 4 5) (_x34 : ¬ p true 2 4) (_x3 : p false 0 3) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p true 0 5 := fun t => c15000 h t _x40 _x34 _x3 _x27 _x29 _x7
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h0)
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h3 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h6 : ¬ p true 0 2 := fun t => c431 h _x27 t h5 h2 _x40 _x42
  have h7 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h6)
  have h8 : p true 3 5 := Classical.byContradiction (fun t => c15011 h t _x42 _x40 _x34 _x3 _x27 _x29 _x7)
  have h9 : ¬ p true 2 6 := fun t => c787 h h2 h5 t _x42 h8 h3
  have h10 : ¬ p true 0 1 := fun t => c515 h _x27 t h2 h3 h8 _x42
  have h11 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h9)
  have h12 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h10)
  have h13 : ¬ p false 0 4 := fun t => c4881 h t _x3 h12 h7
  have h14 : p true 0 4 := Classical.byContradiction (fun t => c4 h h13 t)
  have h15 : ¬ p true 2 5 := fun t => c467 h _x27 h14 h2 h5 t _x42
  have h16 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h15)
  have h17 : ¬ p false 1 6 := fun t => c352 h h1 _x3 h4 t h11 h16
  have h18 : ¬ p false 3 6 := fun t => c282 h h1 h12 h4 t h11 h16
  have h19 : p true 1 6 := Classical.byContradiction (fun t => c11 h h17 t)
  have h20 : p true 3 6 := Classical.byContradiction (fun t => c18 h h18 t)
  have h21 : ¬ p true 2 3 := fun t => c261 h _x27 h14 h3 t h5 h19
  have h22 : ¬ p true 0 3 := fun t => c577 h h14 t h8 _x42 h19 h2
  exact c13161 h h4 h10 h15 h0 h2 h20 _x34 h9 h8 h21 h22
theorem c15013 (_x4 : p false 0 4) (_x17 : p false 3 5) (_x21 : p false 5 6) (_x5 : p false 0 5) (_x9 : ¬ p false 1 4) (_x13 : p false 2 4) (_x3 : p false 0 3) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : ¬ p false 2 6 := fun t => c696 h _x4 _x3 _x17 _x21 t _x13
  have h5 : ¬ p false 0 2 := fun t => c15009 h _x4 _x21 _x17 t _x5 _x9 _x13 _x3 _x27 _x29 _x7
  have h6 : p true 2 6 := Classical.byContradiction (fun t => c15 h h4 t)
  have h7 : p true 0 2 := Classical.byContradiction (fun t => c2 h h5 t)
  have h8 : ¬ p true 3 6 := fun t => c195 h _x27 h7 h3 h0 h1 t
  have h9 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h8)
  have h10 : ¬ p false 2 3 := fun t => c708 h _x5 _x4 _x13 t h9 _x21
  have h11 : ¬ p false 2 5 := fun t => c704 h _x4 _x3 h9 _x21 t _x13
  have h12 : p true 2 3 := Classical.byContradiction (fun t => c12 h h10 t)
  have h13 : ¬ p true 0 1 := fun t => c171 h _x27 t h0 h1 h12 h6
  have h14 : ¬ p true 1 6 := fun t => c207 h _x27 h7 h12 h1 h0 t
  have h15 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h13)
  have h16 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h14)
  have h17 : ¬ p false 4 6 := fun t => c508 h _x4 h15 h2 _x17 _x21 t
  have h18 : ¬ p false 4 5 := fun t => c512 h _x4 h15 h2 h9 _x21 t
  have h19 : ¬ p false 3 4 := fun t => c546 h _x4 h15 h16 _x21 _x17 t
  exact c1462 h _x7 h10 h11 h4 _x9 h19 h18 h17
theorem c15014 (_x36 : p true 2 6) (_x41 : p true 4 6) (_x22 : p true 0 1) (_x25 : p true 0 4) (_x42 : ¬ p true 5 6) (_x26 : ¬ p true 0 5) (_x40 : p true 4 5) (_x27 : p true 0 6) (_x30 : p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 2 5 := fun t => c387 h _x27 _x22 _x28 t _x40 _x41
  have h1 : ¬ p true 2 3 := fun t => c143 h _x27 _x22 _x28 t _x37 _x41
  have h2 : ¬ p true 3 6 := fun t => c151 h _x25 _x22 _x28 _x36 t _x37
  have h3 : ¬ p true 0 3 := fun t => c243 h _x27 t _x37 _x30 _x28 _x36
  have h4 : ¬ p true 1 5 := fun t => c483 h _x27 _x25 _x40 t _x28 _x36
  exact c1705 h h3 _x29 h1 h2 _x26 h4 h0 _x42
theorem c15015 (_x2 : p false 0 2) (_x22 : p true 0 1) (_x25 : p true 0 4) (_x38 : ¬ p true 3 5) (_x42 : ¬ p true 5 6) (_x26 : ¬ p true 0 5) (_x40 : p true 4 5) (_x34 : ¬ p true 2 4) (_x3 : p false 0 3) (_x27 : p true 0 6) (_x30 : p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h5 : ¬ p false 4 6 := fun t => c644 h _x3 _x2 h3 t h1 h0
  have h6 : p true 4 6 := Classical.byContradiction (fun t => c20 h h5 t)
  have h7 : ¬ p true 2 3 := fun t => c143 h _x27 _x22 _x28 t _x37 h6
  have h8 : ¬ p true 2 5 := fun t => c387 h _x27 _x22 _x28 t _x40 h6
  have h9 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h7)
  have h10 : ¬ p false 1 6 := fun t => c324 h h2 _x2 h9 h4 t h1
  have h11 : p true 1 6 := Classical.byContradiction (fun t => c11 h h10 t)
  have h12 : ¬ p true 2 6 := fun t => c15014 h t h6 _x22 _x25 _x42 _x26 _x40 _x27 _x30 _x37 _x29 _x28
  have h13 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h12)
  have h14 : ¬ p false 1 5 := fun t => c344 h _x3 _x2 h13 h1 t h4
  have h15 : p true 1 5 := Classical.byContradiction (fun t => c10 h h14 t)
  have h16 : ¬ p true 0 3 := fun t => c567 h _x27 t _x37 _x40 h15 h11
  have h17 : ¬ p true 3 6 := fun t => c531 h _x27 _x22 h15 _x40 _x37 t
  have h18 : ¬ p true 0 2 := fun t => c435 h _x27 t _x28 h15 _x40 h6
  exact c1444 h h18 _x34 h8 h12 h16 _x29 _x38 h17
theorem c15016 (_x36 : p true 2 6) (_x39 : ¬ p true 3 6) (_x22 : p true 0 1) (_x25 : p true 0 4) (_x42 : ¬ p true 5 6) (_x26 : ¬ p true 0 5) (_x40 : p true 4 5) (_x27 : p true 0 6) (_x30 : p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 0 3 := fun t => c243 h _x27 t _x37 _x30 _x28 _x36
  have h1 : ¬ p true 1 5 := fun t => c483 h _x27 _x25 _x40 t _x28 _x36
  have h2 : ¬ p true 2 3 := fun t => c171 h _x27 _x22 _x30 _x37 t _x36
  have h3 : ¬ p true 2 5 := fun t => c399 h _x27 _x22 _x30 _x40 t _x36
  exact c1705 h h0 _x29 h2 _x39 _x26 h1 h3 _x42
theorem c15017 (_x20 : p false 4 6) (_x15 : p false 2 6) (_x18 : p false 3 6) (_x17 : p false 3 5) (_x21 : p false 5 6) (_x5 : p false 0 5) (_x9 : ¬ p false 1 4) (_x13 : p false 2 4) (_x3 : p false 0 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 4 5 := fun t => c698 h _x5 _x3 _x18 _x15 _x13 t
  have h1 : ¬ p false 3 4 := fun t => c684 h _x5 _x3 t _x13 _x15 _x21
  have h2 : ¬ p false 2 3 := fun t => c672 h _x5 _x3 t _x13 _x20 _x21
  have h3 : ¬ p false 2 5 := fun t => c702 h _x5 _x3 _x18 _x20 _x13 t
  exact c10452 h _x3 h0 _x15 _x20 _x21 h1 _x17 _x9 _x7 h2 h3 _x13
theorem c15018 (_x22 : p true 0 1) (_x38 : ¬ p true 3 5) (_x40 : p true 4 5) (_x34 : ¬ p true 2 4) (_x3 : p false 0 3) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : ¬ p false 1 4 := fun t => c14988 h t _x40 _x34 _x3 _x27 _x29 _x7
  have h2 : ¬ p true 0 5 := fun t => c15000 h t _x40 _x34 _x3 _x27 _x29 _x7
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : ¬ p true 5 6 := fun t => c15012 h t _x40 _x34 _x3 _x27 _x29 _x7
  have h5 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h4)
  have h6 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h7 : ¬ p false 0 4 := fun t => c15013 h t h6 h5 h3 h1 h0 _x3 _x27 _x29 _x7
  have h8 : p true 0 4 := Classical.byContradiction (fun t => c4 h h7 t)
  have h9 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h10 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h11 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h12 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h13 : ¬ p false 0 2 := fun t => c15015 h t _x22 h8 _x38 h4 h2 _x40 _x34 _x3 _x27 h9 h10 _x29 h12
  have h14 : p true 0 2 := Classical.byContradiction (fun t => c2 h h13 t)
  have h15 : ¬ p true 3 6 := fun t => c195 h _x27 h14 h12 h9 h10 t
  have h16 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h15)
  have h17 : ¬ p true 2 6 := fun t => c15016 h t h15 _x22 h8 h4 h2 _x40 _x27 h9 h10 _x29 h12
  have h18 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h17)
  have h19 : ¬ p false 4 6 := fun t => c15017 h t h18 h16 h6 h5 h3 h1 h0 _x3 _x7
  have h20 : p true 4 6 := Classical.byContradiction (fun t => c20 h h19 t)
  have h21 : ¬ p true 2 3 := fun t => c143 h _x27 _x22 h12 t h10 h20
  have h22 : ¬ p true 2 5 := fun t => c387 h _x27 _x22 h12 t _x40 h20
  have h23 : ¬ p true 1 5 := fun t => c435 h _x27 h14 h12 t _x40 h20
  have h24 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h22)
  have h25 : p true 0 3 := Classical.byContradiction (fun t => c1705 h t _x29 h21 h15 h2 h23 h22 h4)
  have h26 : ¬ p false 1 6 := fun t => c352 h h3 _x3 h11 t h18 h24
  have h27 : ¬ p true 1 6 := fun t => c10828 h t h4 h8 h25 h23 h10 h17 h12 _x22 h20 _x34 h2
  exact c11 h h26 h27
theorem c15019 (_x11 : p false 1 6) (_x16 : ¬ p false 3 4) (_x19 : ¬ p false 4 5) (_x15 : ¬ p false 2 6) (_x2 : p false 0 2) (_x4 : ¬ p false 0 4) (_x21 : p false 5 6) (_x5 : p false 0 5) (_x9 : ¬ p false 1 4) (_x3 : p false 0 3) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 2 3 := fun t => c324 h _x5 _x2 t _x8 _x11 _x21
  have h1 : ¬ p false 2 5 := fun t => c336 h _x3 _x2 t _x21 _x11 _x8
  exact c1466 h _x7 h0 h1 _x15 _x4 _x9 _x16 _x19
theorem c15020 (_x2 : p false 0 2) (_x1 : p false 0 1) (_x17 : p false 3 5) (_x21 : p false 5 6) (_x5 : p false 0 5) (_x9 : ¬ p false 1 4) (_x40 : p true 4 5) (_x13 : p false 2 4) (_x3 : p false 0 3) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 0 4 := fun t => c15013 h t _x17 _x21 _x5 _x9 _x13 _x3 _x27 _x29 _x7
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c4 h h0 t)
  have h2 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : ¬ p false 2 6 := fun t => c280 h _x2 _x1 h3 _x17 _x21 t
  have h6 : ¬ p false 4 5 := fun t => c44 h _x2 _x1 h3 _x17 t _x13
  have h7 : p true 2 6 := Classical.byContradiction (fun t => c15 h h5 t)
  have h8 : ¬ p true 1 5 := fun t => c483 h _x27 h1 _x40 t h4 h7
  have h9 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h8)
  have h10 : ¬ p false 3 4 := fun t => c94 h _x5 _x2 _x13 t h3 h9
  have h11 : ¬ p false 1 6 := fun t => c15019 h t h10 h6 h5 _x2 h0 _x21 _x5 _x9 _x3 h3 _x7
  have h12 : p true 1 6 := Classical.byContradiction (fun t => c11 h h11 t)
  have h13 : ¬ p true 2 3 := fun t => c261 h _x27 h1 h2 t h4 h12
  have h14 : ¬ p true 2 5 := fun t => c485 h _x27 h1 _x40 t h4 h12
  have h15 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h13)
  have h16 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h14)
  have h17 : ¬ p false 0 6 := fun t => c274 h t _x1 h3 h15 h16 _x21
  have h18 : ¬ p false 3 6 := fun t => c296 h _x2 _x1 h9 _x21 t h15
  exact c1826 h h0 _x9 h10 h6 h17 h11 h5 h18
theorem c15021 (_x12 : p false 2 3) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) (_x2 : ¬ p false 0 2) (_x1 : p false 0 1) (_x4 : ¬ p false 0 4) (_x21 : p false 5 6) (_x5 : p false 0 5) (_x9 : ¬ p false 1 4) (_x13 : p false 2 4) (_x3 : p false 0 3) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 4 6 := fun t => c672 h _x5 _x3 _x12 _x13 t _x21
  have h1 : ¬ p false 4 5 := fun t => c34 h _x5 _x1 _x8 _x12 _x13 t
  exact c1474 h _x2 _x7 _x14 _x15 _x4 _x9 h1 h0
theorem c15022 (_x20 : p false 4 6) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) (_x18 : p false 3 6) (_x2 : ¬ p false 0 2) (_x1 : p false 0 1) (_x4 : ¬ p false 0 4) (_x21 : p false 5 6) (_x5 : p false 0 5) (_x9 : ¬ p false 1 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 3 4 := fun t => c504 h _x5 _x1 _x8 t _x20 _x21
  have h1 : ¬ p false 4 5 := fun t => c510 h _x5 _x1 _x8 _x18 _x20 t
  exact c1476 h _x2 _x7 _x14 _x15 _x4 _x9 h0 h1
theorem c15023 (_x14 : ¬ p false 2 5) (_x11 : p false 1 6) (_x15 : ¬ p false 2 6) (_x18 : p false 3 6) (_x2 : ¬ p false 0 2) (_x1 : p false 0 1) (_x4 : ¬ p false 0 4) (_x21 : p false 5 6) (_x5 : p false 0 5) (_x9 : ¬ p false 1 4) (_x13 : p false 2 4) (_x3 : p false 0 3) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 2 3 := fun t => c15021 h t _x14 _x15 _x2 _x1 _x4 _x21 _x5 _x9 _x13 _x3 _x8 _x7
  have h1 : ¬ p false 4 6 := fun t => c15022 h t _x14 _x15 _x18 _x2 _x1 _x4 _x21 _x5 _x9 _x8 _x7
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c1480 h _x2 _x7 h0 _x15 _x4 _x9 t h1)
  exact c14466 h _x11 _x2 _x1 h1 _x14 _x4 _x5 _x3 _x21 _x15 h2 _x7
theorem c15024 (_x11 : p false 1 6) (_x15 : ¬ p false 2 6) (_x7 : ¬ p false 1 2) (_x18 : p false 3 6) (_x2 : ¬ p false 0 2) (_x1 : p false 0 1) (_x4 : ¬ p false 0 4) (_x21 : p false 5 6) (_x5 : p false 0 5) (_x9 : ¬ p false 1 4) (_x13 : p false 2 4) (_x3 : p false 0 3) (_x8 : p false 1 3) : False := by
  have h0 : p false 2 5 := Classical.byContradiction (fun t => c15023 h t _x11 _x15 _x18 _x2 _x1 _x4 _x21 _x5 _x9 _x13 _x3 _x8 _x7)
  have h1 : ¬ p false 4 6 := fun t => c702 h _x5 _x3 _x18 t _x13 h0
  have h2 : ¬ p false 3 4 := fun t => c38 h _x5 _x1 _x8 t _x13 h0
  have h3 : ¬ p false 2 3 := fun t => c302 h _x5 _x1 _x11 _x18 t h0
  exact c1480 h _x2 _x7 h3 _x15 _x4 _x9 h2 h1
theorem c15025 (_x15 : ¬ p false 2 6) (_x2 : ¬ p false 0 2) (_x1 : p false 0 1) (_x4 : ¬ p false 0 4) (_x42 : ¬ p true 5 6) (_x26 : ¬ p true 0 5) (_x9 : ¬ p false 1 4) (_x40 : p true 4 5) (_x13 : p false 2 4) (_x3 : p false 0 3) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h4 : ¬ p true 3 6 := fun t => c195 h _x27 h3 h1 h0 h2 t
  have h5 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h4)
  have h6 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h7 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h9 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h10 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h11 : ¬ p true 0 3 := fun t => c243 h _x27 t h2 h0 h1 h10
  have h12 : ¬ p true 1 5 := fun t => c483 h _x27 h6 _x40 t h1 h10
  have h13 : ¬ p false 1 6 := fun t => c15024 h t _x15 _x7 h5 _x2 _x1 _x4 h7 h8 _x9 _x13 _x3 h9
  have h14 : p true 1 6 := Classical.byContradiction (fun t => c11 h h13 t)
  have h15 : ¬ p true 2 3 := fun t => c261 h _x27 h6 h2 t h1 h14
  have h16 : ¬ p true 2 5 := fun t => c485 h _x27 h6 _x40 t h1 h14
  exact c1705 h h11 _x29 h15 h4 _x26 h12 h16 _x42
theorem c15026 (_x38 : ¬ p true 3 5) (_x40 : p true 4 5) (_x34 : ¬ p true 2 4) (_x3 : p false 0 3) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p true 5 6 := fun t => c15012 h t _x40 _x34 _x3 _x27 _x29 _x7
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h0)
  have h2 : ¬ p true 0 5 := fun t => c15000 h t _x40 _x34 _x3 _x27 _x29 _x7
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : ¬ p false 1 4 := fun t => c14988 h t _x40 _x34 _x3 _x27 _x29 _x7
  have h5 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h7 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h9 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h10 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h11 : ¬ p false 0 4 := fun t => c15013 h t h10 h1 h3 h4 h5 _x3 _x27 _x29 _x7
  have h12 : ¬ p true 0 1 := fun t => c15018 h t _x38 _x40 _x34 _x3 _x27 _x29 _x7
  have h13 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h12)
  have h14 : ¬ p false 0 2 := fun t => c15020 h t h13 h10 h1 h3 h4 _x40 h5 _x3 _x27 _x29 _x7
  have h15 : p true 0 2 := Classical.byContradiction (fun t => c2 h h14 t)
  have h16 : ¬ p true 3 6 := fun t => c195 h _x27 h15 h9 h6 h7 t
  have h17 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h16)
  have h18 : p false 2 6 := Classical.byContradiction (fun t => c15025 h t h14 h13 h11 h0 h2 h4 _x40 h5 _x3 _x27 _x29 _x7)
  have h19 : ¬ p false 3 4 := fun t => c684 h h3 _x3 t h5 h18 h1
  have h20 : ¬ p false 4 5 := fun t => c698 h h3 _x3 h17 h18 h5 t
  have h21 : ¬ p false 2 3 := fun t => c276 h h3 h13 h8 t h18 h1
  have h22 : ¬ p false 2 5 := fun t => c282 h h3 h13 h8 h17 h18 t
  exact c1486 h h14 _x7 h21 h22 h11 h4 h19 h20
theorem c15027 (_x25 : p true 0 4) (_x22 : p true 0 1) (_x38 : p true 3 5) (_x42 : ¬ p true 5 6) (_x26 : ¬ p true 0 5) (_x40 : p true 4 5) (_x3 : p false 0 3) (_x27 : p true 0 6) (_x30 : p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 3 6 := fun t => c519 h _x27 _x22 _x30 _x40 _x38 t
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : ¬ p true 2 5 := fun t => c31 h _x25 _x22 _x28 t _x38 _x37
  have h4 : ¬ p true 2 3 := fun t => c25 h _x25 _x22 _x28 t _x38 _x40
  have h5 : ¬ p true 2 6 := fun t => c15016 h t h0 _x22 _x25 _x42 _x26 _x40 _x27 _x30 _x37 _x29 _x28
  have h6 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h3)
  have h7 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h5)
  have h8 : ¬ p false 1 6 := fun t => c352 h h1 _x3 h2 t h7 h6
  have h9 : p true 1 6 := Classical.byContradiction (fun t => c11 h h8 t)
  have h10 : ¬ p true 0 3 := fun t => c575 h _x27 t _x38 _x40 _x30 h9
  have h11 : ¬ p true 1 5 := fun t => c599 h _x27 _x25 _x37 _x38 t h9
  exact c1705 h h10 _x29 h4 h0 _x26 h11 h3 _x42
theorem c15028 (_x22 : p true 0 1) (_x38 : p true 3 5) (_x42 : ¬ p true 5 6) (_x26 : ¬ p true 0 5) (_x40 : p true 4 5) (_x13 : p false 2 4) (_x3 : p false 0 3) (_x27 : p true 0 6) (_x30 : p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h2 : ¬ p true 3 6 := fun t => c519 h _x27 _x22 _x30 _x40 _x38 t
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h2)
  have h4 : ¬ p true 0 4 := fun t => c15027 h t _x22 _x38 _x42 _x26 _x40 _x3 _x27 _x30 _x37 _x29 _x28
  have h5 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h4)
  have h6 : ¬ p false 2 3 := fun t => c708 h h1 h5 _x13 t h3 h0
  have h7 : ¬ p false 2 5 := fun t => c704 h h5 _x3 h3 h0 t _x13
  have h8 : p true 2 3 := Classical.byContradiction (fun t => c12 h h6 t)
  have h9 : p true 2 5 := Classical.byContradiction (fun t => c14 h h7 t)
  have h10 : ¬ p true 2 6 := fun t => c171 h _x27 _x22 _x30 _x37 h8 t
  have h11 : ¬ p true 0 3 := fun t => c13346 h _x22 _x40 _x38 _x28 t h9 h10 _x27 h8
  have h12 : ¬ p true 4 6 := fun t => c143 h _x27 _x22 _x28 h8 _x37 t
  have h13 : ¬ p true 0 2 := fun t => c57 h t _x22 _x30 _x40 _x38 h8
  exact c1137 h h13 h11 h4 _x26 h10 h2 h12 _x42
theorem c15029 (_x17 : p false 3 5) (_x38 : p true 3 5) (_x42 : ¬ p true 5 6) (_x26 : ¬ p true 0 5) (_x9 : ¬ p false 1 4) (_x40 : p true 4 5) (_x13 : p false 2 4) (_x3 : p false 0 3) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h3 : ¬ p true 0 1 := fun t => c15028 h t _x38 _x42 _x26 _x40 _x13 _x3 _x27 h2 h1 _x29 h0
  have h4 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h3)
  have h5 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h8 : ¬ p false 0 4 := fun t => c15013 h t _x17 h5 h6 _x9 _x13 _x3 _x27 _x29 _x7
  have h9 : ¬ p false 0 2 := fun t => c15020 h t h4 _x17 h5 h6 _x9 _x40 _x13 _x3 _x27 _x29 _x7
  have h10 : p true 0 4 := Classical.byContradiction (fun t => c4 h h8 t)
  have h11 : p true 0 2 := Classical.byContradiction (fun t => c2 h h9 t)
  have h12 : p false 2 6 := Classical.byContradiction (fun t => c15025 h t h9 h4 h8 _x42 _x26 _x9 _x40 _x13 _x3 _x27 _x29 _x7)
  have h13 : ¬ p true 3 6 := fun t => c195 h _x27 h11 h0 h2 h1 t
  have h14 : ¬ p true 1 5 := fun t => c79 h h10 h11 h0 t _x38 h1
  have h15 : ¬ p false 3 4 := fun t => c684 h h6 _x3 t _x13 h12 h5
  have h16 : ¬ p false 2 3 := fun t => c276 h h6 h4 h7 t h12 h5
  have h17 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h13)
  have h18 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h14)
  have h19 : ¬ p false 4 5 := fun t => c698 h h6 _x3 h17 h12 _x13 t
  have h20 : ¬ p false 4 6 := fun t => c15017 h t h12 h17 _x17 h5 h6 _x9 _x13 _x3 _x7
  have h21 : ¬ p false 2 5 := fun t => c282 h h6 h4 h7 h17 h12 t
  exact c6864 h h16 h21 h20 _x7 h19 h15 h8 h6 h17 h7 h18
theorem c15030 (_x4 : p false 0 4) (_x39 : ¬ p true 3 6) (_x24 : ¬ p true 0 3) (_x36 : p true 2 6) (_x22 : ¬ p true 0 1) (_x38 : p true 3 5) (_x42 : ¬ p true 5 6) (_x26 : ¬ p true 0 5) (_x40 : p true 4 5) (_x13 : p false 2 4) (_x3 : p false 0 3) (_x27 : p true 0 6) (_x30 : p true 1 4) : False := by
  have h0 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h2 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h4 : ¬ p false 2 3 := fun t => c708 h h3 _x4 _x13 t h0 h2
  have h5 : ¬ p false 0 2 := fun t => c4881 h _x4 _x3 h1 t
  have h6 : p true 2 3 := Classical.byContradiction (fun t => c12 h h4 t)
  have h7 : p true 0 2 := Classical.byContradiction (fun t => c2 h h5 t)
  have h8 : ¬ p true 1 6 := fun t => c845 h t _x30 _x40 _x38 h6 _x36
  have h9 : ¬ p true 0 4 := fun t => c725 h _x27 t _x40 _x38 h6 _x36
  have h10 : ¬ p true 4 6 := fun t => c627 h _x27 h7 h6 _x38 _x40 t
  exact c1143 h _x22 _x24 h9 _x26 h8 _x39 h10 _x42
theorem c15031 (_x36 : p true 2 6) (_x38 : p true 3 5) (_x42 : ¬ p true 5 6) (_x26 : ¬ p true 0 5) (_x40 : p true 4 5) (_x13 : p false 2 4) (_x3 : p false 0 3) (_x27 : p true 0 6) (_x30 : p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 0 1 := fun t => c15028 h t _x38 _x42 _x26 _x40 _x13 _x3 _x27 _x30 _x37 _x29 _x28
  have h1 : ¬ p true 0 3 := fun t => c243 h _x27 t _x37 _x30 _x28 _x36
  have h2 : ¬ p true 3 6 := fun t => c781 h _x30 _x28 _x36 t _x38 _x40
  have h3 : ¬ p false 0 4 := fun t => c15030 h t h2 h1 _x36 h0 _x38 _x42 _x26 _x40 _x13 _x3 _x27 _x30
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c4 h h3 t)
  have h5 : ¬ p true 1 5 := fun t => c483 h _x27 h4 _x40 t _x28 _x36
  have h6 : ¬ p true 2 3 := fun t => c725 h _x27 h4 _x40 _x38 t _x36
  have h7 : ¬ p true 2 5 := fun t => c719 h _x27 h4 _x37 _x38 t _x36
  exact c1705 h h1 _x29 h6 h2 _x26 h5 h7 _x42
theorem c15032 (_x4 : p false 0 4) (_x12 : ¬ p false 2 3) (_x16 : ¬ p false 3 4) (_x15 : p false 2 6) (_x17 : ¬ p false 3 5) (_x1 : p false 0 1) (_x21 : p false 5 6) (_x9 : ¬ p false 1 4) (_x13 : p false 2 4) (_x3 : p false 0 3) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 3 6 := fun t => c162 h _x4 _x1 _x8 t _x15 _x13
  have h1 : ¬ p false 1 5 := fun t => c414 h _x4 _x1 t _x21 _x15 _x13
  have h2 : ¬ p false 1 6 := fun t => c232 h _x4 _x3 _x8 t _x15 _x13
  exact c1212 h _x7 _x9 h1 h2 _x12 _x16 _x17 h0
theorem c15033 (_x40 : p true 4 5) (_x34 : ¬ p true 2 4) (_x3 : p false 0 3) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h2 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : ¬ p false 1 4 := fun t => c14988 h t _x40 _x34 _x3 _x27 _x29 _x7
  have h6 : ¬ p true 0 5 := fun t => c15000 h t _x40 _x34 _x3 _x27 _x29 _x7
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h6)
  have h8 : ¬ p true 5 6 := fun t => c15012 h t _x40 _x34 _x3 _x27 _x29 _x7
  have h9 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h8)
  have h10 : p true 3 5 := Classical.byContradiction (fun t => c15026 h t _x40 _x34 _x3 _x27 _x29 _x7)
  have h11 : ¬ p true 0 1 := fun t => c15028 h t h10 h8 h6 _x40 h0 _x3 _x27 h1 h2 _x29 h4
  have h12 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h11)
  have h13 : ¬ p false 3 5 := fun t => c15029 h t h10 h8 h6 h5 _x40 h0 _x3 _x27 _x29 _x7
  have h14 : ¬ p true 2 6 := fun t => c15031 h t h10 h8 h6 _x40 h0 _x3 _x27 h1 h2 _x29 h4
  have h15 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h14)
  have h16 : ¬ p false 3 4 := fun t => c684 h h7 _x3 t h0 h15 h9
  have h17 : ¬ p false 2 3 := fun t => c276 h h7 h12 h3 t h15 h9
  have h18 : p true 2 3 := Classical.byContradiction (fun t => c12 h h17 t)
  have h19 : ¬ p false 0 4 := fun t => c15032 h t h17 h16 h15 h13 h12 h9 h5 h0 _x3 h3 _x7
  have h20 : p true 0 4 := Classical.byContradiction (fun t => c4 h h19 t)
  have h21 : ¬ p true 1 6 := fun t => c261 h _x27 h20 h2 h18 h4 t
  have h22 : ¬ p true 3 6 := fun t => c251 h _x27 h20 h1 h4 h18 t
  have h23 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h21)
  have h24 : ¬ p false 4 5 := fun t => c7895 h h23 h15 h12 t h2 h9 h4 h0 h1 h10
  have h25 : ¬ p false 2 5 := fun t => c352 h h7 _x3 h3 h23 h15 t
  have h26 : p true 2 5 := Classical.byContradiction (fun t => c14 h h25 t)
  have h27 : p false 0 2 := Classical.byContradiction (fun t => c1486 h t _x7 h17 h25 h19 h5 h16 h24)
  have h28 : ¬ p true 0 3 := fun t => c129 h h20 t h10 h26 h4 h1
  have h29 : ¬ p false 1 5 := fun t => c344 h _x3 h27 h15 h9 t h3
  have h30 : p true 0 2 := Classical.byContradiction (fun t => c1155 h h11 t h28 h6 h21 h14 h22 h8)
  have h31 : p true 1 5 := Classical.byContradiction (fun t => c10 h h29 t)
  exact c79 h h20 h30 h4 h31 h10 h2
theorem c15034 (_x15 : ¬ p false 2 6) (_x21 : ¬ p false 5 6) (_x22 : p true 0 1) (_x38 : ¬ p true 3 5) (_x26 : p true 0 5) (_x42 : p true 5 6) (_x34 : ¬ p true 2 4) (_x3 : p false 0 3) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h2 : ¬ p true 3 6 := fun t => c517 h _x26 _x22 h1 h0 t _x42
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h2)
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h5 : ¬ p true 4 5 := fun t => c15033 h t _x34 _x3 _x27 _x29 _x7
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h5)
  have h7 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h9 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h10 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h11 : ¬ p true 0 3 := fun t => c243 h _x27 t h0 h1 h9 h10
  have h12 : ¬ p true 0 4 := fun t => c469 h _x26 t h1 h9 h10 _x42
  have h13 : ¬ p true 2 3 := fun t => c171 h _x27 _x22 h1 h0 t h10
  have h14 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h12)
  have h15 : p true 4 6 := Classical.byContradiction (fun t => c1658 h h11 _x29 h13 _x38 h12 _x34 h5 t)
  have h16 : ¬ p true 0 2 := fun t => c13558 h _x34 h12 _x38 h2 h13 h5 _x42 _x26 t _x29 h9
  have h17 : ¬ p true 2 5 := fun t => c495 h _x27 _x26 t h9 h1 h15
  have h18 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h16)
  have h19 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h17)
  have h20 : ¬ p false 0 1 := fun t => c4881 h h14 _x3 t h18
  have h21 : ¬ p false 0 6 := fun t => c638 h t h18 h7 h6 h4 h3
  have h22 : ¬ p false 4 6 := fun t => c652 h _x3 h18 h19 h6 t h3
  have h23 : ¬ p false 1 5 := fun t => c96 h _x3 h18 h7 h6 t h8
  have h24 : ¬ p false 1 4 := fun t => c102 h h14 h18 h19 h4 h8 t
  exact c1374 h h20 _x7 h24 h23 h21 _x15 h22 _x21
theorem c15035 (_x4 : p false 0 4) (_x31 : p true 1 5) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x39 : ¬ p true 3 6) (_x38 : ¬ p true 3 5) (_x26 : p true 0 5) (_x42 : p true 5 6) (_x40 : ¬ p true 4 5) (_x3 : p false 0 3) (_x27 : p true 0 6) (_x30 : p true 1 4) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) : False := by
  have h0 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h3 : ¬ p false 0 2 := fun t => c660 h _x4 t _x15 h0 h1 h2
  have h4 : ¬ p false 2 5 := fun t => c700 h _x4 _x3 h0 _x15 t h2
  have h5 : p true 0 2 := Classical.byContradiction (fun t => c2 h h3 t)
  have h6 : p true 2 5 := Classical.byContradiction (fun t => c14 h h4 t)
  have h7 : ¬ p true 0 4 := fun t => c457 h t h5 h6 _x42 _x32 _x30
  have h8 : p true 2 3 := Classical.byContradiction (fun t => c13539 h _x30 h6 h7 _x38 t _x39 _x42 _x26 _x40 h5 _x31 _x32 _x27 _x29)
  exact c207 h _x27 h5 h8 _x37 _x30 _x32
theorem c15036 (_x15 : p false 2 6) (_x22 : p true 0 1) (_x38 : ¬ p true 3 5) (_x26 : p true 0 5) (_x42 : p true 5 6) (_x34 : ¬ p true 2 4) (_x3 : p false 0 3) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h2 : ¬ p true 3 6 := fun t => c517 h _x26 _x22 h1 h0 t _x42
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h2)
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h5 : ¬ p true 4 5 := fun t => c15033 h t _x34 _x3 _x27 _x29 _x7
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h5)
  have h7 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h9 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h10 : ¬ p false 0 5 := fun t => c698 h t _x3 h3 _x15 h7 h6
  have h11 : ¬ p false 1 6 := fun t => c814 h t h8 h4 h6 h7 _x15
  have h12 : ¬ p false 1 5 := fun t => c818 h t h8 h3 _x15 h7 h6
  have h13 : p true 1 6 := Classical.byContradiction (fun t => c11 h h11 t)
  have h14 : p true 1 5 := Classical.byContradiction (fun t => c10 h h12 t)
  have h15 : ¬ p true 0 3 := fun t => c565 h _x26 t h0 h1 h13 _x42
  have h16 : ¬ p false 0 4 := fun t => c15035 h t h14 h13 _x15 h2 _x38 _x26 _x42 h5 _x3 _x27 h1 h0 _x29
  have h17 : p true 0 4 := Classical.byContradiction (fun t => c4 h h16 t)
  have h18 : ¬ p true 2 6 := fun t => c469 h _x26 h17 h1 h9 t _x42
  have h19 : ¬ p true 2 5 := fun t => c467 h _x27 h17 h1 h9 t _x42
  have h20 : ¬ p true 2 3 := fun t => c261 h _x27 h17 h0 t h9 h13
  have h21 : ¬ p true 4 6 := fun t => c14793 h h14 _x38 t h18 h17 h19 _x22 _x34 _x42 h15 h0 _x29 h9
  have h22 : p false 0 2 := Classical.byContradiction (fun t => c13541 h h17 _x38 h20 h15 _x42 h10 h5 _x3 h6 t h12 _x15 _x27 _x29 _x7)
  have h23 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h21)
  exact c664 h _x3 h22 _x15 h23 h6 h4
theorem c15037 (_x22 : p true 0 1) (_x38 : ¬ p true 3 5) (_x26 : p true 0 5) (_x42 : p true 5 6) (_x34 : ¬ p true 2 4) (_x3 : p false 0 3) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p true 4 5 := fun t => c15033 h t _x34 _x3 _x27 _x29 _x7
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h0)
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h4 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h6 : ¬ p true 3 6 := fun t => c517 h _x26 _x22 h3 h4 t _x42
  have h7 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h6)
  have h8 : ¬ p false 2 6 := fun t => c15036 h t _x22 _x38 _x26 _x42 _x34 _x3 _x27 _x29 _x7
  have h9 : p true 2 6 := Classical.byContradiction (fun t => c15 h h8 t)
  have h10 : p false 5 6 := Classical.byContradiction (fun t => c15034 h h8 t _x22 _x38 _x26 _x42 _x34 _x3 _x27 _x29 _x7)
  have h11 : ¬ p true 0 4 := fun t => c469 h _x26 t h3 h5 h9 _x42
  have h12 : ¬ p true 2 3 := fun t => c171 h _x27 _x22 h3 h4 t h9
  have h13 : ¬ p false 0 2 := fun t => c640 h _x3 t h2 h1 h10 h7
  have h14 : ¬ p true 0 2 := fun t => c13558 h _x34 h11 _x38 h6 h12 h0 _x42 _x26 t _x29 h5
  exact c2 h h13 h14
theorem c15038 (_x38 : ¬ p true 3 5) (_x26 : p true 0 5) (_x42 : p true 5 6) (_x34 : ¬ p true 2 4) (_x3 : p false 0 3) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p true 4 5 := fun t => c15033 h t _x34 _x3 _x27 _x29 _x7
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h0)
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h4 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h7 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h8 : ¬ p true 0 1 := fun t => c15037 h t _x38 _x26 _x42 _x34 _x3 _x27 _x29 _x7
  have h9 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h8)
  have h10 : ¬ p false 0 2 := fun t => c44 h t h9 h5 h7 h1 h2
  have h11 : p true 0 2 := Classical.byContradiction (fun t => c2 h h10 t)
  have h12 : ¬ p true 3 6 := fun t => c195 h _x27 h11 h6 h3 h4 t
  have h13 : ¬ p true 4 6 := fun t => c433 h _x26 h11 h6 h3 t _x42
  have h14 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h12)
  have h15 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h13)
  have h16 : ¬ p false 0 5 := fun t => c510 h t h9 h5 h14 h15 h1
  have h17 : ¬ p false 1 5 := fun t => c532 h _x3 h9 t h1 h15 h14
  have h18 : ¬ p false 1 6 := fun t => c544 h _x3 h9 t h15 h1 h7
  have h19 : ¬ p false 0 6 := fun t => c506 h t h9 h5 h7 h1 h15
  have h20 : p true 1 5 := Classical.byContradiction (fun t => c10 h h17 t)
  have h21 : p true 1 6 := Classical.byContradiction (fun t => c11 h h18 t)
  have h22 : ¬ p false 2 6 := fun t => c13633 h h14 h19 h18 h2 h10 h17 h16 _x3 h9 t h5 _x7
  exact c13920 h h13 h9 _x3 _x42 h21 _x26 h20 h22 _x27 _x29 h6
theorem c15039 (_x26 : p true 0 5) (_x42 : p true 5 6) (_x34 : ¬ p true 2 4) (_x3 : p false 0 3) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p true 4 5 := fun t => c15033 h t _x34 _x3 _x27 _x29 _x7
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h0)
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h4 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c15038 h t _x26 _x42 _x34 _x3 _x27 _x29 _x7)
  have h8 : ¬ p true 0 2 := fun t => c75 h _x26 t h6 h3 h4 h7
  have h9 : ¬ p true 2 6 := fun t => c787 h h3 h6 t _x42 h7 h4
  have h10 : ¬ p true 0 1 := fun t => c515 h _x27 t h3 h4 h7 _x42
  have h11 : ¬ p true 1 6 := fun t => c617 h _x27 _x26 h7 h4 h3 t
  have h12 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h8)
  have h13 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h9)
  have h14 : ¬ p false 0 4 := fun t => c14989 h t h8 _x42 h9 _x26 _x34 _x3 _x27 _x29 _x7
  have h15 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h10)
  have h16 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h11)
  have h17 : ¬ p false 1 5 := fun t => c96 h _x3 h12 h2 h1 t h5
  have h18 : p true 0 4 := Classical.byContradiction (fun t => c4 h h14 t)
  have h19 : ¬ p false 3 5 := fun t => c44 h h12 h15 h5 t h1 h2
  have h20 : ¬ p false 5 6 := fun t => c7895 h h16 h13 h15 h1 h4 t h6 h2 h3 h7
  have h21 : ¬ p false 0 5 := fun t => c418 h t h15 h16 h13 h2 h1
  have h22 : ¬ p false 3 4 := fun t => c180 h _x3 h15 h16 h13 h2 t
  have h23 : ¬ p false 4 6 := fun t => c216 h _x3 h12 h2 t h16 h5
  have h24 : ¬ p true 2 5 := fun t => c467 h _x27 h18 h3 h6 t _x42
  have h25 : ¬ p true 2 3 := fun t => c131 h _x26 h18 h3 h6 t h7
  have h26 : p false 1 4 := Classical.byContradiction (fun t => c1774 h h14 t h22 h23 h21 h17 h19 h20)
  have h27 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h24)
  have h28 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h25)
  exact c54 h _x3 h15 h26 h1 h27 h28
theorem c15040 (_x2 : p false 0 2) (_x21 : ¬ p false 5 6) (_x12 : p false 2 3) (_x15 : ¬ p false 2 6) (_x17 : p false 3 5) (_x5 : p false 0 5) (_x19 : p false 4 5) (_x13 : p false 2 4) (_x3 : p false 0 3) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 0 1 := fun t => c34 h _x5 t _x8 _x12 _x13 _x19
  have h1 : ¬ p false 1 5 := fun t => c96 h _x3 _x2 _x13 _x19 t _x8
  have h2 : ¬ p false 1 4 := fun t => c90 h _x5 _x2 _x13 t _x8 _x17
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c14046 h _x2 _x17 _x13 t _x19 h0 _x21 _x12 _x5 h1 _x15 _x8 _x7)
  have h4 : ¬ p false 3 6 := fun t => c642 h _x5 _x2 _x13 h3 t _x17
  have h5 : ¬ p false 0 6 := fun t => c626 h t _x2 _x12 _x17 _x19 h3
  exact c1375 h h0 _x7 h2 h1 h5 _x15 h4 _x21
theorem c15041 (_x4 : p false 0 4) (_x18 : p false 3 6) (_x23 : p true 0 2) (_x21 : ¬ p false 5 6) (_x33 : ¬ p true 2 3) (_x24 : ¬ p true 0 3) (_x15 : ¬ p false 2 6) (_x22 : p true 0 1) (_x38 : ¬ p true 3 5) (_x5 : p false 0 5) (_x42 : p true 5 6) (_x40 : ¬ p true 4 5) (_x34 : ¬ p true 2 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h2 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h3 : ¬ p false 0 6 := fun t => c738 h t _x5 h1 h0 h2 _x18
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h5 : ¬ p false 0 1 := fun t => c34 h _x5 t h4 h2 h0 h1
  have h6 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h8 : ¬ p false 1 5 := fun t => c136 h _x5 _x4 h0 h2 h4 t
  have h9 : p true 1 5 := Classical.byContradiction (fun t => c10 h h8 t)
  have h10 : ¬ p true 0 4 := fun t => c465 h t _x23 h6 _x42 h9 h7
  have h11 : p true 4 6 := Classical.byContradiction (fun t => c1658 h _x24 _x29 _x33 _x38 h10 _x34 _x40 t)
  have h12 : ¬ p true 2 5 := fun t => c12152 h _x42 _x38 _x23 _x24 h10 _x40 _x33 t h9 _x22 h11 _x29
  have h13 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h12)
  have h14 : ¬ p false 1 4 := fun t => c132 h _x5 _x4 t h4 h2 h13
  have h15 : ¬ p false 4 6 := fun t => c728 h _x5 _x4 t _x18 h2 h13
  exact c1374 h h5 _x7 h14 h8 h3 _x15 h15 _x21
theorem c15042 (_x21 : ¬ p false 5 6) (_x15 : ¬ p false 2 6) (_x22 : p true 0 1) (_x38 : ¬ p true 3 5) (_x42 : p true 5 6) (_x34 : ¬ p true 2 4) (_x3 : p false 0 3) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h3 : ¬ p true 2 3 := fun t => c171 h _x27 _x22 h0 h1 t h2
  have h4 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h3)
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h6 : ¬ p true 0 3 := fun t => c243 h _x27 t h1 h0 h5 h2
  have h7 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h8 : ¬ p true 0 5 := fun t => c15039 h t _x42 _x34 _x3 _x27 _x29 _x7
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h8)
  have h10 : ¬ p true 4 5 := fun t => c15033 h t _x34 _x3 _x27 _x29 _x7
  have h11 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h10)
  have h12 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h13 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h14 : ¬ p false 0 2 := fun t => c15040 h t _x21 h4 _x15 h7 h9 h11 h12 _x3 h13 _x7
  have h15 : p true 0 2 := Classical.byContradiction (fun t => c2 h h14 t)
  have h16 : ¬ p true 3 6 := fun t => c195 h _x27 h15 h5 h0 h1 t
  have h17 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h16)
  have h18 : ¬ p false 0 4 := fun t => c15041 h t h17 h15 _x21 h3 h6 _x15 _x22 _x38 h9 _x42 h10 _x34 _x29 _x7
  have h19 : p true 0 4 := Classical.byContradiction (fun t => c4 h h18 t)
  have h20 : ¬ p true 2 5 := fun t => c467 h _x27 h19 h0 h5 t _x42
  have h21 : ¬ p true 1 5 := fun t => c465 h h19 h15 h2 _x42 t h0
  exact c1706 h h6 _x29 h3 h16 h8 h21 h20 h10
theorem c15043 (_x2 : p false 0 2) (_x6 : ¬ p false 0 6) (_x20 : ¬ p false 4 6) (_x21 : p false 5 6) (_x1 : ¬ p false 0 1) (_x15 : ¬ p false 2 6) (_x17 : p false 3 5) (_x5 : p false 0 5) (_x19 : p false 4 5) (_x13 : p false 2 4) (_x3 : p false 0 3) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 1 5 := fun t => c96 h _x3 _x2 _x13 _x19 t _x8
  have h1 : ¬ p false 1 4 := fun t => c90 h _x5 _x2 _x13 t _x8 _x17
  have h2 : ¬ p false 3 6 := fun t => c640 h _x3 _x2 _x13 _x19 _x21 t
  exact c1376 h _x1 _x7 h1 h0 _x6 _x15 h2 _x20
theorem c15044 (_x15 : ¬ p false 2 6) (_x22 : p true 0 1) (_x38 : ¬ p true 3 5) (_x42 : p true 5 6) (_x34 : ¬ p true 2 4) (_x3 : p false 0 3) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h1 : ¬ p true 0 5 := fun t => c15039 h t _x42 _x34 _x3 _x27 _x29 _x7
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h3 : ¬ p true 4 5 := fun t => c15033 h t _x34 _x3 _x27 _x29 _x7
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h3)
  have h5 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h7 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h9 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h10 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h11 : ¬ p true 0 3 := fun t => c243 h _x27 t h7 h6 h9 h10
  have h12 : ¬ p true 2 3 := fun t => c171 h _x27 _x22 h6 h7 t h10
  have h13 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h12)
  have h14 : ¬ p false 0 1 := fun t => c34 h h2 t h8 h13 h5 h4
  have h15 : p false 5 6 := Classical.byContradiction (fun t => c15042 h t _x15 _x22 _x38 _x42 _x34 _x3 _x27 _x29 _x7)
  have h16 : ¬ p false 4 6 := fun t => c672 h h2 _x3 h13 h5 t h15
  have h17 : ¬ p false 0 6 := fun t => c670 h t _x3 h13 h5 h4 h15
  have h18 : p true 4 6 := Classical.byContradiction (fun t => c20 h h16 t)
  have h19 : ¬ p false 0 2 := fun t => c15043 h t h17 h16 h15 h14 _x15 h0 h2 h4 h5 _x3 h8 _x7
  have h20 : p true 0 2 := Classical.byContradiction (fun t => c2 h h19 t)
  have h21 : ¬ p true 3 6 := fun t => c195 h _x27 h20 h9 h6 h7 t
  have h22 : ¬ p true 2 5 := fun t => c405 h h20 _x22 h6 h18 _x42 t
  have h23 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h21)
  have h24 : p true 1 5 := Classical.byContradiction (fun t => c1706 h h11 _x29 h12 h21 h1 t h22 h3)
  have h25 : ¬ p false 0 4 := fun t => c708 h h2 t h5 h13 h23 h15
  have h26 : ¬ p true 0 4 := fun t => c465 h t h20 h10 _x42 h24 h6
  exact c4 h h25 h26
end A5.SevenCert
