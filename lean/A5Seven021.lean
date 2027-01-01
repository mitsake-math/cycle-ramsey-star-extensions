import A5Seven020
namespace A5.SevenCert
variable {p : Coloring} (h : Bad p)
include h
theorem c4739 (_x11 : p false 1 6) (_x10 : p false 1 5) (_x7 : p false 1 2) (_x8 : p false 1 3) (_x20 : ¬ p false 4 6) (_x19 : ¬ p false 4 5) (_x29 : p true 1 3) (_x16 : p false 3 4) (_x5 : ¬ p false 0 5) (_x4 : p false 0 4) (_x2 : p false 0 2) : False := by
  have h0 : ¬ p false 3 5 := fun t => c78 h _x4 _x2 _x7 _x10 t _x16
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h h0 t)
  have h2 : ¬ p false 2 5 := fun t => c98 h _x4 _x2 t _x10 _x8 _x16
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h h2 t)
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h5 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h6 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h7 : ¬ p false 2 6 := fun t => c218 h _x4 _x2 t _x11 _x8 _x16
  have h8 : ¬ p false 3 6 := fun t => c198 h _x4 _x2 _x7 _x11 t _x16
  have h9 : p true 2 6 := Classical.byContradiction (fun t => c15 h h7 t)
  have h10 : p true 3 6 := Classical.byContradiction (fun t => c18 h h8 t)
  have h11 : p false 0 6 := Classical.byContradiction (fun t => c1868 h _x5 h2 h0 _x19 t h7 h8 _x20)
  have h12 : ¬ p true 1 2 := fun t => c785 h _x29 t h9 h4 h5 h1
  have h13 : ¬ p true 1 4 := fun t => c813 h t _x29 h1 h3 h9 h4
  have h14 : ¬ p false 2 4 := fun t => c214 h h11 _x2 t _x16 _x8 _x11
  have h15 : ¬ p false 5 6 := fun t => c594 h h11 _x4 _x16 _x8 _x10 t
  have h16 : ¬ p false 2 3 := fun t => c260 h h11 _x4 _x16 t _x7 _x11
  have h17 : p true 2 4 := Classical.byContradiction (fun t => c13 h h14 t)
  have h18 : p true 5 6 := Classical.byContradiction (fun t => c21 h h15 t)
  have h19 : p true 2 3 := Classical.byContradiction (fun t => c12 h h16 t)
  have h20 : ¬ p true 0 3 := fun t => c703 h h6 t h10 h4 h17 h3
  have h21 : ¬ p true 0 2 := fun t => c643 h h6 t h17 h4 h10 h1
  have h22 : ¬ p true 1 6 := fun t => c811 h t _x29 h1 h3 h17 h4
  have h23 : ¬ p true 1 5 := fun t => c819 h t _x29 h10 h9 h17 h5
  have h24 : ¬ p true 0 6 := fun t => c735 h t h6 h1 h19 h17 h4
  exact c3026 h h21 h24 h13 h12 h22 h23 h20 h18 h17 h10 h19
theorem c4740 (_x11 : ¬ p false 1 6) (_x10 : p false 1 5) (_x7 : p false 1 2) (_x1 : p false 0 1) (_x32 : p true 1 6) (_x14 : ¬ p false 2 5) (_x19 : ¬ p false 4 5) (_x8 : p false 1 3) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) : False := by
  have h0 : ¬ p true 3 6 := fun t => c4662 h _x7 _x11 t _x10 _x32 _x14 _x19 _x8 _x4 _x3 _x2 _x1
  have h1 : ¬ p false 3 6 := fun t => c4668 h _x7 t _x10 _x32 _x14 _x19 _x8 _x4 _x3 _x2 _x1
  exact c18 h h1 h0
theorem c4741 (_x10 : p false 1 5) (_x7 : p false 1 2) (_x8 : p false 1 3) (_x20 : ¬ p false 4 6) (_x19 : ¬ p false 4 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c4738 h t _x4 _x3 _x2 _x1)
  have h1 : ¬ p true 3 4 := fun t => c4639 h t _x4 _x3 _x2 _x1
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h1)
  have h3 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h4 : ¬ p false 2 5 := fun t => c98 h _x4 _x2 t _x10 _x8 h2
  have h5 : ¬ p false 1 6 := fun t => c4739 h t _x10 _x7 _x8 _x20 _x19 h0 h2 h3 _x4 _x2
  have h6 : p true 1 6 := Classical.byContradiction (fun t => c11 h h5 t)
  exact c4740 h h5 _x10 _x7 _x1 h6 h4 _x19 _x8 _x4 _x3 _x2
theorem c4742 (_x11 : p false 1 6) (_x10 : ¬ p false 1 5) (_x7 : p false 1 2) (_x8 : p false 1 3) (_x20 : ¬ p false 4 6) (_x19 : ¬ p false 4 5) (_x29 : p true 1 3) (_x16 : p false 3 4) (_x5 : ¬ p false 0 5) (_x4 : p false 0 4) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h3 : ¬ p false 2 6 := fun t => c218 h _x4 _x2 t _x11 _x8 _x16
  have h4 : ¬ p false 3 6 := fun t => c198 h _x4 _x2 _x7 _x11 t _x16
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c15 h h3 t)
  have h6 : p true 3 6 := Classical.byContradiction (fun t => c18 h h4 t)
  have h7 : ¬ p true 2 3 := fun t => c799 h h0 _x29 t h5 h1 h2
  have h8 : ¬ p true 2 4 := fun t => c819 h h0 _x29 h6 h5 t h2
  have h9 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h7)
  have h10 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h8)
  have h11 : p false 3 5 := Classical.byContradiction (fun t => c4695 h _x11 h9 _x20 h3 t _x7 _x10 _x19 _x16 _x5 _x4 _x2)
  have h12 : ¬ p false 0 6 := fun t => c260 h t _x4 _x16 h9 _x7 _x11
  have h13 : ¬ p false 2 5 := fun t => c42 h _x4 _x1 _x8 h11 t h10
  exact c1878 h _x5 _x10 h13 _x19 h12 h3 h4 _x20
theorem c4743 (_x39 : p true 3 6) (_x7 : p false 1 2) (_x1 : p false 0 1) (_x10 : ¬ p false 1 5) (_x32 : p true 1 6) (_x19 : ¬ p false 4 5) (_x8 : p false 1 3) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) : False := by
  have h0 : p false 2 5 := Classical.byContradiction (fun t => c4680 h _x39 _x7 _x10 _x32 t _x19 _x8 _x4 _x3 _x2 _x1)
  exact c4698 h _x7 _x32 _x39 h0 _x19 _x8 _x4 _x3 _x2 _x1
theorem c4744 (_x14 : ¬ p false 2 5) (_x7 : p false 1 2) (_x8 : p false 1 3) (_x20 : ¬ p false 4 6) (_x19 : ¬ p false 4 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c4738 h t _x4 _x3 _x2 _x1)
  have h1 : ¬ p false 1 5 := fun t => c4741 h t _x7 _x8 _x20 _x19 _x4 _x3 _x2 _x1
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c10 h h1 t)
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h5 : ¬ p true 3 4 := fun t => c4639 h t _x4 _x3 _x2 _x1
  have h6 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h5)
  have h7 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h8 : ¬ p false 1 6 := fun t => c4742 h t h1 _x7 _x8 _x20 _x19 h0 h6 h7 _x4 _x2 _x1
  have h9 : p true 1 6 := Classical.byContradiction (fun t => c11 h h8 t)
  have h10 : ¬ p true 3 6 := fun t => c4743 h t _x7 _x1 h1 h9 _x19 _x8 _x4 _x3 _x2
  have h11 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h10)
  have h12 : ¬ p false 2 6 := fun t => c150 h _x4 _x1 _x7 t h11 h6
  have h13 : p true 2 6 := Classical.byContradiction (fun t => c15 h h12 t)
  have h14 : ¬ p true 2 3 := fun t => c799 h h2 h0 t h13 h4 h3
  have h15 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h14)
  have h16 : p true 0 5 := Classical.byContradiction (fun t => c5 h h7 t)
  have h17 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h18 : ¬ p false 2 4 := fun t => c2356 h h1 h7 h6 _x14 _x3 h8 h12 _x4 t _x8 _x7 h15 _x1
  have h19 : ¬ p false 1 4 := fun t => c4677 h t _x20 h8 _x7 h1 _x14 _x19 h6 h7 _x4 _x3 _x2
  have h20 : p true 2 4 := Classical.byContradiction (fun t => c13 h h18 t)
  have h21 : p true 1 4 := Classical.byContradiction (fun t => c9 h h19 t)
  have h22 : ¬ p true 3 5 := fun t => c811 h h9 h0 t h17 h20 h4
  have h23 : ¬ p true 0 4 := fun t => c481 h h16 t h20 h13 h9 h2
  have h24 : ¬ p true 0 2 := fun t => c449 h h16 t h20 h4 h9 h2
  exact c3073 h h23 h24 h5 h14 h10 h2 h22 h9 h13 h3 h20 h4 h17 h21
theorem c4745 (_x7 : p false 1 2) (_x8 : p false 1 3) (_x20 : ¬ p false 4 6) (_x19 : ¬ p false 4 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h1 : p true 1 3 := Classical.byContradiction (fun t => c4738 h t _x4 _x3 _x2 _x1)
  have h2 : ¬ p true 3 4 := fun t => c4639 h t _x4 _x3 _x2 _x1
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h2)
  have h4 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h5 : ¬ p false 1 5 := fun t => c4741 h t _x7 _x8 _x20 _x19 _x4 _x3 _x2 _x1
  have h6 : ¬ p false 1 6 := fun t => c4742 h t h5 _x7 _x8 _x20 _x19 h1 h3 h4 _x4 _x2 _x1
  have h7 : p true 1 6 := Classical.byContradiction (fun t => c11 h h6 t)
  have h8 : ¬ p true 3 6 := fun t => c4743 h t _x7 _x1 h5 h7 _x19 _x8 _x4 _x3 _x2
  have h9 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h8)
  have h10 : ¬ p false 2 6 := fun t => c150 h _x4 _x1 _x7 t h9 h3
  have h11 : p true 2 6 := Classical.byContradiction (fun t => c15 h h10 t)
  have h12 : p false 2 5 := Classical.byContradiction (fun t => c4744 h t _x7 _x8 _x20 _x19 _x4 _x3 _x2 _x1)
  have h13 : ¬ p false 3 5 := fun t => c30 h _x4 _x1 _x7 h12 t h3
  have h14 : p true 3 5 := Classical.byContradiction (fun t => c17 h h13 t)
  have h15 : ¬ p false 2 4 := fun t => c2337 h h10 h6 _x2 _x7 _x19 h13 _x4 h5 h4 t _x3 _x8
  have h16 : ¬ p true 2 4 := fun t => c815 h h7 h1 h14 h0 t h11
  exact c13 h h15 h16
theorem c4746 (_x11 : p false 1 6) (_x10 : p false 1 5) (_x7 : ¬ p false 1 2) (_x8 : p false 1 3) (_x41 : p true 4 6) (_x19 : ¬ p false 4 5) (_x29 : p true 1 3) (_x37 : ¬ p true 3 4) (_x5 : ¬ p false 0 5) (_x4 : p false 0 4) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : ¬ p false 2 5 := fun t => c98 h _x4 _x2 t _x10 _x8 h0
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c14 h h3 t)
  have h5 : ¬ p true 3 6 := fun t => c773 h _x29 h2 h4 h1 _x41 t
  have h6 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h5)
  have h7 : ¬ p false 5 6 := fun t => c534 h _x4 _x1 _x10 t h6 h0
  have h8 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h9 : ¬ p false 2 6 := fun t => c218 h _x4 _x2 t _x11 _x8 h0
  have h10 : ¬ p false 2 4 := fun t => c184 h _x2 _x1 _x11 h6 h0 t
  have h11 : ¬ p true 1 6 := fun t => c4669 h _x11 _x7 h6 _x10 t h4 _x19 _x8 h0 _x5 _x4 _x2 _x1
  have h12 : p true 2 6 := Classical.byContradiction (fun t => c15 h h9 t)
  have h13 : ¬ p true 2 3 := fun t => c4648 h t _x41 h7 h5 h10 _x10 _x7 h9 h11 _x19 _x37 _x5 _x4 _x2
  have h14 : ¬ p true 3 5 := fun t => c785 h _x29 h2 h12 _x41 h1 t
  have h15 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h13)
  have h16 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h14)
  have h17 : ¬ p false 1 4 := fun t => c88 h _x4 _x2 h15 h16 _x10 t
  have h18 : ¬ p false 0 6 := fun t => c598 h t _x4 h0 h16 _x10 _x11
  have h19 : p true 1 4 := Classical.byContradiction (fun t => c9 h h17 t)
  have h20 : p true 0 6 := Classical.byContradiction (fun t => c6 h h18 t)
  exact c495 h h20 h8 h4 h2 h19 _x41
theorem c4747 (_x34 : p true 2 4) (_x32 : p true 1 6) (_x42 : p true 5 6) (_x35 : p true 2 5) (_x28 : p true 1 2) (_x41 : p true 4 6) (_x40 : p true 4 5) (_x29 : p true 1 3) (_x37 : ¬ p true 3 4) (_x26 : p true 0 5) : False := by
  have h0 : ¬ p true 2 3 := fun t => c795 h _x32 _x29 t _x35 _x40 _x41
  have h1 : ¬ p true 0 4 := fun t => c487 h _x26 t _x41 _x32 _x28 _x35
  have h2 : ¬ p true 0 2 := fun t => c439 h _x26 t _x28 _x32 _x41 _x40
  have h3 : ¬ p true 3 6 := fun t => c773 h _x29 _x28 _x35 _x40 _x41 t
  have h4 : ¬ p true 3 5 := fun t => c811 h _x32 _x29 t _x35 _x34 _x41
  have h5 : ¬ p true 0 1 := fun t => c385 h _x26 t _x28 _x34 _x41 _x42
  have h6 : ¬ p true 0 6 := fun t => c501 h t _x26 _x40 _x34 _x28 _x32
  exact c1002 h h5 h2 h1 h6 h0 _x37 h4 h3
theorem c4748 (_x10 : p false 1 5) (_x8 : p false 1 3) (_x20 : ¬ p false 4 6) (_x19 : ¬ p false 4 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 1 2 := fun t => c4745 h t _x8 _x20 _x19 _x4 _x3 _x2 _x1
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h h0 t)
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h4 : p true 1 3 := Classical.byContradiction (fun t => c4738 h t _x4 _x3 _x2 _x1)
  have h5 : ¬ p true 3 4 := fun t => c4639 h t _x4 _x3 _x2 _x1
  have h6 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h5)
  have h7 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h8 : p true 0 5 := Classical.byContradiction (fun t => c5 h h7 t)
  have h9 : ¬ p false 2 5 := fun t => c98 h _x4 _x2 t _x10 _x8 h6
  have h10 : p true 2 5 := Classical.byContradiction (fun t => c14 h h9 t)
  have h11 : ¬ p true 3 6 := fun t => c773 h h4 h1 h10 h3 h2 t
  have h12 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h11)
  have h13 : ¬ p false 5 6 := fun t => c534 h _x4 _x1 _x10 t h12 h6
  have h14 : p true 5 6 := Classical.byContradiction (fun t => c21 h h13 t)
  have h15 : ¬ p false 1 6 := fun t => c4746 h t _x10 h0 _x8 h2 _x19 h4 h5 h7 _x4 _x2 _x1
  have h16 : p true 1 6 := Classical.byContradiction (fun t => c11 h h15 t)
  have h17 : ¬ p true 2 4 := fun t => c4747 h t h16 h14 h10 h1 h2 h3 h4 h5 h8
  have h18 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h17)
  have h19 : ¬ p false 2 6 := fun t => c162 h _x4 _x1 _x8 h12 t h18
  have h20 : ¬ p false 3 5 := fun t => c4557 h _x10 _x20 h19 h0 _x19 h9 t h18 _x4 _x3 _x2 _x1
  have h21 : p true 2 6 := Classical.byContradiction (fun t => c15 h h19 t)
  have h22 : p true 3 5 := Classical.byContradiction (fun t => c17 h h20 t)
  exact c785 h h4 h1 h21 h2 h3 h22
theorem c4749 (_x39 : p true 3 6) (_x36 : p true 2 6) (_x31 : p true 1 5) (_x28 : p true 1 2) (_x8 : p false 1 3) (_x41 : p true 4 6) (_x40 : p true 4 5) (_x29 : p true 1 3) (_x4 : p false 0 4) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p true 3 5 := fun t => c785 h _x29 _x28 _x36 _x41 _x40 t
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h0)
  have h2 : ¬ p true 2 5 := fun t => c773 h _x29 _x28 t _x40 _x41 _x39
  have h3 : ¬ p true 2 4 := fun t => c819 h _x31 _x29 _x39 _x36 t _x40
  have h4 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h2)
  have h5 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h3)
  exact c42 h _x4 _x1 _x8 h1 h4 h5
theorem c4750 (_x11 : p false 1 6) (_x31 : p true 1 5) (_x28 : p true 1 2) (_x8 : p false 1 3) (_x41 : p true 4 6) (_x40 : p true 4 5) (_x29 : p true 1 3) (_x37 : ¬ p true 3 4) (_x26 : p true 0 5) (_x4 : p false 0 4) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h1 : ¬ p false 2 6 := fun t => c218 h _x4 _x2 t _x11 _x8 h0
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h h1 t)
  have h3 : ¬ p true 2 3 := fun t => c799 h _x31 _x29 t h2 _x41 _x40
  have h4 : ¬ p true 3 5 := fun t => c785 h _x29 _x28 h2 _x41 _x40 t
  have h5 : ¬ p true 0 1 := fun t => c391 h _x26 t _x28 h2 _x41 _x40
  have h6 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h3)
  have h7 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h4)
  have h8 : ¬ p false 5 6 := fun t => c546 h _x4 _x1 _x11 t h7 h0
  have h9 : p true 5 6 := Classical.byContradiction (fun t => c21 h h8 t)
  have h10 : ¬ p true 3 6 := fun t => c4749 h t h2 _x31 _x28 _x8 _x41 _x40 _x29 _x4 _x1
  have h11 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h10)
  have h12 : ¬ p false 1 4 := fun t => c208 h _x4 _x2 h6 h11 _x11 t
  have h13 : ¬ p false 2 5 := fun t => c304 h _x2 _x1 _x11 h11 h7 t
  have h14 : p true 1 4 := Classical.byContradiction (fun t => c9 h h12 t)
  have h15 : p true 2 5 := Classical.byContradiction (fun t => c14 h h13 t)
  have h16 : ¬ p true 0 2 := fun t => c433 h _x26 t _x28 h14 _x41 h9
  exact c3351 h h16 h5 h3 h10 _x31 h14 _x37 _x41 h4 h2 h15 _x28
theorem c4751 (_x34 : p true 2 4) (_x39 : p true 3 6) (_x31 : p true 1 5) (_x7 : ¬ p false 1 2) (_x41 : p true 4 6) (_x40 : p true 4 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c4738 h t _x4 _x3 _x2 _x1)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : ¬ p true 2 5 := fun t => c773 h h0 h1 t _x40 _x41 _x39
  have h3 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h4 : p true 0 5 := Classical.byContradiction (fun t => c5 h h3 t)
  have h5 : ¬ p true 5 6 := fun t => c761 h h0 h1 _x34 _x40 t _x39
  have h6 : ¬ p true 0 6 := fun t => c491 h t h4 _x31 h1 _x34 _x41
  have h7 : ¬ p false 0 6 := fun t => c3860 h h5 h2 _x7 t _x4 _x3 _x2 _x1
  exact c6 h h7 h6
theorem c4752 (_x39 : p true 3 6) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) (_x8 : p false 1 3) (_x20 : ¬ p false 4 6) (_x40 : p true 4 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c5 h h0 t)
  have h2 : ¬ p true 3 4 := fun t => c4639 h t _x4 _x3 _x2 _x1
  have h3 : p true 1 3 := Classical.byContradiction (fun t => c4738 h t _x4 _x3 _x2 _x1)
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h6 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h7 : ¬ p false 1 6 := fun t => c4750 h t h6 h5 _x8 h4 _x40 h3 h2 h1 _x4 _x2 _x1
  have h8 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h2)
  have h9 : ¬ p true 2 5 := fun t => c773 h h3 h5 t _x40 h4 _x39
  have h10 : ¬ p true 2 3 := fun t => c751 h h6 h5 t _x39 h4 _x40
  have h11 : ¬ p true 2 6 := fun t => c4749 h _x39 t h6 h5 _x8 h4 _x40 h3 _x4 _x1
  have h12 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h9)
  have h13 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h10)
  have h14 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h11)
  have h15 : ¬ p true 2 4 := fun t => c4751 h t _x39 h6 _x7 h4 _x40 _x4 _x3 _x2 _x1
  have h16 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h15)
  have h17 : p false 0 6 := Classical.byContradiction (fun t => c2408 h _x8 h0 t h7 _x10 _x1 _x20 h12 h14 h16 h13 _x4)
  exact c158 h h17 _x1 _x8 h8 h16 h14
theorem c4753 (_x35 : p true 2 5) (_x27 : ¬ p true 0 6) (_x34 : p true 2 4) (_x39 : ¬ p true 3 6) (_x32 : p true 1 6) (_x28 : p true 1 2) (_x41 : p true 4 6) (_x40 : p true 4 5) (_x29 : p true 1 3) (_x37 : ¬ p true 3 4) (_x26 : p true 0 5) : False := by
  have h0 : ¬ p true 0 2 := fun t => c439 h _x26 t _x28 _x32 _x41 _x40
  have h1 : ¬ p true 0 4 := fun t => c487 h _x26 t _x41 _x32 _x28 _x35
  have h2 : ¬ p true 2 3 := fun t => c795 h _x32 _x29 t _x35 _x40 _x41
  have h3 : ¬ p true 3 5 := fun t => c811 h _x32 _x29 t _x35 _x34 _x41
  have h4 : ¬ p true 0 1 := fun t => c423 h _x26 t _x32 _x41 _x34 _x35
  exact c1002 h h4 h0 h1 _x27 h2 _x37 h3 _x39
theorem c4754 (_x34 : p true 2 4) (_x39 : ¬ p true 3 6) (_x32 : p true 1 6) (_x31 : p true 1 5) (_x7 : ¬ p false 1 2) (_x41 : p true 4 6) (_x40 : p true 4 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c5 h h0 t)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : ¬ p true 0 2 := fun t => c439 h h1 t h2 _x32 _x41 _x40
  have h4 : p true 1 3 := Classical.byContradiction (fun t => c4738 h t _x4 _x3 _x2 _x1)
  have h5 : ¬ p true 3 4 := fun t => c4639 h t _x4 _x3 _x2 _x1
  have h6 : ¬ p true 0 6 := fun t => c491 h t h1 _x31 h2 _x34 _x41
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h6)
  have h8 : ¬ p true 2 5 := fun t => c4753 h t h6 _x34 _x39 _x32 h2 _x41 _x40 h4 h5 h1
  have h9 : p true 5 6 := Classical.byContradiction (fun t => c3860 h t h8 _x7 h7 _x4 _x3 _x2 _x1)
  have h10 : ¬ p true 2 3 := fun t => c791 h _x32 h4 t _x34 _x40 h9
  have h11 : ¬ p true 0 1 := fun t => c385 h h1 t h2 _x34 _x41 h9
  have h12 : ¬ p true 0 4 := fun t => c477 h h1 t _x34 h2 _x32 h9
  have h13 : ¬ p true 3 5 := fun t => c765 h h4 h2 _x34 _x41 h9 t
  exact c1002 h h11 h3 h12 h6 h10 h5 h13 _x39
theorem c4755 (_x8 : p false 1 3) (_x20 : ¬ p false 4 6) (_x19 : ¬ p false 4 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h2 : p true 1 3 := Classical.byContradiction (fun t => c4738 h t _x4 _x3 _x2 _x1)
  have h3 : ¬ p true 3 4 := fun t => c4639 h t _x4 _x3 _x2 _x1
  have h4 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h5 : p true 0 5 := Classical.byContradiction (fun t => c5 h h4 t)
  have h6 : ¬ p false 1 2 := fun t => c4745 h t _x8 _x20 _x19 _x4 _x3 _x2 _x1
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c7 h h6 t)
  have h8 : ¬ p false 1 5 := fun t => c4748 h t _x8 _x20 _x19 _x4 _x3 _x2 _x1
  have h9 : p true 1 5 := Classical.byContradiction (fun t => c10 h h8 t)
  have h10 : ¬ p false 1 6 := fun t => c4750 h t h9 h7 _x8 h0 h1 h2 h3 h5 _x4 _x2 _x1
  have h11 : p true 1 6 := Classical.byContradiction (fun t => c11 h h10 t)
  have h12 : ¬ p true 0 2 := fun t => c439 h h5 t h7 h11 h0 h1
  have h13 : ¬ p true 3 6 := fun t => c4752 h t h8 h6 _x8 _x20 h1 _x4 _x3 _x2 _x1
  have h14 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h13)
  have h15 : ¬ p true 2 4 := fun t => c4754 h t h13 h11 h9 h6 h0 h1 _x4 _x3 _x2 _x1
  have h16 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h15)
  have h17 : ¬ p false 2 6 := fun t => c162 h _x4 _x1 _x8 h14 t h16
  have h18 : p true 2 6 := Classical.byContradiction (fun t => c15 h h17 t)
  have h19 : ¬ p true 2 3 := fun t => c799 h h9 h2 t h18 h0 h1
  have h20 : ¬ p true 3 5 := fun t => c785 h h2 h7 h18 h0 h1 t
  have h21 : ¬ p true 0 1 := fun t => c391 h h5 t h7 h18 h0 h1
  have h22 : ¬ p true 0 4 := fun t => c489 h h5 t h0 h18 h7 h9
  have h23 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h20)
  have h24 : p true 0 6 := Classical.byContradiction (fun t => c1002 h h21 h12 h22 t h19 h3 h20 h13)
  have h25 : ¬ p false 2 5 := fun t => c42 h _x4 _x1 _x8 h23 t h16
  have h26 : ¬ p true 1 4 := fun t => c499 h h24 h5 h1 t h7 h18
  have h27 : p false 0 6 := Classical.byContradiction (fun t => c1880 h h4 h8 h25 _x19 t h10 h17 _x20)
  have h28 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h26)
  exact c210 h h27 _x2 h16 h28 _x8 h14
theorem c4756 (_x15 : ¬ p false 2 6) (_x14 : ¬ p false 2 5) (_x34 : p true 2 4) (_x18 : ¬ p false 3 6) (_x11 : p false 1 6) (_x39 : p true 3 6) (_x17 : ¬ p false 3 5) (_x7 : p false 1 2) (_x20 : ¬ p false 4 6) (_x19 : ¬ p false 4 5) (_x29 : p true 1 3) (_x16 : p false 3 4) (_x5 : ¬ p false 0 5) (_x4 : p false 0 4) : False := by
  have h0 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : ¬ p true 0 3 := fun t => c703 h h1 t _x39 h0 _x34 h2
  have h4 : ¬ p true 1 5 := fun t => c823 h t _x29 _x39 h0 _x34 h2
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h6 : ¬ p true 1 6 := fun t => c811 h t _x29 h5 h2 _x34 h0
  have h7 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h8 : ¬ p true 1 2 := fun t => c773 h _x29 t h2 h7 h0 _x39
  have h9 : ¬ p true 0 2 := fun t => c643 h h1 t _x34 h0 _x39 h5
  have h10 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h11 : p false 0 6 := Classical.byContradiction (fun t => c1868 h _x5 _x14 _x17 _x19 t _x15 _x18 _x20)
  have h12 : ¬ p true 0 4 := fun t => c713 h h1 t _x34 h10 _x39 h5
  have h13 : ¬ p true 1 4 := fun t => c813 h t _x29 h5 h2 h10 h0
  have h14 : ¬ p false 2 3 := fun t => c260 h h11 _x4 _x16 t _x7 _x11
  have h15 : p true 0 6 := Classical.byContradiction (fun t => c903 h h9 h3 h12 t h8 h13 h4 h6)
  have h16 : p true 2 3 := Classical.byContradiction (fun t => c12 h h14 t)
  exact c739 h h15 h1 h7 _x34 h16 _x39
theorem c4757 (_x15 : p false 2 6) (_x13 : ¬ p false 2 4) (_x18 : ¬ p false 3 6) (_x11 : p false 1 6) (_x17 : ¬ p false 3 5) (_x20 : ¬ p false 4 6) (_x19 : ¬ p false 4 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 1 3 := fun t => c4755 h t _x20 _x19 _x4 _x3 _x2 _x1
  have h1 : ¬ p true 3 4 := fun t => c4639 h t _x4 _x3 _x2 _x1
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h1)
  have h3 : ¬ p false 2 3 := fun t => c178 h _x4 _x1 _x11 _x15 t h2
  have h4 : ¬ p false 1 4 := fun t => c220 h _x3 _x2 _x15 _x11 t h2
  exact c1612 h h0 h3 _x17 _x18 h4 _x13 _x19 _x20
theorem c4758 (_x13 : ¬ p false 2 4) (_x11 : p false 1 6) (_x39 : p true 3 6) (_x10 : p false 1 5) (_x7 : p false 1 2) (_x20 : ¬ p false 4 6) (_x19 : ¬ p false 4 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p true 3 4 := fun t => c4639 h t _x4 _x3 _x2 _x1
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h0)
  have h2 : ¬ p false 3 6 := fun t => c198 h _x4 _x2 _x7 _x11 t h1
  have h3 : ¬ p false 3 5 := fun t => c78 h _x4 _x2 _x7 _x10 t h1
  have h4 : ¬ p false 1 3 := fun t => c4755 h t _x20 _x19 _x4 _x3 _x2 _x1
  have h5 : p true 1 3 := Classical.byContradiction (fun t => c4738 h t _x4 _x3 _x2 _x1)
  have h6 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h7 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h8 : ¬ p false 2 6 := fun t => c4757 h t _x13 h2 _x11 h3 _x20 _x19 _x4 _x3 _x2 _x1
  have h9 : p false 2 5 := Classical.byContradiction (fun t => c4756 h h8 t h7 h2 _x11 _x39 h3 _x7 _x20 _x19 h5 h1 h6 _x4)
  have h10 : ¬ p false 1 4 := fun t => c100 h _x3 _x2 h9 _x10 t h1
  have h11 : ¬ p false 2 3 := fun t => c58 h _x4 _x1 _x10 h9 t h1
  exact c1612 h h4 h11 h3 h2 h10 _x13 _x19 _x20
theorem c4759 (_x11 : p false 1 6) (_x39 : p true 3 6) (_x10 : p false 1 5) (_x7 : p false 1 2) (_x20 : ¬ p false 4 6) (_x19 : ¬ p false 4 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p true 3 4 := fun t => c4639 h t _x4 _x3 _x2 _x1
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h0)
  have h2 : ¬ p false 3 5 := fun t => c78 h _x4 _x2 _x7 _x10 t h1
  have h3 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h4 : ¬ p false 3 6 := fun t => c198 h _x4 _x2 _x7 _x11 t h1
  have h5 : p false 2 4 := Classical.byContradiction (fun t => c4758 h t _x11 _x39 _x10 _x7 _x20 _x19 _x4 _x3 _x2 _x1)
  have h6 : ¬ p false 0 6 := fun t => c244 h t _x3 h1 h5 _x7 _x11
  have h7 : ¬ p false 2 5 := fun t => c60 h _x3 _x1 _x10 t h5 h1
  have h8 : ¬ p false 2 6 := fun t => c180 h _x3 _x1 _x11 t h5 h1
  exact c1868 h h3 h7 h2 _x19 h6 h8 h4 _x20
theorem c4760 (_x13 : ¬ p false 2 4) (_x32 : p true 1 6) (_x10 : p false 1 5) (_x7 : p false 1 2) (_x20 : ¬ p false 4 6) (_x19 : ¬ p false 4 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p true 3 4 := fun t => c4639 h t _x4 _x3 _x2 _x1
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h0)
  have h2 : ¬ p false 3 5 := fun t => c78 h _x4 _x2 _x7 _x10 t h1
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h h2 t)
  have h4 : ¬ p false 1 3 := fun t => c4755 h t _x20 _x19 _x4 _x3 _x2 _x1
  have h5 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h6 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h7 : p true 1 3 := Classical.byContradiction (fun t => c4738 h t _x4 _x3 _x2 _x1)
  have h8 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h9 : ¬ p true 2 6 := fun t => c815 h _x32 h7 h3 h6 h8 t
  have h10 : ¬ p true 2 5 := fun t => c811 h _x32 h7 h3 t h8 h5
  have h11 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h9)
  have h12 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h10)
  have h13 : ¬ p false 3 6 := fun t => c150 h _x4 _x1 _x7 h11 t h1
  have h14 : ¬ p false 1 4 := fun t => c100 h _x3 _x2 h12 _x10 t h1
  have h15 : ¬ p false 2 3 := fun t => c58 h _x4 _x1 _x10 h12 t h1
  exact c1612 h h4 h15 h2 h13 h14 _x13 _x19 _x20
theorem c4761 (_x39 : p true 3 6) (_x10 : p false 1 5) (_x7 : p false 1 2) (_x20 : ¬ p false 4 6) (_x19 : ¬ p false 4 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p true 3 4 := fun t => c4639 h t _x4 _x3 _x2 _x1
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h0)
  have h2 : ¬ p false 3 5 := fun t => c78 h _x4 _x2 _x7 _x10 t h1
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h h2 t)
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h5 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h6 : p true 1 3 := Classical.byContradiction (fun t => c4738 h t _x4 _x3 _x2 _x1)
  have h7 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h8 : p true 0 5 := Classical.byContradiction (fun t => c5 h h7 t)
  have h9 : ¬ p true 0 1 := fun t => c511 h h8 t h6 _x39 h4 h5
  have h10 : ¬ p false 1 6 := fun t => c4759 h t _x39 _x10 _x7 _x20 _x19 _x4 _x3 _x2 _x1
  have h11 : p true 1 6 := Classical.byContradiction (fun t => c11 h h10 t)
  have h12 : ¬ p true 0 3 := fun t => c559 h h8 t h6 h11 h4 h5
  have h13 : ¬ p true 0 4 := fun t => c607 h h8 t h4 h11 h6 h3
  have h14 : p false 2 4 := Classical.byContradiction (fun t => c4760 h t h11 _x10 _x7 _x20 _x19 _x4 _x3 _x2 _x1)
  have h15 : ¬ p false 2 5 := fun t => c60 h _x3 _x1 _x10 t h14 h1
  have h16 : p false 2 6 := Classical.byContradiction (fun t => c2378 h _x20 _x1 h2 h7 _x19 _x7 h10 h14 h15 t h1)
  have h17 : p true 2 5 := Classical.byContradiction (fun t => c14 h h15 t)
  have h18 : ¬ p false 3 6 := fun t => c150 h _x4 _x1 _x7 h16 t h1
  have h19 : ¬ p true 1 2 := fun t => c773 h h6 t h17 h5 h4 _x39
  have h20 : ¬ p true 2 4 := fun t => c811 h h11 h6 h3 h17 t h4
  have h21 : ¬ p true 2 3 := fun t => c795 h h11 h6 t h17 h5 h4
  have h22 : p false 0 6 := Classical.byContradiction (fun t => c1869 h h7 h15 h2 _x19 t h10 h18 _x20)
  have h23 : ¬ p false 1 4 := fun t => c242 h h22 _x3 h1 t _x7 h16
  have h24 : p true 1 4 := Classical.byContradiction (fun t => c9 h h23 t)
  have h25 : ¬ p true 0 6 := fun t => c615 h t h8 h3 h6 h24 h4
  have h26 : ¬ p true 2 6 := fun t => c821 h h24 h6 _x39 t h17 h5
  exact c955 h h9 h12 h13 h25 h19 h21 h20 h26
theorem c4762 (_x10 : p false 1 5) (_x7 : p false 1 2) (_x20 : ¬ p false 4 6) (_x19 : ¬ p false 4 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p true 3 4 := fun t => c4639 h t _x4 _x3 _x2 _x1
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h0)
  have h2 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h3 : ¬ p false 3 5 := fun t => c78 h _x4 _x2 _x7 _x10 t h1
  have h4 : ¬ p true 3 6 := fun t => c4761 h t _x10 _x7 _x20 _x19 _x4 _x3 _x2 _x1
  have h5 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h4)
  have h6 : ¬ p false 1 6 := fun t => c198 h _x4 _x2 _x7 t h5 h1
  have h7 : ¬ p false 2 6 := fun t => c150 h _x4 _x1 _x7 t h5 h1
  have h8 : p true 1 6 := Classical.byContradiction (fun t => c11 h h6 t)
  have h9 : p false 2 4 := Classical.byContradiction (fun t => c4760 h t h8 _x10 _x7 _x20 _x19 _x4 _x3 _x2 _x1)
  have h10 : ¬ p false 2 5 := fun t => c60 h _x3 _x1 _x10 t h9 h1
  exact c2378 h _x20 _x1 h3 h2 _x19 _x7 h6 h9 h10 h7 h1
theorem c4763 (_x13 : ¬ p false 2 4) (_x18 : ¬ p false 3 6) (_x11 : p false 1 6) (_x39 : p true 3 6) (_x31 : p true 1 5) (_x20 : ¬ p false 4 6) (_x19 : ¬ p false 4 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h2 : p true 1 3 := Classical.byContradiction (fun t => c4738 h t _x4 _x3 _x2 _x1)
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h4 : ¬ p true 2 6 := fun t => c819 h _x31 h2 _x39 t h3 h1
  have h5 : ¬ p true 2 5 := fun t => c823 h _x31 h2 _x39 h0 h3 t
  have h6 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h4)
  have h7 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h5)
  have h8 : ¬ p false 3 5 := fun t => c300 h _x3 _x1 _x11 h6 h7 t
  exact c4757 h h6 _x13 _x18 _x11 h8 _x20 _x19 _x4 _x3 _x2 _x1
theorem c4764 (_x11 : p false 1 6) (_x39 : p true 3 6) (_x7 : p false 1 2) (_x20 : ¬ p false 4 6) (_x19 : ¬ p false 4 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 1 5 := fun t => c4762 h t _x7 _x20 _x19 _x4 _x3 _x2 _x1
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h h0 t)
  have h2 : ¬ p true 3 4 := fun t => c4639 h t _x4 _x3 _x2 _x1
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h2)
  have h4 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h5 : ¬ p false 3 6 := fun t => c198 h _x4 _x2 _x7 _x11 t h3
  have h6 : p false 2 4 := Classical.byContradiction (fun t => c4763 h t h5 _x11 _x39 h1 _x20 _x19 _x4 _x3 _x2 _x1)
  have h7 : ¬ p false 0 6 := fun t => c244 h t _x3 h3 h6 _x7 _x11
  have h8 : ¬ p false 2 6 := fun t => c180 h _x3 _x1 _x11 t h6 h3
  have h9 : p false 3 5 := Classical.byContradiction (fun t => c1873 h h4 h0 t _x19 h7 h8 h5 _x20)
  have h10 : p false 2 5 := Classical.byContradiction (fun t => c1878 h h4 h0 t _x19 h7 h8 h5 _x20)
  exact c30 h _x4 _x1 _x7 h10 h9 h3
theorem c4765 (_x34 : p true 2 4) (_x11 : ¬ p false 1 6) (_x39 : p true 3 6) (_x10 : ¬ p false 1 5) (_x7 : p false 1 2) (_x20 : ¬ p false 4 6) (_x19 : ¬ p false 4 5) (_x29 : p true 1 3) (_x16 : p false 3 4) (_x5 : ¬ p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x1 : p false 0 1) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h2 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h3 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h4 : ¬ p true 0 3 := fun t => c559 h h2 t _x29 h3 h1 h0
  have h5 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h6 : ¬ p true 0 4 := fun t => c609 h h2 t h1 _x39 _x29 h5
  have h7 : ¬ p true 0 1 := fun t => c511 h h2 t _x29 _x39 h1 h0
  have h8 : ¬ p true 2 6 := fun t => c819 h h5 _x29 _x39 t _x34 h0
  have h9 : ¬ p true 2 5 := fun t => c823 h h5 _x29 _x39 h1 _x34 t
  have h10 : ¬ p true 2 3 := fun t => c859 h h3 h5 h0 _x34 t _x39
  have h11 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h8)
  have h12 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h9)
  have h13 : ¬ p false 3 6 := fun t => c150 h _x4 _x1 _x7 h11 t _x16
  have h14 : ¬ p false 3 5 := fun t => c30 h _x4 _x1 _x7 h12 t _x16
  have h15 : p false 0 6 := Classical.byContradiction (fun t => c1874 h _x5 _x10 h14 _x19 t _x11 h13 _x20)
  have h16 : p true 3 5 := Classical.byContradiction (fun t => c17 h h14 t)
  have h17 : ¬ p false 1 4 := fun t => c242 h h15 _x3 _x16 t _x7 h11
  have h18 : ¬ p true 1 2 := fun t => c763 h h5 t _x34 h1 _x39 h16
  have h19 : p true 1 4 := Classical.byContradiction (fun t => c9 h h17 t)
  have h20 : p true 0 6 := Classical.byContradiction (fun t => c954 h h7 h4 h6 t h18 h10 h9 h8)
  exact c615 h h20 h2 h16 _x29 h19 h1
theorem c4766 (_x14 : ¬ p false 2 5) (_x34 : ¬ p true 2 4) (_x11 : ¬ p false 1 6) (_x39 : p true 3 6) (_x10 : ¬ p false 1 5) (_x7 : p false 1 2) (_x20 : ¬ p false 4 6) (_x19 : ¬ p false 4 5) (_x29 : p true 1 3) (_x16 : p false 3 4) (_x5 : ¬ p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h2 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h3 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h4 : ¬ p true 0 3 := fun t => c559 h h2 t _x29 h3 h1 h0
  have h5 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h6 : ¬ p true 0 4 := fun t => c609 h h2 t h1 _x39 _x29 h5
  have h7 : ¬ p true 0 1 := fun t => c511 h h2 t _x29 _x39 h1 h0
  have h8 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h9 : ¬ p false 1 4 := fun t => c4677 h t _x20 _x11 _x7 _x10 _x14 _x19 _x16 _x5 _x4 _x3 _x2
  have h10 : ¬ p true 1 2 := fun t => c773 h _x29 t h8 h0 h1 _x39
  have h11 : ¬ p true 2 3 := fun t => c795 h h3 _x29 t h8 h0 h1
  have h12 : p true 1 4 := Classical.byContradiction (fun t => c9 h h9 t)
  have h13 : ¬ p true 0 6 := fun t => c619 h t h2 h0 h12 _x29 _x39
  have h14 : ¬ p true 2 6 := fun t => c821 h h12 _x29 _x39 t h8 h0
  exact c955 h h7 h4 h6 h13 h10 h11 _x34 h14
theorem c4767 (_x15 : ¬ p false 2 6) (_x17 : ¬ p false 3 5) (_x13 : p false 2 4) (_x11 : ¬ p false 1 6) (_x10 : ¬ p false 1 5) (_x7 : p false 1 2) (_x20 : ¬ p false 4 6) (_x19 : ¬ p false 4 5) (_x16 : p false 3 4) (_x5 : ¬ p false 0 5) (_x1 : p false 0 1) : False := by
  have h0 : p false 3 6 := Classical.byContradiction (fun t => c1872 h _x5 _x10 _x17 _x19 _x11 _x15 t _x20)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c1875 h _x5 _x10 _x17 _x19 t _x11 _x15 _x20)
  exact c146 h h1 _x1 _x7 _x13 _x16 h0
theorem c4768 (_x35 : p true 2 5) (_x30 : p true 1 4) (_x38 : p true 3 5) (_x34 : ¬ p true 2 4) (_x32 : p true 1 6) (_x39 : p true 3 6) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x40 : p true 4 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 1 2 := fun t => c773 h _x29 t _x35 _x40 _x41 _x39
  have h1 : ¬ p true 2 3 := fun t => c795 h _x32 _x29 t _x35 _x40 _x41
  have h2 : ¬ p true 2 6 := fun t => c813 h _x30 _x29 _x38 _x35 t _x41
  exact c3095 h h1 _x34 _x29 _x32 _x31 _x38 h2 _x30 h0 _x39 _x40 _x41
theorem c4769 (_x39 : p true 3 6) (_x7 : p false 1 2) (_x20 : ¬ p false 4 6) (_x19 : ¬ p false 4 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 1 5 := fun t => c4762 h t _x7 _x20 _x19 _x4 _x3 _x2 _x1
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h h0 t)
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h4 : p true 1 3 := Classical.byContradiction (fun t => c4738 h t _x4 _x3 _x2 _x1)
  have h5 : ¬ p true 3 4 := fun t => c4639 h t _x4 _x3 _x2 _x1
  have h6 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h5)
  have h7 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h8 : p true 0 5 := Classical.byContradiction (fun t => c5 h h7 t)
  have h9 : ¬ p true 0 1 := fun t => c511 h h8 t h4 _x39 h2 h3
  have h10 : ¬ p true 0 4 := fun t => c609 h h8 t h2 _x39 h4 h1
  have h11 : ¬ p false 1 6 := fun t => c4764 h t _x39 _x7 _x20 _x19 _x4 _x3 _x2 _x1
  have h12 : p true 1 6 := Classical.byContradiction (fun t => c11 h h11 t)
  have h13 : ¬ p true 0 3 := fun t => c559 h h8 t h4 h12 h2 h3
  have h14 : ¬ p true 2 4 := fun t => c4765 h t h11 _x39 h0 _x7 _x20 _x19 h4 h6 h7 _x4 _x3 _x1
  have h15 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h14)
  have h16 : p false 2 5 := Classical.byContradiction (fun t => c4766 h t h14 h11 _x39 h0 _x7 _x20 _x19 h4 h6 h7 _x4 _x3 _x2)
  have h17 : ¬ p false 3 5 := fun t => c30 h _x4 _x1 _x7 h16 t h6
  have h18 : p true 3 5 := Classical.byContradiction (fun t => c17 h h17 t)
  have h19 : p false 2 6 := Classical.byContradiction (fun t => c4767 h t h17 h15 h11 h0 _x7 _x20 _x19 h6 h7 _x1)
  have h20 : ¬ p false 3 6 := fun t => c150 h _x4 _x1 _x7 h19 t h6
  have h21 : p false 0 6 := Classical.byContradiction (fun t => c1874 h h7 h0 h17 _x19 t h11 h20 _x20)
  have h22 : ¬ p false 1 4 := fun t => c242 h h21 _x3 h6 t _x7 h19
  have h23 : ¬ p false 5 6 := fun t => c682 h h21 _x3 h6 h15 h16 t
  have h24 : p true 1 4 := Classical.byContradiction (fun t => c9 h h22 t)
  have h25 : p true 5 6 := Classical.byContradiction (fun t => c21 h h23 t)
  have h26 : ¬ p true 0 6 := fun t => c619 h t h8 h3 h24 h4 _x39
  have h27 : ¬ p true 2 5 := fun t => c4768 h t h24 h18 h14 h12 _x39 h1 h2 h3 h4
  have h28 : ¬ p true 1 2 := fun t => c3882 h h3 h14 _x39 h24 h18 h12 h2 h25 h27 t
  have h29 : p true 2 6 := Classical.byContradiction (fun t => c3242 h h10 h26 h13 h28 h18 _x39 h14 h24 t h2 h27)
  have h30 : p true 2 3 := Classical.byContradiction (fun t => c956 h h9 h13 h10 h26 h28 t h14 h27)
  exact c799 h h1 h4 h30 h29 h2 h3
theorem c4770 (_x14 : ¬ p false 2 5) (_x7 : p false 1 2) (_x20 : ¬ p false 4 6) (_x19 : ¬ p false 4 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c4738 h t _x4 _x3 _x2 _x1)
  have h1 : ¬ p false 1 5 := fun t => c4762 h t _x7 _x20 _x19 _x4 _x3 _x2 _x1
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c10 h h1 t)
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h5 : ¬ p true 3 4 := fun t => c4639 h t _x4 _x3 _x2 _x1
  have h6 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h5)
  have h7 : ¬ p true 3 6 := fun t => c4769 h t _x7 _x20 _x19 _x4 _x3 _x2 _x1
  have h8 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h7)
  have h9 : ¬ p false 2 6 := fun t => c150 h _x4 _x1 _x7 t h8 h6
  have h10 : p true 2 6 := Classical.byContradiction (fun t => c15 h h9 t)
  have h11 : ¬ p true 2 3 := fun t => c799 h h2 h0 t h10 h4 h3
  have h12 : ¬ p false 1 6 := fun t => c198 h _x4 _x2 _x7 t h8 h6
  have h13 : p true 1 6 := Classical.byContradiction (fun t => c11 h h12 t)
  have h14 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h15 : p true 0 5 := Classical.byContradiction (fun t => c5 h h14 t)
  have h16 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h17 : ¬ p false 1 4 := fun t => c4677 h t _x20 h12 _x7 h1 _x14 _x19 h6 h14 _x4 _x3 _x2
  have h18 : p false 0 6 := Classical.byContradiction (fun t => c1880 h h14 h1 _x14 _x19 t h12 h9 _x20)
  have h19 : p true 1 4 := Classical.byContradiction (fun t => c9 h h17 t)
  have h20 : ¬ p false 2 4 := fun t => c146 h h18 _x1 _x7 t h6 h8
  have h21 : ¬ p true 0 4 := fun t => c473 h h15 t h19 h13 h10 h16
  have h22 : ¬ p true 3 5 := fun t => c813 h h19 h0 t h16 h10 h4
  have h23 : ¬ p true 0 2 := fun t => c459 h h15 t h10 h13 h19 h3
  have h24 : p true 2 4 := Classical.byContradiction (fun t => c13 h h20 t)
  exact c3073 h h21 h23 h5 h11 h7 h2 h22 h13 h10 h3 h24 h4 h16 h19
theorem c4771 (_x7 : p false 1 2) (_x20 : ¬ p false 4 6) (_x19 : ¬ p false 4 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h1 : p true 1 3 := Classical.byContradiction (fun t => c4738 h t _x4 _x3 _x2 _x1)
  have h2 : ¬ p true 3 4 := fun t => c4639 h t _x4 _x3 _x2 _x1
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h2)
  have h4 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h5 : ¬ p false 1 5 := fun t => c4762 h t _x7 _x20 _x19 _x4 _x3 _x2 _x1
  have h6 : ¬ p true 3 6 := fun t => c4769 h t _x7 _x20 _x19 _x4 _x3 _x2 _x1
  have h7 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h6)
  have h8 : ¬ p false 1 6 := fun t => c198 h _x4 _x2 _x7 t h7 h3
  have h9 : ¬ p false 2 6 := fun t => c150 h _x4 _x1 _x7 t h7 h3
  have h10 : p true 1 6 := Classical.byContradiction (fun t => c11 h h8 t)
  have h11 : p true 2 6 := Classical.byContradiction (fun t => c15 h h9 t)
  have h12 : p false 2 5 := Classical.byContradiction (fun t => c4770 h t _x7 _x20 _x19 _x4 _x3 _x2 _x1)
  have h13 : ¬ p false 3 5 := fun t => c30 h _x4 _x1 _x7 h12 t h3
  have h14 : p true 3 5 := Classical.byContradiction (fun t => c17 h h13 t)
  have h15 : ¬ p false 2 4 := fun t => c4767 h h9 h13 t h8 h5 _x7 _x20 _x19 h3 h4 _x1
  have h16 : ¬ p true 2 4 := fun t => c815 h h10 h1 h14 h0 t h11
  exact c13 h h15 h16
theorem c4772 (_x39 : p true 3 6) (_x10 : p false 1 5) (_x7 : ¬ p false 1 2) (_x41 : p true 4 6) (_x40 : p true 4 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 1 3 := Classical.byContradiction (fun t => c4738 h t _x4 _x3 _x2 _x1)
  have h2 : ¬ p true 3 4 := fun t => c4639 h t _x4 _x3 _x2 _x1
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h2)
  have h4 : ¬ p true 2 5 := fun t => c773 h h1 h0 t _x40 _x41 _x39
  have h5 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h4)
  have h6 : ¬ p false 2 4 := fun t => c60 h _x3 _x1 _x10 h5 t h3
  have h7 : ¬ p false 1 4 := fun t => c100 h _x3 _x2 h5 _x10 t h3
  have h8 : ¬ p false 2 3 := fun t => c58 h _x4 _x1 _x10 h5 t h3
  have h9 : p true 2 4 := Classical.byContradiction (fun t => c13 h h6 t)
  have h10 : p true 1 4 := Classical.byContradiction (fun t => c9 h h7 t)
  have h11 : p true 2 3 := Classical.byContradiction (fun t => c12 h h8 t)
  have h12 : ¬ p true 1 5 := fun t => c4751 h h9 _x39 t _x7 _x41 _x40 _x4 _x3 _x2 _x1
  have h13 : ¬ p true 5 6 := fun t => c761 h h1 h0 h9 _x40 t _x39
  have h14 : p true 1 6 := Classical.byContradiction (fun t => c3773 h t _x41 h13 h4 h0 _x4 _x3 _x2 _x1)
  exact c3815 h h12 _x39 h9 h11 h10 h1 h14 _x41 h13 h4 h0
theorem c4773 (_x11 : p false 1 6) (_x10 : p false 1 5) (_x20 : ¬ p false 4 6) (_x19 : ¬ p false 4 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p true 3 4 := fun t => c4639 h t _x4 _x3 _x2 _x1
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h0)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h3 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h4 : ¬ p false 1 2 := fun t => c4771 h t _x20 _x19 _x4 _x3 _x2 _x1
  have h5 : ¬ p true 3 6 := fun t => c4772 h t _x10 h4 h3 h2 _x4 _x3 _x2 _x1
  have h6 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h5)
  have h7 : ¬ p false 5 6 := fun t => c534 h _x4 _x1 _x10 t h6 h1
  have h8 : p true 5 6 := Classical.byContradiction (fun t => c21 h h7 t)
  have h9 : p true 1 2 := Classical.byContradiction (fun t => c7 h h4 t)
  have h10 : p true 1 3 := Classical.byContradiction (fun t => c4738 h t _x4 _x3 _x2 _x1)
  have h11 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h12 : p true 0 5 := Classical.byContradiction (fun t => c5 h h11 t)
  have h13 : ¬ p false 2 5 := fun t => c332 h _x3 _x2 t _x10 _x11 h6
  have h14 : ¬ p false 2 4 := fun t => c184 h _x2 _x1 _x11 h6 h1 t
  have h15 : p true 2 5 := Classical.byContradiction (fun t => c14 h h13 t)
  have h16 : p true 2 4 := Classical.byContradiction (fun t => c13 h h14 t)
  have h17 : ¬ p false 2 6 := fun t => c4138 h _x11 t h1 h3 h15 h8 _x4 _x3 _x2 _x1
  have h18 : ¬ p true 1 6 := fun t => c4747 h h16 t h8 h15 h9 h3 h2 h10 h0 h12
  have h19 : ¬ p true 3 5 := fun t => c765 h h10 h9 h16 h3 h8 t
  have h20 : p true 2 6 := Classical.byContradiction (fun t => c15 h h17 t)
  have h21 : ¬ p true 2 3 := fun t => c4648 h t h3 h7 h5 h14 _x10 h4 h17 h18 _x19 h0 h11 _x4 _x2
  have h22 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h19)
  have h23 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h21)
  have h24 : ¬ p false 0 6 := fun t => c598 h t _x4 h1 h22 _x10 _x11
  have h25 : ¬ p false 1 4 := fun t => c88 h _x4 _x2 h23 h22 _x10 t
  have h26 : p true 0 6 := Classical.byContradiction (fun t => c6 h h24 t)
  have h27 : p true 1 4 := Classical.byContradiction (fun t => c9 h h25 t)
  exact c499 h h26 h12 h2 h27 h9 h20
theorem c4774 (_x14 : ¬ p false 2 5) (_x10 : p false 1 5) (_x20 : ¬ p false 4 6) (_x19 : ¬ p false 4 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 1 6 := fun t => c4773 h t _x10 _x20 _x19 _x4 _x3 _x2 _x1
  have h1 : p true 1 6 := Classical.byContradiction (fun t => c11 h h0 t)
  have h2 : ¬ p true 3 4 := fun t => c4639 h t _x4 _x3 _x2 _x1
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h2)
  have h4 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h5 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h6 : ¬ p false 1 2 := fun t => c4771 h t _x20 _x19 _x4 _x3 _x2 _x1
  have h7 : ¬ p true 3 6 := fun t => c4772 h t _x10 h6 h5 h4 _x4 _x3 _x2 _x1
  have h8 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h7)
  have h9 : ¬ p false 5 6 := fun t => c534 h _x4 _x1 _x10 t h8 h3
  have h10 : p true 5 6 := Classical.byContradiction (fun t => c21 h h9 t)
  have h11 : p true 1 2 := Classical.byContradiction (fun t => c7 h h6 t)
  have h12 : ¬ p false 1 3 := fun t => c4755 h t _x20 _x19 _x4 _x3 _x2 _x1
  have h13 : p true 1 3 := Classical.byContradiction (fun t => c4738 h t _x4 _x3 _x2 _x1)
  have h14 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h15 : p true 0 5 := Classical.byContradiction (fun t => c5 h h14 t)
  have h16 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h17 : p false 1 4 := Classical.byContradiction (fun t => c1314 h h6 h12 t h0 h14 _x14 _x19 h9)
  have h18 : ¬ p true 2 4 := fun t => c4747 h t h1 h10 h16 h11 h5 h4 h13 h2 h15
  have h19 : ¬ p true 2 3 := fun t => c795 h h1 h13 t h16 h4 h5
  have h20 : ¬ p false 3 5 := fun t => c4408 h _x10 h17 h0 h8 h6 t _x20 _x14 _x4 _x3 _x2
  have h21 : ¬ p false 2 6 := fun t => c172 h _x2 _x1 h17 h3 h8 t
  have h22 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h18)
  have h23 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h19)
  have h24 : p false 0 6 := Classical.byContradiction (fun t => c1870 h h14 _x14 h20 _x19 t h0 h21 _x20)
  exact c166 h h24 _x1 h17 h22 h23 h8
theorem c4775 (_x10 : p false 1 5) (_x20 : ¬ p false 4 6) (_x19 : ¬ p false 4 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 1 2 := fun t => c4771 h t _x20 _x19 _x4 _x3 _x2 _x1
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h3 : p true 1 3 := Classical.byContradiction (fun t => c4738 h t _x4 _x3 _x2 _x1)
  have h4 : ¬ p true 3 4 := fun t => c4639 h t _x4 _x3 _x2 _x1
  have h5 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h4)
  have h6 : ¬ p true 3 6 := fun t => c4772 h t _x10 h0 h1 h2 _x4 _x3 _x2 _x1
  have h7 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h6)
  have h8 : ¬ p false 5 6 := fun t => c534 h _x4 _x1 _x10 t h7 h5
  have h9 : p true 5 6 := Classical.byContradiction (fun t => c21 h h8 t)
  have h10 : ¬ p false 1 6 := fun t => c4773 h t _x10 _x20 _x19 _x4 _x3 _x2 _x1
  have h11 : p true 1 6 := Classical.byContradiction (fun t => c11 h h10 t)
  have h12 : p false 2 5 := Classical.byContradiction (fun t => c4774 h t _x10 _x20 _x19 _x4 _x3 _x2 _x1)
  have h13 : ¬ p false 2 4 := fun t => c60 h _x3 _x1 _x10 h12 t h5
  have h14 : ¬ p false 2 3 := fun t => c58 h _x4 _x1 _x10 h12 t h5
  have h15 : p true 2 4 := Classical.byContradiction (fun t => c13 h h13 t)
  have h16 : p true 2 3 := Classical.byContradiction (fun t => c12 h h14 t)
  exact c791 h h11 h3 h16 h15 h2 h9
theorem c4776 (_x39 : p true 3 6) (_x11 : p false 1 6) (_x20 : ¬ p false 4 6) (_x19 : ¬ p false 4 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 1 5 := fun t => c4775 h t _x20 _x19 _x4 _x3 _x2 _x1
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h h0 t)
  have h2 : ¬ p false 1 2 := fun t => c4771 h t _x20 _x19 _x4 _x3 _x2 _x1
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h h2 t)
  have h4 : ¬ p false 1 3 := fun t => c4755 h t _x20 _x19 _x4 _x3 _x2 _x1
  have h5 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h6 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h7 : p true 1 3 := Classical.byContradiction (fun t => c4738 h t _x4 _x3 _x2 _x1)
  have h8 : ¬ p true 3 4 := fun t => c4639 h t _x4 _x3 _x2 _x1
  have h9 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h8)
  have h10 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h11 : ¬ p true 2 5 := fun t => c773 h h7 h3 t h6 h5 _x39
  have h12 : ¬ p true 2 4 := fun t => c4751 h t _x39 h1 h2 h5 h6 _x4 _x3 _x2 _x1
  have h13 : ¬ p true 2 3 := fun t => c751 h h1 h3 t _x39 h5 h6
  have h14 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h11)
  have h15 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h12)
  have h16 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h13)
  have h17 : ¬ p false 5 6 := fun t => c426 h _x4 _x1 _x11 t h14 h15
  have h18 : ¬ p false 3 6 := fun t => c184 h _x2 _x1 _x11 t h9 h15
  have h19 : ¬ p false 2 6 := fun t => c180 h _x3 _x1 _x11 t h15 h9
  have h20 : p false 1 4 := Classical.byContradiction (fun t => c1362 h h2 h4 t h0 h19 h18 _x20 h17)
  have h21 : ¬ p false 3 5 := fun t => c48 h _x3 _x1 h20 h15 h14 t
  exact c2410 h h18 _x19 h21 _x3 h10 h0 _x20 h19 h15 h16 h20
theorem c4777 (_x15 : ¬ p false 2 6) (_x39 : ¬ p true 3 6) (_x11 : p false 1 6) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) (_x41 : p true 4 6) (_x19 : ¬ p false 4 5) (_x29 : p true 1 3) (_x37 : ¬ p true 3 4) (_x5 : ¬ p false 0 5) (_x4 : p false 0 4) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h4 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h5 : ¬ p false 2 4 := fun t => c184 h _x2 _x1 _x11 h4 h3 t
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c13 h h5 t)
  have h7 : ¬ p true 0 6 := fun t => c491 h t h2 h0 h1 h6 _x41
  have h8 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h9 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h10 : p false 2 3 := Classical.byContradiction (fun t => c4654 h t h5 _x10 _x7 _x15 _x11 _x19 h3 _x5 _x4 _x1)
  have h11 : ¬ p true 2 3 := fun t => c799 h h0 _x29 t h9 _x41 h8
  have h12 : ¬ p true 3 5 := fun t => c785 h _x29 h1 h9 _x41 h8 t
  have h13 : ¬ p true 0 1 := fun t => c391 h h2 t h1 h9 _x41 h8
  have h14 : ¬ p true 0 4 := fun t => c489 h h2 t _x41 h9 h1 h0
  have h15 : ¬ p false 1 4 := fun t => c208 h _x4 _x2 h10 h4 _x11 t
  have h16 : p true 0 2 := Classical.byContradiction (fun t => c1002 h h13 t h14 h7 h11 _x37 h12 _x39)
  have h17 : p true 1 4 := Classical.byContradiction (fun t => c9 h h15 t)
  exact c463 h h2 h16 h9 _x41 h17 h0
theorem c4778 (_x11 : p false 1 6) (_x20 : ¬ p false 4 6) (_x19 : ¬ p false 4 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 1 5 := fun t => c4775 h t _x20 _x19 _x4 _x3 _x2 _x1
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h h0 t)
  have h2 : ¬ p false 1 2 := fun t => c4771 h t _x20 _x19 _x4 _x3 _x2 _x1
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h h2 t)
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h5 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h6 : p true 1 3 := Classical.byContradiction (fun t => c4738 h t _x4 _x3 _x2 _x1)
  have h7 : ¬ p true 3 4 := fun t => c4639 h t _x4 _x3 _x2 _x1
  have h8 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h7)
  have h9 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h10 : p true 0 5 := Classical.byContradiction (fun t => c5 h h9 t)
  have h11 : ¬ p true 3 6 := fun t => c4776 h t _x11 _x20 _x19 _x4 _x3 _x2 _x1
  have h12 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h11)
  have h13 : ¬ p false 2 4 := fun t => c184 h _x2 _x1 _x11 h12 h8 t
  have h14 : p true 2 4 := Classical.byContradiction (fun t => c13 h h13 t)
  have h15 : ¬ p true 1 6 := fun t => c4754 h h14 h11 t h1 h2 h4 h5 _x4 _x3 _x2 _x1
  have h16 : ¬ p true 0 3 := fun t => c107 h h10 t h6 h3 h14 h5
  have h17 : p false 2 6 := Classical.byContradiction (fun t => c4777 h t h11 _x11 h0 h2 h4 _x19 h6 h7 h9 _x4 _x2 _x1)
  have h18 : ¬ p false 2 3 := fun t => c178 h _x4 _x1 _x11 h17 t h8
  have h19 : ¬ p false 1 4 := fun t => c220 h _x3 _x2 h17 _x11 t h8
  have h20 : p true 2 3 := Classical.byContradiction (fun t => c12 h h18 t)
  have h21 : p true 1 4 := Classical.byContradiction (fun t => c9 h h19 t)
  have h22 : ¬ p true 0 1 := fun t => c35 h h10 t h6 h20 h14 h5
  have h23 : ¬ p true 2 6 := fun t => c799 h h1 h6 h20 t h4 h5
  have h24 : ¬ p true 0 2 := fun t => c83 h h10 t h20 h6 h21 h5
  have h25 : p true 5 6 := Classical.byContradiction (fun t => c3771 h h24 h16 h22 h23 h1 h11 h20 h6 h14 h15 t)
  exact c793 h h1 h6 h20 h14 h4 h25
theorem c4779 (_x15 : ¬ p false 2 6) (_x12 : p false 2 3) (_x13 : p false 2 4) (_x39 : p true 3 6) (_x7 : ¬ p false 1 2) (_x8 : ¬ p false 1 3) (_x20 : ¬ p false 4 6) (_x40 : p true 4 5) (_x29 : p true 1 3) (_x26 : p true 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x1 : p false 0 1) : False := by
  have h0 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : ¬ p true 2 5 := fun t => c773 h _x29 h1 t _x40 h0 _x39
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h2)
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h5 : ¬ p true 3 5 := fun t => c785 h _x29 h1 h4 h0 _x40 t
  have h6 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h5)
  have h7 : ¬ p false 1 4 := fun t => c48 h _x3 _x1 t _x13 h3 h6
  have h8 : p true 1 4 := Classical.byContradiction (fun t => c9 h h7 t)
  have h9 : ¬ p true 0 6 := fun t => c619 h t _x26 _x40 h8 _x29 _x39
  have h10 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h9)
  have h11 : ¬ p false 3 6 := fun t => c710 h h10 _x4 _x13 h3 h6 t
  exact c3915 h _x12 _x15 _x20 _x8 h11 _x13 h7 h6 _x7 h10 _x4 _x1
theorem c4780 (_x17 : ¬ p false 3 5) (_x18 : ¬ p false 3 6) (_x15 : p false 2 6) (_x12 : p false 2 3) (_x13 : p false 2 4) (_x14 : p false 2 5) (_x11 : ¬ p false 1 6) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) (_x8 : ¬ p false 1 3) (_x20 : ¬ p false 4 6) (_x19 : ¬ p false 4 5) (_x16 : p false 3 4) (_x5 : ¬ p false 0 5) (_x3 : p false 0 3) (_x1 : p false 0 1) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c1874 h _x5 _x10 _x17 _x19 t _x11 _x18 _x20)
  have h1 : ¬ p false 5 6 := fun t => c682 h h0 _x3 _x16 _x13 _x14 t
  have h2 : ¬ p false 1 4 := fun t => c170 h h0 _x1 t _x16 _x12 _x15
  exact c1313 h _x7 _x8 h2 _x11 _x5 _x17 _x19 h1
theorem c4781 (_x18 : ¬ p false 3 6) (_x39 : p true 3 6) (_x20 : ¬ p false 4 6) (_x19 : ¬ p false 4 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c5 h h0 t)
  have h2 : p true 1 3 := Classical.byContradiction (fun t => c4738 h t _x4 _x3 _x2 _x1)
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h4 : ¬ p false 1 3 := fun t => c4755 h t _x20 _x19 _x4 _x3 _x2 _x1
  have h5 : ¬ p false 1 2 := fun t => c4771 h t _x20 _x19 _x4 _x3 _x2 _x1
  have h6 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h7 : ¬ p false 1 5 := fun t => c4775 h t _x20 _x19 _x4 _x3 _x2 _x1
  have h8 : p true 1 5 := Classical.byContradiction (fun t => c10 h h7 t)
  have h9 : ¬ p true 2 4 := fun t => c4751 h t _x39 h8 h5 h6 h3 _x4 _x3 _x2 _x1
  have h10 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h9)
  have h11 : p true 1 2 := Classical.byContradiction (fun t => c7 h h5 t)
  have h12 : ¬ p true 2 3 := fun t => c751 h h8 h11 t _x39 h6 h3
  have h13 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h12)
  have h14 : p false 2 6 := Classical.byContradiction (fun t => c4779 h t h13 h10 _x39 h5 h4 _x20 h3 h2 h1 _x4 _x3 _x1)
  have h15 : ¬ p true 2 5 := fun t => c773 h h2 h11 t h3 h6 _x39
  have h16 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h15)
  have h17 : ¬ p false 1 6 := fun t => c4778 h t _x20 _x19 _x4 _x3 _x2 _x1
  have h18 : ¬ p true 3 4 := fun t => c4639 h t _x4 _x3 _x2 _x1
  have h19 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h18)
  have h20 : p false 3 5 := Classical.byContradiction (fun t => c4780 h t _x18 h14 h13 h10 h16 h17 h7 h5 h4 _x20 _x19 h19 h0 _x3 _x1)
  have h21 : ¬ p false 1 4 := fun t => c48 h _x3 _x1 t h10 h16 h20
  have h22 : ¬ p false 0 6 := fun t => c718 h t _x4 h19 h20 h16 h14
  exact c4340 h _x18 h7 h4 h21 h5 h19 _x20 h20 h22 _x4 _x2
theorem c4782 (_x39 : p true 3 6) (_x20 : ¬ p false 4 6) (_x19 : ¬ p false 4 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 1 6 := fun t => c4778 h t _x20 _x19 _x4 _x3 _x2 _x1
  have h1 : p true 1 6 := Classical.byContradiction (fun t => c11 h h0 t)
  have h2 : ¬ p false 1 5 := fun t => c4775 h t _x20 _x19 _x4 _x3 _x2 _x1
  have h3 : p true 1 5 := Classical.byContradiction (fun t => c10 h h2 t)
  have h4 : ¬ p false 1 2 := fun t => c4771 h t _x20 _x19 _x4 _x3 _x2 _x1
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h h4 t)
  have h6 : ¬ p false 1 3 := fun t => c4755 h t _x20 _x19 _x4 _x3 _x2 _x1
  have h7 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h8 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h9 : p true 1 3 := Classical.byContradiction (fun t => c4738 h t _x4 _x3 _x2 _x1)
  have h10 : ¬ p true 3 4 := fun t => c4639 h t _x4 _x3 _x2 _x1
  have h11 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h10)
  have h12 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h13 : p true 0 5 := Classical.byContradiction (fun t => c5 h h12 t)
  have h14 : ¬ p true 2 5 := fun t => c773 h h9 h5 t h8 h7 _x39
  have h15 : ¬ p true 2 4 := fun t => c4751 h t _x39 h3 h4 h7 h8 _x4 _x3 _x2 _x1
  have h16 : ¬ p true 2 3 := fun t => c751 h h3 h5 t _x39 h7 h8
  have h17 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h14)
  have h18 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h15)
  have h19 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h16)
  have h20 : p false 2 6 := Classical.byContradiction (fun t => c4779 h t h19 h18 _x39 h4 h6 _x20 h8 h9 h13 _x4 _x3 _x1)
  have h21 : p false 3 6 := Classical.byContradiction (fun t => c4781 h t _x39 _x20 _x19 _x4 _x3 _x2 _x1)
  have h22 : ¬ p false 5 6 := fun t => c654 h _x4 _x2 h17 t h21 h11
  have h23 : ¬ p false 1 4 := fun t => c168 h _x3 _x1 t h18 h20 h21
  have h24 : p true 5 6 := Classical.byContradiction (fun t => c21 h h22 t)
  have h25 : p true 1 4 := Classical.byContradiction (fun t => c9 h h23 t)
  have h26 : p false 3 5 := Classical.byContradiction (fun t => c1313 h h4 h6 h23 h0 h12 t _x19 h22)
  have h27 : ¬ p false 0 6 := fun t => c3913 h h8 _x20 h15 _x39 h23 h26 h1 h7 h24 h14 h4 t _x4 _x1
  have h28 : ¬ p true 0 6 := fun t => c619 h t h13 h8 h25 h9 _x39
  exact c6 h h27 h28
theorem c4783 (_x15 : ¬ p false 2 6) (_x14 : ¬ p false 2 5) (_x13 : p false 2 4) (_x39 : ¬ p true 3 6) (_x11 : ¬ p false 1 6) (_x10 : ¬ p false 1 5) (_x28 : p true 1 2) (_x20 : ¬ p false 4 6) (_x19 : ¬ p false 4 5) (_x29 : p true 1 3) (_x37 : ¬ p true 3 4) (_x5 : ¬ p false 0 5) (_x1 : p false 0 1) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h1 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h4 : ¬ p true 2 3 := fun t => c795 h h1 _x29 t h3 h0 h2
  have h5 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h4)
  have h6 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h7 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h8 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h9 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h10 : p false 0 6 := Classical.byContradiction (fun t => c1880 h _x5 _x10 _x14 _x19 t _x11 _x15 _x20)
  have h11 : ¬ p true 3 5 := fun t => c785 h _x29 _x28 h9 h2 h0 t
  have h12 : ¬ p true 0 1 := fun t => c391 h h8 t _x28 h9 h2 h0
  have h13 : ¬ p true 1 4 := fun t => c3384 h h12 h7 h4 _x39 h0 h2 _x37 t h11 h1 h9 h3 _x28
  have h14 : ¬ p false 1 4 := fun t => c166 h h10 _x1 t _x13 h5 h6
  exact c9 h h14 h13
theorem c4784 (_x14 : ¬ p false 2 5) (_x13 : p false 2 4) (_x39 : ¬ p true 3 6) (_x11 : ¬ p false 1 6) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) (_x8 : ¬ p false 1 3) (_x20 : ¬ p false 4 6) (_x19 : ¬ p false 4 5) (_x29 : p true 1 3) (_x37 : ¬ p true 3 4) (_x5 : ¬ p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x1 : p false 0 1) : False := by
  have h0 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c4783 h t _x14 _x13 _x39 _x11 _x10 h1 _x20 _x19 _x29 _x37 _x5 _x1)
  have h3 : ¬ p false 1 4 := fun t => c168 h _x3 _x1 t _x13 h2 h0
  have h4 : p false 5 6 := Classical.byContradiction (fun t => c1314 h _x7 _x8 h3 _x11 _x5 _x14 _x19 t)
  have h5 : p false 3 5 := Classical.byContradiction (fun t => c1316 h _x7 _x8 h3 _x11 _x5 _x14 t _x19)
  exact c696 h _x4 _x3 h5 h4 h2 _x13
theorem c4785 (_x36 : p true 2 6) (_x14 : p false 2 5) (_x13 : p false 2 4) (_x39 : ¬ p true 3 6) (_x23 : ¬ p true 0 2) (_x31 : p true 1 5) (_x28 : p true 1 2) (_x41 : p true 4 6) (_x40 : p true 4 5) (_x29 : p true 1 3) (_x37 : ¬ p true 3 4) (_x26 : p true 0 5) (_x3 : p false 0 3) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p true 2 3 := fun t => c799 h _x31 _x29 t _x36 _x41 _x40
  have h1 : ¬ p true 3 5 := fun t => c785 h _x29 _x28 _x36 _x41 _x40 t
  have h2 : ¬ p true 0 1 := fun t => c391 h _x26 t _x28 _x36 _x41 _x40
  have h3 : ¬ p true 0 4 := fun t => c489 h _x26 t _x41 _x36 _x28 _x31
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h1)
  have h5 : p true 0 6 := Classical.byContradiction (fun t => c1002 h h2 _x23 h3 t h0 _x37 h1 _x39)
  have h6 : ¬ p false 1 4 := fun t => c48 h _x3 _x1 t _x13 _x14 h4
  have h7 : ¬ p true 1 4 := fun t => c499 h h5 _x26 _x40 t _x28 _x36
  exact c9 h h6 h7
theorem c4786 (_x20 : ¬ p false 4 6) (_x19 : ¬ p false 4 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h1 : p true 1 3 := Classical.byContradiction (fun t => c4738 h t _x4 _x3 _x2 _x1)
  have h2 : ¬ p true 3 4 := fun t => c4639 h t _x4 _x3 _x2 _x1
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h2)
  have h4 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h5 : p true 0 5 := Classical.byContradiction (fun t => c5 h h4 t)
  have h6 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h7 : ¬ p false 1 3 := fun t => c4755 h t _x20 _x19 _x4 _x3 _x2 _x1
  have h8 : ¬ p false 1 2 := fun t => c4771 h t _x20 _x19 _x4 _x3 _x2 _x1
  have h9 : p true 1 2 := Classical.byContradiction (fun t => c7 h h8 t)
  have h10 : ¬ p false 1 5 := fun t => c4775 h t _x20 _x19 _x4 _x3 _x2 _x1
  have h11 : p true 1 5 := Classical.byContradiction (fun t => c10 h h10 t)
  have h12 : ¬ p false 1 6 := fun t => c4778 h t _x20 _x19 _x4 _x3 _x2 _x1
  have h13 : p true 1 6 := Classical.byContradiction (fun t => c11 h h12 t)
  have h14 : ¬ p true 0 3 := fun t => c559 h h5 t h1 h13 h6 h0
  have h15 : ¬ p true 0 2 := fun t => c439 h h5 t h9 h13 h6 h0
  have h16 : ¬ p true 3 6 := fun t => c4782 h t _x20 _x19 _x4 _x3 _x2 _x1
  have h17 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h16)
  have h18 : ¬ p true 2 4 := fun t => c4754 h t h16 h13 h11 h8 h6 h0 _x4 _x3 _x2 _x1
  have h19 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h18)
  have h20 : p false 2 5 := Classical.byContradiction (fun t => c4784 h t h19 h16 h12 h10 h8 h7 _x20 _x19 h1 h2 h4 _x4 _x3 _x1)
  have h21 : ¬ p false 5 6 := fun t => c654 h _x4 _x2 h20 t h17 h3
  have h22 : ¬ p true 2 6 := fun t => c4785 h t h20 h19 h16 h15 h11 h9 h6 h0 h1 h2 h5 _x3 _x1
  have h23 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h22)
  have h24 : ¬ p false 1 4 := fun t => c168 h _x3 _x1 t h19 h23 h17
  have h25 : p true 1 4 := Classical.byContradiction (fun t => c9 h h24 t)
  have h26 : p false 3 5 := Classical.byContradiction (fun t => c1313 h h8 h7 h24 h12 h4 t _x19 h21)
  have h27 : ¬ p false 0 6 := fun t => c718 h t _x4 h3 h26 h20 h23
  have h28 : p true 0 6 := Classical.byContradiction (fun t => c6 h h27 t)
  have h29 : ¬ p true 3 5 := fun t => c615 h h28 h5 t h1 h25 h6
  have h30 : ¬ p true 2 5 := fun t => c495 h h28 h5 t h9 h25 h6
  exact c1443 h h15 h18 h30 h22 h14 h2 h29 h16
theorem c4787 (_x34 : p true 2 4) (_x39 : p true 3 6) (_x36 : p true 2 6) (_x32 : p true 1 6) (_x7 : p false 1 2) (_x40 : p true 4 5) (_x29 : p true 1 3) (_x16 : p false 3 4) (_x4 : p false 0 4) (_x2 : p false 0 2) : False := by
  have h0 : ¬ p true 1 5 := fun t => c819 h t _x29 _x39 _x36 _x34 _x40
  have h1 : ¬ p true 3 5 := fun t => c815 h _x32 _x29 t _x40 _x34 _x36
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h0)
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h1)
  exact c78 h _x4 _x2 _x7 h2 h3 _x16
theorem c4788 (_x10 : p false 1 5) (_x39 : p true 3 6) (_x7 : p false 1 2) (_x19 : ¬ p false 4 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 4 6 := Classical.byContradiction (fun t => c4786 h t _x19 _x4 _x3 _x2 _x1)
  have h1 : ¬ p true 3 4 := fun t => c4639 h t _x4 _x3 _x2 _x1
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h1)
  have h3 : p true 1 3 := Classical.byContradiction (fun t => c4738 h t _x4 _x3 _x2 _x1)
  have h4 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h5 : ¬ p false 1 6 := fun t => c200 h _x3 _x2 _x7 t h0 h2
  have h6 : p true 1 6 := Classical.byContradiction (fun t => c11 h h5 t)
  have h7 : ¬ p false 2 6 := fun t => c152 h _x3 _x1 _x7 t h0 h2
  have h8 : p true 2 6 := Classical.byContradiction (fun t => c15 h h7 t)
  have h9 : ¬ p true 2 4 := fun t => c4787 h t _x39 h8 h6 _x7 h4 h3 h2 _x4 _x2
  have h10 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h9)
  have h11 : ¬ p false 3 6 := fun t => c148 h _x3 _x1 _x7 h10 h0 t
  have h12 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h13 : p true 0 5 := Classical.byContradiction (fun t => c5 h h12 t)
  have h14 : ¬ p false 3 5 := fun t => c78 h _x4 _x2 _x7 _x10 t h2
  have h15 : ¬ p false 2 5 := fun t => c60 h _x3 _x1 _x10 t h10 h2
  have h16 : p true 3 5 := Classical.byContradiction (fun t => c17 h h14 t)
  have h17 : p false 0 6 := Classical.byContradiction (fun t => c1871 h h12 h15 h14 _x19 t h5 h7 h11)
  have h18 : p true 2 5 := Classical.byContradiction (fun t => c14 h h15 t)
  have h19 : ¬ p true 0 2 := fun t => c339 h h13 t h8 h6 h3 h16
  have h20 : ¬ p false 2 3 := fun t => c142 h h17 _x1 _x7 t h2 h0
  have h21 : ¬ p true 1 4 := fun t => c821 h t h3 _x39 h8 h18 h4
  have h22 : ¬ p true 0 3 := fun t => c353 h h13 t h3 h6 h8 h18
  have h23 : ¬ p true 0 1 := fun t => c283 h h13 t h3 _x39 h8 h18
  have h24 : p true 2 3 := Classical.byContradiction (fun t => c12 h h20 t)
  have h25 : ¬ p true 4 6 := fun t => c795 h h6 h3 h24 h18 h4 t
  have h26 : ¬ p true 0 6 := fun t => c377 h t h13 h18 h24 h3 h6
  exact c1055 h h23 h19 h22 h26 h21 h9 h1 h25
theorem c4789 (_x14 : ¬ p false 2 5) (_x10 : ¬ p false 1 5) (_x18 : ¬ p false 3 6) (_x34 : ¬ p true 2 4) (_x39 : p true 3 6) (_x15 : ¬ p false 2 6) (_x11 : ¬ p false 1 6) (_x7 : p false 1 2) (_x20 : p false 4 6) (_x19 : ¬ p false 4 5) (_x29 : p true 1 3) (_x37 : ¬ p true 3 4) (_x5 : ¬ p false 0 5) (_x1 : p false 0 1) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h3 : ¬ p true 0 2 := fun t => c343 h h1 t h0 _x39 _x29 h2
  have h4 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h5 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h6 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h7 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c1881 h _x5 _x10 _x14 _x19 t _x11 _x15 _x18)
  have h9 : ¬ p true 1 4 := fun t => c821 h t _x29 _x39 h0 h7 h5
  have h10 : ¬ p true 0 1 := fun t => c283 h h1 t _x29 _x39 h0 h7
  have h11 : ¬ p false 2 3 := fun t => c142 h h8 _x1 _x7 t h6 _x20
  have h12 : p true 2 3 := Classical.byContradiction (fun t => c12 h h11 t)
  have h13 : ¬ p true 4 6 := fun t => c795 h h4 _x29 h12 h7 h5 t
  exact c3480 h h3 h10 h2 h9 h13 h12 _x37 h4 _x29 _x34 h0 h7
theorem c4790 (_x39 : p true 3 6) (_x7 : p false 1 2) (_x19 : ¬ p false 4 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 4 6 := Classical.byContradiction (fun t => c4786 h t _x19 _x4 _x3 _x2 _x1)
  have h1 : ¬ p true 3 4 := fun t => c4639 h t _x4 _x3 _x2 _x1
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h1)
  have h3 : ¬ p false 2 6 := fun t => c152 h _x3 _x1 _x7 t h0 h2
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c15 h h3 t)
  have h5 : ¬ p false 1 6 := fun t => c200 h _x3 _x2 _x7 t h0 h2
  have h6 : p true 1 6 := Classical.byContradiction (fun t => c11 h h5 t)
  have h7 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h8 : p true 1 3 := Classical.byContradiction (fun t => c4738 h t _x4 _x3 _x2 _x1)
  have h9 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h10 : p true 0 5 := Classical.byContradiction (fun t => c5 h h9 t)
  have h11 : ¬ p true 2 4 := fun t => c4787 h t _x39 h4 h6 _x7 h7 h8 h2 _x4 _x2
  have h12 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h11)
  have h13 : ¬ p false 3 6 := fun t => c148 h _x3 _x1 _x7 h12 h0 t
  have h14 : ¬ p false 1 5 := fun t => c4788 h t _x39 _x7 _x19 _x4 _x3 _x2 _x1
  have h15 : p true 1 5 := Classical.byContradiction (fun t => c10 h h14 t)
  have h16 : ¬ p true 0 2 := fun t => c343 h h10 t h4 _x39 h8 h15
  have h17 : p false 2 5 := Classical.byContradiction (fun t => c4789 h t h14 h13 h11 _x39 h3 h5 _x7 h0 _x19 h8 h1 h9 _x1)
  have h18 : ¬ p false 3 5 := fun t => c30 h _x4 _x1 _x7 h17 t h2
  have h19 : ¬ p false 5 6 := fun t => c388 h _x4 _x1 _x7 h17 t h0
  have h20 : p true 3 5 := Classical.byContradiction (fun t => c17 h h18 t)
  have h21 : p false 0 6 := Classical.byContradiction (fun t => c1876 h h9 h14 h18 _x19 t h5 h3 h13)
  have h22 : p true 5 6 := Classical.byContradiction (fun t => c21 h h19 t)
  have h23 : ¬ p false 2 3 := fun t => c142 h h21 _x1 _x7 t h2 h0
  have h24 : p true 2 3 := Classical.byContradiction (fun t => c12 h h23 t)
  have h25 : ¬ p true 4 6 := fun t => c799 h h15 h8 h24 h4 t h7
  have h26 : ¬ p true 0 3 := fun t => c361 h h10 t h24 h4 h6 h15
  have h27 : ¬ p true 0 1 := fun t => c299 h h10 t h6 h4 h24 h20
  have h28 : ¬ p true 1 4 := fun t => c801 h t h8 h24 h4 h22 h7
  have h29 : ¬ p true 0 6 := fun t => c373 h t h10 h15 h8 h24 h4
  exact c1055 h h27 h16 h26 h29 h28 h11 h1 h25
theorem c4791 (_x7 : p false 1 2) (_x19 : ¬ p false 4 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 4 6 := Classical.byContradiction (fun t => c4786 h t _x19 _x4 _x3 _x2 _x1)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h2 : p true 1 3 := Classical.byContradiction (fun t => c4738 h t _x4 _x3 _x2 _x1)
  have h3 : ¬ p true 3 4 := fun t => c4639 h t _x4 _x3 _x2 _x1
  have h4 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h3)
  have h5 : ¬ p false 1 6 := fun t => c200 h _x3 _x2 _x7 t h0 h4
  have h6 : ¬ p false 2 6 := fun t => c152 h _x3 _x1 _x7 t h0 h4
  have h7 : p true 1 6 := Classical.byContradiction (fun t => c11 h h5 t)
  have h8 : p true 2 6 := Classical.byContradiction (fun t => c15 h h6 t)
  have h9 : ¬ p true 3 6 := fun t => c4790 h t _x7 _x19 _x4 _x3 _x2 _x1
  have h10 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h9)
  have h11 : ¬ p false 2 4 := fun t => c148 h _x3 _x1 _x7 t h0 h10
  have h12 : ¬ p false 2 3 := fun t => c144 h _x4 _x1 _x7 t h10 h0
  have h13 : p true 2 4 := Classical.byContradiction (fun t => c13 h h11 t)
  have h14 : p true 2 3 := Classical.byContradiction (fun t => c12 h h12 t)
  have h15 : ¬ p true 3 5 := fun t => c815 h h7 h2 t h1 h13 h8
  have h16 : ¬ p true 5 6 := fun t => c791 h h7 h2 h14 h13 h1 t
  have h17 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h15)
  have h18 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h16)
  have h19 : ¬ p false 2 5 := fun t => c30 h _x4 _x1 _x7 t h17 h4
  exact c4070 h _x7 h17 h19 h0 h18 _x4 _x3 _x2 _x1
theorem c4792 (_x34 : p true 2 4) (_x39 : p true 3 6) (_x19 : ¬ p false 4 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 1 2 := fun t => c4791 h t _x19 _x4 _x3 _x2 _x1
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h h0 t)
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c4786 h t _x19 _x4 _x3 _x2 _x1)
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h4 : p true 1 3 := Classical.byContradiction (fun t => c4738 h t _x4 _x3 _x2 _x1)
  have h5 : ¬ p true 3 4 := fun t => c4639 h t _x4 _x3 _x2 _x1
  have h6 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h5)
  have h7 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h8 : p true 0 5 := Classical.byContradiction (fun t => c5 h h7 t)
  have h9 : ¬ p true 5 6 := fun t => c761 h h4 h1 _x34 h3 t _x39
  have h10 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h9)
  have h11 : ¬ p false 2 5 := fun t => c656 h _x3 _x2 t h10 h2 h6
  have h12 : ¬ p false 1 5 := fun t => c536 h _x3 _x1 t h10 h2 h6
  have h13 : p true 2 5 := Classical.byContradiction (fun t => c14 h h11 t)
  have h14 : p true 1 5 := Classical.byContradiction (fun t => c10 h h12 t)
  have h15 : ¬ p true 4 6 := fun t => c823 h h14 h4 _x39 t _x34 h13
  have h16 : ¬ p true 2 6 := fun t => c819 h h14 h4 _x39 t _x34 h3
  have h17 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h16)
  have h18 : ¬ p false 3 5 := fun t => c666 h _x4 _x2 h17 h10 t h6
  have h19 : p true 3 5 := Classical.byContradiction (fun t => c17 h h18 t)
  have h20 : ¬ p true 1 6 := fun t => c759 h t h1 _x34 h3 h19 _x39
  have h21 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h20)
  have h22 : ¬ p false 2 3 := fun t => c188 h _x2 _x1 h21 h2 h6 t
  have h23 : ¬ p false 1 4 := fun t => c220 h _x3 _x2 h17 h21 t h6
  have h24 : p true 2 3 := Classical.byContradiction (fun t => c12 h h22 t)
  have h25 : p true 1 4 := Classical.byContradiction (fun t => c9 h h23 t)
  have h26 : ¬ p true 0 1 := fun t => c35 h h8 t h4 h24 _x34 h3
  have h27 : ¬ p true 0 2 := fun t => c83 h h8 t h24 h4 h25 h3
  exact c3658 h h27 h26 h24 h3 h25 h14 h15 h20 h4 h9 h16 h13 h1
theorem c4793 (_x10 : p false 1 5) (_x11 : p false 1 6) (_x39 : p true 3 6) (_x19 : ¬ p false 4 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p true 2 4 := fun t => c4792 h t _x39 _x19 _x4 _x3 _x2 _x1
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h0)
  have h2 : ¬ p true 3 4 := fun t => c4639 h t _x4 _x3 _x2 _x1
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h2)
  have h4 : ¬ p false 2 6 := fun t => c180 h _x3 _x1 _x11 t h1 h3
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c15 h h4 t)
  have h6 : ¬ p false 1 2 := fun t => c4791 h t _x19 _x4 _x3 _x2 _x1
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c7 h h6 t)
  have h8 : p false 4 6 := Classical.byContradiction (fun t => c4786 h t _x19 _x4 _x3 _x2 _x1)
  have h9 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h10 : p true 1 3 := Classical.byContradiction (fun t => c4738 h t _x4 _x3 _x2 _x1)
  have h11 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h12 : p true 0 5 := Classical.byContradiction (fun t => c5 h h11 t)
  have h13 : ¬ p false 2 5 := fun t => c452 h _x4 _x2 t _x10 _x11 h8
  have h14 : ¬ p false 5 6 := fun t => c536 h _x3 _x1 _x10 t h8 h3
  have h15 : ¬ p true 4 6 := fun t => c4772 h _x39 _x10 h6 t h9 _x4 _x3 _x2 _x1
  have h16 : p true 2 5 := Classical.byContradiction (fun t => c14 h h13 t)
  have h17 : p true 5 6 := Classical.byContradiction (fun t => c21 h h14 t)
  have h18 : ¬ p true 0 6 := fun t => c375 h t h12 h16 h7 h10 _x39
  have h19 : ¬ p true 1 4 := fun t => c821 h t h10 _x39 h5 h16 h9
  have h20 : ¬ p true 0 1 := fun t => c283 h h12 t h10 _x39 h5 h16
  have h21 : ¬ p true 0 2 := fun t => c313 h h12 t h7 h10 _x39 h17
  have h22 : ¬ p true 0 3 := fun t => c349 h h12 t h10 h7 h5 h17
  exact c1055 h h20 h21 h22 h18 h19 h0 h2 h15
theorem c4794 (_x35 : p true 2 5) (_x23 : ¬ p true 0 2) (_x24 : ¬ p true 0 3) (_x27 : ¬ p true 0 6) (_x41 : ¬ p true 4 6) (_x36 : p true 2 6) (_x34 : ¬ p true 2 4) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x29 : p true 1 3) (_x37 : ¬ p true 3 4) (_x26 : p true 0 5) : False := by
  have h0 : ¬ p true 1 4 := fun t => c821 h t _x29 _x39 _x36 _x35 _x40
  have h1 : ¬ p true 0 1 := fun t => c283 h _x26 t _x29 _x39 _x36 _x35
  exact c1055 h h1 _x23 _x24 _x27 h0 _x34 _x37 _x41
theorem c4795 (_x11 : p false 1 6) (_x39 : p true 3 6) (_x19 : ¬ p false 4 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p true 2 4 := fun t => c4792 h t _x39 _x19 _x4 _x3 _x2 _x1
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h0)
  have h2 : ¬ p false 1 2 := fun t => c4791 h t _x19 _x4 _x3 _x2 _x1
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h h2 t)
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c4786 h t _x19 _x4 _x3 _x2 _x1)
  have h5 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h6 : p true 1 3 := Classical.byContradiction (fun t => c4738 h t _x4 _x3 _x2 _x1)
  have h7 : ¬ p true 3 4 := fun t => c4639 h t _x4 _x3 _x2 _x1
  have h8 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h7)
  have h9 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h10 : p true 0 5 := Classical.byContradiction (fun t => c5 h h9 t)
  have h11 : ¬ p false 2 3 := fun t => c186 h _x3 _x1 _x11 h4 h1 t
  have h12 : ¬ p false 2 6 := fun t => c180 h _x3 _x1 _x11 t h1 h8
  have h13 : p true 2 3 := Classical.byContradiction (fun t => c12 h h11 t)
  have h14 : p true 2 6 := Classical.byContradiction (fun t => c15 h h12 t)
  have h15 : ¬ p false 1 5 := fun t => c4793 h t _x11 _x39 _x19 _x4 _x3 _x2 _x1
  have h16 : p true 1 5 := Classical.byContradiction (fun t => c10 h h15 t)
  have h17 : ¬ p true 4 6 := fun t => c799 h h16 h6 h13 h14 t h5
  have h18 : ¬ p true 0 6 := fun t => c373 h t h10 h16 h6 h13 h14
  have h19 : ¬ p true 0 3 := fun t => c369 h h10 t _x39 h14 h3 h16
  have h20 : ¬ p true 0 2 := fun t => c343 h h10 t h14 _x39 h6 h16
  have h21 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h18)
  have h22 : ¬ p true 2 5 := fun t => c4794 h t h20 h19 h18 h17 h14 h0 _x39 h5 h6 h7 h10
  have h23 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h22)
  have h24 : p true 5 6 := Classical.byContradiction (fun t => c3860 h t h22 h2 h21 _x4 _x3 _x2 _x1)
  have h25 : ¬ p false 3 5 := fun t => c646 h h21 _x2 h23 t h8 h4
  have h26 : ¬ p true 1 4 := fun t => c801 h t h6 h13 h14 h24 h5
  have h27 : ¬ p true 3 5 := fun t => c3938 h h13 h26 h3 h0 h17 h16 h7 h6 h24 t _x39 h14
  exact c17 h h25 h27
theorem c4796 (_x10 : p false 1 5) (_x39 : p true 3 6) (_x19 : ¬ p false 4 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 1 6 := fun t => c4795 h t _x39 _x19 _x4 _x3 _x2 _x1
  have h1 : p true 1 6 := Classical.byContradiction (fun t => c11 h h0 t)
  have h2 : ¬ p true 2 4 := fun t => c4792 h t _x39 _x19 _x4 _x3 _x2 _x1
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h2)
  have h4 : ¬ p false 1 2 := fun t => c4791 h t _x19 _x4 _x3 _x2 _x1
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h h4 t)
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c4786 h t _x19 _x4 _x3 _x2 _x1)
  have h7 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h8 : p true 1 3 := Classical.byContradiction (fun t => c4738 h t _x4 _x3 _x2 _x1)
  have h9 : ¬ p true 3 4 := fun t => c4639 h t _x4 _x3 _x2 _x1
  have h10 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h9)
  have h11 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h12 : p true 0 5 := Classical.byContradiction (fun t => c5 h h11 t)
  have h13 : ¬ p false 5 6 := fun t => c536 h _x3 _x1 _x10 t h6 h10
  have h14 : ¬ p true 4 6 := fun t => c4772 h _x39 _x10 h4 t h7 _x4 _x3 _x2 _x1
  have h15 : ¬ p false 2 5 := fun t => c60 h _x3 _x1 _x10 t h3 h10
  have h16 : ¬ p false 3 5 := fun t => c64 h _x2 _x1 _x10 t h10 h3
  have h17 : p true 5 6 := Classical.byContradiction (fun t => c21 h h13 t)
  have h18 : p true 2 5 := Classical.byContradiction (fun t => c14 h h15 t)
  have h19 : ¬ p true 0 2 := fun t => c313 h h12 t h5 h8 _x39 h17
  have h20 : ¬ p true 0 6 := fun t => c375 h t h12 h18 h5 h8 _x39
  have h21 : ¬ p true 0 3 := fun t => c367 h h12 t _x39 h1 h5 h18
  have h22 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h20)
  have h23 : ¬ p true 2 6 := fun t => c4794 h h18 h19 h21 h20 h14 t h2 _x39 h7 h8 h9 h12
  have h24 : ¬ p false 1 3 := fun t => c4664 h h22 h16 h3 h5 h0 _x39 h1 h15 _x19 t h9 h11 _x2 _x1
  have h25 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h23)
  have h26 : p false 1 4 := Classical.byContradiction (fun t => c1316 h h4 h24 t h0 h11 h15 h16 _x19)
  have h27 : ¬ p false 2 3 := fun t => c170 h h22 _x1 h26 h10 t h25
  have h28 : p true 2 3 := Classical.byContradiction (fun t => c12 h h27 t)
  have h29 : ¬ p true 1 4 := fun t => c843 h h1 t h7 h18 h28 _x39
  have h30 : ¬ p true 0 1 := fun t => c265 h h12 t h5 h28 _x39 h17
  exact c1055 h h30 h19 h21 h20 h29 h2 h9 h14
theorem c4797 (_x36 : p true 2 6) (_x24 : ¬ p true 0 3) (_x27 : ¬ p true 0 6) (_x41 : ¬ p true 4 6) (_x35 : p true 2 5) (_x31 : p true 1 5) (_x34 : ¬ p true 2 4) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x29 : p true 1 3) (_x37 : ¬ p true 3 4) (_x26 : p true 0 5) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c4794 h _x35 t _x24 _x27 _x41 _x36 _x34 _x39 _x40 _x29 _x37 _x26)
  exact c343 h _x26 h0 _x36 _x39 _x29 _x31
theorem c4798 (_x33 : p true 2 3) (_x24 : ¬ p true 0 3) (_x27 : ¬ p true 0 6) (_x41 : ¬ p true 4 6) (_x35 : p true 2 5) (_x31 : p true 1 5) (_x32 : p true 1 6) (_x34 : ¬ p true 2 4) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x37 : ¬ p true 3 4) (_x26 : p true 0 5) : False := by
  have h0 : ¬ p true 0 2 := fun t => c329 h _x26 t _x33 _x39 _x32 _x31
  have h1 : ¬ p true 1 4 := fun t => c843 h _x32 t _x40 _x35 _x33 _x39
  have h2 : ¬ p true 0 1 := fun t => c303 h _x26 t _x32 _x39 _x33 _x35
  exact c1055 h h2 h0 _x24 _x27 h1 _x34 _x37 _x41
theorem c4799 (_x14 : ¬ p false 2 5) (_x39 : p true 3 6) (_x19 : ¬ p false 4 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 1 5 := fun t => c4796 h t _x39 _x19 _x4 _x3 _x2 _x1
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h h0 t)
  have h2 : ¬ p false 1 6 := fun t => c4795 h t _x39 _x19 _x4 _x3 _x2 _x1
  have h3 : p true 1 6 := Classical.byContradiction (fun t => c11 h h2 t)
  have h4 : ¬ p true 2 4 := fun t => c4792 h t _x39 _x19 _x4 _x3 _x2 _x1
  have h5 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h4)
  have h6 : ¬ p false 1 2 := fun t => c4791 h t _x19 _x4 _x3 _x2 _x1
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c7 h h6 t)
  have h8 : p false 4 6 := Classical.byContradiction (fun t => c4786 h t _x19 _x4 _x3 _x2 _x1)
  have h9 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h10 : p true 1 3 := Classical.byContradiction (fun t => c4738 h t _x4 _x3 _x2 _x1)
  have h11 : ¬ p true 3 4 := fun t => c4639 h t _x4 _x3 _x2 _x1
  have h12 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h11)
  have h13 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h14 : p true 0 5 := Classical.byContradiction (fun t => c5 h h13 t)
  have h15 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h16 : ¬ p true 4 6 := fun t => c773 h h10 h7 h15 h9 t _x39
  have h17 : ¬ p true 0 6 := fun t => c375 h t h14 h15 h7 h10 _x39
  have h18 : ¬ p true 0 3 := fun t => c367 h h14 t _x39 h3 h7 h15
  have h19 : ¬ p true 2 6 := fun t => c4797 h t h18 h17 h16 h15 h1 h4 _x39 h9 h10 h11 h14
  have h20 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h19)
  have h21 : ¬ p false 1 3 := fun t => c160 h _x2 _x1 t h12 h8 h20
  have h22 : ¬ p true 2 3 := fun t => c4798 h t h18 h17 h16 h15 h1 h3 h4 _x39 h9 h11 h14
  have h23 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h22)
  have h24 : ¬ p false 1 4 := fun t => c174 h _x3 _x1 t h8 h20 h23
  have h25 : p false 5 6 := Classical.byContradiction (fun t => c1314 h h6 h21 h24 h2 h13 _x14 _x19 t)
  have h26 : p false 3 5 := Classical.byContradiction (fun t => c1316 h h6 h21 h24 h2 h13 _x14 t _x19)
  exact c644 h _x3 _x2 h5 h8 h25 h26
theorem c4800 (_x41 : p true 4 6) (_x15 : ¬ p false 2 6) (_x39 : p true 3 6) (_x19 : ¬ p false 4 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h1 : ¬ p true 3 4 := fun t => c4639 h t _x4 _x3 _x2 _x1
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h1)
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c4786 h t _x19 _x4 _x3 _x2 _x1)
  have h4 : p false 2 5 := Classical.byContradiction (fun t => c4799 h t _x39 _x19 _x4 _x3 _x2 _x1)
  have h5 : ¬ p false 5 6 := fun t => c656 h _x3 _x2 h4 t h3 h2
  have h6 : ¬ p false 1 5 := fun t => c4796 h t _x39 _x19 _x4 _x3 _x2 _x1
  have h7 : p true 1 5 := Classical.byContradiction (fun t => c10 h h6 t)
  have h8 : ¬ p true 2 4 := fun t => c4792 h t _x39 _x19 _x4 _x3 _x2 _x1
  have h9 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h8)
  have h10 : ¬ p false 1 2 := fun t => c4791 h t _x19 _x4 _x3 _x2 _x1
  have h11 : p true 1 2 := Classical.byContradiction (fun t => c7 h h10 t)
  have h12 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h13 : p true 1 3 := Classical.byContradiction (fun t => c4738 h t _x4 _x3 _x2 _x1)
  have h14 : ¬ p true 3 5 := fun t => c785 h h13 h11 h0 _x41 h12 t
  have h15 : ¬ p false 1 3 := fun t => c4749 h _x39 h0 h7 h11 t _x41 h12 h13 _x4 _x1
  have h16 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h14)
  have h17 : ¬ p false 3 6 := fun t => c648 h _x4 _x2 h4 h16 t h3
  have h18 : ¬ p false 1 4 := fun t => c48 h _x3 _x1 t h9 h4 h16
  have h19 : ¬ p false 0 6 := fun t => c646 h t _x2 h4 h16 h2 h3
  exact c1365 h h10 h15 h18 h6 h19 _x15 h17 h5
theorem c4801 (_x38 : p true 3 5) (_x41 : ¬ p true 4 6) (_x24 : ¬ p true 0 3) (_x36 : p true 2 6) (_x23 : ¬ p true 0 2) (_x34 : ¬ p true 2 4) (_x39 : p true 3 6) (_x28 : p true 1 2) (_x40 : p true 4 5) (_x29 : p true 1 3) (_x37 : ¬ p true 3 4) (_x26 : p true 0 5) : False := by
  have h0 : ¬ p true 0 6 := fun t => c379 h t _x26 _x38 _x29 _x28 _x36
  have h1 : ¬ p true 1 4 := fun t => c781 h t _x28 _x36 _x39 _x38 _x40
  have h2 : ¬ p true 0 1 := fun t => c271 h _x26 t _x28 _x36 _x39 _x38
  exact c1055 h h2 _x23 _x24 h0 h1 _x34 _x37 _x41
theorem c4802 (_x15 : ¬ p false 2 6) (_x39 : p true 3 6) (_x19 : ¬ p false 4 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c5 h h0 t)
  have h2 : p true 1 3 := Classical.byContradiction (fun t => c4738 h t _x4 _x3 _x2 _x1)
  have h3 : ¬ p false 1 2 := fun t => c4791 h t _x19 _x4 _x3 _x2 _x1
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h h3 t)
  have h5 : ¬ p true 3 4 := fun t => c4639 h t _x4 _x3 _x2 _x1
  have h6 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h5)
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c4786 h t _x19 _x4 _x3 _x2 _x1)
  have h8 : p false 2 5 := Classical.byContradiction (fun t => c4799 h t _x39 _x19 _x4 _x3 _x2 _x1)
  have h9 : ¬ p false 5 6 := fun t => c656 h _x3 _x2 h8 t h7 h6
  have h10 : p true 5 6 := Classical.byContradiction (fun t => c21 h h9 t)
  have h11 : ¬ p true 0 2 := fun t => c313 h h1 t h4 h2 _x39 h10
  have h12 : ¬ p false 1 5 := fun t => c4796 h t _x39 _x19 _x4 _x3 _x2 _x1
  have h13 : ¬ p true 2 4 := fun t => c4792 h t _x39 _x19 _x4 _x3 _x2 _x1
  have h14 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h13)
  have h15 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h16 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h17 : ¬ p true 0 3 := fun t => c349 h h1 t h2 h4 h16 h10
  have h18 : ¬ p true 4 6 := fun t => c4800 h t _x15 _x39 _x19 _x4 _x3 _x2 _x1
  have h19 : ¬ p true 3 5 := fun t => c4801 h t h18 h17 h16 h11 h13 _x39 h4 h15 h2 h5 h1
  have h20 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h19)
  have h21 : ¬ p false 1 3 := fun t => c42 h _x4 _x1 t h20 h8 h14
  have h22 : ¬ p false 3 6 := fun t => c648 h _x4 _x2 h8 h20 t h7
  have h23 : ¬ p false 1 4 := fun t => c48 h _x3 _x1 t h14 h8 h20
  have h24 : ¬ p false 0 6 := fun t => c646 h t _x2 h8 h20 h6 h7
  exact c1365 h h3 h21 h23 h12 h24 _x15 h22 h9
theorem c4803 (_x39 : p true 3 6) (_x19 : ¬ p false 4 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 1 2 := fun t => c4791 h t _x19 _x4 _x3 _x2 _x1
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h h0 t)
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c4786 h t _x19 _x4 _x3 _x2 _x1)
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h4 : p true 1 3 := Classical.byContradiction (fun t => c4738 h t _x4 _x3 _x2 _x1)
  have h5 : ¬ p true 3 4 := fun t => c4639 h t _x4 _x3 _x2 _x1
  have h6 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h5)
  have h7 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h8 : p true 0 5 := Classical.byContradiction (fun t => c5 h h7 t)
  have h9 : ¬ p true 2 4 := fun t => c4792 h t _x39 _x19 _x4 _x3 _x2 _x1
  have h10 : ¬ p false 1 6 := fun t => c4795 h t _x39 _x19 _x4 _x3 _x2 _x1
  have h11 : p true 1 6 := Classical.byContradiction (fun t => c11 h h10 t)
  have h12 : ¬ p false 1 5 := fun t => c4796 h t _x39 _x19 _x4 _x3 _x2 _x1
  have h13 : p true 1 5 := Classical.byContradiction (fun t => c10 h h12 t)
  have h14 : p false 2 5 := Classical.byContradiction (fun t => c4799 h t _x39 _x19 _x4 _x3 _x2 _x1)
  have h15 : ¬ p false 5 6 := fun t => c656 h _x3 _x2 h14 t h2 h6
  have h16 : p true 5 6 := Classical.byContradiction (fun t => c21 h h15 t)
  have h17 : ¬ p true 0 2 := fun t => c313 h h8 t h1 h4 _x39 h16
  have h18 : p false 2 6 := Classical.byContradiction (fun t => c4802 h t _x39 _x19 _x4 _x3 _x2 _x1)
  have h19 : ¬ p false 1 3 := fun t => c160 h _x2 _x1 t h6 h2 h18
  have h20 : ¬ p false 3 5 := fun t => c692 h _x4 _x3 t h14 h18 h2
  have h21 : p false 1 4 := Classical.byContradiction (fun t => c1313 h h0 h19 t h10 h7 h20 _x19 h15)
  have h22 : ¬ p false 2 3 := fun t => c174 h _x3 _x1 h21 h2 h18 t
  have h23 : p true 2 3 := Classical.byContradiction (fun t => c12 h h22 t)
  have h24 : ¬ p true 0 3 := fun t => c357 h h8 t h23 h1 h11 h16
  have h25 : ¬ p true 1 4 := fun t => c753 h t h1 h23 _x39 h16 h3
  have h26 : ¬ p true 4 6 := fun t => c751 h h13 h1 h23 _x39 t h3
  have h27 : ¬ p true 0 6 := fun t => c371 h t h8 h13 h1 h23 _x39
  have h28 : ¬ p true 0 1 := fun t => c265 h h8 t h1 h23 _x39 h16
  exact c1055 h h28 h17 h24 h27 h25 h9 h5 h26
theorem c4805 (_x10 : p false 1 5) (_x15 : ¬ p false 2 6) (_x34 : p true 2 4) (_x19 : ¬ p false 4 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h1 : ¬ p true 3 6 := fun t => c4803 h t _x19 _x4 _x3 _x2 _x1
  have h2 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h1)
  have h3 : ¬ p false 1 2 := fun t => c4791 h t _x19 _x4 _x3 _x2 _x1
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c4786 h t _x19 _x4 _x3 _x2 _x1)
  have h5 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h6 : p true 1 3 := Classical.byContradiction (fun t => c4738 h t _x4 _x3 _x2 _x1)
  have h7 : ¬ p true 3 4 := fun t => c4639 h t _x4 _x3 _x2 _x1
  have h8 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h7)
  have h9 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h10 : ¬ p false 5 6 := fun t => c536 h _x3 _x1 _x10 t h4 h8
  have h11 : ¬ p false 3 5 := fun t => c528 h _x4 _x1 _x10 t h2 h4
  have h12 : p true 3 5 := Classical.byContradiction (fun t => c17 h h11 t)
  have h13 : ¬ p true 1 6 := fun t => c815 h t h6 h12 h5 _x34 h0
  have h14 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h13)
  have h15 : ¬ p false 2 3 := fun t => c188 h _x2 _x1 h14 h4 h8 t
  have h16 : ¬ p false 2 4 := fun t => c184 h _x2 _x1 h14 h2 h8 t
  exact c1513 h h3 h15 h16 _x15 h9 h11 _x19 h10
theorem c4806 (_x11 : p false 1 6) (_x10 : ¬ p false 1 5) (_x15 : ¬ p false 2 6) (_x18 : p false 3 6) (_x7 : ¬ p false 1 2) (_x20 : p false 4 6) (_x19 : ¬ p false 4 5) (_x16 : p false 3 4) (_x5 : ¬ p false 0 5) (_x4 : p false 0 4) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 2 3 := fun t => c188 h _x2 _x1 _x11 _x20 _x16 t
  have h1 : ¬ p false 2 4 := fun t => c184 h _x2 _x1 _x11 _x18 _x16 t
  exact c4654 h h0 h1 _x10 _x7 _x15 _x11 _x19 _x16 _x5 _x4 _x1
theorem c4807 (_x12 : ¬ p false 2 3) (_x13 : ¬ p false 2 4) (_x17 : p false 3 5) (_x11 : ¬ p false 1 6) (_x10 : ¬ p false 1 5) (_x15 : ¬ p false 2 6) (_x14 : ¬ p false 2 5) (_x7 : ¬ p false 1 2) (_x20 : p false 4 6) (_x19 : ¬ p false 4 5) (_x5 : ¬ p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 1 3 := fun t => c4690 h _x12 _x13 _x15 _x20 _x7 _x10 _x19 t _x5 _x4 _x1
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c1514 h _x7 _x12 _x13 _x15 _x5 _x10 _x19 t)
  have h2 : p false 1 4 := Classical.byContradiction (fun t => c1162 h h0 t _x10 _x11 _x12 _x13 _x14 _x15)
  exact c524 h _x3 _x1 h2 _x20 h1 _x17
theorem c4808 (_x12 : p false 2 3) (_x25 : ¬ p true 0 4) (_x22 : ¬ p true 0 1) (_x32 : p true 1 6) (_x31 : p true 1 5) (_x36 : p true 2 6) (_x34 : p true 2 4) (_x39 : ¬ p true 3 6) (_x28 : p true 1 2) (_x20 : p false 4 6) (_x40 : p true 4 5) (_x29 : p true 1 3) (_x37 : ¬ p true 3 4) (_x4 : p false 0 4) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p true 3 5 := fun t => c815 h _x32 _x29 t _x40 _x34 _x36
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h0)
  have h2 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h3 : ¬ p false 1 4 := fun t => c176 h _x2 _x1 t _x20 h2 _x12
  have h4 : ¬ p false 5 6 := fun t => c628 h _x4 _x2 _x12 h1 t _x20
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c9 h h3 t)
  have h6 : p true 5 6 := Classical.byContradiction (fun t => c21 h h4 t)
  have h7 : ¬ p true 2 3 := fun t => c801 h h5 _x29 t _x36 h6 _x40
  exact c3927 h _x25 _x22 h7 _x37 _x31 _x36 _x40 _x34 _x39 h5 h0 _x32 h6 _x28
theorem c4809 (_x15 : ¬ p false 2 6) (_x34 : p true 2 4) (_x14 : ¬ p false 2 5) (_x19 : ¬ p false 4 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p true 3 6 := fun t => c4803 h t _x19 _x4 _x3 _x2 _x1
  have h1 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h0)
  have h2 : ¬ p false 1 2 := fun t => c4791 h t _x19 _x4 _x3 _x2 _x1
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h h2 t)
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c4786 h t _x19 _x4 _x3 _x2 _x1)
  have h5 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h6 : p true 1 3 := Classical.byContradiction (fun t => c4738 h t _x4 _x3 _x2 _x1)
  have h7 : ¬ p true 3 4 := fun t => c4639 h t _x4 _x3 _x2 _x1
  have h8 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h7)
  have h9 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h10 : p true 0 5 := Classical.byContradiction (fun t => c5 h h9 t)
  have h11 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h12 : ¬ p false 1 5 := fun t => c4805 h t _x15 _x34 _x19 _x4 _x3 _x2 _x1
  have h13 : p true 1 5 := Classical.byContradiction (fun t => c10 h h12 t)
  have h14 : ¬ p false 1 6 := fun t => c4806 h t h12 _x15 h1 h2 h4 _x19 h8 h9 _x4 _x2 _x1
  have h15 : p true 1 6 := Classical.byContradiction (fun t => c11 h h14 t)
  have h16 : ¬ p true 3 5 := fun t => c815 h h15 h6 t h5 _x34 h11
  have h17 : ¬ p true 0 1 := fun t => c419 h h10 t h15 h11 _x34 h5
  have h18 : ¬ p true 0 4 := fun t => c481 h h10 t _x34 h11 h15 h13
  have h19 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h16)
  have h20 : ¬ p false 2 3 := fun t => c4808 h t h18 h17 h15 h13 h11 _x34 h0 h3 h4 h5 h6 h7 _x4 _x2 _x1
  have h21 : p true 2 3 := Classical.byContradiction (fun t => c12 h h20 t)
  have h22 : p false 2 4 := Classical.byContradiction (fun t => c4807 h h20 t h19 h14 h12 _x15 _x14 h2 h4 _x19 h9 _x4 _x3 _x1)
  have h23 : ¬ p true 5 6 := fun t => c791 h h15 h6 h21 _x34 h5 t
  have h24 : ¬ p false 5 6 := fun t => c644 h _x3 _x2 h22 h4 t h19
  exact c21 h h24 h23
theorem c4810 (_x10 : p false 1 5) (_x34 : p true 2 4) (_x14 : ¬ p false 2 5) (_x19 : ¬ p false 4 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p true 3 6 := fun t => c4803 h t _x19 _x4 _x3 _x2 _x1
  have h1 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h0)
  have h2 : ¬ p true 3 4 := fun t => c4639 h t _x4 _x3 _x2 _x1
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h2)
  have h4 : p false 2 6 := Classical.byContradiction (fun t => c4809 h t _x34 _x14 _x19 _x4 _x3 _x2 _x1)
  have h5 : ¬ p false 1 4 := fun t => c172 h _x2 _x1 t h3 h1 h4
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c9 h h5 t)
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c4786 h t _x19 _x4 _x3 _x2 _x1)
  have h8 : ¬ p false 1 3 := fun t => c160 h _x2 _x1 t h3 h7 h4
  have h9 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h10 : p true 1 3 := Classical.byContradiction (fun t => c4738 h t _x4 _x3 _x2 _x1)
  have h11 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h12 : p true 0 5 := Classical.byContradiction (fun t => c5 h h11 t)
  have h13 : ¬ p false 1 2 := fun t => c4791 h t _x19 _x4 _x3 _x2 _x1
  have h14 : p true 1 2 := Classical.byContradiction (fun t => c7 h h13 t)
  have h15 : ¬ p true 0 3 := fun t => c107 h h12 t h10 h14 _x34 h9
  have h16 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h17 : ¬ p false 5 6 := fun t => c536 h _x3 _x1 _x10 t h7 h3
  have h18 : ¬ p false 3 5 := fun t => c528 h _x4 _x1 _x10 t h1 h7
  have h19 : p true 5 6 := Classical.byContradiction (fun t => c21 h h17 t)
  have h20 : p false 1 6 := Classical.byContradiction (fun t => c1314 h h13 h8 h5 t h11 _x14 _x19 h17)
  have h21 : p true 3 5 := Classical.byContradiction (fun t => c17 h h18 t)
  have h22 : ¬ p false 2 3 := fun t => c188 h _x2 _x1 h20 h7 h3 t
  have h23 : ¬ p true 4 6 := fun t => c3713 h h20 h3 h10 t h19 h4 h16 _x4 _x3 _x2 _x1
  have h24 : ¬ p true 2 6 := fun t => c817 h h6 h10 h21 h19 t _x34
  have h25 : ¬ p true 0 4 := fun t => c135 h h12 t _x34 h14 h10 h21
  have h26 : ¬ p true 0 2 := fun t => c91 h h12 t _x34 h6 h10 h21
  have h27 : p true 2 3 := Classical.byContradiction (fun t => c12 h h22 t)
  have h28 : ¬ p true 0 1 := fun t => c35 h h12 t h10 h27 _x34 h9
  have h29 : ¬ p true 1 6 := fun t => c791 h t h10 h27 _x34 h9 h19
  exact c1161 h h28 h26 h15 h25 h29 h24 h0 h23
theorem c4811 (_x36 : p true 2 6) (_x38 : p true 3 5) (_x23 : ¬ p true 0 2) (_x25 : ¬ p true 0 4) (_x22 : ¬ p true 0 1) (_x33 : p true 2 3) (_x31 : p true 1 5) (_x30 : p true 1 4) (_x24 : ¬ p true 0 3) (_x34 : p true 2 4) (_x39 : ¬ p true 3 6) (_x40 : p true 4 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 5 6 := fun t => c801 h _x30 _x29 _x33 _x36 t _x40
  have h1 : ¬ p true 1 6 := fun t => c815 h t _x29 _x38 _x40 _x34 _x36
  have h2 : ¬ p true 4 6 := fun t => c799 h _x31 _x29 _x33 _x36 t _x40
  exact c1158 h _x22 _x23 _x24 _x25 h1 _x39 h2 h0
theorem c4812 (_x32 : ¬ p true 1 6) (_x36 : ¬ p true 2 6) (_x38 : p true 3 5) (_x22 : ¬ p true 0 1) (_x33 : p true 2 3) (_x31 : p true 1 5) (_x30 : p true 1 4) (_x24 : ¬ p true 0 3) (_x35 : p true 2 5) (_x39 : ¬ p true 3 6) (_x28 : p true 1 2) (_x40 : p true 4 5) (_x29 : p true 1 3) (_x26 : p true 0 5) : False := by
  have h0 : ¬ p true 0 2 := fun t => c83 h _x26 t _x33 _x29 _x30 _x40
  have h1 : ¬ p true 5 6 := fun t => c4442 h _x33 h0 _x24 _x36 _x39 _x30 _x22 _x32 _x28 t _x38 _x26
  exact c3637 h h0 _x22 _x33 _x39 _x40 _x30 _x31 _x32 _x29 h1 _x36 _x35 _x28
theorem c4813 (_x38 : p true 3 5) (_x33 : p true 2 3) (_x31 : p true 1 5) (_x30 : p true 1 4) (_x34 : p true 2 4) (_x35 : p true 2 5) (_x39 : ¬ p true 3 6) (_x28 : p true 1 2) (_x40 : p true 4 5) (_x29 : p true 1 3) (_x26 : p true 0 5) : False := by
  have h0 : ¬ p true 0 2 := fun t => c83 h _x26 t _x33 _x29 _x30 _x40
  have h1 : ¬ p true 0 4 := fun t => c137 h _x26 t _x34 _x33 _x29 _x31
  have h2 : ¬ p true 0 1 := fun t => c35 h _x26 t _x29 _x33 _x34 _x40
  have h3 : ¬ p true 0 3 := fun t => c107 h _x26 t _x29 _x28 _x34 _x40
  have h4 : ¬ p true 2 6 := fun t => c4811 h t _x38 h0 h1 h2 _x33 _x31 _x30 h3 _x34 _x39 _x40 _x29
  have h5 : p true 1 6 := Classical.byContradiction (fun t => c4812 h t h4 _x38 h2 _x33 _x31 _x30 h3 _x35 _x39 _x28 _x40 _x29 _x26)
  have h6 : ¬ p true 4 6 := fun t => c795 h h5 _x29 _x33 _x35 _x40 t
  have h7 : ¬ p true 5 6 := fun t => c791 h h5 _x29 _x33 _x34 _x40 t
  exact c3669 h h0 h2 _x39 _x40 _x30 _x33 _x34 h6 _x29 h7 h4 _x35 _x28
theorem c4814 (_x11 : p false 1 6) (_x31 : p true 1 5) (_x15 : p false 2 6) (_x34 : p true 2 4) (_x35 : p true 2 5) (_x19 : ¬ p false 4 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p true 3 6 := fun t => c4803 h t _x19 _x4 _x3 _x2 _x1
  have h1 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h0)
  have h2 : ¬ p true 3 4 := fun t => c4639 h t _x4 _x3 _x2 _x1
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h2)
  have h4 : ¬ p false 1 4 := fun t => c172 h _x2 _x1 t h3 h1 _x15
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c9 h h4 t)
  have h6 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h7 : p true 1 3 := Classical.byContradiction (fun t => c4738 h t _x4 _x3 _x2 _x1)
  have h8 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h9 : p true 0 5 := Classical.byContradiction (fun t => c5 h h8 t)
  have h10 : ¬ p false 1 2 := fun t => c4791 h t _x19 _x4 _x3 _x2 _x1
  have h11 : p true 1 2 := Classical.byContradiction (fun t => c7 h h10 t)
  have h12 : ¬ p true 0 3 := fun t => c107 h h9 t h7 h11 _x34 h6
  have h13 : p false 4 6 := Classical.byContradiction (fun t => c4786 h t _x19 _x4 _x3 _x2 _x1)
  have h14 : ¬ p false 2 3 := fun t => c188 h _x2 _x1 _x11 h13 h3 t
  have h15 : p true 2 3 := Classical.byContradiction (fun t => c12 h h14 t)
  have h16 : ¬ p true 0 1 := fun t => c35 h h9 t h7 h15 _x34 h6
  have h17 : ¬ p true 0 2 := fun t => c83 h h9 t h15 h7 h5 h6
  have h18 : ¬ p true 3 5 := fun t => c4813 h t h15 _x31 h5 _x34 _x35 h0 h11 h6 h7 h9
  have h19 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h18)
  have h20 : ¬ p false 5 6 := fun t => c666 h _x4 _x2 _x15 t h19 h3
  have h21 : p true 5 6 := Classical.byContradiction (fun t => c21 h h20 t)
  have h22 : ¬ p true 4 6 := fun t => c3713 h _x11 h3 h7 t h21 _x15 _x35 _x4 _x3 _x2 _x1
  have h23 : ¬ p true 1 6 := fun t => c791 h t h7 h15 _x34 h6 h21
  have h24 : ¬ p true 2 6 := fun t => c801 h h5 h7 h15 t h21 h6
  exact c3739 h h17 h16 h12 h0 h15 _x31 h5 h23 h7 h22 h24 _x35
theorem c4815 (_x34 : p true 2 4) (_x14 : ¬ p false 2 5) (_x19 : ¬ p false 4 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : ¬ p true 3 6 := fun t => c4803 h t _x19 _x4 _x3 _x2 _x1
  have h2 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h1)
  have h3 : ¬ p false 1 2 := fun t => c4791 h t _x19 _x4 _x3 _x2 _x1
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c4786 h t _x19 _x4 _x3 _x2 _x1)
  have h5 : ¬ p true 3 4 := fun t => c4639 h t _x4 _x3 _x2 _x1
  have h6 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h5)
  have h7 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h8 : p false 2 6 := Classical.byContradiction (fun t => c4809 h t _x34 _x14 _x19 _x4 _x3 _x2 _x1)
  have h9 : ¬ p false 1 3 := fun t => c160 h _x2 _x1 t h6 h4 h8
  have h10 : ¬ p false 1 4 := fun t => c172 h _x2 _x1 t h6 h2 h8
  have h11 : ¬ p false 1 5 := fun t => c4810 h t _x34 _x14 _x19 _x4 _x3 _x2 _x1
  have h12 : p true 1 5 := Classical.byContradiction (fun t => c10 h h11 t)
  have h13 : ¬ p false 1 6 := fun t => c4814 h t h12 h8 _x34 h0 _x19 _x4 _x3 _x2 _x1
  have h14 : p false 5 6 := Classical.byContradiction (fun t => c1314 h h3 h9 h10 h13 h7 _x14 _x19 t)
  have h15 : p false 3 5 := Classical.byContradiction (fun t => c1316 h h3 h9 h10 h13 h7 _x14 t _x19)
  exact c666 h _x4 _x2 h8 h14 h15 h6
theorem c4816 (_x10 : p false 1 5) (_x36 : p true 2 6) (_x14 : ¬ p false 2 5) (_x19 : ¬ p false 4 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p true 3 4 := fun t => c4639 h t _x4 _x3 _x2 _x1
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h0)
  have h2 : ¬ p true 3 6 := fun t => c4803 h t _x19 _x4 _x3 _x2 _x1
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h2)
  have h4 : ¬ p true 2 4 := fun t => c4815 h t _x14 _x19 _x4 _x3 _x2 _x1
  have h5 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h4)
  have h6 : ¬ p false 1 6 := fun t => c184 h _x2 _x1 t h3 h1 h5
  have h7 : p true 1 6 := Classical.byContradiction (fun t => c11 h h6 t)
  have h8 : p false 4 6 := Classical.byContradiction (fun t => c4786 h t _x19 _x4 _x3 _x2 _x1)
  have h9 : ¬ p false 1 3 := fun t => c164 h _x2 _x1 t h3 h8 h5
  have h10 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h11 : ¬ p false 1 2 := fun t => c4791 h t _x19 _x4 _x3 _x2 _x1
  have h12 : p true 1 2 := Classical.byContradiction (fun t => c7 h h11 t)
  have h13 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h14 : p true 1 3 := Classical.byContradiction (fun t => c4738 h t _x4 _x3 _x2 _x1)
  have h15 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h16 : ¬ p false 5 6 := fun t => c536 h _x3 _x1 _x10 t h8 h1
  have h17 : ¬ p false 3 5 := fun t => c528 h _x4 _x1 _x10 t h3 h8
  have h18 : p true 5 6 := Classical.byContradiction (fun t => c21 h h16 t)
  have h19 : p false 1 4 := Classical.byContradiction (fun t => c1314 h h11 h9 t h6 h15 _x14 _x19 h16)
  have h20 : p true 3 5 := Classical.byContradiction (fun t => c17 h h17 t)
  have h21 : ¬ p false 2 3 := fun t => c176 h _x2 _x1 h19 h8 h3 t
  have h22 : ¬ p true 4 6 := fun t => c785 h h14 h12 _x36 t h13 h20
  have h23 : p true 2 3 := Classical.byContradiction (fun t => c12 h h21 t)
  have h24 : p true 1 4 := Classical.byContradiction (fun t => c3557 h h22 t h12 h10 h0 h23 h7 h14 h18 h20 h4 _x36)
  exact c801 h h24 h14 h23 _x36 h18 h13
theorem c4817 (_x17 : ¬ p false 3 5) (_x36 : p true 2 6) (_x34 : ¬ p true 2 4) (_x14 : ¬ p false 2 5) (_x18 : p false 3 6) (_x7 : ¬ p false 1 2) (_x20 : p false 4 6) (_x19 : ¬ p false 4 5) (_x29 : p true 1 3) (_x37 : ¬ p true 3 4) (_x5 : ¬ p false 0 5) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h3 : ¬ p false 1 6 := fun t => c184 h _x2 _x1 t _x18 h1 h2
  have h4 : p true 1 6 := Classical.byContradiction (fun t => c11 h h3 t)
  have h5 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h6 : ¬ p true 0 3 := fun t => c353 h h5 t _x29 h4 _x36 h0
  have h7 : ¬ p false 1 3 := fun t => c164 h _x2 _x1 t _x18 _x20 h2
  have h8 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h9 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h10 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h11 : p false 1 4 := Classical.byContradiction (fun t => c1316 h _x7 h7 t h3 _x5 _x14 _x17 _x19)
  have h12 : ¬ p true 0 2 := fun t => c339 h h5 t _x36 h4 _x29 h10
  have h13 : ¬ p true 4 6 := fun t => c785 h _x29 h8 _x36 t h9 h10
  have h14 : ¬ p true 0 6 := fun t => c379 h t h5 h10 _x29 h8 _x36
  have h15 : ¬ p false 2 3 := fun t => c176 h _x2 _x1 h11 _x20 _x18 t
  have h16 : p true 2 3 := Classical.byContradiction (fun t => c12 h h15 t)
  have h17 : ¬ p true 0 1 := fun t => c299 h h5 t h4 _x36 h16 h10
  have h18 : ¬ p true 1 4 := fun t => c845 h h4 t h9 h10 h16 _x36
  exact c1055 h h17 h12 h6 h14 h18 _x34 _x37 h13
theorem c4818 (_x36 : p true 2 6) (_x14 : ¬ p false 2 5) (_x19 : ¬ p false 4 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p true 3 4 := fun t => c4639 h t _x4 _x3 _x2 _x1
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h0)
  have h2 : ¬ p true 3 6 := fun t => c4803 h t _x19 _x4 _x3 _x2 _x1
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h2)
  have h4 : ¬ p true 2 4 := fun t => c4815 h t _x14 _x19 _x4 _x3 _x2 _x1
  have h5 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h4)
  have h6 : ¬ p false 1 6 := fun t => c184 h _x2 _x1 t h3 h1 h5
  have h7 : p true 1 6 := Classical.byContradiction (fun t => c11 h h6 t)
  have h8 : p false 4 6 := Classical.byContradiction (fun t => c4786 h t _x19 _x4 _x3 _x2 _x1)
  have h9 : ¬ p false 1 3 := fun t => c164 h _x2 _x1 t h3 h8 h5
  have h10 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h11 : ¬ p false 1 2 := fun t => c4791 h t _x19 _x4 _x3 _x2 _x1
  have h12 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h13 : p true 1 3 := Classical.byContradiction (fun t => c4738 h t _x4 _x3 _x2 _x1)
  have h14 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h15 : p true 0 5 := Classical.byContradiction (fun t => c5 h h14 t)
  have h16 : ¬ p false 1 5 := fun t => c4816 h t _x36 _x14 _x19 _x4 _x3 _x2 _x1
  have h17 : p true 1 5 := Classical.byContradiction (fun t => c10 h h16 t)
  have h18 : p false 3 5 := Classical.byContradiction (fun t => c4817 h t _x36 h4 _x14 h3 h11 h8 _x19 h13 h0 h14 _x2 _x1)
  have h19 : ¬ p false 5 6 := fun t => c644 h _x3 _x2 h5 h8 t h18
  have h20 : p true 5 6 := Classical.byContradiction (fun t => c21 h h19 t)
  have h21 : p false 1 4 := Classical.byContradiction (fun t => c1314 h h11 h9 t h6 h14 _x14 _x19 h19)
  have h22 : ¬ p false 2 3 := fun t => c176 h _x2 _x1 h21 h8 h3 t
  have h23 : p true 2 3 := Classical.byContradiction (fun t => c12 h h22 t)
  have h24 : ¬ p true 4 6 := fun t => c795 h h7 h13 h23 h10 h12 t
  have h25 : ¬ p true 0 1 := fun t => c277 h h15 t h13 h23 _x36 h20
  have h26 : p true 1 4 := Classical.byContradiction (fun t => c3136 h h25 h0 h13 h7 h23 h4 t h20 h17 _x36 h24 h10)
  exact c801 h h26 h13 h23 _x36 h20 h12
theorem c4819 (_x14 : ¬ p false 2 5) (_x19 : ¬ p false 4 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p true 3 6 := fun t => c4803 h t _x19 _x4 _x3 _x2 _x1
  have h1 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h0)
  have h2 : ¬ p false 1 2 := fun t => c4791 h t _x19 _x4 _x3 _x2 _x1
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c4786 h t _x19 _x4 _x3 _x2 _x1)
  have h4 : ¬ p true 3 4 := fun t => c4639 h t _x4 _x3 _x2 _x1
  have h5 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h4)
  have h6 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h7 : ¬ p true 2 4 := fun t => c4815 h t _x14 _x19 _x4 _x3 _x2 _x1
  have h8 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h7)
  have h9 : ¬ p false 1 6 := fun t => c184 h _x2 _x1 t h1 h5 h8
  have h10 : ¬ p false 1 3 := fun t => c164 h _x2 _x1 t h1 h3 h8
  have h11 : ¬ p true 2 6 := fun t => c4818 h t _x14 _x19 _x4 _x3 _x2 _x1
  have h12 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h11)
  have h13 : ¬ p false 1 4 := fun t => c172 h _x2 _x1 t h5 h1 h12
  have h14 : p false 5 6 := Classical.byContradiction (fun t => c1314 h h2 h10 h13 h9 h6 _x14 _x19 t)
  have h15 : p false 3 5 := Classical.byContradiction (fun t => c1316 h h2 h10 h13 h9 h6 _x14 t _x19)
  exact c644 h _x3 _x2 h8 h3 h14 h15
theorem c4820 (_x15 : ¬ p false 2 6) (_x34 : p true 2 4) (_x19 : ¬ p false 4 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 4 6 := Classical.byContradiction (fun t => c4786 h t _x19 _x4 _x3 _x2 _x1)
  have h1 : ¬ p true 3 6 := fun t => c4803 h t _x19 _x4 _x3 _x2 _x1
  have h2 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h1)
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c4819 h t _x19 _x4 _x3 _x2 _x1)
  have h4 : ¬ p false 3 5 := fun t => c648 h _x4 _x2 h3 t h2 h0
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17 h h4 t)
  have h6 : ¬ p false 1 2 := fun t => c4791 h t _x19 _x4 _x3 _x2 _x1
  have h7 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h8 : p true 1 3 := Classical.byContradiction (fun t => c4738 h t _x4 _x3 _x2 _x1)
  have h9 : ¬ p true 3 4 := fun t => c4639 h t _x4 _x3 _x2 _x1
  have h10 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h9)
  have h11 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h12 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h13 : ¬ p false 1 5 := fun t => c4805 h t _x15 _x34 _x19 _x4 _x3 _x2 _x1
  have h14 : ¬ p true 1 6 := fun t => c815 h t h8 h5 h7 _x34 h12
  have h15 : ¬ p false 1 6 := fun t => c4806 h t h13 _x15 h2 h6 h0 _x19 h10 h11 _x4 _x2 _x1
  exact c11 h h15 h14
theorem c4821 (_x34 : p true 2 4) (_x19 : ¬ p false 4 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 4 6 := Classical.byContradiction (fun t => c4786 h t _x19 _x4 _x3 _x2 _x1)
  have h1 : ¬ p true 3 6 := fun t => c4803 h t _x19 _x4 _x3 _x2 _x1
  have h2 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h1)
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c4819 h t _x19 _x4 _x3 _x2 _x1)
  have h4 : ¬ p false 3 5 := fun t => c648 h _x4 _x2 h3 t h2 h0
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17 h h4 t)
  have h6 : ¬ p true 3 4 := fun t => c4639 h t _x4 _x3 _x2 _x1
  have h7 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h6)
  have h8 : ¬ p false 5 6 := fun t => c656 h _x3 _x2 h3 t h0 h7
  have h9 : p true 5 6 := Classical.byContradiction (fun t => c21 h h8 t)
  have h10 : ¬ p false 1 2 := fun t => c4791 h t _x19 _x4 _x3 _x2 _x1
  have h11 : p true 1 2 := Classical.byContradiction (fun t => c7 h h10 t)
  have h12 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h13 : p true 1 3 := Classical.byContradiction (fun t => c4738 h t _x4 _x3 _x2 _x1)
  have h14 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h15 : p true 0 5 := Classical.byContradiction (fun t => c5 h h14 t)
  have h16 : ¬ p true 0 3 := fun t => c107 h h15 t h13 h11 _x34 h12
  have h17 : p false 2 6 := Classical.byContradiction (fun t => c4820 h t _x34 _x19 _x4 _x3 _x2 _x1)
  have h18 : ¬ p false 1 3 := fun t => c160 h _x2 _x1 t h7 h0 h17
  have h19 : ¬ p false 1 4 := fun t => c172 h _x2 _x1 t h7 h2 h17
  have h20 : p true 1 4 := Classical.byContradiction (fun t => c9 h h19 t)
  have h21 : p false 1 6 := Classical.byContradiction (fun t => c1313 h h10 h18 h19 t h14 h4 _x19 h8)
  have h22 : ¬ p true 2 6 := fun t => c817 h h20 h13 h5 h9 t _x34
  have h23 : ¬ p true 0 2 := fun t => c91 h h15 t _x34 h20 h13 h5
  have h24 : ¬ p false 2 3 := fun t => c188 h _x2 _x1 h21 h0 h7 t
  have h25 : p true 2 3 := Classical.byContradiction (fun t => c12 h h24 t)
  have h26 : ¬ p true 0 1 := fun t => c35 h h15 t h13 h25 _x34 h12
  have h27 : ¬ p true 1 6 := fun t => c791 h t h13 h25 _x34 h12 h9
  exact c4442 h h25 h23 h16 h22 h1 h20 h26 h27 h11 h9 h5 h15
theorem c4822 (_x19 : ¬ p false 4 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c4738 h t _x4 _x3 _x2 _x1)
  have h1 : ¬ p true 3 4 := fun t => c4639 h t _x4 _x3 _x2 _x1
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h1)
  have h3 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h4 : p true 0 5 := Classical.byContradiction (fun t => c5 h h3 t)
  have h5 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c4786 h t _x19 _x4 _x3 _x2 _x1)
  have h7 : ¬ p false 1 2 := fun t => c4791 h t _x19 _x4 _x3 _x2 _x1
  have h8 : p true 1 2 := Classical.byContradiction (fun t => c7 h h7 t)
  have h9 : ¬ p true 3 6 := fun t => c4803 h t _x19 _x4 _x3 _x2 _x1
  have h10 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h9)
  have h11 : p false 2 5 := Classical.byContradiction (fun t => c4819 h t _x19 _x4 _x3 _x2 _x1)
  have h12 : ¬ p false 5 6 := fun t => c656 h _x3 _x2 h11 t h6 h2
  have h13 : ¬ p false 3 5 := fun t => c648 h _x4 _x2 h11 t h10 h6
  have h14 : p true 5 6 := Classical.byContradiction (fun t => c21 h h12 t)
  have h15 : p true 3 5 := Classical.byContradiction (fun t => c17 h h13 t)
  have h16 : ¬ p true 2 4 := fun t => c4821 h t _x19 _x4 _x3 _x2 _x1
  have h17 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h16)
  have h18 : ¬ p false 1 6 := fun t => c184 h _x2 _x1 t h10 h2 h17
  have h19 : ¬ p false 1 3 := fun t => c164 h _x2 _x1 t h10 h6 h17
  have h20 : p true 1 6 := Classical.byContradiction (fun t => c11 h h18 t)
  have h21 : p false 1 4 := Classical.byContradiction (fun t => c1313 h h7 h19 t h18 h3 h13 _x19 h12)
  have h22 : ¬ p false 2 6 := fun t => c172 h _x2 _x1 h21 h2 h10 t
  have h23 : ¬ p false 2 3 := fun t => c176 h _x2 _x1 h21 h6 h10 t
  have h24 : p true 2 6 := Classical.byContradiction (fun t => c15 h h22 t)
  have h25 : p true 2 3 := Classical.byContradiction (fun t => c12 h h23 t)
  have h26 : ¬ p true 0 3 := fun t => c349 h h4 t h0 h8 h24 h14
  have h27 : ¬ p true 4 6 := fun t => c785 h h0 h8 h24 t h5 h15
  have h28 : ¬ p true 0 6 := fun t => c379 h t h4 h15 h0 h8 h24
  have h29 : ¬ p true 0 2 := fun t => c339 h h4 t h24 h20 h0 h15
  have h30 : ¬ p true 0 1 := fun t => c277 h h4 t h0 h25 h24 h14
  have h31 : ¬ p true 1 4 := fun t => c801 h t h0 h25 h24 h14 h5
  exact c1055 h h30 h29 h26 h28 h31 h16 h1 h27
theorem c4823 (_x41 : p true 4 6) (_x15 : ¬ p false 2 6) (_x7 : p false 1 2) (_x34 : p true 2 4) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p true 3 4 := fun t => c4639 h t _x4 _x3 _x2 _x1
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h0)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c4822 h t _x4 _x3 _x2 _x1)
  have h3 : ¬ p false 1 5 := fun t => c80 h _x3 _x2 _x7 t h2 h1
  have h4 : p true 1 5 := Classical.byContradiction (fun t => c10 h h3 t)
  have h5 : ¬ p false 2 5 := fun t => c32 h _x3 _x1 _x7 t h2 h1
  have h6 : p true 2 5 := Classical.byContradiction (fun t => c14 h h5 t)
  have h7 : p true 1 3 := Classical.byContradiction (fun t => c4738 h t _x4 _x3 _x2 _x1)
  have h8 : ¬ p true 3 6 := fun t => c823 h h4 h7 t _x41 _x34 h6
  have h9 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h8)
  have h10 : ¬ p false 1 6 := fun t => c198 h _x4 _x2 _x7 t h9 h1
  have h11 : p true 1 6 := Classical.byContradiction (fun t => c11 h h10 t)
  have h12 : ¬ p false 3 5 := fun t => c4275 h _x7 h10 _x15 h1 h2 h5 t _x4 _x3 _x2 _x1
  have h13 : ¬ p true 3 5 := fun t => c811 h h11 h7 t h6 _x34 _x41
  exact c17 h h12 h13
theorem c4824 (_x18 : ¬ p false 3 6) (_x17 : ¬ p false 3 5) (_x11 : ¬ p false 1 6) (_x41 : ¬ p true 4 6) (_x15 : ¬ p false 2 6) (_x10 : ¬ p false 1 5) (_x14 : ¬ p false 2 5) (_x7 : p false 1 2) (_x34 : p true 2 4) (_x29 : p true 1 3) (_x37 : ¬ p true 3 4) (_x5 : ¬ p false 0 5) (_x1 : p false 0 1) : False := by
  have h0 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : ¬ p true 4 5 := fun t => c815 h h0 _x29 h2 t _x34 h1
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h5 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h6 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h7 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h8 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h9 : p false 0 6 := Classical.byContradiction (fun t => c1886 h _x5 _x10 _x14 _x17 t _x11 _x15 _x18)
  have h10 : ¬ p true 1 4 := fun t => c833 h h5 t _x34 h1 h8 h2
  have h11 : ¬ p false 2 3 := fun t => c142 h h9 _x1 _x7 t h7 h4
  have h12 : ¬ p true 2 3 := fun t => c3374 h t _x37 h6 h5 h8 h10 h3 _x41 h2 _x29 h0 h1
  exact c12 h h11 h12
theorem c4825 (_x15 : ¬ p false 2 6) (_x7 : p false 1 2) (_x34 : p true 2 4) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p true 3 4 := fun t => c4639 h t _x4 _x3 _x2 _x1
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h0)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c4822 h t _x4 _x3 _x2 _x1)
  have h3 : ¬ p false 1 5 := fun t => c80 h _x3 _x2 _x7 t h2 h1
  have h4 : ¬ p false 2 5 := fun t => c32 h _x3 _x1 _x7 t h2 h1
  have h5 : p true 1 3 := Classical.byContradiction (fun t => c4738 h t _x4 _x3 _x2 _x1)
  have h6 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h7 : ¬ p true 4 6 := fun t => c4823 h t _x15 _x7 _x34 _x4 _x3 _x2 _x1
  have h8 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h7)
  have h9 : ¬ p false 1 6 := fun t => c200 h _x3 _x2 _x7 t h8 h1
  have h10 : ¬ p false 1 3 := fun t => c4726 h _x7 _x15 h8 h4 h2 t h1 h6 _x4 _x3 _x2
  have h11 : ¬ p false 3 5 := fun t => c4275 h _x7 h9 _x15 h1 h2 h4 t _x4 _x3 _x2 _x1
  have h12 : p false 3 6 := Classical.byContradiction (fun t => c4824 h t h11 h9 h7 _x15 h3 h4 _x7 _x34 h5 h0 h6 _x1)
  have h13 : ¬ p false 2 4 := fun t => c148 h _x3 _x1 _x7 t h8 h12
  have h14 : ¬ p false 2 3 := fun t => c144 h _x4 _x1 _x7 t h12 h8
  have h15 : ¬ p false 1 4 := fun t => c196 h _x3 _x2 _x7 t h8 h12
  exact c1162 h h10 h15 h3 h9 h14 h13 h4 _x15
theorem c4826 (_x7 : p false 1 2) (_x34 : p true 2 4) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c4822 h t _x4 _x3 _x2 _x1)
  have h1 : p true 1 3 := Classical.byContradiction (fun t => c4738 h t _x4 _x3 _x2 _x1)
  have h2 : ¬ p true 3 4 := fun t => c4639 h t _x4 _x3 _x2 _x1
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h2)
  have h4 : ¬ p false 2 5 := fun t => c32 h _x3 _x1 _x7 t h0 h3
  have h5 : ¬ p false 1 5 := fun t => c80 h _x3 _x2 _x7 t h0 h3
  have h6 : p true 2 5 := Classical.byContradiction (fun t => c14 h h4 t)
  have h7 : p true 1 5 := Classical.byContradiction (fun t => c10 h h5 t)
  have h8 : p false 2 6 := Classical.byContradiction (fun t => c4825 h t _x7 _x34 _x4 _x3 _x2 _x1)
  have h9 : ¬ p false 4 6 := fun t => c152 h _x3 _x1 _x7 h8 t h3
  have h10 : ¬ p false 3 6 := fun t => c150 h _x4 _x1 _x7 h8 t h3
  have h11 : p true 4 6 := Classical.byContradiction (fun t => c20 h h9 t)
  have h12 : p true 3 6 := Classical.byContradiction (fun t => c18 h h10 t)
  exact c823 h h7 h1 h12 h11 _x34 h6
theorem c4827 (_x35 : p true 2 5) (_x39 : p true 3 6) (_x17 : p false 3 5) (_x11 : p false 1 6) (_x41 : p true 4 6) (_x28 : p true 1 2) (_x34 : p true 2 4) (_x29 : p true 1 3) (_x16 : p false 3 4) (_x26 : p true 0 5) (_x4 : p false 0 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c823 h t _x29 _x39 _x41 _x34 _x35
  have h1 : ¬ p true 0 6 := fun t => c375 h t _x26 _x35 _x28 _x29 _x39
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h0)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h1)
  exact c598 h h3 _x4 _x16 _x17 h2 _x11
theorem c4828 (_x11 : p false 1 6) (_x20 : ¬ p false 4 6) (_x15 : ¬ p false 2 6) (_x34 : p true 2 4) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h1 : ¬ p false 1 2 := fun t => c4826 h t _x34 _x4 _x3 _x2 _x1
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h h1 t)
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c4822 h t _x4 _x3 _x2 _x1)
  have h4 : p true 1 3 := Classical.byContradiction (fun t => c4738 h t _x4 _x3 _x2 _x1)
  have h5 : ¬ p true 3 4 := fun t => c4639 h t _x4 _x3 _x2 _x1
  have h6 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h5)
  have h7 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h8 : p true 0 5 := Classical.byContradiction (fun t => c5 h h7 t)
  have h9 : ¬ p false 5 6 := fun t => c548 h _x3 _x1 _x11 t h3 h6
  have h10 : p true 5 6 := Classical.byContradiction (fun t => c21 h h9 t)
  have h11 : ¬ p true 3 5 := fun t => c765 h h4 h2 _x34 h0 h10 t
  have h12 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h11)
  have h13 : ¬ p false 3 6 := fun t => c540 h _x4 _x1 _x11 t h12 h3
  have h14 : p true 3 6 := Classical.byContradiction (fun t => c18 h h13 t)
  have h15 : ¬ p true 4 5 := fun t => c761 h h4 h2 _x34 t h10 h14
  have h16 : ¬ p true 2 5 := fun t => c4827 h t h14 h12 _x11 h0 h2 _x34 h4 h6 h8 _x4
  have h17 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h16)
  have h18 : ¬ p false 1 3 := fun t => c40 h _x2 _x1 t h6 h3 h17
  have h19 : ¬ p false 1 4 := fun t => c52 h _x2 _x1 t h6 h12 h17
  have h20 : p false 0 6 := Classical.byContradiction (fun t => c4342 h h13 h18 h15 _x34 h19 h1 h6 _x20 h11 h10 t _x4 _x2 _x1)
  have h21 : p false 1 5 := Classical.byContradiction (fun t => c1362 h h1 h18 h19 t _x15 h13 _x20 h9)
  exact c566 h h20 _x3 h6 h3 h21 _x11
theorem c4829 (_x18 : ¬ p false 3 6) (_x14 : ¬ p false 2 5) (_x11 : ¬ p false 1 6) (_x20 : ¬ p false 4 6) (_x34 : p true 2 4) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h1 : p true 1 3 := Classical.byContradiction (fun t => c4738 h t _x4 _x3 _x2 _x1)
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h4 : ¬ p true 3 5 := fun t => c811 h h0 h1 t h3 _x34 h2
  have h5 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h4)
  have h6 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h7 : p true 0 5 := Classical.byContradiction (fun t => c5 h h6 t)
  have h8 : ¬ p false 1 2 := fun t => c4826 h t _x34 _x4 _x3 _x2 _x1
  have h9 : p true 1 2 := Classical.byContradiction (fun t => c7 h h8 t)
  have h10 : ¬ p true 0 4 := fun t => c487 h h7 t h2 h0 h9 h3
  have h11 : ¬ p true 0 1 := fun t => c423 h h7 t h0 h2 _x34 h3
  have h12 : p false 4 5 := Classical.byContradiction (fun t => c4822 h t _x4 _x3 _x2 _x1)
  have h13 : ¬ p true 3 4 := fun t => c4639 h t _x4 _x3 _x2 _x1
  have h14 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h13)
  have h15 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h16 : ¬ p true 4 5 := fun t => c773 h h1 h9 h3 t h2 h15
  have h17 : ¬ p true 1 5 := fun t => c823 h t h1 h15 h2 _x34 h3
  have h18 : ¬ p true 0 6 := fun t => c375 h t h7 h3 h9 h1 h15
  have h19 : p true 5 6 := Classical.byContradiction (fun t => c3110 h h18 h11 h10 h0 t h4 h17 _x34 h16 h2 h1)
  have h20 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h17)
  have h21 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h18)
  have h22 : ¬ p true 1 4 := fun t => c825 h t h1 h15 h19 h3 _x34
  have h23 : ¬ p false 2 3 := fun t => c68 h _x2 _x1 h20 h12 h14 t
  have h24 : ¬ p false 2 4 := fun t => c64 h _x2 _x1 h20 h5 h14 t
  have h25 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h22)
  have h26 : p false 5 6 := Classical.byContradiction (fun t => c1562 h h8 h23 h24 _x14 _x11 _x18 _x20 t)
  exact c562 h h21 _x3 h14 h25 h20 h26
theorem c4830 (_x39 : p true 3 6) (_x18 : p false 3 6) (_x35 : p true 2 5) (_x41 : p true 4 6) (_x28 : p true 1 2) (_x34 : p true 2 4) (_x19 : p false 4 5) (_x29 : p true 1 3) (_x16 : p false 3 4) (_x26 : p true 0 5) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p true 1 5 := fun t => c823 h t _x29 _x39 _x41 _x34 _x35
  have h1 : ¬ p true 0 6 := fun t => c375 h t _x26 _x35 _x28 _x29 _x39
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h0)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h1)
  exact c530 h h3 _x1 h2 _x19 _x16 _x18
theorem c4831 (_x10 : p false 1 5) (_x18 : p false 3 6) (_x17 : p false 3 5) (_x14 : ¬ p false 2 5) (_x11 : ¬ p false 1 6) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x19 : p false 4 5) (_x16 : p false 3 4) (_x4 : p false 0 4) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 2 3 := fun t => c68 h _x2 _x1 _x10 _x19 _x16 t
  have h1 : ¬ p false 5 6 := fun t => c534 h _x4 _x1 _x10 t _x18 _x16
  have h2 : ¬ p false 2 4 := fun t => c64 h _x2 _x1 _x10 _x17 _x16 t
  have h3 : ¬ p false 0 6 := fun t => c530 h t _x1 _x10 _x19 _x16 _x18
  exact c1564 h _x7 h0 h2 _x14 h3 _x11 _x20 h1
theorem c4832 (_x14 : ¬ p false 2 5) (_x11 : ¬ p false 1 6) (_x20 : ¬ p false 4 6) (_x36 : p true 2 6) (_x34 : p true 2 4) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h2 : ¬ p false 1 2 := fun t => c4826 h t _x34 _x4 _x3 _x2 _x1
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h h2 t)
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c4822 h t _x4 _x3 _x2 _x1)
  have h5 : p true 1 3 := Classical.byContradiction (fun t => c4738 h t _x4 _x3 _x2 _x1)
  have h6 : ¬ p true 3 4 := fun t => c4639 h t _x4 _x3 _x2 _x1
  have h7 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h6)
  have h8 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h9 : p true 0 5 := Classical.byContradiction (fun t => c5 h h8 t)
  have h10 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h11 : ¬ p true 3 5 := fun t => c811 h h0 h5 t h10 _x34 h1
  have h12 : ¬ p true 0 1 := fun t => c423 h h9 t h0 h1 _x34 h10
  have h13 : ¬ p true 0 4 := fun t => c487 h h9 t h1 h0 h3 h10
  have h14 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h11)
  have h15 : p false 3 6 := Classical.byContradiction (fun t => c4829 h t _x14 _x11 _x20 _x34 _x4 _x3 _x2 _x1)
  have h16 : ¬ p true 3 6 := fun t => c4830 h t h15 h10 h1 h3 _x34 h4 h5 h7 h9 _x1
  have h17 : ¬ p false 1 5 := fun t => c4831 h t h15 h14 _x14 _x11 _x20 h2 h4 h7 _x4 _x2 _x1
  have h18 : p true 1 5 := Classical.byContradiction (fun t => c10 h h17 t)
  have h19 : ¬ p true 0 6 := fun t => c491 h t h9 h18 h3 _x34 h1
  have h20 : ¬ p true 0 2 := fun t => c449 h h9 t _x34 h1 h0 h18
  have h21 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h19)
  have h22 : p true 2 3 := Classical.byContradiction (fun t => c1002 h h12 h20 h13 h19 t h6 h11 h16)
  have h23 : ¬ p false 1 4 := fun t => c518 h h21 _x1 t h4 h14 h15
  have h24 : ¬ p true 5 6 := fun t => c793 h h18 h5 h22 _x34 h1 t
  exact c3389 h h1 h6 h23 h11 h5 h24 h0 _x34 _x36 h10 h3 h21 _x4 _x2 _x1
theorem c4833 (_x38 : p true 3 5) (_x40 : ¬ p true 4 5) (_x30 : p true 1 4) (_x39 : p true 3 6) (_x41 : p true 4 6) (_x36 : p true 2 6) (_x28 : p true 1 2) (_x34 : p true 2 4) (_x29 : p true 1 3) (_x26 : p true 0 5) : False := by
  have h0 : ¬ p true 1 5 := fun t => c763 h t _x28 _x34 _x41 _x39 _x38
  have h1 : ¬ p true 2 5 := fun t => c769 h _x30 _x28 t _x38 _x39 _x41
  have h2 : ¬ p true 0 4 := fun t => c135 h _x26 t _x34 _x28 _x29 _x38
  have h3 : ¬ p true 5 6 := fun t => c765 h _x29 _x28 _x34 _x41 t _x38
  have h4 : ¬ p true 0 6 := fun t => c615 h t _x26 _x38 _x29 _x30 _x41
  have h5 : ¬ p true 0 2 := fun t => c643 h _x26 t _x34 _x41 _x39 _x38
  have h6 : ¬ p true 0 1 := fun t => c271 h _x26 t _x28 _x36 _x39 _x38
  have h7 : ¬ p true 0 3 := fun t => c3760 h t h5 h6 h0 _x40 _x36 _x39 _x29 _x34 _x30 h3 h1 _x28
  exact c1089 h h5 h7 h2 h4 h0 h1 _x40 h3
theorem c4834 (_x35 : p true 2 5) (_x38 : ¬ p true 3 5) (_x40 : ¬ p true 4 5) (_x30 : p true 1 4) (_x39 : p true 3 6) (_x32 : p true 1 6) (_x41 : p true 4 6) (_x28 : p true 1 2) (_x34 : p true 2 4) (_x29 : p true 1 3) (_x26 : p true 0 5) : False := by
  have h0 : ¬ p true 0 1 := fun t => c423 h _x26 t _x32 _x41 _x34 _x35
  have h1 : ¬ p true 0 4 := fun t => c487 h _x26 t _x41 _x32 _x28 _x35
  have h2 : ¬ p true 1 5 := fun t => c823 h t _x29 _x39 _x41 _x34 _x35
  have h3 : ¬ p true 0 6 := fun t => c375 h t _x26 _x35 _x28 _x29 _x39
  have h4 : ¬ p true 5 6 := fun t => c825 h _x30 _x29 _x39 t _x35 _x34
  exact c3110 h h3 h0 h1 _x32 h4 _x38 h2 _x34 _x40 _x41 _x29
theorem c4835 (_x10 : p false 1 5) (_x30 : p true 1 4) (_x39 : p true 3 6) (_x32 : p true 1 6) (_x41 : p true 4 6) (_x36 : p true 2 6) (_x34 : p true 2 4) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 1 2 := fun t => c4826 h t _x34 _x4 _x3 _x2 _x1
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h h0 t)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c4822 h t _x4 _x3 _x2 _x1)
  have h3 : p true 1 3 := Classical.byContradiction (fun t => c4738 h t _x4 _x3 _x2 _x1)
  have h4 : ¬ p true 3 4 := fun t => c4639 h t _x4 _x3 _x2 _x1
  have h5 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h4)
  have h6 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h7 : p true 0 5 := Classical.byContradiction (fun t => c5 h h6 t)
  have h8 : ¬ p false 2 3 := fun t => c68 h _x2 _x1 _x10 h2 h5 t
  have h9 : ¬ p true 4 5 := fun t => c4772 h _x39 _x10 h0 _x41 t _x4 _x3 _x2 _x1
  have h10 : p true 2 3 := Classical.byContradiction (fun t => c12 h h8 t)
  have h11 : ¬ p true 3 5 := fun t => c4833 h t h9 _x30 _x39 _x41 _x36 h1 _x34 h3 h7
  have h12 : ¬ p true 2 5 := fun t => c4834 h t h11 h9 _x30 _x39 _x32 _x41 h1 _x34 h3 h7
  have h13 : p true 5 6 := Classical.byContradiction (fun t => c3812 h _x36 _x39 h1 _x34 h10 _x30 h3 _x32 _x41 t h12)
  have h14 : p true 1 5 := Classical.byContradiction (fun t => c3911 h t h5 h9 h3 _x34 _x39 _x30 h11 _x32 _x41 h12 h1 _x2 _x1)
  exact c793 h h14 h3 h10 _x34 _x41 h13
theorem c4836 (_x18 : ¬ p false 3 6) (_x20 : ¬ p false 4 6) (_x15 : ¬ p false 2 6) (_x34 : p true 2 4) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c4822 h t _x4 _x3 _x2 _x1)
  have h1 : ¬ p true 3 4 := fun t => c4639 h t _x4 _x3 _x2 _x1
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h1)
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h4 : ¬ p false 1 6 := fun t => c4828 h t _x20 _x15 _x34 _x4 _x3 _x2 _x1
  have h5 : p false 2 5 := Classical.byContradiction (fun t => c4832 h t h4 _x20 h3 _x34 _x4 _x3 _x2 _x1)
  have h6 : ¬ p false 1 3 := fun t => c40 h _x2 _x1 t h2 h0 h5
  have h7 : p true 1 6 := Classical.byContradiction (fun t => c11 h h4 t)
  have h8 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h9 : ¬ p false 1 2 := fun t => c4826 h t _x34 _x4 _x3 _x2 _x1
  have h10 : p true 1 2 := Classical.byContradiction (fun t => c7 h h9 t)
  have h11 : p true 1 3 := Classical.byContradiction (fun t => c4738 h t _x4 _x3 _x2 _x1)
  have h12 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h13 : ¬ p false 1 4 := fun t => c3804 h h2 h12 _x34 t h8 h5 h10 _x3 _x2 _x1
  have h14 : p true 1 4 := Classical.byContradiction (fun t => c9 h h13 t)
  have h15 : ¬ p false 1 5 := fun t => c4835 h t h14 h12 h7 h8 h3 _x34 _x4 _x3 _x2 _x1
  have h16 : p true 1 5 := Classical.byContradiction (fun t => c10 h h15 t)
  have h17 : p false 0 6 := Classical.byContradiction (fun t => c1366 h h9 h6 h13 h15 t _x15 _x18 _x20)
  have h18 : p false 5 6 := Classical.byContradiction (fun t => c1362 h h9 h6 h13 h15 _x15 _x18 _x20 t)
  have h19 : ¬ p true 2 5 := fun t => c823 h h16 h11 h12 h8 _x34 t
  have h20 : p true 5 6 := Classical.byContradiction (fun t => c3860 h t h19 h9 h17 _x4 _x3 _x2 _x1)
  have h21 : ¬ p false 2 3 := fun t => c714 h h17 _x4 h2 t h5 h18
  have h22 : ¬ p true 2 3 := fun t => c793 h h16 h11 t _x34 h8 h20
  exact c12 h h21 h22
theorem c4837 (_x20 : ¬ p false 4 6) (_x15 : ¬ p false 2 6) (_x34 : p true 2 4) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h1 : ¬ p false 1 2 := fun t => c4826 h t _x34 _x4 _x3 _x2 _x1
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h h1 t)
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c4822 h t _x4 _x3 _x2 _x1)
  have h4 : p true 1 3 := Classical.byContradiction (fun t => c4738 h t _x4 _x3 _x2 _x1)
  have h5 : ¬ p true 3 4 := fun t => c4639 h t _x4 _x3 _x2 _x1
  have h6 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h5)
  have h7 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h8 : p true 0 5 := Classical.byContradiction (fun t => c5 h h7 t)
  have h9 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h10 : ¬ p false 1 6 := fun t => c4828 h t _x20 _x15 _x34 _x4 _x3 _x2 _x1
  have h11 : p true 1 6 := Classical.byContradiction (fun t => c11 h h10 t)
  have h12 : p false 2 5 := Classical.byContradiction (fun t => c4832 h t h10 _x20 h0 _x34 _x4 _x3 _x2 _x1)
  have h13 : p false 3 6 := Classical.byContradiction (fun t => c4836 h t _x20 _x15 _x34 _x4 _x3 _x2 _x1)
  have h14 : ¬ p false 0 6 := fun t => c650 h t _x2 h12 h3 h6 h13
  have h15 : p true 0 6 := Classical.byContradiction (fun t => c6 h h14 t)
  have h16 : ¬ p true 4 5 := fun t => c501 h h15 h8 t _x34 h2 h11
  have h17 : ¬ p true 1 5 := fun t => c491 h h15 h8 t h2 _x34 h9
  have h18 : ¬ p true 3 5 := fun t => c379 h h15 h8 t h4 h2 h0
  have h19 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h17)
  have h20 : ¬ p false 2 3 := fun t => c68 h _x2 _x1 h19 h3 h6 t
  have h21 : ¬ p false 1 4 := fun t => c100 h _x3 _x2 h12 h19 t h6
  have h22 : p true 2 3 := Classical.byContradiction (fun t => c12 h h20 t)
  have h23 : p true 1 4 := Classical.byContradiction (fun t => c9 h h21 t)
  have h24 : ¬ p true 2 5 := fun t => c377 h h15 h8 t h22 h4 h11
  exact c4326 h h0 h17 h22 h23 h24 h16 h4 _x34 h9 h18 h15
theorem c4838 (_x10 : p false 1 5) (_x22 : ¬ p true 0 1) (_x39 : p true 3 6) (_x35 : p true 2 5) (_x20 : p false 4 6) (_x34 : p true 2 4) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c5 h h0 t)
  have h2 : p true 1 3 := Classical.byContradiction (fun t => c4738 h t _x4 _x3 _x2 _x1)
  have h3 : ¬ p false 1 2 := fun t => c4826 h t _x34 _x4 _x3 _x2 _x1
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h h3 t)
  have h5 : ¬ p true 0 6 := fun t => c375 h t h1 _x35 h4 h2 _x39
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h5)
  have h7 : p false 4 5 := Classical.byContradiction (fun t => c4822 h t _x4 _x3 _x2 _x1)
  have h8 : ¬ p true 3 4 := fun t => c4639 h t _x4 _x3 _x2 _x1
  have h9 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h8)
  have h10 : ¬ p false 2 3 := fun t => c68 h _x2 _x1 _x10 h7 h9 t
  have h11 : ¬ p false 5 6 := fun t => c536 h _x3 _x1 _x10 t _x20 h9
  have h12 : ¬ p false 1 6 := fun t => c566 h h6 _x3 h9 h7 _x10 t
  have h13 : ¬ p false 3 5 := fun t => c526 h h6 _x1 _x10 t h9 _x20
  have h14 : p true 2 3 := Classical.byContradiction (fun t => c12 h h10 t)
  have h15 : p true 5 6 := Classical.byContradiction (fun t => c21 h h11 t)
  have h16 : p true 1 6 := Classical.byContradiction (fun t => c11 h h12 t)
  have h17 : p true 3 5 := Classical.byContradiction (fun t => c17 h h13 t)
  have h18 : ¬ p true 0 2 := fun t => c325 h h1 t h14 h2 h16 h15
  have h19 : ¬ p true 4 5 := fun t => c791 h h16 h2 h14 _x34 t h15
  have h20 : ¬ p true 1 4 := fun t => c825 h t h2 _x39 h15 _x35 _x34
  have h21 : ¬ p true 4 6 := fun t => c811 h h16 h2 h17 _x35 _x34 t
  exact c3404 h h5 h18 _x22 h14 h20 h19 h21 h8 h15 h16 h4
theorem c4839 (_x39 : p true 3 6) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) (_x34 : p true 2 4) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c4837 h t _x15 _x34 _x4 _x3 _x2 _x1)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h3 : ¬ p false 1 2 := fun t => c4826 h t _x34 _x4 _x3 _x2 _x1
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h h3 t)
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c4822 h t _x4 _x3 _x2 _x1)
  have h6 : p true 1 3 := Classical.byContradiction (fun t => c4738 h t _x4 _x3 _x2 _x1)
  have h7 : ¬ p true 3 4 := fun t => c4639 h t _x4 _x3 _x2 _x1
  have h8 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h7)
  have h9 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h10 : p true 0 5 := Classical.byContradiction (fun t => c5 h h9 t)
  have h11 : ¬ p true 0 6 := fun t => c375 h t h10 h0 h4 h6 _x39
  have h12 : ¬ p true 0 1 := fun t => c283 h h10 t h6 _x39 h2 h0
  have h13 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h11)
  have h14 : ¬ p false 1 5 := fun t => c4838 h t h12 _x39 h0 h1 _x34 _x4 _x3 _x2 _x1
  have h15 : p true 1 5 := Classical.byContradiction (fun t => c10 h h14 t)
  have h16 : ¬ p true 4 6 := fun t => c823 h h15 h6 _x39 t _x34 h0
  have h17 : ¬ p true 0 2 := fun t => c343 h h10 t h2 _x39 h6 h15
  have h18 : ¬ p true 4 5 := fun t => c819 h h15 h6 _x39 h2 _x34 t
  have h19 : ¬ p true 0 3 := fun t => c369 h h10 t _x39 h2 h4 h15
  have h20 : p true 1 4 := Classical.byContradiction (fun t => c1053 h h12 h17 h19 h11 t h7 h18 h16)
  have h21 : ¬ p true 5 6 := fun t => c825 h h20 h6 _x39 t h0 _x34
  have h22 : ¬ p true 3 5 := fun t => c833 h h15 h20 _x34 h2 _x39 t
  have h23 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h21)
  have h24 : p true 1 6 := Classical.byContradiction (fun t => c3348 h h21 h22 h6 t _x34 h2 h0 h3 _x4 _x3 _x2 _x1)
  have h25 : ¬ p false 1 4 := fun t => c3380 h t h22 h6 h21 h24 _x34 h2 h0 h4 h13 _x3 _x2 _x1
  have h26 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h22)
  have h27 : ¬ p false 1 3 := fun t => c502 h h13 _x1 t h8 h5 h23
  have h28 : ¬ p false 2 3 := fun t => c622 h h13 _x2 t h8 h5 h23
  have h29 : ¬ p false 2 4 := fun t => c634 h h13 _x2 t h8 h26 h23
  exact c4448 h h5 h14 h28 h29 h25 h27 h26 h1 _x14 _x3 _x2 _x1
theorem c4840 (_x11 : p false 1 6) (_x18 : p false 3 6) (_x20 : p false 4 6) (_x15 : ¬ p false 2 6) (_x7 : ¬ p false 1 2) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c4822 h t _x4 _x3 _x2 _x1)
  have h1 : ¬ p false 1 5 := fun t => c532 h _x3 _x1 t h0 _x20 _x18
  have h2 : ¬ p true 3 4 := fun t => c4639 h t _x4 _x3 _x2 _x1
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h2)
  have h4 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h5 : ¬ p false 5 6 := fun t => c548 h _x3 _x1 _x11 t h0 h3
  have h6 : ¬ p false 2 3 := fun t => c188 h _x2 _x1 _x11 _x20 h3 t
  have h7 : ¬ p false 3 5 := fun t => c544 h _x3 _x1 _x11 _x20 h0 t
  have h8 : ¬ p false 2 4 := fun t => c184 h _x2 _x1 _x11 _x18 h3 t
  exact c1515 h _x7 h6 h8 _x15 h4 h1 h7 h5
theorem c4841 (_x41 : p true 4 6) (_x32 : p true 1 6) (_x18 : p false 3 6) (_x14 : ¬ p false 2 5) (_x20 : p false 4 6) (_x34 : p true 2 4) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c4822 h t _x4 _x3 _x2 _x1)
  have h1 : ¬ p false 1 5 := fun t => c532 h _x3 _x1 t h0 _x20 _x18
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c10 h h1 t)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h4 : ¬ p false 1 2 := fun t => c4826 h t _x34 _x4 _x3 _x2 _x1
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h h4 t)
  have h6 : p true 1 3 := Classical.byContradiction (fun t => c4738 h t _x4 _x3 _x2 _x1)
  have h7 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h8 : p true 0 5 := Classical.byContradiction (fun t => c5 h h7 t)
  have h9 : ¬ p true 0 6 := fun t => c491 h t h8 h2 h5 _x34 _x41
  have h10 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h9)
  have h11 : ¬ p true 3 5 := fun t => c811 h _x32 h6 t h3 _x34 _x41
  have h12 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h11)
  have h13 : ¬ p false 2 3 := fun t => c626 h h10 _x2 t h12 h0 _x20
  have h14 : ¬ p false 1 3 := fun t => c506 h h10 _x1 t h12 h0 _x20
  have h15 : ¬ p false 2 4 := fun t => c638 h h10 _x2 t h0 h12 _x18
  have h16 : ¬ p false 1 4 := fun t => c518 h h10 _x1 t h0 h12 _x18
  exact c4448 h h0 h1 h13 h15 h16 h14 h12 _x20 _x14 _x3 _x2 _x1
theorem c4842 (_x12 : ¬ p false 2 3) (_x38 : p true 3 5) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) (_x34 : p true 2 4) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c4738 h t _x4 _x3 _x2 _x1)
  have h1 : ¬ p false 1 2 := fun t => c4826 h t _x34 _x4 _x3 _x2 _x1
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h h1 t)
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h4 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h5 : p true 0 5 := Classical.byContradiction (fun t => c5 h h4 t)
  have h6 : ¬ p true 0 6 := fun t => c379 h t h5 _x38 h0 h2 h3
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c4837 h t _x15 _x34 _x4 _x3 _x2 _x1)
  have h8 : ¬ p true 3 6 := fun t => c4839 h t _x14 _x15 _x34 _x4 _x3 _x2 _x1
  have h9 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h8)
  have h10 : ¬ p false 1 6 := fun t => c4840 h t h9 h7 _x15 h1 _x4 _x3 _x2 _x1
  have h11 : p true 1 6 := Classical.byContradiction (fun t => c11 h h10 t)
  have h12 : ¬ p true 0 2 := fun t => c339 h h5 t h3 h11 h0 _x38
  have h13 : ¬ p true 4 5 := fun t => c815 h h11 h0 _x38 t _x34 h3
  have h14 : ¬ p true 4 6 := fun t => c4841 h t h11 h9 _x14 h7 _x34 _x4 _x3 _x2 _x1
  have h15 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h16 : ¬ p true 0 3 := fun t => c353 h h5 t h0 h11 h3 h15
  have h17 : p false 4 5 := Classical.byContradiction (fun t => c4822 h t _x4 _x3 _x2 _x1)
  have h18 : ¬ p false 1 5 := fun t => c532 h _x3 _x1 t h17 h7 h9
  have h19 : ¬ p true 3 4 := fun t => c4639 h t _x4 _x3 _x2 _x1
  have h20 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h21 : ¬ p true 0 1 := fun t => c299 h h5 t h11 h3 h20 _x38
  have h22 : p true 1 4 := Classical.byContradiction (fun t => c1053 h h21 h12 h16 h6 t h19 h13 h14)
  have h23 : ¬ p true 5 6 := fun t => c827 h h11 h22 _x34 h20 _x38 t
  have h24 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h23)
  have h25 : ¬ p false 2 4 := fun t => c640 h _x3 _x2 t h17 h24 h9
  have h26 : ¬ p false 1 3 := fun t => c512 h _x4 _x1 t h9 h24 h17
  have h27 : ¬ p false 1 4 := fun t => c520 h _x3 _x1 t h17 h24 h9
  exact c1162 h h26 h27 h18 h10 _x12 h25 _x14 _x15
theorem c4843 (_x38 : p true 3 5) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) (_x34 : p true 2 4) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p true 3 6 := fun t => c4839 h t _x14 _x15 _x34 _x4 _x3 _x2 _x1
  have h1 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h0)
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c4837 h t _x15 _x34 _x4 _x3 _x2 _x1)
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c4822 h t _x4 _x3 _x2 _x1)
  have h5 : p true 1 3 := Classical.byContradiction (fun t => c4738 h t _x4 _x3 _x2 _x1)
  have h6 : p false 2 3 := Classical.byContradiction (fun t => c4842 h t _x38 _x14 _x15 _x34 _x4 _x3 _x2 _x1)
  have h7 : ¬ p false 5 6 := fun t => c632 h _x4 _x2 h6 h1 t h4
  have h8 : ¬ p false 1 4 := fun t => c176 h _x2 _x1 t h2 h1 h6
  have h9 : p true 5 6 := Classical.byContradiction (fun t => c21 h h7 t)
  have h10 : p true 1 4 := Classical.byContradiction (fun t => c9 h h8 t)
  exact c817 h h10 h5 _x38 h9 h3 _x34
theorem c4844 (_x12 : ¬ p false 2 3) (_x17 : p false 3 5) (_x18 : p false 3 6) (_x14 : ¬ p false 2 5) (_x20 : p false 4 6) (_x36 : p true 2 6) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c4822 h t _x4 _x3 _x2 _x1)
  have h1 : ¬ p false 1 5 := fun t => c532 h _x3 _x1 t h0 _x20 _x18
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c10 h h1 t)
  have h3 : p true 1 3 := Classical.byContradiction (fun t => c4738 h t _x4 _x3 _x2 _x1)
  have h4 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h5 : p true 0 5 := Classical.byContradiction (fun t => c5 h h4 t)
  have h6 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h7 : ¬ p true 0 6 := fun t => c373 h t h5 h2 h3 h6 _x36
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h7)
  have h9 : ¬ p false 1 3 := fun t => c506 h h8 _x1 t _x17 h0 _x20
  have h10 : ¬ p false 2 4 := fun t => c638 h h8 _x2 t h0 _x17 _x18
  have h11 : ¬ p false 1 4 := fun t => c518 h h8 _x1 t h0 _x17 _x18
  exact c4448 h h0 h1 _x12 h10 h11 h9 _x17 _x20 _x14 _x3 _x2 _x1
theorem c4845 (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) (_x34 : p true 2 4) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 4 6 := Classical.byContradiction (fun t => c4837 h t _x15 _x34 _x4 _x3 _x2 _x1)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c4822 h t _x4 _x3 _x2 _x1)
  have h3 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h4 : p true 0 5 := Classical.byContradiction (fun t => c5 h h3 t)
  have h5 : ¬ p true 3 6 := fun t => c4839 h t _x14 _x15 _x34 _x4 _x3 _x2 _x1
  have h6 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h5)
  have h7 : ¬ p false 1 5 := fun t => c532 h _x3 _x1 t h2 h0 h6
  have h8 : p true 1 5 := Classical.byContradiction (fun t => c10 h h7 t)
  have h9 : ¬ p true 3 5 := fun t => c4843 h t _x14 _x15 _x34 _x4 _x3 _x2 _x1
  have h10 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h9)
  have h11 : p false 2 3 := Classical.byContradiction (fun t => c4844 h t h10 h6 _x14 h0 h1 _x4 _x3 _x2 _x1)
  have h12 : ¬ p false 1 4 := fun t => c56 h _x2 _x1 t h2 h10 h11
  have h13 : ¬ p false 0 6 := fun t => c626 h t _x2 h11 h10 h2 h0
  have h14 : p true 1 4 := Classical.byContradiction (fun t => c9 h h12 t)
  have h15 : p true 0 6 := Classical.byContradiction (fun t => c6 h h13 t)
  exact c493 h h15 h4 h8 h14 _x34 h1
theorem c4846 (_x10 : p false 1 5) (_x15 : ¬ p false 2 6) (_x34 : p true 2 4) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c5 h h0 t)
  have h2 : p true 1 3 := Classical.byContradiction (fun t => c4738 h t _x4 _x3 _x2 _x1)
  have h3 : ¬ p false 1 2 := fun t => c4826 h t _x34 _x4 _x3 _x2 _x1
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h h3 t)
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c4822 h t _x4 _x3 _x2 _x1)
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c4837 h t _x15 _x34 _x4 _x3 _x2 _x1)
  have h7 : p false 2 5 := Classical.byContradiction (fun t => c4845 h t _x15 _x34 _x4 _x3 _x2 _x1)
  have h8 : ¬ p false 3 6 := fun t => c652 h _x3 _x2 h7 h5 h6 t
  have h9 : p true 3 6 := Classical.byContradiction (fun t => c18 h h8 t)
  have h10 : ¬ p true 3 4 := fun t => c4639 h t _x4 _x3 _x2 _x1
  have h11 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h10)
  have h12 : ¬ p false 5 6 := fun t => c656 h _x3 _x2 h7 t h6 h11
  have h13 : p true 5 6 := Classical.byContradiction (fun t => c21 h h12 t)
  have h14 : ¬ p true 0 2 := fun t => c313 h h1 t h4 h2 h9 h13
  have h15 : ¬ p true 4 5 := fun t => c761 h h2 h4 _x34 t h13 h9
  have h16 : ¬ p false 1 6 := fun t => c424 h _x2 _x1 t h6 h5 h7
  have h17 : p true 1 6 := Classical.byContradiction (fun t => c11 h h16 t)
  have h18 : ¬ p true 0 4 := fun t => c477 h h1 t _x34 h4 h17 h13
  have h19 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h20 : ¬ p true 0 3 := fun t => c349 h h1 t h2 h4 h19 h13
  have h21 : ¬ p false 2 3 := fun t => c68 h _x2 _x1 _x10 h5 h11 t
  have h22 : ¬ p false 1 4 := fun t => c100 h _x3 _x2 h7 _x10 t h11
  have h23 : p true 2 3 := Classical.byContradiction (fun t => c12 h h21 t)
  have h24 : p true 1 4 := Classical.byContradiction (fun t => c9 h h22 t)
  have h25 : ¬ p true 0 1 := fun t => c265 h h1 t h4 h23 h9 h13
  have h26 : ¬ p true 2 5 := fun t => c825 h h24 h2 h9 h13 t _x34
  have h27 : ¬ p true 3 5 := fun t => c827 h h17 h24 _x34 h23 t h13
  have h28 : ¬ p true 1 5 := fun t => c829 h t h24 _x34 h23 h9 h13
  exact c1111 h h25 h14 h20 h18 h28 h26 h27 h15
theorem c4847 (_x38 : p true 3 5) (_x31 : p true 1 5) (_x23 : ¬ p true 0 2) (_x40 : ¬ p true 4 5) (_x24 : ¬ p true 0 3) (_x39 : p true 3 6) (_x36 : p true 2 6) (_x28 : p true 1 2) (_x34 : p true 2 4) (_x29 : p true 1 3) (_x37 : ¬ p true 3 4) (_x26 : p true 0 5) : False := by
  have h0 : ¬ p true 4 6 := fun t => c763 h _x31 _x28 _x34 t _x39 _x38
  have h1 : ¬ p true 0 6 := fun t => c379 h t _x26 _x38 _x29 _x28 _x36
  have h2 : ¬ p true 1 4 := fun t => c833 h _x31 t _x34 _x36 _x39 _x38
  have h3 : ¬ p true 0 1 := fun t => c271 h _x26 t _x28 _x36 _x39 _x38
  exact c1053 h h3 _x23 _x24 h1 h2 _x37 _x40 h0
theorem c4848 (_x15 : ¬ p false 2 6) (_x34 : p true 2 4) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 1 2 := fun t => c4826 h t _x34 _x4 _x3 _x2 _x1
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h h0 t)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c4822 h t _x4 _x3 _x2 _x1)
  have h3 : p true 1 3 := Classical.byContradiction (fun t => c4738 h t _x4 _x3 _x2 _x1)
  have h4 : ¬ p true 3 4 := fun t => c4639 h t _x4 _x3 _x2 _x1
  have h5 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h4)
  have h6 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h7 : p true 0 5 := Classical.byContradiction (fun t => c5 h h6 t)
  have h8 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h9 : p false 4 6 := Classical.byContradiction (fun t => c4837 h t _x15 _x34 _x4 _x3 _x2 _x1)
  have h10 : p false 2 5 := Classical.byContradiction (fun t => c4845 h t _x15 _x34 _x4 _x3 _x2 _x1)
  have h11 : ¬ p false 5 6 := fun t => c656 h _x3 _x2 h10 t h9 h5
  have h12 : ¬ p false 1 6 := fun t => c424 h _x2 _x1 t h9 h2 h10
  have h13 : ¬ p false 3 6 := fun t => c652 h _x3 _x2 h10 h2 h9 t
  have h14 : p true 5 6 := Classical.byContradiction (fun t => c21 h h11 t)
  have h15 : p true 1 6 := Classical.byContradiction (fun t => c11 h h12 t)
  have h16 : p true 3 6 := Classical.byContradiction (fun t => c18 h h13 t)
  have h17 : ¬ p true 0 3 := fun t => c349 h h7 t h3 h1 h8 h14
  have h18 : ¬ p true 4 5 := fun t => c761 h h3 h1 _x34 t h14 h16
  have h19 : ¬ p true 0 2 := fun t => c313 h h7 t h1 h3 h16 h14
  have h20 : ¬ p false 1 5 := fun t => c4846 h t _x15 _x34 _x4 _x3 _x2 _x1
  have h21 : p true 1 5 := Classical.byContradiction (fun t => c10 h h20 t)
  have h22 : ¬ p true 3 5 := fun t => c4847 h t h21 h19 h18 h17 h16 h8 h1 _x34 h3 h4 h7
  have h23 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h22)
  have h24 : p false 0 6 := Classical.byContradiction (fun t => c4351 h _x34 h15 h11 h4 h13 _x15 h10 h22 h14 t _x4 _x2 _x1)
  exact c646 h h24 _x2 h10 h23 h5 h9
theorem c4849 (_x20 : ¬ p false 4 6) (_x14 : ¬ p false 2 5) (_x34 : p true 2 4) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : ¬ p true 3 4 := fun t => c4639 h t _x4 _x3 _x2 _x1
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h1)
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c4822 h t _x4 _x3 _x2 _x1)
  have h4 : p false 2 6 := Classical.byContradiction (fun t => c4848 h t _x34 _x4 _x3 _x2 _x1)
  have h5 : ¬ p false 5 6 := fun t => c668 h _x3 _x2 h4 t h3 h2
  have h6 : p true 5 6 := Classical.byContradiction (fun t => c21 h h5 t)
  have h7 : ¬ p false 1 2 := fun t => c4826 h t _x34 _x4 _x3 _x2 _x1
  have h8 : p true 1 2 := Classical.byContradiction (fun t => c7 h h7 t)
  have h9 : p true 1 3 := Classical.byContradiction (fun t => c4738 h t _x4 _x3 _x2 _x1)
  have h10 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h11 : ¬ p true 3 5 := fun t => c765 h h9 h8 _x34 h10 h6 t
  have h12 : ¬ p false 1 6 := fun t => c4138 h t h4 h2 h10 h0 h6 _x4 _x3 _x2 _x1
  have h13 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h11)
  have h14 : p false 3 6 := Classical.byContradiction (fun t => c4829 h t _x14 h12 _x20 _x34 _x4 _x3 _x2 _x1)
  exact c660 h _x4 _x2 h4 h14 h13 h3
theorem c4850 (_x39 : p true 3 6) (_x14 : ¬ p false 2 5) (_x34 : p true 2 4) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 1 2 := fun t => c4826 h t _x34 _x4 _x3 _x2 _x1
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h h0 t)
  have h2 : p true 1 3 := Classical.byContradiction (fun t => c4738 h t _x4 _x3 _x2 _x1)
  have h3 : ¬ p true 3 4 := fun t => c4639 h t _x4 _x3 _x2 _x1
  have h4 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h3)
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c4822 h t _x4 _x3 _x2 _x1)
  have h6 : p false 2 6 := Classical.byContradiction (fun t => c4848 h t _x34 _x4 _x3 _x2 _x1)
  have h7 : ¬ p false 5 6 := fun t => c668 h _x3 _x2 h6 t h5 h4
  have h8 : p true 5 6 := Classical.byContradiction (fun t => c21 h h7 t)
  have h9 : p false 4 6 := Classical.byContradiction (fun t => c4849 h t _x14 _x34 _x4 _x3 _x2 _x1)
  have h10 : ¬ p false 3 5 := fun t => c664 h _x3 _x2 h6 h9 h5 t
  have h11 : p true 3 5 := Classical.byContradiction (fun t => c17 h h10 t)
  have h12 : ¬ p true 4 6 := fun t => c765 h h2 h1 _x34 t h8 h11
  have h13 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h14 : ¬ p true 4 5 := fun t => c761 h h2 h1 _x34 t h8 _x39
  have h15 : ¬ p true 1 4 := fun t => c825 h t h2 _x39 h8 h13 _x34
  have h16 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h15)
  have h17 : ¬ p false 1 6 := fun t => c220 h _x3 _x2 h6 t h16 h4
  have h18 : ¬ p false 2 3 := fun t => c174 h _x3 _x1 h16 h9 h6 t
  have h19 : p true 1 6 := Classical.byContradiction (fun t => c11 h h17 t)
  have h20 : p true 2 3 := Classical.byContradiction (fun t => c12 h h18 t)
  exact c3743 h h11 h3 h1 h12 h15 h20 _x39 h2 h13 h14 h8 h19
theorem c4851 (_x14 : ¬ p false 2 5) (_x34 : p true 2 4) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p true 3 4 := fun t => c4639 h t _x4 _x3 _x2 _x1
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h0)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c4822 h t _x4 _x3 _x2 _x1)
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c4848 h t _x34 _x4 _x3 _x2 _x1)
  have h4 : ¬ p false 5 6 := fun t => c668 h _x3 _x2 h3 t h2 h1
  have h5 : p true 5 6 := Classical.byContradiction (fun t => c21 h h4 t)
  have h6 : ¬ p false 1 2 := fun t => c4826 h t _x34 _x4 _x3 _x2 _x1
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c7 h h6 t)
  have h8 : p true 1 3 := Classical.byContradiction (fun t => c4738 h t _x4 _x3 _x2 _x1)
  have h9 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h10 : p true 0 5 := Classical.byContradiction (fun t => c5 h h9 t)
  have h11 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h12 : p false 4 6 := Classical.byContradiction (fun t => c4849 h t _x14 _x34 _x4 _x3 _x2 _x1)
  have h13 : ¬ p false 1 3 := fun t => c160 h _x2 _x1 t h1 h12 h3
  have h14 : ¬ p false 3 5 := fun t => c664 h _x3 _x2 h3 h12 h2 t
  have h15 : p true 3 5 := Classical.byContradiction (fun t => c17 h h14 t)
  have h16 : ¬ p true 3 6 := fun t => c4850 h t _x14 _x34 _x4 _x3 _x2 _x1
  have h17 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h16)
  have h18 : ¬ p false 1 4 := fun t => c172 h _x2 _x1 t h1 h17 h3
  have h19 : p true 1 4 := Classical.byContradiction (fun t => c9 h h18 t)
  have h20 : p false 1 6 := Classical.byContradiction (fun t => c1315 h h6 h13 h18 t h9 _x14 h14 h4)
  have h21 : ¬ p true 0 3 := fun t => c111 h h10 t h8 h19 _x34 h11
  have h22 : ¬ p true 2 6 := fun t => c817 h h19 h8 h15 h5 t _x34
  have h23 : ¬ p true 0 2 := fun t => c91 h h10 t _x34 h19 h8 h15
  have h24 : ¬ p false 2 3 := fun t => c188 h _x2 _x1 h20 h12 h1 t
  have h25 : p true 2 3 := Classical.byContradiction (fun t => c12 h h24 t)
  have h26 : ¬ p true 1 6 := fun t => c827 h t h19 _x34 h25 h15 h5
  have h27 : ¬ p true 0 1 := fun t => c47 h h10 t h19 _x34 h25 h15
  exact c4442 h h25 h23 h21 h22 h16 h19 h27 h26 h7 h5 h15 h10
theorem c4852 (_x41 : p true 4 6) (_x35 : ¬ p true 2 5) (_x25 : ¬ p true 0 4) (_x23 : ¬ p true 0 2) (_x40 : ¬ p true 4 5) (_x27 : p true 0 6) (_x42 : p true 5 6) (_x28 : p true 1 2) (_x34 : p true 2 4) (_x29 : p true 1 3) (_x26 : p true 0 5) : False := by
  have h0 : ¬ p true 0 1 := fun t => c385 h _x26 t _x28 _x34 _x41 _x42
  have h1 : ¬ p true 3 5 := fun t => c765 h _x29 _x28 _x34 _x41 _x42 t
  have h2 : ¬ p true 0 3 := fun t => c227 h _x27 t _x29 _x28 _x34 _x41
  have h3 : ¬ p true 1 5 := fun t => c491 h _x27 _x26 t _x28 _x34 _x41
  exact c1111 h h0 _x23 h2 _x25 h3 _x35 h1 _x40
theorem c4853 (_x34 : p true 2 4) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c4822 h t _x4 _x3 _x2 _x1)
  have h1 : p true 1 3 := Classical.byContradiction (fun t => c4738 h t _x4 _x3 _x2 _x1)
  have h2 : ¬ p true 3 4 := fun t => c4639 h t _x4 _x3 _x2 _x1
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h2)
  have h4 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h5 : p true 0 5 := Classical.byContradiction (fun t => c5 h h4 t)
  have h6 : ¬ p false 1 2 := fun t => c4826 h t _x34 _x4 _x3 _x2 _x1
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c7 h h6 t)
  have h8 : p false 2 6 := Classical.byContradiction (fun t => c4848 h t _x34 _x4 _x3 _x2 _x1)
  have h9 : ¬ p false 5 6 := fun t => c668 h _x3 _x2 h8 t h0 h3
  have h10 : p true 5 6 := Classical.byContradiction (fun t => c21 h h9 t)
  have h11 : p false 2 5 := Classical.byContradiction (fun t => c4851 h t _x34 _x4 _x3 _x2 _x1)
  have h12 : ¬ p false 3 6 := fun t => c700 h _x4 _x3 t h8 h11 h0
  have h13 : ¬ p false 1 6 := fun t => c420 h _x4 _x1 t h8 h11 h0
  have h14 : ¬ p false 0 6 := fun t => c686 h t _x3 h3 h0 h11 h8
  have h15 : p true 3 6 := Classical.byContradiction (fun t => c18 h h12 t)
  have h16 : p true 1 6 := Classical.byContradiction (fun t => c11 h h13 t)
  have h17 : p true 0 6 := Classical.byContradiction (fun t => c6 h h14 t)
  have h18 : ¬ p true 4 5 := fun t => c761 h h1 h7 _x34 t h10 h15
  have h19 : ¬ p true 0 2 := fun t => c313 h h5 t h7 h1 h15 h10
  have h20 : ¬ p true 0 4 := fun t => c477 h h5 t _x34 h7 h16 h10
  have h21 : ¬ p true 2 5 := fun t => c375 h h17 h5 t h7 h1 h15
  have h22 : ¬ p true 4 6 := fun t => c4852 h t h21 h20 h19 h18 h17 h10 h7 _x34 h1 h5
  have h23 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h22)
  have h24 : ¬ p false 3 5 := fun t => c664 h _x3 _x2 h8 h23 h0 t
  have h25 : p true 3 5 := Classical.byContradiction (fun t => c17 h h24 t)
  have h26 : ¬ p true 2 6 := fun t => c379 h h17 h5 h25 h1 h7 t
  have h27 : ¬ p true 2 3 := fun t => c381 h h17 h5 h25 t h7 h16
  exact c1493 h h19 h27 h21 h26 h20 h2 h18 h22
theorem c4854 (_x28 : p true 1 2) (_x42 : p true 5 6) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x41 : p true 4 6) (_x35 : p true 2 5) (_x36 : p true 2 6) (_x34 : ¬ p true 2 4) (_x29 : p true 1 3) (_x37 : ¬ p true 3 4) (_x26 : p true 0 5) : False := by
  have h0 : ¬ p true 0 1 := fun t => c283 h _x26 t _x29 _x39 _x36 _x35
  have h1 : ¬ p true 4 5 := fun t => c773 h _x29 _x28 _x35 t _x41 _x39
  have h2 : ¬ p true 0 6 := fun t => c375 h t _x26 _x35 _x28 _x29 _x39
  have h3 : ¬ p true 0 3 := fun t => c349 h _x26 t _x29 _x28 _x36 _x42
  have h4 : ¬ p true 0 2 := fun t => c313 h _x26 t _x28 _x29 _x39 _x42
  exact c1056 h h0 h4 h3 h2 _x30 _x34 _x37 h1
theorem c4855 (_x11 : p false 1 6) (_x30 : ¬ p true 1 4) (_x18 : ¬ p false 3 6) (_x20 : ¬ p false 4 6) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h4 : ¬ p true 2 4 := fun t => c4853 h t _x4 _x3 _x2 _x1
  have h5 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h4)
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c4822 h t _x4 _x3 _x2 _x1)
  have h7 : p true 1 3 := Classical.byContradiction (fun t => c4738 h t _x4 _x3 _x2 _x1)
  have h8 : ¬ p true 3 4 := fun t => c4639 h t _x4 _x3 _x2 _x1
  have h9 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h8)
  have h10 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h11 : p true 0 5 := Classical.byContradiction (fun t => c5 h h10 t)
  have h12 : ¬ p false 5 6 := fun t => c548 h _x3 _x1 _x11 t h6 h9
  have h13 : p true 5 6 := Classical.byContradiction (fun t => c21 h h12 t)
  have h14 : ¬ p true 1 2 := fun t => c4854 h t h13 _x30 h0 h1 h2 h3 h4 h7 h8 h11
  have h15 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h14)
  have h16 : ¬ p false 1 5 := fun t => c80 h _x3 _x2 h15 t h6 h9
  have h17 : ¬ p false 3 5 := fun t => c28 h _x3 _x1 h15 h5 h6 t
  have h18 : ¬ p false 0 6 := fun t => c244 h t _x3 h9 h5 h15 _x11
  exact c1883 h h10 h16 _x14 h17 h18 _x15 _x18 _x20
theorem c4856 (_x28 : p true 1 2) (_x24 : ¬ p true 0 3) (_x23 : ¬ p true 0 2) (_x30 : ¬ p true 1 4) (_x22 : ¬ p true 0 1) (_x39 : p true 3 6) (_x41 : p true 4 6) (_x35 : p true 2 5) (_x34 : ¬ p true 2 4) (_x29 : p true 1 3) (_x37 : ¬ p true 3 4) (_x26 : p true 0 5) : False := by
  have h0 : ¬ p true 4 5 := fun t => c773 h _x29 _x28 _x35 t _x41 _x39
  have h1 : ¬ p true 0 6 := fun t => c375 h t _x26 _x35 _x28 _x29 _x39
  exact c1056 h _x22 _x23 _x24 h1 _x30 _x34 _x37 h0
theorem c4857 (_x38 : p true 3 5) (_x18 : ¬ p false 3 6) (_x20 : ¬ p false 4 6) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c4738 h t _x4 _x3 _x2 _x1)
  have h1 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h2 : p true 0 5 := Classical.byContradiction (fun t => c5 h h1 t)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h5 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h6 : ¬ p true 0 1 := fun t => c283 h h2 t h0 h5 h4 h3
  have h7 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h8 : ¬ p true 2 4 := fun t => c4853 h t _x4 _x3 _x2 _x1
  have h9 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h8)
  have h10 : p false 4 5 := Classical.byContradiction (fun t => c4822 h t _x4 _x3 _x2 _x1)
  have h11 : ¬ p true 3 4 := fun t => c4639 h t _x4 _x3 _x2 _x1
  have h12 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h11)
  have h13 : ¬ p true 1 4 := fun t => c813 h t h0 _x38 h3 h4 h7
  have h14 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h13)
  have h15 : ¬ p false 1 6 := fun t => c4855 h t h13 _x18 _x20 _x14 _x15 _x4 _x3 _x2 _x1
  have h16 : p true 1 6 := Classical.byContradiction (fun t => c11 h h15 t)
  have h17 : ¬ p true 0 2 := fun t => c339 h h2 t h4 h16 h0 _x38
  have h18 : ¬ p true 0 3 := fun t => c353 h h2 t h0 h16 h4 h3
  have h19 : ¬ p true 1 2 := fun t => c4856 h t h18 h17 h13 h6 h5 h7 h3 h8 h0 h11 h2
  have h20 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h19)
  have h21 : ¬ p false 1 5 := fun t => c80 h _x3 _x2 h20 t h10 h12
  have h22 : ¬ p false 3 5 := fun t => c28 h _x3 _x1 h20 h9 h10 t
  exact c4715 h _x15 h15 h14 h22 h21 h20 _x20 _x14 h12 h1 _x2
theorem c4858 (_x18 : ¬ p false 3 6) (_x20 : ¬ p false 4 6) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h3 : ¬ p true 2 4 := fun t => c4853 h t _x4 _x3 _x2 _x1
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h3)
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c4822 h t _x4 _x3 _x2 _x1)
  have h6 : p true 1 3 := Classical.byContradiction (fun t => c4738 h t _x4 _x3 _x2 _x1)
  have h7 : ¬ p true 3 4 := fun t => c4639 h t _x4 _x3 _x2 _x1
  have h8 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h7)
  have h9 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h10 : p true 0 5 := Classical.byContradiction (fun t => c5 h h9 t)
  have h11 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h12 : ¬ p true 0 1 := fun t => c283 h h10 t h6 h11 h2 h1
  have h13 : ¬ p true 3 5 := fun t => c4857 h t _x18 _x20 _x14 _x15 _x4 _x3 _x2 _x1
  have h14 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h13)
  have h15 : ¬ p false 1 2 := fun t => c28 h _x3 _x1 t h4 h5 h14
  have h16 : ¬ p false 1 5 := fun t => c64 h _x2 _x1 t h14 h8 h4
  have h17 : ¬ p false 1 3 := fun t => c44 h _x2 _x1 t h14 h5 h4
  have h18 : p true 1 2 := Classical.byContradiction (fun t => c7 h h15 t)
  have h19 : p true 1 5 := Classical.byContradiction (fun t => c10 h h16 t)
  have h20 : ¬ p true 4 5 := fun t => c773 h h6 h18 h1 t h0 h11
  have h21 : ¬ p true 0 6 := fun t => c375 h t h10 h1 h18 h6 h11
  have h22 : ¬ p true 0 2 := fun t => c343 h h10 t h2 h11 h6 h19
  have h23 : ¬ p true 0 3 := fun t => c369 h h10 t h11 h2 h18 h19
  have h24 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h21)
  have h25 : p true 1 4 := Classical.byContradiction (fun t => c1056 h h12 h22 h23 h21 t h3 h7 h20)
  have h26 : ¬ p false 5 6 := fun t => c634 h h24 _x2 h4 h8 h14 t
  have h27 : ¬ p true 2 3 := fun t => c849 h h19 h25 h0 h11 t h1
  have h28 : p false 1 4 := Classical.byContradiction (fun t => c1362 h h15 h17 t h16 _x15 _x18 _x20 h26)
  have h29 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h27)
  exact c56 h _x2 _x1 h28 h5 h14 h29
theorem c4859 (_x7 : p false 1 2) (_x9 : p false 1 4) (_x20 : ¬ p false 4 6) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p true 3 4 := fun t => c4639 h t _x4 _x3 _x2 _x1
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h0)
  have h2 : ¬ p true 2 4 := fun t => c4853 h t _x4 _x3 _x2 _x1
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h2)
  have h4 : p false 3 6 := Classical.byContradiction (fun t => c4858 h t _x20 _x14 _x15 _x4 _x3 _x2 _x1)
  have h5 : ¬ p false 1 6 := fun t => c184 h _x2 _x1 t h4 h1 h3
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c4822 h t _x4 _x3 _x2 _x1)
  have h7 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h8 : ¬ p false 1 5 := fun t => c80 h _x3 _x2 _x7 t h6 h1
  have h9 : ¬ p false 3 5 := fun t => c28 h _x3 _x1 _x7 h3 h6 t
  exact c4715 h _x15 h5 _x9 h9 h8 _x7 _x20 _x14 h1 h7 _x2
theorem c4860 (_x38 : p true 3 5) (_x20 : ¬ p false 4 6) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : p true 1 3 := Classical.byContradiction (fun t => c4738 h t _x4 _x3 _x2 _x1)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h3 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h4 : p true 0 5 := Classical.byContradiction (fun t => c5 h h3 t)
  have h5 : ¬ p true 3 4 := fun t => c4639 h t _x4 _x3 _x2 _x1
  have h6 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h5)
  have h7 : ¬ p true 2 4 := fun t => c4853 h t _x4 _x3 _x2 _x1
  have h8 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h7)
  have h9 : p false 3 6 := Classical.byContradiction (fun t => c4858 h t _x20 _x14 _x15 _x4 _x3 _x2 _x1)
  have h10 : ¬ p false 1 6 := fun t => c184 h _x2 _x1 t h9 h6 h8
  have h11 : p true 1 6 := Classical.byContradiction (fun t => c11 h h10 t)
  have h12 : ¬ p true 0 3 := fun t => c353 h h4 t h1 h11 h2 h0
  have h13 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h14 : ¬ p true 1 4 := fun t => c813 h t h1 _x38 h0 h2 h13
  have h15 : ¬ p true 0 2 := fun t => c339 h h4 t h2 h11 h1 _x38
  have h16 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h14)
  have h17 : ¬ p false 1 2 := fun t => c4859 h t h16 _x20 _x14 _x15 _x4 _x3 _x2 _x1
  have h18 : p true 1 2 := Classical.byContradiction (fun t => c7 h h17 t)
  have h19 : ¬ p true 0 6 := fun t => c379 h t h4 _x38 h1 h18 h2
  have h20 : ¬ p true 4 5 := fun t => c785 h h1 h18 h2 h13 t _x38
  have h21 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h19)
  have h22 : p true 0 1 := Classical.byContradiction (fun t => c1056 h t h15 h12 h19 h14 h7 h5 h20)
  have h23 : ¬ p false 2 3 := fun t => c166 h h21 _x1 h16 h8 t h9
  have h24 : ¬ p true 2 3 := fun t => c299 h h4 h22 h11 h2 t _x38
  exact c12 h h23 h24
theorem c4861 (_x20 : ¬ p false 4 6) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h2 : ¬ p true 2 4 := fun t => c4853 h t _x4 _x3 _x2 _x1
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h2)
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c4822 h t _x4 _x3 _x2 _x1)
  have h5 : p true 1 3 := Classical.byContradiction (fun t => c4738 h t _x4 _x3 _x2 _x1)
  have h6 : ¬ p true 3 4 := fun t => c4639 h t _x4 _x3 _x2 _x1
  have h7 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h6)
  have h8 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h9 : p true 0 5 := Classical.byContradiction (fun t => c5 h h8 t)
  have h10 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h11 : p false 3 6 := Classical.byContradiction (fun t => c4858 h t _x20 _x14 _x15 _x4 _x3 _x2 _x1)
  have h12 : ¬ p false 1 6 := fun t => c184 h _x2 _x1 t h11 h7 h3
  have h13 : ¬ p false 5 6 := fun t => c640 h _x3 _x2 h3 h4 t h11
  have h14 : p true 1 6 := Classical.byContradiction (fun t => c11 h h12 t)
  have h15 : p true 5 6 := Classical.byContradiction (fun t => c21 h h13 t)
  have h16 : ¬ p true 0 3 := fun t => c353 h h9 t h5 h14 h1 h0
  have h17 : ¬ p true 3 5 := fun t => c4860 h t _x20 _x14 _x15 _x4 _x3 _x2 _x1
  have h18 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h17)
  have h19 : ¬ p false 1 2 := fun t => c28 h _x3 _x1 t h3 h4 h18
  have h20 : ¬ p false 1 5 := fun t => c64 h _x2 _x1 t h18 h7 h3
  have h21 : ¬ p false 1 3 := fun t => c44 h _x2 _x1 t h18 h4 h3
  have h22 : ¬ p false 0 6 := fun t => c638 h t _x2 h3 h4 h18 h11
  have h23 : p true 1 5 := Classical.byContradiction (fun t => c10 h h20 t)
  have h24 : p true 0 6 := Classical.byContradiction (fun t => c6 h h22 t)
  have h25 : p false 1 4 := Classical.byContradiction (fun t => c1364 h h19 h21 t h20 h22 _x15 _x20 h13)
  have h26 : ¬ p true 2 3 := fun t => c4283 h t h16 h5 h23 h6 h10 h2 h1 h0 h15 h24
  have h27 : ¬ p false 2 3 := fun t => c56 h _x2 _x1 h25 h4 h18 t
  exact c12 h h27 h26
theorem c4862 (_x28 : p true 1 2) (_x41 : p true 4 6) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x20 : p false 4 6) (_x35 : p true 2 5) (_x36 : p true 2 6) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c4738 h t _x4 _x3 _x2 _x1)
  have h1 : ¬ p true 1 4 := fun t => c813 h t h0 _x38 _x35 _x36 _x41
  have h2 : ¬ p true 2 4 := fun t => c4853 h t _x4 _x3 _x2 _x1
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h2)
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c4822 h t _x4 _x3 _x2 _x1)
  have h5 : ¬ p true 3 4 := fun t => c4639 h t _x4 _x3 _x2 _x1
  have h6 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h5)
  have h7 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h8 : p true 0 5 := Classical.byContradiction (fun t => c5 h h7 t)
  have h9 : ¬ p true 0 6 := fun t => c379 h t h8 _x38 h0 _x28 _x36
  have h10 : ¬ p true 4 5 := fun t => c785 h h0 _x28 _x36 _x41 t _x38
  have h11 : ¬ p true 5 6 := fun t => c4854 h _x28 t h1 _x39 _x41 _x35 _x36 h2 h0 h5 h8
  have h12 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h9)
  have h13 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h11)
  have h14 : ¬ p false 1 5 := fun t => c416 h _x2 _x1 t h13 _x20 h3
  have h15 : ¬ p false 1 6 := fun t => c548 h _x3 _x1 t h13 h4 h6
  have h16 : ¬ p false 2 3 := fun t => c622 h h12 _x2 t h6 h4 h13
  have h17 : p true 1 5 := Classical.byContradiction (fun t => c10 h h14 t)
  have h18 : p true 1 6 := Classical.byContradiction (fun t => c11 h h15 t)
  have h19 : p true 2 3 := Classical.byContradiction (fun t => c12 h h16 t)
  exact c3487 h h17 h1 _x35 h10 h19 _x39 h5 h18 h0 _x38 h2 _x36
theorem c4863 (_x41 : p true 4 6) (_x38 : p true 3 5) (_x18 : ¬ p false 3 6) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c4738 h t _x4 _x3 _x2 _x1)
  have h1 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h2 : p true 0 5 := Classical.byContradiction (fun t => c5 h h1 t)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h5 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h6 : ¬ p true 0 1 := fun t => c283 h h2 t h0 h5 h4 h3
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c4861 h t _x14 _x15 _x4 _x3 _x2 _x1)
  have h8 : ¬ p true 2 4 := fun t => c4853 h t _x4 _x3 _x2 _x1
  have h9 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h8)
  have h10 : p false 4 5 := Classical.byContradiction (fun t => c4822 h t _x4 _x3 _x2 _x1)
  have h11 : ¬ p true 3 4 := fun t => c4639 h t _x4 _x3 _x2 _x1
  have h12 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h11)
  have h13 : ¬ p true 1 4 := fun t => c813 h t h0 _x38 h3 h4 _x41
  have h14 : ¬ p true 1 2 := fun t => c4862 h t _x41 _x38 h5 h7 h3 h4 _x4 _x3 _x2 _x1
  have h15 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h14)
  have h16 : ¬ p false 1 5 := fun t => c80 h _x3 _x2 h15 t h10 h12
  have h17 : ¬ p false 3 5 := fun t => c28 h _x3 _x1 h15 h9 h10 t
  have h18 : ¬ p false 1 6 := fun t => c200 h _x3 _x2 h15 t h7 h12
  have h19 : p true 1 5 := Classical.byContradiction (fun t => c10 h h16 t)
  have h20 : p false 0 6 := Classical.byContradiction (fun t => c1886 h h1 h16 _x14 h17 t h18 _x15 _x18)
  have h21 : p true 1 6 := Classical.byContradiction (fun t => c11 h h18 t)
  have h22 : ¬ p true 0 2 := fun t => c343 h h2 t h4 h5 h0 h19
  have h23 : ¬ p false 2 3 := fun t => c142 h h20 _x1 h15 t h12 h7
  have h24 : p true 2 3 := Classical.byContradiction (fun t => c12 h h23 t)
  have h25 : p true 4 5 := Classical.byContradiction (fun t => c3485 h h22 h6 h19 h13 t h24 h11 h21 h0 h8 h4 h3)
  exact c795 h h21 h0 h24 h3 h25 _x41
theorem c4864 (_x11 : p false 1 6) (_x28 : p true 1 2) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x20 : p false 4 6) (_x35 : p true 2 5) (_x36 : p true 2 6) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c4738 h t _x4 _x3 _x2 _x1)
  have h1 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h2 : p true 0 5 := Classical.byContradiction (fun t => c5 h h1 t)
  have h3 : ¬ p true 0 6 := fun t => c379 h t h2 _x38 h0 _x28 _x36
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h3)
  have h5 : ¬ p true 2 4 := fun t => c4853 h t _x4 _x3 _x2 _x1
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c4822 h t _x4 _x3 _x2 _x1)
  have h7 : ¬ p true 3 4 := fun t => c4639 h t _x4 _x3 _x2 _x1
  have h8 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h7)
  have h9 : ¬ p false 5 6 := fun t => c548 h _x3 _x1 _x11 t h6 h8
  have h10 : ¬ p false 2 3 := fun t => c188 h _x2 _x1 _x11 _x20 h8 t
  have h11 : ¬ p false 1 5 := fun t => c566 h h4 _x3 h8 h6 t _x11
  have h12 : p true 5 6 := Classical.byContradiction (fun t => c21 h h9 t)
  have h13 : p true 2 3 := Classical.byContradiction (fun t => c12 h h10 t)
  have h14 : p true 1 5 := Classical.byContradiction (fun t => c10 h h11 t)
  exact c3535 h h14 _x39 _x28 _x35 h7 h13 h0 h12 _x38 h5 _x36
theorem c4865 (_x28 : p true 1 2) (_x41 : ¬ p true 4 6) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x20 : p false 4 6) (_x35 : p true 2 5) (_x36 : p true 2 6) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c4738 h t _x4 _x3 _x2 _x1)
  have h1 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h2 : p true 0 5 := Classical.byContradiction (fun t => c5 h h1 t)
  have h3 : ¬ p true 0 1 := fun t => c283 h h2 t h0 _x39 _x36 _x35
  have h4 : ¬ p true 2 4 := fun t => c4853 h t _x4 _x3 _x2 _x1
  have h5 : ¬ p true 3 4 := fun t => c4639 h t _x4 _x3 _x2 _x1
  have h6 : ¬ p true 0 6 := fun t => c379 h t h2 _x38 h0 _x28 _x36
  have h7 : ¬ p false 1 6 := fun t => c4864 h t _x28 _x38 _x39 _x20 _x35 _x36 _x4 _x3 _x2 _x1
  have h8 : p true 1 6 := Classical.byContradiction (fun t => c11 h h7 t)
  have h9 : ¬ p true 0 3 := fun t => c353 h h2 t h0 h8 _x36 _x35
  have h10 : ¬ p true 0 2 := fun t => c339 h h2 t _x36 h8 h0 _x38
  have h11 : ¬ p true 4 5 := fun t => c4801 h _x38 _x41 h9 _x36 h10 h4 _x39 _x28 t h0 h5 h2
  exact c1052 h h3 h10 h9 h6 h4 h5 h11 _x41
theorem c4866 (_x38 : p true 3 5) (_x18 : ¬ p false 3 6) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c4861 h t _x14 _x15 _x4 _x3 _x2 _x1)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h4 : ¬ p true 2 4 := fun t => c4853 h t _x4 _x3 _x2 _x1
  have h5 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h4)
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c4822 h t _x4 _x3 _x2 _x1)
  have h7 : p true 1 3 := Classical.byContradiction (fun t => c4738 h t _x4 _x3 _x2 _x1)
  have h8 : ¬ p true 3 4 := fun t => c4639 h t _x4 _x3 _x2 _x1
  have h9 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h8)
  have h10 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h11 : ¬ p true 4 6 := fun t => c4863 h t _x38 _x18 _x14 _x15 _x4 _x3 _x2 _x1
  have h12 : ¬ p true 1 2 := fun t => c4865 h t h11 _x38 h0 h1 h2 h3 _x4 _x3 _x2 _x1
  have h13 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h12)
  have h14 : ¬ p false 1 5 := fun t => c80 h _x3 _x2 h13 t h6 h9
  have h15 : ¬ p false 3 5 := fun t => c28 h _x3 _x1 h13 h5 h6 t
  have h16 : ¬ p false 1 6 := fun t => c200 h _x3 _x2 h13 t h1 h9
  have h17 : p true 1 5 := Classical.byContradiction (fun t => c10 h h14 t)
  have h18 : p false 0 6 := Classical.byContradiction (fun t => c1886 h h10 h14 _x14 h15 t h16 _x15 _x18)
  have h19 : p true 1 6 := Classical.byContradiction (fun t => c11 h h16 t)
  have h20 : ¬ p false 2 3 := fun t => c142 h h18 _x1 h13 t h9 h1
  have h21 : ¬ p false 5 6 := fun t => c382 h h18 _x1 h13 h5 h6 t
  have h22 : p true 2 3 := Classical.byContradiction (fun t => c12 h h20 t)
  have h23 : p true 5 6 := Classical.byContradiction (fun t => c21 h h21 t)
  exact c3608 h h0 h22 h2 h11 h17 h8 h19 h7 h23 h4 h3
theorem c4867 (_x18 : ¬ p false 3 6) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 4 6 := Classical.byContradiction (fun t => c4861 h t _x14 _x15 _x4 _x3 _x2 _x1)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h3 : ¬ p true 2 4 := fun t => c4853 h t _x4 _x3 _x2 _x1
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h3)
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c4822 h t _x4 _x3 _x2 _x1)
  have h6 : p true 1 3 := Classical.byContradiction (fun t => c4738 h t _x4 _x3 _x2 _x1)
  have h7 : ¬ p true 3 4 := fun t => c4639 h t _x4 _x3 _x2 _x1
  have h8 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h7)
  have h9 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h10 : p true 0 5 := Classical.byContradiction (fun t => c5 h h9 t)
  have h11 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h12 : ¬ p true 3 5 := fun t => c4866 h t _x18 _x14 _x15 _x4 _x3 _x2 _x1
  have h13 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h12)
  have h14 : ¬ p false 1 2 := fun t => c28 h _x3 _x1 t h4 h5 h13
  have h15 : ¬ p false 1 6 := fun t => c544 h _x3 _x1 t h0 h5 h13
  have h16 : ¬ p false 1 5 := fun t => c64 h _x2 _x1 t h13 h8 h4
  have h17 : ¬ p false 5 6 := fun t => c644 h _x3 _x2 h4 h0 t h13
  have h18 : p true 1 2 := Classical.byContradiction (fun t => c7 h h14 t)
  have h19 : p true 1 6 := Classical.byContradiction (fun t => c11 h h15 t)
  have h20 : p true 1 5 := Classical.byContradiction (fun t => c10 h h16 t)
  have h21 : p true 5 6 := Classical.byContradiction (fun t => c21 h h17 t)
  have h22 : ¬ p true 0 6 := fun t => c375 h t h10 h1 h18 h6 h11
  have h23 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h22)
  have h24 : ¬ p false 2 3 := fun t => c626 h h23 _x2 t h13 h5 h0
  have h25 : p true 2 3 := Classical.byContradiction (fun t => c12 h h24 t)
  have h26 : p true 4 6 := Classical.byContradiction (fun t => c3608 h h11 h25 h1 t h20 h7 h19 h6 h21 h3 h2)
  have h27 : ¬ p true 1 4 := fun t => c849 h h20 t h26 h11 h25 h1
  exact c4854 h h18 h21 h27 h11 h26 h1 h2 h3 h6 h7 h10
theorem c4868 (_x38 : p true 3 5) (_x31 : p true 1 5) (_x21 : ¬ p false 5 6) (_x7 : ¬ p false 1 2) (_x18 : p false 3 6) (_x20 : p false 4 6) (_x14 : ¬ p false 2 5) (_x36 : p true 2 6) (_x34 : ¬ p true 2 4) (_x19 : p false 4 5) (_x29 : p true 1 3) (_x37 : ¬ p true 3 4) (_x5 : ¬ p false 0 5) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h3 : ¬ p false 1 6 := fun t => c184 h _x2 _x1 t _x18 h1 h2
  have h4 : p true 1 6 := Classical.byContradiction (fun t => c11 h h3 t)
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h6 : ¬ p false 1 3 := fun t => c164 h _x2 _x1 t _x18 _x20 h2
  have h7 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h8 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h9 : ¬ p true 0 6 := fun t => c379 h t h8 _x38 _x29 h5 _x36
  have h10 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h9)
  have h11 : ¬ p false 3 5 := fun t => c638 h h10 _x2 h2 _x19 t _x18
  have h12 : p false 1 4 := Classical.byContradiction (fun t => c1315 h _x7 h6 t h3 _x5 _x14 h11 _x21)
  have h13 : ¬ p false 2 3 := fun t => c176 h _x2 _x1 h12 _x20 _x18 t
  have h14 : p true 2 3 := Classical.byContradiction (fun t => c12 h h13 t)
  have h15 : p true 1 4 := Classical.byContradiction (fun t => c3558 h t _x31 h14 h4 _x29 h0 _x38 _x34 _x36 h7 h5)
  have h16 : ¬ p true 0 1 := fun t => c277 h h8 t _x29 h14 _x36 h0
  have h17 : ¬ p true 4 5 := fun t => c801 h h15 _x29 h14 _x36 h0 t
  have h18 : ¬ p true 4 6 := fun t => c813 h h15 _x29 _x38 h7 _x36 t
  exact c3145 h h16 _x37 _x29 _x34 h14 h4 h17 h0 _x31 _x36 h18 h7
theorem c4869 (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h1 : ¬ p true 2 4 := fun t => c4853 h t _x4 _x3 _x2 _x1
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h1)
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c4822 h t _x4 _x3 _x2 _x1)
  have h4 : p true 1 3 := Classical.byContradiction (fun t => c4738 h t _x4 _x3 _x2 _x1)
  have h5 : ¬ p true 3 4 := fun t => c4639 h t _x4 _x3 _x2 _x1
  have h6 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h5)
  have h7 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h8 : p true 0 5 := Classical.byContradiction (fun t => c5 h h7 t)
  have h9 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h10 : p false 4 6 := Classical.byContradiction (fun t => c4861 h t _x14 _x15 _x4 _x3 _x2 _x1)
  have h11 : p false 3 6 := Classical.byContradiction (fun t => c4867 h t _x14 _x15 _x4 _x3 _x2 _x1)
  have h12 : ¬ p false 1 5 := fun t => c532 h _x3 _x1 t h3 h10 h11
  have h13 : ¬ p false 1 2 := fun t => c148 h _x3 _x1 t h2 h10 h11
  have h14 : ¬ p false 1 6 := fun t => c184 h _x2 _x1 t h11 h6 h2
  have h15 : ¬ p false 5 6 := fun t => c640 h _x3 _x2 h2 h3 t h11
  have h16 : p true 1 5 := Classical.byContradiction (fun t => c10 h h12 t)
  have h17 : p true 1 2 := Classical.byContradiction (fun t => c7 h h13 t)
  have h18 : p true 1 6 := Classical.byContradiction (fun t => c11 h h14 t)
  have h19 : ¬ p true 0 3 := fun t => c353 h h8 t h4 h18 h0 h9
  have h20 : ¬ p true 3 5 := fun t => c4868 h t h16 h15 h13 h11 h10 _x14 h0 h1 h3 h4 h5 h7 _x2 _x1
  have h21 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h20)
  have h22 : p false 2 3 := Classical.byContradiction (fun t => c4844 h t h21 h11 _x14 h10 h0 _x4 _x3 _x2 _x1)
  have h23 : ¬ p false 0 6 := fun t => c638 h t _x2 h2 h3 h21 h11
  have h24 : ¬ p false 1 4 := fun t => c56 h _x2 _x1 t h3 h21 h22
  have h25 : p true 0 6 := Classical.byContradiction (fun t => c6 h h23 t)
  have h26 : p true 1 4 := Classical.byContradiction (fun t => c9 h h24 t)
  have h27 : ¬ p true 3 6 := fun t => c375 h h25 h8 h9 h17 h4 t
  have h28 : ¬ p true 2 3 := fun t => c377 h h25 h8 h9 t h4 h18
  have h29 : ¬ p true 0 4 := fun t => c471 h h25 t h26 h16 h9 h0
  have h30 : ¬ p true 4 5 := fun t => c499 h h25 h8 t h26 h17 h0
  have h31 : ¬ p true 4 6 := fun t => c495 h h25 h8 h9 h17 h26 t
  exact c1643 h h19 h28 h20 h27 h29 h1 h30 h31
theorem c4870 (_x38 : p true 3 5) (_x18 : ¬ p false 3 6) (_x20 : ¬ p false 4 6) (_x8 : ¬ p false 1 3) (_x14 : p false 2 5) (_x15 : ¬ p false 2 6) (_x34 : ¬ p true 2 4) (_x19 : p false 4 5) (_x29 : p true 1 3) (_x37 : ¬ p true 3 4) (_x26 : p true 0 5) (_x3 : p false 0 3) (_x1 : p false 0 1) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h3 : ¬ p false 1 5 := fun t => c60 h _x3 _x1 t _x14 h1 h2
  have h4 : p true 1 5 := Classical.byContradiction (fun t => c10 h h3 t)
  have h5 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h6 : ¬ p true 0 2 := fun t => c343 h _x26 t h0 h5 _x29 h4
  have h7 : ¬ p false 1 2 := fun t => c32 h _x3 _x1 t _x14 _x19 h2
  have h8 : p true 1 2 := Classical.byContradiction (fun t => c7 h h7 t)
  have h9 : ¬ p true 0 3 := fun t => c369 h _x26 t h5 h0 h8 h4
  have h10 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h11 : ¬ p true 0 6 := fun t => c379 h t _x26 _x38 _x29 h8 h0
  have h12 : ¬ p true 4 5 := fun t => c785 h _x29 h8 h0 h10 t _x38
  have h13 : ¬ p true 0 1 := fun t => c271 h _x26 t h8 h0 h5 _x38
  have h14 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h11)
  have h15 : p true 1 4 := Classical.byContradiction (fun t => c1056 h h13 h6 h9 h11 t _x34 _x37 h12)
  have h16 : ¬ p false 5 6 := fun t => c682 h h14 _x3 h2 h1 _x14 t
  have h17 : ¬ p true 2 3 := fun t => c847 h h4 h15 h10 h0 t _x38
  have h18 : p false 1 4 := Classical.byContradiction (fun t => c1362 h h7 _x8 t h3 _x15 _x18 _x20 h16)
  have h19 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h17)
  exact c54 h _x3 _x1 h18 _x19 _x14 h19
theorem c4871 (_x18 : ¬ p false 3 6) (_x20 : ¬ p false 4 6) (_x15 : ¬ p false 2 6) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p true 2 4 := fun t => c4853 h t _x4 _x3 _x2 _x1
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h0)
  have h2 : ¬ p true 3 4 := fun t => c4639 h t _x4 _x3 _x2 _x1
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h2)
  have h4 : p false 2 5 := Classical.byContradiction (fun t => c4869 h t _x15 _x4 _x3 _x2 _x1)
  have h5 : ¬ p false 1 5 := fun t => c60 h _x3 _x1 t h4 h1 h3
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c4822 h t _x4 _x3 _x2 _x1)
  have h7 : ¬ p false 1 2 := fun t => c32 h _x3 _x1 t h4 h6 h3
  have h8 : ¬ p false 1 3 := fun t => c40 h _x2 _x1 t h3 h6 h4
  have h9 : p true 1 3 := Classical.byContradiction (fun t => c4738 h t _x4 _x3 _x2 _x1)
  have h10 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h11 : p true 0 5 := Classical.byContradiction (fun t => c5 h h10 t)
  have h12 : ¬ p true 3 5 := fun t => c4870 h t _x18 _x20 h8 h4 _x15 h0 h6 h9 h2 h11 _x3 _x1
  have h13 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h12)
  have h14 : ¬ p false 1 4 := fun t => c52 h _x2 _x1 t h3 h13 h4
  have h15 : p false 0 6 := Classical.byContradiction (fun t => c1366 h h7 h8 h14 h5 t _x15 _x18 _x20)
  have h16 : p false 5 6 := Classical.byContradiction (fun t => c1362 h h7 h8 h14 h5 _x15 _x18 _x20 t)
  exact c682 h h15 _x3 h3 h1 h4 h16
theorem c4872 (_x20 : ¬ p false 4 6) (_x15 : ¬ p false 2 6) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p true 3 4 := fun t => c4639 h t _x4 _x3 _x2 _x1
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h0)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c4822 h t _x4 _x3 _x2 _x1)
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c4869 h t _x15 _x4 _x3 _x2 _x1)
  have h4 : ¬ p false 1 2 := fun t => c32 h _x3 _x1 t h3 h2 h1
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h h4 t)
  have h6 : ¬ p true 2 4 := fun t => c4853 h t _x4 _x3 _x2 _x1
  have h7 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h6)
  have h8 : ¬ p false 1 5 := fun t => c60 h _x3 _x1 t h3 h7 h1
  have h9 : ¬ p false 1 3 := fun t => c40 h _x2 _x1 t h1 h2 h3
  have h10 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h11 : p true 1 3 := Classical.byContradiction (fun t => c4738 h t _x4 _x3 _x2 _x1)
  have h12 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h13 : p true 0 5 := Classical.byContradiction (fun t => c5 h h12 t)
  have h14 : p false 3 6 := Classical.byContradiction (fun t => c4871 h t _x20 _x15 _x4 _x3 _x2 _x1)
  have h15 : ¬ p false 0 6 := fun t => c650 h t _x2 h3 h2 h1 h14
  have h16 : ¬ p false 5 6 := fun t => c654 h _x4 _x2 h3 t h14 h1
  have h17 : p true 0 6 := Classical.byContradiction (fun t => c6 h h15 t)
  have h18 : p false 1 4 := Classical.byContradiction (fun t => c1364 h h4 h9 t h8 h15 _x15 _x20 h16)
  have h19 : ¬ p true 3 5 := fun t => c379 h h17 h13 t h11 h5 h10
  have h20 : ¬ p false 3 5 := fun t => c48 h _x3 _x1 h18 h7 h3 t
  exact c17 h h20 h19
theorem c4873 (_x41 : p true 4 6) (_x6 : p false 0 6) (_x8 : ¬ p false 1 3) (_x1 : p false 0 1) (_x42 : p true 5 6) (_x39 : p true 3 6) (_x11 : ¬ p false 1 6) (_x38 : p true 3 5) (_x14 : p false 2 5) (_x28 : p true 1 2) (_x33 : p true 2 3) (_x3 : p false 0 3) (_x2 : p false 0 2) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c3875 h _x33 _x8 _x39 t _x38 _x11 _x41 _x42 _x14 _x28 _x6 _x3 _x2 _x1)
  exact c749 h h0 _x28 _x33 _x38 _x42 _x41
theorem c4874 (_x38 : p true 3 5) (_x15 : ¬ p false 2 6) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c4738 h t _x4 _x3 _x2 _x1)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h2 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h3 : p true 0 5 := Classical.byContradiction (fun t => c5 h h2 t)
  have h4 : ¬ p true 2 4 := fun t => c4853 h t _x4 _x3 _x2 _x1
  have h5 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h4)
  have h6 : ¬ p true 3 4 := fun t => c4639 h t _x4 _x3 _x2 _x1
  have h7 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h6)
  have h8 : p false 2 5 := Classical.byContradiction (fun t => c4869 h t _x15 _x4 _x3 _x2 _x1)
  have h9 : ¬ p false 1 5 := fun t => c60 h _x3 _x1 t h8 h5 h7
  have h10 : p true 1 5 := Classical.byContradiction (fun t => c10 h h9 t)
  have h11 : p false 4 5 := Classical.byContradiction (fun t => c4822 h t _x4 _x3 _x2 _x1)
  have h12 : p false 4 6 := Classical.byContradiction (fun t => c4872 h t _x15 _x4 _x3 _x2 _x1)
  have h13 : ¬ p false 3 6 := fun t => c652 h _x3 _x2 h8 h11 h12 t
  have h14 : p true 3 6 := Classical.byContradiction (fun t => c18 h h13 t)
  have h15 : ¬ p true 0 2 := fun t => c343 h h3 t h1 h14 h0 h10
  have h16 : ¬ p false 1 2 := fun t => c32 h _x3 _x1 t h8 h11 h7
  have h17 : p true 1 2 := Classical.byContradiction (fun t => c7 h h16 t)
  have h18 : ¬ p true 0 3 := fun t => c369 h h3 t h14 h1 h17 h10
  have h19 : ¬ p false 5 6 := fun t => c656 h _x3 _x2 h8 t h12 h7
  have h20 : p true 5 6 := Classical.byContradiction (fun t => c21 h h19 t)
  have h21 : ¬ p false 1 6 := fun t => c424 h _x2 _x1 t h12 h11 h8
  have h22 : ¬ p false 1 3 := fun t => c40 h _x2 _x1 t h7 h11 h8
  have h23 : ¬ p true 0 6 := fun t => c379 h t h3 _x38 h0 h17 h1
  have h24 : ¬ p true 0 1 := fun t => c271 h h3 t h17 h1 h14 _x38
  have h25 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h23)
  have h26 : ¬ p false 2 3 := fun t => c674 h h25 _x3 t h8 h11 h12
  have h27 : p true 2 3 := Classical.byContradiction (fun t => c12 h h26 t)
  have h28 : ¬ p true 4 6 := fun t => c4873 h t h25 h22 _x1 h20 h14 h21 _x38 h8 h17 h27 _x3 _x2
  have h29 : p true 4 5 := Classical.byContradiction (fun t => c1052 h h24 h15 h18 h23 h4 h6 t h28)
  exact c4801 h _x38 h28 h18 h1 h15 h4 h14 h17 h29 h0 h6 h3
theorem c4875 (_x15 : ¬ p false 2 6) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p true 2 4 := fun t => c4853 h t _x4 _x3 _x2 _x1
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h0)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c4822 h t _x4 _x3 _x2 _x1)
  have h3 : ¬ p true 3 4 := fun t => c4639 h t _x4 _x3 _x2 _x1
  have h4 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h3)
  have h5 : p false 2 5 := Classical.byContradiction (fun t => c4869 h t _x15 _x4 _x3 _x2 _x1)
  have h6 : ¬ p false 1 3 := fun t => c40 h _x2 _x1 t h4 h2 h5
  have h7 : ¬ p false 1 2 := fun t => c32 h _x3 _x1 t h5 h2 h4
  have h8 : ¬ p false 1 5 := fun t => c60 h _x3 _x1 t h5 h1 h4
  have h9 : p false 4 6 := Classical.byContradiction (fun t => c4872 h t _x15 _x4 _x3 _x2 _x1)
  have h10 : ¬ p false 3 6 := fun t => c652 h _x3 _x2 h5 h2 h9 t
  have h11 : ¬ p false 5 6 := fun t => c656 h _x3 _x2 h5 t h9 h4
  have h12 : ¬ p true 3 5 := fun t => c4874 h t _x15 _x4 _x3 _x2 _x1
  have h13 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h12)
  have h14 : ¬ p false 1 4 := fun t => c52 h _x2 _x1 t h4 h13 h5
  have h15 : ¬ p false 0 6 := fun t => c646 h t _x2 h5 h13 h4 h9
  exact c1365 h h7 h6 h14 h8 h15 _x15 h10 h11
theorem c4876 (_x28 : p true 1 2) (_x39 : p true 3 6) (_x38 : p true 3 5) (_x41 : p true 4 6) (_x35 : p true 2 5) (_x32 : p true 1 6) (_x15 : p false 2 6) (_x34 : ¬ p true 2 4) (_x29 : p true 1 3) (_x37 : ¬ p true 3 4) (_x26 : p true 0 5) (_x1 : p false 0 1) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h1 : ¬ p true 0 3 := fun t => c367 h _x26 t _x39 _x32 _x28 _x35
  have h2 : ¬ p true 0 2 := fun t => c319 h _x26 t _x28 _x32 _x39 _x38
  have h3 : ¬ p true 1 4 := fun t => c769 h t _x28 _x35 _x38 _x39 _x41
  have h4 : ¬ p true 0 6 := fun t => c375 h t _x26 _x35 _x28 _x29 _x39
  have h5 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h3)
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c4856 h _x28 h1 h2 h3 t _x39 _x41 _x35 _x34 _x29 _x37 _x26)
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h4)
  have h8 : ¬ p false 2 3 := fun t => c170 h h7 _x1 h5 h0 t _x15
  have h9 : ¬ p true 2 3 := fun t => c303 h _x26 h6 _x32 _x39 t _x35
  exact c12 h h8 h9
theorem c4877 (_x18 : ¬ p false 3 6) (_x38 : p true 3 5) (_x20 : ¬ p false 4 6) (_x14 : ¬ p false 2 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c5 h h0 t)
  have h2 : p true 1 3 := Classical.byContradiction (fun t => c4738 h t _x4 _x3 _x2 _x1)
  have h3 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h4 : ¬ p true 2 4 := fun t => c4853 h t _x4 _x3 _x2 _x1
  have h5 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h4)
  have h6 : ¬ p true 3 4 := fun t => c4639 h t _x4 _x3 _x2 _x1
  have h7 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h6)
  have h8 : p false 2 6 := Classical.byContradiction (fun t => c4875 h t _x4 _x3 _x2 _x1)
  have h9 : ¬ p false 1 6 := fun t => c180 h _x3 _x1 t h8 h5 h7
  have h10 : p true 1 6 := Classical.byContradiction (fun t => c11 h h9 t)
  have h11 : ¬ p true 0 4 := fun t => c607 h h1 t h3 h10 h2 _x38
  have h12 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h13 : p false 4 5 := Classical.byContradiction (fun t => c4822 h t _x4 _x3 _x2 _x1)
  have h14 : ¬ p false 5 6 := fun t => c668 h _x3 _x2 h8 t h13 h7
  have h15 : p true 5 6 := Classical.byContradiction (fun t => c21 h h14 t)
  have h16 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h17 : ¬ p true 1 2 := fun t => c4876 h t h16 _x38 h3 h12 h10 h8 h4 h2 h6 h1 _x1
  have h18 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h17)
  have h19 : ¬ p false 1 5 := fun t => c80 h _x3 _x2 h18 t h13 h7
  have h20 : ¬ p false 3 5 := fun t => c28 h _x3 _x1 h18 h5 h13 t
  have h21 : p true 1 5 := Classical.byContradiction (fun t => c10 h h19 t)
  have h22 : p false 0 6 := Classical.byContradiction (fun t => c1884 h h0 h19 _x14 h20 t h9 _x18 _x20)
  have h23 : ¬ p false 1 4 := fun t => c242 h h22 _x3 h7 t h18 h8
  have h24 : p true 1 4 := Classical.byContradiction (fun t => c9 h h23 t)
  have h25 : ¬ p true 2 6 := fun t => c813 h h24 h2 _x38 h12 t h3
  have h26 : ¬ p true 0 3 := fun t => c583 h h1 t h16 h3 h24 h21
  have h27 : ¬ p true 0 1 := fun t => c523 h h1 t h24 h3 h16 _x38
  have h28 : ¬ p true 0 6 := fun t => c615 h t h1 _x38 h2 h24 h3
  have h29 : ¬ p true 2 3 := fun t => c797 h h24 h2 t h12 h15 h3
  exact c955 h h27 h26 h11 h28 h17 h29 h4 h25
theorem c4878 (_x18 : p false 3 6) (_x14 : ¬ p false 2 5) (_x11 : ¬ p false 1 6) (_x21 : ¬ p false 5 6) (_x15 : p false 2 6) (_x13 : p false 2 4) (_x19 : p false 4 5) (_x16 : p false 3 4) (_x5 : ¬ p false 0 5) (_x4 : p false 0 4) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 1 2 := fun t => c150 h _x4 _x1 t _x15 _x18 _x16
  have h1 : ¬ p false 1 3 := fun t => c162 h _x4 _x1 t _x18 _x15 _x13
  have h2 : ¬ p false 3 5 := fun t => c660 h _x4 _x2 _x15 _x18 t _x19
  have h3 : ¬ p false 1 4 := fun t => c172 h _x2 _x1 t _x16 _x18 _x15
  exact c1315 h h0 h1 h3 _x11 _x5 _x14 h2 _x21
theorem c4879 (_x17 : p false 3 5) (_x39 : p true 3 6) (_x35 : p true 2 5) (_x15 : p false 2 6) (_x13 : p false 2 4) (_x19 : p false 4 5) (_x29 : p true 1 3) (_x26 : p true 0 5) (_x3 : p false 0 3) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 1 2 := fun t => c28 h _x3 _x1 t _x13 _x19 _x17
  have h1 : ¬ p false 0 6 := fun t => c694 h t _x3 _x17 _x19 _x13 _x15
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h h0 t)
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c6 h h1 t)
  exact c375 h h3 _x26 _x35 h2 _x29 _x39
theorem c4880 (_x14 : ¬ p false 2 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p true 2 4 := fun t => c4853 h t _x4 _x3 _x2 _x1
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h0)
  have h2 : ¬ p true 3 4 := fun t => c4639 h t _x4 _x3 _x2 _x1
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h2)
  have h4 : p false 2 6 := Classical.byContradiction (fun t => c4875 h t _x4 _x3 _x2 _x1)
  have h5 : ¬ p false 1 6 := fun t => c180 h _x3 _x1 t h4 h1 h3
  have h6 : p true 1 6 := Classical.byContradiction (fun t => c11 h h5 t)
  have h7 : p false 4 5 := Classical.byContradiction (fun t => c4822 h t _x4 _x3 _x2 _x1)
  have h8 : ¬ p false 5 6 := fun t => c668 h _x3 _x2 h4 t h7 h3
  have h9 : p true 5 6 := Classical.byContradiction (fun t => c21 h h8 t)
  have h10 : p true 1 3 := Classical.byContradiction (fun t => c4738 h t _x4 _x3 _x2 _x1)
  have h11 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h12 : p true 0 5 := Classical.byContradiction (fun t => c5 h h11 t)
  have h13 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h14 : ¬ p false 3 6 := fun t => c4878 h t _x14 h5 h8 h4 h1 h7 h3 h11 _x4 _x2 _x1
  have h15 : p true 3 6 := Classical.byContradiction (fun t => c18 h h14 t)
  have h16 : ¬ p false 3 5 := fun t => c4879 h t h15 h13 h4 h1 h7 h10 h12 _x3 _x1
  have h17 : p true 3 5 := Classical.byContradiction (fun t => c17 h h16 t)
  have h18 : p false 4 6 := Classical.byContradiction (fun t => c4877 h h14 h17 t _x14 _x4 _x3 _x2 _x1)
  have h19 : ¬ p false 1 2 := fun t => c152 h _x3 _x1 t h4 h18 h3
  have h20 : ¬ p false 1 3 := fun t => c160 h _x2 _x1 t h3 h18 h4
  have h21 : ¬ p false 1 5 := fun t => c412 h _x2 _x1 t h7 h18 h4
  have h22 : p true 1 2 := Classical.byContradiction (fun t => c7 h h19 t)
  have h23 : ¬ p false 2 3 := fun t => c4599 h t h16 h4 h7 h18 h5 h19 _x14 h20 h11 _x4 _x3 _x1
  have h24 : p true 1 5 := Classical.byContradiction (fun t => c10 h h21 t)
  have h25 : ¬ p true 0 3 := fun t => c367 h h12 t h15 h6 h22 h13
  have h26 : ¬ p true 0 6 := fun t => c375 h t h12 h13 h22 h10 h15
  have h27 : ¬ p true 4 6 := fun t => c4876 h h22 h15 h17 t h13 h6 h4 h0 h10 h2 h12 _x1
  have h28 : p true 2 3 := Classical.byContradiction (fun t => c12 h h23 t)
  have h29 : ¬ p true 4 5 := fun t => c4798 h h28 h25 h26 h27 h13 h24 h6 h0 h15 t h2 h12
  have h30 : ¬ p true 0 1 := fun t => c265 h h12 t h22 h28 h15 h9
  exact c3749 h h30 h29 h24 h28 h17 h2 h0 h6 h10 h27 h9 h13 h22
theorem c4881 (_x4 : p false 0 4) (_x3 : p false 0 3) (_x1 : p false 0 1) (_x2 : p false 0 2) : False := by
  have h0 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c5 h h0 t)
  have h2 : ¬ p true 3 4 := fun t => c4639 h t _x4 _x3 _x2 _x1
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h2)
  have h4 : p true 1 3 := Classical.byContradiction (fun t => c4738 h t _x4 _x3 _x2 _x1)
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c4822 h t _x4 _x3 _x2 _x1)
  have h6 : ¬ p true 2 4 := fun t => c4853 h t _x4 _x3 _x2 _x1
  have h7 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h6)
  have h8 : p false 2 6 := Classical.byContradiction (fun t => c4875 h t _x4 _x3 _x2 _x1)
  have h9 : ¬ p false 5 6 := fun t => c668 h _x3 _x2 h8 t h5 h3
  have h10 : p true 5 6 := Classical.byContradiction (fun t => c21 h h9 t)
  have h11 : p false 2 5 := Classical.byContradiction (fun t => c4880 h t _x4 _x3 _x2 _x1)
  have h12 : ¬ p false 1 3 := fun t => c40 h _x2 _x1 t h3 h5 h11
  have h13 : ¬ p false 1 2 := fun t => c32 h _x3 _x1 t h11 h5 h3
  have h14 : ¬ p false 3 6 := fun t => c700 h _x4 _x3 t h8 h11 h5
  have h15 : ¬ p false 0 6 := fun t => c686 h t _x3 h3 h5 h11 h8
  have h16 : ¬ p false 1 5 := fun t => c60 h _x3 _x1 t h11 h7 h3
  have h17 : p true 1 2 := Classical.byContradiction (fun t => c7 h h13 t)
  have h18 : p true 3 6 := Classical.byContradiction (fun t => c18 h h14 t)
  have h19 : p true 0 6 := Classical.byContradiction (fun t => c6 h h15 t)
  have h20 : p true 1 5 := Classical.byContradiction (fun t => c10 h h16 t)
  have h21 : ¬ p true 0 2 := fun t => c313 h h1 t h17 h4 h18 h10
  have h22 : ¬ p true 2 3 := fun t => c371 h h19 h1 h20 h17 t h18
  have h23 : ¬ p true 2 5 := fun t => c375 h h19 h1 t h17 h4 h18
  have h24 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h22)
  have h25 : ¬ p false 1 4 := fun t => c54 h _x3 _x1 t h5 h11 h24
  have h26 : p true 1 4 := Classical.byContradiction (fun t => c9 h h25 t)
  have h27 : p false 4 6 := Classical.byContradiction (fun t => c1363 h h13 h12 h25 h16 h15 h14 t h9)
  have h28 : ¬ p true 0 4 := fun t => c589 h h1 t h26 h4 h18 h10
  have h29 : ¬ p true 4 5 := fun t => c619 h h19 h1 t h26 h4 h18
  have h30 : ¬ p false 3 5 := fun t => c664 h _x3 _x2 h8 h27 h5 t
  have h31 : p true 3 5 := Classical.byContradiction (fun t => c17 h h30 t)
  have h32 : ¬ p true 2 6 := fun t => c379 h h19 h1 h31 h4 h17 t
  have h33 : ¬ p true 4 6 := fun t => c615 h h19 h1 h31 h4 h26 t
  exact c1493 h h21 h22 h23 h32 h28 h2 h29 h33
theorem c4882 (_x28 : p true 1 2) (_x40 : p true 4 5) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) (_x26 : ¬ p true 0 5) (_x34 : p true 2 4) (_x23 : ¬ p true 0 2) (_x39 : p true 3 6) (_x24 : ¬ p true 0 3) (_x38 : p true 3 5) (_x41 : p true 4 6) (_x35 : p true 2 5) : False := by
  have h0 : ¬ p true 1 5 := fun t => c763 h t _x28 _x34 _x41 _x39 _x38
  have h1 : ¬ p true 1 4 := fun t => c769 h t _x28 _x35 _x38 _x39 _x41
  have h2 : ¬ p true 1 6 := fun t => c759 h t _x28 _x34 _x40 _x38 _x39
  exact c897 h _x23 _x24 _x26 _x27 _x29 h1 h0 h2
theorem c4883 (_x37 : p true 3 4) (_x19 : ¬ p false 4 5) (_x29 : ¬ p true 1 3) (_x34 : p true 2 4) (_x18 : ¬ p false 3 6) (_x38 : p true 3 5) (_x20 : ¬ p false 4 6) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) (_x25 : p true 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h3 : ¬ p true 0 3 := fun t => c693 h _x25 t _x38 h0 h2 h1
  have h4 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h5 : ¬ p true 0 2 := fun t => c649 h _x25 t h0 _x38 h4 h1
  have h6 : ¬ p true 0 5 := fun t => c713 h t _x25 _x34 h2 h4 _x38
  have h7 : ¬ p true 0 6 := fun t => c711 h t _x25 _x34 h0 _x38 h4
  have h8 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h9 : ¬ p true 1 2 := fun t => c4882 h t h8 _x29 h7 h6 _x34 h5 h4 h3 _x38 h1 h0
  have h10 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h9)
  have h11 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h12 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h7)
  have h13 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h6)
  have h14 : ¬ p true 5 6 := fun t => c2033 h _x25 h2 _x37 _x38 h4 h8 h1 t
  have h15 : ¬ p true 2 3 := fun t => c2945 h _x29 h3 h5 _x34 h2 h1 h8 h4 _x38 _x37 h0 t
  have h16 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h14)
  have h17 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h15)
  have h18 : ¬ p false 3 5 := fun t => c4377 h h10 h12 _x38 h16 t h1 h0 _x34 _x3 _x2
  have h19 : ¬ p false 1 6 := fun t => c356 h h13 _x3 h17 h10 t h16
  have h20 : ¬ p false 1 5 := fun t => c322 h h12 _x2 h17 h11 t h16
  exact c1862 h h20 _x14 h18 _x19 h19 _x15 _x18 _x20
theorem c4884 (_x21 : p false 5 6) (_x11 : p false 1 6) (_x16 : p false 3 4) (_x28 : ¬ p true 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) (_x26 : ¬ p true 0 5) (_x34 : p true 2 4) (_x23 : ¬ p true 0 2) (_x39 : p true 3 6) (_x24 : ¬ p true 0 3) (_x38 : p true 3 5) (_x35 : p true 2 5) (_x3 : p false 0 3) (_x2 : p false 0 2) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h3 : ¬ p false 1 4 := fun t => c564 h h2 _x3 _x16 t _x11 _x21
  have h4 : p true 1 4 := Classical.byContradiction (fun t => c9 h h3 t)
  have h5 : ¬ p true 1 5 := fun t => c4055 h h0 t h4 h1 _x34 _x38 _x21 h2 _x3 _x2
  have h6 : ¬ p true 1 6 := fun t => c831 h t h4 _x34 _x35 _x38 _x39
  exact c899 h _x23 _x24 _x26 _x27 _x28 _x29 h5 h6
theorem c4885 (_x30 : p true 1 4) (_x28 : ¬ p true 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) (_x26 : ¬ p true 0 5) (_x34 : p true 2 4) (_x23 : ¬ p true 0 2) (_x39 : p true 3 6) (_x24 : ¬ p true 0 3) (_x38 : p true 3 5) (_x35 : p true 2 5) (_x36 : p true 2 6) : False := by
  have h0 : ¬ p true 1 5 := fun t => c833 h t _x30 _x34 _x36 _x39 _x38
  have h1 : ¬ p true 1 6 := fun t => c831 h t _x30 _x34 _x35 _x38 _x39
  exact c899 h _x23 _x24 _x26 _x27 _x28 _x29 h0 h1
theorem c4886 (_x11 : p false 1 6) (_x30 : ¬ p true 1 4) (_x16 : p false 3 4) (_x40 : p true 4 5) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) (_x26 : ¬ p true 0 5) (_x34 : p true 2 4) (_x23 : ¬ p true 0 2) (_x39 : p true 3 6) (_x24 : ¬ p true 0 3) (_x38 : p true 3 5) (_x41 : p true 4 6) (_x35 : p true 2 5) (_x3 : p false 0 3) (_x2 : p false 0 2) : False := by
  have h0 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h1 : ¬ p true 1 2 := fun t => c4882 h t _x40 _x29 _x27 _x26 _x34 _x23 _x39 _x24 _x38 _x41 _x35
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h3 : ¬ p false 5 6 := fun t => c4884 h t _x11 _x16 h1 _x29 _x27 _x26 _x34 _x23 _x39 _x24 _x38 _x35 _x3 _x2
  have h4 : p true 5 6 := Classical.byContradiction (fun t => c21 h h3 t)
  have h5 : ¬ p true 2 3 := fun t => c3022 h _x27 _x30 t _x29 _x24 _x38 h4 _x34 _x39 _x41 _x40 _x35
  have h6 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h5)
  exact c206 h h2 _x2 h6 _x16 h0 _x11
theorem c4887 (_x19 : ¬ p false 4 5) (_x29 : ¬ p true 1 3) (_x34 : p true 2 4) (_x18 : ¬ p false 3 6) (_x38 : p true 3 5) (_x20 : ¬ p false 4 6) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) (_x25 : p true 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) : False := by
  have h0 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h2 : ¬ p true 0 5 := fun t => c713 h t _x25 _x34 h1 h0 _x38
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h5 : ¬ p true 0 6 := fun t => c711 h t _x25 _x34 h4 _x38 h0
  have h6 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h7 : ¬ p true 0 2 := fun t => c649 h _x25 t h4 _x38 h0 h6
  have h8 : ¬ p true 0 3 := fun t => c693 h _x25 t _x38 h4 h1 h6
  have h9 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h10 : ¬ p true 1 2 := fun t => c4882 h t h9 _x29 h5 h2 _x34 h7 h0 h8 _x38 h6 h4
  have h11 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h10)
  have h12 : ¬ p true 3 4 := fun t => c4883 h t _x19 _x29 _x34 _x18 _x38 _x20 _x14 _x15 _x25 _x3 _x2
  have h13 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h12)
  have h14 : ¬ p true 1 4 := fun t => c4885 h t h10 _x29 h5 h2 _x34 h7 h0 h8 _x38 h4 h1
  have h15 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h14)
  have h16 : p true 1 6 := Classical.byContradiction (fun t => c900 h h7 h8 h2 h5 h10 _x29 h14 t)
  have h17 : p true 1 5 := Classical.byContradiction (fun t => c901 h h7 h8 h2 h5 h10 _x29 h14 t)
  have h18 : ¬ p false 1 6 := fun t => c4886 h t h14 h13 h9 _x29 h5 h2 _x34 h7 h0 h8 _x38 h6 h4 _x3 _x2
  have h19 : ¬ p true 2 3 := fun t => c855 h h16 h17 _x38 t _x34 h6
  have h20 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h19)
  have h21 : ¬ p false 1 5 := fun t => c86 h h3 _x2 h20 h13 h15 t
  have h22 : ¬ p false 3 5 := fun t => c74 h h3 _x2 h11 h15 h13 t
  exact c1862 h h21 _x14 h22 _x19 h18 _x15 _x18 _x20
theorem c4888 (_x16 : p false 3 4) (_x21 : ¬ p false 5 6) (_x34 : p true 2 4) (_x14 : ¬ p false 2 5) (_x41 : p true 4 6) (_x19 : p false 4 5) (_x2 : p false 0 2) (_x38 : p true 3 5) (_x8 : p false 1 3) (_x32 : p true 1 6) (_x9 : p false 1 4) (_x6 : p false 0 6) (_x5 : p false 0 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c3398 h _x9 _x14 _x19 _x41 _x21 _x8 _x16 _x38 _x32 _x34 t _x6 _x5 _x2)
  exact c70 h _x5 _x2 h0 _x8 _x16 _x19
theorem c4889 (_x28 : p true 1 2) (_x19 : p false 4 5) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) (_x26 : ¬ p true 0 5) (_x34 : p true 2 4) (_x23 : ¬ p true 0 2) (_x39 : p true 3 6) (_x24 : ¬ p true 0 3) (_x38 : p true 3 5) (_x41 : p true 4 6) (_x14 : ¬ p false 2 5) (_x3 : p false 0 3) (_x2 : p false 0 2) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h4 : ¬ p true 1 5 := fun t => c763 h t _x28 _x34 _x41 _x39 _x38
  have h5 : ¬ p true 1 4 := fun t => c769 h t _x28 h3 _x38 _x39 _x41
  have h6 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h5)
  have h7 : p true 1 6 := Classical.byContradiction (fun t => c897 h _x23 _x24 _x26 _x27 _x29 h5 h4 t)
  have h8 : ¬ p false 5 6 := fun t => c550 h h1 _x3 h0 h6 _x19 t
  have h9 : ¬ p true 3 4 := fun t => c767 h h7 _x28 h3 _x38 t _x41
  have h10 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h9)
  exact c4888 h h10 h8 _x34 _x14 _x41 _x19 _x2 _x38 h0 h7 h6 h1 h2
theorem c4890 (_x29 : ¬ p true 1 3) (_x34 : p true 2 4) (_x18 : ¬ p false 3 6) (_x38 : p true 3 5) (_x20 : ¬ p false 4 6) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) (_x25 : p true 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) : False := by
  have h0 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h2 : ¬ p true 0 5 := fun t => c713 h t _x25 _x34 h1 h0 _x38
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h5 : ¬ p true 0 6 := fun t => c711 h t _x25 _x34 h4 _x38 h0
  have h6 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h7 : ¬ p true 0 2 := fun t => c649 h _x25 t h4 _x38 h0 h6
  have h8 : ¬ p true 0 3 := fun t => c693 h _x25 t _x38 h4 h1 h6
  have h9 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h10 : p false 4 5 := Classical.byContradiction (fun t => c4887 h t _x29 _x34 _x18 _x38 _x20 _x14 _x15 _x25 _x3 _x2)
  have h11 : ¬ p true 1 2 := fun t => c4889 h t h10 _x29 h5 h2 _x34 h7 h0 h8 _x38 h6 _x14 _x3 _x2
  have h12 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h11)
  have h13 : ¬ p true 1 4 := fun t => c4885 h t h11 _x29 h5 h2 _x34 h7 h0 h8 _x38 h4 h1
  have h14 : ¬ p false 3 4 := fun t => c70 h h3 _x2 h12 h9 t h10
  have h15 : p true 1 6 := Classical.byContradiction (fun t => c900 h h7 h8 h2 h5 h11 _x29 h13 t)
  have h16 : p true 1 5 := Classical.byContradiction (fun t => c901 h h7 h8 h2 h5 h11 _x29 h13 t)
  have h17 : p true 3 4 := Classical.byContradiction (fun t => c16 h h14 t)
  exact c857 h h15 h16 _x38 h17 _x34 h1
theorem c4891 (_x34 : p true 2 4) (_x18 : ¬ p false 3 6) (_x38 : p true 3 5) (_x20 : ¬ p false 4 6) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : ¬ p false 0 4 := fun t => c4881 h t _x3 _x1 _x2
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c4 h h1 t)
  have h3 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h4 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h5 : ¬ p true 0 2 := fun t => c649 h h2 t h0 _x38 h4 h3
  have h6 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h7 : ¬ p true 0 3 := fun t => c693 h h2 t _x38 h0 h6 h3
  have h8 : ¬ p true 0 5 := fun t => c713 h t h2 _x34 h6 h4 _x38
  have h9 : ¬ p true 0 6 := fun t => c711 h t h2 _x34 h0 _x38 h4
  have h10 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h8)
  have h11 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h9)
  have h12 : p true 1 3 := Classical.byContradiction (fun t => c4890 h t _x34 _x18 _x38 _x20 _x14 _x15 h2 _x3 _x2)
  have h13 : ¬ p true 1 4 := fun t => c813 h t h12 _x38 h0 h6 h3
  have h14 : ¬ p true 1 5 := fun t => c823 h t h12 h4 h3 _x34 h0
  have h15 : ¬ p true 1 6 := fun t => c811 h t h12 _x38 h0 _x34 h3
  have h16 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h13)
  have h17 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h15)
  have h18 : p true 1 2 := Classical.byContradiction (fun t => c898 h h5 h7 h8 h9 t h13 h14 h15)
  have h19 : ¬ p true 5 6 := fun t => c765 h h12 h18 _x34 h3 t _x38
  have h20 : ¬ p true 4 5 := fun t => c773 h h12 h18 h0 t h3 h4
  have h21 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h19)
  have h22 : ¬ p false 2 4 := fun t => c3473 h h15 h12 h19 _x38 t h6 h0 h18 h10 _x3 _x2 _x1
  have h23 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h20)
  have h24 : ¬ p false 1 2 := fun t => c430 h h11 _x2 t h16 h23 h21
  have h25 : ¬ p false 3 4 := fun t => c564 h h10 _x3 t h16 h17 h21
  have h26 : ¬ p false 1 3 := fun t => c550 h h11 _x3 t h16 h23 h21
  have h27 : ¬ p false 3 5 := fun t => c574 h h11 _x3 t h23 h16 h17
  exact c1412 h h24 h22 _x14 _x15 h26 h25 h27 _x18
theorem c4892 (_x37 : p true 3 4) (_x28 : p true 1 2) (_x26 : ¬ p true 0 5) (_x40 : p true 4 5) (_x29 : ¬ p true 1 3) (_x39 : p true 3 6) (_x38 : p true 3 5) (_x41 : p true 4 6) (_x35 : p true 2 5) (_x36 : p true 2 6) (_x25 : p true 0 4) : False := by
  have h0 : ¬ p true 1 4 := fun t => c769 h t _x28 _x35 _x38 _x39 _x41
  have h1 : ¬ p true 0 2 := fun t => c649 h _x25 t _x35 _x38 _x39 _x41
  have h2 : ¬ p true 0 3 := fun t => c693 h _x25 t _x38 _x35 _x36 _x41
  have h3 : ¬ p true 0 6 := fun t => c719 h t _x25 _x37 _x38 _x35 _x36
  have h4 : ¬ p true 1 6 := fun t => c771 h t _x28 _x35 _x40 _x37 _x39
  have h5 : ¬ p true 1 5 := fun t => c783 h t _x28 _x36 _x41 _x37 _x38
  exact c897 h h1 h2 _x26 h3 _x29 h0 h5 h4
theorem c4893 (_x28 : p true 1 2) (_x26 : ¬ p true 0 5) (_x19 : ¬ p false 4 5) (_x29 : ¬ p true 1 3) (_x13 : p false 2 4) (_x18 : ¬ p false 3 6) (_x38 : p true 3 5) (_x20 : ¬ p false 4 6) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) (_x25 : p true 0 4) (_x2 : p false 0 2) : False := by
  have h0 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h5 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h6 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h7 : ¬ p true 1 4 := fun t => c769 h t _x28 h5 _x38 h3 h4
  have h8 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h7)
  have h9 : ¬ p false 3 5 := fun t => c90 h h0 _x2 _x13 h8 h2 t
  have h10 : ¬ p true 3 4 := fun t => c4892 h t _x28 _x26 h1 _x29 h3 _x38 h4 h5 h6 _x25
  have h11 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h10)
  have h12 : ¬ p false 1 5 := fun t => c94 h h0 _x2 _x13 h11 h2 t
  have h13 : p false 1 6 := Classical.byContradiction (fun t => c1862 h h12 _x14 h9 _x19 t _x15 _x18 _x20)
  have h14 : p false 0 6 := Classical.byContradiction (fun t => c1863 h h12 _x14 h9 _x19 t _x15 _x18 _x20)
  exact c214 h h14 _x2 _x13 h11 h2 h13
theorem c4894 (_x9 : p false 1 4) (_x17 : ¬ p false 3 5) (_x21 : p false 5 6) (_x6 : p false 0 6) (_x5 : p false 0 5) (_x19 : ¬ p false 4 5) (_x13 : p false 2 4) (_x18 : ¬ p false 3 6) (_x20 : ¬ p false 4 6) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) (_x2 : p false 0 2) : False := by
  have h0 : ¬ p false 1 5 := fun t => c442 h _x6 _x2 _x13 _x9 t _x21
  have h1 : ¬ p false 1 6 := fun t => c444 h _x5 _x2 _x13 _x9 t _x21
  exact c1862 h h0 _x14 _x17 _x19 h1 _x15 _x18 _x20
theorem c4895 (_x37 : p true 3 4) (_x26 : ¬ p true 0 5) (_x19 : ¬ p false 4 5) (_x29 : ¬ p true 1 3) (_x13 : p false 2 4) (_x18 : ¬ p false 3 6) (_x38 : p true 3 5) (_x20 : ¬ p false 4 6) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) (_x25 : p true 0 4) (_x2 : p false 0 2) : False := by
  have h0 : ¬ p true 1 2 := fun t => c4893 h t _x26 _x19 _x29 _x13 _x18 _x38 _x20 _x14 _x15 _x25 _x2
  have h1 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h0)
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h5 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h6 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h7 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h8 : ¬ p true 0 2 := fun t => c649 h _x25 t h5 _x38 h7 h6
  have h9 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h10 : ¬ p true 0 3 := fun t => c693 h _x25 t _x38 h5 h9 h6
  have h11 : ¬ p true 0 6 := fun t => c719 h t _x25 _x37 _x38 h5 h9
  have h12 : ¬ p true 5 6 := fun t => c2033 h _x25 h9 _x37 _x38 h7 h3 h6 t
  have h13 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h11)
  have h14 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h12)
  have h15 : ¬ p false 3 5 := fun t => c310 h h13 _x2 h1 h4 t h14
  have h16 : ¬ p false 1 4 := fun t => c4894 h t h15 h14 h13 h2 _x19 _x13 _x18 _x20 _x14 _x15 _x2
  have h17 : p true 1 4 := Classical.byContradiction (fun t => c9 h h16 t)
  have h18 : ¬ p true 1 5 := fun t => c841 h t h17 _x37 h7 h9 h5
  have h19 : ¬ p true 1 6 := fun t => c839 h t h17 _x37 _x38 h5 h9
  exact c899 h h8 h10 _x26 h11 h0 _x29 h18 h19
theorem c4896 (_x26 : ¬ p true 0 5) (_x19 : ¬ p false 4 5) (_x29 : ¬ p true 1 3) (_x18 : ¬ p false 3 6) (_x38 : p true 3 5) (_x20 : ¬ p false 4 6) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : ¬ p true 2 4 := fun t => c4891 h t _x18 _x38 _x20 _x14 _x15 _x3 _x2 _x1
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h1)
  have h3 : ¬ p false 0 4 := fun t => c4881 h t _x3 _x1 _x2
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c4 h h3 t)
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h6 : ¬ p true 1 2 := fun t => c4893 h t _x26 _x19 _x29 h2 _x18 _x38 _x20 _x14 _x15 h4 _x2
  have h7 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h6)
  have h8 : ¬ p true 3 4 := fun t => c4895 h t _x26 _x19 _x29 h2 _x18 _x38 _x20 _x14 _x15 h4 _x2
  have h9 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h8)
  have h10 : ¬ p false 1 5 := fun t => c94 h h5 _x2 h2 h9 h0 t
  have h11 : ¬ p false 3 5 := fun t => c26 h h5 _x1 h7 h2 h9 t
  have h12 : ¬ p false 0 6 := fun t => c3049 h h2 _x14 _x19 _x15 _x20 h9 _x18 h7 t h5 _x3 _x1
  exact c1863 h h10 _x14 h11 _x19 h12 _x15 _x18 _x20
theorem c4897 (_x28 : p true 1 2) (_x26 : p true 0 5) (_x19 : ¬ p false 4 5) (_x8 : p false 1 3) (_x13 : p false 2 4) (_x18 : ¬ p false 3 6) (_x20 : ¬ p false 4 6) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) (_x25 : p true 0 4) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : ¬ p true 3 4 := fun t => c721 h _x26 _x25 t h0 h1 h2
  have h4 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h3)
  have h5 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h6 : ¬ p true 1 6 := fun t => c487 h _x26 _x25 h5 t _x28 h2
  have h7 : ¬ p true 1 5 := fun t => c489 h _x26 _x25 h5 h1 _x28 t
  have h8 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h6)
  have h9 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h7)
  have h10 : ¬ p false 0 6 := fun t => c214 h t _x2 _x13 h4 _x8 h8
  have h11 : ¬ p false 0 5 := fun t => c94 h t _x2 _x13 h4 _x8 h9
  have h12 : ¬ p false 3 5 := fun t => c64 h _x2 _x1 h9 t h4 _x13
  exact c1868 h h11 _x14 h12 _x19 h10 _x15 _x18 _x20
theorem c4898 (_x6 : p false 0 6) (_x7 : p false 1 2) (_x16 : p false 3 4) (_x19 : ¬ p false 4 5) (_x13 : p false 2 4) (_x18 : ¬ p false 3 6) (_x20 : ¬ p false 4 6) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 0 5 := fun t => c3049 h _x13 _x14 _x19 _x15 _x20 _x16 _x18 _x7 _x6 t _x3 _x1
  have h1 : ¬ p false 1 6 := fun t => c244 h _x6 _x3 _x16 _x13 _x7 t
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c2378 h _x20 _x1 t h0 _x19 _x7 h1 _x13 _x14 _x15 _x16)
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c1877 h h0 t _x14 _x19 h1 _x15 _x18 _x20)
  exact c64 h _x2 _x1 h3 h2 _x16 _x13
theorem c4899 (_x5 : p false 0 5) (_x9 : p false 1 4) (_x6 : ¬ p false 0 6) (_x7 : p false 1 2) (_x16 : p false 3 4) (_x12 : p false 2 3) (_x19 : ¬ p false 4 5) (_x13 : p false 2 4) (_x18 : ¬ p false 3 6) (_x20 : ¬ p false 4 6) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 1 5 := fun t => c86 h _x5 _x2 _x12 _x16 _x9 t
  have h1 : ¬ p false 3 5 := fun t => c26 h _x5 _x1 _x7 _x13 _x16 t
  exact c1863 h h0 _x14 h1 _x19 _x6 _x15 _x18 _x20
theorem c4900 (_x19 : ¬ p false 4 5) (_x29 : ¬ p true 1 3) (_x18 : ¬ p false 3 6) (_x38 : p true 3 5) (_x20 : ¬ p false 4 6) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : ¬ p true 2 4 := fun t => c4891 h t _x18 _x38 _x20 _x14 _x15 _x3 _x2 _x1
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h1)
  have h3 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h5 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h6 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h7 : ¬ p false 0 4 := fun t => c4881 h t _x3 _x1 _x2
  have h8 : p true 0 4 := Classical.byContradiction (fun t => c4 h h7 t)
  have h9 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h10 : p true 0 5 := Classical.byContradiction (fun t => c4896 h t _x19 _x29 _x18 _x38 _x20 _x14 _x15 _x3 _x2 _x1)
  have h11 : ¬ p true 2 3 := fun t => c727 h h10 h8 h4 h6 t _x38
  have h12 : ¬ p true 3 4 := fun t => c721 h h10 h8 t h3 h6 h5
  have h13 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h11)
  have h14 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h12)
  have h15 : ¬ p true 1 2 := fun t => c4897 h t h10 _x19 h0 h2 _x18 _x20 _x14 _x15 h8 _x2 _x1
  have h16 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h15)
  have h17 : ¬ p false 0 6 := fun t => c4898 h t h16 h14 _x19 h2 _x18 _x20 _x14 _x15 _x3 _x2 _x1
  have h18 : p true 0 6 := Classical.byContradiction (fun t => c6 h h17 t)
  have h19 : ¬ p true 1 4 := fun t => c2359 h h1 _x29 h5 h11 t h18 h14 _x38 h3 h9 h4
  have h20 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h19)
  have h21 : ¬ p false 0 5 := fun t => c4899 h t h20 h17 h16 h14 h13 _x19 h2 _x18 _x20 _x14 _x15 _x2 _x1
  have h22 : p false 3 5 := Classical.byContradiction (fun t => c1948 h _x15 _x18 _x20 h21 h13 _x19 _x14 t _x3 h20 h2)
  have h23 : p false 1 5 := Classical.byContradiction (fun t => c1878 h h21 t _x14 _x19 h17 _x15 _x18 _x20)
  exact c64 h _x2 _x1 h23 h22 h14 h2
theorem c4901 (_x26 : ¬ p true 0 5) (_x22 : ¬ p true 0 1) (_x31 : p true 1 5) (_x19 : p false 4 5) (_x8 : p false 1 3) (_x34 : ¬ p true 2 4) (_x23 : ¬ p true 0 2) (_x39 : p true 3 6) (_x38 : p true 3 5) (_x41 : p true 4 6) (_x35 : p true 2 5) (_x36 : p true 2 6) (_x3 : p false 0 3) (_x1 : p false 0 1) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h2 : ¬ p false 2 3 := fun t => c34 h h1 _x1 _x8 t h0 _x19
  have h3 : ¬ p false 1 2 := fun t => c106 h h1 _x3 _x8 t h0 _x19
  have h4 : p true 2 3 := Classical.byContradiction (fun t => c12 h h2 t)
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h h3 t)
  have h6 : ¬ p true 1 4 := fun t => c849 h _x31 t _x41 _x39 h4 _x35
  have h7 : ¬ p true 3 4 := fun t => c783 h _x31 h5 _x36 _x41 t _x38
  have h8 : ¬ p true 4 5 := fun t => c751 h _x31 h5 h4 _x39 _x41 t
  exact c3528 h _x26 _x23 _x22 h8 h6 _x31 h7 _x38 _x34 _x36 h5
theorem c4902 (_x29 : ¬ p true 1 3) (_x18 : ¬ p false 3 6) (_x38 : p true 3 5) (_x20 : ¬ p false 4 6) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p true 2 4 := fun t => c4891 h t _x18 _x38 _x20 _x14 _x15 _x3 _x2 _x1
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h0)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : ¬ p false 0 4 := fun t => c4881 h t _x3 _x1 _x2
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c4 h h3 t)
  have h5 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h6 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h7 : ¬ p true 0 2 := fun t => c649 h h4 t h2 _x38 h6 h5
  have h8 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h9 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h10 : p false 4 5 := Classical.byContradiction (fun t => c4900 h t _x29 _x18 _x38 _x20 _x14 _x15 _x3 _x2 _x1)
  have h11 : ¬ p false 1 5 := fun t => c96 h _x3 _x2 h1 h10 t h9
  have h12 : ¬ p false 3 5 := fun t => c44 h _x2 _x1 h9 t h10 h1
  have h13 : p true 1 5 := Classical.byContradiction (fun t => c10 h h11 t)
  have h14 : ¬ p true 0 1 := fun t => c409 h h4 t h13 h2 h8 h5
  have h15 : p true 0 5 := Classical.byContradiction (fun t => c4901 h t h14 h13 h10 h9 h0 h7 h6 _x38 h5 h2 h8 _x3 _x1)
  have h16 : ¬ p true 2 3 := fun t => c727 h h15 h4 h5 h8 t _x38
  have h17 : ¬ p true 3 4 := fun t => c721 h h15 h4 t h6 h8 h2
  have h18 : ¬ p true 1 2 := fun t => c489 h h15 h4 h5 h8 t h13
  have h19 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h16)
  have h20 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h17)
  have h21 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h18)
  have h22 : ¬ p false 0 5 := fun t => c34 h t _x1 h9 h19 h1 h10
  have h23 : p false 0 6 := Classical.byContradiction (fun t => c1883 h h22 h11 _x14 h12 t _x15 _x18 _x20)
  have h24 : p false 1 6 := Classical.byContradiction (fun t => c1882 h h22 h11 _x14 h12 t _x15 _x18 _x20)
  exact c244 h h23 _x3 h20 h1 h21 h24
theorem c4903 (_x5 : p false 0 5) (_x19 : ¬ p false 4 5) (_x18 : ¬ p false 3 6) (_x38 : p true 3 5) (_x20 : ¬ p false 4 6) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h1 : p true 1 3 := Classical.byContradiction (fun t => c4902 h t _x18 _x38 _x20 _x14 _x15 _x3 _x2 _x1)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h4 : ¬ p true 1 2 := fun t => c785 h h1 t h2 h0 h3 _x38
  have h5 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h4)
  have h6 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h7 : ¬ p true 1 4 := fun t => c813 h t h1 _x38 h6 h2 h0
  have h8 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h7)
  have h9 : ¬ p true 2 4 := fun t => c4891 h t _x18 _x38 _x20 _x14 _x15 _x3 _x2 _x1
  have h10 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h9)
  have h11 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h12 : ¬ p false 0 4 := fun t => c4881 h t _x3 _x1 _x2
  have h13 : p true 0 4 := Classical.byContradiction (fun t => c4 h h12 t)
  have h14 : ¬ p false 0 6 := fun t => c3088 h h2 _x38 h10 h8 _x18 h3 h0 h6 h1 h5 t _x5 _x3 _x2 _x1
  have h15 : ¬ p true 3 4 := fun t => c3087 h t h2 _x38 h10 h8 h11 h3 h0 h6 h1 _x5 _x2
  have h16 : p true 0 6 := Classical.byContradiction (fun t => c6 h h14 t)
  have h17 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h15)
  have h18 : ¬ p true 2 3 := fun t => c725 h h16 h13 h3 _x38 t h2
  have h19 : ¬ p false 2 3 := fun t => c4899 h _x5 h8 h14 h5 h17 t _x19 h10 _x18 _x20 _x14 _x15 _x2 _x1
  exact c12 h h19 h18
theorem c4904 (_x19 : ¬ p false 4 5) (_x18 : ¬ p false 3 6) (_x38 : p true 3 5) (_x20 : ¬ p false 4 6) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : p true 1 3 := Classical.byContradiction (fun t => c4902 h t _x18 _x38 _x20 _x14 _x15 _x3 _x2 _x1)
  have h4 : ¬ p true 1 4 := fun t => c813 h t h3 _x38 h2 h1 h0
  have h5 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h4)
  have h6 : ¬ p true 2 4 := fun t => c4891 h t _x18 _x38 _x20 _x14 _x15 _x3 _x2 _x1
  have h7 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h6)
  have h8 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h9 : ¬ p false 0 4 := fun t => c4881 h t _x3 _x1 _x2
  have h10 : p true 0 4 := Classical.byContradiction (fun t => c4 h h9 t)
  have h11 : ¬ p false 0 5 := fun t => c4903 h t _x19 _x18 _x38 _x20 _x14 _x15 _x3 _x2 _x1
  have h12 : p true 0 5 := Classical.byContradiction (fun t => c5 h h11 t)
  have h13 : ¬ p true 2 3 := fun t => c727 h h12 h10 h0 h1 t _x38
  have h14 : ¬ p true 3 4 := fun t => c721 h h12 h10 t h8 h1 h2
  have h15 : ¬ p true 1 5 := fun t => c609 h h12 h10 h0 h8 h3 t
  have h16 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h13)
  have h17 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h14)
  have h18 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h15)
  have h19 : p false 3 5 := Classical.byContradiction (fun t => c1948 h _x15 _x18 _x20 h11 h16 _x19 _x14 t _x3 h5 h7)
  exact c64 h _x2 _x1 h18 h19 h17 h7
theorem c4905 (_x16 : ¬ p false 3 4) (_x19 : p false 4 5) (_x29 : p true 1 3) (_x13 : p false 2 4) (_x38 : p true 3 5) (_x20 : ¬ p false 4 6) (_x35 : p true 2 5) (_x15 : ¬ p false 2 6) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h2 : ¬ p true 1 4 := fun t => c813 h t _x29 _x38 _x35 h1 h0
  have h3 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h2)
  have h4 : ¬ p false 0 4 := fun t => c4881 h t _x3 _x1 _x2
  have h5 : p true 0 4 := Classical.byContradiction (fun t => c4 h h4 t)
  have h6 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h7 : ¬ p true 0 6 := fun t => c719 h t h5 h6 _x38 _x35 h1
  have h8 : ¬ p true 1 5 := fun t => c809 h t _x29 h6 h0 h1 _x35
  have h9 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h7)
  have h10 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h8)
  have h11 : ¬ p false 1 6 := fun t => c446 h h9 _x2 _x13 _x19 h10 t
  have h12 : ¬ p false 5 6 := fun t => c442 h h9 _x2 _x13 h3 h10 t
  have h13 : ¬ p false 1 3 := fun t => c96 h _x3 _x2 _x13 _x19 h10 t
  have h14 : ¬ p false 2 3 := fun t => c66 h _x3 _x1 h10 _x19 _x13 t
  have h15 : ¬ p false 3 5 := fun t => c92 h _x3 _x2 _x13 h3 h10 t
  exact c1712 h h13 h14 _x16 h15 h11 _x15 _x20 h12
theorem c4906 (_x37 : p true 3 4) (_x16 : p false 3 4) (_x19 : p false 4 5) (_x29 : p true 1 3) (_x13 : p false 2 4) (_x38 : p true 3 5) (_x41 : p true 4 6) (_x35 : p true 2 5) (_x36 : p true 2 6) (_x25 : p true 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) : False := by
  have h0 : ¬ p true 0 6 := fun t => c719 h t _x25 _x37 _x38 _x35 _x36
  have h1 : ¬ p true 1 5 := fun t => c809 h t _x29 _x37 _x41 _x36 _x35
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h0)
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h1)
  have h4 : ¬ p false 1 6 := fun t => c446 h h2 _x2 _x13 _x19 h3 t
  have h5 : ¬ p false 1 2 := fun t => c80 h _x3 _x2 t h3 _x19 _x16
  have h6 : p true 1 6 := Classical.byContradiction (fun t => c11 h h4 t)
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c7 h h5 t)
  exact c767 h h6 h7 _x35 _x38 _x37 _x41
theorem c4907 (_x28 : p true 1 2) (_x26 : ¬ p true 0 5) (_x37 : ¬ p true 3 4) (_x30 : ¬ p true 1 4) (_x29 : p true 1 3) (_x34 : ¬ p true 2 4) (_x23 : ¬ p true 0 2) (_x39 : p true 3 6) (_x24 : ¬ p true 0 3) (_x38 : p true 3 5) (_x41 : p true 4 6) (_x35 : p true 2 5) : False := by
  have h0 : ¬ p true 4 5 := fun t => c773 h _x29 _x28 _x35 t _x41 _x39
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c1041 h _x23 _x24 _x26 t _x30 _x34 _x37 h0)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1061 h t _x23 _x24 _x26 _x30 _x34 _x37 h0)
  exact c267 h h1 h2 _x28 _x35 _x38 _x39
theorem c4908 (_x26 : ¬ p true 0 5) (_x16 : p false 3 4) (_x19 : p false 4 5) (_x29 : p true 1 3) (_x34 : ¬ p true 2 4) (_x39 : p true 3 6) (_x38 : p true 3 5) (_x41 : p true 4 6) (_x35 : p true 2 5) (_x36 : p true 2 6) (_x25 : p true 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : ¬ p true 3 4 := fun t => c4906 h t _x16 _x19 _x29 h0 _x38 _x41 _x35 _x36 _x25 _x3 _x2
  have h2 : ¬ p true 1 4 := fun t => c813 h t _x29 _x38 _x35 _x36 _x41
  have h3 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h2)
  have h4 : ¬ p true 0 2 := fun t => c649 h _x25 t _x35 _x38 _x39 _x41
  have h5 : ¬ p true 0 3 := fun t => c693 h _x25 t _x38 _x35 _x36 _x41
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h7 : ¬ p true 1 2 := fun t => c4907 h t _x26 h1 h2 _x29 _x34 h4 _x39 h5 _x38 _x41 _x35
  have h8 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h7)
  have h9 : ¬ p false 1 5 := fun t => c80 h _x3 _x2 h8 t _x19 _x16
  have h10 : ¬ p false 2 3 := fun t => c114 h h6 _x3 t h8 h3 _x19
  have h11 : p true 1 5 := Classical.byContradiction (fun t => c10 h h9 t)
  have h12 : p true 2 3 := Classical.byContradiction (fun t => c12 h h10 t)
  have h13 : ¬ p true 0 1 := fun t => c409 h _x25 t h11 _x35 _x36 _x41
  have h14 : ¬ p true 4 5 := fun t => c799 h h11 _x29 h12 _x36 _x41 t
  exact c1061 h h13 h4 h5 _x26 h2 _x34 h1 h14
theorem c4909 (_x18 : ¬ p false 3 6) (_x38 : p true 3 5) (_x20 : ¬ p false 4 6) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h3 : ¬ p false 0 4 := fun t => c4881 h t _x3 _x1 _x2
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c4 h h3 t)
  have h5 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h6 : ¬ p true 2 4 := fun t => c4891 h t _x18 _x38 _x20 _x14 _x15 _x3 _x2 _x1
  have h7 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h6)
  have h8 : p true 1 3 := Classical.byContradiction (fun t => c4902 h t _x18 _x38 _x20 _x14 _x15 _x3 _x2 _x1)
  have h9 : p false 4 5 := Classical.byContradiction (fun t => c4904 h t _x18 _x38 _x20 _x14 _x15 _x3 _x2 _x1)
  have h10 : p false 3 4 := Classical.byContradiction (fun t => c4905 h t h9 h8 h7 _x38 _x20 h1 _x15 _x3 _x2 _x1)
  have h11 : p true 0 5 := Classical.byContradiction (fun t => c4908 h t h10 h9 h8 h6 h5 _x38 h0 h1 h2 h4 _x3 _x2)
  have h12 : ¬ p true 2 3 := fun t => c727 h h11 h4 h0 h2 t _x38
  have h13 : ¬ p true 1 5 := fun t => c609 h h11 h4 h0 h5 h8 t
  have h14 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h12)
  have h15 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h13)
  exact c68 h _x2 _x1 h15 h9 h10 h14
theorem c4911 (_x12 : ¬ p false 2 3) (_x34 : p true 2 4) (_x5 : p false 0 5) (_x16 : ¬ p false 3 4) (_x8 : p false 1 3) (_x19 : ¬ p false 4 5) (_x18 : p false 3 6) (_x38 : p true 3 5) (_x20 : ¬ p false 4 6) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) (_x4 : ¬ p false 0 4) (_x2 : p false 0 2) : False := by
  have h0 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h5 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h6 : p false 1 2 := Classical.byContradiction (fun t => c1463 h t _x12 _x14 _x15 _x4 _x16 _x19 _x20)
  have h7 : ¬ p true 5 6 := fun t => c3002 h t h2 h5 h4 h1 _x34 _x38 h0 h3
  have h8 : ¬ p false 5 6 := fun t => c312 h _x5 _x2 h6 _x8 _x18 t
  exact c21 h h8 h7
theorem c4912 (_x28 : p true 1 2) (_x12 : p false 2 3) (_x5 : p false 0 5) (_x37 : p true 3 4) (_x18 : p false 3 6) (_x38 : p true 3 5) (_x41 : p true 4 6) (_x35 : p true 2 5) (_x36 : p true 2 6) (_x2 : p false 0 2) : False := by
  have h0 : ¬ p true 1 5 := fun t => c783 h t _x28 _x36 _x41 _x37 _x38
  have h1 : ¬ p true 1 6 := fun t => c767 h t _x28 _x35 _x38 _x37 _x41
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h0)
  have h3 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h1)
  exact c328 h _x5 _x2 _x12 _x18 h3 h2
theorem c4913 (_x34 : p true 2 4) (_x5 : p false 0 5) (_x16 : ¬ p false 3 4) (_x8 : p false 1 3) (_x19 : ¬ p false 4 5) (_x18 : p false 3 6) (_x38 : p true 3 5) (_x20 : ¬ p false 4 6) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) (_x4 : ¬ p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h3 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h4 : ¬ p true 0 6 := fun t => c719 h t h0 h3 _x38 h1 h2
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h4)
  have h6 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h7 : p false 2 3 := Classical.byContradiction (fun t => c4911 h t _x34 _x5 _x16 _x8 _x19 _x18 _x38 _x20 _x14 _x15 _x4 _x2)
  have h8 : ¬ p true 1 2 := fun t => c4912 h t h7 _x5 h3 _x18 _x38 h6 h1 h2 _x2
  have h9 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h8)
  have h10 : ¬ p false 5 6 := fun t => c312 h _x5 _x2 h9 _x8 _x18 t
  have h11 : ¬ p false 1 5 := fun t => c370 h h5 _x5 t h9 h7 _x18
  have h12 : p true 1 5 := Classical.byContradiction (fun t => c10 h h11 t)
  have h13 : ¬ p true 1 6 := fun t => c857 h t h12 _x38 h3 _x34 h2
  have h14 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h13)
  have h15 : ¬ p false 3 5 := fun t => c318 h _x5 _x2 h9 h14 _x18 t
  have h16 : p false 1 4 := Classical.byContradiction (fun t => c1772 h _x4 t _x16 _x20 h11 _x14 h15 h10)
  have h17 : p false 2 4 := Classical.byContradiction (fun t => c1767 h _x4 t _x16 _x20 h11 _x14 h15 h10)
  exact c212 h _x3 _x2 h17 h16 h14 _x18
theorem c4914 (_x28 : p true 1 2) (_x30 : p true 1 4) (_x5 : p false 0 5) (_x16 : ¬ p false 3 4) (_x8 : p false 1 3) (_x19 : ¬ p false 4 5) (_x18 : p false 3 6) (_x38 : p true 3 5) (_x20 : ¬ p false 4 6) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) (_x4 : ¬ p false 0 4) (_x2 : p false 0 2) : False := by
  have h0 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h4 : ¬ p false 2 3 := fun t => c4912 h _x28 t _x5 h0 _x18 _x38 h1 h2 h3 _x2
  have h5 : ¬ p true 5 6 := fun t => c787 h _x30 _x28 h3 t _x38 h0
  have h6 : p false 1 2 := Classical.byContradiction (fun t => c1463 h t h4 _x14 _x15 _x4 _x16 _x19 _x20)
  have h7 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h5)
  exact c312 h _x5 _x2 h6 _x8 _x18 h7
theorem c4915 (_x26 : ¬ p true 0 5) (_x16 : ¬ p false 3 4) (_x29 : ¬ p true 1 3) (_x19 : ¬ p false 4 5) (_x18 : p false 3 6) (_x38 : p true 3 5) (_x20 : ¬ p false 4 6) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) (_x4 : ¬ p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h3 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h4 : ¬ p true 0 6 := fun t => c719 h t h0 h3 _x38 h1 h2
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h4)
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h7 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h8 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h9 : ¬ p true 0 3 := fun t => c693 h h0 t _x38 h1 h2 h8
  have h10 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h11 : ¬ p true 2 4 := fun t => c4913 h t h10 _x16 h6 _x19 _x18 _x38 _x20 _x14 _x15 _x4 _x3 _x2
  have h12 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h11)
  have h13 : ¬ p false 1 4 := fun t => c210 h h5 _x2 h12 t h6 _x18
  have h14 : p true 1 4 := Classical.byContradiction (fun t => c9 h h13 t)
  have h15 : ¬ p true 1 6 := fun t => c839 h t h14 h3 _x38 h1 h2
  have h16 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h15)
  have h17 : ¬ p true 1 2 := fun t => c4914 h t h14 h10 _x16 h6 _x19 _x18 _x38 _x20 _x14 _x15 _x4 _x2
  have h18 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h17)
  have h19 : ¬ p false 5 6 := fun t => c312 h h10 _x2 h18 h6 _x18 t
  have h20 : ¬ p false 3 5 := fun t => c318 h h10 _x2 h18 h16 _x18 t
  have h21 : p true 5 6 := Classical.byContradiction (fun t => c21 h h19 t)
  have h22 : p false 1 5 := Classical.byContradiction (fun t => c1772 h _x4 h13 _x16 _x20 t _x14 h20 h19)
  have h23 : ¬ p true 0 2 := fun t => c667 h h0 t h2 h21 _x38 h3
  have h24 : ¬ p true 2 3 := fun t => c3001 h _x29 h23 _x26 h4 h9 h21 h8 h2 h7 _x38 h3 h1 t
  have h25 : ¬ p false 2 3 := fun t => c328 h h10 _x2 t _x18 h16 h22
  exact c12 h h25 h24
theorem c4916 (_x28 : p true 1 2) (_x5 : ¬ p false 0 5) (_x12 : p false 2 3) (_x26 : p true 0 5) (_x6 : p false 0 6) (_x16 : ¬ p false 3 4) (_x8 : p false 1 3) (_x18 : p false 3 6) (_x20 : ¬ p false 4 6) (_x14 : ¬ p false 2 5) (_x36 : p true 2 6) (_x4 : ¬ p false 0 4) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h3 : ¬ p true 1 6 := fun t => c487 h _x26 h2 h0 t _x28 h1
  have h4 : ¬ p true 1 5 := fun t => c489 h _x26 h2 h0 _x36 _x28 t
  have h5 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h3)
  have h6 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h4)
  have h7 : ¬ p false 5 6 := fun t => c296 h _x2 _x1 h6 t _x18 _x12
  have h8 : ¬ p false 3 5 := fun t => c326 h _x6 _x2 _x12 t h6 h5
  have h9 : p false 2 4 := Classical.byContradiction (fun t => c1768 h _x4 t _x16 _x20 _x5 _x14 h8 h7)
  have h10 : p false 1 4 := Classical.byContradiction (fun t => c1773 h _x4 t _x16 _x20 _x5 _x14 h8 h7)
  exact c210 h _x6 _x2 h9 h10 _x8 _x18
theorem c4917 (_x13 : ¬ p false 2 4) (_x7 : p false 1 2) (_x5 : ¬ p false 0 5) (_x12 : p false 2 3) (_x6 : p false 0 6) (_x16 : ¬ p false 3 4) (_x8 : p false 1 3) (_x18 : p false 3 6) (_x20 : ¬ p false 4 6) (_x14 : ¬ p false 2 5) (_x4 : ¬ p false 0 4) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c2151 h _x14 t _x5 _x13 _x16 _x7 _x20 _x4 _x6 _x2 _x8)
  have h1 : ¬ p false 5 6 := fun t => c296 h _x2 _x1 h0 t _x18 _x12
  have h2 : ¬ p false 3 5 := fun t => c314 h _x6 _x2 _x7 h0 t _x18
  exact c1768 h _x4 _x13 _x16 _x20 _x5 _x14 h2 h1
theorem c4918 (_x10 : p false 1 5) (_x9 : ¬ p false 1 4) (_x7 : p false 1 2) (_x5 : ¬ p false 0 5) (_x12 : p false 2 3) (_x6 : p false 0 6) (_x16 : ¬ p false 3 4) (_x18 : p false 3 6) (_x20 : ¬ p false 4 6) (_x14 : ¬ p false 2 5) (_x4 : ¬ p false 0 4) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 5 6 := fun t => c296 h _x2 _x1 _x10 t _x18 _x12
  have h1 : ¬ p false 3 5 := fun t => c314 h _x6 _x2 _x7 _x10 t _x18
  exact c1773 h _x4 _x9 _x16 _x20 _x5 _x14 h1 h0
theorem c4919 (_x34 : p true 2 4) (_x26 : p true 0 5) (_x16 : ¬ p false 3 4) (_x8 : p false 1 3) (_x19 : ¬ p false 4 5) (_x38 : p true 3 5) (_x20 : ¬ p false 4 6) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h1 : ¬ p false 0 4 := fun t => c4881 h t _x3 _x1 _x2
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c4 h h1 t)
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h4 : ¬ p true 2 3 := fun t => c727 h _x26 h2 h0 h3 t _x38
  have h5 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h4)
  have h6 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h7 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h8 : ¬ p true 0 6 := fun t => c719 h t h2 h7 _x38 h6 h3
  have h9 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h8)
  have h10 : p false 3 6 := Classical.byContradiction (fun t => c4909 h t _x38 _x20 _x14 _x15 _x3 _x2 _x1)
  have h11 : ¬ p false 0 5 := fun t => c4913 h _x34 t _x16 _x8 _x19 h10 _x38 _x20 _x14 _x15 h1 _x3 _x2
  have h12 : ¬ p true 1 2 := fun t => c4916 h t h11 h5 _x26 h9 _x16 _x8 h10 _x20 _x14 h3 h1 _x2 _x1
  have h13 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h12)
  have h14 : p false 2 4 := Classical.byContradiction (fun t => c4917 h t h13 h11 h5 h9 _x16 _x8 h10 _x20 _x14 h1 _x2 _x1)
  have h15 : ¬ p false 1 4 := fun t => c210 h h9 _x2 h14 t _x8 h10
  have h16 : ¬ p false 1 5 := fun t => c4918 h t h15 h13 h11 h5 h9 _x16 h10 _x20 _x14 h1 _x2 _x1
  have h17 : p false 5 6 := Classical.byContradiction (fun t => c1775 h h1 h15 _x16 _x20 h11 h16 _x14 t)
  have h18 : p false 3 5 := Classical.byContradiction (fun t => c1776 h h1 h15 _x16 _x20 h11 h16 _x14 t)
  exact c4377 h h13 h9 _x38 h17 h18 h0 h6 _x34 _x3 _x2
theorem c4920 (_x28 : p true 1 2) (_x26 : p true 0 5) (_x16 : ¬ p false 3 4) (_x8 : p false 1 3) (_x18 : p false 3 6) (_x38 : p true 3 5) (_x20 : ¬ p false 4 6) (_x14 : ¬ p false 2 5) (_x36 : p true 2 6) (_x4 : ¬ p false 0 4) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h2 : ¬ p true 2 3 := fun t => c727 h _x26 h1 h0 _x36 t _x38
  have h3 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h2)
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h5 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h6 : ¬ p true 0 6 := fun t => c719 h t h1 h5 _x38 h4 _x36
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h6)
  have h8 : ¬ p false 0 5 := fun t => c4912 h _x28 h3 t h5 _x18 _x38 h0 h4 _x36 _x2
  exact c4916 h _x28 h8 h3 _x26 h7 _x16 _x8 _x18 _x20 _x14 _x36 _x4 _x2 _x1
theorem c4921 (_x5 : p false 0 5) (_x7 : p false 1 2) (_x11 : p false 1 6) (_x9 : ¬ p false 1 4) (_x12 : p false 2 3) (_x16 : ¬ p false 3 4) (_x8 : p false 1 3) (_x18 : p false 3 6) (_x20 : ¬ p false 4 6) (_x14 : ¬ p false 2 5) (_x4 : ¬ p false 0 4) (_x2 : p false 0 2) : False := by
  have h0 : ¬ p false 5 6 := fun t => c324 h _x5 _x2 _x12 _x8 _x11 t
  have h1 : ¬ p false 1 5 := fun t => c328 h _x5 _x2 _x12 _x18 _x11 t
  have h2 : ¬ p false 3 5 := fun t => c318 h _x5 _x2 _x7 _x11 _x18 t
  exact c1772 h _x4 _x9 _x16 _x20 h1 _x14 h2 h0
theorem c4922 (_x16 : ¬ p false 3 4) (_x29 : ¬ p true 1 3) (_x19 : ¬ p false 4 5) (_x38 : p true 3 5) (_x20 : ¬ p false 4 6) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : p false 3 6 := Classical.byContradiction (fun t => c4909 h t _x38 _x20 _x14 _x15 _x3 _x2 _x1)
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h5 : ¬ p false 0 4 := fun t => c4881 h t _x3 _x1 _x2
  have h6 : p true 0 4 := Classical.byContradiction (fun t => c4 h h5 t)
  have h7 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h8 : ¬ p true 0 6 := fun t => c719 h t h6 h7 _x38 h3 h4
  have h9 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h8)
  have h10 : p true 0 5 := Classical.byContradiction (fun t => c4915 h t _x16 _x29 _x19 h1 _x38 _x20 _x14 _x15 h5 _x3 _x2)
  have h11 : ¬ p true 2 3 := fun t => c727 h h10 h6 h2 h4 t _x38
  have h12 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h11)
  have h13 : ¬ p true 2 4 := fun t => c4919 h t h10 _x16 h0 _x19 _x38 _x20 _x14 _x15 _x3 _x2 _x1
  have h14 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h13)
  have h15 : ¬ p false 1 4 := fun t => c210 h h9 _x2 h14 t h0 h1
  have h16 : p true 1 4 := Classical.byContradiction (fun t => c9 h h15 t)
  have h17 : ¬ p true 1 6 := fun t => c839 h t h16 h7 _x38 h3 h4
  have h18 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h17)
  have h19 : ¬ p true 1 2 := fun t => c4920 h t h10 _x16 h0 h1 _x38 _x20 _x14 h4 h5 _x2 _x1
  have h20 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h19)
  have h21 : ¬ p false 0 5 := fun t => c4921 h t h20 h18 h15 h12 _x16 h0 h1 _x20 _x14 h5 _x2
  have h22 : ¬ p false 1 5 := fun t => c4918 h t h15 h20 h21 h12 h9 _x16 h1 _x20 _x14 h5 _x2 _x1
  have h23 : p false 5 6 := Classical.byContradiction (fun t => c1775 h h5 h15 _x16 _x20 h21 h22 _x14 t)
  have h24 : p false 3 5 := Classical.byContradiction (fun t => c1776 h h5 h15 _x16 _x20 h21 h22 _x14 t)
  exact c310 h h9 _x2 h20 h0 h24 h23
theorem c4923 (_x28 : p true 1 2) (_x37 : p true 3 4) (_x5 : p false 0 5) (_x16 : p false 3 4) (_x8 : p false 1 3) (_x19 : ¬ p false 4 5) (_x18 : p false 3 6) (_x38 : p true 3 5) (_x20 : ¬ p false 4 6) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) (_x4 : ¬ p false 0 4) (_x2 : p false 0 2) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h3 : ¬ p true 0 6 := fun t => c719 h t h0 _x37 _x38 h1 h2
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h3)
  have h5 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h6 : ¬ p true 1 5 := fun t => c783 h t _x28 h2 h5 _x37 _x38
  have h7 : ¬ p false 2 3 := fun t => c4912 h _x28 t _x5 _x37 _x18 _x38 h5 h1 h2 _x2
  have h8 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h6)
  have h9 : ¬ p false 1 4 := fun t => c612 h h4 _x5 h8 t _x16 _x18
  have h10 : p true 1 4 := Classical.byContradiction (fun t => c9 h h9 t)
  have h11 : p false 1 2 := Classical.byContradiction (fun t => c1464 h t h7 _x14 _x15 _x4 h9 _x19 _x20)
  have h12 : ¬ p true 5 6 := fun t => c787 h h10 _x28 h2 t _x38 _x37
  have h13 : ¬ p false 5 6 := fun t => c312 h _x5 _x2 h11 _x8 _x18 t
  exact c21 h h13 h12
theorem c4924 (_x37 : p true 3 4) (_x5 : p false 0 5) (_x16 : p false 3 4) (_x8 : p false 1 3) (_x19 : ¬ p false 4 5) (_x18 : p false 3 6) (_x38 : p true 3 5) (_x20 : ¬ p false 4 6) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) (_x4 : ¬ p false 0 4) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h5 : ¬ p true 0 6 := fun t => c719 h t h4 _x37 _x38 h2 h3
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h5)
  have h7 : ¬ p true 1 2 := fun t => c4923 h t _x37 _x5 _x16 _x8 _x19 _x18 _x38 _x20 _x14 _x15 _x4 _x2
  have h8 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h7)
  have h9 : ¬ p false 2 4 := fun t => c146 h h6 _x1 h8 t _x16 _x18
  have h10 : ¬ p false 1 4 := fun t => c194 h h6 _x2 h8 t _x16 _x18
  have h11 : ¬ p false 5 6 := fun t => c312 h _x5 _x2 h8 _x8 _x18 t
  have h12 : p true 2 4 := Classical.byContradiction (fun t => c13 h h9 t)
  have h13 : p true 1 4 := Classical.byContradiction (fun t => c9 h h10 t)
  have h14 : p true 5 6 := Classical.byContradiction (fun t => c21 h h11 t)
  have h15 : ¬ p true 1 6 := fun t => c839 h t h13 _x37 _x38 h2 h3
  have h16 : ¬ p true 2 3 := fun t => c3002 h h14 h1 t h3 h0 h12 _x38 _x37 h2
  have h17 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h15)
  have h18 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h16)
  have h19 : ¬ p false 1 5 := fun t => c328 h _x5 _x2 h18 _x18 h17 t
  have h20 : ¬ p false 3 5 := fun t => c318 h _x5 _x2 h8 h17 _x18 t
  exact c1777 h _x4 h10 h9 _x20 h19 _x14 h20 h11
theorem c4925 (_x9 : ¬ p false 1 4) (_x12 : ¬ p false 2 3) (_x28 : p true 1 2) (_x5 : p false 0 5) (_x8 : p false 1 3) (_x19 : ¬ p false 4 5) (_x18 : p false 3 6) (_x38 : p true 3 5) (_x20 : ¬ p false 4 6) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) (_x4 : ¬ p false 0 4) (_x2 : p false 0 2) : False := by
  have h0 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h3 : p false 1 2 := Classical.byContradiction (fun t => c1464 h t _x12 _x14 _x15 _x4 _x9 _x19 _x20)
  have h4 : ¬ p true 5 6 := fun t => c749 h h2 _x28 h0 _x38 t h1
  have h5 : ¬ p false 5 6 := fun t => c312 h _x5 _x2 h3 _x8 _x18 t
  exact c21 h h5 h4
theorem c4926 (_x12 : ¬ p false 2 3) (_x28 : p true 1 2) (_x5 : p false 0 5) (_x29 : ¬ p true 1 3) (_x19 : ¬ p false 4 5) (_x38 : p true 3 5) (_x20 : ¬ p false 4 6) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c4922 h t _x29 _x19 _x38 _x20 _x14 _x15 _x3 _x2 _x1)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c4909 h t _x38 _x20 _x14 _x15 _x3 _x2 _x1)
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h6 : ¬ p false 0 4 := fun t => c4881 h t _x3 _x1 _x2
  have h7 : p true 0 4 := Classical.byContradiction (fun t => c4 h h6 t)
  have h8 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h9 : ¬ p true 0 6 := fun t => c725 h t h7 h2 _x38 h8 h5
  have h10 : ¬ p true 1 6 := fun t => c747 h t _x28 h8 _x38 h2 h4
  have h11 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h9)
  have h12 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h10)
  have h13 : ¬ p false 2 4 := fun t => c184 h _x2 _x1 h12 h3 h0 t
  have h14 : p false 1 4 := Classical.byContradiction (fun t => c4925 h t _x12 _x28 _x5 h1 _x19 h3 _x38 _x20 _x14 _x15 h6 _x2)
  have h15 : ¬ p false 1 5 := fun t => c612 h h11 _x5 t h14 h0 h3
  have h16 : ¬ p false 1 2 := fun t => c194 h h11 _x2 t h14 h0 h3
  have h17 : ¬ p false 3 5 := fun t => c616 h h11 _x5 t h0 h14 h12
  have h18 : ¬ p false 5 6 := fun t => c564 h _x5 _x3 h0 h14 h12 t
  exact c1512 h h16 _x12 h13 _x15 h15 h17 _x19 h18
theorem c4927 (_x10 : p false 1 5) (_x34 : p true 2 4) (_x12 : p false 2 3) (_x28 : p true 1 2) (_x5 : p false 0 5) (_x16 : p false 3 4) (_x29 : ¬ p true 1 3) (_x40 : p true 4 5) (_x18 : p false 3 6) (_x38 : p true 3 5) (_x41 : p true 4 6) (_x35 : p true 2 5) (_x36 : p true 2 6) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 1 6 := fun t => c328 h _x5 _x2 _x12 _x18 t _x10
  have h1 : ¬ p false 5 6 := fun t => c296 h _x2 _x1 _x10 t _x18 _x12
  have h2 : ¬ p false 1 4 := fun t => c86 h _x5 _x2 _x12 _x16 t _x10
  have h3 : p true 1 6 := Classical.byContradiction (fun t => c11 h h0 t)
  have h4 : p true 5 6 := Classical.byContradiction (fun t => c21 h h1 t)
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c9 h h2 t)
  exact c3393 h h5 _x40 _x28 _x41 _x29 _x38 h4 h3 _x34 _x36 _x35
theorem c4928 (_x7 : p false 1 2) (_x6 : p false 0 6) (_x39 : ¬ p true 3 6) (_x31 : p true 1 5) (_x37 : ¬ p true 3 4) (_x26 : ¬ p true 0 5) (_x16 : p false 3 4) (_x29 : ¬ p true 1 3) (_x18 : p false 3 6) (_x38 : p true 3 5) (_x41 : p true 4 6) (_x35 : p true 2 5) (_x36 : p true 2 6) (_x25 : p true 0 4) (_x2 : p false 0 2) : False := by
  have h0 : ¬ p true 0 1 := fun t => c409 h _x25 t _x31 _x35 _x36 _x41
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : ¬ p false 1 4 := fun t => c194 h _x6 _x2 _x7 t _x16 _x18
  have h4 : ¬ p false 5 6 := fun t => c312 h h1 _x2 _x7 h2 _x18 t
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c9 h h3 t)
  have h6 : p true 5 6 := Classical.byContradiction (fun t => c21 h h4 t)
  have h7 : ¬ p true 2 3 := fun t => c847 h _x31 h5 _x41 _x36 t _x38
  have h8 : ¬ p true 0 2 := fun t => c465 h _x25 t _x36 h6 _x31 h5
  exact c3513 h _x26 h8 h0 _x39 h5 h7 _x31 _x37 _x29 _x36 _x35
theorem c4929 (_x21 : p false 5 6) (_x39 : ¬ p true 3 6) (_x31 : p true 1 5) (_x12 : p false 2 3) (_x28 : p true 1 2) (_x37 : ¬ p true 3 4) (_x5 : p false 0 5) (_x16 : p false 3 4) (_x29 : ¬ p true 1 3) (_x18 : p false 3 6) (_x41 : p true 4 6) (_x35 : p true 2 5) (_x36 : p true 2 6) (_x25 : p true 0 4) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p true 0 1 := fun t => c409 h _x25 t _x31 _x35 _x36 _x41
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : ¬ p false 1 6 := fun t => c324 h _x5 _x2 _x12 h1 t _x21
  have h3 : ¬ p false 1 4 := fun t => c516 h _x5 _x1 t _x16 _x18 _x21
  have h4 : p true 1 6 := Classical.byContradiction (fun t => c11 h h2 t)
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c9 h h3 t)
  have h6 : ¬ p true 0 2 := fun t => c453 h _x25 t _x35 _x31 h4 _x41
  exact c4688 h h5 h0 _x28 _x29 _x36 _x41 _x31 h4 h6 _x39 _x37 _x35
theorem c4930 (_x34 : p true 2 4) (_x12 : p false 2 3) (_x28 : p true 1 2) (_x37 : ¬ p true 3 4) (_x26 : ¬ p true 0 5) (_x16 : p false 3 4) (_x29 : ¬ p true 1 3) (_x40 : p true 4 5) (_x18 : p false 3 6) (_x38 : p true 3 5) (_x41 : p true 4 6) (_x35 : p true 2 5) (_x36 : p true 2 6) (_x25 : p true 0 4) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h1 : ¬ p false 1 5 := fun t => c4927 h t _x34 _x12 _x28 h0 _x16 _x29 _x40 _x18 _x38 _x41 _x35 _x36 _x2 _x1
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c10 h h1 t)
  have h3 : ¬ p true 3 6 := fun t => c763 h h2 _x28 _x34 _x41 t _x38
  have h4 : ¬ p true 0 1 := fun t => c409 h _x25 t h2 _x35 _x36 _x41
  have h5 : ¬ p true 0 6 := fun t => c483 h t _x25 _x40 h2 _x28 _x36
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h5)
  have h7 : ¬ p false 5 6 := fun t => c4929 h t h3 h2 _x12 _x28 _x37 h0 _x16 _x29 _x18 _x41 _x35 _x36 _x25 _x2 _x1
  have h8 : p true 5 6 := Classical.byContradiction (fun t => c21 h h7 t)
  have h9 : ¬ p true 1 6 := fun t => c3397 h _x40 _x41 _x29 _x38 h8 t _x34 _x36 _x35 _x28 h6 h0
  have h10 : ¬ p true 0 2 := fun t => c437 h _x25 t _x28 h2 h8 _x41
  have h11 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h9)
  have h12 : p true 2 3 := Classical.byContradiction (fun t => c1000 h h4 h10 _x26 h5 _x29 t _x37 h3)
  have h13 : ¬ p false 1 4 := fun t => c206 h h6 _x2 _x12 _x16 t h11
  have h14 : ¬ p true 1 4 := fun t => c847 h h2 t _x41 _x36 h12 _x38
  exact c9 h h13 h14
theorem c4931 (_x28 : p true 1 2) (_x26 : ¬ p true 0 5) (_x29 : ¬ p true 1 3) (_x19 : ¬ p false 4 5) (_x38 : p true 3 5) (_x20 : ¬ p false 4 6) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 0 4 := fun t => c4881 h t _x3 _x1 _x2
  have h1 : p false 3 6 := Classical.byContradiction (fun t => c4909 h t _x38 _x20 _x14 _x15 _x3 _x2 _x1)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c4922 h t _x29 _x19 _x38 _x20 _x14 _x15 _x3 _x2 _x1)
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h5 : ¬ p true 3 4 := fun t => c4924 h t h4 h3 h2 _x19 h1 _x38 _x20 _x14 _x15 h0 _x2 _x1
  have h6 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h7 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h8 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h9 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h10 : p true 0 4 := Classical.byContradiction (fun t => c4 h h0 t)
  have h11 : p false 2 3 := Classical.byContradiction (fun t => c4926 h t _x28 h4 _x29 _x19 _x38 _x20 _x14 _x15 _x3 _x2 _x1)
  have h12 : ¬ p true 2 4 := fun t => c4930 h t h11 _x28 h5 _x26 h3 _x29 h6 h1 _x38 h7 h8 h9 h10 _x2 _x1
  have h13 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h12)
  have h14 : ¬ p false 5 6 := fun t => c636 h h4 _x2 h13 h3 h1 t
  have h15 : ¬ p false 1 6 := fun t => c184 h _x2 _x1 t h1 h3 h13
  have h16 : ¬ p false 1 5 := fun t => c94 h h4 _x2 h13 h3 h2 t
  have h17 : p true 5 6 := Classical.byContradiction (fun t => c21 h h14 t)
  have h18 : p true 1 6 := Classical.byContradiction (fun t => c11 h h15 t)
  have h19 : p true 1 5 := Classical.byContradiction (fun t => c10 h h16 t)
  have h20 : ¬ p true 0 1 := fun t => c389 h h10 t _x28 h8 h17 h7
  have h21 : ¬ p true 0 2 := fun t => c437 h h10 t _x28 h19 h17 h7
  have h22 : ¬ p true 2 3 := fun t => c747 h h18 _x28 t _x38 h6 h7
  have h23 : ¬ p true 0 6 := fun t => c485 h t h10 h6 h8 _x28 h18
  have h24 : p true 3 6 := Classical.byContradiction (fun t => c1000 h h20 h21 _x26 h23 _x29 h22 h5 t)
  have h25 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h23)
  have h26 : ¬ p true 1 4 := fun t => c769 h t _x28 h8 _x38 h24 h7
  have h27 : ¬ p false 1 4 := fun t => c210 h h25 _x2 h13 t h2 h1
  exact c9 h h27 h26
theorem c4932 (_x33 : p true 2 3) (_x28 : ¬ p true 1 2) (_x26 : ¬ p true 0 5) (_x16 : p false 3 4) (_x29 : ¬ p true 1 3) (_x40 : p true 4 5) (_x18 : p false 3 6) (_x24 : ¬ p true 0 3) (_x38 : p true 3 5) (_x41 : p true 4 6) (_x36 : p true 2 6) (_x25 : p true 0 4) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h3 : ¬ p false 5 6 := fun t => c312 h h0 _x2 h2 h1 _x18 t
  have h4 : p true 5 6 := Classical.byContradiction (fun t => c21 h h3 t)
  have h5 : ¬ p true 0 6 := fun t => c725 h t _x25 _x40 _x38 _x33 _x36
  have h6 : ¬ p true 0 2 := fun t => c629 h _x25 t _x33 _x38 h4 _x41
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h5)
  have h8 : ¬ p false 2 4 := fun t => c146 h h7 _x1 h2 t _x16 _x18
  have h9 : ¬ p false 1 4 := fun t => c194 h h7 _x2 h2 t _x16 _x18
  have h10 : p true 2 4 := Classical.byContradiction (fun t => c13 h h8 t)
  have h11 : p true 1 4 := Classical.byContradiction (fun t => c9 h h9 t)
  have h12 : ¬ p true 1 6 := fun t => c827 h t h11 h10 _x33 _x38 h4
  have h13 : ¬ p true 1 5 := fun t => c847 h t h11 _x41 _x36 _x33 _x38
  exact c899 h h6 _x24 _x26 h5 _x28 _x29 h13 h12
theorem c4933 (_x10 : p false 1 5) (_x12 : p false 2 3) (_x7 : p false 1 2) (_x5 : p false 0 5) (_x16 : p false 3 4) (_x8 : p false 1 3) (_x19 : ¬ p false 4 5) (_x18 : p false 3 6) (_x15 : ¬ p false 2 6) (_x4 : ¬ p false 0 4) (_x2 : p false 0 2) : False := by
  have h0 : ¬ p false 5 6 := fun t => c312 h _x5 _x2 _x7 _x8 _x18 t
  have h1 : ¬ p false 1 6 := fun t => c328 h _x5 _x2 _x12 _x18 t _x10
  have h2 : ¬ p false 2 4 := fun t => c94 h _x5 _x2 t _x16 _x8 _x10
  have h3 : ¬ p false 1 4 := fun t => c86 h _x5 _x2 _x12 _x16 t _x10
  have h4 : ¬ p false 0 6 := fun t => c370 h t _x5 _x10 _x7 _x12 _x18
  exact c1830 h _x4 h3 h2 _x19 h4 h1 _x15 h0
theorem c4934 (_x27 : p true 0 6) (_x34 : p true 2 4) (_x22 : ¬ p true 0 1) (_x31 : p true 1 5) (_x33 : ¬ p true 2 3) (_x28 : ¬ p true 1 2) (_x37 : ¬ p true 3 4) (_x24 : ¬ p true 0 3) (_x38 : p true 3 5) (_x35 : p true 2 5) (_x36 : p true 2 6) (_x25 : p true 0 4) : False := by
  have h0 : ¬ p true 3 6 := fun t => c711 h _x27 _x25 _x34 _x35 _x38 t
  have h1 : ¬ p true 1 6 := fun t => c479 h _x27 _x25 _x34 _x35 _x31 t
  have h2 : ¬ p true 1 4 := fun t => c471 h _x27 _x25 t _x31 _x35 _x36
  exact c1255 h _x22 _x28 h2 h1 _x24 _x33 _x37 h0
theorem c4935 (_x34 : p true 2 4) (_x31 : p true 1 5) (_x33 : ¬ p true 2 3) (_x28 : ¬ p true 1 2) (_x37 : ¬ p true 3 4) (_x26 : ¬ p true 0 5) (_x16 : p false 3 4) (_x29 : ¬ p true 1 3) (_x18 : p false 3 6) (_x38 : p true 3 5) (_x41 : p true 4 6) (_x35 : p true 2 5) (_x36 : p true 2 6) (_x25 : p true 0 4) (_x2 : p false 0 2) : False := by
  have h0 : ¬ p true 0 1 := fun t => c409 h _x25 t _x31 _x35 _x36 _x41
  have h1 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h2 : ¬ p true 0 3 := fun t => c693 h _x25 t _x38 _x35 _x36 _x41
  have h3 : ¬ p true 0 6 := fun t => c4934 h t _x34 h0 _x31 _x33 _x28 _x37 h2 _x38 _x35 _x36 _x25
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h3)
  have h5 : ¬ p false 1 4 := fun t => c194 h h4 _x2 h1 t _x16 _x18
  have h6 : p true 3 6 := Classical.byContradiction (fun t => c4928 h h1 h4 t _x31 _x37 _x26 _x16 _x29 _x18 _x38 _x41 _x35 _x36 _x25 _x2)
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c9 h h5 t)
  exact c833 h _x31 h7 _x34 _x36 h6 _x38
theorem c4936 (_x26 : ¬ p true 0 5) (_x29 : ¬ p true 1 3) (_x19 : ¬ p false 4 5) (_x38 : p true 3 5) (_x20 : ¬ p false 4 6) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c4922 h t _x29 _x19 _x38 _x20 _x14 _x15 _x3 _x2 _x1)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c4909 h t _x38 _x20 _x14 _x15 _x3 _x2 _x1)
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h5 : ¬ p false 0 4 := fun t => c4881 h t _x3 _x1 _x2
  have h6 : p true 0 4 := Classical.byContradiction (fun t => c4 h h5 t)
  have h7 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h8 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h9 : ¬ p true 0 3 := fun t => c693 h h6 t _x38 h4 h7 h8
  have h10 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h11 : ¬ p true 3 4 := fun t => c4924 h t h10 h0 h1 _x19 h3 _x38 _x20 _x14 _x15 h5 _x2 _x1
  have h12 : ¬ p true 1 2 := fun t => c4931 h t _x26 _x29 _x19 _x38 _x20 _x14 _x15 _x3 _x2 _x1
  have h13 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h12)
  have h14 : ¬ p true 2 3 := fun t => c4932 h t h12 _x26 h0 _x29 h2 h3 h9 _x38 h8 h7 h6 _x2 _x1
  have h15 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h14)
  have h16 : ¬ p false 1 5 := fun t => c4933 h t h15 h13 h10 h0 h1 _x19 h3 _x15 h5 _x2
  have h17 : p true 1 5 := Classical.byContradiction (fun t => c10 h h16 t)
  have h18 : ¬ p true 2 4 := fun t => c4935 h t h17 h14 h12 h11 _x26 h0 _x29 h3 _x38 h8 h4 h7 h6 _x2
  have h19 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h18)
  have h20 : ¬ p false 1 6 := fun t => c184 h _x2 _x1 t h3 h0 h19
  have h21 : ¬ p false 0 6 := fun t => c146 h t _x1 h13 h19 h0 h3
  have h22 : ¬ p false 3 5 := fun t => c26 h h10 _x1 h13 h19 h0 t
  exact c1865 h h16 _x14 h22 _x19 h21 h20 _x15 _x20
theorem c4937 (_x28 : p true 1 2) (_x26 : p true 0 5) (_x16 : p false 3 4) (_x40 : p true 4 5) (_x18 : p false 3 6) (_x38 : p true 3 5) (_x41 : p true 4 6) (_x35 : p true 2 5) (_x36 : p true 2 6) (_x25 : p true 0 4) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p true 2 3 := fun t => c727 h _x26 _x25 _x41 _x36 t _x38
  have h1 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h0)
  have h2 : ¬ p true 0 3 := fun t => c693 h _x25 t _x38 _x35 _x36 _x41
  have h3 : ¬ p true 1 6 := fun t => c487 h _x26 _x25 _x41 t _x28 _x35
  have h4 : ¬ p true 1 5 := fun t => c489 h _x26 _x25 _x41 _x36 _x28 t
  have h5 : ¬ p true 0 1 := fun t => c391 h _x26 t _x28 _x36 _x41 _x40
  have h6 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h3)
  have h7 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h4)
  have h8 : ¬ p false 2 4 := fun t => c184 h _x2 _x1 h6 _x18 _x16 t
  have h9 : ¬ p false 5 6 := fun t => c296 h _x2 _x1 h7 t _x18 h1
  have h10 : p true 2 4 := Classical.byContradiction (fun t => c13 h h8 t)
  have h11 : p true 5 6 := Classical.byContradiction (fun t => c21 h h9 t)
  have h12 : ¬ p true 3 6 := fun t => c713 h _x26 _x25 h10 _x36 t _x38
  have h13 : ¬ p true 1 4 := fun t => c469 h _x26 _x25 t _x28 _x36 h11
  have h14 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h13)
  have h15 : p true 3 4 := Classical.byContradiction (fun t => c1245 h h5 h13 h4 h3 h2 h0 t h12)
  have h16 : ¬ p false 0 6 := fun t => c206 h t _x2 h1 _x16 h14 h6
  have h17 : ¬ p true 0 6 := fun t => c719 h t _x25 h15 _x38 _x35 _x36
  exact c6 h h16 h17
theorem c4938 (_x6 : p false 0 6) (_x5 : ¬ p false 0 5) (_x21 : ¬ p false 5 6) (_x10 : p false 1 5) (_x7 : p false 1 2) (_x16 : p false 3 4) (_x18 : p false 3 6) (_x20 : ¬ p false 4 6) (_x14 : ¬ p false 2 5) (_x4 : ¬ p false 0 4) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 2 4 := fun t => c146 h _x6 _x1 _x7 t _x16 _x18
  have h1 : ¬ p false 1 4 := fun t => c194 h _x6 _x2 _x7 t _x16 _x18
  have h2 : ¬ p false 3 5 := fun t => c314 h _x6 _x2 _x7 _x10 t _x18
  exact c1778 h _x4 h1 h0 _x20 _x5 _x14 h2 _x21
theorem c4939 (_x31 : ¬ p true 1 5) (_x30 : ¬ p true 1 4) (_x39 : ¬ p true 3 6) (_x37 : ¬ p true 3 4) (_x28 : ¬ p true 1 2) (_x33 : ¬ p true 2 3) (_x40 : p true 4 5) (_x24 : ¬ p true 0 3) (_x35 : p true 2 5) (_x36 : p true 2 6) (_x25 : p true 0 4) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1260 h t _x28 _x30 _x31 _x24 _x33 _x37 _x39)
  have h1 : p true 1 6 := Classical.byContradiction (fun t => c1240 h _x28 _x30 _x31 t _x24 _x33 _x37 _x39)
  exact c421 h _x25 h0 h1 _x36 _x35 _x40
theorem c4940 (_x31 : p true 1 5) (_x34 : p true 2 4) (_x27 : p true 0 6) (_x28 : ¬ p true 1 2) (_x33 : ¬ p true 2 3) (_x38 : p true 3 5) (_x41 : p true 4 6) (_x35 : p true 2 5) (_x36 : p true 2 6) (_x25 : p true 0 4) : False := by
  have h0 : ¬ p true 3 4 := fun t => c719 h _x27 _x25 t _x38 _x35 _x36
  have h1 : ¬ p true 0 3 := fun t => c693 h _x25 t _x38 _x35 _x36 _x41
  have h2 : ¬ p true 0 1 := fun t => c409 h _x25 t _x31 _x35 _x36 _x41
  exact c4934 h _x27 _x34 h2 _x31 _x33 _x28 h0 h1 _x38 _x35 _x36 _x25
end A5.SevenCert
