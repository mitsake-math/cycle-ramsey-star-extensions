import A5Seven081
namespace A5.SevenCert
variable {p : Coloring} (h : Bad p)
include h
theorem c17695 (_x21 : p false 5 6) (_x35 : p true 2 5) (_x23 : p true 0 2) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 1 4 := fun t => c17659 h t _x35 _x23 _x36 _x19 _x31
  have h2 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h1)
  have h3 : ¬ p false 3 5 := fun t => c17632 h t _x23 _x36 _x19 _x31
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h h3 t)
  have h5 : ¬ p false 0 5 := fun t => c17536 h t _x23 _x36 _x19 _x31
  have h6 : p true 0 5 := Classical.byContradiction (fun t => c5 h h5 t)
  have h7 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h7)
  have h9 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h10 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h11 : p false 0 3 := Classical.byContradiction (fun t => c17683 h t _x21 _x35 _x23 _x36 _x19 _x31)
  have h12 : p false 0 6 := Classical.byContradiction (fun t => c17691 h t _x21 _x35 _x23 _x36 _x19 _x31)
  have h13 : ¬ p false 2 5 := fun t => c346 h h12 h11 h8 h0 t _x21
  have h14 : ¬ p false 3 4 := fun t => c242 h h12 h11 t h2 h0 h9
  have h15 : ¬ p false 2 4 := fun t => c230 h h12 h11 h8 h2 t h9
  have h16 : p true 3 4 := Classical.byContradiction (fun t => c16 h h14 t)
  have h17 : p true 2 4 := Classical.byContradiction (fun t => c13 h h15 t)
  have h18 : ¬ p true 0 1 := fun t => c65 h _x23 t _x31 h4 h16 h17
  have h19 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h18)
  have h20 : ¬ p true 0 6 := fun t => c17692 h t h19 h16 h11 h1 _x35 h4 _x23 h7 _x36 h10 _x31
  have h21 : ¬ p true 3 6 := fun t => c17694 h t h20 h17 h16 h11 h1 h4 h6 _x23 h7 _x36 _x31
  have h22 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h21)
  have h23 : p true 4 6 := Classical.byContradiction (fun t => c17684 h h19 h21 t h16 h11 h1 h4 _x23 h7 _x36 h10 _x31)
  have h24 : p false 1 5 := Classical.byContradiction (fun t => c17693 h h21 t h20 h13 h12 h11 h1 h3 h5 _x23 h7 _x36 h10 _x31)
  have h25 : ¬ p false 0 4 := fun t => c248 h t h11 h22 h9 h0 h2
  have h26 : ¬ p false 2 3 := fun t => c354 h h12 h11 t h0 h24 _x21
  have h27 : p true 0 4 := Classical.byContradiction (fun t => c4 h h25 t)
  have h28 : p true 2 3 := Classical.byContradiction (fun t => c12 h h26 t)
  have h29 : ¬ p true 1 2 := fun t => c79 h h27 _x23 t _x31 h4 h16
  have h30 : ¬ p true 5 6 := fun t => c625 h h6 _x23 h28 h16 h23 t
  exact c17584 h h20 h30 h1 h29 h18 h28 h6 _x23 h7 _x36 h10
theorem c17696 (_x6 : p false 0 6) (_x16 : ¬ p false 3 4) (_x37 : p true 3 4) (_x3 : p false 0 3) (_x21 : ¬ p false 5 6) (_x30 : ¬ p true 1 4) (_x17 : ¬ p false 3 5) (_x5 : ¬ p false 0 5) (_x23 : p true 0 2) (_x29 : ¬ p true 1 3) (_x36 : ¬ p true 2 6) (_x40 : p true 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h6 : ¬ p false 2 4 := fun t => c230 h _x6 _x3 h4 h1 t h5
  have h7 : p true 2 4 := Classical.byContradiction (fun t => c13 h h6 t)
  have h8 : ¬ p true 0 1 := fun t => c65 h _x23 t _x31 h2 _x37 h7
  have h9 : ¬ p true 3 6 := fun t => c637 h h3 _x23 h7 _x37 t h0
  have h10 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h8)
  have h11 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h9)
  have h12 : p true 4 6 := Classical.byContradiction (fun t => c17684 h h10 h9 t _x37 _x3 _x30 h2 _x23 _x29 _x36 _x40 _x31)
  have h13 : ¬ p true 2 3 := fun t => c625 h h3 _x23 t _x37 h12 h0
  have h14 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h13)
  have h15 : p false 2 5 := Classical.byContradiction (fun t => c17636 h _x21 _x3 h14 _x16 h10 _x6 h12 t _x17 _x5 h4 h5 _x40)
  have h16 : ¬ p false 1 5 := fun t => c286 h _x6 h10 t h15 h14 h11
  have h17 : ¬ p false 4 6 := fun t => c17652 h t h16 _x6 _x21 h10 _x3 h14 _x16 _x17 _x5 h4 h5
  exact c17653 h h6 h17 h16 _x6 _x21 h14 _x16 _x17 _x5 h4 h5
theorem c17697 (_x6 : ¬ p false 0 6) (_x37 : p true 3 4) (_x3 : p false 0 3) (_x35 : p true 2 5) (_x23 : p true 0 2) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p false 5 6 := fun t => c17695 h t _x35 _x23 _x36 _x19 _x31
  have h1 : p true 5 6 := Classical.byContradiction (fun t => c21 h h0 t)
  have h2 : ¬ p true 1 4 := fun t => c17659 h t _x35 _x23 _x36 _x19 _x31
  have h3 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h2)
  have h4 : ¬ p false 3 5 := fun t => c17632 h t _x23 _x36 _x19 _x31
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17 h h4 t)
  have h6 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h6)
  have h8 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h9 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h10 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h11 : ¬ p true 4 6 := fun t => c647 h h10 _x23 _x35 h5 _x37 t
  have h12 : ¬ p true 3 6 := fun t => c651 h h10 _x23 _x35 h9 _x37 t
  have h13 : ¬ p true 2 4 := fun t => c635 h h10 _x23 t _x37 h5 h1
  have h14 : ¬ p false 0 1 := fun t => c17692 h h10 t _x37 _x3 h2 _x35 h5 _x23 h6 _x36 h9 _x31
  have h15 : ¬ p true 2 3 := fun t => c623 h h10 _x23 t _x37 h9 h1
  have h16 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h11)
  have h17 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h12)
  have h18 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h13)
  have h19 : ¬ p false 0 4 := fun t => c17144 h t h7 h14
  have h20 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h15)
  have h21 : ¬ p false 0 2 := fun t => c224 h _x3 t h8 h16 h3 h7
  have h22 : p false 2 5 := Classical.byContradiction (fun t => c17498 h h16 h14 t h0 _x3 h4 h18 h19 _x23 h7 h8 _x19)
  exact c17211 h h3 h20 h17 h4 h22 _x19 h21 h16 _x6 h7 h14
theorem c17698 (_x37 : p true 3 4) (_x3 : p false 0 3) (_x35 : p true 2 5) (_x23 : p true 0 2) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 5 6 := fun t => c17695 h t _x35 _x23 _x36 _x19 _x31
  have h2 : ¬ p true 1 4 := fun t => c17659 h t _x35 _x23 _x36 _x19 _x31
  have h3 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h2)
  have h4 : ¬ p false 3 5 := fun t => c17632 h t _x23 _x36 _x19 _x31
  have h5 : ¬ p false 0 5 := fun t => c17536 h t _x23 _x36 _x19 _x31
  have h6 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h7 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h8 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h9 : p false 0 6 := Classical.byContradiction (fun t => c17697 h t _x37 _x3 _x35 _x23 _x36 _x19 _x31)
  have h10 : ¬ p false 3 4 := fun t => c242 h h9 _x3 t h3 h0 h7
  exact c17696 h h9 h10 _x37 _x3 h1 h2 h4 h5 _x23 h6 _x36 h8 _x31
theorem c17699 (_x18 : p false 3 6) (_x3 : p false 0 3) (_x35 : p true 2 5) (_x23 : p true 0 2) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 1 4 := fun t => c17659 h t _x35 _x23 _x36 _x19 _x31
  have h2 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h1)
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h4 : ¬ p true 3 4 := fun t => c17698 h t _x3 _x35 _x23 _x36 _x19 _x31
  have h5 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h4)
  have h6 : ¬ p false 0 6 := fun t => c242 h t _x3 h5 h2 h0 h3
  have h7 : p true 0 6 := Classical.byContradiction (fun t => c6 h h6 t)
  have h8 : ¬ p false 5 6 := fun t => c17695 h t _x35 _x23 _x36 _x19 _x31
  have h9 : ¬ p false 3 5 := fun t => c17632 h t _x23 _x36 _x19 _x31
  have h10 : p true 3 5 := Classical.byContradiction (fun t => c17 h h9 t)
  have h11 : ¬ p false 0 5 := fun t => c17536 h t _x23 _x36 _x19 _x31
  have h12 : p true 0 5 := Classical.byContradiction (fun t => c5 h h11 t)
  have h13 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h14 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h13)
  have h15 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h16 : ¬ p false 0 4 := fun t => c248 h t _x3 _x18 h3 h0 h2
  have h17 : ¬ p false 0 1 := fun t => c17687 h t _x18 h4 h7 _x3 h1 _x35 h10 h12 _x23 h3 h15 _x31
  have h18 : p true 0 4 := Classical.byContradiction (fun t => c4 h h16 t)
  have h19 : ¬ p false 0 2 := fun t => c17686 h t h18 h5 _x3 h2 _x35 _x23 h14 h3 _x31
  have h20 : p false 2 5 := Classical.byContradiction (fun t => c1072 h h17 h19 h16 h6 t h9 _x19 h8)
  have h21 : p false 1 5 := Classical.byContradiction (fun t => c1073 h h17 h19 h16 h6 t h9 _x19 h8)
  exact c840 h h21 h2 h5 _x18 h3 h20
theorem c17700 (_x1 : ¬ p false 0 1) (_x3 : p false 0 3) (_x35 : p true 2 5) (_x23 : p true 0 2) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 3 5 := fun t => c17632 h t _x23 _x36 _x19 _x31
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h h1 t)
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h4 : ¬ p true 1 4 := fun t => c17659 h t _x35 _x23 _x36 _x19 _x31
  have h5 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h4)
  have h6 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h7 : ¬ p true 3 4 := fun t => c17698 h t _x3 _x35 _x23 _x36 _x19 _x31
  have h8 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h7)
  have h9 : ¬ p false 0 6 := fun t => c242 h t _x3 h8 h5 h0 h6
  have h10 : p true 0 6 := Classical.byContradiction (fun t => c6 h h9 t)
  have h11 : ¬ p false 3 6 := fun t => c17699 h t _x3 _x35 _x23 _x36 _x19 _x31
  have h12 : p true 3 6 := Classical.byContradiction (fun t => c18 h h11 t)
  have h13 : ¬ p true 2 4 := fun t => c639 h h10 _x23 t h3 h2 h12
  have h14 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h13)
  have h15 : ¬ p false 5 6 := fun t => c17695 h t _x35 _x23 _x36 _x19 _x31
  have h16 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h17 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h16)
  have h18 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h19 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h20 : ¬ p false 0 4 := fun t => c17144 h t h17 _x1
  have h21 : ¬ p true 4 6 := fun t => c529 h h19 h18 _x31 h2 h12 t
  have h22 : ¬ p false 0 2 := fun t => c17686 h t h19 h8 _x3 h5 _x35 _x23 h17 h6 _x31
  have h23 : p false 2 5 := Classical.byContradiction (fun t => c17497 h h12 _x1 t h15 _x3 h1 h14 h20 _x23 h17 _x19)
  have h24 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h21)
  have h25 : p false 1 5 := Classical.byContradiction (fun t => c1073 h _x1 h22 h20 h9 t h1 _x19 h15)
  exact c808 h h25 h17 h8 h24 h6 h23
theorem c17701 (_x3 : p false 0 3) (_x35 : p true 2 5) (_x23 : p true 0 2) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 1 4 := fun t => c17659 h t _x35 _x23 _x36 _x19 _x31
  have h2 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h1)
  have h3 : ¬ p false 3 5 := fun t => c17632 h t _x23 _x36 _x19 _x31
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h h3 t)
  have h5 : ¬ p false 0 5 := fun t => c17536 h t _x23 _x36 _x19 _x31
  have h6 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h7 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h8 : ¬ p true 3 4 := fun t => c17698 h t _x3 _x35 _x23 _x36 _x19 _x31
  have h9 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h8)
  have h10 : ¬ p false 0 6 := fun t => c242 h t _x3 h9 h2 h0 h6
  have h11 : p true 0 6 := Classical.byContradiction (fun t => c6 h h10 t)
  have h12 : ¬ p false 3 6 := fun t => c17699 h t _x3 _x35 _x23 _x36 _x19 _x31
  have h13 : p true 3 6 := Classical.byContradiction (fun t => c18 h h12 t)
  have h14 : ¬ p true 2 4 := fun t => c639 h h11 _x23 t h7 h4 h13
  have h15 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h14)
  have h16 : p false 0 1 := Classical.byContradiction (fun t => c17700 h t _x3 _x35 _x23 _x36 _x19 _x31)
  have h17 : ¬ p false 4 6 := fun t => c152 h _x3 h16 h0 h6 t h9
  have h18 : ¬ p false 1 6 := fun t => c180 h _x3 h16 t h6 h15 h9
  have h19 : p false 1 5 := Classical.byContradiction (fun t => c1874 h h5 t h3 _x19 h10 h18 h12 h17)
  have h20 : p false 2 5 := Classical.byContradiction (fun t => c1869 h h5 t h3 _x19 h10 h18 h12 h17)
  exact c60 h _x3 h16 h19 h20 h15 h9
theorem c17702 (_x4 : p false 0 4) (_x20 : p false 4 6) (_x27 : p true 0 6) (_x24 : p true 0 3) (_x42 : p true 5 6) (_x35 : p true 2 5) (_x23 : p true 0 2) (_x29 : ¬ p true 1 3) (_x15 : p false 2 6) (_x40 : p true 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : ¬ p false 2 3 := fun t => c17592 h _x4 t _x20 h0 _x15
  have h2 : ¬ p true 2 3 := fun t => c17596 h _x27 t _x24 _x4 _x42 _x35 _x23 _x29 _x15 _x40 _x31
  exact c12 h h1 h2
theorem c17703 (_x39 : p true 3 6) (_x6 : ¬ p false 0 6) (_x16 : p false 3 4) (_x35 : p true 2 5) (_x23 : p true 0 2) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h1 : ¬ p false 0 3 := fun t => c17701 h t _x35 _x23 _x36 _x19 _x31
  have h2 : p true 0 3 := Classical.byContradiction (fun t => c3 h h1 t)
  have h3 : ¬ p false 5 6 := fun t => c17695 h t _x35 _x23 _x36 _x19 _x31
  have h4 : p true 5 6 := Classical.byContradiction (fun t => c21 h h3 t)
  have h5 : ¬ p true 1 4 := fun t => c17659 h t _x35 _x23 _x36 _x19 _x31
  have h6 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h5)
  have h7 : ¬ p false 3 5 := fun t => c17632 h t _x23 _x36 _x19 _x31
  have h8 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h9 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h8)
  have h10 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h11 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h12 : ¬ p true 4 6 := fun t => c653 h h2 _x23 _x35 h11 t _x39
  have h13 : ¬ p true 1 6 := fun t => c333 h h2 _x23 _x35 _x31 t _x39
  have h14 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h12)
  have h15 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h13)
  have h16 : ¬ p false 0 4 := fun t => c17702 h t h14 h0 h2 h4 _x35 _x23 h8 h10 h11 _x31
  have h17 : p true 0 4 := Classical.byContradiction (fun t => c4 h h16 t)
  have h18 : ¬ p true 2 3 := fun t => c723 h h0 h17 h11 _x35 t _x39
  have h19 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h18)
  have h20 : ¬ p false 0 2 := fun t => c13106 h h6 h19 h14 h9 h7 _x16 h10 h15 t h3
  have h21 : p false 2 5 := Classical.byContradiction (fun t => c1062 h h20 h1 h16 _x6 t h7 _x19 h3)
  have h22 : p false 1 5 := Classical.byContradiction (fun t => c1063 h h20 h1 h16 _x6 t h7 _x19 h3)
  exact c808 h h22 h9 _x16 h14 h10 h21
theorem c17705 (_x4 : ¬ p false 0 4) (_x14 : ¬ p false 2 5) (_x6 : ¬ p false 0 6) (_x16 : p false 3 4) (_x3 : ¬ p false 0 3) (_x21 : ¬ p false 5 6) (_x9 : p false 1 4) (_x35 : p true 2 5) (_x17 : ¬ p false 3 5) (_x23 : p true 0 2) (_x8 : p false 1 3) (_x15 : p false 2 6) (_x19 : ¬ p false 4 5) : False := by
  have h0 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c1067 h t _x3 _x4 _x6 _x14 _x17 _x19 _x21)
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c1062 h t _x3 _x4 _x6 _x14 _x17 _x19 _x21)
  exact c17673 h h3 _x16 h2 h0 _x9 _x35 _x23 _x8 _x15 h1
theorem c17706 (_x4 : p false 0 4) (_x18 : p false 3 6) (_x16 : p false 3 4) (_x8 : p false 1 3) (_x15 : p false 2 6) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c17144 h _x4 _x8 t)
  exact c150 h _x4 h1 h0 _x15 _x18 _x16
theorem c17707 (_x6 : ¬ p false 0 6) (_x16 : p false 3 4) (_x35 : p true 2 5) (_x23 : p true 0 2) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p false 0 3 := fun t => c17701 h t _x35 _x23 _x36 _x19 _x31
  have h1 : ¬ p false 5 6 := fun t => c17695 h t _x35 _x23 _x36 _x19 _x31
  have h2 : ¬ p true 1 4 := fun t => c17659 h t _x35 _x23 _x36 _x19 _x31
  have h3 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h2)
  have h4 : ¬ p false 3 5 := fun t => c17632 h t _x23 _x36 _x19 _x31
  have h5 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h5)
  have h7 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h8 : ¬ p true 3 6 := fun t => c17703 h t _x6 _x16 _x35 _x23 _x36 _x19 _x31
  have h9 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h8)
  have h10 : ¬ p false 0 4 := fun t => c17706 h t h9 _x16 h6 h7
  have h11 : p false 2 5 := Classical.byContradiction (fun t => c17705 h h10 t _x6 _x16 h0 h1 h3 _x35 h4 _x23 h6 h7 _x19)
  have h12 : ¬ p false 1 5 := fun t => c840 h t h3 _x16 h9 h7 h11
  have h13 : p false 0 2 := Classical.byContradiction (fun t => c1063 h t h0 h10 _x6 h12 h4 _x19 h1)
  have h14 : p false 0 1 := Classical.byContradiction (fun t => c1068 h t h0 h10 _x6 h12 h4 _x19 h1)
  exact c172 h h13 h14 h3 _x16 h9 h7
theorem c17708 (_x1 : p false 0 1) (_x6 : p false 0 6) (_x16 : p false 3 4) (_x24 : p true 0 3) (_x42 : p true 5 6) (_x30 : ¬ p true 1 4) (_x35 : p true 2 5) (_x38 : p true 3 5) (_x23 : p true 0 2) (_x29 : ¬ p true 1 3) (_x36 : ¬ p true 2 6) (_x40 : p true 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h3 : ¬ p false 0 4 := fun t => c258 h _x6 t _x16 h1 h0 h2
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c4 h h3 t)
  have h5 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h6 : ¬ p false 2 4 := fun t => c158 h _x6 _x1 h1 _x16 t h2
  have h7 : ¬ p false 2 3 := fun t => c170 h _x6 _x1 h5 _x16 t h2
  have h8 : ¬ p true 4 6 := fun t => c17623 h _x16 _x1 _x42 _x6 h5 t _x35 h1 h2
  have h9 : p true 2 4 := Classical.byContradiction (fun t => c13 h h6 t)
  have h10 : p true 2 3 := Classical.byContradiction (fun t => c12 h h7 t)
  have h11 : ¬ p true 1 2 := fun t => c127 h h4 _x24 _x38 _x31 t h9
  have h12 : ¬ p true 3 6 := fun t => c641 h _x24 _x23 h9 _x40 _x42 t
  have h13 : ¬ p true 0 1 := fun t => c67 h _x24 t _x31 _x40 h9 h10
  exact c17665 h h12 h13 h10 h11 h9 h8 _x24 _x30 _x29 _x36 _x40
theorem c17709 (_x18 : p false 3 6) (_x14 : p false 2 5) (_x1 : ¬ p false 0 1) (_x4 : ¬ p false 0 4) (_x6 : p false 0 6) (_x16 : p false 3 4) (_x3 : ¬ p false 0 3) (_x21 : ¬ p false 5 6) (_x9 : p false 1 4) (_x17 : ¬ p false 3 5) (_x15 : p false 2 6) (_x19 : ¬ p false 4 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 0 2 := fun t => c194 h _x6 t h0 _x9 _x16 _x18
  have h2 : ¬ p false 1 5 := fun t => c840 h t _x9 _x16 _x18 _x15 _x14
  exact c1083 h _x1 h1 _x3 _x4 h2 _x17 _x19 _x21
theorem c17710 (_x14 : p false 2 5) (_x16 : p false 3 4) (_x35 : p true 2 5) (_x23 : p true 0 2) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h2 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h3 : ¬ p false 3 5 := fun t => c17632 h t _x23 _x36 _x19 _x31
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h h3 t)
  have h5 : ¬ p true 1 4 := fun t => c17659 h t _x35 _x23 _x36 _x19 _x31
  have h6 : ¬ p false 5 6 := fun t => c17695 h t _x35 _x23 _x36 _x19 _x31
  have h7 : p true 5 6 := Classical.byContradiction (fun t => c21 h h6 t)
  have h8 : ¬ p false 0 3 := fun t => c17701 h t _x35 _x23 _x36 _x19 _x31
  have h9 : p true 0 3 := Classical.byContradiction (fun t => c3 h h8 t)
  have h10 : p false 0 6 := Classical.byContradiction (fun t => c17707 h t _x16 _x35 _x23 _x36 _x19 _x31)
  have h11 : ¬ p false 0 1 := fun t => c17708 h t h10 _x16 h9 h7 h5 _x35 h4 _x23 h2 _x36 h1 _x31
  have h12 : p true 0 1 := Classical.byContradiction (fun t => c1 h h11 t)
  have h13 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h2)
  have h14 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h15 : ¬ p false 0 4 := fun t => c258 h h10 t _x16 h13 h0 h14
  have h16 : p true 0 4 := Classical.byContradiction (fun t => c4 h h15 t)
  have h17 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h5)
  have h18 : ¬ p false 3 6 := fun t => c17709 h t _x14 h11 h15 h10 _x16 h8 h6 h17 h3 h14 _x19
  have h19 : p true 3 6 := Classical.byContradiction (fun t => c18 h h18 t)
  have h20 : ¬ p true 4 6 := fun t => c653 h h9 _x23 _x35 h1 t h19
  have h21 : ¬ p false 1 5 := fun t => c17517 h h19 t _x14 h7 h12 h9 h4 h16 _x23 h1 _x31
  have h22 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h20)
  exact c17657 h h8 h21 h22 h11 h6 _x16 h3 h13 _x19
theorem c17711 (_x16 : p false 3 4) (_x35 : p true 2 5) (_x23 : p true 0 2) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 0 3 := fun t => c17701 h t _x35 _x23 _x36 _x19 _x31
  have h2 : p true 0 3 := Classical.byContradiction (fun t => c3 h h1 t)
  have h3 : ¬ p false 5 6 := fun t => c17695 h t _x35 _x23 _x36 _x19 _x31
  have h4 : p true 5 6 := Classical.byContradiction (fun t => c21 h h3 t)
  have h5 : ¬ p true 1 4 := fun t => c17659 h t _x35 _x23 _x36 _x19 _x31
  have h6 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h5)
  have h7 : ¬ p false 3 5 := fun t => c17632 h t _x23 _x36 _x19 _x31
  have h8 : p true 3 5 := Classical.byContradiction (fun t => c17 h h7 t)
  have h9 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h10 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h9)
  have h11 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h12 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h13 : p false 0 6 := Classical.byContradiction (fun t => c17707 h t _x16 _x35 _x23 _x36 _x19 _x31)
  have h14 : ¬ p false 0 4 := fun t => c258 h h13 t _x16 h10 h0 h11
  have h15 : ¬ p false 0 1 := fun t => c17708 h t h13 _x16 h2 h4 h5 _x35 h8 _x23 h9 _x36 h12 _x31
  have h16 : p true 0 1 := Classical.byContradiction (fun t => c1 h h15 t)
  have h17 : ¬ p false 2 5 := fun t => c17710 h t _x16 _x35 _x23 _x36 _x19 _x31
  have h18 : p false 0 2 := Classical.byContradiction (fun t => c1082 h h15 t h1 h14 h17 h7 _x19 h3)
  have h19 : ¬ p false 4 6 := fun t => c190 h h13 h18 h0 h10 _x16 t
  have h20 : ¬ p true 4 6 := fun t => c10556 h _x16 t h18 h12 _x31 h11 h16 h6 h0 h13
  exact c20 h h19 h20
theorem c17712 (_x1 : ¬ p false 0 1) (_x6 : p false 0 6) (_x13 : p false 2 4) (_x20 : p false 4 6) (_x37 : p true 3 4) (_x3 : ¬ p false 0 3) (_x21 : ¬ p false 5 6) (_x9 : p false 1 4) (_x17 : ¬ p false 3 5) (_x23 : p true 0 2) (_x8 : p false 1 3) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h4 : ¬ p false 0 4 := fun t => c17144 h t _x8 _x1
  have h5 : ¬ p true 2 3 := fun t => c69 h _x23 h2 _x31 h1 _x37 t
  have h6 : ¬ p true 3 6 := fun t => c535 h h3 h2 _x31 h0 t _x37
  have h7 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h5)
  have h8 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h6)
  have h9 : ¬ p false 0 2 := fun t => c202 h _x6 t h7 _x8 _x9 _x20
  have h10 : p false 2 5 := Classical.byContradiction (fun t => c1082 h _x1 h9 _x3 h4 t _x17 _x19 _x21)
  have h11 : p false 1 5 := Classical.byContradiction (fun t => c1083 h _x1 h9 _x3 h4 t _x17 _x19 _x21)
  exact c822 h h11 _x8 h8 _x20 _x13 h10
theorem c17713 (_x6 : p false 0 6) (_x35 : p true 2 5) (_x23 : p true 0 2) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h1 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h2 : ¬ p false 3 5 := fun t => c17632 h t _x23 _x36 _x19 _x31
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h h2 t)
  have h4 : ¬ p true 1 4 := fun t => c17659 h t _x35 _x23 _x36 _x19 _x31
  have h5 : ¬ p false 0 3 := fun t => c17701 h t _x35 _x23 _x36 _x19 _x31
  have h6 : p true 0 3 := Classical.byContradiction (fun t => c3 h h5 t)
  have h7 : ¬ p false 5 6 := fun t => c17695 h t _x35 _x23 _x36 _x19 _x31
  have h8 : p true 5 6 := Classical.byContradiction (fun t => c21 h h7 t)
  have h9 : ¬ p false 3 4 := fun t => c17711 h t _x35 _x23 _x36 _x19 _x31
  have h10 : p true 3 4 := Classical.byContradiction (fun t => c16 h h9 t)
  have h11 : ¬ p true 4 6 := fun t => c657 h h6 _x23 _x35 h8 t h10
  have h12 : ¬ p true 2 4 := fun t => c17667 h t h10 h11 h6 h4 _x35 h3 _x23 h1 _x36 h0 _x31
  have h13 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h12)
  have h14 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h11)
  have h15 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h4)
  have h16 : ¬ p false 0 5 := fun t => c17536 h t _x23 _x36 _x19 _x31
  have h17 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h1)
  have h18 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h19 : p false 0 1 := Classical.byContradiction (fun t => c17712 h t _x6 h13 h14 h10 h5 h7 h15 h2 _x23 h17 _x19 _x31)
  have h20 : ¬ p false 2 3 := fun t => c154 h _x6 h19 h17 t h13 h14
  have h21 : p true 2 3 := Classical.byContradiction (fun t => c12 h h20 t)
  have h22 : ¬ p true 0 4 := fun t => c17598 h h10 h6 h21 t h4 h8 _x35 _x23 h1 _x36 h0 _x31
  have h23 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h22)
  have h24 : p false 2 5 := Classical.byContradiction (fun t => c17597 h h23 h4 h7 h14 t _x23 _x36 _x19 _x31)
  have h25 : ¬ p false 3 6 := fun t => c162 h h23 h19 h17 t h18 h13
  have h26 : ¬ p false 1 5 := fun t => c470 h _x6 h23 h15 t h24 h18
  exact c1669 h h5 h20 h9 h25 h16 h26 _x19 h7
theorem c17714 (_x1 : p false 0 1) (_x12 : p false 2 3) (_x18 : p false 3 6) (_x4 : ¬ p false 0 4) (_x6 : ¬ p false 0 6) (_x13 : p false 2 4) (_x20 : p false 4 6) (_x3 : ¬ p false 0 3) (_x21 : ¬ p false 5 6) (_x9 : p false 1 4) (_x17 : ¬ p false 3 5) (_x8 : p false 1 3) (_x19 : ¬ p false 4 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 0 2 := fun t => c164 h t _x1 _x8 _x18 _x20 _x13
  have h2 : ¬ p false 1 5 := fun t => c5470 h _x18 t _x13 _x9 _x20 _x1 h0 _x12
  exact c1063 h h1 _x3 _x4 _x6 h2 _x17 _x19 _x21
theorem c17715 (_x12 : p false 2 3) (_x18 : p false 3 6) (_x19 : ¬ p false 4 5) (_x4 : ¬ p false 0 4) (_x6 : ¬ p false 0 6) (_x13 : p false 2 4) (_x20 : p false 4 6) (_x3 : ¬ p false 0 3) (_x21 : ¬ p false 5 6) (_x9 : p false 1 4) (_x17 : ¬ p false 3 5) (_x8 : p false 1 3) : False := by
  have h0 : ¬ p false 0 1 := fun t => c17714 h t _x12 _x18 _x4 _x6 _x13 _x20 _x3 _x21 _x9 _x17 _x8 _x19
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c1068 h h0 _x3 _x4 _x6 t _x17 _x19 _x21)
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c1067 h h0 _x3 _x4 _x6 t _x17 _x19 _x21)
  exact c848 h h1 _x9 _x20 _x18 _x12 h2
theorem c17716 (_x35 : p true 2 5) (_x23 : p true 0 2) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p false 3 5 := fun t => c17632 h t _x23 _x36 _x19 _x31
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h h0 t)
  have h2 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h2)
  have h4 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h5 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h6 : ¬ p true 1 4 := fun t => c17659 h t _x35 _x23 _x36 _x19 _x31
  have h7 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h6)
  have h8 : ¬ p false 5 6 := fun t => c17695 h t _x35 _x23 _x36 _x19 _x31
  have h9 : p true 5 6 := Classical.byContradiction (fun t => c21 h h8 t)
  have h10 : ¬ p false 0 3 := fun t => c17701 h t _x35 _x23 _x36 _x19 _x31
  have h11 : p true 0 3 := Classical.byContradiction (fun t => c3 h h10 t)
  have h12 : ¬ p false 3 4 := fun t => c17711 h t _x35 _x23 _x36 _x19 _x31
  have h13 : p true 3 4 := Classical.byContradiction (fun t => c16 h h12 t)
  have h14 : ¬ p true 4 6 := fun t => c657 h h11 _x23 _x35 h9 t h13
  have h15 : ¬ p true 2 4 := fun t => c17667 h t h13 h14 h11 h6 _x35 h1 _x23 h2 _x36 h5 _x31
  have h16 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h14)
  have h17 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h15)
  have h18 : ¬ p false 0 6 := fun t => c17713 h t _x35 _x23 _x36 _x19 _x31
  have h19 : p true 0 6 := Classical.byContradiction (fun t => c6 h h18 t)
  have h20 : ¬ p true 3 6 := fun t => c651 h h19 _x23 _x35 h5 h13 t
  have h21 : ¬ p true 2 3 := fun t => c623 h h19 _x23 t h13 h5 h9
  have h22 : ¬ p false 0 4 := fun t => c17702 h t h16 h19 h11 h9 _x35 _x23 h2 h4 h5 _x31
  have h23 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h20)
  have h24 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h21)
  exact c17715 h h24 h23 _x19 h22 h18 h17 h16 h10 h8 h7 h0 h3
theorem c17717 (_x12 : p false 2 3) (_x18 : p false 3 6) (_x20 : p false 4 6) (_x4 : ¬ p false 0 4) (_x9 : p false 1 4) (_x21 : ¬ p false 5 6) (_x6 : ¬ p false 0 6) (_x3 : ¬ p false 0 3) (_x14 : p false 2 5) (_x17 : ¬ p false 3 5) (_x19 : ¬ p false 4 5) : False := by
  have h0 : ¬ p false 1 5 := fun t => c848 h t _x9 _x20 _x18 _x12 _x14
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c1063 h t _x3 _x4 _x6 h0 _x17 _x19 _x21)
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c1068 h t _x3 _x4 _x6 h0 _x17 _x19 _x21)
  exact c176 h h1 h2 _x9 _x20 _x18 _x12
theorem c17718 (_x18 : p false 3 6) (_x20 : p false 4 6) (_x4 : ¬ p false 0 4) (_x9 : p false 1 4) (_x21 : ¬ p false 5 6) (_x6 : ¬ p false 0 6) (_x3 : ¬ p false 0 3) (_x14 : p false 2 5) (_x17 : ¬ p false 3 5) (_x23 : p true 0 2) (_x8 : p false 1 3) (_x15 : p false 2 6) (_x19 : ¬ p false 4 5) : False := by
  have h0 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h2 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h4 : ¬ p false 2 3 := fun t => c17717 h t _x18 _x20 _x4 _x9 _x21 _x6 _x3 _x14 _x17 _x19
  have h5 : p true 2 3 := Classical.byContradiction (fun t => c12 h h4 t)
  have h6 : ¬ p true 3 4 := fun t => c623 h h1 _x23 h5 t h3 h0
  have h7 : ¬ p true 2 4 := fun t => c671 h h1 h2 h5 t h3 h0
  have h8 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h6)
  have h9 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h7)
  have h10 : ¬ p false 1 5 := fun t => c808 h t _x8 h8 _x20 _x15 _x14
  have h11 : p false 0 2 := Classical.byContradiction (fun t => c1063 h t _x3 _x4 _x6 h10 _x17 _x19 _x21)
  have h12 : p false 0 1 := Classical.byContradiction (fun t => c1068 h t _x3 _x4 _x6 h10 _x17 _x19 _x21)
  exact c164 h h11 h12 _x8 _x18 _x20 h9
theorem c17719 (_x20 : p false 4 6) (_x4 : ¬ p false 0 4) (_x9 : p false 1 4) (_x21 : ¬ p false 5 6) (_x6 : ¬ p false 0 6) (_x3 : ¬ p false 0 3) (_x23 : p true 0 2) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h1 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h2 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h3 : ¬ p true 2 5 := fun t => c17716 h t _x23 _x36 _x19 _x31
  have h4 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h3)
  have h5 : ¬ p false 3 5 := fun t => c17632 h t _x23 _x36 _x19 _x31
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h h5 t)
  have h7 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h7)
  have h9 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h10 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h11 : ¬ p false 3 6 := fun t => c17718 h t _x20 _x4 _x9 _x21 _x6 _x3 h4 h5 _x23 h8 h9 _x19
  have h12 : p true 3 6 := Classical.byContradiction (fun t => c18 h h11 t)
  have h13 : ¬ p true 1 4 := fun t => c585 h h0 h2 h12 h1 _x31 t
  have h14 : ¬ p true 2 4 := fun t => c641 h h2 _x23 t h10 h1 h12
  have h15 : ¬ p true 1 6 := fun t => c581 h h0 h2 h12 t _x31 h10
  have h16 : ¬ p true 2 3 := fun t => c633 h h0 _x23 t h12 h1 h10
  have h17 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h15)
  have h18 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h16)
  have h19 : p true 0 1 := Classical.byContradiction (fun t => c1202 h t h7 h13 h15 h16 h14 h3 _x36)
  have h20 : ¬ p true 3 4 := fun t => c535 h h0 h19 _x31 h1 h12 t
  have h21 : ¬ p false 1 5 := fun t => c17517 h h12 t h4 h1 h19 h2 h6 h0 _x23 h10 _x31
  have h22 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h20)
  have h23 : p false 0 2 := Classical.byContradiction (fun t => c1063 h t _x3 _x4 _x6 h21 h5 _x19 _x21)
  exact c13106 h _x9 h18 _x20 h8 h5 h22 h9 h17 h23 _x21
theorem c17720 (_x4 : ¬ p false 0 4) (_x9 : p false 1 4) (_x21 : ¬ p false 5 6) (_x6 : ¬ p false 0 6) (_x3 : ¬ p false 0 3) (_x23 : p true 0 2) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h2 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h3 : ¬ p true 2 5 := fun t => c17716 h t _x23 _x36 _x19 _x31
  have h4 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h3)
  have h5 : ¬ p false 3 5 := fun t => c17632 h t _x23 _x36 _x19 _x31
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h h5 t)
  have h7 : ¬ p false 0 5 := fun t => c17536 h t _x23 _x36 _x19 _x31
  have h8 : p true 0 5 := Classical.byContradiction (fun t => c5 h h7 t)
  have h9 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h10 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h11 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h12 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h13 : ¬ p false 4 6 := fun t => c17719 h t _x4 _x9 _x21 _x6 _x3 _x23 _x36 _x19 _x31
  have h14 : p true 4 6 := Classical.byContradiction (fun t => c20 h h13 t)
  have h15 : ¬ p true 1 4 := fun t => c571 h h1 h2 h6 _x31 t h14
  have h16 : ¬ p true 2 3 := fun t => c627 h h1 _x23 t h6 h11 h14
  have h17 : ¬ p true 2 4 := fun t => c645 h h2 _x23 t h14 h0 h6
  have h18 : ¬ p true 1 6 := fun t => c573 h h12 h2 h6 _x31 t h14
  have h19 : ¬ p true 3 6 := fun t => c17542 h t h3 h0 h14 h12 h2 h8 _x23 h9 _x36 h11 _x31
  have h20 : p true 0 1 := Classical.byContradiction (fun t => c1202 h t h9 h15 h18 h16 h17 h3 _x36)
  have h21 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h17)
  have h22 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h18)
  have h23 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h19)
  have h24 : ¬ p true 3 4 := fun t => c527 h h1 h20 _x31 h6 t h14
  have h25 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h24)
  have h26 : ¬ p false 1 5 := fun t => c840 h t _x9 h25 h23 h10 h4
  have h27 : p false 0 2 := Classical.byContradiction (fun t => c1063 h t _x3 _x4 _x6 h26 h5 _x19 _x21)
  have h28 : p false 0 1 := Classical.byContradiction (fun t => c1068 h t _x3 _x4 _x6 h26 h5 _x19 _x21)
  exact c184 h h27 h28 h22 h23 h25 h21
theorem c17721 (_x20 : ¬ p false 4 6) (_x4 : p false 0 4) (_x42 : p true 5 6) (_x6 : ¬ p false 0 6) (_x24 : p true 0 3) (_x14 : p false 2 5) (_x17 : ¬ p false 3 5) (_x5 : ¬ p false 0 5) (_x23 : p true 0 2) (_x8 : p false 1 3) (_x15 : p false 2 6) (_x19 : ¬ p false 4 5) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c17144 h _x4 _x8 t)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h5 : ¬ p true 2 3 := fun t => c627 h h1 _x23 t h2 h3 h4
  have h6 : ¬ p true 2 4 := fun t => c645 h _x24 _x23 t h4 _x42 h2
  have h7 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h5)
  have h8 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h6)
  have h9 : ¬ p false 3 6 := fun t => c162 h _x4 h0 _x8 t _x15 h8
  have h10 : p true 3 6 := Classical.byContradiction (fun t => c18 h h9 t)
  have h11 : ¬ p true 3 4 := fun t => c2332 h t h2 _x42 h4 h3 h10
  have h12 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h11)
  have h13 : ¬ p false 1 6 := fun t => c178 h _x4 h0 t _x15 h7 h12
  have h14 : ¬ p false 1 5 := fun t => c58 h _x4 h0 t _x14 h7 h12
  exact c1874 h _x5 h14 _x17 _x19 _x6 h13 h9 _x20
theorem c17722 (_x4 : p false 0 4) (_x42 : p true 5 6) (_x6 : ¬ p false 0 6) (_x24 : p true 0 3) (_x23 : p true 0 2) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h2 : ¬ p true 2 5 := fun t => c17716 h t _x23 _x36 _x19 _x31
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h2)
  have h4 : ¬ p false 3 5 := fun t => c17632 h t _x23 _x36 _x19 _x31
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17 h h4 t)
  have h6 : ¬ p false 0 5 := fun t => c17536 h t _x23 _x36 _x19 _x31
  have h7 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h7)
  have h9 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h10 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h11 : p false 0 1 := Classical.byContradiction (fun t => c17144 h _x4 h8 t)
  have h12 : p false 4 6 := Classical.byContradiction (fun t => c17721 h t _x4 _x42 _x6 _x24 h3 h4 h6 _x23 h8 h9 _x19)
  have h13 : ¬ p false 2 3 := fun t => c17592 h _x4 t h12 h8 h9
  have h14 : p true 2 3 := Classical.byContradiction (fun t => c12 h h13 t)
  have h15 : ¬ p true 4 6 := fun t => c627 h h1 _x23 h14 h5 h10 t
  have h16 : ¬ p true 3 4 := fun t => c623 h h1 _x23 h14 t h10 _x42
  have h17 : ¬ p true 2 4 := fun t => c671 h h1 _x24 h14 t h10 _x42
  have h18 : ¬ p true 1 2 := fun t => c355 h h1 _x24 h14 t _x31 _x42
  have h19 : ¬ p true 1 6 := fun t => c327 h h1 _x23 h14 h5 _x31 t
  have h20 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h16)
  have h21 : ¬ p false 3 6 := fun t => c150 h _x4 h11 h0 h9 t h20
  have h22 : p true 3 6 := Classical.byContradiction (fun t => c18 h h21 t)
  have h23 : ¬ p true 0 4 := fun t => c633 h t _x23 h14 h22 _x42 h10
  have h24 : ¬ p true 0 1 := fun t => c297 h _x23 t _x31 _x42 h22 h14
  exact c1305 h h24 h18 h7 h19 h23 h17 h16 h15
theorem c17723 (_x21 : ¬ p false 5 6) (_x6 : ¬ p false 0 6) (_x3 : ¬ p false 0 3) (_x23 : p true 0 2) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h2 : ¬ p true 2 5 := fun t => c17716 h t _x23 _x36 _x19 _x31
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h2)
  have h4 : ¬ p false 3 5 := fun t => c17632 h t _x23 _x36 _x19 _x31
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17 h h4 t)
  have h6 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h6)
  have h8 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h9 : ¬ p false 0 4 := fun t => c17722 h t h8 _x6 h1 _x23 _x36 _x19 _x31
  have h10 : p true 0 4 := Classical.byContradiction (fun t => c4 h h9 t)
  have h11 : ¬ p false 1 4 := fun t => c17720 h h9 t _x21 _x6 _x3 _x23 _x36 _x19 _x31
  have h12 : p true 1 4 := Classical.byContradiction (fun t => c9 h h11 t)
  have h13 : ¬ p true 2 4 := fun t => c93 h h1 _x23 t h12 _x31 h5
  have h14 : ¬ p true 4 6 := fun t => c571 h h0 h1 h5 _x31 h12 t
  have h15 : ¬ p true 3 6 := fun t => c591 h h0 h10 h12 _x31 h5 t
  have h16 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h13)
  have h17 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h14)
  have h18 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h15)
  have h19 : ¬ p false 1 5 := fun t => c822 h t h7 h18 h17 h16 h3
  have h20 : p false 0 2 := Classical.byContradiction (fun t => c1063 h t _x3 h9 _x6 h19 h4 _x19 _x21)
  have h21 : p false 0 1 := Classical.byContradiction (fun t => c1068 h t _x3 h9 _x6 h19 h4 _x19 _x21)
  exact c164 h h20 h21 h7 h18 h17 h16
theorem c17724 (_x30 : p true 1 4) (_x21 : p false 5 6) (_x27 : p true 0 6) (_x24 : p true 0 3) (_x35 : ¬ p true 2 5) (_x38 : p true 3 5) (_x26 : p true 0 5) (_x23 : p true 0 2) (_x8 : p false 1 3) (_x40 : p true 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h2 : ¬ p true 2 4 := fun t => c93 h _x24 _x23 t _x30 _x31 _x38
  have h3 : ¬ p true 1 2 := fun t => c77 h _x24 _x23 t _x30 _x40 _x38
  have h4 : ¬ p true 4 6 := fun t => c571 h _x27 _x24 _x38 _x31 _x30 t
  have h5 : ¬ p true 1 6 := fun t => c575 h _x27 _x24 _x38 _x40 _x30 t
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h4)
  have h7 : ¬ p false 3 4 := fun t => c776 h _x8 h0 h1 _x21 h6 t
  have h8 : p true 3 4 := Classical.byContradiction (fun t => c16 h h7 t)
  have h9 : ¬ p true 2 3 := fun t => c87 h _x26 _x23 t h8 _x30 _x31
  have h10 : ¬ p true 5 6 := fun t => c563 h _x27 _x24 h8 _x30 _x31 t
  have h11 : ¬ p true 3 6 := fun t => c613 h _x27 _x26 _x31 _x30 h8 t
  exact c1587 h h3 h9 h2 _x35 h5 h11 h4 h10
theorem c17725 (_x20 : p false 4 6) (_x30 : ¬ p true 1 4) (_x21 : p false 5 6) (_x27 : p true 0 6) (_x24 : p true 0 3) (_x14 : p false 2 5) (_x17 : ¬ p false 3 5) (_x5 : ¬ p false 0 5) (_x23 : p true 0 2) (_x29 : ¬ p true 1 3) (_x36 : ¬ p true 2 6) (_x40 : p true 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : ¬ p false 3 4 := fun t => c776 h h3 h0 _x14 _x21 _x20 t
  have h5 : ¬ p false 2 3 := fun t => c796 h h1 h3 t _x14 _x21 _x20
  have h6 : p true 3 4 := Classical.byContradiction (fun t => c16 h h4 t)
  have h7 : p true 2 3 := Classical.byContradiction (fun t => c12 h h5 t)
  have h8 : ¬ p true 1 2 := fun t => c81 h _x24 _x23 t _x31 _x40 h6
  have h9 : ¬ p true 0 1 := fun t => c69 h _x23 t _x31 _x40 h6 h7
  have h10 : ¬ p true 4 6 := fun t => c627 h _x27 _x23 h7 h2 _x40 t
  have h11 : ¬ p true 5 6 := fun t => c623 h _x27 _x23 h7 h6 _x40 t
  have h12 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h9)
  have h13 : p true 3 6 := Classical.byContradiction (fun t => c1407 h h9 h8 _x29 _x30 _x36 t h10 h11)
  have h14 : ¬ p false 0 2 := fun t => c404 h t h12 h1 _x20 _x21 _x14
  have h15 : ¬ p false 0 4 := fun t => c388 h t h12 h0 _x14 _x21 _x20
  have h16 : ¬ p true 2 4 := fun t => c639 h _x27 _x23 t _x40 h2 h13
  have h17 : ¬ p false 2 4 := fun t => c14703 h _x14 h14 h15 h4 h5 _x5 h12 _x17 _x21 t h1 h3
  exact c13 h h17 h16
theorem c17726 (_x34 : ¬ p true 2 4) (_x6 : ¬ p false 0 6) (_x3 : ¬ p false 0 3) (_x23 : p true 0 2) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 3 5 := fun t => c17632 h t _x23 _x36 _x19 _x31
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h h1 t)
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h4 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h5 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h6 : ¬ p false 0 5 := fun t => c17536 h t _x23 _x36 _x19 _x31
  have h7 : ¬ p true 2 5 := fun t => c17716 h t _x23 _x36 _x19 _x31
  have h8 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h7)
  have h9 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h10 : p false 5 6 := Classical.byContradiction (fun t => c17723 h t _x6 _x3 _x23 _x36 _x19 _x31)
  have h11 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h5)
  have h12 : p true 0 5 := Classical.byContradiction (fun t => c5 h h6 t)
  have h13 : ¬ p true 1 4 := fun t => c17724 h t h10 h3 h9 h7 h2 h12 _x23 h11 h4 _x31
  have h14 : ¬ p false 4 6 := fun t => c17725 h t h13 h10 h3 h9 h8 h1 h6 _x23 h5 _x36 h4 _x31
  have h15 : p true 4 6 := Classical.byContradiction (fun t => c20 h h14 t)
  have h16 : ¬ p true 2 3 := fun t => c627 h h3 _x23 t h2 h4 h15
  have h17 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h16)
  have h18 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h13)
  have h19 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h20 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h21 : ¬ p false 3 6 := fun t => c824 h h18 h11 t h10 h8 h20
  have h22 : p true 3 6 := Classical.byContradiction (fun t => c18 h h21 t)
  have h23 : ¬ p true 0 1 := fun t => c533 h h9 t _x31 h4 h15 h22
  have h24 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h23)
  have h25 : p true 1 6 := Classical.byContradiction (fun t => c1202 h h23 h5 h13 t h16 _x34 h7 _x36)
  have h26 : ¬ p true 0 4 := fun t => c573 h t h9 h2 _x31 h25 h15
  have h27 : ¬ p true 3 4 := fun t => c569 h h12 h9 t h15 h25 _x31
  have h28 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h26)
  have h29 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h27)
  have h30 : p false 0 2 := Classical.byContradiction (fun t => c17675 h h17 t h29 h24 _x6 _x3 h10 h18 h1 h6 h11 h19 _x19)
  exact c13069 h h19 h0 h28 h24 h11 h8 h29 h30
theorem c17727 (_x6 : ¬ p false 0 6) (_x3 : ¬ p false 0 3) (_x23 : p true 0 2) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h1 : ¬ p true 2 5 := fun t => c17716 h t _x23 _x36 _x19 _x31
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h1)
  have h3 : ¬ p false 3 5 := fun t => c17632 h t _x23 _x36 _x19 _x31
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h h3 t)
  have h5 : ¬ p false 0 5 := fun t => c17536 h t _x23 _x36 _x19 _x31
  have h6 : p true 0 5 := Classical.byContradiction (fun t => c5 h h5 t)
  have h7 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h7)
  have h9 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h10 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h11 : p false 5 6 := Classical.byContradiction (fun t => c17723 h t _x6 _x3 _x23 _x36 _x19 _x31)
  have h12 : ¬ p true 1 4 := fun t => c17724 h t h11 h10 h0 h1 h4 h6 _x23 h8 h9 _x31
  have h13 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h12)
  have h14 : ¬ p false 4 6 := fun t => c17725 h t h12 h11 h10 h0 h2 h3 h5 _x23 h7 _x36 h9 _x31
  have h15 : p true 4 6 := Classical.byContradiction (fun t => c20 h h14 t)
  have h16 : ¬ p true 2 3 := fun t => c627 h h10 _x23 t h4 h9 h15
  have h17 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h16)
  have h18 : p true 2 4 := Classical.byContradiction (fun t => c17726 h t _x6 _x3 _x23 _x36 _x19 _x31)
  have h19 : ¬ p true 1 6 := fun t => c449 h h6 _x23 h18 h15 t _x31
  have h20 : ¬ p true 3 6 := fun t => c639 h h10 _x23 h18 h9 h4 t
  have h21 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h19)
  have h22 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h20)
  have h23 : ¬ p false 3 4 := fun t => c834 h h21 h13 t h17 h2 h11
  have h24 : ¬ p false 2 4 := fun t => c824 h h13 h8 h22 h11 h2 t
  have h25 : p false 0 2 := Classical.byContradiction (fun t => c1012 h t _x3 h5 _x6 h24 h23 _x19 h14)
  have h26 : p false 0 1 := Classical.byContradiction (fun t => c1017 h t _x3 h5 _x6 h24 h23 _x19 h14)
  exact c284 h h25 h26 h8 h22 h11 h2
theorem c17728 (_x39 : ¬ p true 3 6) (_x34 : p true 2 4) (_x9 : p false 1 4) (_x21 : p false 5 6) (_x6 : p false 0 6) (_x24 : p true 0 3) (_x14 : p false 2 5) (_x38 : p true 3 5) (_x23 : p true 0 2) (_x29 : ¬ p true 1 3) (_x36 : ¬ p true 2 6) (_x40 : p true 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 0 4 := fun t => c466 h _x6 t _x9 h0 _x14 _x21
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c4 h h1 t)
  have h3 : ¬ p true 1 2 := fun t => c127 h h2 _x24 _x38 _x31 t _x34
  have h4 : ¬ p true 1 4 := fun t => c93 h _x24 _x23 _x34 t _x31 _x38
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h6 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h7 : ¬ p false 3 4 := fun t => c774 h _x9 h0 _x14 _x21 h6 t
  have h8 : p true 3 4 := Classical.byContradiction (fun t => c16 h h7 t)
  have h9 : ¬ p true 0 1 := fun t => c65 h _x23 t _x31 _x38 h8 _x34
  have h10 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h9)
  have h11 : p true 4 6 := Classical.byContradiction (fun t => c17485 h t h4 h3 h9 h8 _x38 _x39 _x34 _x23 _x29 _x36)
  have h12 : ¬ p false 2 3 := fun t => c274 h _x6 h10 h5 t _x14 _x21
  have h13 : ¬ p true 5 6 := fun t => c645 h _x24 _x23 _x34 h11 t _x38
  have h14 : p true 2 3 := Classical.byContradiction (fun t => c12 h h12 t)
  have h15 : p true 0 6 := Classical.byContradiction (fun t => c1410 h h9 h3 _x29 h4 t _x36 _x39 h13)
  exact c627 h h15 _x23 h14 _x38 _x40 h11
theorem c17729 (_x34 : p true 2 4) (_x9 : p false 1 4) (_x21 : p false 5 6) (_x6 : p false 0 6) (_x24 : p true 0 3) (_x14 : p false 2 5) (_x38 : p true 3 5) (_x26 : p true 0 5) (_x23 : p true 0 2) (_x29 : ¬ p true 1 3) (_x36 : ¬ p true 2 6) (_x40 : p true 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 0 4 := fun t => c466 h _x6 t _x9 h0 _x14 _x21
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c4 h h1 t)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : ¬ p true 1 4 := fun t => c93 h _x24 _x23 _x34 t _x31 _x38
  have h5 : ¬ p true 1 2 := fun t => c127 h h2 _x24 _x38 _x31 t _x34
  have h6 : p true 3 6 := Classical.byContradiction (fun t => c17728 h t _x34 _x9 _x21 _x6 _x24 _x14 _x38 _x23 _x29 _x36 _x40 _x31)
  have h7 : ¬ p true 5 6 := fun t => c641 h _x24 _x23 _x34 _x40 t h6
  have h8 : ¬ p true 0 6 := fun t => c639 h t _x23 _x34 _x40 _x38 h6
  have h9 : ¬ p true 4 6 := fun t => c643 h _x26 _x23 _x34 t h6 _x38
  have h10 : p true 0 1 := Classical.byContradiction (fun t => c1409 h t h5 _x29 h4 h8 _x36 h9 h7)
  have h11 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h9)
  have h12 : ¬ p true 3 4 := fun t => c65 h _x23 h10 _x31 _x38 t _x34
  have h13 : ¬ p false 3 4 := fun t => c776 h h3 h0 _x14 _x21 h11 t
  exact c16 h h13 h12
theorem c17730 (_x9 : p false 1 4) (_x21 : p false 5 6) (_x6 : p false 0 6) (_x24 : p true 0 3) (_x14 : p false 2 5) (_x17 : ¬ p false 3 5) (_x5 : ¬ p false 0 5) (_x23 : p true 0 2) (_x29 : ¬ p true 1 3) (_x36 : ¬ p true 2 6) (_x40 : p true 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : ¬ p false 0 4 := fun t => c466 h _x6 t _x9 h0 _x14 _x21
  have h5 : p true 0 4 := Classical.byContradiction (fun t => c4 h h4 t)
  have h6 : ¬ p true 2 4 := fun t => c17729 h t _x9 _x21 _x6 _x24 _x14 h1 h2 _x23 _x29 _x36 _x40 _x31
  have h7 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h6)
  have h8 : ¬ p false 3 6 := fun t => c824 h _x9 h3 t _x21 _x14 h7
  have h9 : ¬ p false 0 1 := fun t => c394 h _x6 t _x9 h7 _x14 _x21
  have h10 : p true 3 6 := Classical.byContradiction (fun t => c18 h h8 t)
  have h11 : p true 0 1 := Classical.byContradiction (fun t => c1 h h9 t)
  have h12 : ¬ p true 1 6 := fun t => c581 h h5 _x24 h10 t _x31 _x40
  have h13 : ¬ p true 4 6 := fun t => c533 h _x24 h11 _x31 _x40 t h10
  have h14 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h12)
  have h15 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h13)
  have h16 : ¬ p false 3 4 := fun t => c802 h h14 h3 t h7 _x14 _x21
  have h17 : ¬ p false 2 3 := fun t => c796 h _x9 h3 t _x14 _x21 h15
  exact c13323 h h17 _x5 h4 h16 _x21 _x9 h9 _x14 h7 _x17
theorem c17731 (_x39 : p true 3 6) (_x27 : ¬ p true 0 6) (_x28 : ¬ p true 1 2) (_x34 : ¬ p true 2 4) (_x30 : p true 1 4) (_x21 : p false 5 6) (_x6 : p false 0 6) (_x24 : p true 0 3) (_x35 : ¬ p true 2 5) (_x26 : p true 0 5) (_x23 : p true 0 2) (_x8 : p false 1 3) (_x40 : p true 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h2 : ¬ p true 4 6 := fun t => c583 h _x26 _x24 _x39 t _x30 _x31
  have h3 : ¬ p true 1 6 := fun t => c579 h _x26 _x24 _x39 t _x30 _x40
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h2)
  have h5 : ¬ p false 3 4 := fun t => c776 h _x8 h0 h1 _x21 h4 t
  have h6 : p true 3 4 := Classical.byContradiction (fun t => c16 h h5 t)
  have h7 : ¬ p true 2 3 := fun t => c87 h _x26 _x23 t h6 _x30 _x31
  have h8 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h7)
  have h9 : p true 5 6 := Classical.byContradiction (fun t => c1589 h _x28 h7 _x34 _x35 _x27 h3 h2 t)
  have h10 : ¬ p false 0 1 := fun t => c274 h _x6 t _x8 h8 h1 _x21
  have h11 : ¬ p true 0 4 := fun t => c585 h t _x24 _x39 h9 _x31 _x30
  exact c16879 h h11 h10
theorem c17732 (_x41 : ¬ p true 4 6) (_x33 : ¬ p true 2 3) (_x25 : p true 0 4) (_x39 : ¬ p true 3 6) (_x27 : ¬ p true 0 6) (_x28 : ¬ p true 1 2) (_x34 : ¬ p true 2 4) (_x30 : p true 1 4) (_x24 : p true 0 3) (_x35 : ¬ p true 2 5) (_x38 : p true 3 5) : False := by
  have h0 : p true 5 6 := Classical.byContradiction (fun t => c1588 h _x28 _x33 _x34 _x35 _x27 _x39 _x41 t)
  have h1 : p true 1 6 := Classical.byContradiction (fun t => c1591 h _x28 _x33 _x34 _x35 _x27 t _x39 _x41)
  exact c577 h _x25 _x24 _x38 h0 h1 _x30
theorem c17733 (_x21 : p false 5 6) (_x6 : p false 0 6) (_x24 : p true 0 3) (_x35 : ¬ p true 2 5) (_x17 : ¬ p false 3 5) (_x5 : ¬ p false 0 5) (_x23 : p true 0 2) (_x29 : ¬ p true 1 3) (_x36 : ¬ p true 2 6) (_x40 : p true 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h5 : ¬ p false 1 4 := fun t => c17730 h t _x21 _x6 _x24 h1 _x17 _x5 _x23 _x29 _x36 _x40 _x31
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c9 h h5 t)
  have h7 : ¬ p true 2 4 := fun t => c93 h _x24 _x23 t h6 _x31 h2
  have h8 : ¬ p true 1 2 := fun t => c77 h _x24 _x23 t h6 _x40 h2
  have h9 : ¬ p true 0 6 := fun t => c17724 h h6 _x21 t _x24 _x35 h2 h3 _x23 h4 _x40 _x31
  have h10 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h7)
  have h11 : ¬ p true 3 6 := fun t => c17731 h t h9 h8 h7 h6 _x21 _x6 _x24 _x35 h3 _x23 h4 _x40 _x31
  have h12 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h11)
  have h13 : ¬ p false 0 4 := fun t => c254 h _x6 t h10 h0 h4 h12
  have h14 : p true 0 4 := Classical.byContradiction (fun t => c4 h h13 t)
  have h15 : ¬ p true 2 3 := fun t => c89 h h14 _x23 t h2 _x31 h6
  have h16 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h15)
  have h17 : ¬ p false 0 1 := fun t => c274 h _x6 t h4 h16 h1 _x21
  have h18 : p true 0 1 := Classical.byContradiction (fun t => c1 h h17 t)
  have h19 : p true 4 6 := Classical.byContradiction (fun t => c17732 h t h15 h14 h11 h9 h8 h7 h6 _x24 _x35 h2)
  have h20 : ¬ p true 5 6 := fun t => c525 h _x24 h18 h6 h19 t h2
  have h21 : ¬ p true 1 6 := fun t => c573 h h14 _x24 h2 _x31 t h19
  exact c1590 h h8 h15 h7 _x35 h9 h21 h11 h20
theorem c17734 (_x1 : p false 0 1) (_x12 : p false 2 3) (_x18 : p false 3 6) (_x13 : p false 2 4) (_x9 : ¬ p false 1 4) (_x21 : ¬ p false 5 6) (_x6 : p false 0 6) (_x14 : p false 2 5) (_x17 : ¬ p false 3 5) (_x5 : ¬ p false 0 5) (_x8 : p false 1 3) (_x15 : p false 2 6) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 0 4 := fun t => c254 h _x6 t _x13 h0 _x8 _x18
  have h2 : ¬ p false 3 4 := fun t => c158 h _x6 _x1 _x8 t _x13 _x15
  have h3 : ¬ p false 4 6 := fun t => c154 h _x6 _x1 _x8 _x12 _x13 t
  have h4 : ¬ p false 1 5 := fun t => c286 h _x6 _x1 t _x14 _x12 _x18
  exact c1774 h h1 _x9 h2 h3 _x5 h4 _x17 _x21
theorem c17735 (_x39 : ¬ p true 3 6) (_x9 : ¬ p false 1 4) (_x3 : ¬ p false 0 3) (_x23 : p true 0 2) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h2 : ¬ p false 3 5 := fun t => c17632 h t _x23 _x36 _x19 _x31
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h h2 t)
  have h4 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h5 : ¬ p true 2 4 := fun t => c93 h h1 _x23 t h4 _x31 h3
  have h6 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h5)
  have h7 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h8 : ¬ p true 1 2 := fun t => c77 h h1 _x23 t h4 h7 h3
  have h9 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h10 : ¬ p false 0 5 := fun t => c17536 h t _x23 _x36 _x19 _x31
  have h11 : ¬ p true 2 5 := fun t => c17716 h t _x23 _x36 _x19 _x31
  have h12 : p false 0 6 := Classical.byContradiction (fun t => c17727 h t _x3 _x23 _x36 _x19 _x31)
  have h13 : ¬ p false 5 6 := fun t => c17733 h t h12 h1 h11 h2 h10 _x23 h9 _x36 h7 _x31
  have h14 : p true 5 6 := Classical.byContradiction (fun t => c21 h h13 t)
  have h15 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h11)
  have h16 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h9)
  have h17 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h18 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h19 : ¬ p false 0 4 := fun t => c254 h h12 t h6 h0 h16 h18
  have h20 : p true 0 4 := Classical.byContradiction (fun t => c4 h h19 t)
  have h21 : ¬ p true 2 3 := fun t => c89 h h20 _x23 t h3 _x31 h4
  have h22 : ¬ p true 1 6 := fun t => c577 h h20 h1 h3 h14 t h4
  have h23 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h21)
  have h24 : ¬ p false 0 1 := fun t => c17734 h t h23 h18 h6 _x9 h13 h12 h15 h2 h10 h16 h17
  have h25 : p true 0 1 := Classical.byContradiction (fun t => c1 h h24 t)
  have h26 : ¬ p true 4 6 := fun t => c525 h h1 h25 h4 t h14 h3
  have h27 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h26)
  have h28 : p true 0 6 := Classical.byContradiction (fun t => c1591 h h8 h21 h5 h11 t h22 _x39 h26)
  have h29 : ¬ p false 1 5 := fun t => c822 h t h16 h18 h27 h6 h15
  have h30 : ¬ p true 3 4 := fun t => c563 h h28 h1 t h4 _x31 h14
  have h31 : ¬ p false 3 4 := fun t => c17657 h _x3 h29 h27 h24 h13 t h2 h16 _x19
  exact c16 h h31 h30
theorem c17736 (_x9 : ¬ p false 1 4) (_x3 : ¬ p false 0 3) (_x23 : p true 0 2) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h2 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h3 : ¬ p false 0 5 := fun t => c17536 h t _x23 _x36 _x19 _x31
  have h4 : ¬ p false 3 5 := fun t => c17632 h t _x23 _x36 _x19 _x31
  have h5 : ¬ p true 2 5 := fun t => c17716 h t _x23 _x36 _x19 _x31
  have h6 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c17727 h t _x3 _x23 _x36 _x19 _x31)
  have h8 : ¬ p false 5 6 := fun t => c17733 h t h7 h6 h5 h4 h3 _x23 h2 _x36 h1 _x31
  have h9 : p true 5 6 := Classical.byContradiction (fun t => c21 h h8 t)
  have h10 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h5)
  have h11 : p true 3 5 := Classical.byContradiction (fun t => c17 h h4 t)
  have h12 : p true 0 5 := Classical.byContradiction (fun t => c5 h h3 t)
  have h13 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h2)
  have h14 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h15 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h16 : ¬ p true 2 4 := fun t => c93 h h6 _x23 t h15 _x31 h11
  have h17 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h16)
  have h18 : p true 3 6 := Classical.byContradiction (fun t => c17735 h t _x9 _x3 _x23 _x36 _x19 _x31)
  have h19 : ¬ p true 4 6 := fun t => c583 h h12 h6 h18 t h15 _x31
  have h20 : ¬ p true 0 4 := fun t => c585 h t h6 h18 h9 _x31 h15
  have h21 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h19)
  have h22 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h20)
  have h23 : p false 0 1 := Classical.byContradiction (fun t => c16879 h h20 t)
  have h24 : ¬ p false 3 4 := fun t => c258 h h7 h22 t h13 h0 h14
  have h25 : ¬ p false 3 6 := fun t => c254 h h7 h22 h17 h0 h13 t
  have h26 : ¬ p false 2 3 := fun t => c17592 h h22 t h21 h13 h14
  have h27 : ¬ p false 1 5 := fun t => c408 h h22 h23 t h10 h14 h21
  exact c1669 h _x3 h26 h24 h25 h3 h27 _x19 h8
theorem c17737 (_x4 : p false 0 4) (_x13 : p false 2 4) (_x9 : p false 1 4) (_x21 : ¬ p false 5 6) (_x6 : p false 0 6) (_x3 : ¬ p false 0 3) (_x14 : p false 2 5) (_x5 : ¬ p false 0 5) (_x8 : p false 1 3) (_x15 : p false 2 6) (_x19 : ¬ p false 4 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 3 4 := fun t => c258 h _x6 _x4 t _x8 h0 _x15
  have h2 : ¬ p false 2 3 := fun t => c252 h _x6 _x4 _x9 _x8 t _x15
  have h3 : ¬ p false 3 6 := fun t => c254 h _x6 _x4 _x13 h0 _x8 t
  have h4 : ¬ p false 1 5 := fun t => c470 h _x6 _x4 _x9 t _x14 _x15
  exact c1669 h _x3 h2 h1 h3 _x5 h4 _x19 _x21
theorem c17738 (_x39 : p true 3 6) (_x34 : ¬ p true 2 4) (_x3 : ¬ p false 0 3) (_x23 : p true 0 2) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h1 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h1)
  have h3 : ¬ p false 0 5 := fun t => c17536 h t _x23 _x36 _x19 _x31
  have h4 : ¬ p true 2 5 := fun t => c17716 h t _x23 _x36 _x19 _x31
  have h5 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h4)
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c17727 h t _x3 _x23 _x36 _x19 _x31)
  have h7 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h8 : ¬ p false 3 5 := fun t => c17632 h t _x23 _x36 _x19 _x31
  have h9 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h10 : ¬ p false 5 6 := fun t => c17733 h t h6 h9 h4 h8 h3 _x23 h1 _x36 h7 _x31
  have h11 : p false 1 4 := Classical.byContradiction (fun t => c17736 h t _x3 _x23 _x36 _x19 _x31)
  have h12 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h13 : ¬ p false 0 4 := fun t => c17737 h t h12 h11 h10 h6 _x3 h5 h3 h2 h0 _x19
  have h14 : p true 0 4 := Classical.byContradiction (fun t => c4 h h13 t)
  have h15 : p true 5 6 := Classical.byContradiction (fun t => c21 h h10 t)
  have h16 : p true 3 5 := Classical.byContradiction (fun t => c17 h h8 t)
  have h17 : p true 0 5 := Classical.byContradiction (fun t => c5 h h3 t)
  have h18 : ¬ p true 1 6 := fun t => c581 h h14 h9 _x39 t _x31 h7
  have h19 : ¬ p true 1 4 := fun t => c585 h h14 h9 _x39 h15 _x31 t
  have h20 : ¬ p true 2 3 := fun t => c633 h h14 _x23 t _x39 h15 h7
  have h21 : ¬ p true 4 6 := fun t => c17542 h _x39 h4 h15 t h14 h9 h17 _x23 h1 _x36 h7 _x31
  have h22 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h20)
  have h23 : p true 0 1 := Classical.byContradiction (fun t => c1202 h t h1 h19 h18 h20 _x34 h4 _x36)
  have h24 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h21)
  have h25 : ¬ p false 0 2 := fun t => c202 h h6 t h22 h2 h11 h24
  have h26 : ¬ p false 0 1 := fun t => c154 h h6 t h2 h22 h12 h24
  have h27 : ¬ p false 1 5 := fun t => c17517 h _x39 t h5 h15 h23 h9 h16 h14 _x23 h7 _x31
  exact c1083 h h26 h25 _x3 h13 h27 h8 _x19 h10
theorem c17739 (_x12 : p false 2 3) (_x2 : ¬ p false 0 2) (_x18 : p false 3 6) (_x4 : ¬ p false 0 4) (_x13 : p false 2 4) (_x9 : p false 1 4) (_x21 : ¬ p false 5 6) (_x6 : p false 0 6) (_x3 : ¬ p false 0 3) (_x14 : p false 2 5) (_x17 : ¬ p false 3 5) (_x15 : p false 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h2 : ¬ p false 0 1 := fun t => c166 h _x6 t _x9 _x13 _x12 _x18
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h h2 t)
  have h4 : ¬ p false 3 4 := fun t => c17709 h _x18 _x14 h2 _x4 _x6 t _x3 _x21 _x9 _x17 _x15 _x19
  have h5 : p false 1 5 := Classical.byContradiction (fun t => c1083 h h2 _x2 _x3 _x4 t _x17 _x19 _x21)
  have h6 : p true 3 4 := Classical.byContradiction (fun t => c16 h h4 t)
  have h7 : ¬ p false 4 6 := fun t => c848 h h5 _x9 t _x18 _x12 _x14
  have h8 : ¬ p true 4 6 := fun t => c537 h h1 h3 _x31 h0 t h6
  exact c20 h h7 h8
theorem c17740 (_x34 : ¬ p true 2 4) (_x3 : ¬ p false 0 3) (_x23 : p true 0 2) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 4 := Classical.byContradiction (fun t => c17736 h t _x3 _x23 _x36 _x19 _x31)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h2 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h3 : ¬ p false 0 5 := fun t => c17536 h t _x23 _x36 _x19 _x31
  have h4 : ¬ p false 3 5 := fun t => c17632 h t _x23 _x36 _x19 _x31
  have h5 : ¬ p true 2 5 := fun t => c17716 h t _x23 _x36 _x19 _x31
  have h6 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c17727 h t _x3 _x23 _x36 _x19 _x31)
  have h8 : ¬ p false 5 6 := fun t => c17733 h t h7 h6 h5 h4 h3 _x23 h2 _x36 h1 _x31
  have h9 : p true 5 6 := Classical.byContradiction (fun t => c21 h h8 t)
  have h10 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h5)
  have h11 : p true 3 5 := Classical.byContradiction (fun t => c17 h h4 t)
  have h12 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h2)
  have h13 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h14 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h15 : ¬ p false 0 4 := fun t => c17737 h t h14 h0 h8 h7 _x3 h10 h3 h12 h13 _x19
  have h16 : p true 0 4 := Classical.byContradiction (fun t => c4 h h15 t)
  have h17 : ¬ p true 3 6 := fun t => c17738 h t _x34 _x3 _x23 _x36 _x19 _x31
  have h18 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h17)
  have h19 : ¬ p false 0 2 := fun t => c210 h h7 t h14 h0 h12 h18
  have h20 : ¬ p false 2 3 := fun t => c17739 h t h19 h18 h15 h14 h0 h8 h7 _x3 h10 h4 h13 _x19 _x31
  have h21 : p true 2 3 := Classical.byContradiction (fun t => c12 h h20 t)
  have h22 : ¬ p true 4 6 := fun t => c629 h h16 _x23 h21 h11 h9 t
  have h23 : ¬ p true 1 4 := fun t => c89 h h16 _x23 h21 h11 _x31 t
  have h24 : ¬ p true 1 2 := fun t => c117 h h16 h6 h21 t _x31 h1
  have h25 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h22)
  have h26 : ¬ p false 1 5 := fun t => c822 h t h12 h18 h25 h14 h10
  have h27 : p false 0 1 := Classical.byContradiction (fun t => c1083 h t h19 _x3 h15 h26 h4 _x19 h8)
  have h28 : ¬ p false 3 4 := fun t => c158 h h7 h27 h12 t h14 h13
  have h29 : p true 3 4 := Classical.byContradiction (fun t => c16 h h28 t)
  have h30 : ¬ p true 0 1 := fun t => c69 h _x23 t _x31 h1 h29 h21
  have h31 : ¬ p true 0 6 := fun t => c623 h t _x23 h21 h29 h1 h9
  exact c1411 h h30 h24 h2 h23 h31 _x36 h17 h22
theorem c17741 (_x33 : p true 2 3) (_x28 : ¬ p true 1 2) (_x39 : ¬ p true 3 6) (_x41 : ¬ p true 4 6) (_x30 : ¬ p true 1 4) (_x34 : p true 2 4) (_x24 : p true 0 3) (_x29 : ¬ p true 1 3) (_x36 : ¬ p true 2 6) (_x40 : p true 4 5) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p true 0 1 := fun t => c67 h _x24 t _x31 _x40 _x34 _x33
  exact c17665 h _x39 h0 _x33 _x28 _x34 _x41 _x24 _x30 _x29 _x36 _x40
theorem c17742 (_x4 : ¬ p false 0 4) (_x3 : ¬ p false 0 3) (_x23 : p true 0 2) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h1 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h2 : ¬ p false 0 5 := fun t => c17536 h t _x23 _x36 _x19 _x31
  have h3 : ¬ p false 3 5 := fun t => c17632 h t _x23 _x36 _x19 _x31
  have h4 : ¬ p true 2 5 := fun t => c17716 h t _x23 _x36 _x19 _x31
  have h5 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c17727 h t _x3 _x23 _x36 _x19 _x31)
  have h7 : ¬ p false 5 6 := fun t => c17733 h t h6 h5 h4 h3 h2 _x23 h1 _x36 h0 _x31
  have h8 : p true 5 6 := Classical.byContradiction (fun t => c21 h h7 t)
  have h9 : p true 2 4 := Classical.byContradiction (fun t => c17740 h t _x3 _x23 _x36 _x19 _x31)
  have h10 : ¬ p true 3 6 := fun t => c641 h h5 _x23 h9 h0 h8 t
  have h11 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h10)
  have h12 : p true 3 5 := Classical.byContradiction (fun t => c17 h h3 t)
  have h13 : ¬ p true 4 6 := fun t => c645 h h5 _x23 h9 t h8 h12
  have h14 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h13)
  have h15 : ¬ p true 1 4 := fun t => c93 h h5 _x23 h9 t _x31 h12
  have h16 : p false 1 4 := Classical.byContradiction (fun t => c17736 h t _x3 _x23 _x36 _x19 _x31)
  have h17 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h4)
  have h18 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h1)
  have h19 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h20 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h21 : ¬ p true 1 2 := fun t => c127 h h20 h5 h12 _x31 t h9
  have h22 : ¬ p true 2 3 := fun t => c17741 h t h21 h10 h13 h15 h9 h5 h1 _x36 h0 _x31
  have h23 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h22)
  have h24 : ¬ p false 0 2 := fun t => c202 h h6 t h23 h18 h16 h14
  have h25 : ¬ p false 1 5 := fun t => c848 h t h16 h14 h11 h23 h17
  have h26 : p false 0 1 := Classical.byContradiction (fun t => c1083 h t h24 _x3 _x4 h25 h3 _x19 h7)
  have h27 : ¬ p false 3 4 := fun t => c170 h h6 h26 h16 t h23 h19
  have h28 : p true 3 4 := Classical.byContradiction (fun t => c16 h h27 t)
  have h29 : ¬ p true 0 1 := fun t => c65 h _x23 t _x31 h12 h28 h9
  exact c17485 h h13 h15 h21 h29 h28 h12 h10 h9 _x23 h1 _x36
theorem c17743 (_x3 : ¬ p false 0 3) (_x23 : p true 0 2) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 2 5 := fun t => c17716 h t _x23 _x36 _x19 _x31
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h1)
  have h3 : ¬ p false 3 5 := fun t => c17632 h t _x23 _x36 _x19 _x31
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h h3 t)
  have h5 : ¬ p false 0 5 := fun t => c17536 h t _x23 _x36 _x19 _x31
  have h6 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h6)
  have h8 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h9 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h10 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h11 : p false 0 6 := Classical.byContradiction (fun t => c17727 h t _x3 _x23 _x36 _x19 _x31)
  have h12 : ¬ p false 5 6 := fun t => c17733 h t h11 h10 h1 h3 h5 _x23 h6 _x36 h9 _x31
  have h13 : p true 5 6 := Classical.byContradiction (fun t => c21 h h12 t)
  have h14 : p false 1 4 := Classical.byContradiction (fun t => c17736 h t _x3 _x23 _x36 _x19 _x31)
  have h15 : p true 2 4 := Classical.byContradiction (fun t => c17740 h t _x3 _x23 _x36 _x19 _x31)
  have h16 : ¬ p true 1 4 := fun t => c93 h h10 _x23 h15 t _x31 h4
  have h17 : ¬ p true 4 6 := fun t => c645 h h10 _x23 h15 t h13 h4
  have h18 : ¬ p true 3 6 := fun t => c641 h h10 _x23 h15 h9 h13 t
  have h19 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h17)
  have h20 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h18)
  have h21 : p false 0 4 := Classical.byContradiction (fun t => c17742 h t _x3 _x23 _x36 _x19 _x31)
  have h22 : ¬ p false 3 4 := fun t => c258 h h11 h21 t h7 h0 h8
  have h23 : ¬ p false 1 5 := fun t => c470 h h11 h21 h14 t h2 h8
  have h24 : ¬ p true 0 1 := fun t => c16634 h h20 h19 h11 h3 h7 h23 h2 h21 t
  have h25 : p true 3 4 := Classical.byContradiction (fun t => c16 h h22 t)
  have h26 : ¬ p true 1 2 := fun t => c81 h h10 _x23 t _x31 h9 h25
  exact c17485 h h17 h16 h26 h24 h25 h4 h18 h15 _x23 h6 _x36
theorem c17744 (_x41 : ¬ p true 4 6) (_x39 : ¬ p true 3 6) (_x34 : p true 2 4) (_x24 : p true 0 3) (_x23 : p true 0 2) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 3 5 := fun t => c17632 h t _x23 _x36 _x19 _x31
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h h1 t)
  have h3 : ¬ p true 1 4 := fun t => c93 h _x24 _x23 _x34 t _x31 h2
  have h4 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h3)
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h6 : p false 0 3 := Classical.byContradiction (fun t => c17743 h t _x23 _x36 _x19 _x31)
  have h7 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h8 : ¬ p false 0 4 := fun t => c248 h t h6 h7 h5 h0 h4
  have h9 : p true 0 4 := Classical.byContradiction (fun t => c4 h h8 t)
  have h10 : ¬ p true 1 2 := fun t => c127 h h9 _x24 h2 _x31 t _x34
  have h11 : ¬ p true 2 5 := fun t => c17716 h t _x23 _x36 _x19 _x31
  have h12 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h11)
  have h13 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h14 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h13)
  have h15 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h16 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h17 : ¬ p true 2 3 := fun t => c17741 h t h10 _x39 _x41 h3 _x34 _x24 h13 _x36 h15 _x31
  have h18 : ¬ p false 0 2 := fun t => c224 h h6 t h5 h16 h4 h14
  have h19 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h17)
  have h20 : ¬ p false 0 1 := fun t => c174 h h6 t h4 h16 h5 h19
  have h21 : ¬ p false 0 6 := fun t => c234 h t h6 h19 h0 h4 h16
  exact c17211 h h4 h19 h7 h1 h12 _x19 h18 h16 h21 h14 h20
theorem c17745 (_x39 : ¬ p true 3 6) (_x34 : p true 2 4) (_x24 : p true 0 3) (_x23 : p true 0 2) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 3 5 := fun t => c17632 h t _x23 _x36 _x19 _x31
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h h1 t)
  have h3 : ¬ p true 1 4 := fun t => c93 h _x24 _x23 _x34 t _x31 h2
  have h4 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h3)
  have h5 : p false 0 3 := Classical.byContradiction (fun t => c17743 h t _x23 _x36 _x19 _x31)
  have h6 : ¬ p true 2 5 := fun t => c17716 h t _x23 _x36 _x19 _x31
  have h7 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h6)
  have h8 : ¬ p false 0 5 := fun t => c17536 h t _x23 _x36 _x19 _x31
  have h9 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h10 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h9)
  have h11 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h12 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h13 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h14 : ¬ p false 0 4 := fun t => c248 h t h5 h13 h11 h0 h4
  have h15 : p true 0 4 := Classical.byContradiction (fun t => c4 h h14 t)
  have h16 : p true 4 6 := Classical.byContradiction (fun t => c17744 h t _x39 _x34 _x24 _x23 _x36 _x19 _x31)
  have h17 : ¬ p true 1 6 := fun t => c573 h h15 _x24 h2 _x31 t h16
  have h18 : ¬ p true 5 6 := fun t => c645 h _x24 _x23 _x34 h16 t h2
  have h19 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h17)
  have h20 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h18)
  have h21 : ¬ p false 0 2 := fun t => c336 h h5 t h7 h20 h19 h10
  have h22 : ¬ p false 0 6 := fun t => c346 h t h5 h10 h0 h7 h20
  have h23 : ¬ p false 0 1 := fun t => c268 h h5 t h0 h7 h20 h13
  have h24 : ¬ p false 3 4 := fun t => c17364 h t h4 h19 h5 h20 _x23 h12 h7 h16
  have h25 : ¬ p false 2 4 := fun t => c824 h h4 h10 h13 h20 h7 t
  have h26 : p true 0 6 := Classical.byContradiction (fun t => c6 h h22 t)
  have h27 : p false 4 6 := Classical.byContradiction (fun t => c1022 h h23 h21 h8 h22 h25 h24 _x19 t)
  exact c17725 h h27 h3 h20 h26 _x24 h7 h1 h8 _x23 h9 _x36 h12 _x31
theorem c17746 (_x34 : p true 2 4) (_x24 : p true 0 3) (_x23 : p true 0 2) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 0 3 := Classical.byContradiction (fun t => c17743 h t _x23 _x36 _x19 _x31)
  have h2 : ¬ p true 2 5 := fun t => c17716 h t _x23 _x36 _x19 _x31
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h2)
  have h4 : ¬ p false 3 5 := fun t => c17632 h t _x23 _x36 _x19 _x31
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17 h h4 t)
  have h6 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h6)
  have h8 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h9 : p true 3 6 := Classical.byContradiction (fun t => c17745 h t _x34 _x24 _x23 _x36 _x19 _x31)
  have h10 : ¬ p true 5 6 := fun t => c641 h _x24 _x23 _x34 h8 t h9
  have h11 : ¬ p true 0 6 := fun t => c639 h t _x23 _x34 h8 h5 h9
  have h12 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h10)
  have h13 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h11)
  exact c346 h h13 h1 h7 h0 h3 h12
theorem c17747 (_x6 : p false 0 6) (_x39 : p true 3 6) (_x13 : p false 2 4) (_x24 : p true 0 3) (_x3 : p false 0 3) (_x26 : p true 0 5) (_x8 : p false 1 3) (_x15 : p false 2 6) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 1 4 := fun t => c230 h _x6 _x3 _x8 t _x13 _x15
  have h2 : ¬ p false 4 6 := fun t => c226 h _x6 _x3 _x8 h0 _x13 t
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c9 h h1 t)
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c20 h h2 t)
  exact c583 h _x26 _x24 _x39 h4 h3 _x31
theorem c17748 (_x41 : p true 4 6) (_x39 : p true 3 6) (_x34 : ¬ p true 2 4) (_x24 : p true 0 3) (_x3 : p false 0 3) (_x35 : ¬ p true 2 5) (_x38 : p true 3 5) (_x26 : p true 0 5) (_x23 : p true 0 2) (_x29 : ¬ p true 1 3) (_x36 : ¬ p true 2 6) (_x40 : p true 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h4 : ¬ p false 0 6 := fun t => c17747 h t _x39 h3 _x24 _x3 _x26 h2 h1 _x31
  have h5 : p true 0 6 := Classical.byContradiction (fun t => c6 h h4 t)
  have h6 : ¬ p true 1 4 := fun t => c571 h h5 _x24 _x38 _x31 t _x41
  have h7 : ¬ p true 2 3 := fun t => c631 h _x26 _x23 t _x39 _x41 _x40
  have h8 : ¬ p true 0 1 := fun t => c533 h _x24 t _x31 _x40 _x41 _x39
  have h9 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h6)
  have h10 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h7)
  have h11 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h8)
  have h12 : p true 1 6 := Classical.byContradiction (fun t => c1202 h h8 _x29 h6 t h7 _x34 _x35 _x36)
  have h13 : ¬ p false 0 4 := fun t => c13312 h h9 h0 _x3 h4 t h10 h11 h3
  have h14 : ¬ p true 0 4 := fun t => c573 h t _x24 _x38 _x31 h12 _x41
  exact c4 h h13 h14
theorem c17749 (_x39 : p true 3 6) (_x24 : p true 0 3) (_x23 : p true 0 2) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 2 4 := fun t => c17746 h t _x24 _x23 _x36 _x19 _x31
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h1)
  have h3 : p false 0 3 := Classical.byContradiction (fun t => c17743 h t _x23 _x36 _x19 _x31)
  have h4 : ¬ p true 2 5 := fun t => c17716 h t _x23 _x36 _x19 _x31
  have h5 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h4)
  have h6 : ¬ p false 3 5 := fun t => c17632 h t _x23 _x36 _x19 _x31
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c17 h h6 t)
  have h8 : ¬ p false 0 5 := fun t => c17536 h t _x23 _x36 _x19 _x31
  have h9 : p true 0 5 := Classical.byContradiction (fun t => c5 h h8 t)
  have h10 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h11 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h10)
  have h12 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h13 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h14 : ¬ p false 0 6 := fun t => c17747 h t _x39 h2 _x24 h3 h9 h11 h12 _x31
  have h15 : p true 0 6 := Classical.byContradiction (fun t => c6 h h14 t)
  have h16 : ¬ p true 4 6 := fun t => c17748 h t _x39 h1 _x24 h3 h4 h7 h9 _x23 h10 _x36 h13 _x31
  have h17 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h16)
  have h18 : ¬ p false 0 4 := fun t => c228 h t h3 h11 h0 h12 h17
  have h19 : p true 0 4 := Classical.byContradiction (fun t => c4 h h18 t)
  have h20 : ¬ p true 1 6 := fun t => c581 h h19 _x24 _x39 t _x31 h13
  have h21 : ¬ p true 1 4 := fun t => c591 h h15 h19 t _x31 h7 _x39
  have h22 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h20)
  have h23 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h21)
  have h24 : ¬ p false 5 6 := fun t => c17725 h h17 h21 t h15 _x24 h5 h6 h8 _x23 h10 _x36 h13 _x31
  have h25 : ¬ p false 0 2 := fun t => c216 h h3 t h2 h17 h22 h11
  have h26 : p true 5 6 := Classical.byContradiction (fun t => c21 h h24 t)
  have h27 : ¬ p true 2 3 := fun t => c633 h h19 _x23 t _x39 h26 h13
  have h28 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h27)
  have h29 : p true 0 1 := Classical.byContradiction (fun t => c1202 h t h10 h21 h20 h27 h1 h4 _x36)
  have h30 : ¬ p false 0 1 := fun t => c174 h h3 t h23 h17 h12 h28
  have h31 : p false 1 5 := Classical.byContradiction (fun t => c13716 h h3 h28 h6 h23 h25 h24 _x19 h2 h30 t h22 h12)
  exact c17517 h _x39 h31 h5 h26 h29 _x24 h7 h19 _x23 h13 _x31
theorem c17750 (_x30 : ¬ p true 1 4) (_x20 : p false 4 6) (_x6 : ¬ p false 0 6) (_x24 : p true 0 3) (_x23 : p true 0 2) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h1)
  have h3 : ¬ p true 2 4 := fun t => c17746 h t _x24 _x23 _x36 _x19 _x31
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h3)
  have h5 : ¬ p true 3 6 := fun t => c17749 h t _x24 _x23 _x36 _x19 _x31
  have h6 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h5)
  have h7 : ¬ p true 2 5 := fun t => c17716 h t _x23 _x36 _x19 _x31
  have h8 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h7)
  have h9 : ¬ p false 1 5 := fun t => c822 h t h2 h6 _x20 h4 h8
  have h10 : p false 0 3 := Classical.byContradiction (fun t => c17743 h t _x23 _x36 _x19 _x31)
  have h11 : ¬ p false 0 1 := fun t => c148 h h10 t h0 h4 _x20 h6
  have h12 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h13 : ¬ p false 0 4 := fun t => c228 h t h10 h2 h0 h12 _x20
  have h14 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h15 : ¬ p false 3 5 := fun t => c17632 h t _x23 _x36 _x19 _x31
  have h16 : ¬ p false 0 5 := fun t => c17536 h t _x23 _x36 _x19 _x31
  have h17 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h18 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h19 : ¬ p false 5 6 := fun t => c17725 h _x20 _x30 t h14 _x24 h8 h15 h16 _x23 h1 _x36 h17 _x31
  have h20 : ¬ p false 0 2 := fun t => c224 h h10 t h12 _x20 h18 h2
  exact c1073 h h11 h20 h13 _x6 h9 h15 _x19 h19
theorem c17751 (_x20 : p false 4 6) (_x6 : ¬ p false 0 6) (_x24 : p true 0 3) (_x23 : p true 0 2) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h2 : ¬ p true 3 6 := fun t => c17749 h t _x24 _x23 _x36 _x19 _x31
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h2)
  have h4 : ¬ p true 2 4 := fun t => c17746 h t _x24 _x23 _x36 _x19 _x31
  have h5 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h4)
  have h6 : p false 0 3 := Classical.byContradiction (fun t => c17743 h t _x23 _x36 _x19 _x31)
  have h7 : ¬ p true 2 5 := fun t => c17716 h t _x23 _x36 _x19 _x31
  have h8 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h7)
  have h9 : ¬ p false 3 5 := fun t => c17632 h t _x23 _x36 _x19 _x31
  have h10 : p true 3 5 := Classical.byContradiction (fun t => c17 h h9 t)
  have h11 : ¬ p false 0 5 := fun t => c17536 h t _x23 _x36 _x19 _x31
  have h12 : p true 0 5 := Classical.byContradiction (fun t => c5 h h11 t)
  have h13 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h14 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h13)
  have h15 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h16 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h17 : ¬ p false 0 4 := fun t => c228 h t h6 h14 h0 h15 _x20
  have h18 : ¬ p false 0 1 := fun t => c148 h h6 t h0 h5 _x20 h3
  have h19 : ¬ p false 1 5 := fun t => c822 h t h14 h3 _x20 h5 h8
  have h20 : p true 1 4 := Classical.byContradiction (fun t => c17750 h t _x20 _x6 _x24 _x23 _x36 _x19 _x31)
  have h21 : ¬ p false 5 6 := fun t => c17724 h h20 t h1 _x24 h7 h10 h12 _x23 h14 h16 _x31
  have h22 : ¬ p true 1 6 := fun t => c575 h h1 _x24 h10 h16 h20 t
  have h23 : p false 0 2 := Classical.byContradiction (fun t => c1073 h h18 t h17 _x6 h19 h9 _x19 h21)
  have h24 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h22)
  exact c216 h h6 h23 h5 _x20 h24 h14
theorem c17752 (_x6 : ¬ p false 0 6) (_x24 : p true 0 3) (_x23 : p true 0 2) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 3 6 := fun t => c17749 h t _x24 _x23 _x36 _x19 _x31
  have h2 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h1)
  have h3 : ¬ p true 2 4 := fun t => c17746 h t _x24 _x23 _x36 _x19 _x31
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h3)
  have h5 : p false 0 3 := Classical.byContradiction (fun t => c17743 h t _x23 _x36 _x19 _x31)
  have h6 : ¬ p true 2 5 := fun t => c17716 h t _x23 _x36 _x19 _x31
  have h7 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h6)
  have h8 : ¬ p false 3 5 := fun t => c17632 h t _x23 _x36 _x19 _x31
  have h9 : p true 3 5 := Classical.byContradiction (fun t => c17 h h8 t)
  have h10 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h11 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h10)
  have h12 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h13 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h14 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h15 : ¬ p false 4 6 := fun t => c17751 h t _x6 _x24 _x23 _x36 _x19 _x31
  have h16 : p true 4 6 := Classical.byContradiction (fun t => c20 h h15 t)
  have h17 : ¬ p true 1 4 := fun t => c571 h h14 _x24 h9 _x31 t h16
  have h18 : ¬ p true 2 3 := fun t => c627 h h14 _x23 t h9 h13 h16
  have h19 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h17)
  have h20 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h18)
  have h21 : ¬ p false 0 4 := fun t => c248 h t h5 h2 h12 h0 h19
  have h22 : ¬ p false 5 6 := fun t => c824 h h19 h11 h2 t h7 h4
  have h23 : ¬ p false 0 1 := fun t => c168 h h5 t h19 h4 h12 h2
  have h24 : p true 0 4 := Classical.byContradiction (fun t => c4 h h21 t)
  have h25 : p true 5 6 := Classical.byContradiction (fun t => c21 h h22 t)
  have h26 : p true 0 1 := Classical.byContradiction (fun t => c1 h h23 t)
  have h27 : ¬ p true 1 6 := fun t => c573 h h24 _x24 h9 _x31 t h16
  have h28 : ¬ p true 3 4 := fun t => c537 h _x24 h26 _x31 h25 h16 t
  have h29 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h27)
  have h30 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h28)
  have h31 : ¬ p false 0 2 := fun t => c212 h h5 t h4 h19 h29 h2
  have h32 : p false 1 5 := Classical.byContradiction (fun t => c13716 h h5 h20 h8 h19 h31 h22 _x19 h4 h23 t h29 h12)
  exact c840 h h32 h19 h30 h2 h12 h7
theorem c17753 (_x24 : p true 0 3) (_x23 : p true 0 2) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 0 3 := Classical.byContradiction (fun t => c17743 h t _x23 _x36 _x19 _x31)
  have h2 : ¬ p true 2 5 := fun t => c17716 h t _x23 _x36 _x19 _x31
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h2)
  have h4 : ¬ p false 3 5 := fun t => c17632 h t _x23 _x36 _x19 _x31
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17 h h4 t)
  have h6 : ¬ p false 0 5 := fun t => c17536 h t _x23 _x36 _x19 _x31
  have h7 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h7)
  have h9 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h10 : ¬ p true 2 4 := fun t => c17746 h t _x24 _x23 _x36 _x19 _x31
  have h11 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h10)
  have h12 : ¬ p true 3 6 := fun t => c17749 h t _x24 _x23 _x36 _x19 _x31
  have h13 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h12)
  have h14 : p false 0 6 := Classical.byContradiction (fun t => c17752 h t _x24 _x23 _x36 _x19 _x31)
  have h15 : ¬ p false 5 6 := fun t => c346 h h14 h1 h8 h0 h3 t
  have h16 : ¬ p false 1 4 := fun t => c230 h h14 h1 h8 t h11 h9
  have h17 : ¬ p false 4 6 := fun t => c226 h h14 h1 h8 h0 h11 t
  have h18 : ¬ p false 1 5 := fun t => c350 h h14 h1 h8 t h3 h9
  have h19 : ¬ p false 0 4 := fun t => c254 h h14 t h11 h0 h8 h13
  have h20 : p true 5 6 := Classical.byContradiction (fun t => c21 h h15 t)
  have h21 : p true 1 4 := Classical.byContradiction (fun t => c9 h h16 t)
  have h22 : p false 3 4 := Classical.byContradiction (fun t => c1774 h h19 h16 t h17 h6 h18 h4 h15)
  have h23 : p true 0 4 := Classical.byContradiction (fun t => c4 h h19 t)
  have h24 : ¬ p true 1 6 := fun t => c577 h h23 _x24 h5 h20 t h21
  have h25 : ¬ p false 1 6 := fun t => c244 h h14 h1 h22 h11 h0 t
  exact c11 h h25 h24
theorem c17754 (_x13 : p false 2 4) (_x28 : ¬ p true 1 2) (_x20 : ¬ p false 4 6) (_x4 : ¬ p false 0 4) (_x6 : p false 0 6) (_x24 : ¬ p true 0 3) (_x3 : p false 0 3) (_x35 : ¬ p true 2 5) (_x17 : ¬ p false 3 5) (_x5 : ¬ p false 0 5) (_x23 : p true 0 2) (_x29 : ¬ p true 1 3) (_x36 : ¬ p true 2 6) (_x40 : p true 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h5 : ¬ p false 5 6 := fun t => c346 h _x6 _x3 h3 h0 h4 t
  have h6 : p true 5 6 := Classical.byContradiction (fun t => c21 h h5 t)
  have h7 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h8 : ¬ p false 1 5 := fun t => c350 h _x6 _x3 h3 t h4 h7
  have h9 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h10 : ¬ p false 1 4 := fun t => c230 h _x6 _x3 h3 t _x13 h7
  have h11 : p false 3 4 := Classical.byContradiction (fun t => c1774 h _x4 h10 t _x20 _x5 h8 _x17 h5)
  have h12 : ¬ p false 0 1 := fun t => c158 h _x6 t h3 h11 _x13 h7
  have h13 : ¬ p false 1 6 := fun t => c244 h _x6 _x3 h11 _x13 h0 t
  have h14 : p true 0 1 := Classical.byContradiction (fun t => c1 h h12 t)
  have h15 : p true 1 6 := Classical.byContradiction (fun t => c11 h h13 t)
  have h16 : ¬ p true 2 4 := fun t => c417 h _x23 h14 _x31 h6 h1 t
  exact c17500 h h14 _x24 _x35 _x28 h15 h6 h9 h16 h2 _x29 _x36 _x40
theorem c17755 (_x20 : ¬ p false 4 6) (_x4 : ¬ p false 0 4) (_x30 : p true 1 4) (_x6 : p false 0 6) (_x24 : ¬ p true 0 3) (_x3 : p false 0 3) (_x35 : ¬ p true 2 5) (_x17 : ¬ p false 3 5) (_x5 : ¬ p false 0 5) (_x23 : p true 0 2) (_x29 : ¬ p true 1 3) (_x36 : ¬ p true 2 6) (_x40 : p true 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h3 : ¬ p false 5 6 := fun t => c346 h _x6 _x3 h1 h0 h2 t
  have h4 : p true 5 6 := Classical.byContradiction (fun t => c21 h h3 t)
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h6 : ¬ p false 1 5 := fun t => c350 h _x6 _x3 h1 t h2 h5
  have h7 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h8 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h9 : ¬ p true 1 2 := fun t => c433 h h7 _x23 t _x30 h8 h4
  have h10 : ¬ p false 2 4 := fun t => c17754 h t h9 _x20 _x4 _x6 _x24 _x3 _x35 _x17 _x5 _x23 _x29 _x36 _x40 _x31
  have h11 : p false 1 4 := Classical.byContradiction (fun t => c1779 h _x4 t h10 _x20 _x5 h6 _x17 h3)
  have h12 : p false 3 4 := Classical.byContradiction (fun t => c1769 h _x4 h10 t _x20 _x5 h6 _x17 h3)
  exact c242 h _x6 _x3 h12 h11 h0 h5
theorem c17756 (_x4 : ¬ p false 0 4) (_x30 : p true 1 4) (_x6 : p false 0 6) (_x24 : ¬ p true 0 3) (_x3 : p false 0 3) (_x35 : ¬ p true 2 5) (_x17 : ¬ p false 3 5) (_x5 : ¬ p false 0 5) (_x23 : p true 0 2) (_x29 : ¬ p true 1 3) (_x36 : ¬ p true 2 6) (_x40 : p true 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h3 : ¬ p false 5 6 := fun t => c346 h _x6 _x3 h1 h0 h2 t
  have h4 : p true 5 6 := Classical.byContradiction (fun t => c21 h h3 t)
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h6 : ¬ p false 1 5 := fun t => c350 h _x6 _x3 h1 t h2 h5
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h8 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h9 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h10 : ¬ p true 2 3 := fun t => c89 h h9 _x23 t h7 _x31 _x30
  have h11 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h10)
  have h12 : p false 4 6 := Classical.byContradiction (fun t => c17755 h t _x4 _x30 _x6 _x24 _x3 _x35 _x17 _x5 _x23 _x29 _x36 _x40 _x31)
  have h13 : ¬ p false 2 4 := fun t => c226 h _x6 _x3 h1 h0 t h12
  have h14 : ¬ p false 1 4 := fun t => c234 h _x6 _x3 h11 h0 t h12
  have h15 : p true 2 4 := Classical.byContradiction (fun t => c13 h h13 t)
  have h16 : p false 3 4 := Classical.byContradiction (fun t => c1784 h _x4 h14 h13 t _x5 h6 _x17 h3)
  have h17 : ¬ p true 1 6 := fun t => c445 h h8 _x23 h15 _x30 t h4
  have h18 : ¬ p true 0 6 := fun t => c443 h t _x23 h15 _x30 _x31 h4
  have h19 : ¬ p false 0 1 := fun t => c142 h _x6 t h0 h11 h16 h12
  have h20 : p true 0 1 := Classical.byContradiction (fun t => c1 h h19 t)
  have h21 : ¬ p true 4 6 := fun t => c417 h _x23 h20 _x31 h4 t h15
  have h22 : ¬ p true 3 4 := fun t => c65 h _x23 h20 _x31 h7 t h15
  exact c1761 h _x24 _x29 h10 h22 h18 h17 _x36 h21
theorem c17757 (_x4 : p false 0 4) (_x10 : ¬ p false 1 5) (_x21 : ¬ p false 5 6) (_x6 : p false 0 6) (_x3 : p false 0 3) (_x17 : ¬ p false 3 5) (_x5 : ¬ p false 0 5) (_x23 : p true 0 2) (_x8 : p false 1 3) (_x15 : p false 2 6) (_x40 : p true 4 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h4 : ¬ p false 4 6 := fun t => c228 h _x4 _x3 _x8 h0 _x15 t
  have h5 : ¬ p false 3 4 := fun t => c258 h _x6 _x4 t _x8 h0 _x15
  have h6 : p true 4 6 := Classical.byContradiction (fun t => c20 h h4 t)
  have h7 : p true 3 4 := Classical.byContradiction (fun t => c16 h h5 t)
  have h8 : ¬ p true 3 6 := fun t => c2332 h h7 h2 h1 h6 _x40 t
  have h9 : ¬ p true 2 3 := fun t => c625 h h3 _x23 t h7 h6 h1
  have h10 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h8)
  have h11 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h9)
  have h12 : ¬ p false 2 4 := fun t => c254 h _x6 _x4 t h0 _x8 h10
  exact c17653 h h12 h4 _x10 _x6 _x21 h11 h5 _x17 _x5 _x8 _x15
theorem c17758 (_x6 : p false 0 6) (_x24 : ¬ p true 0 3) (_x3 : p false 0 3) (_x35 : ¬ p true 2 5) (_x17 : ¬ p false 3 5) (_x5 : ¬ p false 0 5) (_x23 : p true 0 2) (_x29 : ¬ p true 1 3) (_x36 : ¬ p true 2 6) (_x40 : p true 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h4 : ¬ p false 5 6 := fun t => c346 h _x6 _x3 h2 h0 h1 t
  have h5 : ¬ p false 1 5 := fun t => c350 h _x6 _x3 h2 t h1 h3
  have h6 : ¬ p false 0 4 := fun t => c17757 h t h5 h4 _x6 _x3 _x17 _x5 _x23 h2 h3 _x40
  have h7 : ¬ p true 1 4 := fun t => c17756 h h6 t _x6 _x24 _x3 _x35 _x17 _x5 _x23 _x29 _x36 _x40 _x31
  have h8 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h7)
  have h9 : ¬ p false 3 4 := fun t => c242 h _x6 _x3 t h8 h0 h3
  have h10 : p true 3 4 := Classical.byContradiction (fun t => c16 h h9 t)
  exact c17696 h _x6 h9 h10 _x3 h4 h7 _x17 _x5 _x23 _x29 _x36 _x40 _x31
theorem c17759 (_x37 : p true 3 4) (_x10 : ¬ p false 1 5) (_x21 : ¬ p false 5 6) (_x4 : ¬ p false 0 4) (_x30 : ¬ p true 1 4) (_x23 : p true 0 2) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h2 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h4 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h5 : ¬ p false 0 5 := fun t => c17536 h t _x23 _x36 _x19 _x31
  have h6 : ¬ p false 3 5 := fun t => c17632 h t _x23 _x36 _x19 _x31
  have h7 : ¬ p true 2 5 := fun t => c17716 h t _x23 _x36 _x19 _x31
  have h8 : p false 0 3 := Classical.byContradiction (fun t => c17743 h t _x23 _x36 _x19 _x31)
  have h9 : ¬ p true 0 3 := fun t => c17753 h t _x23 _x36 _x19 _x31
  have h10 : ¬ p false 0 6 := fun t => c17758 h t h9 h8 h7 h6 h5 _x23 h4 _x36 h3 _x31
  have h11 : p true 0 6 := Classical.byContradiction (fun t => c6 h h10 t)
  have h12 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h7)
  have h13 : p true 3 5 := Classical.byContradiction (fun t => c17 h h6 t)
  have h14 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h4)
  have h15 : ¬ p true 2 4 := fun t => c635 h h11 _x23 t _x37 h13 h0
  have h16 : ¬ p true 2 3 := fun t => c623 h h11 _x23 t _x37 h3 h0
  have h17 : ¬ p true 1 6 := fun t => c599 h h11 h1 _x37 h13 _x31 t
  have h18 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h15)
  have h19 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h16)
  have h20 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h17)
  have h21 : p true 0 1 := Classical.byContradiction (fun t => c1202 h t h4 _x30 h17 h16 h15 h7 _x36)
  have h22 : ¬ p true 3 6 := fun t => c535 h h1 h21 _x31 h0 t _x37
  have h23 : ¬ p true 4 6 := fun t => c527 h h11 h21 _x31 h13 _x37 t
  have h24 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h22)
  have h25 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h23)
  have h26 : ¬ p false 0 1 := fun t => c17684 h t h22 h23 _x37 h8 _x30 h13 _x23 h4 _x36 h3 _x31
  have h27 : p false 0 2 := Classical.byContradiction (fun t => c17211 h h2 h19 h24 h6 h12 _x19 t h25 h10 h14 h26)
  exact c13714 h h2 h10 _x4 h27 _x21 _x19 h12 h18 h26 h24 _x10 h20
theorem c17760 (_x20 : p false 4 6) (_x16 : p false 3 4) (_x10 : ¬ p false 1 5) (_x21 : ¬ p false 5 6) (_x4 : ¬ p false 0 4) (_x9 : p false 1 4) (_x6 : ¬ p false 0 6) (_x3 : p false 0 3) (_x17 : ¬ p false 3 5) (_x8 : p false 1 3) (_x15 : p false 2 6) (_x19 : ¬ p false 4 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 0 2 := fun t => c224 h _x3 t _x15 _x20 _x9 _x8
  have h2 : ¬ p false 0 1 := fun t => c152 h _x3 t h0 _x15 _x20 _x16
  exact c1073 h h2 h1 _x4 _x6 _x10 _x17 _x19 _x21
theorem c17761 (_x22 : p true 0 1) (_x41 : p true 4 6) (_x37 : ¬ p true 3 4) (_x42 : p true 5 6) (_x25 : p true 0 4) (_x24 : ¬ p true 0 3) (_x35 : ¬ p true 2 5) (_x38 : p true 3 5) (_x23 : p true 0 2) (_x29 : ¬ p true 1 3) (_x36 : ¬ p true 2 6) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p true 1 2 := fun t => c437 h _x25 _x23 t _x31 _x42 _x41
  have h1 : ¬ p true 2 4 := fun t => c417 h _x23 _x22 _x31 _x42 _x41 t
  have h2 : ¬ p true 3 6 := fun t => c529 h _x25 _x22 _x31 _x38 t _x41
  exact c1440 h h0 h1 _x35 _x36 _x24 _x29 _x37 h2
theorem c17762 (_x10 : ¬ p false 1 5) (_x21 : ¬ p false 5 6) (_x4 : ¬ p false 0 4) (_x30 : ¬ p true 1 4) (_x23 : p true 0 2) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h2 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h4 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h5 : ¬ p false 0 5 := fun t => c17536 h t _x23 _x36 _x19 _x31
  have h6 : ¬ p false 3 5 := fun t => c17632 h t _x23 _x36 _x19 _x31
  have h7 : ¬ p true 2 5 := fun t => c17716 h t _x23 _x36 _x19 _x31
  have h8 : p false 0 3 := Classical.byContradiction (fun t => c17743 h t _x23 _x36 _x19 _x31)
  have h9 : ¬ p true 0 3 := fun t => c17753 h t _x23 _x36 _x19 _x31
  have h10 : ¬ p false 0 6 := fun t => c17758 h t h9 h8 h7 h6 h5 _x23 h4 _x36 h3 _x31
  have h11 : p true 3 5 := Classical.byContradiction (fun t => c17 h h6 t)
  have h12 : p true 0 5 := Classical.byContradiction (fun t => c5 h h5 t)
  have h13 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h4)
  have h14 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h15 : ¬ p true 3 4 := fun t => c17759 h t _x10 _x21 _x4 _x30 _x23 _x36 _x19 _x31
  have h16 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h15)
  have h17 : ¬ p false 4 6 := fun t => c17760 h t h16 _x10 _x21 _x4 h2 h10 h8 h6 h13 h14 _x19
  have h18 : p true 4 6 := Classical.byContradiction (fun t => c20 h h17 t)
  have h19 : ¬ p true 1 2 := fun t => c437 h h1 _x23 t _x31 h0 h18
  have h20 : ¬ p true 2 3 := fun t => c629 h h1 _x23 t h11 h0 h18
  have h21 : ¬ p true 0 1 := fun t => c17761 h t h18 h15 h0 h1 h9 h7 h11 _x23 h4 _x36 _x31
  have h22 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h21)
  have h23 : p true 1 6 := Classical.byContradiction (fun t => c17608 h h15 h22 h8 h20 h0 t h19 _x30 h18 h12 _x23 h14 h3 _x31)
  have h24 : ¬ p true 2 4 := fun t => c449 h h12 _x23 t h18 h23 _x31
  have h25 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h24)
  have h26 : ¬ p false 1 6 := fun t => c180 h h8 h22 t h14 h25 h16
  have h27 : ¬ p false 3 6 := fun t => c168 h h8 h22 h2 h25 h14 t
  exact c1874 h h5 _x10 h6 _x19 h10 h26 h27 h17
theorem c17763 (_x37 : ¬ p true 3 4) (_x10 : p false 1 5) (_x42 : p true 5 6) (_x25 : p true 0 4) (_x9 : p false 1 4) (_x27 : p true 0 6) (_x24 : ¬ p true 0 3) (_x3 : p false 0 3) (_x35 : ¬ p true 2 5) (_x38 : p true 3 5) (_x23 : p true 0 2) (_x29 : ¬ p true 1 3) (_x36 : ¬ p true 2 6) (_x40 : p true 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h4 : ¬ p false 4 6 := fun t => c808 h _x10 h1 h3 t h2 h0
  have h5 : ¬ p false 3 6 := fun t => c840 h _x10 _x9 h3 t h2 h0
  have h6 : p true 4 6 := Classical.byContradiction (fun t => c20 h h4 t)
  have h7 : p true 3 6 := Classical.byContradiction (fun t => c18 h h5 t)
  have h8 : ¬ p true 0 1 := fun t => c17761 h t h6 _x37 _x42 _x25 _x24 _x35 _x38 _x23 _x29 _x36 _x31
  have h9 : ¬ p true 2 4 := fun t => c639 h _x27 _x23 t _x40 _x38 h7
  have h10 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h8)
  have h11 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h9)
  exact c60 h _x3 h10 _x10 h0 h11 h3
theorem c17764 (_x21 : ¬ p false 5 6) (_x4 : ¬ p false 0 4) (_x30 : ¬ p true 1 4) (_x23 : p true 0 2) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h3 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h4 : ¬ p false 0 5 := fun t => c17536 h t _x23 _x36 _x19 _x31
  have h5 : ¬ p false 3 5 := fun t => c17632 h t _x23 _x36 _x19 _x31
  have h6 : ¬ p true 2 5 := fun t => c17716 h t _x23 _x36 _x19 _x31
  have h7 : p false 0 3 := Classical.byContradiction (fun t => c17743 h t _x23 _x36 _x19 _x31)
  have h8 : ¬ p true 0 3 := fun t => c17753 h t _x23 _x36 _x19 _x31
  have h9 : ¬ p false 0 6 := fun t => c17758 h t h8 h7 h6 h5 h4 _x23 h3 _x36 h2 _x31
  have h10 : p true 0 6 := Classical.byContradiction (fun t => c6 h h9 t)
  have h11 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h6)
  have h12 : p true 3 5 := Classical.byContradiction (fun t => c17 h h5 t)
  have h13 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h3)
  have h14 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h15 : p false 1 5 := Classical.byContradiction (fun t => c17762 h t _x21 _x4 _x30 _x23 _x36 _x19 _x31)
  have h16 : p true 3 4 := Classical.byContradiction (fun t => c17763 h t h15 h14 h0 h1 h10 h8 h7 h6 h12 _x23 h3 _x36 h2 _x31)
  have h17 : ¬ p true 2 4 := fun t => c635 h h10 _x23 t h16 h12 h14
  have h18 : ¬ p true 2 3 := fun t => c623 h h10 _x23 t h16 h2 h14
  have h19 : ¬ p true 1 6 := fun t => c599 h h10 h0 h16 h12 _x31 t
  have h20 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h17)
  have h21 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h18)
  have h22 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h19)
  have h23 : p true 0 1 := Classical.byContradiction (fun t => c1202 h t h3 _x30 h19 h18 h17 h6 _x36)
  have h24 : ¬ p true 3 6 := fun t => c535 h h0 h23 _x31 h14 t h16
  have h25 : ¬ p true 4 6 := fun t => c527 h h10 h23 _x31 h12 h16 t
  have h26 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h24)
  have h27 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h25)
  have h28 : ¬ p false 0 1 := fun t => c17684 h t h24 h25 h16 h7 _x30 h12 _x23 h3 _x36 h2 _x31
  have h29 : p false 0 2 := Classical.byContradiction (fun t => c17211 h h1 h21 h26 h5 h11 _x19 t h27 h9 h13 h28)
  exact c212 h h7 h29 h20 h1 h22 h26
theorem c17765 (_x20 : p false 4 6) (_x37 : p true 3 4) (_x10 : p false 1 5) (_x21 : p false 5 6) (_x4 : ¬ p false 0 4) (_x9 : p false 1 4) (_x6 : ¬ p false 0 6) (_x3 : p false 0 3) (_x14 : p false 2 5) (_x17 : ¬ p false 3 5) (_x5 : ¬ p false 0 5) (_x23 : p true 0 2) (_x8 : p false 1 3) (_x15 : p false 2 6) (_x40 : p true 4 5) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p false 0 2 := fun t => c344 h _x3 t _x15 _x21 _x10 _x8
  have h1 : ¬ p false 3 4 := fun t => c808 h _x10 _x8 t _x20 _x15 _x14
  have h2 : ¬ p false 2 3 := fun t => c796 h _x9 _x8 t _x14 _x21 _x20
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c12 h h2 t)
  have h4 : p false 3 6 := Classical.byContradiction (fun t => c962 h h0 _x4 _x5 _x6 h2 h1 _x17 t)
  have h5 : ¬ p true 0 1 := fun t => c69 h _x23 t _x31 _x40 _x37 h3
  have h6 : ¬ p false 0 1 := fun t => c288 h _x3 t _x10 _x14 _x15 h4
  exact c1 h h6 h5
theorem c17766 (_x37 : p true 3 4) (_x10 : p false 1 5) (_x21 : p false 5 6) (_x4 : ¬ p false 0 4) (_x9 : p false 1 4) (_x6 : ¬ p false 0 6) (_x3 : p false 0 3) (_x14 : p false 2 5) (_x17 : ¬ p false 3 5) (_x5 : ¬ p false 0 5) (_x23 : p true 0 2) (_x8 : p false 1 3) (_x15 : p false 2 6) (_x40 : p true 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : ¬ p false 4 6 := fun t => c17765 h t _x37 _x10 _x21 _x4 _x9 _x6 _x3 _x14 _x17 _x5 _x23 _x8 _x15 _x40 _x31
  have h3 : p true 4 6 := Classical.byContradiction (fun t => c20 h h2 t)
  have h4 : ¬ p true 2 3 := fun t => c627 h h0 _x23 t h1 _x40 h3
  have h5 : ¬ p true 0 1 := fun t => c527 h h0 t _x31 h1 _x37 h3
  have h6 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h4)
  have h7 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h5)
  exact c294 h _x3 h7 _x10 _x21 _x15 h6
theorem c17767 (_x10 : p false 1 5) (_x21 : p false 5 6) (_x4 : ¬ p false 0 4) (_x9 : p false 1 4) (_x6 : ¬ p false 0 6) (_x3 : p false 0 3) (_x14 : p false 2 5) (_x17 : ¬ p false 3 5) (_x5 : ¬ p false 0 5) (_x23 : p true 0 2) (_x8 : p false 1 3) (_x15 : p false 2 6) (_x40 : p true 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : ¬ p true 3 4 := fun t => c17766 h t _x10 _x21 _x4 _x9 _x6 _x3 _x14 _x17 _x5 _x23 _x8 _x15 _x40 _x31
  have h4 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h3)
  have h5 : ¬ p false 3 6 := fun t => c840 h _x10 _x9 h4 t _x15 _x14
  have h6 : ¬ p true 3 6 := fun t => c6083 h _x8 _x10 _x21 _x15 h0 t h4 _x23 h2 h1
  exact c18 h h5 h6
theorem c17768 (_x16 : p false 3 4) (_x10 : ¬ p false 1 5) (_x21 : p false 5 6) (_x9 : p false 1 4) (_x6 : ¬ p false 0 6) (_x3 : p false 0 3) (_x14 : p false 2 5) (_x17 : ¬ p false 3 5) (_x5 : ¬ p false 0 5) (_x23 : p true 0 2) (_x8 : p false 1 3) (_x19 : ¬ p false 4 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h2 : ¬ p false 4 6 := fun t => c776 h _x8 h0 _x14 _x21 t _x16
  have h3 : ¬ p false 3 6 := fun t => c774 h _x9 h0 _x14 _x21 t _x16
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c20 h h2 t)
  have h5 : p false 1 6 := Classical.byContradiction (fun t => c1874 h _x5 _x10 _x17 _x19 _x6 t h3 h2)
  exact c17364 h _x16 _x9 h5 _x3 _x21 _x23 h1 _x14 h4
theorem c17769 (_x18 : ¬ p false 3 6) (_x2 : ¬ p false 0 2) (_x16 : ¬ p false 3 4) (_x21 : p false 5 6) (_x4 : ¬ p false 0 4) (_x6 : ¬ p false 0 6) (_x3 : p false 0 3) (_x14 : p false 2 5) (_x17 : ¬ p false 3 5) (_x5 : ¬ p false 0 5) (_x40 : p true 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h3 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h4 : ¬ p true 1 6 := fun t => c599 h h1 h2 h3 h0 _x31 t
  have h5 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h4)
  have h6 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h7 : p false 2 3 := Classical.byContradiction (fun t => c962 h _x2 _x4 _x5 _x6 t _x16 _x17 _x18)
  have h8 : ¬ p true 0 1 := fun t => c531 h h1 t _x31 _x40 h3 h6
  have h9 : ¬ p false 0 1 := fun t => c306 h _x3 t h5 _x21 _x14 h7
  exact c1 h h9 h8
theorem c17770 (_x4 : ¬ p false 0 4) (_x30 : ¬ p true 1 4) (_x23 : p true 0 2) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h3 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h4 : ¬ p false 0 5 := fun t => c17536 h t _x23 _x36 _x19 _x31
  have h5 : ¬ p false 3 5 := fun t => c17632 h t _x23 _x36 _x19 _x31
  have h6 : ¬ p true 2 5 := fun t => c17716 h t _x23 _x36 _x19 _x31
  have h7 : p false 0 3 := Classical.byContradiction (fun t => c17743 h t _x23 _x36 _x19 _x31)
  have h8 : ¬ p true 0 3 := fun t => c17753 h t _x23 _x36 _x19 _x31
  have h9 : ¬ p false 0 6 := fun t => c17758 h t h8 h7 h6 h5 h4 _x23 h3 _x36 h2 _x31
  have h10 : p true 0 6 := Classical.byContradiction (fun t => c6 h h9 t)
  have h11 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h6)
  have h12 : p true 3 5 := Classical.byContradiction (fun t => c17 h h5 t)
  have h13 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h3)
  have h14 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h15 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h16 : p false 5 6 := Classical.byContradiction (fun t => c17764 h t _x4 _x30 _x23 _x36 _x19 _x31)
  have h17 : ¬ p false 1 5 := fun t => c17767 h t h16 _x4 h1 h9 h7 h11 h5 h4 _x23 h13 h14 h2 _x31
  have h18 : ¬ p false 3 4 := fun t => c17768 h t h17 h16 h1 h9 h7 h11 h5 h4 _x23 h13 _x19
  have h19 : p true 3 4 := Classical.byContradiction (fun t => c16 h h18 t)
  have h20 : ¬ p true 1 6 := fun t => c599 h h10 h15 h19 h12 _x31 t
  have h21 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h20)
  have h22 : ¬ p false 0 2 := fun t => c336 h h7 t h11 h16 h21 h13
  have h23 : p false 3 6 := Classical.byContradiction (fun t => c17769 h t h22 h18 h16 _x4 h9 h7 h11 h5 h4 h2 _x31)
  have h24 : ¬ p false 2 4 := fun t => c824 h h1 h13 h23 h16 h11 t
  have h25 : ¬ p false 0 1 := fun t => c268 h h7 t h0 h11 h16 h23
  have h26 : p true 2 4 := Classical.byContradiction (fun t => c13 h h24 t)
  have h27 : p true 0 1 := Classical.byContradiction (fun t => c1 h h25 t)
  exact c65 h _x23 h27 _x31 h12 h19 h26
theorem c17771 (_x30 : ¬ p true 1 4) (_x23 : p true 0 2) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h2 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h3 : ¬ p false 0 5 := fun t => c17536 h t _x23 _x36 _x19 _x31
  have h4 : ¬ p false 3 5 := fun t => c17632 h t _x23 _x36 _x19 _x31
  have h5 : ¬ p true 2 5 := fun t => c17716 h t _x23 _x36 _x19 _x31
  have h6 : p false 0 3 := Classical.byContradiction (fun t => c17743 h t _x23 _x36 _x19 _x31)
  have h7 : ¬ p true 0 3 := fun t => c17753 h t _x23 _x36 _x19 _x31
  have h8 : ¬ p false 0 6 := fun t => c17758 h t h7 h6 h5 h4 h3 _x23 h2 _x36 h1 _x31
  have h9 : p true 0 6 := Classical.byContradiction (fun t => c6 h h8 t)
  have h10 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h5)
  have h11 : p true 3 5 := Classical.byContradiction (fun t => c17 h h4 t)
  have h12 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h2)
  have h13 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h14 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h15 : p false 0 4 := Classical.byContradiction (fun t => c17770 h t _x30 _x23 _x36 _x19 _x31)
  have h16 : ¬ p false 4 6 := fun t => c228 h h15 h6 h12 h0 h13 t
  have h17 : ¬ p false 3 6 := fun t => c248 h h15 h6 t h13 h0 h14
  have h18 : p true 3 6 := Classical.byContradiction (fun t => c18 h h17 t)
  have h19 : ¬ p true 2 4 := fun t => c639 h h9 _x23 t h1 h11 h18
  have h20 : ¬ p false 1 5 := fun t => c16809 h h6 h18 _x23 h12 h11 h9 t h10 h15
  have h21 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h19)
  exact c13322 h h20 h3 h17 _x19 h16 h6 h8 h15 h21 h4
theorem c17772 (_x9 : p false 1 4) (_x10 : ¬ p false 1 5) (_x12 : p false 2 3) (_x20 : ¬ p false 4 6) (_x4 : p false 0 4) (_x6 : ¬ p false 0 6) (_x3 : p false 0 3) (_x17 : ¬ p false 3 5) (_x5 : ¬ p false 0 5) (_x15 : p false 2 6) (_x19 : ¬ p false 4 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 3 6 := fun t => c248 h _x4 _x3 t _x15 h0 _x9
  have h2 : ¬ p false 1 6 := fun t => c240 h _x4 _x3 _x12 _x15 t _x9
  exact c1874 h _x5 _x10 _x17 _x19 _x6 h2 h1 _x20
theorem c17773 (_x18 : ¬ p false 3 6) (_x10 : ¬ p false 1 5) (_x20 : ¬ p false 4 6) (_x4 : p false 0 4) (_x6 : ¬ p false 0 6) (_x3 : p false 0 3) (_x17 : ¬ p false 3 5) (_x5 : ¬ p false 0 5) (_x23 : p true 0 2) (_x19 : ¬ p false 4 5) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h3 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h4 : ¬ p false 2 4 := fun t => c13322 h _x10 _x5 _x18 _x19 _x20 _x3 _x6 _x4 t _x17
  have h5 : ¬ p true 2 4 := fun t => c639 h h0 _x23 t h2 h1 h3
  exact c13 h h4 h5
theorem c17774 (_x10 : ¬ p false 1 5) (_x4 : p false 0 4) (_x6 : ¬ p false 0 6) (_x3 : p false 0 3) (_x14 : p false 2 5) (_x17 : ¬ p false 3 5) (_x5 : ¬ p false 0 5) (_x23 : p true 0 2) (_x8 : p false 1 3) (_x15 : p false 2 6) (_x19 : ¬ p false 4 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h4 : ¬ p false 4 6 := fun t => c228 h _x4 _x3 _x8 h0 _x15 t
  have h5 : p true 4 6 := Classical.byContradiction (fun t => c20 h h4 t)
  have h6 : ¬ p true 2 3 := fun t => c627 h h2 _x23 t h1 h3 h5
  have h7 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h6)
  have h8 : p false 0 1 := Classical.byContradiction (fun t => c17144 h _x4 _x8 t)
  have h9 : ¬ p false 1 4 := fun t => c17772 h t _x10 h7 h4 _x4 _x6 _x3 _x17 _x5 _x15 _x19
  have h10 : p false 3 6 := Classical.byContradiction (fun t => c17773 h t _x10 h4 _x4 _x6 _x3 _x17 _x5 _x23 _x19)
  have h11 : ¬ p false 5 6 := fun t => c268 h _x3 h8 h0 _x14 t h10
  have h12 : ¬ p false 3 4 := fun t => c17706 h _x4 h10 t _x8 _x15
  have h13 : ¬ p false 2 4 := fun t => c162 h _x4 h8 _x8 h10 _x15 t
  exact c1764 h h9 h13 h12 h4 _x5 _x10 _x17 h11
theorem c17775 (_x4 : p false 0 4) (_x6 : ¬ p false 0 6) (_x3 : p false 0 3) (_x14 : p false 2 5) (_x17 : ¬ p false 3 5) (_x5 : ¬ p false 0 5) (_x23 : p true 0 2) (_x8 : p false 1 3) (_x15 : p false 2 6) (_x19 : ¬ p false 4 5) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c17144 h _x4 _x8 t)
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c17774 h t _x4 _x6 _x3 _x14 _x17 _x5 _x23 _x8 _x15 _x19)
  have h4 : ¬ p true 3 6 := fun t => c16809 h _x3 t _x23 _x8 h1 h0 h3 _x14 _x4
  have h5 : ¬ p false 3 6 := fun t => c288 h _x3 h2 h3 _x14 _x15 t
  exact c18 h h5 h4
theorem c17776 (_x20 : ¬ p false 4 6) (_x10 : p false 1 5) (_x23 : p true 0 2) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 0 3 := Classical.byContradiction (fun t => c17743 h t _x23 _x36 _x19 _x31)
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h2 : ¬ p true 2 5 := fun t => c17716 h t _x23 _x36 _x19 _x31
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h2)
  have h4 : p true 1 4 := Classical.byContradiction (fun t => c17771 h t _x23 _x36 _x19 _x31)
  have h5 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h6 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h7 : ¬ p false 0 5 := fun t => c17536 h t _x23 _x36 _x19 _x31
  have h8 : ¬ p false 3 5 := fun t => c17632 h t _x23 _x36 _x19 _x31
  have h9 : ¬ p true 0 3 := fun t => c17753 h t _x23 _x36 _x19 _x31
  have h10 : ¬ p false 0 6 := fun t => c17758 h t h9 h0 h2 h8 h7 _x23 h6 _x36 h5 _x31
  have h11 : p true 0 6 := Classical.byContradiction (fun t => c6 h h10 t)
  have h12 : p true 3 5 := Classical.byContradiction (fun t => c17 h h8 t)
  have h13 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h6)
  have h14 : ¬ p false 0 4 := fun t => c17775 h t h10 h0 h3 h8 h7 _x23 h13 h1 _x19
  have h15 : p true 0 4 := Classical.byContradiction (fun t => c4 h h14 t)
  have h16 : ¬ p true 3 6 := fun t => c591 h h11 h15 h4 _x31 h12 t
  have h17 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h16)
  have h18 : ¬ p false 0 1 := fun t => c288 h h0 t _x10 h3 h1 h17
  have h19 : p true 0 1 := Classical.byContradiction (fun t => c1 h h18 t)
  have h20 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h21 : ¬ p true 3 4 := fun t => c527 h h11 h19 _x31 h12 t h20
  have h22 : ¬ p true 5 6 := fun t => c17761 h h19 h20 h21 t h15 h9 h2 h12 _x23 h6 _x36 _x31
  have h23 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h21)
  have h24 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h22)
  have h25 : ¬ p false 1 4 := fun t => c840 h _x10 t h23 h17 h1 h3
  have h26 : ¬ p false 2 4 := fun t => c804 h _x10 h13 h23 t h1 h24
  have h27 : ¬ p false 0 2 := fun t => c344 h h0 t h1 h24 _x10 h13
  exact c1024 h h18 h27 h7 h10 h25 h26 _x19 _x20
theorem c17777 (_x10 : p false 1 5) (_x23 : p true 0 2) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c17771 h t _x23 _x36 _x19 _x31)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h2 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h3 : ¬ p false 0 5 := fun t => c17536 h t _x23 _x36 _x19 _x31
  have h4 : ¬ p false 3 5 := fun t => c17632 h t _x23 _x36 _x19 _x31
  have h5 : ¬ p true 2 5 := fun t => c17716 h t _x23 _x36 _x19 _x31
  have h6 : p false 0 3 := Classical.byContradiction (fun t => c17743 h t _x23 _x36 _x19 _x31)
  have h7 : ¬ p true 0 3 := fun t => c17753 h t _x23 _x36 _x19 _x31
  have h8 : ¬ p false 0 6 := fun t => c17758 h t h7 h6 h5 h4 h3 _x23 h2 _x36 h1 _x31
  have h9 : p true 0 6 := Classical.byContradiction (fun t => c6 h h8 t)
  have h10 : p true 3 5 := Classical.byContradiction (fun t => c17 h h4 t)
  have h11 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h12 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h2)
  have h13 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h5)
  have h14 : ¬ p false 0 4 := fun t => c17775 h t h8 h6 h13 h4 h3 _x23 h12 h11 _x19
  have h15 : p true 0 4 := Classical.byContradiction (fun t => c4 h h14 t)
  have h16 : ¬ p true 3 6 := fun t => c591 h h9 h15 h0 _x31 h10 t
  have h17 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h16)
  have h18 : ¬ p false 0 1 := fun t => c288 h h6 t _x10 h13 h11 h17
  have h19 : p true 0 1 := Classical.byContradiction (fun t => c1 h h18 t)
  have h20 : p false 4 6 := Classical.byContradiction (fun t => c17776 h t _x10 _x23 _x36 _x19 _x31)
  have h21 : ¬ p false 3 4 := fun t => c808 h _x10 h12 t h20 h11 h13
  have h22 : ¬ p false 2 4 := fun t => c822 h _x10 h12 h17 h20 t h13
  have h23 : p true 3 4 := Classical.byContradiction (fun t => c16 h h21 t)
  have h24 : p true 2 4 := Classical.byContradiction (fun t => c13 h h22 t)
  exact c65 h _x23 h19 _x31 h10 h23 h24
theorem c17778 (_x34 : p true 2 4) (_x20 : p false 4 6) (_x22 : p true 0 1) (_x30 : p true 1 4) (_x27 : p true 0 6) (_x14 : p false 2 5) (_x38 : p true 3 5) (_x23 : p true 0 2) (_x8 : p false 1 3) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 5 6 := fun t => c443 h _x27 _x23 _x34 _x30 _x31 t
  have h2 : ¬ p true 3 4 := fun t => c65 h _x23 _x22 _x31 _x38 t _x34
  have h3 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h1)
  have h4 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h2)
  exact c776 h _x8 h0 _x14 h3 _x20 h4
theorem c17779 (_x42 : p true 5 6) (_x34 : ¬ p true 2 4) (_x22 : p true 0 1) (_x39 : ¬ p true 3 6) (_x30 : p true 1 4) (_x27 : p true 0 6) (_x24 : ¬ p true 0 3) (_x35 : ¬ p true 2 5) (_x38 : p true 3 5) (_x23 : p true 0 2) (_x29 : ¬ p true 1 3) (_x36 : ¬ p true 2 6) (_x40 : p true 4 5) : False := by
  have h0 : ¬ p true 1 2 := fun t => c431 h _x27 _x23 t _x30 _x40 _x42
  have h1 : ¬ p true 3 4 := fun t => c515 h _x27 _x22 _x30 t _x38 _x42
  exact c1440 h h0 _x34 _x35 _x36 _x24 _x29 h1 _x39
theorem c17780 (_x20 : p false 4 6) (_x22 : p true 0 1) (_x25 : p true 0 4) (_x30 : p true 1 4) (_x27 : p true 0 6) (_x24 : ¬ p true 0 3) (_x35 : ¬ p true 2 5) (_x38 : p true 3 5) (_x23 : p true 0 2) (_x29 : ¬ p true 1 3) (_x36 : ¬ p true 2 6) (_x40 : p true 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 3 6 := fun t => c591 h _x27 _x25 _x30 _x31 _x38 t
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : ¬ p true 2 4 := fun t => c17778 h t _x20 _x22 _x30 _x27 h2 _x38 _x23 h3 _x31
  have h5 : ¬ p true 5 6 := fun t => c17779 h t h4 _x22 h1 _x30 _x27 _x24 _x35 _x38 _x23 _x29 _x36 _x40
  have h6 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h5)
  have h7 : ¬ p false 3 4 := fun t => c776 h h3 h0 h2 h6 _x20 t
  have h8 : p true 3 4 := Classical.byContradiction (fun t => c16 h h7 t)
  have h9 : ¬ p true 4 6 := fun t => c527 h _x27 _x22 _x31 _x38 h8 t
  exact c5590 h _x25 _x35 h5 _x30 _x27 h4 _x31 h9 h8 _x23 _x38
theorem c17781 (_x1 : ¬ p false 0 1) (_x23 : p true 0 2) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c17771 h t _x23 _x36 _x19 _x31)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h3 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h4 : ¬ p false 0 5 := fun t => c17536 h t _x23 _x36 _x19 _x31
  have h5 : ¬ p false 3 5 := fun t => c17632 h t _x23 _x36 _x19 _x31
  have h6 : ¬ p true 2 5 := fun t => c17716 h t _x23 _x36 _x19 _x31
  have h7 : p false 0 3 := Classical.byContradiction (fun t => c17743 h t _x23 _x36 _x19 _x31)
  have h8 : ¬ p true 0 3 := fun t => c17753 h t _x23 _x36 _x19 _x31
  have h9 : ¬ p false 0 6 := fun t => c17758 h t h8 h7 h6 h5 h4 _x23 h3 _x36 h2 _x31
  have h10 : p true 0 6 := Classical.byContradiction (fun t => c6 h h9 t)
  have h11 : p true 3 5 := Classical.byContradiction (fun t => c17 h h5 t)
  have h12 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h13 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h3)
  have h14 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h6)
  have h15 : ¬ p false 0 4 := fun t => c17775 h t h9 h7 h14 h5 h4 _x23 h13 h12 _x19
  have h16 : p true 0 4 := Classical.byContradiction (fun t => c4 h h15 t)
  have h17 : ¬ p true 3 6 := fun t => c591 h h10 h16 h1 _x31 h11 t
  have h18 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h17)
  have h19 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h20 : ¬ p false 4 6 := fun t => c17780 h t h19 h16 h1 h10 h8 h6 h11 _x23 h3 _x36 h2 _x31
  have h21 : p true 4 6 := Classical.byContradiction (fun t => c20 h h20 t)
  have h22 : ¬ p true 1 2 := fun t => c435 h h10 _x23 t _x31 h2 h21
  have h23 : ¬ p true 3 4 := fun t => c527 h h10 h19 _x31 h11 t h21
  have h24 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h23)
  have h25 : p true 2 4 := Classical.byContradiction (fun t => c16560 h t h22 h19 h6 h1 h23 _x36 h2 h21 h10 h3 _x31)
  have h26 : ¬ p true 5 6 := fun t => c17761 h h19 h21 h23 t h16 h8 h6 h11 _x23 h3 _x36 _x31
  have h27 : ¬ p true 1 6 := fun t => c447 h h10 _x23 h25 h2 _x31 t
  have h28 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h26)
  have h29 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h27)
  have h30 : ¬ p false 1 4 := fun t => c774 h t h0 h14 h28 h18 h24
  have h31 : ¬ p false 0 2 := fun t => c336 h h7 t h14 h28 h29 h13
  have h32 : ¬ p false 2 4 := fun t => c802 h h29 h13 h24 t h14 h28
  exact c1024 h _x1 h31 h4 h9 h30 h32 _x19 h20
theorem c17782 (_x23 : p true 0 2) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h1)
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h4 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h5 : ¬ p false 0 5 := fun t => c17536 h t _x23 _x36 _x19 _x31
  have h6 : ¬ p false 3 5 := fun t => c17632 h t _x23 _x36 _x19 _x31
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c17 h h6 t)
  have h8 : ¬ p true 2 5 := fun t => c17716 h t _x23 _x36 _x19 _x31
  have h9 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h8)
  have h10 : p false 0 3 := Classical.byContradiction (fun t => c17743 h t _x23 _x36 _x19 _x31)
  have h11 : ¬ p true 0 3 := fun t => c17753 h t _x23 _x36 _x19 _x31
  have h12 : ¬ p false 0 6 := fun t => c17758 h t h11 h10 h8 h6 h5 _x23 h1 _x36 h4 _x31
  have h13 : p true 0 6 := Classical.byContradiction (fun t => c6 h h12 t)
  have h14 : p true 1 4 := Classical.byContradiction (fun t => c17771 h t _x23 _x36 _x19 _x31)
  have h15 : ¬ p false 0 4 := fun t => c17775 h t h12 h10 h9 h6 h5 _x23 h2 h3 _x19
  have h16 : p true 0 4 := Classical.byContradiction (fun t => c4 h h15 t)
  have h17 : ¬ p true 3 6 := fun t => c591 h h13 h16 h14 _x31 h7 t
  have h18 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h17)
  have h19 : ¬ p false 1 5 := fun t => c17777 h t _x23 _x36 _x19 _x31
  have h20 : p false 0 1 := Classical.byContradiction (fun t => c17781 h t _x23 _x36 _x19 _x31)
  have h21 : ¬ p false 5 6 := fun t => c268 h h10 h20 h0 h9 t h18
  have h22 : p true 5 6 := Classical.byContradiction (fun t => c21 h h21 t)
  have h23 : ¬ p true 2 4 := fun t => c443 h h13 _x23 t h14 _x31 h22
  have h24 : ¬ p true 1 2 := fun t => c431 h h13 _x23 t h14 h4 h22
  have h25 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h23)
  have h26 : p true 3 4 := Classical.byContradiction (fun t => c1440 h h24 h23 h8 _x36 h11 h1 t h17)
  have h27 : ¬ p false 4 6 := fun t => c148 h h10 h20 h0 h25 t h18
  have h28 : ¬ p false 1 4 := fun t => c168 h h10 h20 t h25 h3 h18
  have h29 : ¬ p true 1 6 := fun t => c599 h h13 h16 h26 h7 _x31 t
  have h30 : p false 3 4 := Classical.byContradiction (fun t => c1774 h h15 h28 t h27 h5 h19 h6 h21)
  have h31 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h29)
  exact c180 h h10 h20 h31 h3 h25 h30
theorem c17784 (_x30 : p true 1 4) (_x39 : p true 3 6) (_x27 : p true 0 6) (_x41 : p true 4 6) (_x38 : p true 3 5) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p true 0 3 := fun t => c571 h _x27 t _x38 _x31 _x30 _x41
  have h1 : ¬ p true 0 4 := fun t => c591 h _x27 t _x30 _x31 _x38 _x39
  have h2 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h0)
  exact c17407 h h1 h2 _x2
theorem c17785 (_x32 : p true 1 6) (_x27 : p true 0 6) (_x37 : p true 3 4) (_x38 : p true 3 5) (_x2 : p false 0 2) (_x40 : p true 4 5) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p true 0 4 := fun t => c599 h _x27 t _x37 _x38 _x31 _x32
  have h1 : ¬ p true 0 3 := fun t => c567 h _x27 t _x37 _x40 _x31 _x32
  have h2 : ¬ p false 0 3 := fun t => c17407 h h0 t _x2
  exact c3 h h2 h1
theorem c17786 (_x30 : ¬ p true 1 4) (_x32 : ¬ p true 1 6) (_x22 : ¬ p true 0 1) (_x27 : p true 0 6) (_x34 : ¬ p true 2 4) (_x37 : p true 3 4) (_x41 : p true 4 6) (_x14 : p false 2 5) (_x23 : ¬ p true 0 2) (_x29 : ¬ p true 1 3) (_x36 : ¬ p true 2 6) (_x40 : p true 4 5) : False := by
  have h0 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c1203 h _x22 _x29 _x30 _x32 _x23 _x34 t _x36)
  have h4 : p true 2 3 := Classical.byContradiction (fun t => c1205 h _x22 _x29 _x30 _x32 _x23 t _x34 _x36)
  have h5 : ¬ p true 0 3 := fun t => c675 h _x27 t h4 h3 _x40 _x41
  have h6 : ¬ p true 0 5 := fun t => c731 h _x27 t h3 h4 _x37 _x41
  have h7 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h5)
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h6)
  exact c352 h h8 h7 h1 h0 h2 _x14
theorem c17787 (_x27 : p true 0 6) (_x34 : ¬ p true 2 4) (_x37 : p true 3 4) (_x20 : ¬ p false 4 6) (_x38 : p true 3 5) (_x1 : p false 0 1) (_x14 : p false 2 5) (_x23 : ¬ p true 0 2) (_x29 : ¬ p true 1 3) (_x36 : ¬ p true 2 6) (_x40 : p true 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h5 : ¬ p true 0 1 := fun t => c527 h _x27 t _x31 _x38 _x37 h1
  have h6 : ¬ p true 1 6 := fun t => c17785 h t _x27 _x37 _x38 h2 _x40 _x31
  have h7 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h6)
  have h8 : p true 1 4 := Classical.byContradiction (fun t => c17786 h t h6 h5 _x27 _x34 _x37 h1 _x14 _x23 _x29 _x36 _x40)
  have h9 : ¬ p true 0 3 := fun t => c571 h _x27 t _x38 _x31 h8 h1
  have h10 : ¬ p true 3 6 := fun t => c17784 h h8 t _x27 h1 _x38 h2 _x31
  have h11 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h9)
  have h12 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h10)
  have h13 : ¬ p false 0 5 := fun t => c352 h t h11 h3 h7 h4 _x14
  have h14 : ¬ p false 3 5 := fun t => c300 h h11 _x1 h7 h4 _x14 t
  have h15 : ¬ p false 0 4 := fun t => c4881 h t h11 _x1 h2
  have h16 : ¬ p false 1 5 := fun t => c288 h h11 _x1 t _x14 h4 h12
  have h17 : ¬ p false 3 4 := fun t => c180 h h11 _x1 h7 h4 h0 t
  have h18 : ¬ p false 5 6 := fun t => c336 h h11 h2 _x14 t h7 h3
  have h19 : ¬ p false 1 4 := fun t => c168 h h11 _x1 t h0 h4 h12
  exact c1774 h h15 h19 h17 _x20 h13 h16 h14 h18
theorem c17788 (_x3 : p false 0 3) (_x6 : p false 0 6) (_x13 : p false 2 4) (_x37 : p true 3 4) (_x20 : ¬ p false 4 6) (_x38 : p true 3 5) (_x1 : p false 0 1) (_x14 : p false 2 5) (_x2 : p false 0 2) (_x8 : p false 1 3) (_x15 : p false 2 6) (_x40 : p true 4 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 3 4 := fun t => c158 h _x6 _x1 _x8 t _x13 _x15
  have h2 : ¬ p false 3 5 := fun t => c278 h _x6 _x1 _x8 t _x14 _x15
  have h3 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h4 : ¬ p false 0 4 := fun t => c4881 h t _x3 _x1 _x2
  have h5 : ¬ p false 5 6 := fun t => c346 h _x6 _x3 _x8 h0 _x14 t
  have h6 : ¬ p false 1 5 := fun t => c350 h _x6 _x3 _x8 t _x14 _x15
  have h7 : ¬ p false 1 4 := fun t => c230 h _x6 _x3 _x8 t _x13 _x15
  have h8 : p true 5 6 := Classical.byContradiction (fun t => c21 h h5 t)
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c1774 h h4 h7 h1 _x20 t h6 h2 h5)
  have h10 : ¬ p true 3 6 := fun t => c2332 h _x37 _x38 h8 h3 _x40 t
  have h11 : ¬ p false 3 6 := fun t => c282 h h9 _x1 _x8 t _x15 _x14
  exact c18 h h11 h10
theorem c17789 (_x5 : p false 0 5) (_x30 : p true 1 4) (_x24 : p true 0 3) (_x27 : ¬ p true 0 6) (_x34 : ¬ p true 2 4) (_x37 : p true 3 4) (_x41 : p true 4 6) (_x38 : p true 3 5) (_x1 : p false 0 1) (_x14 : p false 2 5) (_x2 : p false 0 2) (_x8 : p false 1 3) (_x36 : ¬ p true 2 6) (_x40 : p true 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h3 : ¬ p false 3 5 := fun t => c278 h h2 _x1 _x8 t _x14 h1
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h5 : ¬ p false 3 6 := fun t => c282 h _x5 _x1 _x8 t h1 _x14
  have h6 : p true 3 6 := Classical.byContradiction (fun t => c18 h h5 t)
  have h7 : ¬ p true 0 1 := fun t => c533 h _x24 t _x31 _x40 _x41 h6
  have h8 : ¬ p true 5 6 := fun t => c2332 h _x37 _x38 t _x41 _x40 h6
  have h9 : ¬ p true 0 5 := fun t => c583 h t _x24 h6 _x41 _x30 _x31
  have h10 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h8)
  have h11 : ¬ p false 2 3 := fun t => c274 h h2 _x1 _x8 t _x14 h10
  have h12 : ¬ p false 1 4 := fun t => c394 h h2 _x1 t h4 _x14 h10
  have h13 : p true 2 3 := Classical.byContradiction (fun t => c12 h h11 t)
  have h14 : ¬ p false 1 6 := fun t => c10668 h t h10 _x2 h0 h12 _x1 h11 h5 h3 _x14 h4 h2 _x5
  have h15 : ¬ p true 2 5 := fun t => c849 h _x31 _x30 _x41 h6 h13 t
  have h16 : ¬ p true 1 2 := fun t => c751 h _x31 t h13 h6 _x41 _x40
  have h17 : p true 1 6 := Classical.byContradiction (fun t => c11 h h14 t)
  have h18 : p true 0 4 := Classical.byContradiction (fun t => c943 h h7 t h9 _x27 h16 _x34 h15 _x36)
  exact c573 h h18 _x24 _x38 _x31 h17 _x41
theorem c17790 (_x30 : p true 1 4) (_x27 : ¬ p true 0 6) (_x34 : ¬ p true 2 4) (_x37 : p true 3 4) (_x20 : ¬ p false 4 6) (_x38 : p true 3 5) (_x1 : p false 0 1) (_x14 : p false 2 5) (_x2 : p false 0 2) (_x8 : p false 1 3) (_x36 : ¬ p true 2 6) (_x40 : p true 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h4 : ¬ p false 0 3 := fun t => c17788 h t h3 h2 _x37 _x20 _x38 _x1 _x14 _x2 _x8 h1 _x40
  have h5 : p true 0 3 := Classical.byContradiction (fun t => c3 h h4 t)
  have h6 : ¬ p false 3 4 := fun t => c158 h h3 _x1 _x8 t h2 h1
  have h7 : ¬ p false 3 5 := fun t => c278 h h3 _x1 _x8 t _x14 h1
  have h8 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h9 : ¬ p false 0 5 := fun t => c17789 h t _x30 h5 _x27 _x34 _x37 h8 _x38 _x1 _x14 _x2 _x8 _x36 _x40 _x31
  have h10 : p true 0 5 := Classical.byContradiction (fun t => c5 h h9 t)
  have h11 : ¬ p true 3 6 := fun t => c583 h h10 h5 t h8 _x30 _x31
  have h12 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h11)
  have h13 : ¬ p false 0 4 := fun t => c254 h h3 t h2 h0 _x8 h12
  have h14 : ¬ p false 1 4 := fun t => c210 h h3 _x2 h2 t _x8 h12
  have h15 : ¬ p false 5 6 := fun t => c284 h _x2 _x1 _x8 h12 t _x14
  have h16 : ¬ p false 1 5 := fun t => c330 h h3 _x2 _x14 t _x8 h12
  exact c1774 h h13 h14 h6 _x20 h9 h16 h7 h15
theorem c17791 (_x34 : ¬ p true 2 4) (_x37 : p true 3 4) (_x20 : ¬ p false 4 6) (_x38 : p true 3 5) (_x1 : p false 0 1) (_x14 : p false 2 5) (_x23 : ¬ p true 0 2) (_x29 : ¬ p true 1 3) (_x36 : ¬ p true 2 6) (_x40 : p true 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h4 : ¬ p true 0 6 := fun t => c17787 h t _x34 _x37 _x20 _x38 _x1 _x14 _x23 _x29 _x36 _x40 _x31
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h4)
  have h6 : ¬ p true 1 4 := fun t => c17790 h t h4 _x34 _x37 _x20 _x38 _x1 _x14 h1 h2 _x36 _x40 _x31
  have h7 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h6)
  have h8 : ¬ p false 3 6 := fun t => c210 h h5 h1 h3 h7 h2 t
  have h9 : ¬ p false 5 6 := fun t => c394 h h5 _x1 h7 h3 _x14 t
  have h10 : p true 3 6 := Classical.byContradiction (fun t => c18 h h8 t)
  have h11 : p true 5 6 := Classical.byContradiction (fun t => c21 h h9 t)
  exact c2332 h _x37 _x38 h11 h0 _x40 h10
theorem c17792 (_x13 : p false 2 4) (_x11 : p false 1 6) (_x12 : ¬ p false 2 3) (_x3 : ¬ p false 0 3) (_x21 : p false 5 6) (_x18 : ¬ p false 3 6) (_x17 : ¬ p false 3 5) (_x6 : p false 0 6) (_x20 : ¬ p false 4 6) (_x1 : p false 0 1) (_x14 : p false 2 5) (_x19 : ¬ p false 4 5) : False := by
  have h0 : ¬ p false 1 4 := fun t => c394 h _x6 _x1 t _x13 _x14 _x21
  have h1 : ¬ p false 0 4 := fun t => c426 h t _x1 _x11 _x21 _x14 _x13
  exact c1619 h _x3 _x12 _x17 _x18 h1 h0 _x19 _x20
theorem c17793 (_x11 : p false 1 6) (_x12 : ¬ p false 2 3) (_x19 : ¬ p false 4 5) (_x3 : ¬ p false 0 3) (_x21 : p false 5 6) (_x18 : ¬ p false 3 6) (_x17 : ¬ p false 3 5) (_x6 : p false 0 6) (_x20 : ¬ p false 4 6) (_x1 : p false 0 1) (_x14 : p false 2 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 2 4 := fun t => c17792 h t _x11 _x12 _x3 _x21 _x18 _x17 _x6 _x20 _x1 _x14 _x19
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c8537 h _x18 t h1 _x20 _x19 _x14 _x17 _x6 _x1 _x21 _x3)
  have h3 : p false 1 4 := Classical.byContradiction (fun t => c1617 h _x3 _x12 _x17 _x18 t h1 _x19 _x20)
  exact c466 h _x6 h2 h3 h0 _x14 _x21
theorem c17794 (_x18 : ¬ p false 3 6) (_x17 : ¬ p false 3 5) (_x6 : p false 0 6) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x20 : ¬ p false 4 6) (_x38 : p true 3 5) (_x1 : p false 0 1) (_x14 : p false 2 5) (_x8 : p false 1 3) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h3 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h4 : ¬ p true 5 6 := fun t => c2332 h _x37 _x38 t h1 h2 h3
  have h5 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h4)
  have h6 : ¬ p false 0 3 := fun t => c346 h _x6 t _x8 h0 _x14 h5
  have h7 : ¬ p false 2 3 := fun t => c274 h _x6 _x1 _x8 t _x14 h5
  have h8 : p true 2 3 := Classical.byContradiction (fun t => c12 h h7 t)
  have h9 : ¬ p true 1 6 := fun t => c855 h t _x31 _x38 h8 _x34 h1
  have h10 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h9)
  exact c17793 h h10 h7 _x19 h6 h5 _x18 _x17 _x6 _x20 _x1 _x14
theorem c17795 (_x13 : ¬ p false 2 4) (_x12 : p false 2 3) (_x10 : ¬ p false 1 5) (_x21 : ¬ p false 5 6) (_x5 : ¬ p false 0 5) (_x18 : p false 3 6) (_x17 : ¬ p false 3 5) (_x6 : p false 0 6) (_x20 : ¬ p false 4 6) (_x1 : p false 0 1) (_x2 : p false 0 2) (_x8 : p false 1 3) (_x15 : p false 2 6) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c17653 h _x13 _x20 _x10 _x6 _x21 _x12 t _x17 _x5 _x8 _x15)
  have h2 : ¬ p false 0 4 := fun t => c150 h t _x1 h0 _x15 _x18 h1
  have h3 : ¬ p false 1 4 := fun t => c194 h _x6 _x2 h0 t h1 _x18
  exact c13320 h _x21 _x10 _x5 h2 _x6 h0 _x13 _x2 h3 _x17
theorem c17796 (_x12 : p false 2 3) (_x18 : p false 3 6) (_x6 : p false 0 6) (_x20 : ¬ p false 4 6) (_x1 : p false 0 1) (_x14 : p false 2 5) (_x2 : p false 0 2) (_x8 : p false 1 3) (_x15 : p false 2 6) : False := by
  have h0 : ¬ p false 1 5 := fun t => c330 h _x6 _x2 _x14 t _x8 _x18
  have h1 : ¬ p false 5 6 := fun t => c284 h _x2 _x1 _x8 _x18 t _x14
  have h2 : ¬ p false 0 5 := fun t => c282 h t _x1 _x8 _x18 _x15 _x14
  have h3 : ¬ p false 3 5 := fun t => c278 h _x6 _x1 _x8 t _x14 _x15
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c17795 h t _x12 h0 h1 h2 _x18 h3 _x6 _x20 _x1 _x2 _x8 _x15)
  have h5 : ¬ p false 1 4 := fun t => c210 h _x6 _x2 h4 t _x8 _x18
  exact c17734 h _x1 _x12 _x18 h4 h5 h1 _x6 _x14 h3 h2 _x8 _x15
theorem c17797 (_x6 : p false 0 6) (_x37 : p true 3 4) (_x20 : ¬ p false 4 6) (_x38 : p true 3 5) (_x1 : p false 0 1) (_x14 : p false 2 5) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h2 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h3 : ¬ p true 0 2 := fun t => c17782 h t _x36 _x19 _x31
  have h4 : p true 2 4 := Classical.byContradiction (fun t => c17791 h t _x37 _x20 _x38 _x1 _x14 h3 h2 _x36 h1 _x31)
  have h5 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h6 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h3)
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h2)
  have h8 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h9 : ¬ p false 3 5 := fun t => c278 h _x6 _x1 h7 t _x14 h8
  have h10 : p false 3 6 := Classical.byContradiction (fun t => c17794 h t h9 _x6 h4 _x37 _x20 _x38 _x1 _x14 h7 _x19 _x31)
  have h11 : ¬ p false 0 5 := fun t => c282 h t _x1 h7 h10 h8 _x14
  have h12 : ¬ p false 5 6 := fun t => c284 h h6 _x1 h7 h10 t _x14
  have h13 : ¬ p false 1 5 := fun t => c330 h _x6 h6 _x14 t h7 h10
  have h14 : p true 0 5 := Classical.byContradiction (fun t => c5 h h11 t)
  have h15 : p true 5 6 := Classical.byContradiction (fun t => c21 h h12 t)
  have h16 : ¬ p false 2 3 := fun t => c17796 h t h10 _x6 _x20 _x1 _x14 h6 h7 h8
  have h17 : p true 2 3 := Classical.byContradiction (fun t => c12 h h16 t)
  have h18 : ¬ p true 0 3 := fun t => c673 h h14 t h17 h4 h5 h15
  have h19 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h18)
  have h20 : ¬ p false 0 4 := fun t => c4881 h t h19 _x1 h6
  have h21 : ¬ p false 2 4 := fun t => c17788 h h19 _x6 t _x37 _x20 _x38 _x1 _x14 h6 h7 h8 h1
  have h22 : p false 1 4 := Classical.byContradiction (fun t => c13320 h h12 h13 h11 h20 _x6 h0 h21 h6 t h9)
  have h23 : p false 3 4 := Classical.byContradiction (fun t => c1769 h h20 h21 t _x20 h11 h13 h9 h12)
  exact c242 h _x6 h19 h23 h22 h0 h8
theorem c17798 (_x24 : p true 0 3) (_x33 : ¬ p true 2 3) (_x32 : ¬ p true 1 6) (_x22 : ¬ p true 0 1) (_x27 : p true 0 6) (_x34 : p true 2 4) (_x41 : p true 4 6) (_x38 : p true 3 5) (_x23 : ¬ p true 0 2) (_x29 : ¬ p true 1 3) (_x36 : ¬ p true 2 6) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p true 1 4 := fun t => c571 h _x27 _x24 _x38 _x31 t _x41
  have h1 : ¬ p true 2 5 := fun t => c691 h _x27 _x24 _x38 t _x34 _x41
  exact c1204 h _x22 _x29 h0 _x32 _x23 _x33 h1 _x36
theorem c17799 (_x13 : ¬ p false 2 4) (_x10 : ¬ p false 1 5) (_x4 : ¬ p false 0 4) (_x17 : ¬ p false 3 5) (_x21 : ¬ p false 5 6) (_x5 : ¬ p false 0 5) (_x18 : p false 3 6) (_x20 : ¬ p false 4 6) (_x1 : p false 0 1) (_x2 : p false 0 2) (_x15 : p false 2 6) : False := by
  have h0 : p false 1 4 := Classical.byContradiction (fun t => c1779 h _x4 t _x13 _x20 _x5 _x10 _x17 _x21)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c1769 h _x4 _x13 t _x20 _x5 _x10 _x17 _x21)
  exact c172 h _x2 _x1 h0 h1 _x18 _x15
theorem c17800 (_x18 : p false 3 6) (_x32 : ¬ p true 1 6) (_x22 : ¬ p true 0 1) (_x27 : p true 0 6) (_x34 : p true 2 4) (_x20 : ¬ p false 4 6) (_x38 : p true 3 5) (_x1 : p false 0 1) (_x14 : p false 2 5) (_x23 : ¬ p true 0 2) (_x29 : ¬ p true 1 3) (_x36 : ¬ p true 2 6) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h5 : ¬ p false 0 5 := fun t => c282 h t _x1 h3 _x18 h4 _x14
  have h6 : ¬ p false 5 6 := fun t => c284 h h2 _x1 h3 _x18 t _x14
  have h7 : ¬ p false 3 5 := fun t => c304 h h2 _x1 h0 _x18 t _x14
  have h8 : p true 0 5 := Classical.byContradiction (fun t => c5 h h5 t)
  have h9 : ¬ p true 2 3 := fun t => c735 h _x27 h8 _x38 t _x34 h1
  have h10 : ¬ p true 0 3 := fun t => c17798 h t h9 _x32 _x22 _x27 _x34 h1 _x38 _x23 _x29 _x36 _x31
  have h11 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h10)
  have h12 : ¬ p false 0 4 := fun t => c4881 h t h11 _x1 h2
  have h13 : ¬ p false 1 5 := fun t => c332 h h11 h2 _x14 t h0 _x18
  have h14 : p false 2 4 := Classical.byContradiction (fun t => c17799 h t h13 h12 h7 h6 h5 _x18 _x20 _x1 h2 h4)
  have h15 : ¬ p false 1 4 := fun t => c168 h h11 _x1 t h14 h4 _x18
  have h16 : ¬ p false 3 4 := fun t => c184 h h2 _x1 h0 _x18 t h14
  exact c8092 h h5 h6 _x20 h16 h12 h11 h0 h7 h2 h15 _x18
theorem c17801 (_x37 : p true 3 4) (_x20 : ¬ p false 4 6) (_x38 : p true 3 5) (_x1 : p false 0 1) (_x14 : p false 2 5) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h1 : ¬ p true 0 2 := fun t => c17782 h t _x36 _x19 _x31
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h1)
  have h3 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h3)
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h6 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h7 : p true 2 4 := Classical.byContradiction (fun t => c17791 h t _x37 _x20 _x38 _x1 _x14 h1 h3 _x36 h6 _x31)
  have h8 : ¬ p false 0 6 := fun t => c17797 h t _x37 _x20 _x38 _x1 _x14 _x36 _x19 _x31
  have h9 : p true 0 6 := Classical.byContradiction (fun t => c6 h h8 t)
  have h10 : ¬ p true 0 1 := fun t => c527 h h9 t _x31 _x38 _x37 h0
  have h11 : ¬ p true 1 6 := fun t => c17785 h t h9 _x37 _x38 h2 h6 _x31
  have h12 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h11)
  have h13 : ¬ p false 3 6 := fun t => c17800 h t h11 h10 h9 h7 _x20 _x38 _x1 _x14 h1 h3 _x36 _x31
  have h14 : p true 3 6 := Classical.byContradiction (fun t => c18 h h13 t)
  have h15 : ¬ p true 5 6 := fun t => c2332 h _x37 _x38 t h0 h6 h14
  have h16 : ¬ p true 1 4 := fun t => c17784 h t h14 h9 h0 _x38 h2 _x31
  have h17 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h15)
  have h18 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h16)
  have h19 : ¬ p false 3 5 := fun t => c280 h h2 _x1 h4 t h17 h5
  have h20 : ¬ p false 0 3 := fun t => c336 h t h2 _x14 h17 h12 h4
  have h21 : ¬ p false 0 4 := fun t => c456 h t h2 _x14 h17 h12 h18
  have h22 : p true 0 3 := Classical.byContradiction (fun t => c3 h h20 t)
  have h23 : p true 2 3 := Classical.byContradiction (fun t => c17798 h h22 t h11 h10 h9 h7 h0 _x38 h1 h3 _x36 _x31)
  have h24 : ¬ p true 0 5 := fun t => c735 h h9 t _x38 h23 h7 h0
  have h25 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h24)
  have h26 : ¬ p false 2 4 := fun t => c396 h h25 _x1 h18 t h5 h17
  have h27 : ¬ p false 2 3 := fun t => c324 h h25 h2 t h4 h12 h17
  exact c1618 h h20 h27 h19 h13 h21 h26 _x19 _x20
theorem c17802 (_x21 : p false 5 6) (_x18 : ¬ p false 3 6) (_x3 : ¬ p false 0 3) (_x20 : ¬ p false 4 6) (_x38 : p true 3 5) (_x1 : p false 0 1) (_x14 : p false 2 5) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h2 : ¬ p true 0 2 := fun t => c17782 h t _x36 _x19 _x31
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h2)
  have h4 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h4)
  have h6 : ¬ p true 3 4 := fun t => c17801 h t _x20 _x38 _x1 _x14 _x36 _x19 _x31
  have h7 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h6)
  have h8 : ¬ p false 0 4 := fun t => c13069 h h1 h0 t _x1 h5 _x14 h7 h3
  have h9 : p true 0 4 := Classical.byContradiction (fun t => c4 h h8 t)
  have h10 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h11 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h12 : ¬ p true 1 6 := fun t => c573 h h9 h11 _x38 _x31 t h10
  have h13 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h12)
  have h14 : ¬ p false 3 5 := fun t => c280 h h3 _x1 h5 t _x21 h1
  have h15 : ¬ p false 2 4 := fun t => c802 h h13 h5 h7 t _x14 _x21
  have h16 : ¬ p false 0 6 := fun t => c8537 h _x18 h8 h15 _x20 _x19 _x14 h14 t _x1 _x21 _x3
  have h17 : p false 2 3 := Classical.byContradiction (fun t => c1618 h _x3 t h14 _x18 h8 h15 _x19 _x20)
  have h18 : p true 0 6 := Classical.byContradiction (fun t => c6 h h16 t)
  have h19 : ¬ p false 1 4 := fun t => c834 h h13 t h7 h17 _x14 _x21
  have h20 : ¬ p true 1 4 := fun t => c571 h h18 h11 _x38 _x31 t h10
  exact c9 h h19 h20
theorem c17803 (_x13 : ¬ p false 2 4) (_x30 : ¬ p true 1 4) (_x42 : p true 5 6) (_x22 : ¬ p true 0 1) (_x18 : ¬ p false 3 6) (_x32 : ¬ p true 1 6) (_x3 : ¬ p false 0 3) (_x16 : p false 3 4) (_x20 : ¬ p false 4 6) (_x38 : p true 3 5) (_x1 : p false 0 1) (_x14 : p false 2 5) (_x23 : ¬ p true 0 2) (_x29 : ¬ p true 1 3) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h2 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h3 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h4 : ¬ p false 3 5 := fun t => c838 h h2 h3 _x16 t _x14 h1
  have h5 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h6 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h7 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h9 : ¬ p false 0 4 := fun t => c13069 h h1 h0 t _x1 h8 _x14 _x16 h7
  have h10 : p true 0 4 := Classical.byContradiction (fun t => c4 h h9 t)
  have h11 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h12 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h13 : p false 2 3 := Classical.byContradiction (fun t => c1618 h _x3 t h4 _x18 h9 _x13 _x19 _x20)
  have h14 : ¬ p true 2 5 := fun t => c705 h h10 h6 h5 _x42 t h12
  have h15 : ¬ p false 0 5 := fun t => c50 h t _x1 h3 _x16 h13 _x14
  have h16 : ¬ p false 0 6 := fun t => c206 h t h7 h13 _x16 h3 h2
  have h17 : p true 2 3 := Classical.byContradiction (fun t => c1204 h _x22 _x29 _x30 _x32 _x23 t h14 _x36)
  have h18 : p true 0 5 := Classical.byContradiction (fun t => c5 h h15 t)
  have h19 : p true 0 6 := Classical.byContradiction (fun t => c6 h h16 t)
  exact c735 h h19 h18 _x38 h17 h12 h11
theorem c17804 (_x34 : p true 2 4) (_x27 : p true 0 6) (_x42 : p true 5 6) (_x22 : ¬ p true 0 1) (_x24 : p true 0 3) (_x25 : p true 0 4) (_x41 : p true 4 6) (_x38 : p true 3 5) (_x23 : ¬ p true 0 2) (_x29 : ¬ p true 1 3) (_x36 : ¬ p true 2 6) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p true 1 6 := fun t => c573 h _x25 _x24 _x38 _x31 t _x41
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c17798 h _x24 t h0 _x22 _x27 _x34 _x41 _x38 _x23 _x29 _x36 _x31)
  exact c707 h _x27 _x25 _x34 h1 _x38 _x42
theorem c17805 (_x18 : ¬ p false 3 6) (_x3 : ¬ p false 0 3) (_x20 : ¬ p false 4 6) (_x38 : p true 3 5) (_x1 : p false 0 1) (_x14 : p false 2 5) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h2 : ¬ p true 0 2 := fun t => c17782 h t _x36 _x19 _x31
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h2)
  have h4 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h4)
  have h6 : ¬ p true 3 4 := fun t => c17801 h t _x20 _x38 _x1 _x14 _x36 _x19 _x31
  have h7 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h6)
  have h8 : ¬ p false 0 4 := fun t => c13069 h h1 h0 t _x1 h5 _x14 h7 h3
  have h9 : p true 0 4 := Classical.byContradiction (fun t => c4 h h8 t)
  have h10 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h11 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h12 : ¬ p true 1 6 := fun t => c573 h h9 h11 _x38 _x31 t h10
  have h13 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h14 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h15 : ¬ p true 0 1 := fun t => c529 h h9 t _x31 _x38 h14 h10
  have h16 : ¬ p false 5 6 := fun t => c17802 h t _x18 _x3 _x20 _x38 _x1 _x14 _x36 _x19 _x31
  have h17 : p true 5 6 := Classical.byContradiction (fun t => c21 h h16 t)
  have h18 : ¬ p true 1 4 := fun t => c585 h h9 h11 h14 h17 _x31 t
  have h19 : p false 2 4 := Classical.byContradiction (fun t => c17803 h t h18 h17 h15 _x18 h12 _x3 h7 _x20 _x38 _x1 _x14 h2 h4 _x36 _x19)
  have h20 : ¬ p false 0 6 := fun t => c158 h t _x1 h5 h7 h19 h1
  have h21 : p true 0 6 := Classical.byContradiction (fun t => c6 h h20 t)
  have h22 : ¬ p true 2 4 := fun t => c17804 h t h21 h17 h15 h11 h9 h10 _x38 h2 h4 _x36 _x31
  have h23 : p true 2 3 := Classical.byContradiction (fun t => c13795 h _x36 h22 h18 h14 t h10 h15 h9 _x38 h12 h4)
  have h24 : p true 2 5 := Classical.byContradiction (fun t => c1203 h h15 h4 h18 h12 h2 h22 t _x36)
  exact c675 h h21 h11 h23 h24 h13 h10
theorem c17806 (_x3 : ¬ p false 0 3) (_x20 : ¬ p false 4 6) (_x38 : p true 3 5) (_x1 : p false 0 1) (_x14 : p false 2 5) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h2 : ¬ p true 0 2 := fun t => c17782 h t _x36 _x19 _x31
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h2)
  have h4 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h4)
  have h6 : ¬ p true 3 4 := fun t => c17801 h t _x20 _x38 _x1 _x14 _x36 _x19 _x31
  have h7 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h6)
  have h8 : ¬ p false 0 4 := fun t => c13069 h h1 h0 t _x1 h5 _x14 h7 h3
  have h9 : p true 0 4 := Classical.byContradiction (fun t => c4 h h8 t)
  have h10 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h11 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h12 : ¬ p true 1 6 := fun t => c573 h h9 h11 _x38 _x31 t h10
  have h13 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h12)
  have h14 : p false 3 6 := Classical.byContradiction (fun t => c17805 h t _x3 _x20 _x38 _x1 _x14 _x36 _x19 _x31)
  have h15 : ¬ p false 0 5 := fun t => c282 h t _x1 h5 h14 h1 _x14
  have h16 : ¬ p false 5 6 := fun t => c284 h h3 _x1 h5 h14 t _x14
  have h17 : ¬ p false 3 5 := fun t => c304 h h3 _x1 h13 h14 t _x14
  have h18 : ¬ p false 1 4 := fun t => c172 h h3 _x1 t h7 h14 h1
  have h19 : ¬ p false 2 4 := fun t => c184 h h3 _x1 h13 h14 h7 t
  have h20 : p false 1 5 := Classical.byContradiction (fun t => c17799 h h19 t h8 h17 h16 h15 h14 _x20 _x1 h3 h1)
  have h21 : p true 1 4 := Classical.byContradiction (fun t => c9 h h18 t)
  have h22 : ¬ p false 0 6 := fun t => c330 h t h3 _x14 h20 h5 h14
  have h23 : ¬ p true 0 6 := fun t => c571 h t h11 _x38 _x31 h21 h10
  exact c6 h h22 h23
theorem c17807 (_x24 : p true 0 3) (_x27 : p true 0 6) (_x3 : p false 0 3) (_x25 : p true 0 4) (_x16 : p false 3 4) (_x41 : p true 4 6) (_x38 : p true 3 5) (_x2 : p false 0 2) (_x15 : p false 2 6) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p true 1 6 := fun t => c573 h _x25 _x24 _x38 _x31 t _x41
  have h1 : ¬ p true 1 4 := fun t => c571 h _x27 _x24 _x38 _x31 t _x41
  have h2 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h0)
  have h3 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h1)
  exact c220 h _x3 _x2 _x15 h2 h3 _x16
theorem c17808 (_x11 : p false 1 6) (_x27 : p true 0 6) (_x21 : ¬ p false 5 6) (_x3 : p false 0 3) (_x16 : p false 3 4) (_x20 : ¬ p false 4 6) (_x38 : p true 3 5) (_x1 : p false 0 1) (_x14 : p false 2 5) (_x2 : p false 0 2) (_x8 : p false 1 3) (_x15 : p false 2 6) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 0 4 := fun t => c13069 h _x15 h0 t _x1 _x8 _x14 _x16 _x2
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h3 : ¬ p false 3 5 := fun t => c300 h _x3 _x1 _x11 _x15 _x14 t
  have h4 : ¬ p false 0 5 := fun t => c352 h t _x3 _x8 _x11 _x15 _x14
  have h5 : ¬ p false 2 4 := fun t => c180 h _x3 _x1 _x11 _x15 t _x16
  have h6 : ¬ p false 1 4 := fun t => c220 h _x3 _x2 _x15 _x11 t _x16
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c9 h h6 t)
  have h8 : p false 1 5 := Classical.byContradiction (fun t => c1779 h h1 h6 h5 _x20 h4 t h3 _x21)
  have h9 : ¬ p true 3 6 := fun t => c17784 h h7 t _x27 h2 _x38 _x2 _x31
  have h10 : ¬ p false 3 6 := fun t => c288 h _x3 _x1 h8 _x14 _x15 t
  exact c18 h h10 h9
theorem c17809 (_x34 : p true 2 4) (_x39 : ¬ p true 3 6) (_x32 : p true 1 6) (_x24 : ¬ p true 0 3) (_x27 : p true 0 6) (_x42 : p true 5 6) (_x25 : p true 0 4) (_x37 : ¬ p true 3 4) (_x23 : ¬ p true 0 2) (_x29 : ¬ p true 1 3) (_x36 : ¬ p true 2 6) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p true 1 2 := fun t => c475 h _x27 _x25 _x34 t _x31 _x42
  have h1 : ¬ p true 2 5 := fun t => c479 h _x27 _x25 _x34 t _x31 _x32
  exact c1450 h _x23 h0 h1 _x36 _x24 _x29 _x37 _x39
theorem c17810 (_x30 : p true 1 4) (_x32 : p true 1 6) (_x24 : ¬ p true 0 3) (_x27 : p true 0 6) (_x42 : p true 5 6) (_x37 : ¬ p true 3 4) (_x41 : p true 4 6) (_x38 : p true 3 5) (_x1 : p false 0 1) (_x14 : p false 2 5) (_x23 : ¬ p true 0 2) (_x29 : ¬ p true 1 3) (_x36 : ¬ p true 2 6) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h5 : ¬ p false 0 4 := fun t => c13069 h h1 h0 t _x1 h3 _x14 h4 h2
  have h6 : p true 0 4 := Classical.byContradiction (fun t => c4 h h5 t)
  have h7 : ¬ p true 3 6 := fun t => c17784 h _x30 t _x27 _x41 _x38 h2 _x31
  have h8 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h7)
  have h9 : ¬ p false 0 5 := fun t => c282 h t _x1 h3 h8 h1 _x14
  have h10 : p true 0 5 := Classical.byContradiction (fun t => c5 h h9 t)
  have h11 : ¬ p true 2 4 := fun t => c17809 h t h7 _x32 _x24 _x27 _x42 h6 _x37 _x23 _x29 _x36 _x31
  have h12 : p true 2 5 := Classical.byContradiction (fun t => c13491 h _x23 _x36 t _x30 _x24 h11 h6 h10 _x32 _x37 _x29)
  have h13 : p true 1 2 := Classical.byContradiction (fun t => c1455 h _x23 t h11 _x36 _x24 _x29 _x37 h7)
  exact c495 h _x27 h10 h12 h13 _x30 _x41
theorem c17811 (_x6 : ¬ p false 0 6) (_x21 : ¬ p false 5 6) (_x20 : ¬ p false 4 6) (_x38 : p true 3 5) (_x1 : p false 0 1) (_x14 : p false 2 5) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h2 : p false 0 3 := Classical.byContradiction (fun t => c17806 h t _x20 _x38 _x1 _x14 _x36 _x19 _x31)
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h4 : ¬ p true 0 2 := fun t => c17782 h t _x36 _x19 _x31
  have h5 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h4)
  have h6 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h6)
  have h8 : ¬ p true 3 4 := fun t => c17801 h t _x20 _x38 _x1 _x14 _x36 _x19 _x31
  have h9 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h8)
  have h10 : ¬ p false 0 4 := fun t => c13069 h h3 h0 t _x1 h7 _x14 h9 h5
  have h11 : p true 0 4 := Classical.byContradiction (fun t => c4 h h10 t)
  have h12 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h13 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h14 : ¬ p true 0 3 := fun t => c17807 h t h13 h2 h11 h9 h12 _x38 h5 h3 _x31
  have h15 : ¬ p false 1 6 := fun t => c17808 h t h13 _x21 h2 h9 _x20 _x38 _x1 _x14 h5 h7 h3 _x31
  have h16 : p true 1 6 := Classical.byContradiction (fun t => c11 h h15 t)
  have h17 : ¬ p true 1 4 := fun t => c17810 h t h16 h14 h13 h1 h8 h12 _x38 _x1 _x14 h4 h6 _x36 _x31
  have h18 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h17)
  have h19 : ¬ p false 0 5 := fun t => c122 h t h2 h9 h18 h0 _x14
  have h20 : ¬ p false 3 6 := fun t => c172 h h5 _x1 h18 h9 t h3
  have h21 : ¬ p false 1 5 := fun t => c100 h h2 h5 _x14 t h18 h9
  have h22 : ¬ p false 3 5 := fun t => c52 h h5 _x1 h18 h9 t _x14
  exact c1874 h h19 h21 h22 _x19 _x6 h15 h20 _x20
theorem c17812 (_x21 : ¬ p false 5 6) (_x20 : ¬ p false 4 6) (_x38 : p true 3 5) (_x1 : p false 0 1) (_x14 : p false 2 5) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 0 3 := Classical.byContradiction (fun t => c17806 h t _x20 _x38 _x1 _x14 _x36 _x19 _x31)
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h3 : ¬ p true 0 2 := fun t => c17782 h t _x36 _x19 _x31
  have h4 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h3)
  have h5 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h5)
  have h7 : ¬ p true 3 4 := fun t => c17801 h t _x20 _x38 _x1 _x14 _x36 _x19 _x31
  have h8 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h7)
  have h9 : ¬ p false 0 4 := fun t => c13069 h h2 h0 t _x1 h6 _x14 h8 h4
  have h10 : p true 0 4 := Classical.byContradiction (fun t => c4 h h9 t)
  have h11 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h12 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h13 : p false 0 6 := Classical.byContradiction (fun t => c17811 h t _x21 _x20 _x38 _x1 _x14 _x36 _x19 _x31)
  have h14 : ¬ p false 3 5 := fun t => c278 h h13 _x1 h6 t _x14 h2
  have h15 : ¬ p false 2 4 := fun t => c158 h h13 _x1 h6 h8 t h2
  have h16 : ¬ p false 1 5 := fun t => c350 h h13 h1 h6 t _x14 h2
  have h17 : ¬ p false 1 4 := fun t => c242 h h13 h1 h8 t h0 h2
  have h18 : p true 2 4 := Classical.byContradiction (fun t => c13 h h15 t)
  have h19 : p false 0 5 := Classical.byContradiction (fun t => c1779 h h9 h17 h15 _x20 t h16 h14 _x21)
  have h20 : p true 1 4 := Classical.byContradiction (fun t => c9 h h17 t)
  have h21 : ¬ p false 3 6 := fun t => c282 h h19 _x1 h6 t h2 _x14
  have h22 : ¬ p false 1 6 := fun t => c352 h h19 h1 h6 t h2 _x14
  have h23 : p true 3 6 := Classical.byContradiction (fun t => c18 h h21 t)
  have h24 : p true 1 6 := Classical.byContradiction (fun t => c11 h h22 t)
  have h25 : ¬ p true 0 1 := fun t => c529 h h10 t _x31 _x38 h23 h11
  have h26 : ¬ p true 0 3 := fun t => c585 h h10 t h23 h12 _x31 h20
  have h27 : ¬ p true 0 6 := fun t => c17784 h h20 h23 t h11 _x38 h4 _x31
  have h28 : ¬ p true 1 2 := fun t => c763 h _x31 t h18 h11 h23 _x38
  have h29 : ¬ p true 2 5 := fun t => c831 h h24 h20 h18 t _x38 h23
  have h30 : ¬ p true 2 3 := fun t => c829 h _x31 h20 h18 t h23 h12
  have h31 : ¬ p true 0 5 := fun t => c593 h t h10 h20 h24 h23 _x38
  exact c949 h h25 h26 h31 h27 h28 h30 h29 _x36
theorem c17813 (_x20 : ¬ p false 4 6) (_x38 : p true 3 5) (_x1 : p false 0 1) (_x14 : p false 2 5) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 0 2 := fun t => c17782 h t _x36 _x19 _x31
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h1)
  have h3 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h3)
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h6 : p false 0 3 := Classical.byContradiction (fun t => c17806 h t _x20 _x38 _x1 _x14 _x36 _x19 _x31)
  have h7 : p false 5 6 := Classical.byContradiction (fun t => c17812 h t _x20 _x38 _x1 _x14 _x36 _x19 _x31)
  have h8 : ¬ p false 3 5 := fun t => c280 h h2 _x1 h4 t h7 h5
  have h9 : ¬ p false 0 6 := fun t => c346 h t h6 h4 h0 _x14 h7
  have h10 : ¬ p false 3 6 := fun t => c284 h h2 _x1 h4 t h7 _x14
  have h11 : ¬ p false 1 6 := fun t => c336 h h6 h2 _x14 h7 t h4
  have h12 : ¬ p false 0 5 := fun t => c348 h t h6 h4 h0 h5 h7
  have h13 : ¬ p false 1 5 := fun t => c344 h h6 h2 h5 h7 t h4
  exact c1874 h h12 h13 h8 _x19 h9 h11 h10 _x20
theorem c17814 (_x27 : p true 0 6) (_x3 : p false 0 3) (_x20 : p false 4 6) (_x38 : p true 3 5) (_x1 : p false 0 1) (_x14 : p false 2 5) (_x2 : p false 0 2) (_x8 : p false 1 3) (_x15 : p false 2 6) (_x40 : p true 4 5) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p false 1 4 := fun t => c224 h _x3 _x2 _x15 _x20 t _x8
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c9 h h0 t)
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c17407 h t _x3 _x2)
  have h3 : ¬ p false 0 4 := fun t => c4881 h t _x3 _x1 _x2
  have h4 : ¬ p false 3 4 := fun t => c160 h _x2 _x1 _x8 t _x20 _x15
  have h5 : p true 3 4 := Classical.byContradiction (fun t => c16 h h4 t)
  have h6 : ¬ p true 1 6 := fun t => c17785 h t _x27 h5 _x38 _x2 _x40 _x31
  have h7 : ¬ p true 3 6 := fun t => c591 h _x27 h2 h1 _x31 _x38 t
  have h8 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h6)
  have h9 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h7)
  have h10 : ¬ p false 2 4 := fun t => c216 h _x3 _x2 t _x20 h8 _x8
  have h11 : ¬ p false 3 5 := fun t => c300 h _x3 _x1 h8 _x15 _x14 t
  have h12 : ¬ p false 0 5 := fun t => c352 h t _x3 _x8 h8 _x15 _x14
  have h13 : ¬ p false 5 6 := fun t => c336 h _x3 _x2 _x14 t h8 _x8
  have h14 : ¬ p false 1 5 := fun t => c288 h _x3 _x1 t _x14 _x15 h9
  exact c1784 h h3 h0 h10 h4 h12 h14 h11 h13
theorem c17815 (_x3 : p false 0 3) (_x20 : p false 4 6) (_x38 : p true 3 5) (_x1 : p false 0 1) (_x14 : p false 2 5) (_x2 : p false 0 2) (_x8 : p false 1 3) (_x36 : ¬ p true 2 6) (_x40 : p true 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h2 : ¬ p false 3 4 := fun t => c160 h _x2 _x1 _x8 t _x20 h1
  have h3 : p true 3 4 := Classical.byContradiction (fun t => c16 h h2 t)
  have h4 : ¬ p false 0 4 := fun t => c4881 h t _x3 _x1 _x2
  have h5 : p true 0 4 := Classical.byContradiction (fun t => c17407 h t _x3 _x2)
  have h6 : ¬ p false 1 4 := fun t => c224 h _x3 _x2 h1 _x20 t _x8
  have h7 : ¬ p true 0 6 := fun t => c17814 h t _x3 _x20 _x38 _x1 _x14 _x2 _x8 h1 _x40 _x31
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h7)
  have h9 : ¬ p false 3 5 := fun t => c278 h h8 _x1 _x8 t _x14 h1
  have h10 : ¬ p false 5 6 := fun t => c346 h h8 _x3 _x8 h0 _x14 t
  have h11 : ¬ p false 1 5 := fun t => c350 h h8 _x3 _x8 t _x14 h1
  have h12 : ¬ p false 2 4 := fun t => c226 h h8 _x3 _x8 h0 t _x20
  have h13 : p false 0 5 := Classical.byContradiction (fun t => c13320 h h10 h11 t h4 h8 h0 h12 _x2 h6 h9)
  have h14 : p true 2 4 := Classical.byContradiction (fun t => c13 h h12 t)
  have h15 : ¬ p false 3 6 := fun t => c282 h h13 _x1 _x8 t h1 _x14
  have h16 : ¬ p false 1 6 := fun t => c352 h h13 _x3 _x8 t h1 _x14
  have h17 : p true 3 6 := Classical.byContradiction (fun t => c18 h h15 t)
  have h18 : p true 1 6 := Classical.byContradiction (fun t => c11 h h16 t)
  have h19 : ¬ p true 2 5 := fun t => c853 h h18 _x31 t h14 h3 h17
  exact c13388 h h5 h17 _x38 _x40 h7 h3 _x31 h14 h18 h19 _x36
theorem c17816 (_x18 : ¬ p false 3 6) (_x21 : ¬ p false 5 6) (_x32 : p true 1 6) (_x38 : p true 3 5) (_x1 : p false 0 1) (_x14 : p false 2 5) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h2 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h2)
  have h4 : ¬ p true 0 2 := fun t => c17782 h t _x36 _x19 _x31
  have h5 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h4)
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c17813 h t _x38 _x1 _x14 _x36 _x19 _x31)
  have h7 : ¬ p false 0 3 := fun t => c17815 h t h6 _x38 _x1 _x14 h5 h3 _x36 h1 _x31
  have h8 : p true 0 3 := Classical.byContradiction (fun t => c3 h h7 t)
  have h9 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h10 : ¬ p false 3 4 := fun t => c160 h h5 _x1 h3 t h6 h9
  have h11 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h12 : ¬ p true 0 4 := fun t => c581 h t h8 h11 _x32 _x31 h1
  have h13 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h12)
  have h14 : ¬ p false 2 3 := fun t => c17592 h h13 t h6 h3 h9
  have h15 : ¬ p false 1 5 := fun t => c408 h h13 _x1 t _x14 h9 h6
  have h16 : p true 2 3 := Classical.byContradiction (fun t => c12 h h14 t)
  have h17 : p false 0 5 := Classical.byContradiction (fun t => c1669 h h7 h14 h10 _x18 t h15 _x19 _x21)
  have h18 : ¬ p true 2 4 := fun t => c859 h _x32 _x31 h1 t h16 h11
  exact c17459 h h0 _x14 h18 _x38 h11 h13 h17 h3 _x36 h1 _x31
theorem c17817 (_x21 : ¬ p false 5 6) (_x32 : p true 1 6) (_x6 : p false 0 6) (_x38 : p true 3 5) (_x1 : p false 0 1) (_x14 : p false 2 5) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h2 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h2)
  have h4 : ¬ p true 0 2 := fun t => c17782 h t _x36 _x19 _x31
  have h5 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h4)
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c17813 h t _x38 _x1 _x14 _x36 _x19 _x31)
  have h7 : ¬ p false 0 3 := fun t => c17815 h t h6 _x38 _x1 _x14 h5 h3 _x36 h1 _x31
  have h8 : p true 0 3 := Classical.byContradiction (fun t => c3 h h7 t)
  have h9 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h10 : ¬ p false 3 4 := fun t => c160 h h5 _x1 h3 t h6 h9
  have h11 : p true 3 4 := Classical.byContradiction (fun t => c16 h h10 t)
  have h12 : ¬ p true 0 6 := fun t => c567 h t h8 h11 h1 _x31 _x32
  have h13 : ¬ p false 3 5 := fun t => c278 h _x6 _x1 h3 t _x14 h9
  have h14 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h15 : ¬ p true 0 1 := fun t => c549 h h8 t _x32 h14 h1 h11
  have h16 : p false 3 6 := Classical.byContradiction (fun t => c17816 h t _x21 _x32 _x38 _x1 _x14 _x36 _x19 _x31)
  have h17 : ¬ p false 0 5 := fun t => c282 h t _x1 h3 h16 h9 _x14
  have h18 : ¬ p false 1 5 := fun t => c330 h _x6 h5 _x14 t h3 h16
  have h19 : ¬ p false 0 4 := fun t => c192 h t h5 h0 h3 h16 h6
  have h20 : ¬ p true 1 2 := fun t => c15427 h h5 h16 h18 h13 _x14 _x1 h9 h6 h11 h3 t
  have h21 : p true 0 5 := Classical.byContradiction (fun t => c5 h h17 t)
  have h22 : p true 0 4 := Classical.byContradiction (fun t => c4 h h19 t)
  have h23 : ¬ p true 4 6 := fun t => c569 h h21 h8 h11 t _x32 _x31
  have h24 : ¬ p true 1 4 := fun t => c565 h h21 h8 h11 t _x32 h14
  have h25 : ¬ p true 3 6 := fun t => c581 h h22 h8 t _x32 _x31 h1
  exact c1411 h h15 h20 h2 h24 h12 _x36 h25 h23
theorem c17818 (_x32 : p true 1 6) (_x6 : p false 0 6) (_x38 : p true 3 5) (_x1 : p false 0 1) (_x14 : p false 2 5) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h2 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h2)
  have h4 : ¬ p true 0 2 := fun t => c17782 h t _x36 _x19 _x31
  have h5 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h4)
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c17813 h t _x38 _x1 _x14 _x36 _x19 _x31)
  have h7 : ¬ p false 0 3 := fun t => c17815 h t h6 _x38 _x1 _x14 h5 h3 _x36 h1 _x31
  have h8 : p true 0 3 := Classical.byContradiction (fun t => c3 h h7 t)
  have h9 : p false 5 6 := Classical.byContradiction (fun t => c17817 h t _x32 _x6 _x38 _x1 _x14 _x36 _x19 _x31)
  have h10 : ¬ p false 0 4 := fun t => c388 h t _x1 h0 _x14 h9 h6
  have h11 : ¬ p false 3 6 := fun t => c284 h h5 _x1 h3 t h9 _x14
  have h12 : p true 0 4 := Classical.byContradiction (fun t => c4 h h10 t)
  have h13 : p true 3 6 := Classical.byContradiction (fun t => c18 h h11 t)
  exact c581 h h12 h8 h13 _x32 _x31 h1
theorem c17819 (_x21 : p false 5 6) (_x6 : p false 0 6) (_x38 : p true 3 5) (_x1 : p false 0 1) (_x14 : p false 2 5) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 1 6 := fun t => c17818 h t _x6 _x38 _x1 _x14 _x36 _x19 _x31
  have h2 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h1)
  have h3 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h3)
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h6 : ¬ p false 3 5 := fun t => c278 h _x6 _x1 h4 t _x14 h5
  have h7 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h8 : ¬ p true 0 2 := fun t => c17782 h t _x36 _x19 _x31
  have h9 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h8)
  have h10 : p false 4 6 := Classical.byContradiction (fun t => c17813 h t _x38 _x1 _x14 _x36 _x19 _x31)
  have h11 : ¬ p false 0 3 := fun t => c17815 h t h10 _x38 _x1 _x14 h9 h4 _x36 h7 _x31
  have h12 : p true 0 3 := Classical.byContradiction (fun t => c3 h h11 t)
  have h13 : ¬ p false 0 4 := fun t => c388 h t _x1 h0 _x14 _x21 h10
  have h14 : ¬ p false 1 4 := fun t => c404 h h9 _x1 t h10 _x21 _x14
  have h15 : ¬ p false 3 6 := fun t => c284 h h9 _x1 h4 t _x21 _x14
  have h16 : ¬ p false 2 3 := fun t => c274 h _x6 _x1 h4 t _x14 _x21
  have h17 : p true 0 4 := Classical.byContradiction (fun t => c4 h h13 t)
  have h18 : p true 1 4 := Classical.byContradiction (fun t => c9 h h14 t)
  have h19 : p true 3 6 := Classical.byContradiction (fun t => c18 h h15 t)
  have h20 : p true 2 3 := Classical.byContradiction (fun t => c12 h h16 t)
  have h21 : p false 2 4 := Classical.byContradiction (fun t => c1621 h h11 h16 h6 h15 h13 h14 t _x19)
  have h22 : ¬ p true 5 6 := fun t => c585 h h17 h12 h19 t _x31 h18
  have h23 : ¬ p true 2 5 := fun t => c121 h h17 h12 h20 t _x31 h18
  have h24 : ¬ p true 0 6 := fun t => c591 h t h17 h18 _x31 _x38 h19
  have h25 : ¬ p true 1 2 := fun t => c117 h h17 h12 h20 t _x31 h7
  have h26 : ¬ p true 2 4 := fun t => c6178 h h21 h12 h2 _x21 t h10 h18 _x1 _x14 h20 h9
  have h27 : ¬ p false 0 5 := fun t => c384 h t _x1 h0 h21 h10 _x21
  have h28 : p true 4 6 := Classical.byContradiction (fun t => c1599 h h8 h25 h26 h23 h24 h1 t h22)
  have h29 : p true 0 5 := Classical.byContradiction (fun t => c5 h h27 t)
  exact c583 h h29 h12 h19 h28 h18 _x31
theorem c17820 (_x9 : p false 1 4) (_x18 : ¬ p false 3 6) (_x21 : ¬ p false 5 6) (_x6 : p false 0 6) (_x3 : ¬ p false 0 3) (_x16 : ¬ p false 3 4) (_x20 : p false 4 6) (_x1 : p false 0 1) (_x14 : p false 2 5) (_x2 : p false 0 2) (_x15 : p false 2 6) (_x19 : ¬ p false 4 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 0 5 := fun t => c402 h t _x1 _x9 _x20 _x15 _x14
  have h2 : ¬ p false 1 5 := fun t => c450 h _x6 _x2 _x14 t _x9 _x20
  have h3 : ¬ p false 2 3 := fun t => c13311 h _x9 _x6 h0 _x14 _x20 t _x2
  exact c1669 h _x3 h3 _x16 _x18 h1 h2 _x19 _x21
theorem c17821 (_x18 : ¬ p false 3 6) (_x6 : p false 0 6) (_x38 : p true 3 5) (_x1 : p false 0 1) (_x14 : p false 2 5) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 5 6 := fun t => c17819 h t _x6 _x38 _x1 _x14 _x36 _x19 _x31
  have h2 : p true 5 6 := Classical.byContradiction (fun t => c21 h h1 t)
  have h3 : ¬ p true 1 6 := fun t => c17818 h t _x6 _x38 _x1 _x14 _x36 _x19 _x31
  have h4 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h3)
  have h5 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h6 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h6)
  have h8 : ¬ p true 0 2 := fun t => c17782 h t _x36 _x19 _x31
  have h9 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h8)
  have h10 : p false 4 6 := Classical.byContradiction (fun t => c17813 h t _x38 _x1 _x14 _x36 _x19 _x31)
  have h11 : ¬ p false 0 3 := fun t => c17815 h t h10 _x38 _x1 _x14 h9 h7 _x36 h5 _x31
  have h12 : p true 0 3 := Classical.byContradiction (fun t => c3 h h11 t)
  have h13 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h14 : ¬ p false 3 4 := fun t => c160 h h9 _x1 h7 t h10 h13
  have h15 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h16 : ¬ p false 1 4 := fun t => c17820 h t _x18 h1 _x6 h11 h14 h10 _x1 _x14 h9 h13 _x19
  have h17 : p true 1 4 := Classical.byContradiction (fun t => c9 h h16 t)
  have h18 : ¬ p true 0 4 := fun t => c585 h t h12 h15 h2 _x31 h17
  have h19 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h18)
  have h20 : ¬ p false 0 5 := fun t => c486 h t h19 h10 h4 h0 _x14
  have h21 : ¬ p false 2 3 := fun t => c17592 h h19 t h10 h7 h13
  have h22 : ¬ p false 1 5 := fun t => c408 h h19 _x1 t _x14 h13 h10
  exact c1669 h h11 h21 h14 _x18 h20 h22 _x19 h1
theorem c17822 (_x6 : p false 0 6) (_x38 : p true 3 5) (_x1 : p false 0 1) (_x14 : p false 2 5) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h2 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h2)
  have h4 : ¬ p true 0 2 := fun t => c17782 h t _x36 _x19 _x31
  have h5 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h4)
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c17813 h t _x38 _x1 _x14 _x36 _x19 _x31)
  have h7 : ¬ p false 0 3 := fun t => c17815 h t h6 _x38 _x1 _x14 h5 h3 _x36 h1 _x31
  have h8 : p true 0 3 := Classical.byContradiction (fun t => c3 h h7 t)
  have h9 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h10 : ¬ p false 3 4 := fun t => c160 h h5 _x1 h3 t h6 h9
  have h11 : p true 3 4 := Classical.byContradiction (fun t => c16 h h10 t)
  have h12 : ¬ p false 3 5 := fun t => c278 h _x6 _x1 h3 t _x14 h9
  have h13 : ¬ p false 5 6 := fun t => c17819 h t _x6 _x38 _x1 _x14 _x36 _x19 _x31
  have h14 : p true 5 6 := Classical.byContradiction (fun t => c21 h h13 t)
  have h15 : p false 3 6 := Classical.byContradiction (fun t => c17821 h t _x6 _x38 _x1 _x14 _x36 _x19 _x31)
  have h16 : ¬ p false 0 5 := fun t => c282 h t _x1 h3 h15 h9 _x14
  have h17 : ¬ p false 1 5 := fun t => c330 h _x6 h5 _x14 t h3 h15
  have h18 : ¬ p false 2 4 := fun t => c164 h h5 _x1 h3 h15 h6 t
  have h19 : ¬ p false 0 4 := fun t => c192 h t h5 h0 h3 h15 h6
  have h20 : ¬ p true 1 2 := fun t => c15427 h h5 h15 h17 h12 _x14 _x1 h9 h6 h11 h3 t
  have h21 : p true 0 5 := Classical.byContradiction (fun t => c5 h h16 t)
  have h22 : p false 1 4 := Classical.byContradiction (fun t => c13320 h h13 h17 h16 h19 _x6 h0 h18 h5 t h12)
  have h23 : p true 2 4 := Classical.byContradiction (fun t => c13 h h18 t)
  have h24 : p true 0 4 := Classical.byContradiction (fun t => c4 h h19 t)
  have h25 : ¬ p false 2 3 := fun t => c13311 h h22 _x6 h0 _x14 h6 t h5
  have h26 : p true 2 3 := Classical.byContradiction (fun t => c12 h h25 t)
  have h27 : ¬ p true 3 6 := fun t => c709 h h21 h24 h23 h26 t h14
  have h28 : ¬ p true 0 6 := fun t => c707 h t h24 h23 h26 _x38 h14
  have h29 : ¬ p true 4 6 := fun t => c673 h h21 h8 h26 h23 t h14
  have h30 : ¬ p true 1 4 := fun t => c119 h h21 h8 h26 h23 t _x31
  have h31 : ¬ p true 0 1 := fun t => c67 h h8 t _x31 h1 h23 h26
  exact c1411 h h31 h20 h2 h30 h28 _x36 h27 h29
theorem c17823 (_x18 : p false 3 6) (_x9 : p false 1 4) (_x42 : p true 5 6) (_x27 : p true 0 6) (_x20 : p false 4 6) (_x38 : p true 3 5) (_x1 : p false 0 1) (_x2 : p false 0 2) (_x8 : p false 1 3) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 2 4 := fun t => c164 h _x2 _x1 _x8 _x18 _x20 t
  have h2 : ¬ p false 0 4 := fun t => c192 h t _x2 h0 _x8 _x18 _x20
  have h3 : ¬ p false 2 3 := fun t => c176 h _x2 _x1 _x9 _x20 _x18 t
  have h4 : p true 2 4 := Classical.byContradiction (fun t => c13 h h1 t)
  have h5 : p true 0 4 := Classical.byContradiction (fun t => c4 h h2 t)
  have h6 : p true 2 3 := Classical.byContradiction (fun t => c12 h h3 t)
  exact c707 h _x27 h5 h4 h6 _x38 _x42
theorem c17824 (_x12 : ¬ p false 2 3) (_x22 : ¬ p true 0 1) (_x18 : ¬ p false 3 6) (_x30 : ¬ p true 1 4) (_x21 : ¬ p false 5 6) (_x32 : ¬ p true 1 6) (_x27 : p true 0 6) (_x3 : ¬ p false 0 3) (_x16 : ¬ p false 3 4) (_x20 : p false 4 6) (_x1 : p false 0 1) (_x14 : p false 2 5) (_x29 : ¬ p true 1 3) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) : False := by
  have h0 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h2 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h3 : ¬ p false 0 5 := fun t => c402 h t _x1 h2 _x20 h1 _x14
  have h4 : p true 0 5 := Classical.byContradiction (fun t => c5 h h3 t)
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h6 : ¬ p false 3 5 := fun t => c812 h h2 h5 t _x14 h1 _x20
  have h7 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h8 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h9 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h10 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h11 : p false 1 5 := Classical.byContradiction (fun t => c1669 h _x3 _x12 _x16 _x18 h3 t _x19 _x21)
  have h12 : ¬ p true 2 4 := fun t => c739 h _x27 h4 h9 t h10 h0
  have h13 : ¬ p false 0 4 := fun t => c408 h t _x1 h11 _x14 h1 _x20
  have h14 : ¬ p true 0 4 := fun t => c14689 h _x27 h11 _x32 h10 _x20 h6 _x22 h7 _x36 h1 h12 t _x30 h8 _x29
  exact c4 h h13 h14
theorem c17825 (_x34 : ¬ p true 2 4) (_x25 : p true 0 4) (_x22 : ¬ p true 0 1) (_x30 : ¬ p true 1 4) (_x42 : p true 5 6) (_x32 : ¬ p true 1 6) (_x27 : p true 0 6) (_x37 : p true 3 4) (_x23 : ¬ p true 0 2) (_x29 : ¬ p true 1 3) (_x36 : ¬ p true 2 6) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c1203 h _x22 _x29 _x30 _x32 _x23 _x34 t _x36)
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c1205 h _x22 _x29 _x30 _x32 _x23 t _x34 _x36)
  exact c715 h _x27 _x25 _x37 h1 h0 _x42
theorem c17826 (_x21 : ¬ p false 5 6) (_x38 : p true 3 5) (_x1 : p false 0 1) (_x14 : p false 2 5) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h1 : ¬ p true 0 2 := fun t => c17782 h t _x36 _x19 _x31
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h1)
  have h3 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h3)
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c17813 h t _x38 _x1 _x14 _x36 _x19 _x31)
  have h7 : ¬ p false 3 4 := fun t => c160 h h2 _x1 h4 t h6 h5
  have h8 : p true 3 4 := Classical.byContradiction (fun t => c16 h h7 t)
  have h9 : ¬ p false 0 6 := fun t => c17822 h t _x38 _x1 _x14 _x36 _x19 _x31
  have h10 : p true 0 6 := Classical.byContradiction (fun t => c6 h h9 t)
  have h11 : ¬ p true 1 6 := fun t => c17785 h t h10 h8 _x38 h2 h0 _x31
  have h12 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h11)
  have h13 : ¬ p false 0 3 := fun t => c17815 h t h6 _x38 _x1 _x14 h2 h4 _x36 h0 _x31
  have h14 : p true 0 3 := Classical.byContradiction (fun t => c3 h h13 t)
  have h15 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h16 : ¬ p true 1 4 := fun t => c563 h h10 h14 h8 t _x31 h15
  have h17 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h16)
  have h18 : ¬ p false 3 6 := fun t => c17823 h t h17 h15 h10 h6 _x38 _x1 h2 h4
  have h19 : p true 3 6 := Classical.byContradiction (fun t => c18 h h18 t)
  have h20 : ¬ p true 0 1 := fun t => c531 h h10 t _x31 h0 h8 h19
  have h21 : p false 2 3 := Classical.byContradiction (fun t => c17824 h t h20 h18 h16 _x21 h11 h10 h13 h7 h6 _x1 _x14 h3 _x36 _x19)
  have h22 : ¬ p false 0 4 := fun t => c204 h t h2 h21 h4 h12 h6
  have h23 : p true 0 4 := Classical.byContradiction (fun t => c4 h h22 t)
  have h24 : p true 2 4 := Classical.byContradiction (fun t => c17825 h t h23 h20 h16 h15 h11 h10 h8 h1 h3 _x36)
  have h25 : ¬ p true 2 3 := fun t => c707 h h10 h23 h24 t _x38 h15
  have h26 : ¬ p true 2 5 := fun t => c683 h h10 h14 h8 h24 t h15
  exact c1204 h h20 h3 h16 h11 h1 h25 h26 _x36
theorem c17827 (_x38 : p true 3 5) (_x1 : p false 0 1) (_x14 : p false 2 5) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 0 2 := fun t => c17782 h t _x36 _x19 _x31
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h1)
  have h3 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h3)
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c17813 h t _x38 _x1 _x14 _x36 _x19 _x31)
  have h6 : ¬ p false 0 6 := fun t => c17822 h t _x38 _x1 _x14 _x36 _x19 _x31
  have h7 : p true 0 6 := Classical.byContradiction (fun t => c6 h h6 t)
  have h8 : p false 5 6 := Classical.byContradiction (fun t => c17826 h t _x38 _x1 _x14 _x36 _x19 _x31)
  have h9 : ¬ p false 0 4 := fun t => c388 h t _x1 h0 _x14 h8 h5
  have h10 : ¬ p false 1 4 := fun t => c404 h h2 _x1 t h5 h8 _x14
  have h11 : ¬ p false 3 6 := fun t => c284 h h2 _x1 h4 t h8 _x14
  have h12 : p true 0 4 := Classical.byContradiction (fun t => c4 h h9 t)
  have h13 : p true 1 4 := Classical.byContradiction (fun t => c9 h h10 t)
  have h14 : p true 3 6 := Classical.byContradiction (fun t => c18 h h11 t)
  exact c591 h h7 h12 h13 _x31 _x38 h14
theorem c17828 (_x20 : p false 4 6) (_x39 : p true 3 6) (_x4 : ¬ p false 0 4) (_x30 : p true 1 4) (_x1 : p false 0 1) (_x14 : p false 2 5) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h0)
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h3 : ¬ p true 3 5 := fun t => c17827 h t _x1 _x14 _x36 _x19 _x31
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h3)
  have h5 : ¬ p false 0 6 := fun t => c278 h t _x1 h1 h4 _x14 h2
  have h6 : p true 0 6 := Classical.byContradiction (fun t => c6 h h5 t)
  have h7 : ¬ p true 0 2 := fun t => c17782 h t _x36 _x19 _x31
  have h8 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h7)
  have h9 : ¬ p false 5 6 := fun t => c280 h h8 _x1 h1 h4 t h2
  have h10 : ¬ p false 3 4 := fun t => c160 h h8 _x1 h1 t _x20 h2
  have h11 : ¬ p false 1 4 := fun t => c812 h t h1 h4 _x14 h2 _x20
  have h12 : p true 3 4 := Classical.byContradiction (fun t => c16 h h10 t)
  have h13 : ¬ p false 0 5 := fun t => c15007 h h2 h10 _x19 _x4 _x1 _x14 h9 h4 h8 t h11 h1
  have h14 : ¬ p true 0 5 := fun t => c613 h h6 t _x31 _x30 h12 _x39
  exact c5 h h13 h14
theorem c17829 (_x5 : p false 0 5) (_x9 : ¬ p false 1 4) (_x3 : p false 0 3) (_x4 : ¬ p false 0 4) (_x21 : ¬ p false 5 6) (_x17 : p false 3 5) (_x1 : p false 0 1) (_x14 : p false 2 5) (_x8 : p false 1 3) (_x15 : p false 2 6) (_x19 : ¬ p false 4 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 1 6 := fun t => c300 h _x3 _x1 t _x15 _x14 _x17
  have h2 : ¬ p false 0 6 := fun t => c278 h t _x1 _x8 _x17 _x14 _x15
  have h3 : ¬ p false 3 6 := fun t => c270 h _x5 _x1 h0 _x15 t _x17
  have h4 : ¬ p false 2 4 := fun t => c17535 h _x3 _x14 _x1 _x17 t _x4 _x5 _x8 _x15 _x19
  exact c1829 h _x4 _x9 h4 _x19 h2 h1 h3 _x21
theorem c17830 (_x34 : p true 2 4) (_x37 : ¬ p true 3 4) (_x32 : p true 1 6) (_x24 : ¬ p true 0 3) (_x25 : p true 0 4) (_x27 : p true 0 6) (_x42 : p true 5 6) (_x38 : ¬ p true 3 5) (_x23 : ¬ p true 0 2) (_x29 : ¬ p true 1 3) (_x36 : ¬ p true 2 6) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p true 1 2 := fun t => c475 h _x27 _x25 _x34 t _x31 _x42
  have h1 : ¬ p true 2 5 := fun t => c479 h _x27 _x25 _x34 t _x31 _x32
  exact c1451 h _x23 h0 h1 _x36 _x24 _x29 _x37 _x38
theorem c17831 (_x26 : p true 0 5) (_x41 : p true 4 6) (_x32 : p true 1 6) (_x39 : p true 3 6) (_x25 : p true 0 4) (_x30 : p true 1 4) (_x27 : p true 0 6) (_x42 : p true 5 6) (_x38 : ¬ p true 3 5) (_x23 : ¬ p true 0 2) (_x29 : ¬ p true 1 3) (_x36 : ¬ p true 2 6) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p true 0 3 := fun t => c585 h _x25 t _x39 _x42 _x31 _x30
  have h1 : ¬ p true 3 4 := fun t => c601 h _x26 _x25 t _x39 _x32 _x31
  have h2 : ¬ p true 2 4 := fun t => c17830 h t h1 _x32 h0 _x25 _x27 _x42 _x38 _x23 _x29 _x36 _x31
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c13491 h _x23 _x36 t _x30 h0 h2 _x25 _x26 _x32 h1 _x29)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c1456 h _x23 t h2 _x36 h0 _x29 h1 _x38)
  exact c495 h _x27 _x26 h3 h4 _x30 _x41
theorem c17832 (_x39 : p true 3 6) (_x4 : ¬ p false 0 4) (_x25 : p true 0 4) (_x30 : p true 1 4) (_x1 : p false 0 1) (_x14 : p false 2 5) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h1)
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h4 : ¬ p true 3 5 := fun t => c17827 h t _x1 _x14 _x36 _x19 _x31
  have h5 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h4)
  have h6 : ¬ p false 0 6 := fun t => c278 h t _x1 h2 h5 _x14 h3
  have h7 : p true 0 6 := Classical.byContradiction (fun t => c6 h h6 t)
  have h8 : ¬ p true 0 2 := fun t => c17782 h t _x36 _x19 _x31
  have h9 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h8)
  have h10 : ¬ p false 5 6 := fun t => c280 h h9 _x1 h2 h5 t h3
  have h11 : p true 5 6 := Classical.byContradiction (fun t => c21 h h10 t)
  have h12 : ¬ p true 0 3 := fun t => c585 h _x25 t _x39 h11 _x31 _x30
  have h13 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h12)
  have h14 : ¬ p false 1 6 := fun t => c300 h h13 _x1 t h3 _x14 h5
  have h15 : p true 1 6 := Classical.byContradiction (fun t => c11 h h14 t)
  have h16 : ¬ p false 4 6 := fun t => c17828 h t _x39 _x4 _x30 _x1 _x14 _x36 _x19 _x31
  have h17 : p true 4 6 := Classical.byContradiction (fun t => c20 h h16 t)
  have h18 : ¬ p true 0 5 := fun t => c17831 h t h17 h15 _x39 _x25 _x30 h7 h11 h4 h8 h1 _x36 _x31
  have h19 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h18)
  have h20 : ¬ p false 3 6 := fun t => c270 h h19 _x1 h0 h3 t h5
  have h21 : ¬ p false 2 4 := fun t => c17535 h h13 _x14 _x1 h5 t _x4 h19 h2 h3 _x19
  have h22 : p false 1 4 := Classical.byContradiction (fun t => c17829 h h19 t h13 _x4 h10 h5 _x1 _x14 h2 h3 _x19)
  have h23 : p false 3 4 := Classical.byContradiction (fun t => c1819 h _x4 h21 t _x19 h6 h14 h20 h10)
  exact c122 h h19 h13 h23 h22 h0 _x14
theorem c17834 (_x34 : p true 2 4) (_x24 : ¬ p true 0 3) (_x32 : p true 1 6) (_x39 : ¬ p true 3 6) (_x25 : p true 0 4) (_x27 : p true 0 6) (_x42 : p true 5 6) (_x38 : ¬ p true 3 5) (_x23 : ¬ p true 0 2) (_x29 : ¬ p true 1 3) (_x36 : ¬ p true 2 6) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p true 1 2 := fun t => c475 h _x27 _x25 _x34 t _x31 _x42
  have h1 : ¬ p true 2 5 := fun t => c479 h _x27 _x25 _x34 t _x31 _x32
  exact c1449 h _x23 h0 h1 _x36 _x24 _x29 _x38 _x39
theorem c17835 (_x24 : ¬ p true 0 3) (_x32 : p true 1 6) (_x39 : ¬ p true 3 6) (_x25 : p true 0 4) (_x30 : p true 1 4) (_x27 : p true 0 6) (_x42 : p true 5 6) (_x38 : ¬ p true 3 5) (_x23 : ¬ p true 0 2) (_x29 : ¬ p true 1 3) (_x36 : ¬ p true 2 6) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p true 2 4 := fun t => c17834 h t _x24 _x32 _x39 _x25 _x27 _x42 _x38 _x23 _x29 _x36 _x31
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c1444 h _x23 h0 t _x36 _x24 _x29 _x38 _x39)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c1454 h _x23 t h0 _x36 _x24 _x29 _x38 _x39)
  exact c467 h _x27 _x25 _x30 h2 h1 _x42
theorem c17836 (_x34 : ¬ p true 2 4) (_x37 : ¬ p true 3 4) (_x32 : p true 1 6) (_x39 : ¬ p true 3 6) (_x25 : p true 0 4) (_x27 : p true 0 6) (_x38 : ¬ p true 3 5) (_x23 : ¬ p true 0 2) (_x29 : ¬ p true 1 3) (_x36 : ¬ p true 2 6) (_x40 : p true 4 5) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c1452 h _x23 t _x34 _x36 _x29 _x37 _x38 _x39)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c1442 h _x23 _x34 t _x36 _x29 _x37 _x38 _x39)
  exact c485 h _x27 _x25 _x40 h1 h0 _x32
theorem c17837 (_x39 : ¬ p true 3 6) (_x25 : p true 0 4) (_x30 : p true 1 4) (_x38 : ¬ p true 3 5) (_x1 : p false 0 1) (_x14 : p false 2 5) (_x23 : ¬ p true 0 2) (_x29 : ¬ p true 1 3) (_x36 : ¬ p true 2 6) (_x40 : p true 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h3 : ¬ p false 0 6 := fun t => c278 h t _x1 h0 h2 _x14 h1
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c6 h h3 t)
  have h5 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h6 : ¬ p false 5 6 := fun t => c280 h h5 _x1 h0 h2 t h1
  have h7 : p true 5 6 := Classical.byContradiction (fun t => c21 h h6 t)
  have h8 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h9 : ¬ p false 1 6 := fun t => c304 h h5 _x1 t h8 h2 _x14
  have h10 : p true 1 6 := Classical.byContradiction (fun t => c11 h h9 t)
  have h11 : p true 0 3 := Classical.byContradiction (fun t => c17835 h t h10 _x39 _x25 _x30 h4 h7 _x38 _x23 _x29 _x36 _x31)
  have h12 : ¬ p true 3 4 := fun t => c563 h h4 h11 t _x30 _x31 h7
  have h13 : p true 2 4 := Classical.byContradiction (fun t => c17836 h t h12 h10 _x39 _x25 h4 _x38 _x23 _x29 _x36 _x40)
  have h14 : ¬ p true 1 2 := fun t => c475 h h4 _x25 h13 t _x31 h7
  have h15 : ¬ p true 2 5 := fun t => c479 h h4 _x25 h13 t _x31 h10
  exact c1447 h _x23 h14 h15 _x36 _x29 h12 _x38 _x39
theorem c17838 (_x25 : p true 0 4) (_x30 : p true 1 4) (_x1 : p false 0 1) (_x14 : p false 2 5) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p true 0 2 := fun t => c17782 h t _x36 _x19 _x31
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h0)
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h3 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h3)
  have h5 : ¬ p true 3 5 := fun t => c17827 h t _x1 _x14 _x36 _x19 _x31
  have h6 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h5)
  have h7 : ¬ p false 5 6 := fun t => c280 h h1 _x1 h4 h6 t h2
  have h8 : p true 5 6 := Classical.byContradiction (fun t => c21 h h7 t)
  have h9 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h10 : p true 3 6 := Classical.byContradiction (fun t => c17837 h t _x25 _x30 h5 _x1 _x14 h0 h3 _x36 h9 _x31)
  have h11 : ¬ p true 0 3 := fun t => c585 h _x25 t h10 h8 _x31 _x30
  have h12 : p false 0 4 := Classical.byContradiction (fun t => c17832 h h10 t _x25 _x30 _x1 _x14 _x36 _x19 _x31)
  have h13 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h11)
  exact c4881 h h12 h13 _x1 h1
theorem c17839 (_x30 : p true 1 4) (_x1 : p false 0 1) (_x14 : p false 2 5) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h1)
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h4 : ¬ p true 3 5 := fun t => c17827 h t _x1 _x14 _x36 _x19 _x31
  have h5 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h4)
  have h6 : ¬ p false 0 6 := fun t => c278 h t _x1 h2 h5 _x14 h3
  have h7 : p true 0 6 := Classical.byContradiction (fun t => c6 h h6 t)
  have h8 : ¬ p true 0 2 := fun t => c17782 h t _x36 _x19 _x31
  have h9 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h8)
  have h10 : ¬ p false 5 6 := fun t => c280 h h9 _x1 h2 h5 t h3
  have h11 : p true 5 6 := Classical.byContradiction (fun t => c21 h h10 t)
  have h12 : ¬ p true 0 4 := fun t => c17838 h t _x30 _x1 _x14 _x36 _x19 _x31
  have h13 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h12)
  have h14 : ¬ p false 0 3 := fun t => c17407 h h12 t h9
  have h15 : ¬ p false 3 4 := fun t => c30 h h13 _x1 h0 _x14 h5 t
  have h16 : p true 0 3 := Classical.byContradiction (fun t => c3 h h14 t)
  have h17 : p true 3 4 := Classical.byContradiction (fun t => c16 h h15 t)
  exact c563 h h7 h16 h17 _x30 _x31 h11
theorem c17840 (_x24 : p true 0 3) (_x25 : p true 0 4) (_x37 : p true 3 4) (_x41 : p true 4 6) (_x30 : ¬ p true 1 4) (_x27 : p true 0 6) (_x42 : p true 5 6) (_x23 : ¬ p true 0 2) (_x29 : ¬ p true 1 3) (_x36 : ¬ p true 2 6) (_x40 : p true 4 5) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p true 1 6 := fun t => c567 h _x27 _x24 _x37 _x40 _x31 t
  have h1 : ¬ p true 0 1 := fun t => c537 h _x24 t _x31 _x42 _x41 _x37
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c17825 h t _x25 h1 _x30 _x42 h0 _x27 _x37 _x23 _x29 _x36)
  have h3 : ¬ p true 2 3 := fun t => c671 h _x27 _x24 t h2 _x40 _x42
  have h4 : ¬ p true 2 5 := fun t => c683 h _x27 _x24 _x37 h2 t _x42
  exact c1204 h h1 _x29 _x30 h0 _x23 h3 h4 _x36
theorem c17841 (_x1 : p false 0 1) (_x14 : p false 2 5) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p true 0 2 := fun t => c17782 h t _x36 _x19 _x31
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h0)
  have h2 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h2)
  have h4 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h5 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h6 : ¬ p true 3 5 := fun t => c17827 h t _x1 _x14 _x36 _x19 _x31
  have h7 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h6)
  have h8 : ¬ p false 5 6 := fun t => c280 h h1 _x1 h3 h7 t h4
  have h9 : ¬ p false 0 6 := fun t => c278 h t _x1 h3 h7 _x14 h4
  have h10 : p true 5 6 := Classical.byContradiction (fun t => c21 h h8 t)
  have h11 : p true 0 6 := Classical.byContradiction (fun t => c6 h h9 t)
  have h12 : ¬ p true 1 4 := fun t => c17839 h t _x1 _x14 _x36 _x19 _x31
  have h13 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h12)
  have h14 : ¬ p false 4 6 := fun t => c812 h h13 h3 h7 _x14 h4 t
  have h15 : ¬ p false 3 4 := fun t => c52 h h1 _x1 h13 t h7 _x14
  have h16 : ¬ p false 0 4 := fun t => c102 h t h1 _x14 h7 h3 h13
  have h17 : p true 4 6 := Classical.byContradiction (fun t => c20 h h14 t)
  have h18 : p true 3 4 := Classical.byContradiction (fun t => c16 h h15 t)
  have h19 : p true 0 4 := Classical.byContradiction (fun t => c4 h h16 t)
  have h20 : ¬ p true 0 3 := fun t => c17840 h t h19 h18 h17 h12 h11 h10 h0 h2 _x36 h5 _x31
  have h21 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h20)
  have h22 : ¬ p false 1 6 := fun t => c300 h h21 _x1 t h4 _x14 h7
  have h23 : ¬ p false 2 4 := fun t => c48 h h21 _x1 h13 t _x14 h7
  have h24 : p true 1 6 := Classical.byContradiction (fun t => c11 h h22 t)
  have h25 : p false 3 6 := Classical.byContradiction (fun t => c1819 h h16 h23 h15 _x19 h9 h22 t h8)
  have h26 : p true 2 4 := Classical.byContradiction (fun t => c13 h h23 t)
  have h27 : ¬ p false 0 5 := fun t => c282 h t _x1 h3 h25 h4 _x14
  have h28 : p true 3 6 := Classical.byContradiction (fun t => c17834 h h26 h20 h24 t h19 h11 h10 h6 h0 h2 _x36 _x31)
  have h29 : p true 0 5 := Classical.byContradiction (fun t => c5 h h27 t)
  exact c601 h h29 h19 h18 h28 h24 _x31
theorem c17842 (_x32 : p true 1 6) (_x38 : ¬ p true 3 5) (_x39 : ¬ p true 3 6) (_x27 : p true 0 6) (_x42 : p true 5 6) (_x24 : ¬ p true 0 3) (_x25 : p true 0 4) (_x23 : ¬ p true 0 2) (_x29 : ¬ p true 1 3) (_x36 : ¬ p true 2 6) (_x40 : p true 4 5) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p true 2 4 := fun t => c17834 h t _x24 _x32 _x39 _x25 _x27 _x42 _x38 _x23 _x29 _x36 _x31
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c1444 h _x23 h0 t _x36 _x24 _x29 _x38 _x39)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c1454 h _x23 t h0 _x36 _x24 _x29 _x38 _x39)
  exact c485 h _x27 _x25 _x40 h1 h2 _x32
theorem c17843 (_x37 : p true 3 4) (_x27 : p true 0 6) (_x42 : p true 5 6) (_x9 : p false 1 4) (_x24 : ¬ p true 0 3) (_x25 : p true 0 4) (_x22 : p true 0 1) (_x14 : p false 2 5) (_x23 : ¬ p true 0 2) (_x29 : ¬ p true 1 3) (_x36 : ¬ p true 2 6) (_x40 : p true 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h1 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h4 : ¬ p false 4 6 := fun t => c224 h h1 h3 h0 t _x9 h2
  have h5 : p true 4 6 := Classical.byContradiction (fun t => c20 h h4 t)
  have h6 : ¬ p true 3 6 := fun t => c535 h _x25 _x22 _x31 _x42 t _x37
  have h7 : ¬ p true 3 5 := fun t => c527 h _x27 _x22 _x31 t _x37 h5
  have h8 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h6)
  have h9 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h7)
  have h10 : ¬ p true 1 6 := fun t => c17842 h t h7 h6 _x27 _x42 _x24 _x25 _x23 _x29 _x36 _x40 _x31
  have h11 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h10)
  have h12 : ¬ p false 2 4 := fun t => c830 h h11 _x9 t _x14 h9 h8
  have h13 : p true 2 4 := Classical.byContradiction (fun t => c13 h h12 t)
  have h14 : ¬ p true 1 2 := fun t => c475 h _x27 _x25 h13 t _x31 _x42
  have h15 : ¬ p true 2 5 := fun t => c407 h _x27 _x22 _x31 t h13 h5
  exact c1449 h _x23 h14 h15 _x36 _x24 _x29 h7 h6
theorem c17844 (_x34 : p true 2 4) (_x32 : p true 1 6) (_x37 : ¬ p true 3 4) (_x27 : p true 0 6) (_x42 : p true 5 6) (_x41 : p true 4 6) (_x24 : ¬ p true 0 3) (_x1 : ¬ p false 0 1) (_x23 : ¬ p true 0 2) (_x29 : ¬ p true 1 3) (_x36 : ¬ p true 2 6) (_x31 : p true 1 5) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p true 3 6 := Classical.byContradiction (fun t => c17809 h _x34 t _x32 _x24 _x27 _x42 h0 _x37 _x23 _x29 _x36 _x31)
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17830 h _x34 _x37 _x32 _x24 h0 _x27 _x42 t _x23 _x29 _x36 _x31)
  exact c529 h h0 h1 _x31 h3 h2 _x41
theorem c17845 (_x27 : p true 0 6) (_x42 : p true 5 6) (_x9 : p false 1 4) (_x24 : ¬ p true 0 3) (_x1 : ¬ p false 0 1) (_x14 : p false 2 5) (_x23 : ¬ p true 0 2) (_x29 : ¬ p true 1 3) (_x36 : ¬ p true 2 6) (_x40 : p true 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h1 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h4 : ¬ p false 4 6 := fun t => c224 h h1 h3 h0 t _x9 h2
  have h5 : p true 4 6 := Classical.byContradiction (fun t => c20 h h4 t)
  have h6 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h8 : ¬ p true 3 4 := fun t => c17843 h t _x27 _x42 _x9 _x24 h6 h7 _x14 _x23 _x29 _x36 _x40 _x31
  have h9 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h8)
  have h10 : ¬ p false 1 6 := fun t => c220 h h1 h3 h0 t _x9 h9
  have h11 : p true 1 6 := Classical.byContradiction (fun t => c11 h h10 t)
  have h12 : ¬ p true 1 2 := fun t => c13466 h h6 h1 _x42 _x40 h3 _x31 h7 h11 h0 _x27 h8 _x29 t
  have h13 : ¬ p true 2 4 := fun t => c17844 h t h11 h8 _x27 _x42 h5 _x24 _x1 _x23 _x29 _x36 _x31
  have h14 : p true 3 5 := Classical.byContradiction (fun t => c1456 h _x23 h12 h13 _x36 _x24 _x29 h8 t)
  have h15 : p true 3 6 := Classical.byContradiction (fun t => c1455 h _x23 h12 h13 _x36 _x24 _x29 h8 t)
  exact c529 h h6 h7 _x31 h14 h15 h5
theorem c17846 (_x42 : p true 5 6) (_x9 : p false 1 4) (_x24 : ¬ p true 0 3) (_x1 : ¬ p false 0 1) (_x14 : p false 2 5) (_x23 : ¬ p true 0 2) (_x29 : ¬ p true 1 3) (_x36 : ¬ p true 2 6) (_x40 : p true 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h2 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h5 : ¬ p false 4 6 := fun t => c224 h h2 h4 h1 t _x9 h3
  have h6 : p true 4 6 := Classical.byContradiction (fun t => c20 h h5 t)
  have h7 : ¬ p false 0 4 := fun t => c17144 h t h3 _x1
  have h8 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h9 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h10 : ¬ p true 0 6 := fun t => c17845 h t _x42 _x9 _x24 _x1 _x14 _x23 _x29 _x36 _x40 _x31
  have h11 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h10)
  have h12 : ¬ p false 5 6 := fun t => c346 h h11 h2 h3 h0 _x14 t
  have h13 : ¬ p false 1 5 := fun t => c350 h h11 h2 h3 t _x14 h1
  have h14 : ¬ p false 3 4 := fun t => c242 h h11 h2 t _x9 h0 h1
  have h15 : ¬ p false 2 4 := fun t => c230 h h11 h2 h3 _x9 t h1
  have h16 : p true 3 4 := Classical.byContradiction (fun t => c16 h h14 t)
  have h17 : p true 2 4 := Classical.byContradiction (fun t => c13 h h15 t)
  have h18 : ¬ p true 3 6 := fun t => c535 h h8 h9 _x31 _x42 t h16
  have h19 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h18)
  have h20 : ¬ p false 0 5 := fun t => c374 h h11 t _x14 h0 h3 h19
  have h21 : p true 0 5 := Classical.byContradiction (fun t => c5 h h20 t)
  have h22 : p false 3 5 := Classical.byContradiction (fun t => c1769 h h7 h15 h14 h5 h20 h13 t h12)
  have h23 : ¬ p true 1 2 := fun t => c385 h h21 h9 t h17 h6 _x42
  have h24 : ¬ p false 1 6 := fun t => c334 h h11 h4 _x14 h22 h3 t
  have h25 : p true 1 6 := Classical.byContradiction (fun t => c11 h h24 t)
  have h26 : ¬ p true 3 5 := fun t => c547 h h8 h9 h25 _x42 t h16
  have h27 : ¬ p true 2 5 := fun t => c427 h h8 h9 h25 _x42 t h17
  exact c1449 h _x23 h23 h27 _x36 _x24 _x29 h26 h18
theorem c17847 (_x37 : p true 3 4) (_x9 : p false 1 4) (_x24 : ¬ p true 0 3) (_x14 : p false 2 5) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h2 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h2)
  have h4 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h5 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h6 : ¬ p true 0 2 := fun t => c17782 h t _x36 _x19 _x31
  have h7 : ¬ p false 0 1 := fun t => c17841 h t _x14 _x36 _x19 _x31
  have h8 : ¬ p true 5 6 := fun t => c17846 h t _x9 _x24 h7 _x14 h6 h2 _x36 h5 _x31
  have h9 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h8)
  have h10 : ¬ p false 0 5 := fun t => c348 h t h4 h3 h0 h1 h9
  have h11 : p true 0 5 := Classical.byContradiction (fun t => c5 h h10 t)
  have h12 : ¬ p false 0 6 := fun t => c346 h t h4 h3 h0 _x14 h9
  have h13 : p true 0 6 := Classical.byContradiction (fun t => c6 h h12 t)
  have h14 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h6)
  have h15 : ¬ p false 4 6 := fun t => c224 h h4 h14 h1 t _x9 h3
  have h16 : p true 4 6 := Classical.byContradiction (fun t => c20 h h15 t)
  have h17 : p true 0 1 := Classical.byContradiction (fun t => c1 h h7 t)
  have h18 : ¬ p true 3 6 := fun t => c531 h h13 h17 _x31 h5 _x37 t
  have h19 : ¬ p true 3 5 := fun t => c527 h h13 h17 _x31 t _x37 h16
  have h20 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h18)
  have h21 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h19)
  have h22 : ¬ p false 2 4 := fun t => c824 h _x9 h3 h20 h9 _x14 t
  have h23 : ¬ p true 2 5 := fun t => c17615 h h9 h12 _x9 h15 t h21 h10 _x36 _x19 _x31
  have h24 : p true 2 4 := Classical.byContradiction (fun t => c13 h h22 t)
  have h25 : p true 1 2 := Classical.byContradiction (fun t => c1449 h h6 t h23 _x36 _x24 h2 h19 h18)
  exact c491 h h13 h11 _x31 h25 h24 h16
theorem c17848 (_x9 : p false 1 4) (_x24 : ¬ p true 0 3) (_x14 : p false 2 5) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h2 : ¬ p false 0 1 := fun t => c17841 h t _x14 _x36 _x19 _x31
  have h3 : ¬ p true 0 2 := fun t => c17782 h t _x36 _x19 _x31
  have h4 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h3)
  have h5 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h5)
  have h7 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h8 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h9 : ¬ p false 4 6 := fun t => c224 h h1 h4 h7 t _x9 h6
  have h10 : ¬ p true 5 6 := fun t => c17846 h t _x9 _x24 h2 _x14 h3 h5 _x36 h8 _x31
  have h11 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h10)
  have h12 : ¬ p false 0 6 := fun t => c346 h t h1 h6 h0 _x14 h11
  have h13 : ¬ p false 1 6 := fun t => c336 h h1 h4 _x14 h11 t h6
  have h14 : ¬ p false 0 5 := fun t => c348 h t h1 h6 h0 h7 h11
  have h15 : ¬ p false 1 5 := fun t => c344 h h1 h4 h7 h11 t h6
  have h16 : ¬ p true 3 4 := fun t => c17847 h t _x9 _x24 _x14 _x36 _x19 _x31
  have h17 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h16)
  have h18 : ¬ p false 3 5 := fun t => c786 h _x9 h0 h7 h11 t h17
  have h19 : ¬ p false 3 6 := fun t => c774 h _x9 h0 _x14 h11 t h17
  exact c1874 h h14 h15 h18 _x19 h12 h13 h19 h9
theorem c17849 (_x21 : p false 5 6) (_x27 : p true 0 6) (_x39 : ¬ p true 3 6) (_x41 : p true 4 6) (_x37 : ¬ p true 3 4) (_x30 : p true 1 4) (_x24 : ¬ p true 0 3) (_x25 : p true 0 4) (_x22 : p true 0 1) (_x14 : p false 2 5) (_x23 : ¬ p true 0 2) (_x29 : ¬ p true 1 3) (_x36 : ¬ p true 2 6) (_x40 : p true 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h5 : ¬ p false 1 6 := fun t => c336 h h1 h2 _x14 _x21 t h3
  have h6 : ¬ p false 0 5 := fun t => c348 h t h1 h3 h0 h4 _x21
  have h7 : p true 1 6 := Classical.byContradiction (fun t => c11 h h5 t)
  have h8 : p true 0 5 := Classical.byContradiction (fun t => c5 h h6 t)
  have h9 : p true 2 4 := Classical.byContradiction (fun t => c16557 h t _x24 _x23 h7 _x30 _x37 h8 _x36 _x40 _x41 _x27 _x29 _x31 _x22)
  have h10 : ¬ p true 1 2 := fun t => c13484 h _x25 h8 h1 _x21 _x40 h2 _x31 _x22 h7 _x27 _x37 _x29 t
  have h11 : ¬ p true 2 5 := fun t => c497 h _x27 h8 t h9 _x30 h7
  exact c1450 h _x23 h10 h11 _x36 _x24 _x29 _x37 _x39
theorem c17850 (_x26 : p true 0 5) (_x42 : p true 5 6) (_x27 : p true 0 6) (_x39 : ¬ p true 3 6) (_x38 : p true 3 5) (_x41 : p true 4 6) (_x37 : ¬ p true 3 4) (_x30 : p true 1 4) (_x24 : ¬ p true 0 3) (_x1 : ¬ p false 0 1) (_x23 : ¬ p true 0 2) (_x29 : ¬ p true 1 3) (_x36 : ¬ p true 2 6) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : ¬ p true 1 2 := fun t => c13775 h _x41 _x30 _x42 _x26 h1 _x29 _x38 _x36 h0 _x37 t
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c16396 h _x37 _x24 h2 _x23 _x36 _x30 _x26 t _x41 _x29 h1)
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c1450 h _x23 h2 t _x36 _x24 _x29 _x37 _x39)
  exact c395 h _x27 h1 _x30 h3 h4 _x42
theorem c17851 (_x27 : p true 0 6) (_x38 : p true 3 5) (_x41 : p true 4 6) (_x37 : ¬ p true 3 4) (_x30 : p true 1 4) (_x24 : ¬ p true 0 3) (_x1 : ¬ p false 0 1) (_x14 : p false 2 5) (_x23 : ¬ p true 0 2) (_x29 : ¬ p true 1 3) (_x36 : ¬ p true 2 6) (_x40 : p true 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : ¬ p true 3 6 := fun t => c529 h h0 h1 _x31 _x38 t _x41
  have h3 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h4 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h6 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h7 : ¬ p false 5 6 := fun t => c17849 h t _x27 h2 _x41 _x37 _x30 _x24 h0 h1 _x14 _x23 _x29 _x36 _x40 _x31
  have h8 : p true 5 6 := Classical.byContradiction (fun t => c21 h h7 t)
  have h9 : ¬ p true 0 5 := fun t => c17850 h t h8 _x27 h2 _x38 _x41 _x37 _x30 _x24 _x1 _x23 _x29 _x36
  have h10 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h9)
  have h11 : ¬ p false 1 6 := fun t => c352 h h10 h3 h5 t h6 _x14
  have h12 : p true 1 6 := Classical.byContradiction (fun t => c11 h h11 t)
  have h13 : ¬ p true 1 2 := fun t => c13466 h h0 h3 h8 _x40 h4 _x31 h1 h12 h6 _x27 _x37 _x29 t
  have h14 : ¬ p true 2 4 := fun t => c17844 h t h12 _x37 _x27 h8 _x41 _x24 _x1 _x23 _x29 _x36 _x31
  exact c1455 h _x23 h13 h14 _x36 _x24 _x29 _x37 h2
theorem c17852 (_x17 : ¬ p false 3 5) (_x20 : ¬ p false 4 6) (_x37 : ¬ p true 3 4) (_x9 : ¬ p false 1 4) (_x24 : ¬ p true 0 3) (_x1 : ¬ p false 0 1) (_x14 : p false 2 5) (_x23 : ¬ p true 0 2) (_x29 : ¬ p true 1 3) (_x36 : ¬ p true 2 6) (_x40 : p true 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h4 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h6 : ¬ p false 0 4 := fun t => c17144 h t h5 _x1
  have h7 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h8 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h9 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h10 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h11 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h12 : ¬ p true 3 6 := fun t => c529 h h7 h8 _x31 h11 t h1
  have h13 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h12)
  have h14 : ¬ p true 0 6 := fun t => c17851 h t h11 h1 _x37 h3 _x24 _x1 _x14 _x23 _x29 _x36 _x40 _x31
  have h15 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h14)
  have h16 : ¬ p false 5 6 := fun t => c346 h h15 h4 h5 h0 _x14 t
  have h17 : ¬ p false 1 5 := fun t => c350 h h15 h4 h5 t _x14 h10
  have h18 : ¬ p false 0 5 := fun t => c374 h h15 t _x14 h0 h5 h13
  have h19 : p true 5 6 := Classical.byContradiction (fun t => c21 h h16 t)
  have h20 : p false 2 4 := Classical.byContradiction (fun t => c1779 h h6 _x9 t _x20 h18 h17 _x17 h16)
  have h21 : p true 0 5 := Classical.byContradiction (fun t => c5 h h18 t)
  have h22 : ¬ p false 1 6 := fun t => c214 h h15 h9 h20 h2 h5 t
  have h23 : ¬ p true 1 2 := fun t => c13775 h h1 h3 h19 h21 h8 _x29 h11 _x36 h7 _x37 t
  have h24 : p true 1 6 := Classical.byContradiction (fun t => c11 h h22 t)
  have h25 : p true 2 4 := Classical.byContradiction (fun t => c16396 h _x37 _x24 h23 _x23 _x36 h3 h21 t h1 _x29 h8)
  have h26 : p true 2 5 := Classical.byContradiction (fun t => c1450 h _x23 h23 t _x36 _x24 _x29 _x37 h12)
  exact c427 h h7 h8 h24 h19 h26 h25
theorem c17853 (_x34 : p true 2 4) (_x26 : p true 0 5) (_x32 : p true 1 6) (_x42 : p true 5 6) (_x41 : p true 4 6) (_x37 : ¬ p true 3 4) (_x24 : ¬ p true 0 3) (_x1 : ¬ p false 0 1) (_x23 : ¬ p true 0 2) (_x29 : ¬ p true 1 3) (_x36 : ¬ p true 2 6) (_x31 : p true 1 5) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : ¬ p true 1 2 := fun t => c13338 h _x41 t _x31 _x34 _x26 _x32 _x42 _x37
  have h3 : ¬ p true 2 5 := fun t => c427 h h0 h1 _x32 _x42 t _x34
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c1451 h _x23 h2 h3 _x36 _x24 _x29 _x37 t)
  have h5 : p true 3 6 := Classical.byContradiction (fun t => c1450 h _x23 h2 h3 _x36 _x24 _x29 _x37 t)
  exact c529 h h0 h1 _x31 h4 h5 _x41
theorem c17854 (_x6 : p false 0 6) (_x17 : p false 3 5) (_x41 : p true 4 6) (_x37 : ¬ p true 3 4) (_x30 : p true 1 4) (_x24 : ¬ p true 0 3) (_x1 : ¬ p false 0 1) (_x14 : p false 2 5) (_x23 : ¬ p true 0 2) (_x29 : ¬ p true 1 3) (_x36 : ¬ p true 2 6) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h4 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h6 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h7 : ¬ p false 5 6 := fun t => c346 h _x6 h1 h5 h0 _x14 t
  have h8 : ¬ p false 1 6 := fun t => c334 h _x6 h4 _x14 _x17 h5 t
  have h9 : ¬ p false 0 5 := fun t => c378 h _x6 t _x17 h5 h0 h6
  have h10 : p true 5 6 := Classical.byContradiction (fun t => c21 h h7 t)
  have h11 : p true 1 6 := Classical.byContradiction (fun t => c11 h h8 t)
  have h12 : p true 0 5 := Classical.byContradiction (fun t => c5 h h9 t)
  have h13 : ¬ p true 2 4 := fun t => c17853 h t h12 h11 h10 _x41 _x37 _x24 _x1 _x23 _x29 _x36 _x31
  have h14 : p true 2 5 := Classical.byContradiction (fun t => c13491 h _x23 _x36 t _x30 _x24 h13 h2 h12 h11 _x37 _x29)
  have h15 : p true 1 2 := Classical.byContradiction (fun t => c16396 h _x37 _x24 t _x23 _x36 _x30 h12 h13 _x41 _x29 h3)
  exact c487 h h12 h2 _x41 h11 h15 h14
theorem c17856 (_x34 : p true 2 4) (_x42 : p true 5 6) (_x38 : ¬ p true 3 5) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x30 : p true 1 4) (_x24 : ¬ p true 0 3) (_x1 : ¬ p false 0 1) (_x23 : ¬ p true 0 2) (_x29 : ¬ p true 1 3) (_x36 : ¬ p true 2 6) (_x31 : p true 1 5) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : ¬ p true 1 2 := fun t => c475 h _x27 h0 _x34 t _x31 _x42
  have h3 : ¬ p true 2 5 := fun t => c395 h _x27 h1 _x30 _x34 t _x42
  exact c1451 h _x23 h2 h3 _x36 _x24 _x29 _x37 _x38
theorem c17857 (_x42 : p true 5 6) (_x38 : ¬ p true 3 5) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x30 : p true 1 4) (_x24 : ¬ p true 0 3) (_x1 : ¬ p false 0 1) (_x23 : ¬ p true 0 2) (_x29 : ¬ p true 1 3) (_x36 : ¬ p true 2 6) (_x31 : p true 1 5) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h1 : ¬ p true 2 4 := fun t => c17856 h t _x42 _x38 _x27 _x37 _x30 _x24 _x1 _x23 _x29 _x36 _x31
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c1446 h _x23 h1 t _x36 _x24 _x29 _x37 _x38)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c1456 h _x23 t h1 _x36 _x24 _x29 _x37 _x38)
  exact c467 h _x27 h0 _x30 h3 h2 _x42
theorem c17858 (_x20 : ¬ p false 4 6) (_x37 : ¬ p true 3 4) (_x9 : ¬ p false 1 4) (_x24 : ¬ p true 0 3) (_x1 : ¬ p false 0 1) (_x14 : p false 2 5) (_x23 : ¬ p true 0 2) (_x29 : ¬ p true 1 3) (_x36 : ¬ p true 2 6) (_x40 : p true 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h2 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h3 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h5 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h7 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h8 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h9 : p false 3 5 := Classical.byContradiction (fun t => c17852 h t _x20 _x37 _x9 _x24 _x1 _x14 _x23 _x29 _x36 _x40 _x31)
  have h10 : ¬ p false 0 6 := fun t => c17854 h t h9 h8 _x37 h1 _x24 _x1 _x14 _x23 _x29 _x36 _x31
  have h11 : p true 0 6 := Classical.byContradiction (fun t => c6 h h10 t)
  have h12 : ¬ p true 3 5 := fun t => c17851 h h11 t h8 _x37 h1 _x24 _x1 _x14 _x23 _x29 _x36 _x40 _x31
  have h13 : ¬ p true 5 6 := fun t => c17857 h t h12 h11 _x37 h1 _x24 _x1 _x23 _x29 _x36 _x31
  have h14 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h13)
  have h15 : ¬ p false 1 6 := fun t => c336 h h2 h5 _x14 h14 t h6
  have h16 : ¬ p false 0 5 := fun t => c348 h t h2 h6 h0 h7 h14
  have h17 : p true 1 6 := Classical.byContradiction (fun t => c11 h h15 t)
  have h18 : p true 0 5 := Classical.byContradiction (fun t => c5 h h16 t)
  have h19 : ¬ p true 1 2 := fun t => c13484 h h3 h18 h2 h14 _x40 h5 _x31 h4 h17 h11 _x37 _x29 t
  have h20 : p true 2 4 := Classical.byContradiction (fun t => c16557 h t _x24 _x23 h17 h1 _x37 h18 _x36 _x40 h8 h11 _x29 _x31 h4)
  have h21 : p true 2 5 := Classical.byContradiction (fun t => c1451 h _x23 h19 t _x36 _x24 _x29 _x37 h12)
  exact c497 h h11 h18 h21 h20 h1 h17
theorem c17859 (_x37 : ¬ p true 3 4) (_x9 : ¬ p false 1 4) (_x24 : ¬ p true 0 3) (_x1 : ¬ p false 0 1) (_x14 : p false 2 5) (_x23 : ¬ p true 0 2) (_x29 : ¬ p true 1 3) (_x36 : ¬ p true 2 6) (_x40 : p true 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h2 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h3 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h5 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h7 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h8 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h9 : p false 4 6 := Classical.byContradiction (fun t => c17858 h t _x37 _x9 _x24 _x1 _x14 _x23 _x29 _x36 _x40 _x31)
  have h10 : ¬ p false 1 6 := fun t => c200 h h2 h5 h0 t h9 h8
  have h11 : ¬ p false 5 6 := fun t => c776 h h6 h0 _x14 t h9 h8
  have h12 : ¬ p false 0 6 := fun t => c190 h t h5 h0 h6 h8 h9
  have h13 : p true 1 6 := Classical.byContradiction (fun t => c11 h h10 t)
  have h14 : p true 5 6 := Classical.byContradiction (fun t => c21 h h11 t)
  have h15 : p true 0 6 := Classical.byContradiction (fun t => c6 h h12 t)
  have h16 : ¬ p true 1 2 := fun t => c13466 h h3 h2 h14 _x40 h5 _x31 h4 h13 h7 h15 _x37 _x29 t
  have h17 : p true 3 5 := Classical.byContradiction (fun t => c17857 h h14 t h15 _x37 h1 _x24 _x1 _x23 _x29 _x36 _x31)
  have h18 : ¬ p true 3 6 := fun t => c541 h h3 h4 h13 t h17 _x40
  have h19 : p true 2 4 := Classical.byContradiction (fun t => c1455 h _x23 h16 t _x36 _x24 _x29 _x37 h18)
  exact c17809 h h19 h18 h13 _x24 h15 h14 h3 _x37 _x23 _x29 _x36 _x31
theorem c17860 (_x42 : p true 5 6) (_x39 : ¬ p true 3 6) (_x27 : p true 0 6) (_x28 : ¬ p true 1 2) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x30 : p true 1 4) (_x24 : ¬ p true 0 3) (_x22 : p true 0 1) (_x23 : ¬ p true 0 2) (_x29 : ¬ p true 1 3) (_x36 : ¬ p true 2 6) : False := by
  have h0 : ¬ p true 3 5 := fun t => c515 h _x27 _x22 _x30 _x37 t _x42
  have h1 : ¬ p true 2 5 := fun t => c395 h _x27 _x22 _x30 _x34 t _x42
  exact c1449 h _x23 _x28 h1 _x36 _x24 _x29 h0 _x39
theorem c17861 (_x27 : p true 0 6) (_x28 : ¬ p true 1 2) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x30 : p true 1 4) (_x24 : ¬ p true 0 3) (_x22 : p true 0 1) (_x14 : p false 2 5) (_x23 : ¬ p true 0 2) (_x29 : ¬ p true 1 3) (_x36 : ¬ p true 2 6) (_x40 : p true 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h5 : ¬ p true 3 6 := fun t => c531 h _x27 _x22 _x31 _x40 _x37 t
  have h6 : ¬ p true 5 6 := fun t => c17860 h t h5 _x27 _x28 _x34 _x37 _x30 _x24 _x22 _x23 _x29 _x36
  have h7 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h6)
  have h8 : ¬ p false 1 6 := fun t => c336 h h1 h2 _x14 h7 t h3
  have h9 : ¬ p false 0 5 := fun t => c348 h t h1 h3 h0 h4 h7
  have h10 : p true 1 6 := Classical.byContradiction (fun t => c11 h h8 t)
  have h11 : p true 0 5 := Classical.byContradiction (fun t => c5 h h9 t)
  have h12 : ¬ p true 3 5 := fun t => c17785 h h10 _x27 _x37 t h2 _x40 _x31
  have h13 : ¬ p true 2 5 := fun t => c497 h _x27 h11 t _x34 _x30 h10
  exact c1449 h _x23 _x28 h13 _x36 _x24 _x29 h12 h5
theorem c17862 (_x38 : ¬ p true 3 5) (_x39 : ¬ p true 3 6) (_x6 : p false 0 6) (_x28 : ¬ p true 1 2) (_x34 : p true 2 4) (_x24 : ¬ p true 0 3) (_x25 : p true 0 4) (_x22 : p true 0 1) (_x14 : p false 2 5) (_x23 : ¬ p true 0 2) (_x29 : ¬ p true 1 3) (_x36 : ¬ p true 2 6) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h3 : ¬ p false 5 6 := fun t => c346 h _x6 h2 h1 h0 _x14 t
  have h4 : p true 5 6 := Classical.byContradiction (fun t => c21 h h3 t)
  have h5 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h6 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h7 : p true 2 5 := Classical.byContradiction (fun t => c1449 h _x23 _x28 t _x36 _x24 _x29 _x38 _x39)
  have h8 : ¬ p false 1 6 := fun t => c334 h _x6 h5 _x14 h6 h1 t
  have h9 : ¬ p true 1 6 := fun t => c427 h _x25 _x22 t h4 h7 _x34
  exact c11 h h8 h9
theorem c17863 (_x28 : ¬ p true 1 2) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x9 : ¬ p false 1 4) (_x24 : ¬ p true 0 3) (_x4 : ¬ p false 0 4) (_x25 : p true 0 4) (_x22 : p true 0 1) (_x14 : p false 2 5) (_x23 : ¬ p true 0 2) (_x29 : ¬ p true 1 3) (_x36 : ¬ p true 2 6) (_x40 : p true 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h2 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h6 : ¬ p true 0 6 := fun t => c17861 h t _x28 _x34 _x37 h1 _x24 _x22 _x14 _x23 _x29 _x36 _x40 _x31
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h6)
  have h8 : ¬ p false 5 6 := fun t => c346 h h7 h2 h4 h0 _x14 t
  have h9 : ¬ p false 1 5 := fun t => c350 h h7 h2 h4 t _x14 h5
  have h10 : p true 5 6 := Classical.byContradiction (fun t => c21 h h8 t)
  have h11 : ¬ p true 3 6 := fun t => c535 h _x25 _x22 _x31 h10 t _x37
  have h12 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h11)
  have h13 : ¬ p false 0 5 := fun t => c374 h h7 t _x14 h0 h4 h12
  have h14 : p true 3 5 := Classical.byContradiction (fun t => c17862 h t h11 h7 _x28 _x34 _x24 _x25 _x22 _x14 _x23 _x29 _x36)
  have h15 : ¬ p true 1 6 := fun t => c547 h _x25 _x22 t h10 h14 _x37
  have h16 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h15)
  have h17 : ¬ p false 3 5 := fun t => c334 h h7 h3 _x14 t h4 h16
  have h18 : p false 2 4 := Classical.byContradiction (fun t => c13320 h h8 h9 h13 _x4 h7 h0 t h3 _x9 h17)
  have h19 : ¬ p false 4 6 := fun t => c226 h h7 h2 h4 h0 h18 t
  have h20 : ¬ p false 3 4 := fun t => c214 h h7 h3 h18 t h4 h16
  exact c1774 h _x4 _x9 h20 h19 h13 h9 h17 h8
theorem c17864 (_x6 : p false 0 6) (_x28 : p true 1 2) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x3 : p false 0 3) (_x25 : p true 0 4) (_x22 : p true 0 1) (_x14 : p false 2 5) (_x2 : p false 0 2) (_x8 : p false 1 3) (_x40 : p true 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 5 6 := fun t => c346 h _x6 _x3 _x8 h0 _x14 t
  have h2 : p true 5 6 := Classical.byContradiction (fun t => c21 h h1 t)
  have h3 : ¬ p true 3 6 := fun t => c535 h _x25 _x22 _x31 h2 t _x37
  have h4 : ¬ p true 3 5 := fun t => c14900 h _x22 _x40 _x25 t _x34 h2 _x3 _x37 _x8 _x28
  have h5 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h3)
  have h6 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h4)
  have h7 : ¬ p false 0 5 := fun t => c374 h _x6 t _x14 h0 _x8 h5
  have h8 : ¬ p false 1 6 := fun t => c334 h _x6 _x2 _x14 h6 _x8 t
  have h9 : p true 0 5 := Classical.byContradiction (fun t => c5 h h7 t)
  have h10 : p true 1 6 := Classical.byContradiction (fun t => c11 h h8 t)
  exact c477 h h9 _x25 _x34 _x28 h10 h2
theorem c17865 (_x34 : p true 2 4) (_x37 : p true 3 4) (_x9 : ¬ p false 1 4) (_x24 : ¬ p true 0 3) (_x4 : ¬ p false 0 4) (_x25 : p true 0 4) (_x22 : p true 0 1) (_x14 : p false 2 5) (_x23 : ¬ p true 0 2) (_x29 : ¬ p true 1 3) (_x36 : ¬ p true 2 6) (_x40 : p true 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c17863 h t _x34 _x37 _x9 _x24 _x4 _x25 _x22 _x14 _x23 _x29 _x36 _x40 _x31)
  have h6 : ¬ p false 0 6 := fun t => c17864 h t h5 _x34 _x37 h1 _x25 _x22 _x14 h2 h3 _x40 _x31
  have h7 : p true 0 6 := Classical.byContradiction (fun t => c6 h h6 t)
  have h8 : ¬ p true 5 6 := fun t => c475 h h7 _x25 _x34 h5 _x31 t
  have h9 : ¬ p true 0 5 := fun t => c15106 h t _x31 _x22 _x40 _x34 h7 _x37 _x29 h5
  have h10 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h8)
  have h11 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h9)
  exact c348 h h11 h1 h3 h0 h4 h10
theorem c17866 (_x32 : p true 1 6) (_x39 : ¬ p true 3 6) (_x27 : p true 0 6) (_x28 : p true 1 2) (_x34 : ¬ p true 2 4) (_x37 : p true 3 4) (_x24 : ¬ p true 0 3) (_x25 : p true 0 4) (_x23 : ¬ p true 0 2) (_x29 : ¬ p true 1 3) (_x36 : ¬ p true 2 6) (_x40 : p true 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h1 : ¬ p true 3 5 := fun t => c17785 h _x32 _x27 _x37 t h0 _x40 _x31
  have h2 : ¬ p true 2 5 := fun t => c485 h _x27 _x25 _x40 t _x28 _x32
  exact c1444 h _x23 _x34 h2 _x36 _x24 _x29 h1 _x39
theorem c17867 (_x27 : p true 0 6) (_x28 : p true 1 2) (_x34 : ¬ p true 2 4) (_x37 : p true 3 4) (_x30 : p true 1 4) (_x24 : ¬ p true 0 3) (_x25 : p true 0 4) (_x22 : p true 0 1) (_x14 : p false 2 5) (_x23 : ¬ p true 0 2) (_x29 : ¬ p true 1 3) (_x36 : ¬ p true 2 6) (_x40 : p true 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h5 : ¬ p true 3 6 := fun t => c531 h _x27 _x22 _x31 _x40 _x37 t
  have h6 : ¬ p true 1 6 := fun t => c17866 h t h5 _x27 _x28 _x34 _x37 _x24 _x25 _x23 _x29 _x36 _x40 _x31
  have h7 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h6)
  have h8 : ¬ p false 0 5 := fun t => c352 h t h1 h3 h7 h4 _x14
  have h9 : ¬ p false 5 6 := fun t => c336 h h1 h2 _x14 t h7 h3
  have h10 : ¬ p false 4 6 := fun t => c216 h h1 h2 h0 t h7 h3
  have h11 : p true 0 5 := Classical.byContradiction (fun t => c5 h h8 t)
  have h12 : p true 5 6 := Classical.byContradiction (fun t => c21 h h9 t)
  have h13 : p true 4 6 := Classical.byContradiction (fun t => c20 h h10 t)
  have h14 : ¬ p true 2 5 := fun t => c495 h _x27 h11 t _x28 _x30 h13
  exact c14990 h _x22 h14 _x23 h12 _x36 h11 _x34 h1 _x27 _x30 _x37 _x29
theorem c17868 (_x28 : p true 1 2) (_x37 : p true 3 4) (_x9 : ¬ p false 1 4) (_x24 : ¬ p true 0 3) (_x4 : ¬ p false 0 4) (_x25 : p true 0 4) (_x22 : p true 0 1) (_x14 : p false 2 5) (_x23 : ¬ p true 0 2) (_x29 : ¬ p true 1 3) (_x36 : ¬ p true 2 6) (_x40 : p true 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 2 4 := fun t => c17865 h t _x37 _x9 _x24 _x4 _x25 _x22 _x14 _x23 _x29 _x36 _x40 _x31
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h1)
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h4 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h5 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h7 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h8 : ¬ p true 0 6 := fun t => c17867 h t _x28 h1 _x37 h3 _x24 _x25 _x22 _x14 _x23 _x29 _x36 _x40 _x31
  have h9 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h8)
  have h10 : ¬ p false 5 6 := fun t => c346 h h9 h4 h6 h0 _x14 t
  have h11 : ¬ p false 1 5 := fun t => c350 h h9 h4 h6 t _x14 h7
  have h12 : ¬ p false 4 6 := fun t => c226 h h9 h4 h6 h0 h2 t
  have h13 : p true 5 6 := Classical.byContradiction (fun t => c21 h h10 t)
  have h14 : p true 4 6 := Classical.byContradiction (fun t => c20 h h12 t)
  have h15 : ¬ p true 3 6 := fun t => c535 h _x25 _x22 _x31 h13 t _x37
  have h16 : ¬ p true 2 5 := fun t => c389 h _x25 _x22 _x28 t h13 h14
  have h17 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h15)
  have h18 : p true 3 5 := Classical.byContradiction (fun t => c1444 h _x23 h1 h16 _x36 _x24 _x29 t h15)
  have h19 : ¬ p false 0 5 := fun t => c374 h h9 t _x14 h0 h6 h17
  have h20 : ¬ p true 1 6 := fun t => c547 h _x25 _x22 t h13 h18 _x37
  have h21 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h20)
  have h22 : ¬ p false 3 5 := fun t => c334 h h9 h5 _x14 t h6 h21
  have h23 : ¬ p false 3 4 := fun t => c214 h h9 h5 h2 t h6 h21
  exact c1774 h _x4 _x9 h23 h12 h19 h11 h22 h10
theorem c17869 (_x6 : p false 0 6) (_x28 : ¬ p true 1 2) (_x34 : ¬ p true 2 4) (_x37 : p true 3 4) (_x9 : ¬ p false 1 4) (_x24 : ¬ p true 0 3) (_x4 : ¬ p false 0 4) (_x25 : p true 0 4) (_x22 : p true 0 1) (_x14 : p false 2 5) (_x23 : ¬ p true 0 2) (_x29 : ¬ p true 1 3) (_x36 : ¬ p true 2 6) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h2 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h6 : ¬ p false 5 6 := fun t => c346 h _x6 h2 h4 h0 _x14 t
  have h7 : ¬ p false 1 5 := fun t => c350 h _x6 h2 h4 t _x14 h5
  have h8 : ¬ p false 4 6 := fun t => c226 h _x6 h2 h4 h0 h1 t
  have h9 : p true 5 6 := Classical.byContradiction (fun t => c21 h h6 t)
  have h10 : ¬ p true 3 6 := fun t => c535 h _x25 _x22 _x31 h9 t _x37
  have h11 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h10)
  have h12 : p true 3 5 := Classical.byContradiction (fun t => c1454 h _x23 _x28 _x34 _x36 _x24 _x29 t h10)
  have h13 : ¬ p false 0 5 := fun t => c374 h _x6 t _x14 h0 h4 h11
  have h14 : ¬ p true 1 6 := fun t => c547 h _x25 _x22 t h9 h12 _x37
  have h15 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h14)
  have h16 : ¬ p false 3 5 := fun t => c334 h _x6 h3 _x14 t h4 h15
  have h17 : ¬ p false 3 4 := fun t => c214 h _x6 h3 h1 t h4 h15
  exact c1774 h _x4 _x9 h17 h8 h13 h7 h16 h6
theorem c17870 (_x24 : ¬ p true 0 3) (_x14 : p false 2 5) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h0)
  have h2 : ¬ p false 0 1 := fun t => c17841 h t _x14 _x36 _x19 _x31
  have h3 : ¬ p false 0 4 := fun t => c17144 h t h1 h2
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t h2)
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h h2 t)
  have h6 : ¬ p true 0 2 := fun t => c17782 h t _x36 _x19 _x31
  have h7 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h6)
  have h8 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h9 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h10 : ¬ p false 1 4 := fun t => c17848 h t _x24 _x14 _x36 _x19 _x31
  have h11 : p true 1 4 := Classical.byContradiction (fun t => c9 h h10 t)
  have h12 : p true 3 4 := Classical.byContradiction (fun t => c17859 h t h10 _x24 h2 _x14 h6 h0 _x36 h8 _x31)
  have h13 : ¬ p true 2 4 := fun t => c17865 h t h12 h10 _x24 h3 h4 h5 _x14 h6 h0 _x36 h8 _x31
  have h14 : ¬ p true 1 2 := fun t => c17868 h t h12 h10 _x24 h3 h4 h5 _x14 h6 h0 _x36 h8 _x31
  have h15 : ¬ p false 0 6 := fun t => c17869 h t h14 h13 h12 h10 _x24 h3 h4 h5 _x14 h6 h0 _x36 _x31
  have h16 : p true 0 6 := Classical.byContradiction (fun t => c6 h h15 t)
  have h17 : ¬ p true 3 6 := fun t => c531 h h16 h5 _x31 h8 h12 t
  have h18 : p true 3 5 := Classical.byContradiction (fun t => c1454 h h6 h14 h13 _x36 _x24 h0 t h17)
  have h19 : ¬ p true 5 6 := fun t => c515 h h16 h5 h11 h12 h18 t
  have h20 : ¬ p true 1 6 := fun t => c17785 h t h16 h12 h18 h7 h8 _x31
  have h21 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h19)
  have h22 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h20)
  exact c336 h h9 h7 _x14 h21 h22 h1
theorem c17871 (_x9 : ¬ p false 1 4) (_x6 : ¬ p false 0 6) (_x28 : ¬ p true 1 2) (_x34 : ¬ p true 2 4) (_x37 : p true 3 4) (_x14 : p false 2 5) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c17870 h t _x14 _x36 _x19 _x31)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h4 : ¬ p true 1 6 := fun t => c567 h h3 h1 _x37 h2 _x31 t
  have h5 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h4)
  have h6 : ¬ p false 0 1 := fun t => c17841 h t _x14 _x36 _x19 _x31
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c1 h h6 t)
  have h8 : ¬ p true 3 6 := fun t => c531 h h3 h7 _x31 h2 _x37 t
  have h9 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h8)
  have h10 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h11 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t h6)
  have h12 : ¬ p true 0 2 := fun t => c17782 h t _x36 _x19 _x31
  have h13 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h12)
  have h14 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h15 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h14)
  have h16 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h17 : ¬ p true 5 6 := fun t => c563 h h3 h1 _x37 h16 _x31 t
  have h18 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h17)
  have h19 : ¬ p false 0 3 := fun t => c336 h t h13 _x14 h18 h5 h15
  have h20 : ¬ p false 0 5 := fun t => c312 h t h13 h0 h15 h9 h18
  have h21 : ¬ p false 3 4 := fun t => c802 h h5 h15 t h10 _x14 h18
  have h22 : p false 4 6 := Classical.byContradiction (fun t => c1018 h h6 h19 h20 _x6 _x9 h21 _x19 t)
  have h23 : ¬ p false 3 5 := fun t => c764 h h15 h0 h10 h22 h18 t
  have h24 : p true 3 5 := Classical.byContradiction (fun t => c17 h h23 t)
  have h25 : ¬ p true 4 6 := fun t => c527 h h3 h7 _x31 h24 _x37 t
  have h26 : p true 2 5 := Classical.byContradiction (fun t => c6716 h _x34 t h11 h17 h1 h8 h4 h2 h25 _x31 h12)
  have h27 : p true 2 3 := Classical.byContradiction (fun t => c9748 h h17 h16 _x34 t _x28 h12 h1 h24 h8 h2 h25)
  exact c121 h h11 h1 h27 h26 _x31 h16
theorem c17872 (_x6 : ¬ p false 0 6) (_x28 : ¬ p true 1 2) (_x34 : ¬ p true 2 4) (_x37 : p true 3 4) (_x14 : p false 2 5) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c17870 h t _x14 _x36 _x19 _x31)
  have h2 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h2)
  have h4 : ¬ p false 0 1 := fun t => c17841 h t _x14 _x36 _x19 _x31
  have h5 : ¬ p false 0 4 := fun t => c17144 h t h3 h4
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h h4 t)
  have h7 : ¬ p true 0 2 := fun t => c17782 h t _x36 _x19 _x31
  have h8 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h7)
  have h9 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h10 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h11 : ¬ p true 3 6 := fun t => c531 h h10 h6 _x31 h9 _x37 t
  have h12 : ¬ p true 1 6 := fun t => c567 h h10 h1 _x37 h9 _x31 t
  have h13 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h11)
  have h14 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h12)
  have h15 : p false 1 4 := Classical.byContradiction (fun t => c17871 h t _x6 _x28 _x34 _x37 _x14 _x36 _x19 _x31)
  have h16 : ¬ p false 0 3 := fun t => c212 h t h8 h0 h15 h14 h13
  have h17 : ¬ p false 3 5 := fun t => c830 h h14 h15 h0 _x14 t h13
  have h18 : ¬ p false 5 6 := fun t => c824 h h15 h3 h13 t _x14 h0
  have h19 : p false 1 5 := Classical.byContradiction (fun t => c1068 h h4 h16 h5 _x6 t h17 _x19 h18)
  have h20 : p true 3 5 := Classical.byContradiction (fun t => c17 h h17 t)
  have h21 : ¬ p false 4 6 := fun t => c822 h h19 h3 h13 t h0 _x14
  have h22 : ¬ p true 4 6 := fun t => c527 h h10 h6 _x31 h20 _x37 t
  exact c20 h h21 h22
theorem c17873 (_x9 : p false 1 4) (_x6 : p false 0 6) (_x28 : ¬ p true 1 2) (_x34 : ¬ p true 2 4) (_x37 : p true 3 4) (_x24 : p true 0 3) (_x25 : p true 0 4) (_x22 : p true 0 1) (_x14 : p false 2 5) (_x23 : ¬ p true 0 2) (_x8 : p false 1 3) (_x40 : p true 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h2 : ¬ p false 3 6 := fun t => c210 h _x6 h1 h0 _x9 _x8 t
  have h3 : ¬ p false 0 5 := fun t => c17516 h _x6 _x14 _x9 _x24 h0 _x25 t _x8 _x40 _x31
  have h4 : p true 3 6 := Classical.byContradiction (fun t => c18 h h2 t)
  have h5 : p true 0 5 := Classical.byContradiction (fun t => c5 h h3 t)
  have h6 : ¬ p true 4 6 := fun t => c533 h _x24 _x22 _x31 _x40 t h4
  have h7 : ¬ p true 5 6 := fun t => c535 h _x25 _x22 _x31 t h4 _x37
  have h8 : ¬ p true 0 6 := fun t => c531 h t _x22 _x31 _x40 _x37 h4
  have h9 : ¬ p true 1 6 := fun t => c539 h h5 _x22 t h4 _x37 _x40
  have h10 : p true 2 5 := Classical.byContradiction (fun t => c1599 h _x23 _x28 _x34 t h8 h9 h6 h7)
  have h11 : p true 2 3 := Classical.byContradiction (fun t => c1609 h _x23 _x28 t _x34 h8 h9 h6 h7)
  exact c59 h _x25 _x22 _x31 h10 h11 _x37
theorem c17874 (_x39 : p true 3 6) (_x28 : ¬ p true 1 2) (_x34 : ¬ p true 2 4) (_x37 : p true 3 4) (_x24 : p true 0 3) (_x25 : p true 0 4) (_x22 : p true 0 1) (_x23 : ¬ p true 0 2) (_x40 : p true 4 5) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p true 4 6 := fun t => c533 h _x24 _x22 _x31 _x40 t _x39
  have h1 : ¬ p true 5 6 := fun t => c535 h _x25 _x22 _x31 t _x39 _x37
  have h2 : ¬ p true 0 6 := fun t => c531 h t _x22 _x31 _x40 _x37 _x39
  have h3 : ¬ p true 1 6 := fun t => c581 h _x25 _x24 _x39 t _x31 _x40
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c1599 h _x23 _x28 _x34 t h2 h3 h0 h1)
  have h5 : p true 2 3 := Classical.byContradiction (fun t => c1609 h _x23 _x28 t _x34 h2 h3 h0 h1)
  exact c59 h _x25 _x22 _x31 h4 h5 _x37
theorem c17875 (_x41 : ¬ p true 4 6) (_x27 : ¬ p true 0 6) (_x32 : ¬ p true 1 6) (_x39 : ¬ p true 3 6) (_x30 : p true 1 4) (_x28 : ¬ p true 1 2) (_x34 : ¬ p true 2 4) (_x24 : p true 0 3) (_x25 : p true 0 4) (_x23 : ¬ p true 0 2) (_x31 : p true 1 5) : False := by
  have h0 : p true 2 3 := Classical.byContradiction (fun t => c1611 h _x23 _x28 t _x34 _x27 _x32 _x39 _x41)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c1601 h _x23 _x28 _x34 t _x27 _x32 _x39 _x41)
  exact c121 h _x25 _x24 h0 h1 _x31 _x30
theorem c17876 (_x27 : ¬ p true 0 6) (_x38 : p true 3 5) (_x32 : ¬ p true 1 6) (_x39 : ¬ p true 3 6) (_x30 : p true 1 4) (_x28 : ¬ p true 1 2) (_x34 : ¬ p true 2 4) (_x37 : p true 3 4) (_x24 : p true 0 3) (_x25 : p true 0 4) (_x22 : p true 0 1) (_x23 : ¬ p true 0 2) (_x31 : p true 1 5) : False := by
  have h0 : p true 4 6 := Classical.byContradiction (fun t => c17875 h t _x27 _x32 _x39 _x30 _x28 _x34 _x24 _x25 _x23 _x31)
  have h1 : ¬ p true 5 6 := fun t => c525 h _x24 _x22 _x30 h0 t _x38
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c1600 h _x23 _x28 _x34 t _x27 _x32 _x39 h1)
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c1610 h _x23 _x28 t _x34 _x27 _x32 _x39 h1)
  exact c59 h _x25 _x22 _x31 h2 h3 _x37
theorem c17877 (_x32 : ¬ p true 1 6) (_x6 : p false 0 6) (_x28 : ¬ p true 1 2) (_x34 : ¬ p true 2 4) (_x37 : p true 3 4) (_x24 : p true 0 3) (_x25 : p true 0 4) (_x22 : p true 0 1) (_x14 : p false 2 5) (_x23 : ¬ p true 0 2) (_x8 : p false 1 3) (_x40 : p true 4 5) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p true 3 6 := fun t => c17874 h t _x28 _x34 _x37 _x24 _x25 _x22 _x23 _x40 _x31
  have h1 : ¬ p false 1 4 := fun t => c17873 h t _x6 _x28 _x34 _x37 _x24 _x25 _x22 _x14 _x23 _x8 _x40 _x31
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c9 h h1 t)
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h4 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h5 : ¬ p false 3 5 := fun t => c334 h _x6 h3 _x14 t _x8 h4
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h h5 t)
  have h7 : p true 0 6 := Classical.byContradiction (fun t => c17876 h t h6 _x32 h0 h2 _x28 _x34 _x37 _x24 _x25 _x22 _x23 _x31)
  have h8 : ¬ p true 5 6 := fun t => c563 h h7 _x24 _x37 h2 _x31 t
  have h9 : ¬ p true 4 6 := fun t => c527 h h7 _x22 _x31 h6 _x37 t
  have h10 : p true 2 5 := Classical.byContradiction (fun t => c6716 h _x34 t _x25 h8 _x24 h0 _x32 _x40 h9 _x31 _x23)
  have h11 : p true 2 3 := Classical.byContradiction (fun t => c9748 h h8 h2 _x34 t _x28 _x23 _x24 h6 h0 _x40 h9)
  exact c59 h _x25 _x22 _x31 h10 h11 _x37
theorem c17878 (_x6 : p false 0 6) (_x28 : ¬ p true 1 2) (_x31 : p true 1 5) (_x34 : ¬ p true 2 4) (_x37 : p true 3 4) (_x24 : p true 0 3) (_x25 : p true 0 4) (_x22 : p true 0 1) (_x14 : p false 2 5) (_x23 : ¬ p true 0 2) (_x8 : p false 1 3) (_x40 : p true 4 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 1 4 := fun t => c17873 h t _x6 _x28 _x34 _x37 _x24 _x25 _x22 _x14 _x23 _x8 _x40 _x31
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c9 h h1 t)
  have h3 : ¬ p true 3 6 := fun t => c17874 h t _x28 _x34 _x37 _x24 _x25 _x22 _x23 _x40 _x31
  have h4 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h3)
  have h5 : ¬ p false 0 5 := fun t => c374 h _x6 t _x14 h0 _x8 h4
  have h6 : p true 0 5 := Classical.byContradiction (fun t => c5 h h5 t)
  have h7 : p true 1 6 := Classical.byContradiction (fun t => c17877 h t _x6 _x28 _x34 _x37 _x24 _x25 _x22 _x14 _x23 _x8 _x40 _x31)
  have h8 : ¬ p true 4 6 := fun t => c569 h h6 _x24 _x37 t h7 _x31
  have h9 : ¬ p true 0 6 := fun t => c567 h t _x24 _x37 _x40 _x31 h7
  have h10 : ¬ p true 5 6 := fun t => c549 h _x24 _x22 h7 t _x40 _x37
  exact c10633 h h10 _x24 h8 h3 _x22 _x40 _x23 _x28 h2 _x34 h9
theorem c17879 (_x28 : ¬ p true 1 2) (_x34 : ¬ p true 2 4) (_x37 : p true 3 4) (_x14 : p false 2 5) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p true 0 3 := Classical.byContradiction (fun t => c17870 h t _x14 _x36 _x19 _x31)
  have h1 : ¬ p false 0 1 := fun t => c17841 h t _x14 _x36 _x19 _x31
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t h1)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h h1 t)
  have h4 : ¬ p true 0 2 := fun t => c17782 h t _x36 _x19 _x31
  have h5 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h5)
  have h7 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c17872 h t _x28 _x34 _x37 _x14 _x36 _x19 _x31)
  exact c17878 h h8 _x28 _x31 _x34 _x37 h0 h2 h3 _x14 h4 h6 h7
theorem c17880 (_x32 : p true 1 6) (_x26 : p true 0 5) (_x39 : ¬ p true 3 6) (_x33 : ¬ p true 2 3) (_x35 : ¬ p true 2 5) (_x34 : ¬ p true 2 4) (_x37 : p true 3 4) (_x24 : p true 0 3) (_x22 : p true 0 1) (_x23 : ¬ p true 0 2) (_x40 : p true 4 5) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p true 4 6 := fun t => c569 h _x26 _x24 _x37 t _x32 _x31
  have h1 : ¬ p true 0 6 := fun t => c567 h t _x24 _x37 _x40 _x31 _x32
  have h2 : ¬ p true 5 6 := fun t => c549 h _x24 _x22 _x32 t _x40 _x37
  exact c1593 h _x23 _x33 _x34 _x35 h1 _x39 h0 h2
theorem c17881 (_x27 : ¬ p true 0 6) (_x30 : p true 1 4) (_x26 : p true 0 5) (_x39 : ¬ p true 3 6) (_x33 : ¬ p true 2 3) (_x28 : p true 1 2) (_x34 : ¬ p true 2 4) (_x37 : p true 3 4) (_x24 : p true 0 3) (_x22 : p true 0 1) (_x23 : ¬ p true 0 2) (_x40 : p true 4 5) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p true 2 5 := fun t => c33 h _x24 _x22 _x28 t _x40 _x37
  have h1 : ¬ p true 1 6 := fun t => c17880 h t _x26 _x39 _x33 h0 _x34 _x37 _x24 _x22 _x23 _x40 _x31
  have h2 : p true 5 6 := Classical.byContradiction (fun t => c15376 h _x26 h0 _x34 _x24 t _x31 _x40 _x27 _x30 _x37 _x28)
  have h3 : p true 4 6 := Classical.byContradiction (fun t => c1596 h _x23 _x33 _x34 h0 _x27 h1 _x39 t)
  exact c537 h _x24 _x22 _x31 h2 h3 _x37
theorem c17882 (_x39 : ¬ p true 3 6) (_x6 : p false 0 6) (_x28 : p true 1 2) (_x34 : ¬ p true 2 4) (_x37 : p true 3 4) (_x24 : p true 0 3) (_x25 : p true 0 4) (_x22 : p true 0 1) (_x14 : p false 2 5) (_x23 : ¬ p true 0 2) (_x8 : p false 1 3) (_x40 : p true 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 2 3 := fun t => c117 h _x25 _x24 t _x28 _x31 _x40
  have h2 : ¬ p true 2 5 := fun t => c33 h _x24 _x22 _x28 t _x40 _x37
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h4 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h5 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h6 : ¬ p false 0 5 := fun t => c374 h _x6 t _x14 h0 _x8 h5
  have h7 : ¬ p false 1 4 := fun t => c210 h _x6 h4 h3 t _x8 h5
  have h8 : p true 0 5 := Classical.byContradiction (fun t => c5 h h6 t)
  have h9 : p true 1 4 := Classical.byContradiction (fun t => c9 h h7 t)
  have h10 : ¬ p true 1 6 := fun t => c17880 h t h8 _x39 h1 h2 _x34 _x37 _x24 _x22 _x23 _x40 _x31
  have h11 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h10)
  have h12 : ¬ p false 3 5 := fun t => c334 h _x6 h4 _x14 t _x8 h11
  have h13 : p true 3 5 := Classical.byContradiction (fun t => c17 h h12 t)
  have h14 : p true 0 6 := Classical.byContradiction (fun t => c17881 h t h9 h8 _x39 h1 _x28 _x34 _x37 _x24 _x22 _x23 _x40 _x31)
  have h15 : ¬ p true 5 6 := fun t => c563 h h14 _x24 _x37 h9 _x31 t
  have h16 : ¬ p true 4 6 := fun t => c527 h h14 _x22 _x31 h13 _x37 t
  exact c6716 h _x34 h2 _x25 h15 _x24 _x39 h10 _x40 h16 _x31 _x23
theorem c17883 (_x39 : p true 3 6) (_x33 : ¬ p true 2 3) (_x35 : ¬ p true 2 5) (_x34 : ¬ p true 2 4) (_x37 : p true 3 4) (_x24 : p true 0 3) (_x25 : p true 0 4) (_x22 : p true 0 1) (_x23 : ¬ p true 0 2) (_x40 : p true 4 5) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p true 4 6 := fun t => c533 h _x24 _x22 _x31 _x40 t _x39
  have h1 : ¬ p true 5 6 := fun t => c535 h _x25 _x22 _x31 t _x39 _x37
  have h2 : ¬ p true 0 6 := fun t => c531 h t _x22 _x31 _x40 _x37 _x39
  have h3 : ¬ p true 1 6 := fun t => c581 h _x25 _x24 _x39 t _x31 _x40
  exact c1594 h _x23 _x33 _x34 _x35 h2 h3 h0 h1
theorem c17884 (_x41 : ¬ p true 4 6) (_x32 : ¬ p true 1 6) (_x27 : p true 0 6) (_x39 : ¬ p true 3 6) (_x33 : ¬ p true 2 3) (_x35 : ¬ p true 2 5) (_x28 : p true 1 2) (_x34 : ¬ p true 2 4) (_x37 : p true 3 4) (_x24 : p true 0 3) (_x25 : p true 0 4) (_x22 : p true 0 1) (_x14 : p false 2 5) (_x23 : ¬ p true 0 2) (_x29 : ¬ p true 1 3) (_x36 : ¬ p true 2 6) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h5 : p true 5 6 := Classical.byContradiction (fun t => c1592 h _x23 _x33 _x34 _x35 _x32 _x39 _x41 t)
  have h6 : ¬ p false 3 5 := fun t => c810 h h0 h2 t _x14 h1 h4
  have h7 : ¬ p true 1 4 := fun t => c563 h _x27 _x24 _x37 t _x31 h5
  exact c14673 h _x33 h4 h6 _x22 h5 _x36 h3 _x34 _x25 _x24 h7 _x37 _x29 _x28
theorem c17885 (_x34 : ¬ p true 2 4) (_x37 : p true 3 4) (_x14 : p false 2 5) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c17870 h t _x14 _x36 _x19 _x31)
  have h2 : ¬ p false 0 1 := fun t => c17841 h t _x14 _x36 _x19 _x31
  have h3 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t h2)
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h h2 t)
  have h5 : ¬ p true 0 2 := fun t => c17782 h t _x36 _x19 _x31
  have h6 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h5)
  have h7 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h7)
  have h9 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h10 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h11 : p true 1 2 := Classical.byContradiction (fun t => c17879 h t _x34 _x37 _x14 _x36 _x19 _x31)
  have h12 : ¬ p true 2 5 := fun t => c33 h h1 h4 h11 t h9 _x37
  have h13 : ¬ p true 2 3 := fun t => c117 h h3 h1 t h11 _x31 h9
  have h14 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h13)
  have h15 : ¬ p true 3 6 := fun t => c17883 h t h13 h12 _x34 _x37 h1 h3 h4 h5 h9 _x31
  have h16 : ¬ p false 0 6 := fun t => c17882 h h15 t h11 _x34 _x37 h1 h3 h4 _x14 h5 h8 h9 _x31
  have h17 : p true 0 6 := Classical.byContradiction (fun t => c6 h h16 t)
  have h18 : ¬ p true 1 6 := fun t => c567 h h17 h1 _x37 h9 _x31 t
  have h19 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h18)
  have h20 : p true 4 6 := Classical.byContradiction (fun t => c17884 h t h18 h17 h15 h13 h12 h11 _x34 _x37 h1 h3 h4 _x14 h5 h7 _x36 _x31)
  have h21 : ¬ p true 5 6 := fun t => c537 h h1 h4 _x31 t h20 _x37
  have h22 : ¬ p true 3 5 := fun t => c527 h h17 h4 _x31 t _x37 h20
  have h23 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h21)
  have h24 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h22)
  have h25 : ¬ p false 0 3 := fun t => c336 h t h6 _x14 h23 h19 h8
  have h26 : ¬ p false 4 6 := fun t => c764 h h8 h0 h10 t h23 h24
  exact c17323 h h14 h19 h25 h10 h23 h24 h6 _x19 h26 h16 h8 h2
theorem c17886 (_x28 : p true 1 2) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x24 : p true 0 3) (_x25 : p true 0 4) (_x8 : p false 1 3) (_x15 : p false 2 6) (_x40 : p true 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 3 5 := fun t => c127 h _x25 _x24 t _x31 _x28 _x34
  have h2 : ¬ p true 0 5 := fun t => c125 h t _x24 _x37 _x34 _x28 _x31
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h1)
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h5 : ¬ p false 1 6 := fun t => c14741 h _x31 _x40 t h3 _x15 _x34 _x24 _x37 _x8 _x28
  have h6 : ¬ p false 0 6 := fun t => c378 h t h4 h3 _x8 h0 _x15
  have h7 : p true 1 6 := Classical.byContradiction (fun t => c11 h h5 t)
  have h8 : p true 0 6 := Classical.byContradiction (fun t => c6 h h6 t)
  exact c567 h h8 _x24 _x37 _x40 _x31 h7
theorem c17887 (_x32 : p true 1 6) (_x28 : ¬ p true 1 2) (_x35 : ¬ p true 2 5) (_x33 : ¬ p true 2 3) (_x37 : p true 3 4) (_x24 : p true 0 3) (_x25 : p true 0 4) (_x22 : p true 0 1) (_x14 : p false 2 5) (_x23 : ¬ p true 0 2) (_x8 : p false 1 3) (_x40 : p true 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 3 6 := fun t => c581 h _x25 _x24 t _x32 _x31 _x40
  have h2 : ¬ p true 0 6 := fun t => c567 h t _x24 _x37 _x40 _x31 _x32
  have h3 : ¬ p true 5 6 := fun t => c549 h _x24 _x22 _x32 t _x40 _x37
  have h4 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h1)
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h2)
  have h6 : p true 4 6 := Classical.byContradiction (fun t => c1603 h _x23 _x28 _x33 _x35 h2 h1 t h3)
  have h7 : ¬ p false 0 5 := fun t => c374 h h5 t _x14 h0 _x8 h4
  have h8 : ¬ p true 0 5 := fun t => c569 h t _x24 _x37 h6 _x32 _x31
  exact c5 h h7 h8
theorem c17888 (_x39 : ¬ p true 3 6) (_x27 : ¬ p true 0 6) (_x32 : ¬ p true 1 6) (_x28 : ¬ p true 1 2) (_x35 : ¬ p true 2 5) (_x33 : ¬ p true 2 3) (_x37 : p true 3 4) (_x24 : p true 0 3) (_x22 : p true 0 1) (_x23 : ¬ p true 0 2) (_x40 : p true 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p true 5 6 := Classical.byContradiction (fun t => c6925 h _x28 t _x27 _x39 _x31 _x22 _x23 _x24 _x40 _x35 _x32)
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c1606 h _x23 _x28 _x33 _x35 _x27 _x32 _x39 t)
  exact c537 h _x24 _x22 _x31 h0 h1 _x37
theorem c17889 (_x27 : ¬ p true 0 6) (_x32 : ¬ p true 1 6) (_x28 : ¬ p true 1 2) (_x35 : ¬ p true 2 5) (_x33 : ¬ p true 2 3) (_x37 : p true 3 4) (_x24 : p true 0 3) (_x25 : p true 0 4) (_x22 : p true 0 1) (_x23 : ¬ p true 0 2) (_x40 : p true 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p true 3 6 := Classical.byContradiction (fun t => c17888 h t _x27 _x32 _x28 _x35 _x33 _x37 _x24 _x22 _x23 _x40 _x31)
  have h1 : ¬ p true 4 6 := fun t => c533 h _x24 _x22 _x31 _x40 t h0
  have h2 : ¬ p true 5 6 := fun t => c535 h _x25 _x22 _x31 t h0 _x37
  exact c1604 h _x23 _x28 _x33 _x35 _x27 _x32 h1 h2
theorem c17890 (_x41 : ¬ p true 4 6) (_x37 : p true 3 4) (_x14 : p false 2 5) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p false 0 1 := fun t => c17841 h t _x14 _x36 _x19 _x31
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h h0 t)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h3 : ¬ p true 0 2 := fun t => c17782 h t _x36 _x19 _x31
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t h0)
  have h5 : p true 0 3 := Classical.byContradiction (fun t => c17870 h t _x14 _x36 _x19 _x31)
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c17885 h t _x37 _x14 _x36 _x19 _x31)
  have h7 : ¬ p true 2 3 := fun t => c67 h h5 h1 _x31 h2 h6 t
  have h8 : ¬ p true 2 5 := fun t => c61 h h5 h1 _x31 t h6 _x37
  have h9 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h10 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h11 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h10)
  have h12 : ¬ p true 1 2 := fun t => c17886 h t h6 _x37 h5 h4 h11 h9 h2 _x31
  have h13 : ¬ p true 1 6 := fun t => c17887 h t h12 h8 h7 _x37 h5 h4 h1 _x14 h3 h11 h2 _x31
  have h14 : p true 0 6 := Classical.byContradiction (fun t => c17889 h t h13 h12 h8 h7 _x37 h5 h4 h1 h3 h2 _x31)
  have h15 : ¬ p true 3 6 := fun t => c531 h h14 h1 _x31 h2 _x37 t
  have h16 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h15)
  have h17 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h7)
  have h18 : ¬ p false 0 4 := fun t => c17144 h t h11 h0
  have h19 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h3)
  have h20 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h21 : p true 5 6 := Classical.byContradiction (fun t => c1602 h h3 h12 h7 h8 h13 h15 _x41 t)
  have h22 : ¬ p true 1 4 := fun t => c563 h h14 h5 _x37 t _x31 h21
  have h23 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h22)
  have h24 : ¬ p false 0 6 := fun t => c202 h t h19 h17 h11 h23 h20
  have h25 : ¬ p false 5 6 := fun t => c796 h h23 h11 h17 _x14 t h20
  have h26 : ¬ p false 3 5 := fun t => c812 h h23 h11 t _x14 h9 h20
  have h27 : ¬ p false 0 3 := fun t => c224 h t h19 h9 h20 h23 h11
  exact c17717 h h17 h16 h20 h18 h23 h25 h24 h27 _x14 h26 _x19
theorem c17891 (_x37 : p true 3 4) (_x14 : p false 2 5) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c17870 h t _x14 _x36 _x19 _x31)
  have h2 : ¬ p false 0 1 := fun t => c17841 h t _x14 _x36 _x19 _x31
  have h3 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t h2)
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h h2 t)
  have h5 : ¬ p true 0 2 := fun t => c17782 h t _x36 _x19 _x31
  have h6 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h5)
  have h7 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h7)
  have h9 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h10 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h11 : p true 2 4 := Classical.byContradiction (fun t => c17885 h t _x37 _x14 _x36 _x19 _x31)
  have h12 : ¬ p true 2 3 := fun t => c67 h h1 h4 _x31 h10 h11 t
  have h13 : ¬ p true 2 5 := fun t => c61 h h1 h4 _x31 t h11 _x37
  have h14 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h12)
  have h15 : ¬ p true 1 2 := fun t => c17886 h t h11 _x37 h1 h3 h8 h9 h10 _x31
  have h16 : ¬ p true 1 6 := fun t => c17887 h t h15 h13 h12 _x37 h1 h3 h4 _x14 h5 h8 h10 _x31
  have h17 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h16)
  have h18 : p true 0 6 := Classical.byContradiction (fun t => c17889 h t h16 h15 h13 h12 _x37 h1 h3 h4 h5 h10 _x31)
  have h19 : ¬ p true 3 6 := fun t => c531 h h18 h4 _x31 h10 _x37 t
  have h20 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h19)
  have h21 : p true 4 6 := Classical.byContradiction (fun t => c17890 h t _x37 _x14 _x36 _x19 _x31)
  have h22 : ¬ p true 5 6 := fun t => c537 h h1 h4 _x31 t h21 _x37
  have h23 : ¬ p true 3 5 := fun t => c527 h h18 h4 _x31 t _x37 h21
  have h24 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h22)
  have h25 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h23)
  have h26 : ¬ p false 0 3 := fun t => c336 h t h6 _x14 h24 h17 h8
  have h27 : ¬ p false 0 5 := fun t => c312 h t h6 h0 h8 h20 h24
  have h28 : p false 2 4 := Classical.byContradiction (fun t => c17568 h h24 h17 _x19 h9 h8 t _x14 h25 h27)
  have h29 : ¬ p false 0 6 := fun t => c334 h t h6 _x14 h25 h8 h17
  have h30 : ¬ p false 4 6 := fun t => c764 h h8 h0 h28 t h24 h25
  exact c17323 h h14 h17 h26 h28 h24 h25 h6 _x19 h30 h29 h8 h2
theorem c17892 (_x21 : p false 5 6) (_x41 : p true 4 6) (_x18 : p false 3 6) (_x27 : p true 0 6) (_x11 : p false 1 6) (_x14 : p false 2 5) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 3 4 := fun t => c17891 h t _x14 _x36 _x19 _x31
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h1)
  have h3 : p true 0 3 := Classical.byContradiction (fun t => c17870 h t _x14 _x36 _x19 _x31)
  have h4 : ¬ p true 0 2 := fun t => c17782 h t _x36 _x19 _x31
  have h5 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h4)
  have h6 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h6)
  have h8 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h9 : ¬ p false 0 5 := fun t => c312 h t h5 h0 h7 _x18 _x21
  have h10 : ¬ p false 2 4 := fun t => c802 h _x11 h7 h2 t _x14 _x21
  have h11 : ¬ p false 1 4 := fun t => c774 h t h0 _x14 _x21 _x18 h2
  have h12 : ¬ p false 3 5 := fun t => c17568 h _x21 _x11 _x19 h8 h7 h10 _x14 t h9
  have h13 : p true 1 4 := Classical.byContradiction (fun t => c9 h h11 t)
  have h14 : p true 3 5 := Classical.byContradiction (fun t => c17 h h12 t)
  exact c571 h _x27 h3 h14 _x31 h13 _x41
theorem c17893 (_x17 : ¬ p false 3 5) (_x21 : ¬ p false 5 6) (_x41 : p true 4 6) (_x18 : p false 3 6) (_x27 : p true 0 6) (_x14 : p false 2 5) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 3 4 := fun t => c17891 h t _x14 _x36 _x19 _x31
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h1)
  have h3 : p true 0 3 := Classical.byContradiction (fun t => c17870 h t _x14 _x36 _x19 _x31)
  have h4 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h4)
  have h6 : ¬ p false 0 1 := fun t => c17841 h t _x14 _x36 _x19 _x31
  have h7 : ¬ p false 0 4 := fun t => c17144 h t h5 h6
  have h8 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t h6)
  have h9 : p true 0 1 := Classical.byContradiction (fun t => c1 h h6 t)
  have h10 : ¬ p true 0 2 := fun t => c17782 h t _x36 _x19 _x31
  have h11 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h10)
  have h12 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h13 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h14 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h15 : ¬ p true 1 4 := fun t => c571 h _x27 h3 h14 _x31 t _x41
  have h16 : ¬ p false 0 3 := fun t => c17807 h h3 _x27 t h8 h2 _x41 h14 h11 h12 _x31
  have h17 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h15)
  have h18 : ¬ p false 0 6 := fun t => c10556 h h2 _x41 h11 h13 _x31 h12 h9 h17 h0 t
  have h19 : ¬ p false 1 5 := fun t => c840 h t h17 h2 _x18 h12 _x14
  exact c1068 h h6 h16 h7 h18 h19 _x17 _x19 _x21
theorem c17894 (_x41 : p true 4 6) (_x39 : ¬ p true 3 6) (_x27 : p true 0 6) (_x11 : p false 1 6) (_x28 : ¬ p true 1 2) (_x14 : p false 2 5) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h1 : ¬ p true 3 4 := fun t => c17891 h t _x14 _x36 _x19 _x31
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h1)
  have h3 : p true 0 3 := Classical.byContradiction (fun t => c17870 h t _x14 _x36 _x19 _x31)
  have h4 : ¬ p false 0 1 := fun t => c17841 h t _x14 _x36 _x19 _x31
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h h4 t)
  have h6 : ¬ p true 0 2 := fun t => c17782 h t _x36 _x19 _x31
  have h7 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h8 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h9 : ¬ p false 5 6 := fun t => c17892 h t _x41 h0 _x27 _x11 _x14 _x36 _x19 _x31
  have h10 : p false 3 5 := Classical.byContradiction (fun t => c17893 h t h9 _x41 h0 _x27 _x14 _x36 _x19 _x31)
  have h11 : ¬ p false 1 4 := fun t => c838 h _x11 t h2 h10 _x14 h8
  have h12 : p true 1 4 := Classical.byContradiction (fun t => c9 h h11 t)
  have h13 : ¬ p true 3 5 := fun t => c571 h _x27 h3 t _x31 h12 _x41
  have h14 : p true 2 5 := Classical.byContradiction (fun t => c1447 h h6 _x28 t _x36 h7 h1 h13 _x39)
  have h15 : p true 2 4 := Classical.byContradiction (fun t => c1452 h h6 _x28 t _x36 h7 h1 h13 _x39)
  exact c407 h _x27 h5 _x31 h14 h15 _x41
theorem c17895 (_x20 : p false 4 6) (_x11 : p false 1 6) (_x16 : p false 3 4) (_x1 : ¬ p false 0 1) (_x14 : p false 2 5) (_x2 : p false 0 2) (_x8 : p false 1 3) (_x15 : p false 2 6) (_x19 : ¬ p false 4 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 5 6 := fun t => c776 h _x8 h0 _x14 t _x20 _x16
  have h2 : ¬ p false 0 3 := fun t => c200 h t _x2 h0 _x11 _x20 _x16
  have h3 : ¬ p false 1 5 := fun t => c808 h t _x8 _x16 _x20 _x15 _x14
  have h4 : ¬ p false 3 5 := fun t => c766 h _x11 h0 _x14 t _x16 _x20
  exact c17657 h h2 h3 _x20 _x1 h1 _x16 h4 _x8 _x19
theorem c17896 (_x32 : ¬ p true 1 6) (_x28 : ¬ p true 1 2) (_x14 : p false 2 5) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 3 4 := fun t => c17891 h t _x14 _x36 _x19 _x31
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h1)
  have h3 : p true 0 3 := Classical.byContradiction (fun t => c17870 h t _x14 _x36 _x19 _x31)
  have h4 : ¬ p false 0 1 := fun t => c17841 h t _x14 _x36 _x19 _x31
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h h4 t)
  have h6 : ¬ p true 0 2 := fun t => c17782 h t _x36 _x19 _x31
  have h7 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h6)
  have h8 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h9 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h8)
  have h10 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h11 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h12 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h13 : ¬ p false 4 6 := fun t => c17895 h t h12 h2 h4 _x14 h7 h9 h10 _x19
  have h14 : p true 4 6 := Classical.byContradiction (fun t => c20 h h13 t)
  have h15 : ¬ p true 3 6 := fun t => c533 h h3 h5 _x31 h11 h14 t
  have h16 : ¬ p true 0 6 := fun t => c17894 h h14 h15 t h12 _x28 _x14 _x36 _x19 _x31
  have h17 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h15)
  have h18 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h16)
  have h19 : ¬ p false 3 5 := fun t => c334 h h18 h7 _x14 t h9 h12
  have h20 : ¬ p false 1 4 := fun t => c194 h h18 h7 h0 t h2 h17
  have h21 : ¬ p false 2 4 := fun t => c214 h h18 h7 t h2 h9 h12
  have h22 : p true 3 5 := Classical.byContradiction (fun t => c17 h h19 t)
  have h23 : p true 1 4 := Classical.byContradiction (fun t => c9 h h20 t)
  have h24 : p true 2 4 := Classical.byContradiction (fun t => c13 h h21 t)
  have h25 : ¬ p true 5 6 := fun t => c525 h h3 h5 h23 h14 t h22
  have h26 : ¬ p true 2 5 := fun t => c49 h h3 h5 h23 h24 t h22
  exact c6925 h _x28 h25 h16 h15 _x31 h5 h6 h3 h11 h26 _x32
theorem c17897 (_x41 : p true 4 6) (_x39 : ¬ p true 3 6) (_x32 : p true 1 6) (_x28 : ¬ p true 1 2) (_x37 : ¬ p true 3 4) (_x24 : p true 0 3) (_x22 : p true 0 1) (_x14 : p false 2 5) (_x23 : ¬ p true 0 2) (_x29 : ¬ p true 1 3) (_x36 : ¬ p true 2 6) (_x40 : p true 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : ¬ p true 3 5 := fun t => c545 h _x24 _x22 _x32 _x41 _x40 t
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c1447 h _x23 _x28 t _x36 _x29 _x37 h3 _x39)
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c1452 h _x23 _x28 t _x36 _x29 _x37 h3 _x39)
  have h6 : ¬ p true 0 6 := fun t => c407 h t _x22 _x31 h4 h5 _x41
  have h7 : ¬ p true 0 5 := fun t => c423 h t _x22 _x32 _x41 h5 h4
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h6)
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h7)
  exact c374 h h8 h9 _x14 h0 h2 h1
theorem c17898 (_x38 : ¬ p true 3 5) (_x42 : p true 5 6) (_x39 : ¬ p true 3 6) (_x32 : p true 1 6) (_x28 : ¬ p true 1 2) (_x37 : ¬ p true 3 4) (_x25 : p true 0 4) (_x22 : p true 0 1) (_x23 : ¬ p true 0 2) (_x29 : ¬ p true 1 3) (_x36 : ¬ p true 2 6) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c1447 h _x23 _x28 t _x36 _x29 _x37 _x38 _x39)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c1452 h _x23 _x28 t _x36 _x29 _x37 _x38 _x39)
  exact c427 h _x25 _x22 _x32 _x42 h0 h1
end A5.SevenCert
