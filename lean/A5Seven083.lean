import A5Seven082
namespace A5.SevenCert
variable {p : Coloring} (h : Bad p)
include h
theorem c17899 (_x28 : ¬ p true 1 2) (_x14 : p false 2 5) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 3 4 := fun t => c17891 h t _x14 _x36 _x19 _x31
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h1)
  have h3 : p true 0 3 := Classical.byContradiction (fun t => c17870 h t _x14 _x36 _x19 _x31)
  have h4 : ¬ p false 0 1 := fun t => c17841 h t _x14 _x36 _x19 _x31
  have h5 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t h4)
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h h4 t)
  have h7 : ¬ p true 0 2 := fun t => c17782 h t _x36 _x19 _x31
  have h8 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h7)
  have h9 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h10 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h9)
  have h11 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h12 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h13 : p true 1 6 := Classical.byContradiction (fun t => c17896 h t _x28 _x14 _x36 _x19 _x31)
  have h14 : ¬ p true 3 6 := fun t => c581 h h5 h3 t h13 _x31 h12
  have h15 : ¬ p true 4 6 := fun t => c17897 h t h14 h13 _x28 h1 h3 h6 _x14 h7 h9 _x36 h12 _x31
  have h16 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h15)
  have h17 : ¬ p false 5 6 := fun t => c776 h h10 h0 _x14 t h16 h2
  have h18 : ¬ p false 1 5 := fun t => c808 h t h10 h2 h16 h11 _x14
  have h19 : p true 5 6 := Classical.byContradiction (fun t => c21 h h17 t)
  have h20 : p true 3 5 := Classical.byContradiction (fun t => c17898 h t h19 h14 h13 _x28 h1 h5 h6 h7 h9 _x36)
  have h21 : ¬ p true 1 4 := fun t => c577 h h5 h3 h20 h19 h13 t
  have h22 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h21)
  have h23 : ¬ p false 3 5 := fun t => c812 h h22 h10 t _x14 h11 h16
  have h24 : ¬ p false 0 3 := fun t => c224 h t h8 h11 h16 h22 h10
  exact c17657 h h24 h18 h16 h4 h17 h2 h23 h10 _x19
theorem c17900 (_x3 : ¬ p false 0 3) (_x42 : p true 5 6) (_x32 : p true 1 6) (_x37 : ¬ p true 3 4) (_x19 : ¬ p false 4 5) (_x28 : p true 1 2) (_x6 : ¬ p false 0 6) (_x10 : ¬ p false 1 5) (_x25 : p true 0 4) (_x2 : p false 0 2) (_x15 : p false 2 6) (_x27 : p true 0 6) (_x1 : ¬ p false 0 1) (_x29 : ¬ p true 1 3) : False := by
  have h0 : p false 0 5 := Classical.byContradiction (fun t => c13476 h _x25 t _x3 _x42 _x19 _x6 _x2 _x10 _x1 _x32 _x15 _x27 _x37 _x29 _x28)
  exact c13481 h _x25 h0 _x3 _x42 _x19 _x6 _x2 _x10 _x1 _x32 _x15 _x27 _x37 _x29 _x28
theorem c17901 (_x20 : p false 4 6) (_x32 : p true 1 6) (_x14 : p false 2 5) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c17899 h t _x14 _x36 _x19 _x31)
  have h2 : ¬ p true 3 4 := fun t => c17891 h t _x14 _x36 _x19 _x31
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h2)
  have h4 : ¬ p false 0 1 := fun t => c17841 h t _x14 _x36 _x19 _x31
  have h5 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t h4)
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h h4 t)
  have h7 : ¬ p true 0 2 := fun t => c17782 h t _x36 _x19 _x31
  have h8 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h7)
  have h9 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h10 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h9)
  have h11 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h12 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h13 : ¬ p false 5 6 := fun t => c776 h h10 h0 _x14 t _x20 h3
  have h14 : ¬ p false 0 6 := fun t => c190 h t h8 h0 h10 h3 _x20
  have h15 : ¬ p false 1 5 := fun t => c808 h t h10 h3 _x20 h11 _x14
  have h16 : p true 5 6 := Classical.byContradiction (fun t => c21 h h13 t)
  have h17 : p true 0 6 := Classical.byContradiction (fun t => c6 h h14 t)
  have h18 : ¬ p false 0 3 := fun t => c13466 h h5 t h16 h12 h8 _x31 h6 _x32 h11 h17 h2 h9 h1
  exact c17900 h h18 h16 _x32 h2 _x19 h1 h14 h15 h5 h8 h11 h17 h4 h9
theorem c17902 (_x42 : p true 5 6) (_x38 : ¬ p true 3 5) (_x41 : p true 4 6) (_x39 : ¬ p true 3 6) (_x32 : p true 1 6) (_x28 : p true 1 2) (_x37 : ¬ p true 3 4) (_x25 : p true 0 4) (_x22 : p true 0 1) (_x23 : ¬ p true 0 2) (_x29 : ¬ p true 1 3) (_x36 : ¬ p true 2 6) (_x40 : p true 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h4 : ¬ p true 2 5 := fun t => c389 h _x25 _x22 _x28 t _x42 _x41
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c1442 h _x23 t h4 _x36 _x29 _x37 _x38 _x39)
  have h6 : ¬ p true 0 5 := fun t => c13338 h _x41 _x28 _x31 h5 t _x32 _x42 _x37
  have h7 : ¬ p true 0 6 := fun t => c383 h t _x22 _x28 h5 _x40 _x42
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h6)
  have h9 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h7)
  exact c378 h h9 h8 h1 h2 h0 h3
theorem c17903 (_x32 : p true 1 6) (_x14 : p false 2 5) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c17899 h t _x14 _x36 _x19 _x31)
  have h2 : ¬ p true 3 4 := fun t => c17891 h t _x14 _x36 _x19 _x31
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h2)
  have h4 : p true 0 3 := Classical.byContradiction (fun t => c17870 h t _x14 _x36 _x19 _x31)
  have h5 : ¬ p false 0 1 := fun t => c17841 h t _x14 _x36 _x19 _x31
  have h6 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t h5)
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c1 h h5 t)
  have h8 : ¬ p true 0 2 := fun t => c17782 h t _x36 _x19 _x31
  have h9 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h8)
  have h10 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h11 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h10)
  have h12 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h13 : ¬ p true 3 6 := fun t => c581 h h6 h4 t _x32 _x31 h12
  have h14 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h13)
  have h15 : ¬ p false 4 6 := fun t => c17901 h t _x32 _x14 _x36 _x19 _x31
  have h16 : p true 4 6 := Classical.byContradiction (fun t => c20 h h15 t)
  have h17 : ¬ p true 3 5 := fun t => c545 h h4 h7 _x32 h16 h12 t
  have h18 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h17)
  have h19 : ¬ p true 5 6 := fun t => c17902 h t h17 h16 h13 _x32 h1 h2 h6 h7 h8 h10 _x36 h12 _x31
  have h20 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h19)
  have h21 : ¬ p false 0 5 := fun t => c312 h t h9 h0 h11 h14 h20
  have h22 : ¬ p false 1 4 := fun t => c774 h t h0 _x14 h20 h14 h3
  have h23 : ¬ p false 0 6 := fun t => c310 h t h9 h0 h11 h18 h20
  have h24 : p true 0 5 := Classical.byContradiction (fun t => c5 h h21 t)
  have h25 : p true 1 4 := Classical.byContradiction (fun t => c9 h h22 t)
  have h26 : p true 0 6 := Classical.byContradiction (fun t => c6 h h23 t)
  have h27 : p true 2 4 := Classical.byContradiction (fun t => c16555 h t h4 h8 _x32 h25 h2 h24 _x36 h12 h16 h26 h10 _x31 h7)
  exact c501 h h26 h24 h12 h27 h1 _x32
theorem c17904 (_x42 : ¬ p true 5 6) (_x14 : p false 2 5) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c17870 h t _x14 _x36 _x19 _x31)
  have h2 : ¬ p false 0 1 := fun t => c17841 h t _x14 _x36 _x19 _x31
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h h2 t)
  have h4 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h5 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h5)
  have h7 : ¬ p true 0 2 := fun t => c17782 h t _x36 _x19 _x31
  have h8 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h7)
  have h9 : ¬ p true 3 4 := fun t => c17891 h t _x14 _x36 _x19 _x31
  have h10 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h9)
  have h11 : ¬ p true 1 6 := fun t => c17903 h t _x14 _x36 _x19 _x31
  have h12 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h11)
  have h13 : ¬ p false 4 6 := fun t => c17895 h t h12 h10 h2 _x14 h8 h6 h4 _x19
  have h14 : p true 4 6 := Classical.byContradiction (fun t => c20 h h13 t)
  have h15 : ¬ p true 3 6 := fun t => c533 h h1 h3 _x31 h0 h14 t
  have h16 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h15)
  have h17 : p true 1 2 := Classical.byContradiction (fun t => c17899 h t _x14 _x36 _x19 _x31)
  have h18 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t h2)
  have h19 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h20 : ¬ p false 2 4 := fun t => c802 h h12 h6 h10 t _x14 h19
  have h21 : ¬ p true 0 6 := fun t => c17892 h h19 h14 h16 t h12 _x14 _x36 _x19 _x31
  have h22 : p true 2 4 := Classical.byContradiction (fun t => c13 h h20 t)
  exact c12898 h _x36 _x31 h22 h18 _x42 h11 h3 h0 h9 h17 h5 h21
theorem c17905 (_x6 : p false 0 6) (_x11 : p false 1 6) (_x28 : p true 1 2) (_x16 : p false 3 4) (_x24 : p true 0 3) (_x25 : p true 0 4) (_x14 : p false 2 5) (_x2 : p false 0 2) (_x8 : p false 1 3) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p false 3 5 := fun t => c334 h _x6 _x2 _x14 t _x8 _x11
  have h1 : ¬ p false 2 4 := fun t => c214 h _x6 _x2 t _x16 _x8 _x11
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h h0 t)
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c13 h h1 t)
  exact c127 h _x25 _x24 h2 _x31 _x28 h3
theorem c17906 (_x14 : p false 2 5) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p true 0 2 := fun t => c17782 h t _x36 _x19 _x31
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h0)
  have h2 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h2)
  have h4 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h5 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h6 : ¬ p false 0 1 := fun t => c17841 h t _x14 _x36 _x19 _x31
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c1 h h6 t)
  have h8 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t h6)
  have h9 : p true 0 3 := Classical.byContradiction (fun t => c17870 h t _x14 _x36 _x19 _x31)
  have h10 : ¬ p true 3 4 := fun t => c17891 h t _x14 _x36 _x19 _x31
  have h11 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h10)
  have h12 : p true 1 2 := Classical.byContradiction (fun t => c17899 h t _x14 _x36 _x19 _x31)
  have h13 : ¬ p true 1 6 := fun t => c17903 h t _x14 _x36 _x19 _x31
  have h14 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h13)
  have h15 : ¬ p false 4 6 := fun t => c17895 h t h14 h11 h6 _x14 h1 h3 h4 _x19
  have h16 : p true 4 6 := Classical.byContradiction (fun t => c20 h h15 t)
  have h17 : ¬ p true 3 6 := fun t => c533 h h9 h7 _x31 h5 h16 t
  have h18 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h17)
  have h19 : p true 5 6 := Classical.byContradiction (fun t => c17904 h t _x14 _x36 _x19 _x31)
  have h20 : ¬ p false 0 6 := fun t => c17905 h t h14 h12 h11 h9 h8 _x14 h1 h3 _x31
  have h21 : p true 0 6 := Classical.byContradiction (fun t => c6 h h20 t)
  have h22 : ¬ p true 2 4 := fun t => c475 h h21 h8 t h12 _x31 h19
  have h23 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h22)
  have h24 : p false 1 5 := Classical.byContradiction (fun t => c13717 h _x14 h23 h6 h8 h18 t h14 h4 h21 h10 h2 h12)
  exact c852 h h14 h24 _x14 h23 h11 h18
theorem c17907 (_x1 : ¬ p false 0 1) (_x33 : ¬ p true 2 3) (_x24 : p true 0 3) (_x13 : p false 2 4) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x28 : p true 1 2) (_x32 : ¬ p true 1 6) (_x14 : ¬ p false 2 5) (_x2 : p false 0 2) (_x29 : ¬ p true 1 3) (_x36 : ¬ p true 2 6) (_x40 : p true 4 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h4 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h5 : ¬ p false 0 6 := fun t => c214 h t _x2 _x13 h3 h2 h4
  have h6 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h7 : ¬ p false 0 4 := fun t => c218 h t _x2 h6 h4 h2 h3
  have h8 : p true 0 4 := Classical.byContradiction (fun t => c4 h h7 t)
  have h9 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h10 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h11 : ¬ p true 4 6 := fun t => c387 h _x27 h10 _x28 h9 _x40 t
  have h12 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h11)
  have h13 : ¬ p true 1 4 := fun t => c13720 h t _x33 _x36 h11 _x24 h9 h8 _x32 _x27 _x37 _x29 _x28
  have h14 : ¬ p false 0 3 := fun t => c200 h t _x2 h0 h4 h12 h3
  have h15 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h13)
  have h16 : p false 1 5 := Classical.byContradiction (fun t => c13722 h _x40 h11 h14 h5 h7 _x14 _x13 _x1 h8 t _x32 h6 _x27 _x37 _x29 _x28)
  have h17 : ¬ p false 3 5 := fun t => c782 h h16 h0 h6 h12 h3 t
  have h18 : ¬ p false 5 6 := fun t => c804 h h16 h2 h3 _x13 h6 t
  exact c13106 h h15 h1 h12 h2 h17 h3 h6 h4 _x2 h18
theorem c17908 (_x24 : p true 0 3) (_x34 : ¬ p true 2 4) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x28 : p true 1 2) (_x32 : ¬ p true 1 6) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h2 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h2)
  have h4 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h5 : ¬ p true 0 2 := fun t => c17782 h t _x36 _x19 _x31
  have h6 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h5)
  have h7 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h8 : ¬ p false 0 4 := fun t => c218 h t h6 h1 h4 h3 h7
  have h9 : p true 0 4 := Classical.byContradiction (fun t => c4 h h8 t)
  have h10 : ¬ p false 2 5 := fun t => c17906 h t _x36 _x19 _x31
  have h11 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h12 : ¬ p true 2 3 := fun t => c117 h h9 _x24 t _x28 _x31 h11
  have h13 : p false 0 1 := Classical.byContradiction (fun t => c17907 h t h12 _x24 h0 _x27 _x37 _x28 _x32 h10 h6 h2 _x36 h11)
  have h14 : ¬ p false 3 6 := fun t => c184 h h6 h13 h4 t h7 h0
  have h15 : ¬ p false 4 6 := fun t => c160 h h6 h13 h3 h7 t h1
  have h16 : p true 3 6 := Classical.byContradiction (fun t => c18 h h14 t)
  have h17 : p true 4 6 := Classical.byContradiction (fun t => c20 h h15 t)
  have h18 : ¬ p true 0 1 := fun t => c533 h _x24 t _x31 h11 h17 h16
  have h19 : ¬ p false 1 5 := fun t => c13799 h h17 h18 _x19 h9 h0 h13 t _x32 h1 _x27 h7 h2 _x28
  have h20 : p true 1 4 := Classical.byContradiction (fun t => c1205 h h18 h2 t _x32 h5 h12 _x34 _x36)
  have h21 : ¬ p true 0 5 := fun t => c13771 h h0 h13 h16 h19 t _x32 h1 _x27 _x37 h2 _x28
  have h22 : ¬ p true 3 5 := fun t => c571 h _x27 _x24 t _x31 h20 h17
  have h23 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h21)
  have h24 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h22)
  exact c338 h h23 h6 h1 h4 h3 h24
theorem c17909 (_x34 : ¬ p true 2 4) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x28 : p true 1 2) (_x32 : ¬ p true 1 6) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h1 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h2 : ¬ p false 2 5 := fun t => c17906 h t _x36 _x19 _x31
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h h2 t)
  have h4 : ¬ p true 0 2 := fun t => c17782 h t _x36 _x19 _x31
  have h5 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h4)
  have h6 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h6)
  have h8 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h9 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h10 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h11 : ¬ p true 0 3 := fun t => c17908 h t _x34 _x27 _x37 _x28 _x32 _x36 _x19 _x31
  have h12 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h11)
  have h13 : ¬ p false 4 6 := fun t => c216 h h12 h5 h10 t h1 h7
  have h14 : ¬ p false 0 1 := fun t => c180 h h12 t h1 h8 h10 h0
  have h15 : p true 4 6 := Classical.byContradiction (fun t => c20 h h13 t)
  have h16 : p true 0 1 := Classical.byContradiction (fun t => c1 h h14 t)
  exact c387 h _x27 h16 _x28 h3 h9 h15
theorem c17910 (_x13 : p false 2 4) (_x34 : p true 2 4) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x28 : p true 1 2) (_x32 : ¬ p true 1 6) (_x35 : p true 2 5) (_x2 : p false 0 2) (_x29 : ¬ p true 1 3) (_x15 : p false 2 6) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h4 : ¬ p false 0 4 := fun t => c218 h t _x2 _x15 h2 h1 h3
  have h5 : p true 0 4 := Classical.byContradiction (fun t => c4 h h4 t)
  have h6 : ¬ p true 5 6 := fun t => c475 h _x27 h5 _x34 _x28 _x31 t
  have h7 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h6)
  have h8 : ¬ p false 3 5 := fun t => c754 h h2 h0 _x13 h3 t h7
  have h9 : ¬ p false 1 5 := fun t => c804 h t h1 h3 _x13 _x15 h7
  have h10 : p true 3 5 := Classical.byContradiction (fun t => c17 h h8 t)
  have h11 : ¬ p false 0 5 := fun t => c13868 h _x13 h7 h9 t _x32 _x15 _x27 _x37 _x29 _x28
  have h12 : ¬ p true 0 3 := fun t => c127 h h5 t h10 _x31 _x28 _x34
  have h13 : p true 0 5 := Classical.byContradiction (fun t => c5 h h11 t)
  have h14 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h12)
  exact c13718 h h14 _x2 _x35 _x13 h13 h2 _x15 _x27 h3 h1 _x28
theorem c17911 (_x3 : p false 0 3) (_x13 : ¬ p false 2 4) (_x21 : p false 5 6) (_x16 : p false 3 4) (_x11 : p false 1 6) (_x14 : ¬ p false 2 5) (_x2 : p false 0 2) (_x8 : p false 1 3) (_x15 : p false 2 6) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 0 4 := fun t => c218 h t _x2 _x15 _x11 _x8 _x16
  have h2 : ¬ p false 4 6 := fun t => c200 h _x3 _x2 h0 _x11 t _x16
  have h3 : ¬ p false 1 4 := fun t => c220 h _x3 _x2 _x15 _x11 t _x16
  have h4 : ¬ p false 3 5 := fun t => c320 h _x3 _x2 h0 _x11 _x21 t
  have h5 : ¬ p false 0 5 := fun t => c348 h t _x3 _x8 h0 _x15 _x21
  have h6 : ¬ p false 1 5 := fun t => c344 h _x3 _x2 _x15 _x21 t _x8
  exact c1781 h h1 h3 _x13 h2 h5 h6 _x14 h4
theorem c17912 (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x28 : p true 1 2) (_x32 : ¬ p true 1 6) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h1 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h1)
  have h3 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h4 : ¬ p true 0 2 := fun t => c17782 h t _x36 _x19 _x31
  have h5 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h4)
  have h6 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h7 : ¬ p false 0 4 := fun t => c218 h t h5 h0 h3 h2 h6
  have h8 : p true 0 4 := Classical.byContradiction (fun t => c4 h h7 t)
  have h9 : ¬ p false 2 5 := fun t => c17906 h t _x36 _x19 _x31
  have h10 : p true 2 5 := Classical.byContradiction (fun t => c14 h h9 t)
  have h11 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h12 : p true 2 4 := Classical.byContradiction (fun t => c17909 h t _x27 _x37 _x28 _x32 _x36 _x19 _x31)
  have h13 : ¬ p true 5 6 := fun t => c475 h _x27 h8 h12 _x28 _x31 t
  have h14 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h13)
  have h15 : ¬ p false 2 4 := fun t => c17910 h t h12 _x27 _x37 _x28 _x32 h10 h5 h1 h0 _x31
  have h16 : ¬ p false 0 3 := fun t => c17911 h t h15 h14 h6 h3 h9 h5 h2 h0
  have h17 : p true 0 3 := Classical.byContradiction (fun t => c3 h h16 t)
  have h18 : ¬ p true 2 3 := fun t => c117 h h8 h17 t _x28 _x31 h11
  have h19 : p true 4 6 := Classical.byContradiction (fun t => c13747 h h11 h17 t h12 h8 _x31 _x32 _x27 _x37 h1 _x28)
  have h20 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h18)
  have h21 : ¬ p true 0 5 := fun t => c491 h _x27 t _x31 _x28 h12 h19
  have h22 : ¬ p false 0 5 := fun t => c324 h t h5 h20 h2 h3 h14
  exact c5 h h22 h21
theorem c17913 (_x24 : p true 0 3) (_x6 : p false 0 6) (_x16 : p false 3 4) (_x28 : p true 1 2) (_x11 : p false 1 6) (_x14 : ¬ p false 2 5) (_x2 : p false 0 2) (_x8 : p false 1 3) (_x15 : p false 2 6) (_x40 : p true 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 2 4 := fun t => c214 h _x6 _x2 t _x16 _x8 _x11
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c13 h h1 t)
  have h3 : ¬ p false 4 6 := fun t => c190 h _x6 _x2 h0 _x8 _x16 t
  have h4 : ¬ p false 0 4 := fun t => c218 h t _x2 _x15 _x11 _x8 _x16
  have h5 : p true 0 4 := Classical.byContradiction (fun t => c4 h h4 t)
  have h6 : ¬ p true 2 3 := fun t => c117 h h5 _x24 t _x28 _x31 _x40
  have h7 : ¬ p true 3 5 := fun t => c127 h h5 _x24 t _x31 _x28 h2
  have h8 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h6)
  have h9 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h7)
  have h10 : ¬ p false 1 4 := fun t => c206 h _x6 _x2 h8 _x16 t _x11
  have h11 : ¬ p false 0 5 := fun t => c338 h t _x2 _x15 _x11 _x8 h9
  have h12 : ¬ p false 5 6 := fun t => c310 h _x6 _x2 h0 _x8 h9 t
  have h13 : ¬ p false 1 5 := fun t => c326 h _x6 _x2 h8 h9 t _x11
  exact c1780 h h4 h10 h1 h3 h11 h13 _x14 h12
theorem c17914 (_x5 : ¬ p false 0 5) (_x1 : p false 0 1) (_x21 : ¬ p false 5 6) (_x9 : ¬ p false 1 4) (_x13 : ¬ p false 2 4) (_x20 : ¬ p false 4 6) (_x6 : p false 0 6) (_x4 : ¬ p false 0 4) (_x16 : p false 3 4) (_x14 : ¬ p false 2 5) (_x8 : p false 1 3) (_x15 : p false 2 6) : False := by
  have h0 : ¬ p false 3 5 := fun t => c17631 h _x16 _x1 _x9 _x21 _x6 _x20 _x14 t _x5 _x8 _x15
  exact c1778 h _x4 _x9 _x13 _x20 _x5 _x14 h0 _x21
theorem c17915 (_x37 : ¬ p true 3 4) (_x28 : p true 1 2) (_x32 : ¬ p true 1 6) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h2 : ¬ p false 2 5 := fun t => c17906 h t _x36 _x19 _x31
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h h2 t)
  have h4 : ¬ p true 0 2 := fun t => c17782 h t _x36 _x19 _x31
  have h5 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h4)
  have h6 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h6)
  have h8 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h9 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h10 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h11 : ¬ p false 0 4 := fun t => c218 h t h5 h8 h1 h7 h10
  have h12 : p true 0 4 := Classical.byContradiction (fun t => c4 h h11 t)
  have h13 : ¬ p true 0 6 := fun t => c17912 h t _x37 _x28 _x32 _x36 _x19 _x31
  have h14 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h13)
  have h15 : ¬ p false 4 6 := fun t => c190 h h14 h5 h0 h7 h10 t
  have h16 : ¬ p false 2 4 := fun t => c214 h h14 h5 t h10 h7 h1
  have h17 : p true 4 6 := Classical.byContradiction (fun t => c20 h h15 t)
  have h18 : ¬ p true 0 3 := fun t => c17913 h t h14 h10 _x28 h1 h2 h5 h7 h8 h9 _x31
  have h19 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h18)
  have h20 : ¬ p false 1 4 := fun t => c220 h h19 h5 h8 h1 t h10
  have h21 : ¬ p false 5 6 := fun t => c17911 h h19 h16 t h10 h1 h2 h5 h7 h8
  have h22 : p true 1 4 := Classical.byContradiction (fun t => c9 h h20 t)
  have h23 : p true 5 6 := Classical.byContradiction (fun t => c21 h h21 t)
  have h24 : ¬ p true 0 1 := fun t => c389 h h12 t _x28 h3 h23 h17
  have h25 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h24)
  have h26 : p false 0 5 := Classical.byContradiction (fun t => c17914 h t h25 h21 h20 h16 h15 h14 h11 h10 h2 h7 h8)
  have h27 : ¬ p false 3 5 := fun t => c338 h h26 h5 h8 h1 h7 t
  have h28 : p true 3 5 := Classical.byContradiction (fun t => c17 h h27 t)
  have h29 : p false 1 5 := Classical.byContradiction (fun t => c1777 h h11 h20 h16 h15 t h2 h27 h21)
  have h30 : ¬ p true 2 3 := fun t => c749 h h22 _x28 t h28 h23 h17
  have h31 : ¬ p false 2 3 := fun t => c360 h h26 h19 t h8 h1 h29
  exact c12 h h31 h30
theorem c17916 (_x16 : p false 3 4) (_x6 : p false 0 6) (_x37 : p true 3 4) (_x28 : p true 1 2) (_x11 : p false 1 6) (_x14 : ¬ p false 2 5) (_x2 : p false 0 2) (_x8 : p false 1 3) (_x15 : p false 2 6) (_x40 : p true 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : ¬ p false 0 4 := fun t => c218 h t _x2 _x15 _x11 _x8 _x16
  have h3 : ¬ p false 4 6 := fun t => c190 h _x6 _x2 h0 _x8 _x16 t
  have h4 : ¬ p false 2 4 := fun t => c214 h _x6 _x2 t _x16 _x8 _x11
  have h5 : ¬ p true 0 3 := fun t => c17913 h t _x6 _x16 _x28 _x11 _x14 _x2 _x8 _x15 _x40 _x31
  have h6 : p true 0 4 := Classical.byContradiction (fun t => c4 h h2 t)
  have h7 : p true 4 6 := Classical.byContradiction (fun t => c20 h h3 t)
  have h8 : p true 2 4 := Classical.byContradiction (fun t => c13 h h4 t)
  have h9 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h5)
  have h10 : ¬ p false 1 4 := fun t => c220 h h9 _x2 _x15 _x11 t _x16
  have h11 : ¬ p false 5 6 := fun t => c17911 h h9 h4 t _x16 _x11 _x14 _x2 _x8 _x15
  have h12 : p true 5 6 := Classical.byContradiction (fun t => c21 h h11 t)
  have h13 : ¬ p true 3 6 := fun t => c757 h _x31 _x28 h8 _x37 t h12
  have h14 : ¬ p true 0 1 := fun t => c389 h h6 t _x28 h1 h12 h7
  have h15 : ¬ p true 2 3 := fun t => c745 h _x31 _x28 t _x37 h7 h12
  have h16 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h13)
  have h17 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h14)
  have h18 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h15)
  have h19 : p false 0 5 := Classical.byContradiction (fun t => c17914 h t h17 h11 h10 h4 h3 _x6 h2 _x16 _x14 _x8 _x15)
  have h20 : ¬ p false 1 5 := fun t => c328 h h19 _x2 h18 h16 _x11 t
  have h21 : ¬ p false 3 5 := fun t => c338 h h19 _x2 _x15 _x11 _x8 t
  exact c1777 h h2 h10 h4 h3 h20 _x14 h21 h11
theorem c17917 (_x20 : ¬ p false 4 6) (_x10 : ¬ p false 1 5) (_x18 : p false 3 6) (_x21 : ¬ p false 5 6) (_x17 : ¬ p false 3 5) (_x13 : ¬ p false 2 4) (_x16 : ¬ p false 3 4) (_x6 : p false 0 6) (_x11 : p false 1 6) (_x14 : ¬ p false 2 5) (_x2 : p false 0 2) (_x8 : p false 1 3) (_x15 : p false 2 6) (_x19 : ¬ p false 4 5) : False := by
  have h0 : p false 0 4 := Classical.byContradiction (fun t => c1767 h t _x13 _x16 _x20 _x10 _x14 _x17 _x21)
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c1762 h t _x13 _x16 _x20 _x10 _x14 _x17 _x21)
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c17144 h h0 _x8 t)
  have h3 : ¬ p false 0 3 := fun t => c4881 h h0 t h2 _x2
  exact c17417 h _x18 _x21 _x10 _x14 h0 h1 _x6 h3 _x11 _x2 _x15 _x19
theorem c17918 (_x21 : ¬ p false 5 6) (_x5 : p false 0 5) (_x13 : ¬ p false 2 4) (_x6 : p false 0 6) (_x37 : p true 3 4) (_x28 : p true 1 2) (_x11 : p false 1 6) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h1)
  have h3 : ¬ p true 0 2 := fun t => c17782 h t _x36 _x19 _x31
  have h4 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h3)
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h6 : ¬ p false 3 5 := fun t => c338 h _x5 h4 h5 _x11 h2 t
  have h7 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h8 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h9 : ¬ p false 2 5 := fun t => c17906 h t _x36 _x19 _x31
  have h10 : ¬ p false 3 4 := fun t => c17916 h t _x6 _x37 _x28 _x11 h9 h4 h2 h5 h8 _x31
  have h11 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h12 : ¬ p true 3 6 := fun t => c757 h _x31 _x28 h7 _x37 t h11
  have h13 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h12)
  have h14 : ¬ p false 1 5 := fun t => c342 h _x5 h4 h5 h13 h2 t
  have h15 : p false 4 6 := Classical.byContradiction (fun t => c17917 h t h14 h13 _x21 h6 _x13 h10 _x6 _x11 h9 h4 h2 h5 _x19)
  have h16 : ¬ p false 0 4 := fun t => c192 h t h4 h0 h2 h13 h15
  have h17 : p true 0 4 := Classical.byContradiction (fun t => c4 h h16 t)
  have h18 : p false 1 4 := Classical.byContradiction (fun t => c1782 h h16 t _x13 h10 h14 h9 h6 _x21)
  have h19 : ¬ p true 0 3 := fun t => c17886 h _x28 h7 _x37 t h17 h2 h5 h8 _x31
  have h20 : ¬ p false 0 3 := fun t => c224 h t h4 h5 h15 h18 h2
  exact c3 h h20 h19
theorem c17919 (_x5 : p false 0 5) (_x13 : ¬ p false 2 4) (_x6 : p false 0 6) (_x28 : p true 1 2) (_x32 : ¬ p true 1 6) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h2 : p true 3 4 := Classical.byContradiction (fun t => c17915 h t _x28 _x32 _x36 _x19 _x31)
  have h3 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h4 : ¬ p true 0 2 := fun t => c17782 h t _x36 _x19 _x31
  have h5 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h4)
  have h6 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h6)
  have h8 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h9 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h10 : p false 5 6 := Classical.byContradiction (fun t => c17918 h t _x5 _x13 _x6 h2 _x28 h3 _x36 _x19 _x31)
  have h11 : ¬ p false 2 3 := fun t => c324 h _x5 h5 t h7 h3 h10
  have h12 : ¬ p false 0 3 := fun t => c348 h _x5 t h7 h0 h8 h10
  have h13 : ¬ p false 3 6 := fun t => c312 h _x5 h5 h0 h7 t h10
  have h14 : p true 2 3 := Classical.byContradiction (fun t => c12 h h11 t)
  have h15 : p true 0 3 := Classical.byContradiction (fun t => c3 h h12 t)
  have h16 : p true 3 6 := Classical.byContradiction (fun t => c18 h h13 t)
  have h17 : ¬ p true 0 4 := fun t => c117 h t h15 h14 _x28 _x31 h9
  have h18 : ¬ p true 0 1 := fun t => c67 h h15 t _x31 h9 h1 h14
  have h19 : ¬ p true 0 5 := fun t => c125 h t h15 h2 h1 _x28 _x31
  have h20 : ¬ p true 5 6 := fun t => c757 h _x31 _x28 h1 h2 h16 t
  have h21 : ¬ p true 4 6 := fun t => c751 h _x31 _x28 h14 h16 t h9
  exact c1149 h h18 h4 h17 h19 _x32 _x36 h21 h20
theorem c17920 (_x21 : p false 5 6) (_x12 : p false 2 3) (_x3 : p false 0 3) (_x5 : ¬ p false 0 5) (_x34 : p true 2 4) (_x16 : ¬ p false 3 4) (_x6 : p false 0 6) (_x37 : p true 3 4) (_x28 : p true 1 2) (_x11 : p false 1 6) (_x14 : ¬ p false 2 5) (_x2 : p false 0 2) (_x8 : p false 1 3) (_x15 : p false 2 6) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h2 : ¬ p false 3 5 := fun t => c310 h _x6 _x2 h0 _x8 t _x21
  have h3 : ¬ p false 1 5 := fun t => c344 h _x3 _x2 _x15 _x21 t _x8
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h h2 t)
  have h5 : ¬ p true 0 1 := fun t => c27 h h1 t _x28 _x34 _x37 h4
  have h6 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h5)
  have h7 : ¬ p false 1 4 := fun t => c2152 h _x5 _x3 _x11 h0 h6 _x6 _x2 _x12 _x8 t _x15
  have h8 : ¬ p false 0 4 := fun t => c4881 h t _x3 h6 _x2
  have h9 : ¬ p false 4 6 := fun t => c17637 h t _x21 _x3 _x12 _x16 h6 _x6 _x14 h2 _x8 _x15
  exact c1776 h h8 h7 _x16 h9 _x5 h3 _x14 h2
theorem c17921 (_x1 : p false 0 1) (_x18 : p false 3 6) (_x21 : ¬ p false 5 6) (_x12 : p false 2 3) (_x3 : p false 0 3) (_x5 : ¬ p false 0 5) (_x13 : ¬ p false 2 4) (_x16 : ¬ p false 3 4) (_x6 : p false 0 6) (_x11 : p false 1 6) (_x14 : ¬ p false 2 5) (_x2 : p false 0 2) (_x8 : p false 1 3) (_x15 : p false 2 6) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 1 4 := fun t => c2152 h _x5 _x3 _x11 h0 _x1 _x6 _x2 _x12 _x8 t _x15
  have h2 : ¬ p false 0 4 := fun t => c4881 h t _x3 _x1 _x2
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c17635 h _x18 _x21 _x15 _x3 _x12 _x16 _x1 _x6 _x14 t _x5 _x8)
  have h4 : p false 1 5 := Classical.byContradiction (fun t => c15405 h _x21 _x11 _x13 h1 h2 t _x16 _x2 _x14 _x15 _x8)
  exact c326 h _x6 _x2 _x12 h3 h4 _x11
theorem c17922 (_x22 : p true 0 1) (_x25 : p true 0 4) (_x31 : p true 1 5) (_x35 : p true 2 5) (_x27 : ¬ p true 0 6) (_x37 : p true 3 4) (_x36 : ¬ p true 2 6) (_x24 : ¬ p true 0 3) (_x42 : p true 5 6) (_x34 : p true 2 4) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c15350 h _x25 _x34 _x42 _x36 t _x24 _x35 _x31 _x22 _x27 _x37 _x29 _x28)
  exact c31 h _x25 _x22 _x28 _x35 h0 _x37
theorem c17923 (_x13 : ¬ p false 2 4) (_x27 : ¬ p true 0 6) (_x28 : p true 1 2) (_x32 : ¬ p true 1 6) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h2 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h2)
  have h4 : ¬ p true 0 2 := fun t => c17782 h t _x36 _x19 _x31
  have h5 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h4)
  have h6 : ¬ p false 2 5 := fun t => c17906 h t _x36 _x19 _x31
  have h7 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h8 : p true 3 4 := Classical.byContradiction (fun t => c17915 h t _x28 _x32 _x36 _x19 _x31)
  have h9 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h10 : ¬ p false 3 4 := fun t => c17916 h t h9 h8 _x28 h7 h6 h5 h3 h1 h0 _x31
  have h11 : p true 2 5 := Classical.byContradiction (fun t => c14 h h6 t)
  have h12 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h13 : ¬ p false 0 5 := fun t => c17919 h t _x13 h9 _x28 _x32 _x36 _x19 _x31
  have h14 : p true 0 5 := Classical.byContradiction (fun t => c5 h h13 t)
  have h15 : ¬ p true 0 3 := fun t => c125 h h14 t h8 h12 _x28 _x31
  have h16 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h15)
  have h17 : p true 0 4 := Classical.byContradiction (fun t => c17407 h t h16 h5)
  have h18 : ¬ p true 2 3 := fun t => c141 h h14 h17 h8 t _x28 _x31
  have h19 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h18)
  have h20 : ¬ p false 5 6 := fun t => c17920 h t h19 h16 h13 h12 h10 h9 h8 _x28 h7 h6 h5 h3 h1
  have h21 : p true 5 6 := Classical.byContradiction (fun t => c21 h h20 t)
  have h22 : ¬ p true 3 6 := fun t => c757 h _x31 _x28 h12 h8 t h21
  have h23 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h22)
  have h24 : ¬ p false 0 1 := fun t => c17921 h t h23 h20 h19 h16 h13 _x13 h10 h9 h7 h6 h5 h3 h1
  have h25 : p true 0 1 := Classical.byContradiction (fun t => c1 h h24 t)
  exact c17922 h h25 h17 _x31 h11 _x27 h8 _x36 h15 h21 h12 _x28 h2
theorem c17925 (_x21 : p false 5 6) (_x9 : ¬ p false 1 4) (_x20 : ¬ p false 4 6) (_x4 : ¬ p false 0 4) (_x3 : p false 0 3) (_x16 : ¬ p false 3 4) (_x6 : p false 0 6) (_x14 : ¬ p false 2 5) (_x2 : p false 0 2) (_x8 : p false 1 3) (_x15 : p false 2 6) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 3 5 := fun t => c310 h _x6 _x2 h0 _x8 t _x21
  have h2 : ¬ p false 0 5 := fun t => c348 h t _x3 _x8 h0 _x15 _x21
  have h3 : ¬ p false 1 5 := fun t => c344 h _x3 _x2 _x15 _x21 t _x8
  exact c1776 h _x4 _x9 _x16 _x20 h2 h3 _x14 h1
theorem c17926 (_x17 : p false 3 5) (_x12 : p false 2 3) (_x21 : ¬ p false 5 6) (_x9 : ¬ p false 1 4) (_x20 : ¬ p false 4 6) (_x4 : ¬ p false 0 4) (_x16 : ¬ p false 3 4) (_x6 : p false 0 6) (_x11 : p false 1 6) (_x14 : ¬ p false 2 5) (_x2 : p false 0 2) (_x8 : p false 1 3) (_x15 : p false 2 6) : False := by
  have h0 : ¬ p false 0 5 := fun t => c338 h t _x2 _x15 _x11 _x8 _x17
  have h1 : ¬ p false 1 5 := fun t => c326 h _x6 _x2 _x12 _x17 t _x11
  exact c1775 h _x4 _x9 _x16 _x20 h0 h1 _x14 _x21
theorem c17927 (_x3 : p false 0 3) (_x13 : p false 2 4) (_x16 : ¬ p false 3 4) (_x6 : p false 0 6) (_x37 : p true 3 4) (_x28 : p true 1 2) (_x11 : p false 1 6) (_x14 : ¬ p false 2 5) (_x2 : p false 0 2) (_x8 : p false 1 3) (_x15 : p false 2 6) (_x31 : p true 1 5) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : ¬ p false 0 4 := fun t => c232 h t _x3 _x8 _x11 _x15 _x13
  have h2 : ¬ p false 4 6 := fun t => c216 h _x3 _x2 _x13 t _x11 _x8
  have h3 : ¬ p false 1 4 := fun t => c230 h _x6 _x3 _x8 t _x13 _x15
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c20 h h2 t)
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c9 h h3 t)
  have h6 : ¬ p false 5 6 := fun t => c17925 h t h3 h2 h1 _x3 _x16 _x6 _x14 _x2 _x8 _x15
  have h7 : p true 5 6 := Classical.byContradiction (fun t => c21 h h6 t)
  have h8 : ¬ p true 2 3 := fun t => c745 h _x31 _x28 t _x37 h4 h7
  have h9 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h8)
  have h10 : ¬ p false 3 5 := fun t => c17926 h t h9 h6 h3 h2 h1 _x16 _x6 _x11 _x14 _x2 _x8 _x15
  have h11 : ¬ p true 3 6 := fun t => c775 h h5 _x28 h0 h7 t _x37
  have h12 : p false 0 5 := Classical.byContradiction (fun t => c1773 h h1 h3 _x16 h2 t _x14 h10 h6)
  have h13 : p false 1 5 := Classical.byContradiction (fun t => c1772 h h1 h3 _x16 h2 t _x14 h10 h6)
  have h14 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h11)
  exact c342 h h12 _x2 _x15 h14 _x8 h13
theorem c17928 (_x30 : p true 1 4) (_x42 : p true 5 6) (_x38 : p true 3 5) (_x1 : p false 0 1) (_x24 : p true 0 3) (_x13 : p false 2 4) (_x37 : p true 3 4) (_x28 : p true 1 2) (_x35 : p true 2 5) (_x8 : p false 1 3) (_x15 : p false 2 6) : False := by
  have h0 : ¬ p true 0 4 := fun t => c129 h t _x24 _x38 _x35 _x28 _x30
  have h1 : ¬ p true 3 6 := fun t => c775 h _x30 _x28 _x35 _x42 t _x37
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h0)
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h1)
  exact c162 h h2 _x1 _x8 h3 _x15 _x13
theorem c17929 (_x21 : ¬ p false 5 6) (_x38 : p true 3 5) (_x5 : p false 0 5) (_x24 : p true 0 3) (_x13 : p false 2 4) (_x16 : ¬ p false 3 4) (_x6 : p false 0 6) (_x37 : p true 3 4) (_x28 : p true 1 2) (_x14 : ¬ p false 2 5) (_x2 : p false 0 2) (_x8 : p false 1 3) (_x15 : p false 2 6) (_x19 : ¬ p false 4 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h3 : ¬ p true 0 1 := fun t => c33 h _x24 t _x28 h1 h2 _x37
  have h4 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h3)
  have h5 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h6 : ¬ p true 1 4 := fun t => c17928 h t h5 _x38 h4 _x24 _x13 _x37 _x28 h1 _x8 _x15
  have h7 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h6)
  have h8 : ¬ p false 3 6 := fun t => c210 h _x6 _x2 _x13 h7 _x8 t
  have h9 : ¬ p false 2 3 := fun t => c10571 h _x15 h4 _x21 h7 h0 t _x14 _x13 _x6 _x5
  have h10 : ¬ p false 1 5 := fun t => c492 h _x6 _x5 t h7 _x13 _x15
  exact c10491 h h8 _x21 _x19 h10 _x15 h7 _x16 h9 _x14 _x13 _x6
theorem c17930 (_x5 : p false 0 5) (_x3 : ¬ p false 0 3) (_x13 : p false 2 4) (_x16 : ¬ p false 3 4) (_x6 : p false 0 6) (_x37 : p true 3 4) (_x28 : p true 1 2) (_x11 : p false 1 6) (_x14 : ¬ p false 2 5) (_x2 : p false 0 2) (_x8 : p false 1 3) (_x15 : p false 2 6) (_x19 : ¬ p false 4 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h3 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h4 : ¬ p true 0 1 := fun t => c33 h h3 t _x28 h1 h2 _x37
  have h5 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h4)
  have h6 : ¬ p false 3 5 := fun t => c338 h _x5 _x2 _x15 _x11 _x8 t
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c17 h h6 t)
  have h8 : p false 5 6 := Classical.byContradiction (fun t => c17929 h t h7 _x5 h3 _x13 _x16 _x6 _x37 _x28 _x14 _x2 _x8 _x15 _x19)
  have h9 : ¬ p false 2 3 := fun t => c276 h _x5 h5 _x8 t _x15 h8
  have h10 : ¬ p false 3 6 := fun t => c312 h _x5 _x2 h0 _x8 t h8
  have h11 : ¬ p false 0 4 := fun t => c476 h _x5 t _x13 h0 _x11 h8
  have h12 : ¬ p false 4 6 := fun t => c384 h _x5 h5 h0 _x13 t h8
  have h13 : ¬ p false 1 4 := fun t => c396 h _x5 h5 t _x13 _x15 h8
  exact c1619 h _x3 h9 h6 h10 h11 h13 _x19 h12
theorem c17931 (_x27 : ¬ p true 0 6) (_x28 : p true 1 2) (_x32 : ¬ p true 1 6) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c17915 h t _x28 _x32 _x36 _x19 _x31)
  have h2 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h3 : ¬ p false 2 5 := fun t => c17906 h t _x36 _x19 _x31
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c14 h h3 t)
  have h5 : ¬ p true 0 2 := fun t => c17782 h t _x36 _x19 _x31
  have h6 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h5)
  have h7 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h7)
  have h9 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h10 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h11 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h12 : ¬ p false 3 4 := fun t => c17916 h t h11 h1 _x28 h2 h3 h6 h8 h9 h10 _x31
  have h13 : p false 2 4 := Classical.byContradiction (fun t => c17923 h t _x27 _x28 _x32 _x36 _x19 _x31)
  have h14 : ¬ p false 0 3 := fun t => c17927 h t h13 h12 h11 h1 _x28 h2 h3 h6 h8 h9 _x31
  have h15 : p true 0 3 := Classical.byContradiction (fun t => c3 h h14 t)
  have h16 : ¬ p true 0 1 := fun t => c33 h h15 t _x28 h4 h10 h1
  have h17 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h16)
  have h18 : ¬ p false 0 5 := fun t => c17930 h t h14 h13 h12 h11 h1 _x28 h2 h3 h6 h8 h9 _x19
  have h19 : p true 0 5 := Classical.byContradiction (fun t => c5 h h18 t)
  have h20 : ¬ p true 2 4 := fun t => c125 h h19 h15 h1 t _x28 _x31
  have h21 : ¬ p true 1 4 := fun t => c123 h h19 h15 h1 t _x28 h4
  have h22 : p true 2 3 := Classical.byContradiction (fun t => c1205 h h16 h7 h21 _x32 h5 t h20 _x36)
  have h23 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h21)
  have h24 : ¬ p true 0 4 := fun t => c141 h h19 t h1 h22 _x28 _x31
  have h25 : ¬ p false 0 4 := fun t => c13326 h _x19 h2 h23 h11 h0 h9 t h17 h13 h6
  exact c4 h h25 h24
theorem c17932 (_x26 : p true 0 5) (_x24 : p true 0 3) (_x27 : p true 0 6) (_x37 : p true 3 4) (_x28 : p true 1 2) (_x32 : ¬ p true 1 6) (_x35 : p true 2 5) (_x23 : ¬ p true 0 2) (_x29 : ¬ p true 1 3) (_x36 : ¬ p true 2 6) (_x40 : p true 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h1 : ¬ p true 0 1 := fun t => c33 h _x24 t _x28 _x35 _x40 _x37
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h1)
  have h3 : ¬ p true 1 4 := fun t => c15231 h _x40 h2 h0 _x24 _x27 t _x37 _x29 _x28
  have h4 : ¬ p true 2 4 := fun t => c125 h _x26 _x24 _x37 t _x28 _x31
  have h5 : ¬ p false 0 4 := fun t => c14480 h _x40 _x31 _x26 _x35 _x27 t _x24 h3 _x37 _x29 _x28
  have h6 : p true 2 3 := Classical.byContradiction (fun t => c1205 h h1 _x29 h3 _x32 _x23 t h4 _x36)
  have h7 : p true 0 4 := Classical.byContradiction (fun t => c4 h h5 t)
  exact c141 h _x26 h7 _x37 h6 _x28 _x31
theorem c17933 (_x42 : p true 5 6) (_x30 : ¬ p true 1 4) (_x22 : ¬ p true 0 1) (_x24 : p true 0 3) (_x27 : p true 0 6) (_x37 : p true 3 4) (_x28 : p true 1 2) (_x32 : ¬ p true 1 6) (_x35 : p true 2 5) (_x23 : ¬ p true 0 2) (_x29 : ¬ p true 1 3) (_x36 : ¬ p true 2 6) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p true 2 3 := fun t => c355 h _x27 _x24 t _x28 _x31 _x42
  have h1 : ¬ p true 2 4 := fun t => c683 h _x27 _x24 _x37 t _x35 _x42
  exact c1205 h _x22 _x29 _x30 _x32 _x23 h0 h1 _x36
theorem c17934 (_x3 : ¬ p false 0 3) (_x28 : p true 1 2) (_x32 : ¬ p true 1 6) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c17931 h t _x28 _x32 _x36 _x19 _x31)
  have h2 : p true 3 4 := Classical.byContradiction (fun t => c17915 h t _x28 _x32 _x36 _x19 _x31)
  have h3 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h4 : ¬ p false 2 5 := fun t => c17906 h t _x36 _x19 _x31
  have h5 : p true 2 5 := Classical.byContradiction (fun t => c14 h h4 t)
  have h6 : ¬ p true 0 2 := fun t => c17782 h t _x36 _x19 _x31
  have h7 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h6)
  have h8 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h9 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h8)
  have h10 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h11 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h12 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h13 : ¬ p true 0 1 := fun t => c33 h h12 t _x28 h5 h11 h2
  have h14 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h13)
  have h15 : ¬ p true 1 4 := fun t => c15231 h h11 h14 h7 h12 h1 t h2 h8 _x28
  have h16 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h15)
  have h17 : ¬ p true 0 5 := fun t => c17932 h t h12 h1 h2 _x28 _x32 h5 h6 h8 _x36 h11 _x31
  have h18 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h17)
  have h19 : ¬ p false 3 5 := fun t => c338 h h18 h7 h10 h3 h9 t
  have h20 : ¬ p true 5 6 := fun t => c17933 h t h15 h13 h12 h1 h2 _x28 _x32 h5 h6 h8 _x36 _x31
  have h21 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h20)
  have h22 : ¬ p false 2 3 := fun t => c276 h h18 h14 h9 t h10 h21
  have h23 : ¬ p false 3 6 := fun t => c312 h h18 h7 h0 h9 t h21
  have h24 : ¬ p false 2 4 := fun t => c396 h h18 h14 h16 t h10 h21
  have h25 : ¬ p false 4 6 := fun t => c432 h h18 h7 h0 h16 t h21
  have h26 : ¬ p false 0 4 := fun t => c468 h h18 t h16 h0 h10 h21
  exact c1618 h _x3 h22 h19 h23 h26 h24 _x19 h25
theorem c17935 (_x24 : p true 0 3) (_x25 : p true 0 4) (_x27 : p true 0 6) (_x37 : p true 3 4) (_x28 : p true 1 2) (_x32 : ¬ p true 1 6) (_x35 : p true 2 5) (_x23 : ¬ p true 0 2) (_x29 : ¬ p true 1 3) (_x36 : ¬ p true 2 6) (_x40 : p true 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h3 : ¬ p true 0 1 := fun t => c33 h _x24 t _x28 _x35 _x40 _x37
  have h4 : ¬ p true 2 4 := fun t => c17886 h _x28 t _x37 _x24 _x25 h1 h2 _x40 _x31
  have h5 : ¬ p true 2 3 := fun t => c117 h _x25 _x24 t _x28 _x31 _x40
  have h6 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h3)
  have h7 : ¬ p true 1 4 := fun t => c15225 h h4 h6 h0 _x24 _x27 t _x37 _x29 _x28
  exact c1205 h h3 _x29 h7 _x32 _x23 h5 h4 _x36
theorem c17936 (_x34 : p true 2 4) (_x41 : p true 4 6) (_x25 : p true 0 4) (_x3 : p false 0 3) (_x27 : p true 0 6) (_x28 : p true 1 2) (_x8 : p false 1 3) (_x15 : p false 2 6) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 5 6 := fun t => c475 h _x27 _x25 _x34 _x28 _x31 t
  have h2 : ¬ p true 0 5 := fun t => c491 h _x27 t _x31 _x28 _x34 _x41
  have h3 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h1)
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  exact c348 h h4 _x3 _x8 h0 _x15 h3
theorem c17937 (_x30 : ¬ p true 1 4) (_x3 : p false 0 3) (_x27 : p true 0 6) (_x37 : p true 3 4) (_x28 : p true 1 2) (_x32 : ¬ p true 1 6) (_x35 : p true 2 5) (_x23 : ¬ p true 0 2) (_x29 : ¬ p true 1 3) (_x36 : ¬ p true 2 6) (_x40 : p true 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c17407 h t _x3 h0)
  have h2 : ¬ p true 0 3 := fun t => c17935 h t h1 _x27 _x37 _x28 _x32 _x35 _x23 _x29 _x36 _x40 _x31
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h5 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h6 : ¬ p false 4 6 := fun t => c224 h _x3 h0 h4 t h5 h3
  have h7 : p true 4 6 := Classical.byContradiction (fun t => c20 h h6 t)
  have h8 : ¬ p true 0 1 := fun t => c387 h _x27 t _x28 _x35 _x40 h7
  have h9 : ¬ p true 2 4 := fun t => c17936 h t h7 h1 _x3 _x27 _x28 h3 h4 _x31
  have h10 : p true 2 3 := Classical.byContradiction (fun t => c1205 h h8 _x29 _x30 _x32 _x23 t h9 _x36)
  have h11 : ¬ p true 5 6 := fun t => c17825 h h9 h1 h8 _x30 t _x32 _x27 _x37 _x23 _x29 _x36
  have h12 : ¬ p true 0 5 := fun t => c731 h _x27 t _x35 h10 _x37 h7
  have h13 : ¬ p true 3 6 := fun t => c723 h _x27 h1 _x40 _x35 h10 t
  exact c1155 h h8 _x23 h2 h12 _x32 _x36 h13 h11
theorem c17938 (_x28 : p true 1 2) (_x32 : ¬ p true 1 6) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h2 : ¬ p false 2 5 := fun t => c17906 h t _x36 _x19 _x31
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h h2 t)
  have h4 : ¬ p true 0 2 := fun t => c17782 h t _x36 _x19 _x31
  have h5 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h4)
  have h6 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h6)
  have h8 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h9 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h10 : p true 3 4 := Classical.byContradiction (fun t => c17915 h t _x28 _x32 _x36 _x19 _x31)
  have h11 : p true 0 6 := Classical.byContradiction (fun t => c17931 h t _x28 _x32 _x36 _x19 _x31)
  have h12 : p false 0 3 := Classical.byContradiction (fun t => c17934 h t _x28 _x32 _x36 _x19 _x31)
  have h13 : p true 0 4 := Classical.byContradiction (fun t => c17407 h t h12 h5)
  have h14 : p true 1 4 := Classical.byContradiction (fun t => c17937 h t h12 h11 h10 _x28 _x32 h3 h4 h6 _x36 h9 _x31)
  have h15 : ¬ p true 5 6 := fun t => c467 h h11 h13 h14 _x28 h3 t
  have h16 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h15)
  have h17 : ¬ p false 3 5 := fun t => c320 h h12 h5 h0 h1 h16 t
  have h18 : ¬ p false 0 5 := fun t => c348 h t h12 h7 h0 h8 h16
  have h19 : ¬ p false 1 5 := fun t => c344 h h12 h5 h8 h16 t h7
  have h20 : p true 3 5 := Classical.byContradiction (fun t => c17 h h17 t)
  have h21 : p true 0 5 := Classical.byContradiction (fun t => c5 h h18 t)
  have h22 : ¬ p true 0 1 := fun t => c31 h h13 t _x28 h3 h20 h10
  have h23 : ¬ p true 3 6 := fun t => c591 h h11 h13 h14 _x31 h20 t
  have h24 : ¬ p true 4 6 := fun t => c495 h h11 h21 h3 _x28 h14 t
  have h25 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h22)
  have h26 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h23)
  have h27 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h24)
  have h28 : ¬ p false 0 4 := fun t => c4881 h t h12 h25 h5
  have h29 : ¬ p false 3 4 := fun t => c160 h h5 h25 h7 t h27 h8
  have h30 : ¬ p false 2 4 := fun t => c164 h h5 h25 h7 h26 h27 t
  have h31 : ¬ p false 1 4 := fun t => c224 h h12 h5 h8 h27 t h7
  exact c1786 h h28 h31 h30 h29 h18 h19 h2 h17
theorem c17939 (_x20 : p false 4 6) (_x18 : p false 3 6) (_x10 : ¬ p false 1 5) (_x5 : ¬ p false 0 5) (_x17 : ¬ p false 3 5) (_x1 : p false 0 1) (_x3 : p false 0 3) (_x14 : ¬ p false 2 5) (_x2 : p false 0 2) (_x8 : p false 1 3) (_x15 : p false 2 6) : False := by
  have h0 : ¬ p false 0 4 := fun t => c4881 h t _x3 _x1 _x2
  have h1 : ¬ p false 3 4 := fun t => c160 h _x2 _x1 _x8 t _x20 _x15
  have h2 : ¬ p false 2 4 := fun t => c164 h _x2 _x1 _x8 _x18 _x20 t
  have h3 : ¬ p false 1 4 := fun t => c224 h _x3 _x2 _x15 _x20 t _x8
  exact c1786 h h0 h3 h2 h1 _x5 _x10 _x14 _x17
theorem c17940 (_x9 : ¬ p false 1 4) (_x20 : ¬ p false 4 6) (_x10 : ¬ p false 1 5) (_x5 : ¬ p false 0 5) (_x17 : ¬ p false 3 5) (_x4 : ¬ p false 0 4) (_x1 : p false 0 1) (_x3 : p false 0 3) (_x11 : p false 1 6) (_x14 : ¬ p false 2 5) (_x15 : p false 2 6) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c1781 h _x4 _x9 t _x20 _x5 _x10 _x14 _x17)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c1776 h _x4 _x9 t _x20 _x5 _x10 _x14 _x17)
  exact c180 h _x3 _x1 _x11 _x15 h0 h1
theorem c17941 (_x21 : p false 5 6) (_x1 : p false 0 1) (_x30 : p true 1 4) (_x3 : p false 0 3) (_x27 : p true 0 6) (_x11 : p false 1 6) (_x14 : ¬ p false 2 5) (_x2 : p false 0 2) (_x8 : p false 1 3) (_x15 : p false 2 6) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 0 4 := fun t => c4881 h t _x3 _x1 _x2
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c17407 h t _x3 _x2)
  have h3 : ¬ p false 3 5 := fun t => c320 h _x3 _x2 h0 _x11 _x21 t
  have h4 : ¬ p false 0 5 := fun t => c348 h t _x3 _x8 h0 _x15 _x21
  have h5 : ¬ p false 1 5 := fun t => c344 h _x3 _x2 _x15 _x21 t _x8
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h h3 t)
  have h7 : ¬ p true 3 6 := fun t => c591 h _x27 h2 _x30 _x31 h6 t
  have h8 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h7)
  have h9 : ¬ p false 4 6 := fun t => c17939 h t h8 h5 h4 h3 _x1 _x3 _x14 _x2 _x8 _x15
  have h10 : p false 1 4 := Classical.byContradiction (fun t => c17940 h t h9 h5 h4 h3 h1 _x1 _x3 _x11 _x14 _x15)
  have h11 : ¬ p false 3 4 := fun t => c220 h _x3 _x2 _x15 _x11 h10 t
  have h12 : ¬ p false 2 4 := fun t => c168 h _x3 _x1 h10 t _x15 h8
  exact c1771 h h1 h12 h11 h9 h4 h5 _x14 h3
theorem c17942 (_x5 : ¬ p false 0 5) (_x9 : p false 1 4) (_x20 : ¬ p false 4 6) (_x21 : ¬ p false 5 6) (_x1 : p false 0 1) (_x30 : p true 1 4) (_x3 : p false 0 3) (_x27 : p true 0 6) (_x11 : p false 1 6) (_x14 : ¬ p false 2 5) (_x2 : p false 0 2) (_x15 : p false 2 6) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p false 3 4 := fun t => c220 h _x3 _x2 _x15 _x11 _x9 t
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c16 h h0 t)
  have h2 : ¬ p false 0 4 := fun t => c4881 h t _x3 _x1 _x2
  have h3 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h4 : ¬ p true 3 6 := fun t => c613 h _x27 h3 _x31 _x30 h1 t
  have h5 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h4)
  have h6 : ¬ p false 2 4 := fun t => c168 h _x3 _x1 _x9 t _x15 h5
  have h7 : p false 3 5 := Classical.byContradiction (fun t => c1768 h h2 h6 h0 _x20 _x5 _x14 t _x21)
  have h8 : p false 1 5 := Classical.byContradiction (fun t => c1770 h h2 h6 h0 _x20 _x5 t _x14 _x21)
  exact c340 h _x3 _x2 _x15 _x11 h8 h7
theorem c17943 (_x9 : p false 1 4) (_x20 : ¬ p false 4 6) (_x1 : p false 0 1) (_x30 : p true 1 4) (_x3 : p false 0 3) (_x27 : p true 0 6) (_x11 : p false 1 6) (_x14 : ¬ p false 2 5) (_x2 : p false 0 2) (_x8 : p false 1 3) (_x15 : p false 2 6) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p false 5 6 := fun t => c17941 h t _x1 _x30 _x3 _x27 _x11 _x14 _x2 _x8 _x15 _x31
  have h1 : p true 5 6 := Classical.byContradiction (fun t => c21 h h0 t)
  have h2 : ¬ p false 0 4 := fun t => c4881 h t _x3 _x1 _x2
  have h3 : p true 0 4 := Classical.byContradiction (fun t => c17407 h t _x3 _x2)
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h5 : ¬ p false 3 4 := fun t => c220 h _x3 _x2 _x15 _x11 _x9 t
  have h6 : p true 3 4 := Classical.byContradiction (fun t => c16 h h5 t)
  have h7 : ¬ p true 2 3 := fun t => c715 h _x27 h3 h6 t h4 h1
  have h8 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h7)
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c17942 h t _x9 _x20 h0 _x1 _x30 _x3 _x27 _x11 _x14 _x2 _x15 _x31)
  have h10 : ¬ p false 3 5 := fun t => c338 h h9 _x2 _x15 _x11 _x8 t
  have h11 : ¬ p false 1 5 := fun t => c360 h h9 _x3 h8 _x15 _x11 t
  have h12 : p true 3 5 := Classical.byContradiction (fun t => c17 h h10 t)
  have h13 : ¬ p false 3 6 := fun t => c17488 h h5 h11 h0 _x3 _x14 _x1 h10 _x20 t h2 _x15
  have h14 : ¬ p true 3 6 := fun t => c591 h _x27 h3 _x30 _x31 h12 t
  exact c18 h h13 h14
theorem c17944 (_x5 : p false 0 5) (_x20 : ¬ p false 4 6) (_x1 : p false 0 1) (_x30 : p true 1 4) (_x3 : p false 0 3) (_x27 : p true 0 6) (_x11 : p false 1 6) (_x14 : ¬ p false 2 5) (_x2 : p false 0 2) (_x8 : p false 1 3) (_x15 : p false 2 6) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p false 1 4 := fun t => c17943 h t _x20 _x1 _x30 _x3 _x27 _x11 _x14 _x2 _x8 _x15 _x31
  have h1 : ¬ p false 5 6 := fun t => c17941 h t _x1 _x30 _x3 _x27 _x11 _x14 _x2 _x8 _x15 _x31
  have h2 : ¬ p false 0 4 := fun t => c4881 h t _x3 _x1 _x2
  have h3 : p true 0 4 := Classical.byContradiction (fun t => c17407 h t _x3 _x2)
  have h4 : ¬ p false 3 5 := fun t => c338 h _x5 _x2 _x15 _x11 _x8 t
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17 h h4 t)
  have h6 : ¬ p true 3 6 := fun t => c591 h _x27 h3 _x30 _x31 h5 t
  have h7 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h6)
  have h8 : ¬ p false 1 5 := fun t => c342 h _x5 _x2 _x15 h7 _x8 t
  have h9 : p false 2 4 := Classical.byContradiction (fun t => c1777 h h2 h0 t _x20 h8 _x14 h4 h1)
  have h10 : p false 3 4 := Classical.byContradiction (fun t => c1772 h h2 h0 t _x20 h8 _x14 h4 h1)
  exact c180 h _x3 _x1 _x11 _x15 h9 h10
theorem c17945 (_x17 : ¬ p false 3 5) (_x5 : ¬ p false 0 5) (_x9 : ¬ p false 1 4) (_x20 : ¬ p false 4 6) (_x21 : ¬ p false 5 6) (_x1 : p false 0 1) (_x3 : p false 0 3) (_x11 : p false 1 6) (_x14 : ¬ p false 2 5) (_x2 : p false 0 2) (_x15 : p false 2 6) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 0 4 := fun t => c4881 h t _x3 _x1 _x2
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c1773 h h1 _x9 t _x20 _x5 _x14 _x17 _x21)
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c2261 h t h1 _x9 _x21 _x17 _x3 _x2 _x5 _x11 h0 _x14)
  exact c180 h _x3 _x1 _x11 _x15 h3 h2
theorem c17946 (_x20 : ¬ p false 4 6) (_x1 : p false 0 1) (_x30 : p true 1 4) (_x3 : p false 0 3) (_x27 : p true 0 6) (_x11 : p false 1 6) (_x14 : ¬ p false 2 5) (_x2 : p false 0 2) (_x8 : p false 1 3) (_x15 : p false 2 6) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p false 5 6 := fun t => c17941 h t _x1 _x30 _x3 _x27 _x11 _x14 _x2 _x8 _x15 _x31
  have h1 : ¬ p false 0 4 := fun t => c4881 h t _x3 _x1 _x2
  have h2 : ¬ p false 1 4 := fun t => c17943 h t _x20 _x1 _x30 _x3 _x27 _x11 _x14 _x2 _x8 _x15 _x31
  have h3 : ¬ p false 0 5 := fun t => c17944 h t _x20 _x1 _x30 _x3 _x27 _x11 _x14 _x2 _x8 _x15 _x31
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c17945 h t h3 h2 _x20 h0 _x1 _x3 _x11 _x14 _x2 _x15)
  have h5 : ¬ p false 1 5 := fun t => c340 h _x3 _x2 _x15 _x11 t h4
  have h6 : p false 3 4 := Classical.byContradiction (fun t => c1775 h h1 h2 t _x20 h3 h5 _x14 h0)
  have h7 : p false 2 4 := Classical.byContradiction (fun t => c1780 h h1 h2 t _x20 h3 h5 _x14 h0)
  exact c180 h _x3 _x1 _x11 _x15 h7 h6
theorem c17947 (_x1 : p false 0 1) (_x30 : p true 1 4) (_x3 : p false 0 3) (_x27 : p true 0 6) (_x11 : p false 1 6) (_x14 : ¬ p false 2 5) (_x2 : p false 0 2) (_x8 : p false 1 3) (_x15 : p false 2 6) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c17407 h t _x3 _x2)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : ¬ p false 0 4 := fun t => c4881 h t _x3 _x1 _x2
  have h4 : ¬ p false 5 6 := fun t => c17941 h t _x1 _x30 _x3 _x27 _x11 _x14 _x2 _x8 _x15 _x31
  have h5 : p true 5 6 := Classical.byContradiction (fun t => c21 h h4 t)
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c17946 h t _x1 _x30 _x3 _x27 _x11 _x14 _x2 _x8 _x15 _x31)
  have h7 : ¬ p false 3 4 := fun t => c160 h _x2 _x1 _x8 t h6 _x15
  have h8 : ¬ p false 2 4 := fun t => c216 h _x3 _x2 t h6 _x11 _x8
  have h9 : ¬ p false 1 4 := fun t => c224 h _x3 _x2 _x15 h6 t _x8
  have h10 : p true 3 4 := Classical.byContradiction (fun t => c16 h h7 t)
  have h11 : p false 1 5 := Classical.byContradiction (fun t => c15405 h h4 _x11 h8 h9 h3 t h7 _x2 _x14 _x15 _x8)
  have h12 : ¬ p true 2 3 := fun t => c715 h _x27 h1 h10 t h2 h5
  have h13 : ¬ p false 3 5 := fun t => c340 h _x3 _x2 _x15 _x11 h11 t
  have h14 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h12)
  have h15 : p false 0 5 := Classical.byContradiction (fun t => c2261 h h8 h3 h9 h4 h13 _x3 _x2 t _x11 h0 _x14)
  exact c360 h h15 _x3 h14 _x15 _x11 h11
theorem c17948 (_x20 : p false 4 6) (_x4 : ¬ p false 0 4) (_x22 : p true 0 1) (_x30 : p true 1 4) (_x3 : p false 0 3) (_x27 : p true 0 6) (_x11 : p false 1 6) (_x14 : ¬ p false 2 5) (_x2 : p false 0 2) (_x8 : p false 1 3) (_x15 : p false 2 6) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : ¬ p false 3 4 := fun t => c200 h _x3 _x2 h0 _x11 _x20 t
  have h3 : ¬ p false 2 4 := fun t => c216 h _x3 _x2 t _x20 _x11 _x8
  have h4 : ¬ p false 1 4 := fun t => c224 h _x3 _x2 _x15 _x20 t _x8
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c13 h h3 t)
  have h6 : ¬ p true 5 6 := fun t => c395 h _x27 _x22 _x30 h5 h1 t
  have h7 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h6)
  have h8 : ¬ p false 3 5 := fun t => c320 h _x3 _x2 h0 _x11 h7 t
  have h9 : ¬ p false 0 5 := fun t => c348 h t _x3 _x8 h0 _x15 h7
  have h10 : ¬ p false 1 5 := fun t => c344 h _x3 _x2 _x15 h7 t _x8
  exact c1786 h _x4 h4 h3 h2 h9 h10 _x14 h8
theorem c17949 (_x38 : p true 3 5) (_x41 : p true 4 6) (_x22 : p true 0 1) (_x30 : p true 1 4) (_x27 : p true 0 6) (_x35 : p true 2 5) (_x23 : ¬ p true 0 2) (_x29 : ¬ p true 1 3) (_x36 : ¬ p true 2 6) (_x40 : p true 4 5) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p true 2 4 := fun t => c407 h _x27 _x22 _x31 _x35 t _x41
  have h1 : ¬ p true 0 3 := fun t => c571 h _x27 t _x38 _x31 _x30 _x41
  have h2 : ¬ p true 3 4 := fun t => c527 h _x27 _x22 _x31 _x38 t _x41
  exact c16405 h _x40 _x36 h1 _x23 _x30 h2 _x38 h0 _x41 _x27 _x29 _x35 _x22
theorem c17950 (_x37 : ¬ p true 3 4) (_x42 : p true 5 6) (_x38 : ¬ p true 3 5) (_x34 : ¬ p true 2 4) (_x1 : ¬ p false 0 1) (_x30 : p true 1 4) (_x25 : p true 0 4) (_x27 : p true 0 6) (_x28 : ¬ p true 1 2) (_x23 : ¬ p true 0 2) (_x29 : ¬ p true 1 3) (_x36 : ¬ p true 2 6) (_x31 : p true 1 5) : False := by
  have h0 : p true 0 3 := Classical.byContradiction (fun t => c17857 h _x42 _x38 _x27 _x37 _x30 t _x1 _x23 _x29 _x36 _x31)
  have h1 : p true 3 6 := Classical.byContradiction (fun t => c1452 h _x23 _x28 _x34 _x36 _x29 _x37 _x38 t)
  exact c585 h _x25 h0 h1 _x42 _x31 _x30
theorem c17951 (_x30 : p true 1 4) (_x3 : p false 0 3) (_x27 : p true 0 6) (_x28 : ¬ p true 1 2) (_x11 : p false 1 6) (_x14 : ¬ p false 2 5) (_x23 : ¬ p true 0 2) (_x29 : ¬ p true 1 3) (_x36 : ¬ p true 2 6) (_x40 : p true 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c17407 h t _x3 h1)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h6 : ¬ p false 0 1 := fun t => c17947 h t _x30 _x3 _x27 _x11 _x14 h1 h4 h5 _x31
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c1 h h6 t)
  have h8 : ¬ p false 0 4 := fun t => c17144 h t h4 h6
  have h9 : ¬ p false 4 6 := fun t => c17948 h t h8 h7 _x30 _x3 _x27 _x11 _x14 h1 h4 h5
  have h10 : p true 4 6 := Classical.byContradiction (fun t => c20 h h9 t)
  have h11 : ¬ p true 2 4 := fun t => c407 h _x27 h7 _x31 h3 t h10
  have h12 : ¬ p true 3 5 := fun t => c17949 h t h10 h7 _x30 _x27 h3 _x23 _x29 _x36 _x40 _x31
  have h13 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h12)
  have h14 : ¬ p false 5 6 := fun t => c320 h _x3 h1 h0 _x11 t h13
  have h15 : p true 5 6 := Classical.byContradiction (fun t => c21 h h14 t)
  have h16 : p true 3 4 := Classical.byContradiction (fun t => c17950 h t h15 h12 h11 h6 _x30 h2 _x27 _x28 _x23 _x29 _x36 _x31)
  have h17 : ¬ p true 3 6 := fun t => c531 h _x27 h7 _x31 _x40 h16 t
  have h18 : ¬ p true 0 3 := fun t => c537 h t h7 _x31 h15 h10 h16
  exact c1454 h _x23 _x28 h11 _x36 h18 _x29 h12 h17
theorem c17952 (_x22 : p true 0 1) (_x37 : p true 3 4) (_x41 : p true 4 6) (_x9 : p false 1 4) (_x3 : p false 0 3) (_x27 : p true 0 6) (_x11 : p false 1 6) (_x35 : p true 2 5) (_x2 : p false 0 2) (_x40 : p true 4 5) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p true 2 4 := fun t => c407 h _x27 _x22 _x31 _x35 t _x41
  have h1 : ¬ p true 3 6 := fun t => c531 h _x27 _x22 _x31 _x40 _x37 t
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h0)
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h1)
  exact c212 h _x3 _x2 h2 _x9 _x11 h3
theorem c17953 (_x34 : ¬ p true 2 4) (_x22 : ¬ p true 0 1) (_x30 : ¬ p true 1 4) (_x3 : p false 0 3) (_x27 : p true 0 6) (_x32 : ¬ p true 1 6) (_x35 : p true 2 5) (_x23 : ¬ p true 0 2) (_x29 : ¬ p true 1 3) (_x36 : ¬ p true 2 6) (_x40 : p true 4 5) : False := by
  have h0 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c17407 h t _x3 h1)
  have h3 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h5 : p true 2 3 := Classical.byContradiction (fun t => c1205 h _x22 _x29 _x30 _x32 _x23 t _x34 _x36)
  have h6 : ¬ p false 3 6 := fun t => c212 h _x3 h1 h4 h0 h3 t
  have h7 : ¬ p true 3 6 := fun t => c723 h _x27 h2 _x40 _x35 h5 t
  exact c18 h h6 h7
theorem c17955 (_x21 : p false 5 6) (_x13 : ¬ p false 2 4) (_x4 : ¬ p false 0 4) (_x16 : ¬ p false 3 4) (_x20 : ¬ p false 4 6) (_x3 : p false 0 3) (_x11 : p false 1 6) (_x14 : ¬ p false 2 5) (_x2 : p false 0 2) (_x8 : p false 1 3) (_x15 : p false 2 6) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 3 5 := fun t => c320 h _x3 _x2 h0 _x11 _x21 t
  have h2 : ¬ p false 0 5 := fun t => c348 h t _x3 _x8 h0 _x15 _x21
  have h3 : ¬ p false 1 5 := fun t => c344 h _x3 _x2 _x15 _x21 t _x8
  exact c1771 h _x4 _x13 _x16 _x20 h2 h3 _x14 h1
theorem c17956 (_x17 : ¬ p false 3 5) (_x21 : ¬ p false 5 6) (_x13 : ¬ p false 2 4) (_x18 : p false 3 6) (_x4 : ¬ p false 0 4) (_x16 : ¬ p false 3 4) (_x20 : ¬ p false 4 6) (_x3 : p false 0 3) (_x14 : ¬ p false 2 5) (_x15 : p false 2 6) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c1768 h _x4 _x13 _x16 _x20 t _x14 _x17 _x21)
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c1767 h _x4 _x13 _x16 _x20 t _x14 _x17 _x21)
  exact c368 h h1 _x3 _x18 _x15 h0 h2
theorem c17957 (_x18 : p false 3 6) (_x1 : p false 0 1) (_x9 : p false 1 4) (_x3 : p false 0 3) (_x11 : p false 1 6) (_x14 : ¬ p false 2 5) (_x2 : p false 0 2) (_x8 : p false 1 3) (_x15 : p false 2 6) : False := by
  have h0 : ¬ p false 0 4 := fun t => c4881 h t _x3 _x1 _x2
  have h1 : ¬ p false 3 4 := fun t => c220 h _x3 _x2 _x15 _x11 _x9 t
  have h2 : ¬ p false 4 6 := fun t => c224 h _x3 _x2 _x15 t _x9 _x8
  have h3 : ¬ p false 2 4 := fun t => c168 h _x3 _x1 _x9 t _x15 _x18
  have h4 : ¬ p false 5 6 := fun t => c17955 h t h3 h0 h1 h2 _x3 _x11 _x14 _x2 _x8 _x15
  have h5 : p false 3 5 := Classical.byContradiction (fun t => c17956 h t h4 h3 _x18 h0 h1 h2 _x3 _x14 _x15)
  have h6 : ¬ p false 0 5 := fun t => c338 h t _x2 _x15 _x11 _x8 h5
  have h7 : ¬ p false 1 5 := fun t => c340 h _x3 _x2 _x15 _x11 t h5
  exact c1770 h h0 h3 h1 h2 h6 h7 _x14 h4
theorem c17958 (_x3 : p false 0 3) (_x27 : p true 0 6) (_x28 : ¬ p true 1 2) (_x32 : ¬ p true 1 6) (_x14 : ¬ p false 2 5) (_x23 : ¬ p true 0 2) (_x29 : ¬ p true 1 3) (_x36 : ¬ p true 2 6) (_x40 : p true 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h5 : p true 0 4 := Classical.byContradiction (fun t => c17407 h t _x3 h2)
  have h6 : ¬ p true 1 4 := fun t => c17951 h t _x3 _x27 _x28 h0 _x14 _x23 _x29 _x36 _x40 _x31
  have h7 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h6)
  have h8 : ¬ p false 4 6 := fun t => c224 h _x3 h2 h4 t h7 h3
  have h9 : ¬ p false 3 4 := fun t => c220 h _x3 h2 h4 h0 h7 t
  have h10 : p true 4 6 := Classical.byContradiction (fun t => c20 h h8 t)
  have h11 : p true 3 4 := Classical.byContradiction (fun t => c16 h h9 t)
  have h12 : ¬ p true 0 1 := fun t => c17952 h t h11 h10 h7 _x3 _x27 h0 h1 h2 _x40 _x31
  have h13 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h12)
  have h14 : p true 2 4 := Classical.byContradiction (fun t => c17953 h t h12 h6 _x3 _x27 _x32 h1 _x23 _x29 _x36 _x40)
  have h15 : ¬ p false 3 6 := fun t => c17957 h t h13 h7 _x3 h0 _x14 h2 h3 h4
  have h16 : p true 3 6 := Classical.byContradiction (fun t => c18 h h15 t)
  have h17 : ¬ p true 0 5 := fun t => c733 h _x27 t h1 h14 h11 h16
  have h18 : ¬ p true 3 5 := fun t => c711 h _x27 h5 h14 h1 t h16
  have h19 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h17)
  have h20 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h18)
  exact c338 h h19 h2 h4 h0 h3 h20
theorem c17959 (_x26 : p true 0 5) (_x22 : ¬ p true 0 1) (_x39 : p true 3 6) (_x37 : p true 3 4) (_x33 : ¬ p true 2 3) (_x27 : p true 0 6) (_x32 : ¬ p true 1 6) (_x35 : p true 2 5) (_x23 : ¬ p true 0 2) (_x29 : ¬ p true 1 3) (_x36 : ¬ p true 2 6) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p true 2 4 := fun t => c733 h _x27 _x26 _x35 t _x37 _x39
  have h1 : ¬ p true 1 4 := fun t => c613 h _x27 _x26 _x31 t _x37 _x39
  exact c1205 h _x22 _x29 h1 _x32 _x23 _x33 h0 _x36
theorem c17960 (_x39 : p true 3 6) (_x37 : p true 3 4) (_x33 : ¬ p true 2 3) (_x41 : p true 4 6) (_x27 : p true 0 6) (_x32 : ¬ p true 1 6) (_x35 : p true 2 5) (_x23 : ¬ p true 0 2) (_x29 : ¬ p true 1 3) (_x36 : ¬ p true 2 6) (_x40 : p true 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h1 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h5 : ¬ p true 0 1 := fun t => c531 h _x27 t _x31 _x40 _x37 _x39
  have h6 : ¬ p true 0 5 := fun t => c17959 h t h5 _x39 _x37 _x33 _x27 _x32 _x35 _x23 _x29 _x36 _x31
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h6)
  have h8 : ¬ p false 3 5 := fun t => c338 h h7 h2 h4 h1 h3 t
  have h9 : ¬ p false 5 6 := fun t => c324 h h7 h2 h0 h3 h1 t
  have h10 : p true 3 5 := Classical.byContradiction (fun t => c17 h h8 t)
  have h11 : p true 5 6 := Classical.byContradiction (fun t => c21 h h9 t)
  exact c2332 h _x37 h10 h11 _x41 _x40 _x39
theorem c17961 (_x5 : p false 0 5) (_x25 : p true 0 4) (_x37 : p true 3 4) (_x12 : p false 2 3) (_x41 : p true 4 6) (_x24 : p true 0 3) (_x27 : p true 0 6) (_x11 : p false 1 6) (_x23 : ¬ p true 0 2) (_x29 : ¬ p true 1 3) (_x36 : ¬ p true 2 6) (_x40 : p true 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h3 : ¬ p false 3 5 := fun t => c338 h _x5 h0 h2 _x11 h1 t
  have h4 : ¬ p false 5 6 := fun t => c324 h _x5 h0 _x12 h1 _x11 t
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17 h h3 t)
  have h6 : p true 5 6 := Classical.byContradiction (fun t => c21 h h4 t)
  have h7 : ¬ p true 1 4 := fun t => c571 h _x27 _x24 h5 _x31 t _x41
  exact c17840 h _x24 _x25 _x37 _x41 h7 _x27 h6 _x23 _x29 _x36 _x40 _x31
theorem c17962 (_x38 : p true 3 5) (_x37 : p true 3 4) (_x33 : ¬ p true 2 3) (_x41 : p true 4 6) (_x24 : p true 0 3) (_x27 : p true 0 6) (_x32 : ¬ p true 1 6) (_x23 : ¬ p true 0 2) (_x29 : ¬ p true 1 3) (_x36 : ¬ p true 2 6) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p true 1 4 := fun t => c571 h _x27 _x24 _x38 _x31 t _x41
  have h1 : ¬ p true 0 1 := fun t => c527 h _x27 t _x31 _x38 _x37 _x41
  have h2 : ¬ p true 2 4 := fun t => c17798 h _x24 _x33 _x32 h1 _x27 t _x41 _x38 _x23 _x29 _x36 _x31
  exact c1205 h h1 _x29 h0 _x32 _x23 _x33 h2 _x36
theorem c17963 (_x21 : p false 5 6) (_x17 : p false 3 5) (_x5 : ¬ p false 0 5) (_x20 : ¬ p false 4 6) (_x9 : p false 1 4) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 2 5 := fun t => c17906 h t _x36 _x19 _x31
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h h1 t)
  have h3 : ¬ p true 0 2 := fun t => c17782 h t _x36 _x19 _x31
  have h4 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h3)
  have h5 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h5)
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c17615 h _x21 t _x9 _x20 h2 _x17 _x5 _x36 _x19 _x31)
  exact c310 h h7 h4 h0 h6 _x17 _x21
theorem c17964 (_x37 : p true 3 4) (_x20 : ¬ p false 4 6) (_x9 : p false 1 4) (_x27 : p true 0 6) (_x32 : ¬ p true 1 6) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h1 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h2 : ¬ p true 0 2 := fun t => c17782 h t _x36 _x19 _x31
  have h3 : ¬ p false 2 5 := fun t => c17906 h t _x36 _x19 _x31
  have h4 : ¬ p true 1 2 := fun t => c17938 h t _x32 _x36 _x19 _x31
  have h5 : ¬ p false 0 3 := fun t => c17958 h t _x27 h4 _x32 h3 h2 h1 _x36 h0 _x31
  have h6 : p true 0 3 := Classical.byContradiction (fun t => c3 h h5 t)
  have h7 : p true 2 5 := Classical.byContradiction (fun t => c14 h h3 t)
  have h8 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h9 : ¬ p true 2 3 := fun t => c675 h _x27 h6 t h7 h0 h8
  have h10 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h9)
  have h11 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h12 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h2)
  have h13 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h1)
  have h14 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h15 : ¬ p true 3 6 := fun t => c17960 h t _x37 h9 h8 _x27 _x32 h7 h2 h1 _x36 h0 _x31
  have h16 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h15)
  have h17 : ¬ p false 0 4 := fun t => c222 h t h12 h14 h16 h13 _x9
  have h18 : p true 0 4 := Classical.byContradiction (fun t => c4 h h17 t)
  have h19 : ¬ p false 0 5 := fun t => c17961 h t h18 _x37 h10 h8 h6 _x27 h11 h2 h1 _x36 h0 _x31
  have h20 : ¬ p true 3 5 := fun t => c17962 h t _x37 h9 h8 h6 _x27 _x32 h2 h1 _x36 _x31
  have h21 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h20)
  have h22 : ¬ p false 5 6 := fun t => c17963 h t h21 h19 _x20 _x9 _x36 _x19 _x31
  have h23 : p true 5 6 := Classical.byContradiction (fun t => c21 h h22 t)
  have h24 : ¬ p true 1 4 := fun t => c563 h _x27 h6 _x37 t _x31 h23
  exact c17840 h h6 h18 _x37 h8 h24 _x27 h23 h2 h1 _x36 h0 _x31
theorem c17965 (_x1 : ¬ p false 0 1) (_x21 : ¬ p false 5 6) (_x17 : p false 3 5) (_x6 : ¬ p false 0 6) (_x16 : p false 3 4) (_x41 : p true 4 6) (_x3 : ¬ p false 0 3) (_x27 : p true 0 6) (_x11 : p false 1 6) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h1 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h1)
  have h3 : ¬ p true 0 2 := fun t => c17782 h t _x36 _x19 _x31
  have h4 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h3)
  have h5 : ¬ p false 0 4 := fun t => c218 h t h4 h0 _x11 h2 _x16
  have h6 : ¬ p false 2 5 := fun t => c17906 h t _x36 _x19 _x31
  have h7 : p true 2 5 := Classical.byContradiction (fun t => c14 h h6 t)
  have h8 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h9 : p false 1 5 := Classical.byContradiction (fun t => c1069 h _x1 _x3 h5 _x6 t h6 _x19 _x21)
  have h10 : ¬ p true 2 4 := fun t => c407 h _x27 h8 _x31 h7 t _x41
  have h11 : ¬ p false 2 4 := fun t => c856 h _x11 h9 _x17 _x16 t h0
  exact c13 h h11 h10
theorem c17966 (_x17 : p false 3 5) (_x20 : ¬ p false 4 6) (_x9 : p false 1 4) (_x27 : p true 0 6) (_x32 : ¬ p true 1 6) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h2 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h3 : ¬ p true 0 2 := fun t => c17782 h t _x36 _x19 _x31
  have h4 : ¬ p false 2 5 := fun t => c17906 h t _x36 _x19 _x31
  have h5 : ¬ p true 1 2 := fun t => c17938 h t _x32 _x36 _x19 _x31
  have h6 : ¬ p false 0 3 := fun t => c17958 h t _x27 h5 _x32 h4 h3 h2 _x36 h1 _x31
  have h7 : p true 0 3 := Classical.byContradiction (fun t => c3 h h6 t)
  have h8 : p true 2 5 := Classical.byContradiction (fun t => c14 h h4 t)
  have h9 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h10 : ¬ p true 2 3 := fun t => c675 h _x27 h7 t h8 h1 h9
  have h11 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h10)
  have h12 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h13 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h3)
  have h14 : ¬ p true 3 4 := fun t => c17964 h t _x20 _x9 _x27 _x32 _x36 _x19 _x31
  have h15 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h14)
  have h16 : ¬ p false 0 6 := fun t => c206 h t h13 h11 h15 _x9 h12
  have h17 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h2)
  have h18 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h19 : ¬ p false 0 5 := fun t => c338 h t h13 h18 h12 h17 _x17
  have h20 : ¬ p false 5 6 := fun t => c786 h _x9 h0 h18 t _x17 h15
  have h21 : p true 0 5 := Classical.byContradiction (fun t => c5 h h19 t)
  have h22 : p true 5 6 := Classical.byContradiction (fun t => c21 h h20 t)
  have h23 : p false 0 1 := Classical.byContradiction (fun t => c17965 h t h20 _x17 h16 h15 h9 h6 _x27 h12 _x36 _x19 _x31)
  have h24 : ¬ p false 3 6 := fun t => c172 h h13 h23 _x9 h15 t h18
  have h25 : p true 3 6 := Classical.byContradiction (fun t => c18 h h24 t)
  have h26 : ¬ p true 0 1 := fun t => c533 h h7 t _x31 h1 h9 h25
  have h27 : ¬ p true 2 4 := fun t => c13328 h h7 h21 t h14 h8 h1 h22 h25
  have h28 : p true 1 4 := Classical.byContradiction (fun t => c1205 h h26 h2 t _x32 h3 h10 h27 _x36)
  exact c583 h h21 h7 h25 h9 h28 _x31
theorem c17967 (_x20 : ¬ p false 4 6) (_x9 : p false 1 4) (_x27 : p true 0 6) (_x32 : ¬ p true 1 6) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h1 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h2 : ¬ p true 0 2 := fun t => c17782 h t _x36 _x19 _x31
  have h3 : ¬ p false 2 5 := fun t => c17906 h t _x36 _x19 _x31
  have h4 : ¬ p true 1 2 := fun t => c17938 h t _x32 _x36 _x19 _x31
  have h5 : ¬ p false 0 3 := fun t => c17958 h t _x27 h4 _x32 h3 h2 h1 _x36 h0 _x31
  have h6 : p true 0 3 := Classical.byContradiction (fun t => c3 h h5 t)
  have h7 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h8 : p true 2 5 := Classical.byContradiction (fun t => c14 h h3 t)
  have h9 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h2)
  have h10 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h1)
  have h11 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h12 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h13 : ¬ p true 2 3 := fun t => c675 h _x27 h6 t h8 h0 h12
  have h14 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h13)
  have h15 : ¬ p true 3 4 := fun t => c17964 h t _x20 _x9 _x27 _x32 _x36 _x19 _x31
  have h16 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h15)
  have h17 : ¬ p false 0 4 := fun t => c218 h t h9 h11 h7 h10 h16
  have h18 : ¬ p false 0 6 := fun t => c206 h t h9 h14 h16 _x9 h7
  have h19 : ¬ p false 3 5 := fun t => c17966 h t _x20 _x9 _x27 _x32 _x36 _x19 _x31
  have h20 : p true 3 5 := Classical.byContradiction (fun t => c17 h h19 t)
  have h21 : ¬ p true 1 4 := fun t => c571 h _x27 h6 h20 _x31 t h12
  have h22 : ¬ p true 2 4 := fun t => c691 h _x27 h6 h20 h8 t h12
  have h23 : p true 0 1 := Classical.byContradiction (fun t => c1205 h t h1 h21 _x32 h2 h13 h22 _x36)
  have h24 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h22)
  have h25 : ¬ p true 3 6 := fun t => c533 h h6 h23 _x31 h0 h12 t
  have h26 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h25)
  have h27 : ¬ p false 0 1 := fun t => c172 h h9 t _x9 h16 h26 h11
  have h28 : p false 1 5 := Classical.byContradiction (fun t => c1071 h h27 h5 h17 h18 t h3 h19 _x19)
  have h29 : p false 5 6 := Classical.byContradiction (fun t => c1067 h h27 h5 h17 h18 h3 h19 _x19 t)
  exact c804 h h28 h10 h16 h24 h11 h29
theorem c17969 (_x17 : ¬ p false 3 5) (_x13 : p false 2 4) (_x1 : ¬ p false 0 1) (_x6 : ¬ p false 0 6) (_x4 : ¬ p false 0 4) (_x16 : p false 3 4) (_x3 : ¬ p false 0 3) (_x14 : ¬ p false 2 5) (_x8 : p false 1 3) (_x15 : p false 2 6) (_x19 : ¬ p false 4 5) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c1071 h _x1 _x3 _x4 _x6 t _x14 _x17 _x19)
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c1067 h _x1 _x3 _x4 _x6 _x14 _x17 _x19 t)
  exact c804 h h0 _x8 _x16 _x13 _x15 h1
theorem c17970 (_x13 : p false 2 4) (_x1 : ¬ p false 0 1) (_x6 : ¬ p false 0 6) (_x4 : ¬ p false 0 4) (_x16 : p false 3 4) (_x20 : p false 4 6) (_x3 : ¬ p false 0 3) (_x14 : ¬ p false 2 5) (_x8 : p false 1 3) (_x15 : p false 2 6) (_x19 : ¬ p false 4 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c17969 h t _x13 _x1 _x6 _x4 _x16 _x3 _x14 _x8 _x15 _x19)
  have h2 : ¬ p false 5 6 := fun t => c764 h _x8 h0 _x13 _x20 t h1
  have h3 : ¬ p false 1 5 := fun t => c782 h t h0 _x15 _x20 _x16 h1
  exact c17590 h _x3 _x4 _x16 h3 _x6 h2 _x20 _x14 _x8 _x15 _x19
theorem c17971 (_x17 : p false 3 5) (_x12 : p false 2 3) (_x6 : ¬ p false 0 6) (_x4 : ¬ p false 0 4) (_x16 : p false 3 4) (_x20 : p false 4 6) (_x9 : p false 1 4) (_x3 : ¬ p false 0 3) (_x14 : ¬ p false 2 5) (_x8 : p false 1 3) (_x15 : p false 2 6) (_x19 : ¬ p false 4 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 5 6 := fun t => c748 h _x9 h0 _x12 _x17 t _x20
  have h2 : ¬ p false 1 5 := fun t => c782 h t h0 _x15 _x20 _x16 _x17
  exact c17590 h _x3 _x4 _x16 h2 _x6 h1 _x20 _x14 _x8 _x15 _x19
theorem c17972 (_x16 : p false 3 4) (_x20 : p false 4 6) (_x9 : p false 1 4) (_x3 : ¬ p false 0 3) (_x11 : p false 1 6) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h2 : ¬ p false 2 5 := fun t => c17906 h t _x36 _x19 _x31
  have h3 : ¬ p true 0 2 := fun t => c17782 h t _x36 _x19 _x31
  have h4 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h3)
  have h5 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h5)
  have h7 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h8 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h9 : ¬ p false 0 4 := fun t => c218 h t h4 h7 _x11 h6 _x16
  have h10 : ¬ p false 0 6 := fun t => c190 h t h4 h0 h6 _x16 _x20
  have h11 : ¬ p false 0 1 := fun t => c160 h h4 t h6 _x16 _x20 h7
  have h12 : p true 0 1 := Classical.byContradiction (fun t => c1 h h11 t)
  have h13 : ¬ p false 2 4 := fun t => c17970 h t h11 h10 h9 _x16 _x20 _x3 h2 h6 h7 _x19
  have h14 : p true 2 4 := Classical.byContradiction (fun t => c13 h h13 t)
  have h15 : ¬ p true 2 3 := fun t => c67 h h1 h12 _x31 h8 h14 t
  have h16 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h15)
  have h17 : ¬ p false 3 5 := fun t => c17971 h t h16 h10 h9 _x16 _x20 _x9 _x3 h2 h6 h7 _x19
  have h18 : p false 5 6 := Classical.byContradiction (fun t => c13106 h _x9 h16 _x20 h6 h17 _x16 h7 _x11 h4 t)
  have h19 : p false 1 5 := Classical.byContradiction (fun t => c1071 h h11 _x3 h9 h10 t h2 h17 _x19)
  exact c836 h h19 _x9 _x16 h16 h7 h18
theorem c17973 (_x12 : p false 2 3) (_x10 : p false 1 5) (_x25 : p true 0 4) (_x21 : p false 5 6) (_x38 : p true 3 5) (_x37 : p true 3 4) (_x20 : p false 4 6) (_x9 : p false 1 4) (_x24 : p true 0 3) (_x27 : p true 0 6) (_x35 : p true 2 5) (_x2 : p false 0 2) (_x8 : p false 1 3) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p false 2 4 := fun t => c792 h _x10 _x8 _x12 t _x20 _x21
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c13 h h0 t)
  have h2 : ¬ p true 0 1 := fun t => c61 h _x24 t _x31 _x35 h1 _x37
  have h3 : ¬ p true 3 6 := fun t => c711 h _x27 _x25 h1 _x35 _x38 t
  have h4 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h2)
  have h5 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h3)
  exact c176 h _x2 h4 _x9 _x20 h5 _x12
theorem c17974 (_x33 : p true 2 3) (_x25 : p true 0 4) (_x26 : p true 0 5) (_x37 : p true 3 4) (_x24 : p true 0 3) (_x27 : p true 0 6) (_x28 : ¬ p true 1 2) (_x35 : p true 2 5) (_x29 : ¬ p true 1 3) (_x36 : ¬ p true 2 6) (_x40 : p true 4 5) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p true 4 6 := fun t => c731 h _x27 _x26 _x35 _x33 _x37 t
  have h1 : ¬ p true 3 6 := fun t => c723 h _x27 _x25 _x40 _x35 _x33 t
  have h2 : ¬ p true 5 6 := fun t => c715 h _x27 _x25 _x37 _x33 _x35 t
  have h3 : ¬ p true 1 4 := fun t => c121 h _x25 _x24 _x33 _x35 _x31 t
  have h4 : ¬ p true 0 1 := fun t => c59 h _x25 t _x31 _x35 _x33 _x37
  exact c1407 h h4 _x28 _x29 h3 _x36 h1 h0 h2
theorem c17975 (_x4 : ¬ p false 0 4) (_x6 : ¬ p false 0 6) (_x21 : p false 5 6) (_x17 : ¬ p false 3 5) (_x9 : p false 1 4) (_x27 : p true 0 6) (_x32 : ¬ p true 1 6) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 0 2 := fun t => c17782 h t _x36 _x19 _x31
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h1)
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c17967 h t _x9 _x27 _x32 _x36 _x19 _x31)
  have h4 : ¬ p false 0 5 := fun t => c432 h t h2 h0 _x9 h3 _x21
  have h5 : p true 0 5 := Classical.byContradiction (fun t => c5 h h4 t)
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h7 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h8 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h9 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h10 : ¬ p false 2 5 := fun t => c17906 h t _x36 _x19 _x31
  have h11 : ¬ p true 1 2 := fun t => c17938 h t _x32 _x36 _x19 _x31
  have h12 : ¬ p false 0 3 := fun t => c17958 h t _x27 h11 _x32 h10 h1 h9 _x36 h8 _x31
  have h13 : ¬ p false 3 4 := fun t => c17972 h t h3 _x9 h12 h7 _x36 _x19 _x31
  have h14 : p true 3 4 := Classical.byContradiction (fun t => c16 h h13 t)
  have h15 : p true 0 3 := Classical.byContradiction (fun t => c3 h h12 t)
  have h16 : p true 2 5 := Classical.byContradiction (fun t => c14 h h10 t)
  have h17 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h9)
  have h18 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h19 : ¬ p true 2 3 := fun t => c17974 h t h18 h5 h14 h15 _x27 h11 h16 h9 _x36 h8 _x31
  have h20 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h19)
  have h21 : ¬ p false 1 5 := fun t => c17973 h h20 t h18 _x21 h6 h14 h3 _x9 h15 _x27 h16 h2 h17 _x31
  have h22 : p false 0 1 := Classical.byContradiction (fun t => c1071 h t h12 _x4 _x6 h21 h10 _x17 _x19)
  have h23 : ¬ p false 3 6 := fun t => c176 h h2 h22 _x9 h3 t h20
  have h24 : p true 3 6 := Classical.byContradiction (fun t => c18 h h23 t)
  have h25 : ¬ p true 0 1 := fun t => c531 h _x27 t _x31 h8 h14 h24
  exact c17959 h h5 h25 h24 h14 h19 _x27 _x32 h16 h1 h9 _x36 _x31
theorem c17976 (_x4 : p false 0 4) (_x21 : p false 5 6) (_x16 : ¬ p false 3 4) (_x20 : p false 4 6) (_x9 : p false 1 4) (_x3 : ¬ p false 0 3) (_x14 : ¬ p false 2 5) (_x2 : p false 0 2) (_x8 : p false 1 3) (_x15 : p false 2 6) (_x19 : ¬ p false 4 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 0 5 := fun t => c432 h t _x2 h0 _x9 _x20 _x21
  have h2 : ¬ p false 3 6 := fun t => c222 h _x4 _x2 _x15 t _x8 _x9
  have h3 : ¬ p false 1 5 := fun t => c464 h _x4 _x2 _x15 _x21 t _x9
  have h4 : ¬ p false 2 3 := fun t => c17592 h _x4 t _x20 _x8 _x15
  exact c1671 h _x3 h4 _x16 h2 h1 h3 _x14 _x19
theorem c17977 (_x21 : p false 5 6) (_x17 : ¬ p false 3 5) (_x9 : p false 1 4) (_x27 : p true 0 6) (_x32 : ¬ p true 1 6) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h3 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h4 : ¬ p true 0 2 := fun t => c17782 h t _x36 _x19 _x31
  have h5 : ¬ p false 2 5 := fun t => c17906 h t _x36 _x19 _x31
  have h6 : ¬ p true 1 2 := fun t => c17938 h t _x32 _x36 _x19 _x31
  have h7 : ¬ p false 0 3 := fun t => c17958 h t _x27 h6 _x32 h5 h4 h3 _x36 h2 _x31
  have h8 : p false 4 6 := Classical.byContradiction (fun t => c17967 h t _x9 _x27 _x32 _x36 _x19 _x31)
  have h9 : ¬ p false 3 4 := fun t => c17972 h t h8 _x9 h7 h1 _x36 _x19 _x31
  have h10 : p true 3 4 := Classical.byContradiction (fun t => c16 h h9 t)
  have h11 : p true 0 3 := Classical.byContradiction (fun t => c3 h h7 t)
  have h12 : p true 2 5 := Classical.byContradiction (fun t => c14 h h5 t)
  have h13 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h4)
  have h14 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h3)
  have h15 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h16 : ¬ p false 0 5 := fun t => c432 h t h13 h0 _x9 h8 _x21
  have h17 : p true 0 5 := Classical.byContradiction (fun t => c5 h h16 t)
  have h18 : ¬ p false 0 4 := fun t => c17976 h t _x21 h9 h8 _x9 h7 h5 h13 h14 h15 _x19
  have h19 : p true 0 4 := Classical.byContradiction (fun t => c4 h h18 t)
  have h20 : p false 0 6 := Classical.byContradiction (fun t => c17975 h h18 t _x21 _x17 _x9 _x27 _x32 _x36 _x19 _x31)
  have h21 : ¬ p true 2 3 := fun t => c17974 h t h19 h17 h10 h11 _x27 h6 h12 h3 _x36 h2 _x31
  have h22 : ¬ p false 2 3 := fun t => c202 h h20 h13 t h14 _x9 h8
  exact c12 h h22 h21
theorem c17978 (_x4 : ¬ p false 0 4) (_x17 : ¬ p false 3 5) (_x9 : p false 1 4) (_x27 : p true 0 6) (_x32 : ¬ p true 1 6) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h2 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h3 : ¬ p true 0 2 := fun t => c17782 h t _x36 _x19 _x31
  have h4 : ¬ p false 2 5 := fun t => c17906 h t _x36 _x19 _x31
  have h5 : ¬ p true 1 2 := fun t => c17938 h t _x32 _x36 _x19 _x31
  have h6 : ¬ p false 0 3 := fun t => c17958 h t _x27 h5 _x32 h4 h3 h2 _x36 h1 _x31
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c17967 h t _x9 _x27 _x32 _x36 _x19 _x31)
  have h8 : ¬ p false 3 4 := fun t => c17972 h t h7 _x9 h6 h0 _x36 _x19 _x31
  have h9 : p true 3 4 := Classical.byContradiction (fun t => c16 h h8 t)
  have h10 : p true 2 5 := Classical.byContradiction (fun t => c14 h h4 t)
  have h11 : p true 0 3 := Classical.byContradiction (fun t => c3 h h6 t)
  have h12 : ¬ p false 5 6 := fun t => c17977 h t _x17 _x9 _x27 _x32 _x36 _x19 _x31
  have h13 : p true 5 6 := Classical.byContradiction (fun t => c21 h h12 t)
  have h14 : ¬ p true 2 4 := fun t => c683 h _x27 h11 h9 t h10 h13
  have h15 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h14)
  have h16 : ¬ p true 1 4 := fun t => c563 h _x27 h11 h9 t _x31 h13
  have h17 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h3)
  have h18 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h2)
  have h19 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h20 : ¬ p true 2 3 := fun t => c715 h _x27 h19 h9 t h10 h13
  have h21 : p true 0 1 := Classical.byContradiction (fun t => c17825 h h14 h19 t h16 h13 _x32 _x27 h9 h3 h2 _x36)
  have h22 : ¬ p true 3 6 := fun t => c17874 h t h5 h14 h9 h11 h19 h21 h3 h1 _x31
  have h23 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h20)
  have h24 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h22)
  have h25 : ¬ p false 0 6 := fun t => c202 h t h17 h23 h18 _x9 h7
  exact c17715 h h23 h24 _x19 _x4 h25 h15 h7 h6 h12 _x9 _x17 h18
theorem c17979 (_x17 : ¬ p false 3 5) (_x9 : p false 1 4) (_x27 : p true 0 6) (_x32 : ¬ p true 1 6) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h2 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h3 : ¬ p true 0 2 := fun t => c17782 h t _x36 _x19 _x31
  have h4 : ¬ p false 2 5 := fun t => c17906 h t _x36 _x19 _x31
  have h5 : ¬ p true 1 2 := fun t => c17938 h t _x32 _x36 _x19 _x31
  have h6 : ¬ p false 0 3 := fun t => c17958 h t _x27 h5 _x32 h4 h3 h2 _x36 h1 _x31
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c17967 h t _x9 _x27 _x32 _x36 _x19 _x31)
  have h8 : ¬ p false 3 4 := fun t => c17972 h t h7 _x9 h6 h0 _x36 _x19 _x31
  have h9 : p true 3 4 := Classical.byContradiction (fun t => c16 h h8 t)
  have h10 : p true 0 3 := Classical.byContradiction (fun t => c3 h h6 t)
  have h11 : p true 2 5 := Classical.byContradiction (fun t => c14 h h4 t)
  have h12 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h3)
  have h13 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h2)
  have h14 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h15 : ¬ p false 5 6 := fun t => c17977 h t _x17 _x9 _x27 _x32 _x36 _x19 _x31
  have h16 : p true 5 6 := Classical.byContradiction (fun t => c21 h h15 t)
  have h17 : ¬ p true 2 4 := fun t => c683 h _x27 h10 h9 t h11 h16
  have h18 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h17)
  have h19 : p false 0 4 := Classical.byContradiction (fun t => c17978 h t _x17 _x9 _x27 _x32 _x36 _x19 _x31)
  have h20 : ¬ p false 3 6 := fun t => c222 h h19 h12 h14 t h13 _x9
  have h21 : ¬ p false 2 3 := fun t => c17592 h h19 t h7 h13 h14
  have h22 : p false 0 5 := Classical.byContradiction (fun t => c1668 h h6 h21 h8 h20 t h4 _x19 h15)
  have h23 : p false 1 5 := Classical.byContradiction (fun t => c1667 h h6 h21 h8 h20 t h4 _x19 h15)
  exact c448 h h22 h12 h18 h7 h0 h23
theorem c17980 (_x4 : p false 0 4) (_x5 : ¬ p false 0 5) (_x16 : ¬ p false 3 4) (_x20 : p false 4 6) (_x9 : p false 1 4) (_x3 : ¬ p false 0 3) (_x14 : ¬ p false 2 5) (_x2 : p false 0 2) (_x8 : p false 1 3) (_x15 : p false 2 6) (_x19 : ¬ p false 4 5) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c17144 h _x4 _x8 t)
  have h1 : ¬ p false 3 6 := fun t => c222 h _x4 _x2 _x15 t _x8 _x9
  have h2 : ¬ p false 2 3 := fun t => c17592 h _x4 t _x20 _x8 _x15
  have h3 : ¬ p false 5 6 := fun t => c17976 h _x4 t _x16 _x20 _x9 _x3 _x14 _x2 _x8 _x15 _x19
  exact c6363 h h3 _x5 h1 _x16 h0 _x15 _x20 _x3 _x14 h2 _x2
theorem c17981 (_x9 : p false 1 4) (_x27 : p true 0 6) (_x32 : ¬ p true 1 6) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h2 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h3 : ¬ p true 0 2 := fun t => c17782 h t _x36 _x19 _x31
  have h4 : ¬ p false 2 5 := fun t => c17906 h t _x36 _x19 _x31
  have h5 : ¬ p true 1 2 := fun t => c17938 h t _x32 _x36 _x19 _x31
  have h6 : ¬ p false 0 3 := fun t => c17958 h t _x27 h5 _x32 h4 h3 h2 _x36 h1 _x31
  have h7 : p true 0 3 := Classical.byContradiction (fun t => c3 h h6 t)
  have h8 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h9 : p true 2 5 := Classical.byContradiction (fun t => c14 h h4 t)
  have h10 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h3)
  have h11 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h2)
  have h12 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h13 : p false 4 6 := Classical.byContradiction (fun t => c17967 h t _x9 _x27 _x32 _x36 _x19 _x31)
  have h14 : ¬ p false 3 4 := fun t => c17972 h t h13 _x9 h6 h8 _x36 _x19 _x31
  have h15 : p true 3 4 := Classical.byContradiction (fun t => c16 h h14 t)
  have h16 : p false 3 5 := Classical.byContradiction (fun t => c17979 h t _x9 _x27 _x32 _x36 _x19 _x31)
  have h17 : ¬ p false 0 5 := fun t => c338 h t h10 h12 h8 h11 h16
  have h18 : p true 0 5 := Classical.byContradiction (fun t => c5 h h17 t)
  have h19 : ¬ p false 0 4 := fun t => c17980 h t h17 h14 h13 _x9 h6 h4 h10 h11 h12 _x19
  have h20 : p true 0 4 := Classical.byContradiction (fun t => c4 h h19 t)
  have h21 : ¬ p true 2 3 := fun t => c17974 h t h20 h18 h15 h7 _x27 h5 h9 h2 _x36 h1 _x31
  have h22 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h21)
  have h23 : ¬ p false 0 6 := fun t => c202 h t h10 h22 h11 _x9 h13
  have h24 : ¬ p false 5 6 := fun t => c748 h _x9 h0 h22 h16 t h13
  have h25 : ¬ p false 1 5 := fun t => c846 h t _x9 h13 h12 h22 h16
  have h26 : p true 5 6 := Classical.byContradiction (fun t => c21 h h24 t)
  have h27 : p false 0 1 := Classical.byContradiction (fun t => c1069 h t h6 h19 h23 h25 h4 _x19 h24)
  have h28 : ¬ p true 2 4 := fun t => c683 h _x27 h7 h15 t h9 h26
  have h29 : ¬ p true 1 4 := fun t => c563 h _x27 h7 h15 t _x31 h26
  have h30 : ¬ p false 3 6 := fun t => c176 h h10 h27 _x9 h13 t h22
  have h31 : p true 0 1 := Classical.byContradiction (fun t => c17825 h h28 h20 t h29 h26 _x32 _x27 h15 h3 h2 _x36)
  have h32 : ¬ p true 3 6 := fun t => c17874 h t h5 h28 h15 h7 h20 h31 h3 h1 _x31
  exact c18 h h30 h32
theorem c17982 (_x21 : ¬ p false 5 6) (_x17 : p false 3 5) (_x20 : p false 4 6) (_x4 : ¬ p false 0 4) (_x30 : p true 1 4) (_x3 : ¬ p false 0 3) (_x27 : p true 0 6) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h2 : ¬ p false 2 5 := fun t => c17906 h t _x36 _x19 _x31
  have h3 : ¬ p true 0 2 := fun t => c17782 h t _x36 _x19 _x31
  have h4 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h3)
  have h5 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h5)
  have h7 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h8 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h9 : ¬ p true 3 4 := fun t => c563 h _x27 h1 t _x30 _x31 h8
  have h10 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h9)
  have h11 : ¬ p false 0 6 := fun t => c190 h t h4 h0 h6 h10 _x20
  have h12 : ¬ p false 1 5 := fun t => c782 h t h0 h7 _x20 h10 _x17
  exact c17590 h _x3 _x4 h10 h12 h11 _x21 _x20 h2 h6 h7 _x19
theorem c17983 (_x17 : p false 3 5) (_x20 : p false 4 6) (_x4 : ¬ p false 0 4) (_x27 : p true 0 6) (_x32 : ¬ p true 1 6) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 2 5 := fun t => c17906 h t _x36 _x19 _x31
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h h1 t)
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h4 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h5 : ¬ p true 0 2 := fun t => c17782 h t _x36 _x19 _x31
  have h6 : ¬ p true 1 2 := fun t => c17938 h t _x32 _x36 _x19 _x31
  have h7 : ¬ p false 0 3 := fun t => c17958 h t _x27 h6 _x32 h1 h5 h4 _x36 h3 _x31
  have h8 : p true 0 3 := Classical.byContradiction (fun t => c3 h h7 t)
  have h9 : ¬ p false 1 4 := fun t => c17981 h t _x27 _x32 _x36 _x19 _x31
  have h10 : p true 1 4 := Classical.byContradiction (fun t => c9 h h9 t)
  have h11 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h12 : ¬ p true 2 3 := fun t => c121 h h11 h8 t h2 _x31 h10
  have h13 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h5)
  have h14 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h4)
  have h15 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h16 : p false 5 6 := Classical.byContradiction (fun t => c17982 h t _x17 _x20 _x4 h10 h7 _x27 _x36 _x19 _x31)
  have h17 : ¬ p false 0 1 := fun t => c280 h h13 t h14 _x17 h16 h15
  have h18 : ¬ p false 2 4 := fun t => c764 h h14 h0 t _x20 h16 _x17
  have h19 : p true 0 1 := Classical.byContradiction (fun t => c1 h h17 t)
  have h20 : p true 2 4 := Classical.byContradiction (fun t => c13 h h18 t)
  have h21 : ¬ p true 4 6 := fun t => c407 h _x27 h19 _x31 h2 h20 t
  have h22 : ¬ p true 3 4 := fun t => c61 h h8 h19 _x31 h2 h20 t
  have h23 : ¬ p true 3 5 := fun t => c49 h h8 h19 h10 h20 h2 t
  have h24 : ¬ p true 5 6 := fun t => c395 h _x27 h19 h10 h20 h2 t
  exact c1737 h h4 h12 h22 h23 _x32 _x36 h21 h24
theorem c17984 (_x16 : p false 3 4) (_x21 : p false 5 6) (_x17 : ¬ p false 3 5) (_x20 : p false 4 6) (_x12 : p false 2 3) (_x4 : ¬ p false 0 4) (_x3 : ¬ p false 0 3) (_x14 : ¬ p false 2 5) (_x2 : p false 0 2) (_x8 : p false 1 3) (_x15 : p false 2 6) (_x19 : ¬ p false 4 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 0 6 := fun t => c190 h t _x2 h0 _x8 _x16 _x20
  have h2 : ¬ p false 0 1 := fun t => c160 h _x2 t _x8 _x16 _x20 _x15
  have h3 : ¬ p false 1 5 := fun t => c744 h t h0 _x12 _x16 _x20 _x21
  exact c1071 h h2 _x3 _x4 h1 h3 _x14 _x17 _x19
theorem c17985 (_x21 : p false 5 6) (_x20 : p false 4 6) (_x4 : ¬ p false 0 4) (_x27 : p true 0 6) (_x32 : ¬ p true 1 6) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p false 1 4 := fun t => c17981 h t _x27 _x32 _x36 _x19 _x31
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c9 h h0 t)
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h3 : ¬ p false 3 5 := fun t => c17983 h t _x20 _x4 _x27 _x32 _x36 _x19 _x31
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h h3 t)
  have h5 : ¬ p true 3 6 := fun t => c591 h _x27 h2 h1 _x31 h4 t
  have h6 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h5)
  have h7 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h8 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h9 : ¬ p true 0 2 := fun t => c17782 h t _x36 _x19 _x31
  have h10 : ¬ p false 2 5 := fun t => c17906 h t _x36 _x19 _x31
  have h11 : ¬ p true 1 2 := fun t => c17938 h t _x32 _x36 _x19 _x31
  have h12 : ¬ p false 0 3 := fun t => c17958 h t _x27 h11 _x32 h10 h9 h8 _x36 h7 _x31
  have h13 : p true 0 3 := Classical.byContradiction (fun t => c3 h h12 t)
  have h14 : ¬ p true 4 6 := fun t => c571 h _x27 h13 h4 _x31 h1 t
  have h15 : p true 2 5 := Classical.byContradiction (fun t => c14 h h10 t)
  have h16 : ¬ p true 2 3 := fun t => c121 h h2 h13 t h15 _x31 h1
  have h17 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h16)
  have h18 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h19 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h9)
  have h20 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h8)
  have h21 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h22 : ¬ p false 0 5 := fun t => c324 h t h19 h17 h20 h18 _x21
  have h23 : ¬ p false 3 4 := fun t => c17984 h t _x21 h3 _x20 h17 _x4 h12 h10 h19 h20 h21 _x19
  have h24 : p true 3 4 := Classical.byContradiction (fun t => c16 h h23 t)
  have h25 : ¬ p true 5 6 := fun t => c563 h _x27 h13 h24 h1 _x31 t
  have h26 : ¬ p true 0 1 := fun t => c6494 h h11 h16 h25 _x32 h5 h14 h1 h13 t h9 h4
  have h27 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h26)
  have h28 : ¬ p false 1 5 := fun t => c296 h h19 h27 t _x21 h6 h17
  have h29 : ¬ p false 2 4 := fun t => c164 h h19 h27 h20 h6 _x20 t
  exact c1786 h _x4 h0 h29 h23 h22 h28 h10 h3
theorem c17986 (_x20 : p false 4 6) (_x4 : ¬ p false 0 4) (_x27 : p true 0 6) (_x32 : ¬ p true 1 6) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 1 4 := fun t => c17981 h t _x27 _x32 _x36 _x19 _x31
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c9 h h1 t)
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h4 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h5 : ¬ p true 0 2 := fun t => c17782 h t _x36 _x19 _x31
  have h6 : ¬ p false 2 5 := fun t => c17906 h t _x36 _x19 _x31
  have h7 : ¬ p true 1 2 := fun t => c17938 h t _x32 _x36 _x19 _x31
  have h8 : ¬ p false 0 3 := fun t => c17958 h t _x27 h7 _x32 h6 h5 h4 _x36 h3 _x31
  have h9 : p true 0 3 := Classical.byContradiction (fun t => c3 h h8 t)
  have h10 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h5)
  have h11 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h4)
  have h12 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h13 : ¬ p false 3 5 := fun t => c17983 h t _x20 _x4 _x27 _x32 _x36 _x19 _x31
  have h14 : ¬ p false 5 6 := fun t => c17985 h t _x20 _x4 _x27 _x32 _x36 _x19 _x31
  have h15 : p true 5 6 := Classical.byContradiction (fun t => c21 h h14 t)
  have h16 : ¬ p true 3 4 := fun t => c563 h _x27 h9 t h2 _x31 h15
  have h17 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h16)
  have h18 : ¬ p false 0 6 := fun t => c190 h t h10 h0 h11 h17 _x20
  have h19 : ¬ p false 0 1 := fun t => c160 h h10 t h11 h17 _x20 h12
  exact c1067 h h19 h8 _x4 h18 h6 h13 _x19 h14
theorem c17987 (_x21 : ¬ p false 5 6) (_x20 : ¬ p false 4 6) (_x4 : ¬ p false 0 4) (_x9 : ¬ p false 1 4) (_x24 : p true 0 3) (_x27 : p true 0 6) (_x28 : ¬ p true 1 2) (_x11 : p false 1 6) (_x14 : ¬ p false 2 5) (_x23 : ¬ p true 0 2) (_x29 : ¬ p true 1 3) (_x36 : ¬ p true 2 6) (_x31 : p true 1 5) : False := by
  have h0 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h4 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h5 : ¬ p true 3 5 := fun t => c571 h _x27 _x24 t _x31 h1 h0
  have h6 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h5)
  have h7 : ¬ p false 0 5 := fun t => c338 h t h3 h4 _x11 h2 h6
  have h8 : p true 0 5 := Classical.byContradiction (fun t => c5 h h7 t)
  have h9 : ¬ p true 3 6 := fun t => c583 h h8 _x24 t h0 h1 _x31
  have h10 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h9)
  have h11 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h12 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h13 : ¬ p true 3 4 := fun t => c563 h _x27 _x24 t h1 _x31 h12
  have h14 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h13)
  have h15 : p true 2 4 := Classical.byContradiction (fun t => c1452 h _x23 _x28 t _x36 _x29 h13 h5 h9)
  have h16 : ¬ p true 0 1 := fun t => c407 h _x27 t _x31 h11 h15 h0
  have h17 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h16)
  have h18 : ¬ p false 1 5 := fun t => c292 h h3 h17 t h6 h10 h4
  have h19 : ¬ p false 2 4 := fun t => c184 h h3 h17 _x11 h10 h14 t
  exact c1780 h _x4 _x9 h19 _x20 h7 h18 _x14 _x21
theorem c17988 (_x4 : ¬ p false 0 4) (_x27 : p true 0 6) (_x32 : ¬ p true 1 6) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 1 4 := fun t => c17981 h t _x27 _x32 _x36 _x19 _x31
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c9 h h1 t)
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h4 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h5 : ¬ p true 0 2 := fun t => c17782 h t _x36 _x19 _x31
  have h6 : ¬ p false 2 5 := fun t => c17906 h t _x36 _x19 _x31
  have h7 : ¬ p true 1 2 := fun t => c17938 h t _x32 _x36 _x19 _x31
  have h8 : ¬ p false 0 3 := fun t => c17958 h t _x27 h7 _x32 h6 h5 h4 _x36 h3 _x31
  have h9 : p true 0 3 := Classical.byContradiction (fun t => c3 h h8 t)
  have h10 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h11 : p true 2 5 := Classical.byContradiction (fun t => c14 h h6 t)
  have h12 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h5)
  have h13 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h4)
  have h14 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h15 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h16 : ¬ p true 2 3 := fun t => c121 h h15 h9 t h11 _x31 h2
  have h17 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h16)
  have h18 : ¬ p false 4 6 := fun t => c17986 h t _x4 _x27 _x32 _x36 _x19 _x31
  have h19 : p true 4 6 := Classical.byContradiction (fun t => c20 h h18 t)
  have h20 : ¬ p true 3 5 := fun t => c571 h _x27 h9 t _x31 h2 h19
  have h21 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h20)
  have h22 : ¬ p false 0 5 := fun t => c338 h t h12 h14 h10 h13 h21
  have h23 : p false 5 6 := Classical.byContradiction (fun t => c17987 h t h18 _x4 h1 h9 _x27 h7 h10 h6 h5 h4 _x36 _x31)
  have h24 : ¬ p false 0 1 := fun t => c280 h h12 t h13 h21 h23 h14
  have h25 : ¬ p false 0 6 := fun t => c310 h t h12 h0 h13 h21 h23
  have h26 : ¬ p false 2 4 := fun t => c17323 h h17 h10 h8 t h23 h21 h12 _x19 h18 h25 h13 h24
  exact c1019 h h24 h8 h22 h25 h1 h26 _x19 h18
theorem c17989 (_x27 : p true 0 6) (_x32 : ¬ p true 1 6) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 1 2 := fun t => c17938 h t _x32 _x36 _x19 _x31
  have h2 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h3 : ¬ p false 2 5 := fun t => c17906 h t _x36 _x19 _x31
  have h4 : ¬ p true 0 2 := fun t => c17782 h t _x36 _x19 _x31
  have h5 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h4)
  have h6 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h6)
  have h8 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h9 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h10 : ¬ p false 0 3 := fun t => c17958 h t _x27 h1 _x32 h3 h4 h6 _x36 h9 _x31
  have h11 : p true 0 3 := Classical.byContradiction (fun t => c3 h h10 t)
  have h12 : ¬ p false 1 4 := fun t => c17981 h t _x27 _x32 _x36 _x19 _x31
  have h13 : p true 1 4 := Classical.byContradiction (fun t => c9 h h12 t)
  have h14 : p false 0 4 := Classical.byContradiction (fun t => c17988 h t _x27 _x32 _x36 _x19 _x31)
  have h15 : p false 0 1 := Classical.byContradiction (fun t => c17144 h h14 h7 t)
  have h16 : ¬ p false 3 4 := fun t => c218 h h14 h5 h8 h2 h7 t
  have h17 : p true 3 4 := Classical.byContradiction (fun t => c16 h h16 t)
  have h18 : ¬ p true 5 6 := fun t => c563 h _x27 h11 h17 h13 _x31 t
  have h19 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h18)
  have h20 : ¬ p false 3 5 := fun t => c280 h h5 h15 h7 t h19 h8
  have h21 : p true 3 5 := Classical.byContradiction (fun t => c17 h h20 t)
  have h22 : ¬ p true 4 6 := fun t => c571 h _x27 h11 h21 _x31 h13 t
  have h23 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h22)
  have h24 : ¬ p false 3 6 := fun t => c192 h h14 h5 h0 h7 t h23
  have h25 : p true 3 6 := Classical.byContradiction (fun t => c18 h h24 t)
  have h26 : ¬ p true 0 1 := fun t => c531 h _x27 t _x31 h9 h17 h25
  have h27 : ¬ p true 0 5 := fun t => c613 h _x27 t _x31 h13 h17 h25
  have h28 : ¬ p true 0 4 := fun t => c591 h _x27 t h13 _x31 h21 h25
  exact c1149 h h26 h4 h28 h27 _x32 _x36 h22 h18
theorem c17990 (_x21 : p false 5 6) (_x20 : p false 4 6) (_x4 : p false 0 4) (_x3 : ¬ p false 0 3) (_x32 : ¬ p true 1 6) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h2 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h2)
  have h4 : ¬ p false 2 3 := fun t => c17592 h _x4 t _x20 h3 h1
  have h5 : p true 2 3 := Classical.byContradiction (fun t => c12 h h4 t)
  have h6 : ¬ p true 0 2 := fun t => c17782 h t _x36 _x19 _x31
  have h7 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h6)
  have h8 : ¬ p false 3 6 := fun t => c192 h _x4 h7 h0 h3 t _x20
  have h9 : p true 3 6 := Classical.byContradiction (fun t => c18 h h8 t)
  have h10 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h11 : ¬ p false 3 4 := fun t => c218 h _x4 h7 h1 h10 h3 t
  have h12 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h13 : ¬ p true 0 6 := fun t => c17989 h t _x32 _x36 _x19 _x31
  have h14 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h13)
  have h15 : ¬ p false 2 5 := fun t => c17906 h t _x36 _x19 _x31
  have h16 : p true 2 5 := Classical.byContradiction (fun t => c14 h h15 t)
  have h17 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h18 : ¬ p false 1 4 := fun t => c17976 h _x4 _x21 h11 _x20 t _x3 h15 h7 h3 h1 _x19
  have h19 : ¬ p false 1 5 := fun t => c436 h _x4 h7 h0 t _x21 _x20
  have h20 : p true 1 4 := Classical.byContradiction (fun t => c9 h h18 t)
  have h21 : p false 0 5 := Classical.byContradiction (fun t => c1671 h _x3 h4 h11 h8 t h19 h15 _x19)
  have h22 : ¬ p true 0 1 := fun t => c16413 h h17 h4 h10 h8 _x3 _x20 h11 h14 h19 h1 h15 _x4 t
  have h23 : ¬ p true 0 4 := fun t => c121 h t h12 h5 h16 _x31 h20
  have h24 : ¬ p true 4 6 := fun t => c849 h _x31 h20 t h9 h5 h16
  have h25 : ¬ p false 2 4 := fun t => c17454 h _x21 h16 t h9 _x4 h21 h3 h1 _x31
  have h26 : p true 2 4 := Classical.byContradiction (fun t => c13 h h25 t)
  have h27 : ¬ p true 0 5 := fun t => c119 h t h12 h5 h26 h20 _x31
  have h28 : ¬ p true 5 6 := fun t => c829 h _x31 h20 h26 h5 h9 t
  exact c1149 h h22 h6 h23 h27 _x32 _x36 h24 h28
theorem c17991 (_x20 : p false 4 6) (_x4 : p false 0 4) (_x3 : ¬ p false 0 3) (_x32 : ¬ p true 1 6) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h2 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h2)
  have h4 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h5 : ¬ p true 0 2 := fun t => c17782 h t _x36 _x19 _x31
  have h6 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h5)
  have h7 : ¬ p false 3 4 := fun t => c218 h _x4 h6 h1 h4 h3 t
  have h8 : ¬ p false 2 5 := fun t => c17906 h t _x36 _x19 _x31
  have h9 : ¬ p false 3 6 := fun t => c192 h _x4 h6 h0 h3 t _x20
  have h10 : ¬ p false 2 3 := fun t => c17592 h _x4 t _x20 h3 h1
  have h11 : ¬ p false 5 6 := fun t => c17990 h t _x20 _x4 _x3 _x32 _x36 _x19 _x31
  have h12 : p false 0 5 := Classical.byContradiction (fun t => c1668 h _x3 h10 h7 h9 t h8 _x19 h11)
  have h13 : p false 1 5 := Classical.byContradiction (fun t => c1667 h _x3 h10 h7 h9 t h8 _x19 h11)
  exact c488 h h12 _x4 _x20 h1 h0 h13
theorem c17992 (_x18 : ¬ p false 3 6) (_x21 : ¬ p false 5 6) (_x4 : p false 0 4) (_x3 : ¬ p false 0 3) (_x32 : ¬ p true 1 6) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h1 : ¬ p false 4 6 := fun t => c17991 h t _x4 _x3 _x32 _x36 _x19 _x31
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c20 h h1 t)
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h4 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h4)
  have h6 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h7 : ¬ p true 0 2 := fun t => c17782 h t _x36 _x19 _x31
  have h8 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h7)
  have h9 : ¬ p false 3 4 := fun t => c218 h _x4 h8 h3 h6 h5 t
  have h10 : p true 3 4 := Classical.byContradiction (fun t => c16 h h9 t)
  have h11 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h12 : ¬ p true 0 6 := fun t => c17989 h t _x32 _x36 _x19 _x31
  have h13 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h12)
  have h14 : ¬ p false 2 5 := fun t => c17906 h t _x36 _x19 _x31
  have h15 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h16 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h17 : ¬ p true 3 5 := fun t => c2332 h h10 t h0 h2 h15 h16
  have h18 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h17)
  have h19 : ¬ p false 0 5 := fun t => c338 h t h8 h3 h6 h5 h18
  have h20 : p true 0 5 := Classical.byContradiction (fun t => c5 h h19 t)
  have h21 : p false 2 3 := Classical.byContradiction (fun t => c1668 h _x3 t h9 _x18 h19 h14 _x19 _x21)
  have h22 : ¬ p true 1 4 := fun t => c583 h h20 h11 h16 h2 t _x31
  have h23 : ¬ p false 1 4 := fun t => c252 h h13 _x4 t h5 h21 h3
  exact c9 h h23 h22
theorem c17993 (_x5 : ¬ p false 0 5) (_x13 : ¬ p false 2 4) (_x9 : ¬ p false 1 4) (_x18 : p false 3 6) (_x21 : ¬ p false 5 6) (_x20 : ¬ p false 4 6) (_x16 : ¬ p false 3 4) (_x6 : p false 0 6) (_x14 : ¬ p false 2 5) (_x2 : p false 0 2) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c1763 h _x9 _x13 _x16 _x20 _x5 _x14 t _x21)
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c1765 h _x9 _x13 _x16 _x20 _x5 t _x14 _x21)
  exact c314 h _x6 _x2 h0 h2 h1 _x18
theorem c17994 (_x21 : ¬ p false 5 6) (_x4 : p false 0 4) (_x3 : ¬ p false 0 3) (_x32 : ¬ p true 1 6) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 4 6 := fun t => c17991 h t _x4 _x3 _x32 _x36 _x19 _x31
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h3 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h3)
  have h5 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h6 : ¬ p true 0 2 := fun t => c17782 h t _x36 _x19 _x31
  have h7 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h6)
  have h8 : ¬ p false 3 4 := fun t => c218 h _x4 h7 h2 h5 h4 t
  have h9 : ¬ p true 0 6 := fun t => c17989 h t _x32 _x36 _x19 _x31
  have h10 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h9)
  have h11 : ¬ p false 2 5 := fun t => c17906 h t _x36 _x19 _x31
  have h12 : p false 3 6 := Classical.byContradiction (fun t => c17992 h t _x21 _x4 _x3 _x32 _x36 _x19 _x31)
  have h13 : ¬ p false 1 4 := fun t => c222 h _x4 h7 h2 h12 h4 t
  have h14 : ¬ p false 2 4 := fun t => c254 h h10 _x4 t h0 h4 h12
  have h15 : p false 0 5 := Classical.byContradiction (fun t => c17993 h t h14 h13 h12 _x21 h1 h8 h10 h11 h7)
  have h16 : ¬ p false 3 5 := fun t => c338 h h15 h7 h2 h5 h4 t
  have h17 : ¬ p false 1 5 := fun t => c342 h h15 h7 h2 h12 h4 t
  exact c17917 h h1 h17 h12 _x21 h16 h14 h8 h10 h5 h11 h7 h4 h2 _x19
theorem c17995 (_x18 : p false 3 6) (_x21 : p false 5 6) (_x20 : ¬ p false 4 6) (_x16 : ¬ p false 3 4) (_x4 : p false 0 4) (_x24 : p true 0 3) (_x6 : p false 0 6) (_x14 : ¬ p false 2 5) (_x2 : p false 0 2) (_x8 : p false 1 3) (_x15 : p false 2 6) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c17144 h _x4 _x8 t)
  have h2 : ¬ p false 3 5 := fun t => c280 h _x2 h1 _x8 t _x21 _x15
  have h3 : ¬ p false 1 4 := fun t => c222 h _x4 _x2 _x15 _x18 _x8 t
  have h4 : ¬ p false 2 4 := fun t => c254 h _x6 _x4 t h0 _x8 _x18
  have h5 : ¬ p false 0 5 := fun t => c312 h t _x2 h0 _x8 _x18 _x21
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c9 h h3 t)
  have h7 : p true 2 4 := Classical.byContradiction (fun t => c13 h h4 t)
  have h8 : p false 1 5 := Classical.byContradiction (fun t => c1766 h h3 h4 _x16 _x20 h5 t _x14 h2)
  have h9 : p true 0 5 := Classical.byContradiction (fun t => c5 h h5 t)
  have h10 : ¬ p false 2 3 := fun t => c322 h _x6 _x2 t _x8 h8 _x21
  have h11 : ¬ p true 2 3 := fun t => c119 h h9 _x24 t h7 h6 _x31
  exact c12 h h10 h11
theorem c17996 (_x26 : p true 0 5) (_x39 : p true 3 6) (_x41 : p true 4 6) (_x4 : p false 0 4) (_x24 : p true 0 3) (_x32 : ¬ p true 1 6) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h1)
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c17144 h _x4 h2 t)
  have h4 : ¬ p true 0 6 := fun t => c17989 h t _x32 _x36 _x19 _x31
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h4)
  have h6 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h7 : ¬ p false 2 5 := fun t => c17906 h t _x36 _x19 _x31
  have h8 : p true 2 5 := Classical.byContradiction (fun t => c14 h h7 t)
  have h9 : ¬ p true 0 2 := fun t => c17782 h t _x36 _x19 _x31
  have h10 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h9)
  have h11 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h12 : ¬ p true 1 4 := fun t => c583 h _x26 _x24 _x39 _x41 t _x31
  have h13 : ¬ p true 2 4 := fun t => c703 h _x26 _x24 _x39 _x41 t h8
  have h14 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h12)
  have h15 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h13)
  exact c13326 h _x19 h6 h14 h5 h0 h11 _x4 h3 h15 h10
theorem c17997 (_x4 : p false 0 4) (_x3 : ¬ p false 0 3) (_x32 : ¬ p true 1 6) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h2 : ¬ p true 0 6 := fun t => c17989 h t _x32 _x36 _x19 _x31
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h2)
  have h4 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h5 : ¬ p false 2 5 := fun t => c17906 h t _x36 _x19 _x31
  have h6 : p true 2 5 := Classical.byContradiction (fun t => c14 h h5 t)
  have h7 : ¬ p true 0 2 := fun t => c17782 h t _x36 _x19 _x31
  have h8 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h7)
  have h9 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h10 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h9)
  have h11 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h12 : p false 0 1 := Classical.byContradiction (fun t => c17144 h _x4 h10 t)
  have h13 : ¬ p false 3 4 := fun t => c218 h _x4 h8 h11 h4 h10 t
  have h14 : ¬ p false 4 6 := fun t => c17991 h t _x4 _x3 _x32 _x36 _x19 _x31
  have h15 : p true 4 6 := Classical.byContradiction (fun t => c20 h h14 t)
  have h16 : p false 5 6 := Classical.byContradiction (fun t => c17994 h t _x4 _x3 _x32 _x36 _x19 _x31)
  have h17 : ¬ p false 3 5 := fun t => c280 h h8 h12 h10 t h16 h11
  have h18 : ¬ p false 3 6 := fun t => c17995 h t h16 h14 h13 _x4 h1 h3 h5 h8 h10 h11 _x31
  have h19 : p true 3 6 := Classical.byContradiction (fun t => c18 h h18 t)
  have h20 : ¬ p true 0 5 := fun t => c17996 h t h19 h15 _x4 h1 _x32 _x36 _x19 _x31
  have h21 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h20)
  have h22 : ¬ p false 2 3 := fun t => c324 h h21 h8 t h10 h4 h16
  have h23 : ¬ p false 2 4 := fun t => c17454 h h16 h6 t h19 _x4 h21 h10 h11 _x31
  have h24 : ¬ p false 1 4 := fun t => c468 h h21 _x4 t h0 h11 h16
  exact c1617 h _x3 h22 h17 h18 h24 h23 _x19 h14
theorem c17998 (_x30 : p true 1 4) (_x5 : p false 0 5) (_x39 : p true 3 6) (_x25 : p true 0 4) (_x24 : p true 0 3) (_x11 : p false 1 6) (_x35 : p true 2 5) (_x2 : p false 0 2) (_x8 : p false 1 3) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p true 5 6 := fun t => c585 h _x25 _x24 _x39 t _x31 _x30
  have h1 : ¬ p true 2 3 := fun t => c121 h _x25 _x24 t _x35 _x31 _x30
  have h2 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h0)
  have h3 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h1)
  exact c324 h _x5 _x2 h3 _x8 _x11 h2
theorem c17999 (_x21 : p false 5 6) (_x9 : p false 1 4) (_x17 : ¬ p false 3 5) (_x5 : p false 0 5) (_x18 : ¬ p false 3 6) (_x4 : ¬ p false 0 4) (_x3 : ¬ p false 0 3) (_x11 : p false 1 6) (_x2 : p false 0 2) (_x8 : p false 1 3) (_x19 : ¬ p false 4 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 2 3 := fun t => c324 h _x5 _x2 t _x8 _x11 _x21
  have h2 : ¬ p false 4 6 := fun t => c432 h _x5 _x2 h0 _x9 t _x21
  have h3 : ¬ p false 2 4 := fun t => c444 h _x5 _x2 t _x9 _x11 _x21
  exact c1618 h _x3 h1 _x17 _x18 _x4 h3 _x19 h2
theorem c18000 (_x5 : p false 0 5) (_x18 : ¬ p false 3 6) (_x3 : ¬ p false 0 3) (_x32 : ¬ p true 1 6) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h1 : ¬ p false 0 4 := fun t => c17997 h t _x3 _x32 _x36 _x19 _x31
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c4 h h1 t)
  have h3 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h4 : ¬ p true 0 6 := fun t => c17989 h t _x32 _x36 _x19 _x31
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h4)
  have h6 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h7 : ¬ p false 2 5 := fun t => c17906 h t _x36 _x19 _x31
  have h8 : p true 2 5 := Classical.byContradiction (fun t => c14 h h7 t)
  have h9 : ¬ p true 0 2 := fun t => c17782 h t _x36 _x19 _x31
  have h10 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h9)
  have h11 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h12 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h11)
  have h13 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h14 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h15 : ¬ p false 3 5 := fun t => c338 h _x5 h10 h13 h6 h12 t
  have h16 : p true 3 5 := Classical.byContradiction (fun t => c17 h h15 t)
  have h17 : ¬ p true 1 4 := fun t => c17998 h t _x5 h0 h2 h3 h6 h8 h10 h12 _x31
  have h18 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h17)
  have h19 : ¬ p false 5 6 := fun t => c17999 h t h18 h15 _x5 _x18 h1 _x3 h6 h10 h12 _x19
  have h20 : p true 5 6 := Classical.byContradiction (fun t => c21 h h19 t)
  have h21 : ¬ p true 2 4 := fun t => c705 h h2 h3 h0 h20 h8 t
  have h22 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h21)
  have h23 : ¬ p false 3 4 := fun t => c214 h h5 h10 h22 t h12 h6
  have h24 : ¬ p false 1 5 := fun t => c492 h h5 _x5 t h18 h22 h13
  have h25 : p true 3 4 := Classical.byContradiction (fun t => c16 h h23 t)
  have h26 : p false 2 3 := Classical.byContradiction (fun t => c1667 h _x3 t h23 _x18 h24 h7 _x19 h19)
  have h27 : ¬ p true 4 6 := fun t => c2332 h h25 h16 h20 t h14 h0
  have h28 : ¬ p false 4 6 := fun t => c202 h h5 h10 h26 h12 h18 t
  exact c20 h h28 h27
theorem c18001 (_x21 : ¬ p false 5 6) (_x9 : p false 1 4) (_x18 : ¬ p false 3 6) (_x3 : ¬ p false 0 3) (_x32 : ¬ p true 1 6) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p false 0 5 := fun t => c18000 h t _x18 _x3 _x32 _x36 _x19 _x31
  have h1 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h2 : ¬ p false 0 4 := fun t => c17997 h t _x3 _x32 _x36 _x19 _x31
  have h3 : p true 0 4 := Classical.byContradiction (fun t => c4 h h2 t)
  have h4 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h5 : ¬ p true 0 6 := fun t => c17989 h t _x32 _x36 _x19 _x31
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h5)
  have h7 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h8 : ¬ p false 2 5 := fun t => c17906 h t _x36 _x19 _x31
  have h9 : p true 2 5 := Classical.byContradiction (fun t => c14 h h8 t)
  have h10 : ¬ p true 0 2 := fun t => c17782 h t _x36 _x19 _x31
  have h11 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h10)
  have h12 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h13 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h12)
  have h14 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h15 : ¬ p true 1 4 := fun t => c585 h h3 h4 h1 h14 _x31 t
  have h16 : ¬ p true 2 4 := fun t => c705 h h3 h4 h1 h14 h9 t
  have h17 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h16)
  have h18 : ¬ p false 3 4 := fun t => c214 h h6 h11 h17 t h13 h7
  have h19 : p true 3 4 := Classical.byContradiction (fun t => c16 h h18 t)
  have h20 : p false 2 3 := Classical.byContradiction (fun t => c1668 h _x3 t h18 _x18 h0 h8 _x19 _x21)
  have h21 : ¬ p true 0 1 := fun t => c535 h h3 t _x31 h14 h1 h19
  have h22 : ¬ p false 4 6 := fun t => c202 h h6 h11 h20 h13 _x9 t
  have h23 : p true 2 3 := Classical.byContradiction (fun t => c1205 h h21 h12 h15 _x32 h10 t h16 _x36)
  have h24 : p true 4 6 := Classical.byContradiction (fun t => c20 h h22 t)
  exact c677 h h3 h4 h23 h9 h14 h24
theorem c18002 (_x41 : p true 4 6) (_x26 : p true 0 5) (_x39 : p true 3 6) (_x25 : p true 0 4) (_x24 : p true 0 3) (_x32 : ¬ p true 1 6) (_x35 : p true 2 5) (_x23 : ¬ p true 0 2) (_x29 : ¬ p true 1 3) (_x36 : ¬ p true 2 6) (_x40 : p true 4 5) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p true 0 1 := fun t => c533 h _x24 t _x31 _x40 _x41 _x39
  have h1 : ¬ p true 1 4 := fun t => c583 h _x26 _x24 _x39 _x41 t _x31
  have h2 : ¬ p true 2 4 := fun t => c703 h _x26 _x24 _x39 _x41 t _x35
  have h3 : ¬ p true 2 3 := fun t => c729 h _x26 _x25 _x41 _x39 t _x35
  exact c1205 h h0 _x29 h1 _x32 _x23 h3 h2 _x36
theorem c18003 (_x9 : p false 1 4) (_x18 : ¬ p false 3 6) (_x3 : ¬ p false 0 3) (_x32 : ¬ p true 1 6) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h1 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h2 : ¬ p true 0 2 := fun t => c17782 h t _x36 _x19 _x31
  have h3 : ¬ p false 2 5 := fun t => c17906 h t _x36 _x19 _x31
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c14 h h3 t)
  have h5 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h6 : ¬ p false 0 4 := fun t => c17997 h t _x3 _x32 _x36 _x19 _x31
  have h7 : p true 0 4 := Classical.byContradiction (fun t => c4 h h6 t)
  have h8 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h9 : ¬ p false 0 5 := fun t => c18000 h t _x18 _x3 _x32 _x36 _x19 _x31
  have h10 : p true 0 5 := Classical.byContradiction (fun t => c5 h h9 t)
  have h11 : ¬ p true 4 6 := fun t => c18002 h t h10 h8 h7 h5 _x32 h4 h2 h1 _x36 h0 _x31
  have h12 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h11)
  have h13 : ¬ p true 0 6 := fun t => c17989 h t _x32 _x36 _x19 _x31
  have h14 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h13)
  have h15 : ¬ p true 1 2 := fun t => c17938 h t _x32 _x36 _x19 _x31
  have h16 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h17 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h2)
  have h18 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h1)
  have h19 : p false 5 6 := Classical.byContradiction (fun t => c18001 h t _x9 _x18 _x3 _x32 _x36 _x19 _x31)
  have h20 : ¬ p false 3 4 := fun t => c17972 h t h12 _x9 _x3 h16 _x36 _x19 _x31
  have h21 : ¬ p false 2 3 := fun t => c202 h h14 h17 t h18 _x9 h12
  have h22 : p true 3 4 := Classical.byContradiction (fun t => c16 h h20 t)
  have h23 : p true 2 3 := Classical.byContradiction (fun t => c12 h h21 t)
  have h24 : p false 1 5 := Classical.byContradiction (fun t => c1671 h _x3 h21 h20 _x18 h9 t h3 _x19)
  have h25 : ¬ p true 1 4 := fun t => c121 h h7 h5 h23 h4 _x31 t
  have h26 : ¬ p true 0 1 := fun t => c59 h h7 t _x31 h4 h23 h22
  have h27 : ¬ p false 2 4 := fun t => c442 h h14 h17 t _x9 h24 h19
  have h28 : p true 5 6 := Classical.byContradiction (fun t => c1409 h h26 h15 h1 h25 h13 _x36 h11 t)
  have h29 : p true 2 4 := Classical.byContradiction (fun t => c13 h h27 t)
  exact c705 h h7 h5 h8 h28 h4 h29
theorem c18004 (_x18 : ¬ p false 3 6) (_x3 : ¬ p false 0 3) (_x32 : ¬ p true 1 6) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 0 4 := fun t => c17997 h t _x3 _x32 _x36 _x19 _x31
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c4 h h1 t)
  have h3 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h4 : ¬ p true 0 6 := fun t => c17989 h t _x32 _x36 _x19 _x31
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h4)
  have h6 : ¬ p true 1 2 := fun t => c17938 h t _x32 _x36 _x19 _x31
  have h7 : ¬ p false 2 5 := fun t => c17906 h t _x36 _x19 _x31
  have h8 : p true 2 5 := Classical.byContradiction (fun t => c14 h h7 t)
  have h9 : ¬ p true 0 2 := fun t => c17782 h t _x36 _x19 _x31
  have h10 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h9)
  have h11 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h12 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h11)
  have h13 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h14 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h15 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h16 : ¬ p false 0 5 := fun t => c18000 h t _x18 _x3 _x32 _x36 _x19 _x31
  have h17 : p true 0 5 := Classical.byContradiction (fun t => c5 h h16 t)
  have h18 : ¬ p true 4 6 := fun t => c18002 h t h17 h15 h2 h3 _x32 h8 h9 h11 _x36 h14 _x31
  have h19 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h18)
  have h20 : ¬ p false 1 4 := fun t => c18003 h t _x18 _x3 _x32 _x36 _x19 _x31
  have h21 : ¬ p false 3 4 := fun t => c190 h h5 h10 h0 h12 t h19
  have h22 : p true 1 4 := Classical.byContradiction (fun t => c9 h h20 t)
  have h23 : p true 3 4 := Classical.byContradiction (fun t => c16 h h21 t)
  have h24 : ¬ p true 5 6 := fun t => c585 h h2 h3 h15 t _x31 h22
  have h25 : ¬ p true 2 3 := fun t => c121 h h2 h3 t h8 _x31 h22
  have h26 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h24)
  have h27 : p true 2 4 := Classical.byContradiction (fun t => c1609 h h9 h6 h25 t h4 _x32 h18 h24)
  have h28 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h25)
  have h29 : ¬ p false 3 5 := fun t => c310 h h5 h10 h0 h12 t h26
  have h30 : ¬ p true 0 1 := fun t => c61 h h3 t _x31 h8 h27 h23
  have h31 : ¬ p false 1 5 := fun t => c322 h h5 h10 h28 h12 t h26
  have h32 : ¬ p false 0 1 := fun t => c15407 h h28 h29 h26 h20 h1 h31 h21 h7 t h13 h19 h5 h12
  exact c1 h h32 h30
theorem c18005 (_x39 : p true 3 6) (_x20 : p false 4 6) (_x30 : p true 1 4) (_x26 : p true 0 5) (_x4 : ¬ p false 0 4) (_x24 : p true 0 3) (_x27 : ¬ p true 0 6) (_x28 : ¬ p true 1 2) (_x32 : ¬ p true 1 6) (_x14 : ¬ p false 2 5) (_x23 : ¬ p true 0 2) (_x29 : ¬ p true 1 3) (_x36 : ¬ p true 2 6) (_x40 : p true 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h4 : ¬ p false 3 4 := fun t => c190 h h3 h1 h0 h2 t _x20
  have h5 : p true 3 4 := Classical.byContradiction (fun t => c16 h h4 t)
  have h6 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h7 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h8 : ¬ p true 2 3 := fun t => c121 h h7 _x24 t h6 _x31 _x30
  have h9 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h8)
  have h10 : ¬ p false 1 4 := fun t => c202 h h3 h1 h9 h2 t _x20
  have h11 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h12 : ¬ p true 4 6 := fun t => c18002 h t _x26 _x39 h7 _x24 _x32 h6 _x23 _x29 _x36 _x40 _x31
  have h13 : ¬ p true 5 6 := fun t => c585 h h7 _x24 _x39 t _x31 _x30
  have h14 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h13)
  have h15 : p true 2 4 := Classical.byContradiction (fun t => c1609 h _x23 _x28 h8 t _x27 _x32 h12 h13)
  have h16 : ¬ p false 3 5 := fun t => c310 h h3 h1 h0 h2 t h14
  have h17 : ¬ p false 1 5 := fun t => c322 h h3 h1 h9 h2 t h14
  have h18 : ¬ p false 0 1 := fun t => c15407 h h9 h16 h14 h10 _x4 h17 h4 _x14 t h11 _x20 h3 h2
  have h19 : ¬ p true 0 1 := fun t => c61 h _x24 t _x31 h6 h15 h5
  exact c1 h h18 h19
theorem c18006 (_x21 : p false 5 6) (_x1 : p false 0 1) (_x20 : p false 4 6) (_x12 : p false 2 3) (_x4 : ¬ p false 0 4) (_x6 : p false 0 6) (_x14 : ¬ p false 2 5) (_x2 : p false 0 2) (_x8 : p false 1 3) (_x15 : p false 2 6) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 1 4 := fun t => c202 h _x6 _x2 _x12 _x8 t _x20
  have h2 : ¬ p false 3 4 := fun t => c190 h _x6 _x2 h0 _x8 t _x20
  have h3 : ¬ p false 3 5 := fun t => c310 h _x6 _x2 h0 _x8 t _x21
  have h4 : ¬ p false 1 5 := fun t => c322 h _x6 _x2 _x12 _x8 t _x21
  exact c15407 h _x12 h3 _x21 h1 _x4 h4 h2 _x14 _x1 _x15 _x20 _x6 _x8
theorem c18007 (_x1 : p false 0 1) (_x20 : p false 4 6) (_x12 : p false 2 3) (_x5 : ¬ p false 0 5) (_x18 : p false 3 6) (_x4 : ¬ p false 0 4) (_x6 : p false 0 6) (_x14 : ¬ p false 2 5) (_x2 : p false 0 2) (_x8 : p false 1 3) (_x15 : p false 2 6) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 1 4 := fun t => c202 h _x6 _x2 _x12 _x8 t _x20
  have h2 : ¬ p false 3 4 := fun t => c190 h _x6 _x2 h0 _x8 t _x20
  have h3 : ¬ p false 2 4 := fun t => c154 h _x6 _x1 _x8 _x12 t _x20
  have h4 : ¬ p false 5 6 := fun t => c18006 h t _x1 _x20 _x12 _x4 _x6 _x14 _x2 _x8 _x15
  have h5 : p false 3 5 := Classical.byContradiction (fun t => c1783 h _x4 h1 h3 h2 _x5 _x14 t h4)
  have h6 : p false 1 5 := Classical.byContradiction (fun t => c1785 h _x4 h1 h3 h2 _x5 t _x14 h4)
  exact c314 h _x6 _x2 h0 h6 h5 _x18
theorem c18008 (_x20 : p false 4 6) (_x30 : p true 1 4) (_x5 : ¬ p false 0 5) (_x18 : p false 3 6) (_x4 : ¬ p false 0 4) (_x24 : p true 0 3) (_x27 : ¬ p true 0 6) (_x28 : ¬ p true 1 2) (_x32 : ¬ p true 1 6) (_x14 : ¬ p false 2 5) (_x23 : ¬ p true 0 2) (_x29 : ¬ p true 1 3) (_x36 : ¬ p true 2 6) (_x40 : p true 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h3 : ¬ p true 2 3 := fun t => c121 h h2 _x24 t h1 _x31 _x30
  have h4 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h3)
  have h5 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h7 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h9 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h10 : ¬ p false 3 4 := fun t => c190 h h6 h7 h0 h8 t _x20
  have h11 : p true 3 4 := Classical.byContradiction (fun t => c16 h h10 t)
  have h12 : ¬ p true 3 6 := fun t => c18005 h t _x20 _x30 h5 _x4 _x24 _x27 _x28 _x32 _x14 _x23 _x29 _x36 _x40 _x31
  have h13 : ¬ p false 0 1 := fun t => c18007 h t _x20 h4 _x5 _x18 _x4 h6 _x14 h7 h8 h9
  have h14 : p true 0 1 := Classical.byContradiction (fun t => c1 h h13 t)
  have h15 : ¬ p true 2 4 := fun t => c61 h _x24 h14 _x31 h1 t h11
  have h16 : p true 4 6 := Classical.byContradiction (fun t => c17875 h t _x27 _x32 h12 _x30 _x28 h15 _x24 h2 _x23 _x31)
  have h17 : p true 5 6 := Classical.byContradiction (fun t => c1610 h _x23 _x28 h3 h15 _x27 _x32 h12 t)
  exact c537 h _x24 h14 _x31 h17 h16 h11
theorem c18009 (_x37 : p true 3 4) (_x22 : p true 0 1) (_x39 : ¬ p true 3 6) (_x41 : p true 4 6) (_x33 : ¬ p true 2 3) (_x24 : p true 0 3) (_x27 : ¬ p true 0 6) (_x28 : ¬ p true 1 2) (_x32 : ¬ p true 1 6) (_x35 : p true 2 5) (_x23 : ¬ p true 0 2) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p true 2 4 := fun t => c61 h _x24 _x22 _x31 _x35 t _x37
  have h1 : ¬ p true 5 6 := fun t => c537 h _x24 _x22 _x31 t _x41 _x37
  exact c1610 h _x23 _x28 _x33 h0 _x27 _x32 _x39 h1
theorem c18010 (_x22 : p true 0 1) (_x20 : ¬ p false 4 6) (_x30 : p true 1 4) (_x5 : ¬ p false 0 5) (_x18 : p false 3 6) (_x4 : ¬ p false 0 4) (_x24 : p true 0 3) (_x27 : ¬ p true 0 6) (_x28 : ¬ p true 1 2) (_x32 : ¬ p true 1 6) (_x14 : ¬ p false 2 5) (_x23 : ¬ p true 0 2) (_x8 : p false 1 3) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h3 : ¬ p true 3 6 := fun t => c583 h h1 _x24 t h2 _x30 _x31
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h5 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h6 : ¬ p true 2 3 := fun t => c121 h h5 _x24 t h4 _x31 _x30
  have h7 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h6)
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h9 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h10 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h11 : ¬ p true 3 4 := fun t => c18009 h t _x22 h3 h2 h6 _x24 _x27 _x28 _x32 h4 _x23 _x31
  have h12 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h11)
  have h13 : ¬ p false 1 4 := fun t => c206 h h8 h10 h7 h12 t h9
  have h14 : ¬ p false 2 4 := fun t => c214 h h8 h10 t h12 _x8 h9
  have h15 : p true 2 4 := Classical.byContradiction (fun t => c13 h h14 t)
  have h16 : ¬ p true 3 5 := fun t => c49 h _x24 _x22 _x30 h15 h4 t
  have h17 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h16)
  have h18 : ¬ p false 5 6 := fun t => c310 h h8 h10 h0 _x8 h17 t
  have h19 : ¬ p false 1 5 := fun t => c314 h h8 h10 h0 t h17 _x18
  exact c1780 h _x4 h13 h14 _x20 _x5 h19 _x14 h18
theorem c18011 (_x16 : p false 3 4) (_x1 : p false 0 1) (_x20 : ¬ p false 4 6) (_x12 : p false 2 3) (_x5 : ¬ p false 0 5) (_x4 : ¬ p false 0 4) (_x6 : p false 0 6) (_x11 : p false 1 6) (_x14 : ¬ p false 2 5) (_x2 : p false 0 2) (_x8 : p false 1 3) (_x15 : p false 2 6) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 1 4 := fun t => c206 h _x6 _x2 _x12 _x16 t _x11
  have h2 : ¬ p false 2 4 := fun t => c214 h _x6 _x2 t _x16 _x8 _x11
  have h3 : p false 5 6 := Classical.byContradiction (fun t => c17914 h _x5 _x1 t h1 h2 _x20 _x6 _x4 _x16 _x14 _x8 _x15)
  have h4 : ¬ p false 3 5 := fun t => c310 h _x6 _x2 h0 _x8 t h3
  have h5 : ¬ p false 1 5 := fun t => c322 h _x6 _x2 _x12 _x8 t h3
  exact c1781 h _x4 h1 h2 _x20 _x5 h5 _x14 h4
theorem c18012 (_x21 : p false 5 6) (_x9 : ¬ p false 1 4) (_x16 : ¬ p false 3 4) (_x20 : ¬ p false 4 6) (_x12 : p false 2 3) (_x5 : ¬ p false 0 5) (_x4 : ¬ p false 0 4) (_x6 : p false 0 6) (_x14 : ¬ p false 2 5) (_x2 : p false 0 2) (_x8 : p false 1 3) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 3 5 := fun t => c310 h _x6 _x2 h0 _x8 t _x21
  have h2 : ¬ p false 1 5 := fun t => c322 h _x6 _x2 _x12 _x8 t _x21
  exact c1776 h _x4 _x9 _x16 _x20 _x5 h2 _x14 h1
theorem c18013 (_x9 : ¬ p false 1 4) (_x16 : ¬ p false 3 4) (_x20 : ¬ p false 4 6) (_x12 : p false 2 3) (_x5 : ¬ p false 0 5) (_x4 : ¬ p false 0 4) (_x6 : p false 0 6) (_x11 : p false 1 6) (_x14 : ¬ p false 2 5) (_x2 : p false 0 2) (_x8 : p false 1 3) (_x15 : p false 2 6) : False := by
  have h0 : ¬ p false 5 6 := fun t => c18012 h t _x9 _x16 _x20 _x12 _x5 _x4 _x6 _x14 _x2 _x8
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c1773 h _x4 _x9 _x16 _x20 _x5 _x14 t h0)
  exact c17926 h h1 _x12 h0 _x9 _x20 _x4 _x16 _x6 _x11 _x14 _x2 _x8 _x15
theorem c18014 (_x30 : p true 1 4) (_x5 : ¬ p false 0 5) (_x18 : p false 3 6) (_x4 : ¬ p false 0 4) (_x24 : p true 0 3) (_x27 : ¬ p true 0 6) (_x28 : ¬ p true 1 2) (_x32 : ¬ p true 1 6) (_x14 : ¬ p false 2 5) (_x23 : ¬ p true 0 2) (_x29 : ¬ p true 1 3) (_x36 : ¬ p true 2 6) (_x40 : p true 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h3 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h5 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h7 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h8 : ¬ p true 2 3 := fun t => c121 h h1 _x24 t h4 _x31 _x30
  have h9 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h8)
  have h10 : ¬ p false 4 6 := fun t => c18008 h t _x30 _x5 _x18 _x4 _x24 _x27 _x28 _x32 _x14 _x23 _x29 _x36 _x40 _x31
  have h11 : ¬ p true 0 1 := fun t => c18010 h t h10 _x30 _x5 _x18 _x4 _x24 _x27 _x28 _x32 _x14 _x23 h6 _x31
  have h12 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h11)
  have h13 : ¬ p false 3 4 := fun t => c18011 h t h12 h10 h9 _x5 _x4 h2 h3 _x14 h5 h6 h7
  have h14 : p true 3 4 := Classical.byContradiction (fun t => c16 h h13 t)
  have h15 : p false 1 4 := Classical.byContradiction (fun t => c18013 h t h13 h10 h9 _x5 _x4 h2 h3 _x14 h5 h6 h7)
  have h16 : ¬ p false 2 4 := fun t => c210 h h2 h5 t h15 h6 _x18
  have h17 : ¬ p false 1 5 := fun t => c12541 h h7 h15 h14 h9 _x4 h5 t h12 h10 h6 h2
  exact c2151 h _x14 h17 _x5 h16 h13 h0 h10 _x4 h2 h5 h6
theorem c18015 (_x20 : ¬ p false 4 6) (_x22 : ¬ p true 0 1) (_x13 : ¬ p false 2 4) (_x16 : ¬ p false 3 4) (_x30 : ¬ p true 1 4) (_x5 : ¬ p false 0 5) (_x4 : ¬ p false 0 4) (_x24 : p true 0 3) (_x27 : ¬ p true 0 6) (_x28 : ¬ p true 1 2) (_x14 : ¬ p false 2 5) (_x2 : p false 0 2) (_x29 : ¬ p true 1 3) (_x36 : ¬ p true 2 6) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h3 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h4 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h5 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h6 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h8 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h9 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h10 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h11 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h12 : p false 1 5 := Classical.byContradiction (fun t => c2151 h _x14 t _x5 _x13 _x16 h0 _x20 _x4 h7 _x2 h9)
  have h13 : ¬ p true 3 6 := fun t => c703 h h5 _x24 t h11 h2 h8
  have h14 : ¬ p false 2 3 := fun t => c12541 h h10 h4 h3 t _x4 _x2 h12 h1 _x20 h9 h7
  have h15 : p true 5 6 := Classical.byContradiction (fun t => c1410 h _x22 _x28 _x29 _x30 _x27 _x36 h13 t)
  have h16 : p true 2 3 := Classical.byContradiction (fun t => c12 h h14 t)
  exact c677 h h6 _x24 h16 h8 h15 h11
theorem c18016 (_x39 : ¬ p true 3 6) (_x33 : p true 2 3) (_x22 : ¬ p true 0 1) (_x34 : p true 2 4) (_x30 : ¬ p true 1 4) (_x25 : p true 0 4) (_x24 : p true 0 3) (_x27 : ¬ p true 0 6) (_x28 : ¬ p true 1 2) (_x35 : p true 2 5) (_x29 : ¬ p true 1 3) (_x36 : ¬ p true 2 6) (_x40 : p true 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p true 4 6 := Classical.byContradiction (fun t => c17741 h _x33 _x28 _x39 t _x30 _x34 _x24 _x29 _x36 _x40 _x31)
  have h1 : p true 5 6 := Classical.byContradiction (fun t => c1410 h _x22 _x28 _x29 _x30 _x27 _x36 _x39 t)
  exact c677 h _x25 _x24 _x33 _x35 h1 h0
theorem c18017 (_x5 : ¬ p false 0 5) (_x18 : p false 3 6) (_x4 : ¬ p false 0 4) (_x24 : p true 0 3) (_x27 : ¬ p true 0 6) (_x28 : ¬ p true 1 2) (_x32 : ¬ p true 1 6) (_x14 : ¬ p false 2 5) (_x23 : ¬ p true 0 2) (_x29 : ¬ p true 1 3) (_x36 : ¬ p true 2 6) (_x40 : p true 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h4 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h6 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h7 : ¬ p true 1 4 := fun t => c18014 h t _x5 _x18 _x4 _x24 _x27 _x28 _x32 _x14 _x23 _x29 _x36 _x40 _x31
  have h8 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h7)
  have h9 : ¬ p false 3 4 := fun t => c194 h h2 h4 h0 h8 t _x18
  have h10 : ¬ p false 2 4 := fun t => c210 h h2 h4 t h8 h5 _x18
  have h11 : p true 3 4 := Classical.byContradiction (fun t => c16 h h9 t)
  have h12 : p true 2 4 := Classical.byContradiction (fun t => c13 h h10 t)
  have h13 : ¬ p true 0 1 := fun t => c61 h _x24 t _x31 h3 h12 h11
  have h14 : p false 4 6 := Classical.byContradiction (fun t => c18015 h t h13 h10 h9 h7 _x5 _x4 _x24 _x27 _x28 _x14 h4 _x29 _x36)
  have h15 : ¬ p false 2 3 := fun t => c202 h h2 h4 t h5 h8 h14
  have h16 : p true 2 3 := Classical.byContradiction (fun t => c12 h h15 t)
  have h17 : p true 3 6 := Classical.byContradiction (fun t => c18016 h t h16 h13 h12 h7 h1 _x24 _x27 _x28 h3 _x29 _x36 _x40 _x31)
  have h18 : ¬ p true 4 6 := fun t => c18002 h t h6 h17 h1 _x24 _x32 h3 _x23 _x29 _x36 _x40 _x31
  have h19 : ¬ p true 5 6 := fun t => c705 h h1 _x24 h17 t h3 h12
  exact c1409 h h13 _x28 _x29 h7 _x27 _x36 h18 h19
theorem c18018 (_x33 : p true 2 3) (_x42 : p true 5 6) (_x18 : p false 3 6) (_x25 : p true 0 4) (_x24 : p true 0 3) (_x6 : p false 0 6) (_x28 : ¬ p true 1 2) (_x35 : p true 2 5) (_x2 : p false 0 2) (_x29 : ¬ p true 1 3) (_x36 : ¬ p true 2 6) (_x40 : p true 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : ¬ p true 1 4 := fun t => c121 h _x25 _x24 _x33 _x35 _x31 t
  have h3 : ¬ p true 4 6 := fun t => c677 h _x25 _x24 _x33 _x35 _x42 t
  have h4 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h2)
  have h5 : ¬ p false 3 4 := fun t => c194 h _x6 _x2 h0 h4 t _x18
  have h6 : ¬ p false 2 4 := fun t => c210 h _x6 _x2 t h4 h1 _x18
  have h7 : p true 3 4 := Classical.byContradiction (fun t => c16 h h5 t)
  have h8 : p true 2 4 := Classical.byContradiction (fun t => c13 h h6 t)
  have h9 : ¬ p true 0 1 := fun t => c59 h _x25 t _x31 _x35 _x33 h7
  have h10 : ¬ p true 3 6 := fun t => c705 h _x25 _x24 t _x42 _x35 h8
  exact c17665 h h10 h9 _x33 _x28 h8 h3 _x24 h2 _x29 _x36 _x40
theorem c18019 (_x9 : p false 1 4) (_x12 : p false 2 3) (_x21 : ¬ p false 5 6) (_x10 : ¬ p false 1 5) (_x17 : ¬ p false 3 5) (_x18 : p false 3 6) (_x6 : p false 0 6) (_x11 : p false 1 6) (_x14 : ¬ p false 2 5) (_x2 : p false 0 2) (_x8 : p false 1 3) (_x15 : p false 2 6) (_x19 : ¬ p false 4 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 3 4 := fun t => c194 h _x6 _x2 h0 _x9 t _x18
  have h2 : ¬ p false 2 4 := fun t => c210 h _x6 _x2 t _x9 _x8 _x18
  have h3 : ¬ p false 4 6 := fun t => c202 h _x6 _x2 _x12 _x8 _x9 t
  exact c17917 h h3 _x10 _x18 _x21 _x17 h2 h1 _x6 _x11 _x14 _x2 _x8 _x15 _x19
theorem c18020 (_x13 : ¬ p false 2 4) (_x9 : ¬ p false 1 4) (_x21 : ¬ p false 5 6) (_x10 : ¬ p false 1 5) (_x17 : ¬ p false 3 5) (_x4 : ¬ p false 0 4) (_x6 : p false 0 6) (_x11 : p false 1 6) (_x14 : ¬ p false 2 5) (_x2 : p false 0 2) (_x8 : p false 1 3) (_x15 : p false 2 6) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c15405 h _x21 _x11 _x13 _x9 _x4 _x10 t _x2 _x14 _x15 _x8)
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c1777 h _x4 _x9 _x13 t _x10 _x14 _x17 _x21)
  exact c190 h _x6 _x2 h0 _x8 h1 h2
theorem c18021 (_x3 : ¬ p false 0 3) (_x32 : ¬ p true 1 6) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 0 6 := fun t => c17989 h t _x32 _x36 _x19 _x31
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h1)
  have h3 : ¬ p true 1 2 := fun t => c17938 h t _x32 _x36 _x19 _x31
  have h4 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h5 : ¬ p false 2 5 := fun t => c17906 h t _x36 _x19 _x31
  have h6 : p true 2 5 := Classical.byContradiction (fun t => c14 h h5 t)
  have h7 : ¬ p true 0 2 := fun t => c17782 h t _x36 _x19 _x31
  have h8 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h7)
  have h9 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h10 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h9)
  have h11 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h12 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h13 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h14 : ¬ p false 0 4 := fun t => c17997 h t _x3 _x32 _x36 _x19 _x31
  have h15 : p true 0 4 := Classical.byContradiction (fun t => c4 h h14 t)
  have h16 : p false 3 6 := Classical.byContradiction (fun t => c18004 h t _x3 _x32 _x36 _x19 _x31)
  have h17 : p false 0 5 := Classical.byContradiction (fun t => c18017 h t h16 h14 h13 h1 h3 _x32 h5 h7 h9 _x36 h12 _x31)
  have h18 : ¬ p false 3 5 := fun t => c338 h h17 h8 h11 h4 h10 t
  have h19 : ¬ p false 1 5 := fun t => c342 h h17 h8 h11 h16 h10 t
  have h20 : ¬ p false 5 6 := fun t => c312 h h17 h8 h0 h10 h16 t
  have h21 : p true 3 5 := Classical.byContradiction (fun t => c17 h h18 t)
  have h22 : p true 5 6 := Classical.byContradiction (fun t => c21 h h20 t)
  have h23 : ¬ p true 2 3 := fun t => c18018 h t h22 h16 h15 h13 h2 h3 h6 h8 h9 _x36 h12 _x31
  have h24 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h23)
  have h25 : ¬ p false 1 4 := fun t => c18019 h t h24 h20 h19 h18 h16 h2 h4 h5 h8 h10 h11 _x19
  have h26 : p true 1 4 := Classical.byContradiction (fun t => c9 h h25 t)
  have h27 : ¬ p true 3 6 := fun t => c17998 h h26 h17 t h15 h13 h4 h6 h8 h10 _x31
  have h28 : p false 2 4 := Classical.byContradiction (fun t => c18020 h t h25 h20 h19 h18 h14 h2 h4 h5 h8 h10 h11)
  have h29 : ¬ p false 3 4 := fun t => c214 h h2 h8 h28 t h10 h4
  have h30 : p true 3 4 := Classical.byContradiction (fun t => c16 h h29 t)
  have h31 : p false 4 6 := Classical.byContradiction (fun t => c1772 h h14 h25 h29 t h19 h5 h18 h20)
  have h32 : ¬ p false 0 1 := fun t => c164 h h8 t h10 h16 h31 h28
  have h33 : p true 0 1 := Classical.byContradiction (fun t => c1 h h32 t)
  have h34 : ¬ p true 2 4 := fun t => c61 h h13 h33 _x31 h6 t h30
  exact c17876 h h1 h21 _x32 h27 h26 h3 h34 h30 h13 h15 h33 h7 _x31
theorem c18023 (_x5 : p false 0 5) (_x21 : ¬ p false 5 6) (_x16 : ¬ p false 3 4) (_x9 : ¬ p false 1 4) (_x20 : ¬ p false 4 6) (_x4 : ¬ p false 0 4) (_x18 : p false 3 6) (_x3 : p false 0 3) (_x11 : p false 1 6) (_x14 : ¬ p false 2 5) (_x2 : p false 0 2) (_x8 : p false 1 3) (_x15 : p false 2 6) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 3 5 := fun t => c338 h _x5 _x2 _x15 _x11 _x8 t
  have h2 : ¬ p false 1 5 := fun t => c368 h _x5 _x3 _x18 _x15 h0 t
  exact c1772 h _x4 _x9 _x16 _x20 h2 _x14 h1 _x21
theorem c18024 (_x21 : ¬ p false 5 6) (_x16 : ¬ p false 3 4) (_x15 : p false 2 6) (_x9 : ¬ p false 1 4) (_x20 : ¬ p false 4 6) (_x4 : ¬ p false 0 4) (_x18 : p false 3 6) (_x3 : p false 0 3) (_x11 : p false 1 6) (_x14 : ¬ p false 2 5) (_x2 : p false 0 2) (_x8 : p false 1 3) : False := by
  have h0 : ¬ p false 0 5 := fun t => c18023 h t _x21 _x16 _x9 _x20 _x4 _x18 _x3 _x11 _x14 _x2 _x8 _x15
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c8092 h h0 _x21 _x20 _x16 _x4 _x3 _x11 t _x2 _x9 _x18)
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c1775 h _x4 _x9 _x16 _x20 h0 t _x14 _x21)
  exact c340 h _x3 _x2 _x15 _x11 h2 h1
theorem c18025 (_x13 : p false 2 4) (_x18 : p false 3 6) (_x3 : p false 0 3) (_x6 : p false 0 6) (_x11 : p false 1 6) (_x14 : ¬ p false 2 5) (_x2 : p false 0 2) (_x8 : p false 1 3) (_x15 : p false 2 6) : False := by
  have h0 : ¬ p false 0 4 := fun t => c232 h t _x3 _x8 _x11 _x15 _x13
  have h1 : ¬ p false 4 6 := fun t => c216 h _x3 _x2 _x13 t _x11 _x8
  have h2 : ¬ p false 1 4 := fun t => c230 h _x6 _x3 _x8 t _x13 _x15
  have h3 : ¬ p false 3 4 := fun t => c214 h _x6 _x2 _x13 t _x8 _x11
  have h4 : ¬ p false 5 6 := fun t => c17925 h t h2 h1 h0 _x3 h3 _x6 _x14 _x2 _x8 _x15
  exact c18024 h h4 h3 _x15 h2 h1 h0 _x18 _x3 _x11 _x14 _x2 _x8
theorem c18026 (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x8 : p false 1 3) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c17144 h _x4 _x8 t)
  exact c4881 h _x4 _x3 h0 _x2
theorem c18027 (_x21 : ¬ p false 5 6) (_x9 : ¬ p false 1 4) (_x16 : ¬ p false 3 4) (_x13 : ¬ p false 2 4) (_x18 : p false 3 6) (_x3 : p false 0 3) (_x11 : p false 1 6) (_x14 : ¬ p false 2 5) (_x2 : p false 0 2) (_x8 : p false 1 3) (_x15 : p false 2 6) : False := by
  have h0 : ¬ p false 0 4 := fun t => c18026 h t _x3 _x2 _x8
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c15405 h _x21 _x11 _x13 _x9 h0 t _x16 _x2 _x14 _x15 _x8)
  have h2 : ¬ p false 3 5 := fun t => c340 h _x3 _x2 _x15 _x11 h1 t
  have h3 : ¬ p false 0 5 := fun t => c342 h t _x2 _x15 _x18 _x8 h1
  exact c1783 h h0 _x9 _x13 _x16 h3 _x14 h2 _x21
theorem c18028 (_x9 : ¬ p false 1 4) (_x16 : ¬ p false 3 4) (_x13 : ¬ p false 2 4) (_x18 : p false 3 6) (_x3 : p false 0 3) (_x11 : p false 1 6) (_x14 : ¬ p false 2 5) (_x2 : p false 0 2) (_x8 : p false 1 3) (_x15 : p false 2 6) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 0 4 := fun t => c18026 h t _x3 _x2 _x8
  have h2 : p false 5 6 := Classical.byContradiction (fun t => c18027 h t _x9 _x16 _x13 _x18 _x3 _x11 _x14 _x2 _x8 _x15)
  have h3 : ¬ p false 3 5 := fun t => c320 h _x3 _x2 h0 _x11 h2 t
  have h4 : ¬ p false 0 5 := fun t => c348 h t _x3 _x8 h0 _x15 h2
  have h5 : ¬ p false 1 5 := fun t => c344 h _x3 _x2 _x15 h2 t _x8
  exact c1786 h h1 _x9 _x13 _x16 h4 h5 _x14 h3
theorem c18029 (_x16 : ¬ p false 3 4) (_x13 : ¬ p false 2 4) (_x18 : p false 3 6) (_x3 : p false 0 3) (_x11 : p false 1 6) (_x14 : ¬ p false 2 5) (_x2 : p false 0 2) (_x8 : p false 1 3) (_x15 : p false 2 6) : False := by
  have h0 : ¬ p false 0 4 := fun t => c18026 h t _x3 _x2 _x8
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c18028 h t _x16 _x13 _x18 _x3 _x11 _x14 _x2 _x8 _x15)
  have h2 : ¬ p false 4 6 := fun t => c224 h _x3 _x2 _x15 t h1 _x8
  have h3 : ¬ p false 5 6 := fun t => c17955 h t _x13 h0 _x16 h2 _x3 _x11 _x14 _x2 _x8 _x15
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c17956 h t h3 _x13 _x18 h0 _x16 h2 _x3 _x14 _x15)
  have h5 : ¬ p false 0 5 := fun t => c338 h t _x2 _x15 _x11 _x8 h4
  have h6 : ¬ p false 1 5 := fun t => c340 h _x3 _x2 _x15 _x11 t h4
  exact c1770 h h0 _x13 _x16 h2 h5 h6 _x14 h3
theorem c18030 (_x5 : ¬ p false 0 5) (_x21 : ¬ p false 5 6) (_x9 : ¬ p false 1 4) (_x20 : ¬ p false 4 6) (_x13 : ¬ p false 2 4) (_x4 : ¬ p false 0 4) (_x3 : p false 0 3) (_x11 : p false 1 6) (_x14 : ¬ p false 2 5) (_x2 : p false 0 2) (_x15 : p false 2 6) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c2261 h _x13 _x4 _x9 _x21 t _x3 _x2 _x5 _x11 h0 _x14)
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c1780 h _x4 _x9 _x13 _x20 _x5 t _x14 _x21)
  exact c340 h _x3 _x2 _x15 _x11 h2 h1
theorem c18031 (_x18 : p false 3 6) (_x3 : p false 0 3) (_x6 : p false 0 6) (_x11 : p false 1 6) (_x14 : ¬ p false 2 5) (_x2 : p false 0 2) (_x8 : p false 1 3) (_x15 : p false 2 6) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 0 4 := fun t => c18026 h t _x3 _x2 _x8
  have h2 : ¬ p false 2 4 := fun t => c18025 h t _x18 _x3 _x6 _x11 _x14 _x2 _x8 _x15
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c18029 h t h2 _x18 _x3 _x11 _x14 _x2 _x8 _x15)
  have h4 : ¬ p false 4 6 := fun t => c190 h _x6 _x2 h0 _x8 h3 t
  have h5 : ¬ p false 1 4 := fun t => c194 h _x6 _x2 h0 t h3 _x18
  have h6 : ¬ p false 5 6 := fun t => c17911 h _x3 h2 t h3 _x11 _x14 _x2 _x8 _x15
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c18030 h t h6 h5 h4 h2 h1 _x3 _x11 _x14 _x2 _x15)
  have h8 : ¬ p false 3 5 := fun t => c338 h h7 _x2 _x15 _x11 _x8 t
  have h9 : ¬ p false 1 5 := fun t => c368 h h7 _x3 _x18 _x15 h0 t
  exact c18020 h h2 h5 h6 h9 h8 h1 _x6 _x11 _x14 _x2 _x8 _x15
theorem c18032 (_x16 : p false 3 4) (_x3 : p false 0 3) (_x6 : p false 0 6) (_x11 : p false 1 6) (_x14 : ¬ p false 2 5) (_x2 : p false 0 2) (_x8 : p false 1 3) (_x15 : p false 2 6) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 3 6 := fun t => c18031 h t _x3 _x6 _x11 _x14 _x2 _x8 _x15
  have h2 : p true 3 6 := Classical.byContradiction (fun t => c18 h h1 t)
  have h3 : ¬ p false 0 4 := fun t => c18026 h t _x3 _x2 _x8
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h5 : ¬ p false 4 6 := fun t => c190 h _x6 _x2 h0 _x8 _x16 t
  have h6 : ¬ p false 1 4 := fun t => c220 h _x3 _x2 _x15 _x11 t _x16
  have h7 : ¬ p false 2 4 := fun t => c214 h _x6 _x2 t _x16 _x8 _x11
  have h8 : ¬ p false 5 6 := fun t => c17911 h _x3 h7 t _x16 _x11 _x14 _x2 _x8 _x15
  have h9 : p true 4 6 := Classical.byContradiction (fun t => c20 h h5 t)
  have h10 : p true 1 4 := Classical.byContradiction (fun t => c9 h h6 t)
  have h11 : p false 0 5 := Classical.byContradiction (fun t => c18030 h t h8 h6 h5 h7 h3 _x3 _x11 _x14 _x2 _x15)
  have h12 : ¬ p true 2 3 := fun t => c849 h _x31 h10 h9 h2 t h4
  have h13 : ¬ p false 3 5 := fun t => c338 h h11 _x2 _x15 _x11 _x8 t
  have h14 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h12)
  have h15 : p false 1 5 := Classical.byContradiction (fun t => c18020 h h7 h6 h8 t h13 h3 _x6 _x11 _x14 _x2 _x8 _x15)
  exact c360 h h11 _x3 h14 _x15 _x11 h15
theorem c18033 (_x13 : ¬ p false 2 4) (_x21 : ¬ p false 5 6) (_x9 : ¬ p false 1 4) (_x16 : ¬ p false 3 4) (_x39 : p true 3 6) (_x3 : p false 0 3) (_x11 : p false 1 6) (_x14 : ¬ p false 2 5) (_x2 : p false 0 2) (_x8 : p false 1 3) (_x15 : p false 2 6) (_x31 : p true 1 5) : False := by
  have h0 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h2 : ¬ p false 0 4 := fun t => c18026 h t _x3 _x2 _x8
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h4 : p false 1 5 := Classical.byContradiction (fun t => c15405 h _x21 _x11 _x13 _x9 h2 t _x16 _x2 _x14 _x15 _x8)
  have h5 : ¬ p true 2 3 := fun t => c829 h _x31 h1 h3 t _x39 h0
  have h6 : ¬ p false 3 5 := fun t => c340 h _x3 _x2 _x15 _x11 h4 t
  have h7 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h5)
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c1783 h h2 _x9 _x13 _x16 t _x14 h6 _x21)
  exact c360 h h8 _x3 h7 _x15 _x11 h4
theorem c18034 (_x21 : ¬ p false 5 6) (_x9 : ¬ p false 1 4) (_x3 : p false 0 3) (_x6 : p false 0 6) (_x11 : p false 1 6) (_x14 : ¬ p false 2 5) (_x2 : p false 0 2) (_x8 : p false 1 3) (_x15 : p false 2 6) (_x40 : p true 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h1 : ¬ p false 3 4 := fun t => c18032 h t _x3 _x6 _x11 _x14 _x2 _x8 _x15 _x31
  have h2 : p true 3 4 := Classical.byContradiction (fun t => c16 h h1 t)
  have h3 : ¬ p false 3 6 := fun t => c18031 h t _x3 _x6 _x11 _x14 _x2 _x8 _x15
  have h4 : p true 3 6 := Classical.byContradiction (fun t => c18 h h3 t)
  have h5 : ¬ p false 0 4 := fun t => c18026 h t _x3 _x2 _x8
  have h6 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h7 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h8 : p false 2 4 := Classical.byContradiction (fun t => c18033 h t _x21 _x9 h1 h4 _x3 _x11 _x14 _x2 _x8 _x15 _x31)
  have h9 : ¬ p false 4 6 := fun t => c216 h _x3 _x2 h8 t _x11 _x8
  have h10 : p true 4 6 := Classical.byContradiction (fun t => c20 h h9 t)
  have h11 : ¬ p true 2 3 := fun t => c849 h _x31 h0 h10 h4 t h6
  have h12 : ¬ p true 3 5 := fun t => c2332 h h2 t h7 h10 _x40 h4
  have h13 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h11)
  have h14 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h12)
  exact c17926 h h14 h13 _x21 _x9 h9 h5 h1 _x6 _x11 _x14 _x2 _x8 _x15
theorem c18035 (_x9 : ¬ p false 1 4) (_x3 : p false 0 3) (_x6 : p false 0 6) (_x11 : p false 1 6) (_x14 : ¬ p false 2 5) (_x2 : p false 0 2) (_x8 : p false 1 3) (_x15 : p false 2 6) (_x40 : p true 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 3 4 := fun t => c18032 h t _x3 _x6 _x11 _x14 _x2 _x8 _x15 _x31
  have h2 : ¬ p false 0 4 := fun t => c18026 h t _x3 _x2 _x8
  have h3 : p false 5 6 := Classical.byContradiction (fun t => c18034 h t _x9 _x3 _x6 _x11 _x14 _x2 _x8 _x15 _x40 _x31)
  have h4 : ¬ p false 3 5 := fun t => c320 h _x3 _x2 h0 _x11 h3 t
  have h5 : ¬ p false 0 5 := fun t => c348 h t _x3 _x8 h0 _x15 h3
  have h6 : ¬ p false 1 5 := fun t => c344 h _x3 _x2 _x15 h3 t _x8
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c17925 h h3 _x9 t h2 _x3 h1 _x6 _x14 _x2 _x8 _x15)
  have h8 : p false 2 4 := Classical.byContradiction (fun t => c1786 h h2 _x9 t h1 h5 h6 _x14 h4)
  exact c216 h _x3 _x2 h8 h7 _x11 _x8
theorem c18036 (_x32 : ¬ p true 1 6) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p false 2 5 := fun t => c17906 h t _x36 _x19 _x31
  have h1 : ¬ p true 0 2 := fun t => c17782 h t _x36 _x19 _x31
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h1)
  have h3 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h3)
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h6 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h7 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h8 : ¬ p true 0 6 := fun t => c17989 h t _x32 _x36 _x19 _x31
  have h9 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h8)
  have h10 : p false 0 3 := Classical.byContradiction (fun t => c18021 h t _x32 _x36 _x19 _x31)
  have h11 : ¬ p false 0 4 := fun t => c18026 h t h10 h2 h4
  have h12 : ¬ p false 3 6 := fun t => c18031 h t h10 h9 h7 h0 h2 h4 h5
  have h13 : p true 3 6 := Classical.byContradiction (fun t => c18 h h12 t)
  have h14 : ¬ p false 3 4 := fun t => c18032 h t h10 h9 h7 h0 h2 h4 h5 _x31
  have h15 : p true 3 4 := Classical.byContradiction (fun t => c16 h h14 t)
  have h16 : p false 1 4 := Classical.byContradiction (fun t => c18035 h t h10 h9 h7 h0 h2 h4 h5 h6 _x31)
  have h17 : ¬ p false 4 6 := fun t => c224 h h10 h2 h5 t h16 h4
  have h18 : ¬ p false 2 4 := fun t => c230 h h9 h10 h4 h16 t h5
  have h19 : p true 4 6 := Classical.byContradiction (fun t => c20 h h17 t)
  have h20 : ¬ p false 5 6 := fun t => c17955 h t h18 h11 h14 h17 h10 h7 h0 h2 h4 h5
  have h21 : p true 5 6 := Classical.byContradiction (fun t => c21 h h20 t)
  have h22 : ¬ p true 3 5 := fun t => c2332 h h15 t h21 h19 h6 h13
  have h23 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h22)
  have h24 : ¬ p false 0 5 := fun t => c338 h t h2 h5 h7 h4 h23
  have h25 : ¬ p false 1 5 := fun t => c340 h h10 h2 h5 h7 t h23
  exact c1770 h h11 h18 h14 h17 h24 h25 h0 h20
theorem c18039 (_x13 : p false 2 4) (_x42 : p true 5 6) (_x9 : p false 1 4) (_x37 : p true 3 4) (_x3 : p false 0 3) (_x32 : p true 1 6) (_x23 : ¬ p true 0 2) (_x29 : ¬ p true 1 3) (_x36 : ¬ p true 2 6) (_x40 : p true 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c17407 h t _x3 h0)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h4 : ¬ p false 0 6 := fun t => c230 h t _x3 h2 _x9 _x13 h3
  have h5 : p true 0 6 := Classical.byContradiction (fun t => c6 h h4 t)
  have h6 : ¬ p true 0 3 := fun t => c567 h h5 t _x37 _x40 _x31 _x32
  have h7 : ¬ p true 3 5 := fun t => c17785 h _x32 h5 _x37 t h0 _x40 _x31
  have h8 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h7)
  have h9 : p true 3 6 := Classical.byContradiction (fun t => c17842 h _x32 h7 t h5 _x42 h6 h1 _x23 _x29 _x36 _x40 _x31)
  have h10 : ¬ p false 0 5 := fun t => c90 h t h0 _x13 _x9 h2 h8
  have h11 : ¬ p true 0 5 := fun t => c601 h t h1 _x37 h9 _x32 _x31
  exact c5 h h10 h11
theorem c18040 (_x21 : ¬ p false 5 6) (_x9 : p false 1 4) (_x16 : ¬ p false 3 4) (_x3 : p false 0 3) (_x32 : p true 1 6) (_x14 : ¬ p false 2 5) (_x23 : ¬ p true 0 2) (_x29 : ¬ p true 1 3) (_x36 : ¬ p true 2 6) (_x40 : p true 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h5 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h6 : ¬ p false 4 6 := fun t => c224 h _x3 h5 h3 t _x9 h4
  have h7 : p true 4 6 := Classical.byContradiction (fun t => c20 h h6 t)
  have h8 : ¬ p true 2 3 := fun t => c851 h _x32 _x31 h2 t h1 h7
  have h9 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h8)
  have h10 : ¬ p false 0 4 := fun t => c18026 h t _x3 h5 h4
  have h11 : p true 0 4 := Classical.byContradiction (fun t => c17407 h t _x3 h5)
  have h12 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h13 : ¬ p false 2 4 := fun t => c18039 h t h12 _x9 h1 _x3 _x32 _x23 _x29 _x36 _x40 _x31
  have h14 : p true 2 4 := Classical.byContradiction (fun t => c13 h h13 t)
  have h15 : ¬ p true 0 6 := fun t => c479 h t h11 h14 h2 _x31 _x32
  have h16 : ¬ p true 3 6 := fun t => c853 h _x32 _x31 h2 h14 h1 t
  have h17 : ¬ p true 0 1 := fun t => c427 h h11 t _x32 h12 h2 h14
  have h18 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h15)
  have h19 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h16)
  have h20 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h17)
  have h21 : ¬ p false 1 5 := fun t => c12541 h h3 _x9 h1 h9 h10 h5 t h20 h6 h4 h18
  have h22 : p false 3 5 := Classical.byContradiction (fun t => c17956 h t _x21 h13 h19 h10 _x16 h6 _x3 _x14 h3)
  have h23 : p false 0 5 := Classical.byContradiction (fun t => c1770 h h10 h13 _x16 h6 t h21 _x14 _x21)
  exact c378 h h18 h23 h22 h4 h0 h3
theorem c18041 (_x9 : p false 1 4) (_x16 : ¬ p false 3 4) (_x3 : p false 0 3) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h2 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h2)
  have h4 : ¬ p true 0 2 := fun t => c17782 h t _x36 _x19 _x31
  have h5 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h4)
  have h6 : ¬ p false 0 4 := fun t => c18026 h t _x3 h5 h3
  have h7 : p true 1 6 := Classical.byContradiction (fun t => c18036 h t _x36 _x19 _x31)
  have h8 : ¬ p false 2 5 := fun t => c17906 h t _x36 _x19 _x31
  have h9 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h10 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h11 : ¬ p false 4 6 := fun t => c224 h _x3 h5 h9 t _x9 h3
  have h12 : p false 5 6 := Classical.byContradiction (fun t => c18040 h t _x9 _x16 _x3 h7 h8 h4 h2 _x36 h10 _x31)
  have h13 : ¬ p false 0 5 := fun t => c348 h t _x3 h3 h0 h9 h12
  have h14 : ¬ p false 1 5 := fun t => c344 h _x3 h5 h9 h12 t h3
  have h15 : ¬ p false 3 5 := fun t => c17963 h h12 t h13 h11 _x9 _x36 _x19 _x31
  have h16 : ¬ p false 0 6 := fun t => c17638 h h6 h11 h14 _x3 _x16 t h8 h15 h13 h3 h9
  have h17 : p true 3 5 := Classical.byContradiction (fun t => c17 h h15 t)
  have h18 : p true 0 6 := Classical.byContradiction (fun t => c6 h h16 t)
  exact c17785 h h7 h18 h1 h17 h5 h10 _x31
theorem c18042 (_x6 : ¬ p false 0 6) (_x16 : ¬ p false 3 4) (_x3 : p false 0 3) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 1 4 := fun t => c18041 h t _x16 _x3 _x36 _x19 _x31
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c9 h h1 t)
  have h3 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h4 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h4)
  have h6 : ¬ p true 0 2 := fun t => c17782 h t _x36 _x19 _x31
  have h7 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h6)
  have h8 : ¬ p false 0 4 := fun t => c18026 h t _x3 h7 h5
  have h9 : p true 0 4 := Classical.byContradiction (fun t => c17407 h t _x3 h7)
  have h10 : p true 1 6 := Classical.byContradiction (fun t => c18036 h t _x36 _x19 _x31)
  have h11 : ¬ p false 2 5 := fun t => c17906 h t _x36 _x19 _x31
  have h12 : p true 2 5 := Classical.byContradiction (fun t => c14 h h11 t)
  have h13 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h14 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h15 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h16 : ¬ p true 0 3 := fun t => c567 h h15 t h3 h14 _x31 h10
  have h17 : ¬ p true 3 5 := fun t => c17785 h h10 h15 h3 t h7 h14 _x31
  have h18 : ¬ p true 1 2 := fun t => c485 h h15 h9 h14 h12 t h10
  have h19 : ¬ p true 2 4 := fun t => c479 h h15 h9 t h12 _x31 h10
  have h20 : ¬ p false 1 6 := fun t => c17951 h h2 _x3 h15 h18 t h11 h6 h4 _x36 h14 _x31
  have h21 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h17)
  have h22 : p true 3 6 := Classical.byContradiction (fun t => c1454 h h6 h18 h19 _x36 h16 h4 h17 t)
  have h23 : ¬ p true 0 1 := fun t => c531 h h15 t _x31 h14 h3 h22
  have h24 : ¬ p true 0 5 := fun t => c601 h t h9 h3 h22 h10 _x31
  have h25 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h23)
  have h26 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h24)
  have h27 : ¬ p false 3 6 := fun t => c270 h h26 h25 h0 h13 t h21
  exact c2013 h h27 h20 h8 h1 _x19 _x16 _x6 h5 _x3 h26 h0
theorem c18043 (_x17 : p false 3 5) (_x6 : p false 0 6) (_x9 : ¬ p false 1 4) (_x16 : ¬ p false 3 4) (_x3 : p false 0 3) (_x14 : ¬ p false 2 5) (_x2 : p false 0 2) (_x8 : p false 1 3) (_x15 : p false 2 6) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 0 4 := fun t => c18026 h t _x3 _x2 _x8
  have h2 : ¬ p false 0 5 := fun t => c378 h _x6 t _x17 _x8 h0 _x15
  have h3 : ¬ p false 5 6 := fun t => c310 h _x6 _x2 h0 _x8 _x17 t
  have h4 : ¬ p false 1 5 := fun t => c362 h _x6 _x3 _x17 t h0 _x15
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c1775 h h1 _x9 _x16 t h2 h4 _x14 h3)
  have h6 : p false 2 4 := Classical.byContradiction (fun t => c1785 h h1 _x9 t _x16 h2 h4 _x14 h3)
  exact c226 h _x6 _x3 _x8 h0 h6 h5
theorem c18044 (_x21 : ¬ p false 5 6) (_x5 : ¬ p false 0 5) (_x17 : ¬ p false 3 5) (_x6 : p false 0 6) (_x9 : ¬ p false 1 4) (_x16 : ¬ p false 3 4) (_x4 : ¬ p false 0 4) (_x3 : p false 0 3) (_x14 : ¬ p false 2 5) (_x8 : p false 1 3) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c1783 h _x4 _x9 t _x16 _x5 _x14 _x17 _x21)
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c1773 h _x4 _x9 _x16 t _x5 _x14 _x17 _x21)
  exact c226 h _x6 _x3 _x8 h0 h1 h2
theorem c18045 (_x5 : ¬ p false 0 5) (_x6 : p false 0 6) (_x9 : ¬ p false 1 4) (_x16 : ¬ p false 3 4) (_x3 : p false 0 3) (_x14 : ¬ p false 2 5) (_x2 : p false 0 2) (_x8 : p false 1 3) (_x15 : p false 2 6) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 3 5 := fun t => c18043 h t _x6 _x9 _x16 _x3 _x14 _x2 _x8 _x15
  have h2 : ¬ p false 0 4 := fun t => c18026 h t _x3 _x2 _x8
  have h3 : p false 5 6 := Classical.byContradiction (fun t => c18044 h t _x5 h1 _x6 _x9 _x16 h2 _x3 _x14 _x8)
  have h4 : ¬ p false 1 5 := fun t => c344 h _x3 _x2 _x15 h3 t _x8
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c17925 h h3 _x9 t h2 _x3 _x16 _x6 _x14 _x2 _x8 _x15)
  have h6 : p false 2 4 := Classical.byContradiction (fun t => c1786 h h2 _x9 t _x16 _x5 h4 _x14 h1)
  exact c226 h _x6 _x3 _x8 h0 h6 h5
theorem c18046 (_x16 : ¬ p false 3 4) (_x3 : p false 0 3) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h1)
  have h3 : ¬ p true 0 2 := fun t => c17782 h t _x36 _x19 _x31
  have h4 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h3)
  have h5 : ¬ p false 0 4 := fun t => c18026 h t _x3 h4 h2
  have h6 : p true 1 6 := Classical.byContradiction (fun t => c18036 h t _x36 _x19 _x31)
  have h7 : ¬ p false 2 5 := fun t => c17906 h t _x36 _x19 _x31
  have h8 : p true 2 5 := Classical.byContradiction (fun t => c14 h h7 t)
  have h9 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h10 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h11 : ¬ p false 1 4 := fun t => c18041 h t _x16 _x3 _x36 _x19 _x31
  have h12 : p true 1 4 := Classical.byContradiction (fun t => c9 h h11 t)
  have h13 : p false 0 6 := Classical.byContradiction (fun t => c18042 h t _x16 _x3 _x36 _x19 _x31)
  have h14 : ¬ p false 3 5 := fun t => c18043 h t h13 h11 _x16 _x3 h7 h4 h2 h9
  have h15 : p false 0 5 := Classical.byContradiction (fun t => c18045 h t h13 h11 _x16 _x3 h7 h4 h2 h9)
  have h16 : ¬ p false 5 6 := fun t => c348 h h15 _x3 h2 h0 h9 t
  have h17 : p true 5 6 := Classical.byContradiction (fun t => c21 h h16 t)
  have h18 : ¬ p true 2 3 := fun t => c835 h h6 h12 h10 t h8 h17
  have h19 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h18)
  have h20 : ¬ p false 1 5 := fun t => c372 h h13 h15 t h2 h19 h9
  have h21 : p false 4 6 := Classical.byContradiction (fun t => c1772 h h5 h11 _x16 t h20 h7 h14 h16)
  have h22 : p false 2 4 := Classical.byContradiction (fun t => c1782 h h5 h11 t _x16 h20 h7 h14 h16)
  exact c226 h h13 _x3 h2 h0 h22 h21
theorem c18047 (_x22 : p true 0 1) (_x42 : p true 5 6) (_x38 : p true 3 5) (_x41 : p true 4 6) (_x25 : p true 0 4) (_x32 : p true 1 6) (_x35 : p true 2 5) (_x23 : ¬ p true 0 2) (_x29 : ¬ p true 1 3) (_x36 : ¬ p true 2 6) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p true 0 3 := fun t => c573 h _x25 t _x38 _x31 _x32 _x41
  have h1 : ¬ p true 2 4 := fun t => c427 h _x25 _x22 _x32 _x42 _x35 t
  have h2 : ¬ p true 3 6 := fun t => c529 h _x25 _x22 _x31 _x38 t _x41
  have h3 : ¬ p true 3 4 := fun t => c547 h _x25 _x22 _x32 _x42 _x38 t
  have h4 : ¬ p true 1 2 := fun t => c389 h _x25 _x22 t _x35 _x42 _x41
  exact c1455 h _x23 h4 h1 _x36 h0 _x29 h3 h2
theorem c18048 (_x5 : p false 0 5) (_x17 : ¬ p false 3 5) (_x6 : p false 0 6) (_x9 : ¬ p false 1 4) (_x16 : p false 3 4) (_x3 : p false 0 3) (_x32 : p true 1 6) (_x14 : ¬ p false 2 5) (_x23 : ¬ p true 0 2) (_x29 : ¬ p true 1 3) (_x36 : ¬ p true 2 6) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : ¬ p false 4 6 := fun t => c190 h _x6 h2 h0 h3 _x16 t
  have h5 : p true 4 6 := Classical.byContradiction (fun t => c20 h h4 t)
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h7 : ¬ p false 0 4 := fun t => c18026 h t _x3 h2 h3
  have h8 : p true 0 4 := Classical.byContradiction (fun t => c17407 h t _x3 h2)
  have h9 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h10 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h11 : ¬ p false 5 6 := fun t => c348 h _x5 _x3 h3 h0 h10 t
  have h12 : p true 5 6 := Classical.byContradiction (fun t => c21 h h11 t)
  have h13 : ¬ p true 0 1 := fun t => c18047 h t h12 h1 h5 h8 _x32 h9 _x23 _x29 _x36 _x31
  have h14 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h13)
  have h15 : ¬ p false 2 4 := fun t => c158 h _x6 h14 h3 _x16 t h10
  have h16 : p true 2 4 := Classical.byContradiction (fun t => c13 h h15 t)
  have h17 : p false 1 5 := Classical.byContradiction (fun t => c1777 h h7 _x9 h15 h4 t _x14 _x17 h11)
  have h18 : ¬ p true 2 3 := fun t => c827 h _x32 h6 h16 t h1 h12
  have h19 : ¬ p false 2 3 := fun t => c372 h _x6 _x5 h17 h3 t h10
  exact c12 h h19 h18
theorem c18049 (_x21 : ¬ p false 5 6) (_x5 : ¬ p false 0 5) (_x17 : ¬ p false 3 5) (_x6 : p false 0 6) (_x9 : ¬ p false 1 4) (_x16 : p false 3 4) (_x4 : ¬ p false 0 4) (_x25 : p true 0 4) (_x32 : p true 1 6) (_x14 : ¬ p false 2 5) (_x23 : ¬ p true 0 2) (_x29 : ¬ p true 1 3) (_x36 : ¬ p true 2 6) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : ¬ p false 4 6 := fun t => c190 h _x6 h2 h0 h3 _x16 t
  have h5 : p true 4 6 := Classical.byContradiction (fun t => c20 h h4 t)
  have h6 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h7 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h8 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h9 : p false 2 4 := Classical.byContradiction (fun t => c1778 h _x4 _x9 t h4 _x5 _x14 _x17 _x21)
  have h10 : ¬ p true 0 1 := fun t => c18047 h t h8 h1 h5 _x25 _x32 h6 _x23 _x29 _x36 _x31
  have h11 : ¬ p false 0 1 := fun t => c158 h _x6 t h3 _x16 h9 h7
  exact c1 h h11 h10
theorem c18050 (_x17 : ¬ p false 3 5) (_x6 : p false 0 6) (_x9 : ¬ p false 1 4) (_x16 : p false 3 4) (_x3 : p false 0 3) (_x32 : p true 1 6) (_x14 : ¬ p false 2 5) (_x23 : ¬ p true 0 2) (_x29 : ¬ p true 1 3) (_x36 : ¬ p true 2 6) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : ¬ p false 4 6 := fun t => c190 h _x6 h1 h0 h2 _x16 t
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c20 h h3 t)
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h6 : ¬ p false 0 4 := fun t => c18026 h t _x3 h1 h2
  have h7 : p true 0 4 := Classical.byContradiction (fun t => c17407 h t _x3 h1)
  have h8 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h9 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h10 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h11 : ¬ p true 0 3 := fun t => c573 h h7 t h10 _x31 _x32 h4
  have h12 : ¬ p false 0 5 := fun t => c18048 h t _x17 _x6 _x9 _x16 _x3 _x32 _x14 _x23 _x29 _x36 _x31
  have h13 : p true 0 5 := Classical.byContradiction (fun t => c5 h h12 t)
  have h14 : ¬ p true 1 2 := fun t => c487 h h13 h7 h4 _x32 t h8
  have h15 : p false 5 6 := Classical.byContradiction (fun t => c18049 h t h12 _x17 _x6 _x9 _x16 h6 h7 _x32 _x14 _x23 _x29 _x36 _x31)
  have h16 : ¬ p false 1 5 := fun t => c344 h _x3 h1 h9 h15 t h2
  have h17 : p false 2 4 := Classical.byContradiction (fun t => c1781 h h6 _x9 t h3 h12 h16 _x14 _x17)
  have h18 : ¬ p false 0 1 := fun t => c158 h _x6 t h2 _x16 h17 h9
  have h19 : p true 0 1 := Classical.byContradiction (fun t => c1 h h18 t)
  have h20 : ¬ p true 2 4 := fun t => c423 h h13 h19 _x32 h4 t h8
  have h21 : ¬ p true 3 4 := fun t => c543 h h13 h19 _x32 h4 t h10
  exact c16396 h h21 h11 h14 _x23 _x36 h5 h13 h20 h4 _x29 h19
theorem c18051 (_x37 : ¬ p true 3 4) (_x38 : ¬ p true 3 5) (_x34 : ¬ p true 2 4) (_x28 : ¬ p true 1 2) (_x22 : p true 0 1) (_x42 : p true 5 6) (_x26 : p true 0 5) (_x41 : p true 4 6) (_x30 : p true 1 4) (_x25 : p true 0 4) (_x32 : p true 1 6) (_x23 : ¬ p true 0 2) (_x29 : ¬ p true 1 3) (_x36 : ¬ p true 2 6) (_x40 : p true 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p true 3 6 := Classical.byContradiction (fun t => c17898 h _x38 _x42 t _x32 _x28 _x37 _x25 _x22 _x23 _x29 _x36)
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c16396 h _x37 t _x28 _x23 _x36 _x30 _x26 _x34 _x41 _x29 _x22)
  exact c581 h _x25 h1 h0 _x32 _x31 _x40
theorem c18052 (_x38 : ¬ p true 3 5) (_x34 : ¬ p true 2 4) (_x31 : p true 1 5) (_x28 : ¬ p true 1 2) (_x22 : p true 0 1) (_x42 : p true 5 6) (_x26 : p true 0 5) (_x41 : p true 4 6) (_x30 : p true 1 4) (_x25 : p true 0 4) (_x32 : p true 1 6) (_x23 : ¬ p true 0 2) (_x29 : ¬ p true 1 3) (_x36 : ¬ p true 2 6) (_x40 : p true 4 5) : False := by
  have h0 : p true 3 4 := Classical.byContradiction (fun t => c18051 h t _x38 _x34 _x28 _x22 _x42 _x26 _x41 _x30 _x25 _x32 _x23 _x29 _x36 _x40 _x31)
  have h1 : ¬ p true 3 6 := fun t => c535 h _x25 _x22 _x31 _x42 t h0
  have h2 : ¬ p true 0 3 := fun t => c569 h _x26 t h0 _x41 _x32 _x31
  exact c1454 h _x23 _x28 _x34 _x36 h2 _x29 _x38 h1
theorem c18053 (_x6 : p false 0 6) (_x9 : ¬ p false 1 4) (_x16 : p false 3 4) (_x3 : p false 0 3) (_x32 : p true 1 6) (_x14 : ¬ p false 2 5) (_x23 : ¬ p true 0 2) (_x29 : ¬ p true 1 3) (_x36 : ¬ p true 2 6) (_x40 : p true 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h3 : p true 0 4 := Classical.byContradiction (fun t => c17407 h t _x3 h2)
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h6 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h7 : ¬ p false 4 6 := fun t => c190 h _x6 h2 h0 h5 _x16 t
  have h8 : p true 4 6 := Classical.byContradiction (fun t => c20 h h7 t)
  have h9 : p false 3 5 := Classical.byContradiction (fun t => c18050 h t _x6 _x9 _x16 _x3 _x32 _x14 _x23 _x29 _x36 _x31)
  have h10 : ¬ p false 0 5 := fun t => c378 h _x6 t h9 h5 h0 h6
  have h11 : ¬ p false 5 6 := fun t => c310 h _x6 h2 h0 h5 h9 t
  have h12 : ¬ p false 0 1 := fun t => c17631 h _x16 t _x9 h11 _x6 h7 _x14 h9 h10 h5 h6
  have h13 : p true 0 5 := Classical.byContradiction (fun t => c5 h h10 t)
  have h14 : p true 5 6 := Classical.byContradiction (fun t => c21 h h11 t)
  have h15 : p true 0 1 := Classical.byContradiction (fun t => c1 h h12 t)
  have h16 : ¬ p true 1 2 := fun t => c487 h h13 h3 h8 _x32 t h4
  have h17 : ¬ p true 2 4 := fun t => c427 h h3 h15 _x32 h14 h4 t
  have h18 : ¬ p true 3 5 := fun t => c18047 h h15 h14 t h8 h3 _x32 h4 _x23 _x29 _x36 _x31
  exact c18052 h h18 h17 _x31 h16 h15 h14 h13 h8 h1 h3 _x32 _x23 _x29 _x36 _x40
theorem c18054 (_x41 : p true 4 6) (_x22 : p true 0 1) (_x38 : ¬ p true 3 5) (_x34 : ¬ p true 2 4) (_x28 : ¬ p true 1 2) (_x27 : p true 0 6) (_x30 : p true 1 4) (_x16 : p false 3 4) (_x3 : p false 0 3) (_x32 : p true 1 6) (_x23 : ¬ p true 0 2) (_x29 : ¬ p true 1 3) (_x36 : ¬ p true 2 6) (_x40 : p true 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c17407 h t _x3 h3)
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h6 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h7 : ¬ p true 0 5 := fun t => c16397 h _x32 _x40 _x28 _x23 _x36 _x30 t _x34 _x41 _x27 _x31 _x29 _x22
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h7)
  have h9 : ¬ p false 0 1 := fun t => c26 h h8 t h0 h2 _x16 h1
  have h10 : ¬ p false 5 6 := fun t => c348 h h8 _x3 h5 h0 h6 t
  have h11 : p true 5 6 := Classical.byContradiction (fun t => c21 h h10 t)
  have h12 : p true 3 4 := Classical.byContradiction (fun t => c17950 h t h11 _x38 _x34 h9 _x30 h4 _x27 _x28 _x23 _x29 _x36 _x31)
  have h13 : ¬ p true 3 6 := fun t => c535 h h4 _x22 _x31 h11 t h12
  have h14 : ¬ p true 0 3 := fun t => c537 h t _x22 _x31 h11 _x41 h12
  exact c17835 h h14 _x32 h13 h4 _x30 _x27 h11 _x38 _x23 _x29 _x36 _x31
theorem c18055 (_x20 : p false 4 6) (_x38 : ¬ p true 3 5) (_x34 : ¬ p true 2 4) (_x28 : ¬ p true 1 2) (_x27 : p true 0 6) (_x30 : p true 1 4) (_x16 : p false 3 4) (_x3 : p false 0 3) (_x32 : p true 1 6) (_x23 : ¬ p true 0 2) (_x29 : ¬ p true 1 3) (_x36 : ¬ p true 2 6) (_x31 : p true 1 5) : False := by
  have h0 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h3 : p true 0 4 := Classical.byContradiction (fun t => c17407 h t _x3 h2)
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h6 : ¬ p false 5 6 := fun t => c644 h _x3 h2 h1 _x20 t h0
  have h7 : ¬ p false 0 1 := fun t => c160 h h2 t h4 _x16 _x20 h5
  have h8 : ¬ p false 0 5 := fun t => c662 h t h2 h5 _x20 _x16 h0
  have h9 : p true 5 6 := Classical.byContradiction (fun t => c21 h h6 t)
  have h10 : p true 0 5 := Classical.byContradiction (fun t => c5 h h8 t)
  have h11 : p true 3 4 := Classical.byContradiction (fun t => c17950 h t h9 _x38 _x34 h7 _x30 h3 _x27 _x28 _x23 _x29 _x36 _x31)
  have h12 : ¬ p true 3 6 := fun t => c613 h _x27 h10 _x31 _x30 h11 t
  have h13 : ¬ p true 0 3 := fun t => c565 h h10 t h11 _x30 _x32 h9
  exact c17835 h h13 _x32 h12 h3 _x30 _x27 h9 _x38 _x23 _x29 _x36 _x31
theorem c18056 (_x38 : ¬ p true 3 5) (_x34 : ¬ p true 2 4) (_x28 : ¬ p true 1 2) (_x27 : p true 0 6) (_x30 : p true 1 4) (_x16 : p false 3 4) (_x3 : p false 0 3) (_x32 : p true 1 6) (_x23 : ¬ p true 0 2) (_x29 : ¬ p true 1 3) (_x36 : ¬ p true 2 6) (_x40 : p true 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h3 : p true 0 4 := Classical.byContradiction (fun t => c17407 h t _x3 h2)
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h6 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h7 : ¬ p false 4 6 := fun t => c18055 h t _x38 _x34 _x28 _x27 _x30 _x16 _x3 _x32 _x23 _x29 _x36 _x31
  have h8 : p true 4 6 := Classical.byContradiction (fun t => c20 h h7 t)
  have h9 : ¬ p true 0 1 := fun t => c18054 h h8 t _x38 _x34 _x28 _x27 _x30 _x16 _x3 _x32 _x23 _x29 _x36 _x40 _x31
  have h10 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h9)
  have h11 : ¬ p false 5 6 := fun t => c280 h h2 h10 h4 h6 t h5
  have h12 : ¬ p false 0 5 := fun t => c26 h t h10 h0 h1 _x16 h6
  have h13 : p true 5 6 := Classical.byContradiction (fun t => c21 h h11 t)
  have h14 : p true 0 5 := Classical.byContradiction (fun t => c5 h h12 t)
  have h15 : ¬ p true 3 6 := fun t => c17831 h h14 h8 _x32 t h3 _x30 _x27 h13 _x38 _x23 _x29 _x36 _x31
  have h16 : ¬ p true 0 3 := fun t => c16395 h t _x32 _x28 _x23 _x36 _x30 h14 _x34 h8 _x27 _x31 _x29
  exact c17835 h h16 _x32 h15 h3 _x30 _x27 h13 _x38 _x23 _x29 _x36 _x31
theorem c18057 (_x9 : ¬ p false 1 4) (_x16 : p false 3 4) (_x3 : p false 0 3) (_x32 : p true 1 6) (_x14 : ¬ p false 2 5) (_x23 : ¬ p true 0 2) (_x29 : ¬ p true 1 3) (_x36 : ¬ p true 2 6) (_x40 : p true 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c17407 h t _x3 h0)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h4 : ¬ p false 0 6 := fun t => c18053 h t _x9 _x16 _x3 _x32 _x14 _x23 _x29 _x36 _x40 _x31
  have h5 : p true 0 6 := Classical.byContradiction (fun t => c6 h h4 t)
  have h6 : ¬ p true 1 2 := fun t => c485 h h5 h1 _x40 h2 t _x32
  have h7 : ¬ p true 2 4 := fun t => c479 h h5 h1 t h2 _x31 _x32
  have h8 : p true 3 5 := Classical.byContradiction (fun t => c18056 h t h7 h6 h5 h3 _x16 _x3 _x32 _x23 _x29 _x36 _x40 _x31)
  have h9 : ¬ p true 3 4 := fun t => c17785 h _x32 h5 t h8 h0 _x40 _x31
  have h10 : ¬ p true 3 6 := fun t => c591 h h5 h1 h3 _x31 h8 t
  have h11 : ¬ p true 0 3 := fun t => c575 h h5 t h8 _x40 h3 _x32
  exact c1455 h _x23 h6 h7 _x36 h11 _x29 h9 h10
theorem c18058 (_x1 : p false 0 1) (_x13 : p false 2 4) (_x20 : ¬ p false 4 6) (_x9 : p false 1 4) (_x16 : p false 3 4) (_x3 : p false 0 3) (_x14 : ¬ p false 2 5) (_x2 : p false 0 2) (_x15 : p false 2 6) (_x19 : ¬ p false 4 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 0 6 := fun t => c242 h t _x3 _x16 _x9 h0 _x15
  have h2 : ¬ p false 1 6 := fun t => c220 h _x3 _x2 _x15 t _x9 _x16
  have h3 : ¬ p false 3 6 := fun t => c168 h _x3 _x1 _x9 _x13 _x15 t
  have h4 : p false 1 5 := Classical.byContradiction (fun t => c2401 h _x19 t _x20 h3 h1 h2 h0 _x1 _x14 _x13 _x16)
  have h5 : ¬ p false 0 5 := fun t => c124 h t _x3 _x16 _x13 h0 h4
  have h6 : ¬ p false 3 5 := fun t => c64 h _x2 _x1 h4 t _x16 _x13
  exact c1869 h h5 _x14 h6 _x19 h1 h2 h3 _x20
theorem c18059 (_x38 : p true 3 5) (_x22 : p true 0 1) (_x34 : ¬ p true 2 4) (_x28 : ¬ p true 1 2) (_x27 : p true 0 6) (_x41 : p true 4 6) (_x25 : p true 0 4) (_x32 : p true 1 6) (_x23 : ¬ p true 0 2) (_x29 : ¬ p true 1 3) (_x36 : ¬ p true 2 6) (_x40 : p true 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h1 : ¬ p true 3 4 := fun t => c17785 h _x32 _x27 t _x38 h0 _x40 _x31
  have h2 : ¬ p true 0 3 := fun t => c573 h _x25 t _x38 _x31 _x32 _x41
  have h3 : ¬ p true 3 6 := fun t => c529 h _x25 _x22 _x31 _x38 t _x41
  exact c1455 h _x23 _x28 _x34 _x36 h2 _x29 h1 h3
theorem c18060 (_x42 : p true 5 6) (_x38 : ¬ p true 3 5) (_x22 : p true 0 1) (_x34 : ¬ p true 2 4) (_x28 : ¬ p true 1 2) (_x9 : p false 1 4) (_x3 : p false 0 3) (_x32 : p true 1 6) (_x23 : ¬ p true 0 2) (_x29 : ¬ p true 1 3) (_x36 : ¬ p true 2 6) (_x40 : p true 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c17407 h t _x3 h1)
  have h3 : ¬ p true 3 4 := fun t => c18039 h h0 _x42 _x9 t _x3 _x32 _x23 _x29 _x36 _x40 _x31
  have h4 : p true 3 6 := Classical.byContradiction (fun t => c17898 h _x38 _x42 t _x32 _x28 h3 h2 _x22 _x23 _x29 _x36)
  have h5 : p true 0 3 := Classical.byContradiction (fun t => c1456 h _x23 _x28 _x34 _x36 t _x29 h3 _x38)
  exact c581 h h2 h5 h4 _x32 _x31 _x40
theorem c18061 (_x3 : p false 0 3) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 1 6 := Classical.byContradiction (fun t => c18036 h t _x36 _x19 _x31)
  have h2 : ¬ p false 2 5 := fun t => c17906 h t _x36 _x19 _x31
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h h2 t)
  have h4 : ¬ p true 0 2 := fun t => c17782 h t _x36 _x19 _x31
  have h5 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h4)
  have h6 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h6)
  have h8 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h9 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h10 : p true 0 4 := Classical.byContradiction (fun t => c17407 h t _x3 h5)
  have h11 : p false 3 4 := Classical.byContradiction (fun t => c18046 h t _x3 _x36 _x19 _x31)
  have h12 : p false 1 4 := Classical.byContradiction (fun t => c18057 h t h11 _x3 h1 h2 h4 h6 _x36 h9 _x31)
  have h13 : ¬ p false 4 6 := fun t => c224 h _x3 h5 h8 t h12 h7
  have h14 : ¬ p false 0 6 := fun t => c242 h t _x3 h11 h12 h0 h8
  have h15 : p true 4 6 := Classical.byContradiction (fun t => c20 h h13 t)
  have h16 : p true 0 6 := Classical.byContradiction (fun t => c6 h h14 t)
  have h17 : ¬ p true 1 2 := fun t => c485 h h16 h10 h9 h3 t h1
  have h18 : ¬ p true 2 4 := fun t => c479 h h16 h10 t h3 _x31 h1
  have h19 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h18)
  have h20 : ¬ p false 0 1 := fun t => c18058 h t h19 h13 h12 h11 _x3 h2 h5 h8 _x19
  have h21 : p true 0 1 := Classical.byContradiction (fun t => c1 h h20 t)
  have h22 : ¬ p true 3 5 := fun t => c18059 h t h21 h18 h17 h16 h15 h10 h1 h4 h6 _x36 h9 _x31
  have h23 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h22)
  have h24 : ¬ p true 5 6 := fun t => c18060 h t h22 h21 h18 h17 h12 _x3 h1 h4 h6 _x36 h9 _x31
  have h25 : ¬ p false 0 5 := fun t => c74 h t h5 h0 h12 h11 h23
  have h26 : ¬ p false 5 6 := fun t => c17963 h t h23 h25 h13 h12 _x36 _x19 _x31
  exact c21 h h26 h24
theorem c18062 (_x37 : p true 3 4) (_x17 : p false 3 5) (_x22 : p true 0 1) (_x24 : p true 0 3) (_x32 : p true 1 6) (_x2 : p false 0 2) (_x8 : p false 1 3) (_x40 : p true 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 5 6 := fun t => c549 h _x24 _x22 _x32 t _x40 _x37
  have h2 : ¬ p true 0 6 := fun t => c567 h t _x24 _x37 _x40 _x31 _x32
  have h3 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h1)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h2)
  exact c310 h h4 _x2 h0 _x8 _x17 h3
theorem c18063 (_x38 : ¬ p true 3 5) (_x1 : ¬ p false 0 1) (_x34 : ¬ p true 2 4) (_x24 : p true 0 3) (_x32 : p true 1 6) (_x35 : p true 2 5) (_x23 : ¬ p true 0 2) (_x29 : ¬ p true 1 3) (_x36 : ¬ p true 2 6) (_x40 : p true 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h2 : ¬ p true 3 6 := fun t => c581 h h1 _x24 t _x32 _x31 _x40
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h4 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h6 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h7 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h8 : ¬ p true 3 4 := fun t => c18062 h t h7 h3 _x24 _x32 h4 h5 _x40 _x31
  have h9 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h8)
  have h10 : p true 1 2 := Classical.byContradiction (fun t => c1452 h _x23 t _x34 _x36 _x29 h8 _x38 h2)
  have h11 : ¬ p true 0 6 := fun t => c17836 h _x34 h8 _x32 h2 h1 t _x38 _x23 _x29 _x36 _x40
  have h12 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h11)
  have h13 : ¬ p false 4 6 := fun t => c190 h h12 h4 h0 h5 h9 t
  have h14 : ¬ p false 0 5 := fun t => c378 h h12 t h7 h5 h0 h6
  have h15 : p true 4 6 := Classical.byContradiction (fun t => c20 h h13 t)
  have h16 : p true 0 5 := Classical.byContradiction (fun t => c5 h h14 t)
  exact c487 h h16 h1 h15 _x32 h10 _x35
theorem c18064 (_x28 : p true 1 2) (_x20 : p false 4 6) (_x25 : p true 0 4) (_x22 : p true 0 1) (_x24 : p true 0 3) (_x32 : p true 1 6) (_x35 : p true 2 5) (_x2 : p false 0 2) (_x8 : p false 1 3) (_x40 : p true 4 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 0 6 := fun t => c485 h t _x25 _x40 _x35 _x28 _x32
  have h2 : ¬ p true 3 4 := fun t => c33 h _x24 _x22 _x28 _x35 _x40 t
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h1)
  have h4 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h2)
  exact c190 h h3 _x2 h0 _x8 h4 _x20
theorem c18065 (_x6 : p false 0 6) (_x38 : p true 3 5) (_x25 : p true 0 4) (_x22 : p true 0 1) (_x34 : ¬ p true 2 4) (_x24 : p true 0 3) (_x32 : p true 1 6) (_x35 : p true 2 5) (_x23 : ¬ p true 0 2) (_x8 : p false 1 3) (_x40 : p true 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h2 : ¬ p true 4 6 := fun t => c573 h _x25 _x24 _x38 _x31 _x32 t
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h2)
  have h4 : ¬ p true 1 2 := fun t => c18064 h t h3 _x25 _x22 _x24 _x32 _x35 h1 _x8 _x40
  have h5 : ¬ p true 3 6 := fun t => c581 h _x25 _x24 t _x32 _x31 _x40
  have h6 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h5)
  have h7 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h8 : ¬ p false 3 4 := fun t => c190 h _x6 h1 h0 _x8 t h3
  have h9 : ¬ p false 1 4 := fun t => c210 h _x6 h1 h7 t _x8 h6
  have h10 : p true 3 4 := Classical.byContradiction (fun t => c16 h h8 t)
  have h11 : p true 1 4 := Classical.byContradiction (fun t => c9 h h9 t)
  have h12 : ¬ p true 5 6 := fun t => c547 h _x25 _x22 _x32 t _x38 h10
  have h13 : ¬ p true 2 3 := fun t => c59 h _x25 _x22 _x31 _x35 t h10
  exact c9748 h h12 h11 _x34 h13 h4 _x23 _x24 _x38 h5 _x40 h2
theorem c18066 (_x1 : ¬ p false 0 1) (_x34 : ¬ p true 2 4) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : ¬ p false 0 3 := fun t => c18061 h t _x36 _x19 _x31
  have h2 : p true 0 3 := Classical.byContradiction (fun t => c3 h h1 t)
  have h3 : p true 1 6 := Classical.byContradiction (fun t => c18036 h t _x36 _x19 _x31)
  have h4 : ¬ p false 2 5 := fun t => c17906 h t _x36 _x19 _x31
  have h5 : p true 2 5 := Classical.byContradiction (fun t => c14 h h4 t)
  have h6 : ¬ p true 0 2 := fun t => c17782 h t _x36 _x19 _x31
  have h7 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h7)
  have h9 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h10 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h11 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h12 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h13 : ¬ p false 0 4 := fun t => c17144 h t h8 _x1
  have h14 : p true 3 5 := Classical.byContradiction (fun t => c18063 h t _x1 _x34 h2 h3 h5 h6 h7 _x36 h10 _x31)
  have h15 : ¬ p true 4 6 := fun t => c573 h h12 h2 h14 _x31 h3 t
  have h16 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h15)
  have h17 : ¬ p false 0 6 := fun t => c18065 h t h14 h12 h11 _x34 h2 h3 h5 h6 h8 h10 _x31
  have h18 : p true 0 6 := Classical.byContradiction (fun t => c6 h h17 t)
  have h19 : ¬ p false 3 4 := fun t => c17970 h h0 _x1 h17 h13 t h16 h1 h4 h8 h9 _x19
  have h20 : ¬ p true 3 4 := fun t => c567 h h18 h2 t h10 _x31 h3
  exact c16 h h19 h20
theorem c18067 (_x27 : p true 0 6) (_x22 : p true 0 1) (_x1 : p false 0 1) (_x34 : ¬ p true 2 4) (_x24 : p true 0 3) (_x32 : p true 1 6) (_x35 : p true 2 5) (_x23 : ¬ p true 0 2) (_x29 : ¬ p true 1 3) (_x36 : ¬ p true 2 6) (_x40 : p true 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h3 : ¬ p true 3 4 := fun t => c567 h _x27 _x24 t _x40 _x31 _x32
  have h4 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h3)
  have h5 : ¬ p false 4 6 := fun t => c160 h h0 _x1 h1 h4 t h2
  have h6 : p true 4 6 := Classical.byContradiction (fun t => c20 h h5 t)
  have h7 : ¬ p true 3 6 := fun t => c533 h _x24 _x22 _x31 _x40 h6 t
  have h8 : ¬ p true 3 5 := fun t => c545 h _x24 _x22 _x32 h6 _x40 t
  have h9 : ¬ p true 1 2 := fun t => c387 h _x27 _x22 t _x35 _x40 h6
  exact c1452 h _x23 h9 _x34 _x36 _x29 h3 h8 h7
theorem c18068 (_x22 : p true 0 1) (_x34 : ¬ p true 2 4) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c18066 h t _x34 _x36 _x19 _x31)
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h3 : ¬ p false 0 3 := fun t => c18061 h t _x36 _x19 _x31
  have h4 : p true 0 3 := Classical.byContradiction (fun t => c3 h h3 t)
  have h5 : p true 1 6 := Classical.byContradiction (fun t => c18036 h t _x36 _x19 _x31)
  have h6 : ¬ p false 2 5 := fun t => c17906 h t _x36 _x19 _x31
  have h7 : p true 2 5 := Classical.byContradiction (fun t => c14 h h6 t)
  have h8 : ¬ p true 0 2 := fun t => c17782 h t _x36 _x19 _x31
  have h9 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h8)
  have h10 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h11 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h10)
  have h12 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h13 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h14 : ¬ p true 0 6 := fun t => c18067 h t _x22 h1 _x34 h4 h5 h7 h8 h10 _x36 h13 _x31
  have h15 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h14)
  have h16 : ¬ p false 3 4 := fun t => c158 h h15 h1 h11 t h2 h12
  have h17 : p true 3 4 := Classical.byContradiction (fun t => c16 h h16 t)
  have h18 : ¬ p true 5 6 := fun t => c549 h h4 _x22 h5 t h13 h17
  have h19 : ¬ p false 3 5 := fun t => c18062 h h17 t _x22 h4 h5 h9 h11 h13 _x31
  have h20 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h18)
  have h21 : p true 3 5 := Classical.byContradiction (fun t => c17 h h19 t)
  have h22 : ¬ p true 4 6 := fun t => c545 h h4 _x22 h5 t h13 h21
  have h23 : ¬ p true 0 4 := fun t => c18065 h h15 h21 t _x22 _x34 h4 h5 h7 h8 h11 h13 _x31
  have h24 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h22)
  have h25 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h23)
  have h26 : ¬ p false 1 5 := fun t => c436 h h25 h9 h0 t h20 h24
  have h27 : ¬ p false 0 5 := fun t => c384 h t h1 h0 h2 h24 h20
  have h28 : ¬ p false 2 3 := fun t => c154 h h15 h1 h11 t h2 h24
  have h29 : ¬ p false 3 6 := fun t => c164 h h9 h1 h11 t h24 h2
  exact c1671 h h3 h28 h16 h29 h27 h26 h6 _x19
theorem c18069 (_x20 : p false 4 6) (_x6 : p false 0 6) (_x34 : ¬ p true 2 4) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h0)
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c18066 h t _x34 _x36 _x19 _x31)
  have h4 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h5 : ¬ p false 3 4 := fun t => c158 h _x6 h3 h1 t h2 h4
  have h6 : ¬ p false 0 3 := fun t => c18061 h t _x36 _x19 _x31
  have h7 : p true 0 3 := Classical.byContradiction (fun t => c3 h h6 t)
  have h8 : p true 1 6 := Classical.byContradiction (fun t => c18036 h t _x36 _x19 _x31)
  have h9 : ¬ p false 2 5 := fun t => c17906 h t _x36 _x19 _x31
  have h10 : p true 2 5 := Classical.byContradiction (fun t => c14 h h9 t)
  have h11 : ¬ p true 0 2 := fun t => c17782 h t _x36 _x19 _x31
  have h12 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h11)
  have h13 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h14 : ¬ p false 2 3 := fun t => c154 h _x6 h3 h1 t h2 _x20
  have h15 : ¬ p false 3 6 := fun t => c164 h h12 h3 h1 t _x20 h2
  have h16 : p true 2 3 := Classical.byContradiction (fun t => c12 h h14 t)
  have h17 : p true 3 6 := Classical.byContradiction (fun t => c18 h h15 t)
  have h18 : ¬ p true 1 4 := fun t => c843 h h8 t h13 h10 h16 h17
  have h19 : ¬ p true 0 4 := fun t => c581 h t h7 h17 h8 _x31 h13
  have h20 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h18)
  have h21 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h19)
  have h22 : ¬ p false 5 6 := fun t => c10137 h t h14 h15 h6 h20 h9 h4 h5 h3 h2 h12 _x20
  have h23 : p false 1 5 := Classical.byContradiction (fun t => c10491 h h15 h22 _x19 t h4 h20 h5 h14 h9 h2 _x6)
  exact c13225 h h15 h20 h23 h5 h2 h14 h6 h21 h4 h3 _x6
theorem c18070 (_x27 : ¬ p true 0 6) (_x34 : ¬ p true 2 4) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 0 1 := fun t => c18068 h t _x34 _x36 _x19 _x31
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c18066 h t _x34 _x36 _x19 _x31)
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h4 : ¬ p false 0 3 := fun t => c18061 h t _x36 _x19 _x31
  have h5 : p true 0 3 := Classical.byContradiction (fun t => c3 h h4 t)
  have h6 : p true 1 6 := Classical.byContradiction (fun t => c18036 h t _x36 _x19 _x31)
  have h7 : ¬ p false 2 5 := fun t => c17906 h t _x36 _x19 _x31
  have h8 : p true 2 5 := Classical.byContradiction (fun t => c14 h h7 t)
  have h9 : ¬ p true 0 2 := fun t => c17782 h t _x36 _x19 _x31
  have h10 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h9)
  have h11 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h12 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h11)
  have h13 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h14 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h15 : ¬ p false 3 4 := fun t => c158 h h14 h2 h12 t h3 h13
  have h16 : p true 3 4 := Classical.byContradiction (fun t => c16 h h15 t)
  have h17 : ¬ p false 4 6 := fun t => c18069 h t h14 _x34 _x36 _x19 _x31
  have h18 : p true 4 6 := Classical.byContradiction (fun t => c20 h h17 t)
  have h19 : ¬ p true 0 5 := fun t => c569 h t h5 h16 h18 h6 _x31
  have h20 : ¬ p true 2 3 := fun t => c851 h h6 _x31 h8 t h16 h18
  have h21 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h19)
  have h22 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h20)
  have h23 : ¬ p false 3 5 := fun t => c378 h h14 h21 t h12 h0 h13
  have h24 : ¬ p false 5 6 := fun t => c276 h h21 h2 h12 h22 h13 t
  have h25 : p true 3 5 := Classical.byContradiction (fun t => c17 h h23 t)
  have h26 : ¬ p true 1 2 := fun t => c17929 h h24 h25 h21 h5 h3 h15 h14 h16 t h7 h10 h12 h13 _x19
  have h27 : ¬ p true 0 4 := fun t => c573 h t h5 h25 _x31 h6 h18
  exact c945 h h1 h27 h19 _x27 h26 h20 _x34 _x36
theorem c18071 (_x4 : p false 0 4) (_x16 : p false 3 4) (_x12 : p false 2 3) (_x1 : p false 0 1) (_x13 : p false 2 4) (_x14 : ¬ p false 2 5) (_x2 : p false 0 2) (_x8 : p false 1 3) (_x15 : p false 2 6) (_x19 : ¬ p false 4 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 0 6 := fun t => c158 h t _x1 _x8 _x16 _x13 _x15
  have h2 : ¬ p false 4 6 := fun t => c160 h _x2 _x1 _x8 _x16 t _x15
  have h3 : ¬ p false 1 6 := fun t => c218 h _x4 _x2 _x15 t _x8 _x16
  have h4 : ¬ p false 3 6 := fun t => c17706 h _x4 t _x16 _x8 _x15
  have h5 : p false 1 5 := Classical.byContradiction (fun t => c2401 h _x19 t h2 h4 h1 h3 h0 _x1 _x14 _x13 _x16)
  have h6 : ¬ p false 3 5 := fun t => c62 h _x4 _x1 h5 t _x12 _x13
  have h7 : ¬ p false 0 5 := fun t => c94 h t _x2 _x13 _x16 _x8 h5
  exact c1869 h h7 _x14 h6 _x19 h1 h3 h4 h2
theorem c18072 (_x34 : ¬ p true 2 4) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p false 0 3 := fun t => c18061 h t _x36 _x19 _x31
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c3 h h0 t)
  have h2 : p true 1 6 := Classical.byContradiction (fun t => c18036 h t _x36 _x19 _x31)
  have h3 : ¬ p false 2 5 := fun t => c17906 h t _x36 _x19 _x31
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c14 h h3 t)
  have h5 : ¬ p true 0 2 := fun t => c17782 h t _x36 _x19 _x31
  have h6 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h5)
  have h7 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h7)
  have h9 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h10 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h11 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h12 : p false 0 1 := Classical.byContradiction (fun t => c18066 h t _x34 _x36 _x19 _x31)
  have h13 : p true 0 6 := Classical.byContradiction (fun t => c18070 h t _x34 _x36 _x19 _x31)
  have h14 : ¬ p true 2 3 := fun t => c359 h h13 h1 t h4 _x31 h2
  have h15 : ¬ p true 3 4 := fun t => c567 h h13 h1 t h10 _x31 h2
  have h16 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h14)
  have h17 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h15)
  have h18 : ¬ p false 4 6 := fun t => c160 h h6 h12 h8 h17 t h9
  have h19 : p true 4 6 := Classical.byContradiction (fun t => c20 h h18 t)
  have h20 : ¬ p false 0 4 := fun t => c18071 h t h17 h16 h12 h11 h3 h6 h8 h9 _x19
  have h21 : p true 0 4 := Classical.byContradiction (fun t => c4 h h20 t)
  have h22 : ¬ p true 3 6 := fun t => c581 h h21 h1 t h2 _x31 h10
  have h23 : ¬ p true 3 5 := fun t => c573 h h21 h1 t _x31 h2 h19
  exact c17836 h _x34 h15 h2 h22 h21 h13 h23 h5 h7 _x36 h10
theorem c18073 (_x25 : p true 0 4) (_x16 : p false 3 4) (_x1 : p false 0 1) (_x34 : p true 2 4) (_x24 : p true 0 3) (_x32 : p true 1 6) (_x14 : ¬ p false 2 5) (_x2 : p false 0 2) (_x8 : p false 1 3) (_x15 : p false 2 6) (_x40 : p true 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 4 6 := fun t => c160 h _x2 _x1 _x8 _x16 t _x15
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c20 h h1 t)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h4 : ¬ p true 3 6 := fun t => c581 h _x25 _x24 t _x32 _x31 _x40
  have h5 : ¬ p true 3 5 := fun t => c573 h _x25 _x24 t _x31 _x32 h2
  have h6 : ¬ p true 0 6 := fun t => c479 h t _x25 _x34 h3 _x31 _x32
  have h7 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h4)
  have h8 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h5)
  have h9 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h6)
  have h10 : ¬ p false 0 5 := fun t => c270 h t _x1 h0 _x15 h7 h8
  have h11 : ¬ p false 1 4 := fun t => c172 h _x2 _x1 t _x16 h7 _x15
  have h12 : ¬ p false 5 6 := fun t => c280 h _x2 _x1 _x8 h8 t _x15
  exact c17631 h _x16 _x1 h11 h12 h9 h1 _x14 h8 h10 _x8 _x15
theorem c18074 (_x16 : p false 3 4) (_x1 : p false 0 1) (_x34 : p true 2 4) (_x24 : p true 0 3) (_x32 : p true 1 6) (_x14 : ¬ p false 2 5) (_x23 : ¬ p true 0 2) (_x29 : ¬ p true 1 3) (_x15 : p false 2 6) (_x40 : p true 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : ¬ p false 4 6 := fun t => c160 h h2 _x1 h3 _x16 t _x15
  have h5 : p true 4 6 := Classical.byContradiction (fun t => c20 h h4 t)
  have h6 : ¬ p true 0 4 := fun t => c18073 h t _x16 _x1 _x34 _x24 _x32 _x14 h2 h3 _x15 _x40 _x31
  have h7 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h6)
  have h8 : ¬ p false 3 6 := fun t => c17706 h h7 t _x16 h3 _x15
  have h9 : ¬ p false 0 6 := fun t => c258 h t h7 _x16 h3 h0 _x15
  have h10 : p true 3 6 := Classical.byContradiction (fun t => c18 h h8 t)
  have h11 : p true 0 6 := Classical.byContradiction (fun t => c6 h h9 t)
  have h12 : ¬ p true 2 3 := fun t => c859 h _x32 _x31 _x40 _x34 t h10
  have h13 : ¬ p true 3 4 := fun t => c853 h _x32 _x31 h1 _x34 t h10
  have h14 : ¬ p true 0 5 := fun t => c703 h t _x24 h10 h5 _x34 h1
  have h15 : ¬ p true 0 1 := fun t => c533 h _x24 t _x31 _x40 h5 h10
  have h16 : ¬ p true 3 5 := fun t => c691 h h11 _x24 t h1 _x34 h5
  exact c1011 h h15 _x23 h6 h14 _x29 h12 h13 h16
theorem c18075 (_x20 : ¬ p false 4 6) (_x27 : ¬ p true 0 6) (_x22 : ¬ p true 0 1) (_x39 : ¬ p true 3 6) (_x16 : ¬ p false 3 4) (_x1 : p false 0 1) (_x24 : p true 0 3) (_x32 : p true 1 6) (_x14 : ¬ p false 2 5) (_x23 : ¬ p true 0 2) (_x29 : ¬ p true 1 3) (_x15 : p false 2 6) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h2 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h3 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h5 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h7 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h8 : ¬ p true 0 5 := fun t => c569 h t _x24 h3 h7 _x32 _x31
  have h9 : ¬ p true 2 3 := fun t => c851 h _x32 _x31 h4 t h3 h7
  have h10 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h8)
  have h11 : p true 3 5 := Classical.byContradiction (fun t => c999 h _x22 _x23 h8 _x27 _x29 h9 t _x39)
  have h12 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h9)
  have h13 : ¬ p false 3 5 := fun t => c378 h h1 h10 t h6 h0 _x15
  have h14 : ¬ p false 1 5 := fun t => c372 h h1 h10 t h6 h12 _x15
  have h15 : ¬ p false 5 6 := fun t => c276 h h10 _x1 h6 h12 _x15 t
  have h16 : ¬ p true 0 4 := fun t => c573 h t _x24 h11 _x31 _x32 h7
  have h17 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h16)
  have h18 : ¬ p false 1 4 := fun t => c222 h h17 h5 _x15 h2 h6 t
  have h19 : ¬ p false 2 4 := fun t => c254 h h1 h17 t h0 h6 h2
  exact c1762 h h18 h19 _x16 _x20 h14 _x14 h13 h15
theorem c18076 (_x41 : p true 4 6) (_x25 : p true 0 4) (_x27 : ¬ p true 0 6) (_x22 : ¬ p true 0 1) (_x39 : ¬ p true 3 6) (_x37 : p true 3 4) (_x24 : p true 0 3) (_x32 : p true 1 6) (_x35 : p true 2 5) (_x23 : ¬ p true 0 2) (_x29 : ¬ p true 1 3) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p true 0 5 := fun t => c569 h t _x24 _x37 _x41 _x32 _x31
  have h1 : ¬ p true 2 3 := fun t => c851 h _x32 _x31 _x35 t _x37 _x41
  have h2 : ¬ p true 3 5 := fun t => c573 h _x25 _x24 t _x31 _x32 _x41
  exact c999 h _x22 _x23 h0 _x27 _x29 h1 h2 _x39
theorem c18077 (_x1 : p false 0 1) (_x34 : p true 2 4) (_x24 : p true 0 3) (_x32 : p true 1 6) (_x14 : ¬ p false 2 5) (_x23 : ¬ p true 0 2) (_x29 : ¬ p true 1 3) (_x36 : ¬ p true 2 6) (_x40 : p true 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h5 : ¬ p false 3 4 := fun t => c18074 h t _x1 _x34 _x24 _x32 _x14 _x23 _x29 h4 _x40 _x31
  have h6 : p true 3 4 := Classical.byContradiction (fun t => c16 h h5 t)
  have h7 : ¬ p true 3 6 := fun t => c853 h _x32 _x31 h1 _x34 h6 t
  have h8 : ¬ p true 0 1 := fun t => c61 h _x24 t _x31 h1 _x34 h6
  have h9 : ¬ p true 0 6 := fun t => c567 h t _x24 h6 _x40 _x31 _x32
  have h10 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h7)
  have h11 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h9)
  have h12 : p false 4 6 := Classical.byContradiction (fun t => c18075 h t h9 h8 h7 h5 _x1 _x24 _x32 _x14 _x23 _x29 h4 _x31)
  have h13 : ¬ p false 0 4 := fun t => c192 h t h2 h0 h3 h10 h12
  have h14 : p true 0 4 := Classical.byContradiction (fun t => c4 h h13 t)
  have h15 : ¬ p true 1 2 := fun t => c17886 h t _x34 h6 _x24 h14 h3 h4 _x40 _x31
  have h16 : ¬ p true 4 6 := fun t => c18076 h t h14 h9 h8 h7 h6 _x24 _x32 h1 _x23 _x29 _x31
  have h17 : p true 1 4 := Classical.byContradiction (fun t => c1411 h h8 h15 _x29 t h9 _x36 h7 h16)
  have h18 : ¬ p true 2 3 := fun t => c121 h h14 _x24 t h1 _x31 h17
  have h19 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h18)
  have h20 : ¬ p false 5 6 := fun t => c18006 h t _x1 h12 h19 h13 h11 _x14 h2 h3 h4
  have h21 : p false 0 5 := Classical.byContradiction (fun t => c18007 h _x1 h12 h19 t h10 h13 h11 _x14 h2 h3 h4)
  have h22 : p true 5 6 := Classical.byContradiction (fun t => c21 h h20 t)
  have h23 : ¬ p false 3 5 := fun t => c378 h h11 h21 t h3 h0 h4
  have h24 : ¬ p true 3 5 := fun t => c577 h h14 _x24 t h22 _x32 h17
  exact c17 h h23 h24
theorem c18078 (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h2 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h2)
  have h4 : ¬ p true 0 2 := fun t => c17782 h t _x36 _x19 _x31
  have h5 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h4)
  have h6 : ¬ p false 2 5 := fun t => c17906 h t _x36 _x19 _x31
  have h7 : p true 2 5 := Classical.byContradiction (fun t => c14 h h6 t)
  have h8 : p true 1 6 := Classical.byContradiction (fun t => c18036 h t _x36 _x19 _x31)
  have h9 : ¬ p false 0 3 := fun t => c18061 h t _x36 _x19 _x31
  have h10 : p true 0 3 := Classical.byContradiction (fun t => c3 h h9 t)
  have h11 : p true 2 4 := Classical.byContradiction (fun t => c18072 h t _x36 _x19 _x31)
  have h12 : ¬ p false 0 1 := fun t => c18077 h t h11 h10 h8 h6 h4 h2 _x36 h1 _x31
  have h13 : p true 0 1 := Classical.byContradiction (fun t => c1 h h12 t)
  have h14 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t h12)
  have h15 : ¬ p true 5 6 := fun t => c427 h h14 h13 h8 t h7 h11
  have h16 : ¬ p true 3 4 := fun t => c61 h h10 h13 _x31 h7 h11 t
  have h17 : ¬ p true 3 6 := fun t => c581 h h14 h10 t h8 _x31 h1
  have h18 : ¬ p true 0 6 := fun t => c479 h t h14 h11 h7 _x31 h8
  have h19 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h15)
  have h20 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h16)
  have h21 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h17)
  have h22 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h18)
  have h23 : ¬ p false 3 5 := fun t => c310 h h22 h5 h0 h3 t h19
  have h24 : ¬ p false 1 4 := fun t => c194 h h22 h5 h0 t h20 h21
  have h25 : p true 3 5 := Classical.byContradiction (fun t => c17 h h23 t)
  have h26 : p true 1 4 := Classical.byContradiction (fun t => c9 h h24 t)
  exact c49 h h10 h13 h26 h11 h7 h25
theorem c18079 (_x24 : p true 0 3) (_x41 : p true 4 6) (_x27 : ¬ p true 0 6) (_x26 : ¬ p true 0 5) (_x32 : p true 1 6) (_x23 : ¬ p true 0 2) (_x29 : ¬ p true 1 3) (_x25 : p true 0 4) (_x35 : p true 2 5) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h2 : ¬ p true 0 1 := fun t => c421 h _x25 t _x32 h0 _x35 h1
  have h3 : ¬ p true 3 5 := fun t => c693 h _x25 _x24 t _x35 h0 _x41
  have h4 : ¬ p true 3 6 := fun t => c701 h _x25 _x24 t h0 _x35 h1
  have h5 : p true 3 4 := Classical.byContradiction (fun t => c998 h h2 _x23 _x26 _x27 _x29 t h3 h4)
  exact c18076 h _x41 _x25 _x27 h2 h4 h5 _x24 _x32 _x35 _x23 _x29 _x31
theorem c18080 (_x38 : ¬ p true 3 5) (_x6 : p false 0 6) (_x5 : p false 0 5) (_x32 : p true 1 6) (_x23 : ¬ p true 0 2) (_x8 : p false 1 3) (_x34 : p true 2 4) (_x35 : p true 2 5) (_x16 : p false 3 4) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h2 : ¬ p false 4 6 := fun t => c190 h _x6 h1 h0 _x8 _x16 t
  have h3 : p true 4 6 := Classical.byContradiction (fun t => c20 h h2 t)
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h5 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h6 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h7 : ¬ p false 5 6 := fun t => c310 h _x6 h1 h0 _x8 h6 t
  have h8 : ¬ p false 1 4 := fun t => c74 h _x5 h1 h0 t _x16 h6
  have h9 : p true 5 6 := Classical.byContradiction (fun t => c21 h h7 t)
  have h10 : p true 1 4 := Classical.byContradiction (fun t => c9 h h8 t)
  exact c3074 h _x23 _x31 _x38 _x32 h4 h5 h9 _x34 h3 _x35 h10
theorem c18081 (_x32 : p true 1 6) (_x23 : ¬ p true 0 2) (_x29 : ¬ p true 1 3) (_x25 : p true 0 4) (_x34 : p true 2 4) (_x14 : ¬ p false 2 5) (_x16 : p false 3 4) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h5 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h6 : ¬ p true 0 5 := fun t => c481 h t _x25 _x34 h4 _x32 _x31
  have h7 : ¬ p true 0 1 := fun t => c421 h _x25 t _x32 h4 h3 h5
  have h8 : ¬ p true 0 6 := fun t => c479 h t _x25 _x34 h3 _x31 _x32
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h6)
  have h10 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h7)
  have h11 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h8)
  have h12 : ¬ p false 4 6 := fun t => c190 h h11 h1 h0 h2 _x16 t
  have h13 : p true 4 6 := Classical.byContradiction (fun t => c20 h h12 t)
  have h14 : ¬ p true 0 3 := fun t => c18079 h t h13 h8 h6 _x32 _x23 _x29 _x25 h3 _x19 _x31
  have h15 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h14)
  have h16 : p true 3 5 := Classical.byContradiction (fun t => c18080 h t h11 h9 _x32 _x23 h2 _x34 h3 _x16 _x19 _x31)
  have h17 : ¬ p true 3 4 := fun t => c857 h _x32 _x31 h16 t _x34 h4
  have h18 : p false 2 6 := Classical.byContradiction (fun t => c12544 h h16 _x14 t _x25 h1 h10 h12)
  have h19 : ¬ p true 1 4 := fun t => c12735 h h16 h7 _x23 h5 _x31 h6 _x32 h4 _x34 t h3 h17 _x29
  have h20 : ¬ p false 1 4 := fun t => c242 h h11 h15 _x16 t h0 h18
  exact c9 h h20 h19
theorem c18082 (_x38 : p true 3 5) (_x6 : p false 0 6) (_x11 : p false 1 6) (_x2 : p false 0 2) (_x8 : p false 1 3) (_x25 : p true 0 4) (_x14 : ¬ p false 2 5) (_x16 : p false 3 4) (_x36 : p true 2 6) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : ¬ p false 4 6 := fun t => c190 h _x6 _x2 h0 _x8 _x16 t
  have h3 : p true 4 6 := Classical.byContradiction (fun t => c20 h h2 t)
  have h4 : ¬ p true 0 1 := fun t => c409 h _x25 t _x31 h1 _x36 h3
  have h5 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h4)
  have h6 : p false 2 6 := Classical.byContradiction (fun t => c12544 h _x38 _x14 t _x25 _x2 h5 h2)
  have h7 : ¬ p true 0 3 := fun t => c693 h _x25 t _x38 h1 _x36 h3
  have h8 : ¬ p false 0 3 := fun t => c18032 h _x16 t _x6 _x11 _x14 _x2 _x8 h6 _x31
  exact c3 h h8 h7
theorem c18083 (_x3 : p false 0 3) (_x17 : p false 3 5) (_x1 : p false 0 1) (_x6 : p false 0 6) (_x11 : p false 1 6) (_x2 : p false 0 2) (_x8 : p false 1 3) (_x14 : ¬ p false 2 5) (_x16 : p false 3 4) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 5 6 := fun t => c310 h _x6 _x2 h0 _x8 _x17 t
  have h2 : ¬ p false 2 4 := fun t => c214 h _x6 _x2 t _x16 _x8 _x11
  have h3 : ¬ p false 4 6 := fun t => c190 h _x6 _x2 h0 _x8 _x16 t
  have h4 : ¬ p false 0 4 := fun t => c18026 h t _x3 _x2 _x8
  have h5 : ¬ p false 2 6 := fun t => c18032 h _x16 _x3 _x6 _x11 _x14 _x2 _x8 t _x31
  have h6 : p false 3 6 := Classical.byContradiction (fun t => c5002 h t h3 _x14 h5 _x3 _x2 _x1)
  have h7 : ¬ p false 1 4 := fun t => c194 h _x6 _x2 h0 t _x16 h6
  have h8 : ¬ p false 1 5 := fun t => c314 h _x6 _x2 h0 t _x17 h6
  have h9 : ¬ p false 0 5 := fun t => c318 h t _x2 h0 _x11 h6 _x17
  exact c1780 h h4 h7 h2 h3 h9 h8 _x14 h1
theorem c18084 (_x6 : p false 0 6) (_x11 : p false 1 6) (_x2 : p false 0 2) (_x8 : p false 1 3) (_x25 : p true 0 4) (_x14 : ¬ p false 2 5) (_x16 : p false 3 4) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h4 : ¬ p false 4 6 := fun t => c190 h _x6 _x2 h0 _x8 _x16 t
  have h5 : ¬ p false 2 4 := fun t => c214 h _x6 _x2 t _x16 _x8 _x11
  have h6 : p true 4 6 := Classical.byContradiction (fun t => c20 h h4 t)
  have h7 : ¬ p true 0 1 := fun t => c409 h _x25 t _x31 h1 h2 h6
  have h8 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h7)
  have h9 : ¬ p true 3 5 := fun t => c18082 h t _x6 _x11 _x2 _x8 _x25 _x14 _x16 h2 _x31
  have h10 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h9)
  have h11 : ¬ p false 5 6 := fun t => c310 h _x6 _x2 h0 _x8 h10 t
  have h12 : ¬ p false 0 3 := fun t => c18083 h t h10 h8 _x6 _x11 _x2 _x8 _x14 _x16 _x31
  have h13 : p true 0 3 := Classical.byContradiction (fun t => c3 h h12 t)
  have h14 : ¬ p true 3 6 := fun t => c701 h _x25 h13 t h2 h1 h3
  have h15 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h14)
  have h16 : ¬ p false 1 4 := fun t => c194 h _x6 _x2 h0 t _x16 h15
  have h17 : ¬ p false 1 5 := fun t => c314 h _x6 _x2 h0 t h10 h15
  have h18 : ¬ p false 0 5 := fun t => c318 h t _x2 h0 _x11 h15 h10
  have h19 : ¬ p false 0 4 := fun t => c198 h t _x2 h0 _x11 h15 _x16
  exact c1780 h h19 h16 h5 h4 h18 h17 _x14 h11
theorem c18085 (_x24 : p true 0 3) (_x38 : ¬ p true 3 5) (_x30 : ¬ p true 1 4) (_x28 : ¬ p true 1 2) (_x22 : ¬ p true 0 1) (_x6 : ¬ p false 0 6) (_x32 : ¬ p true 1 6) (_x2 : p false 0 2) (_x25 : p true 0 4) (_x14 : ¬ p false 2 5) (_x16 : p false 3 4) (_x36 : p true 2 6) (_x40 : p true 4 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h3 : ¬ p false 0 5 := fun t => c74 h t _x2 h0 h1 _x16 h2
  have h4 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h5 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h6 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h7 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h8 : ¬ p true 3 4 := fun t => c687 h h5 _x24 t _x40 h7 _x36
  have h9 : ¬ p true 3 6 := fun t => c701 h _x25 _x24 t _x36 h7 _x40
  have h10 : p true 2 3 := Classical.byContradiction (fun t => c1252 h _x22 _x28 _x30 _x32 t h8 _x38 h9)
  have h11 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h9)
  have h12 : ¬ p true 5 6 := fun t => c681 h _x25 _x24 h10 _x36 t _x40
  have h13 : ¬ p false 2 4 := fun t => c184 h _x2 h4 h6 h11 _x16 t
  have h14 : ¬ p false 0 4 := fun t => c198 h t _x2 h0 h6 h11 _x16
  have h15 : ¬ p false 2 6 := fun t => c172 h _x2 h4 h1 _x16 h11 t
  have h16 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h12)
  have h17 : ¬ p false 0 3 := fun t => c320 h t _x2 h0 h6 h16 h2
  have h18 : ¬ p false 2 3 := fun t => c308 h _x2 h4 h6 h16 h2 t
  exact c912 h h17 h14 h3 _x6 h18 h13 _x14 h15
theorem c18086 (_x39 : ¬ p true 3 6) (_x41 : p true 4 6) (_x24 : ¬ p true 0 3) (_x26 : p true 0 5) (_x38 : ¬ p true 3 5) (_x30 : ¬ p true 1 4) (_x28 : ¬ p true 1 2) (_x22 : ¬ p true 0 1) (_x27 : p true 0 6) (_x32 : ¬ p true 1 6) (_x25 : p true 0 4) (_x36 : p true 2 6) (_x40 : p true 4 5) : False := by
  have h0 : p true 2 3 := Classical.byContradiction (fun t => c1254 h _x22 _x28 _x30 _x32 _x24 t _x38 _x39)
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c8147 h _x24 _x30 _x32 t _x22 _x28 _x36 _x39 _x25 _x41 _x26)
  exact c741 h _x27 _x26 _x40 h1 h0 _x36
theorem c18087 (_x38 : ¬ p true 3 5) (_x30 : ¬ p true 1 4) (_x28 : ¬ p true 1 2) (_x22 : ¬ p true 0 1) (_x6 : ¬ p false 0 6) (_x32 : ¬ p true 1 6) (_x2 : p false 0 2) (_x25 : p true 0 4) (_x14 : ¬ p false 2 5) (_x16 : p false 3 4) (_x36 : p true 2 6) (_x40 : p true 4 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h3 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h5 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h6 : ¬ p false 0 5 := fun t => c74 h t _x2 h0 h1 _x16 h5
  have h7 : p true 0 5 := Classical.byContradiction (fun t => c5 h h6 t)
  have h8 : ¬ p true 0 3 := fun t => c18085 h t _x38 _x30 _x28 _x22 _x6 _x32 _x2 _x25 _x14 _x16 _x36 _x40
  have h9 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h8)
  have h10 : ¬ p false 4 6 := fun t => c200 h h9 _x2 h0 h3 t _x16
  have h11 : p true 4 6 := Classical.byContradiction (fun t => c20 h h10 t)
  have h12 : p true 3 6 := Classical.byContradiction (fun t => c18086 h t h11 h8 h7 _x38 _x30 _x28 _x22 h2 _x32 _x25 _x36 _x40)
  have h13 : ¬ p true 2 3 := fun t => c723 h h2 _x25 _x40 h4 t h12
  have h14 : ¬ p true 3 4 := fun t => c721 h h7 _x25 t h12 _x36 h4
  exact c1256 h _x22 _x28 _x30 _x32 h8 h13 h14 _x38
theorem c18088 (_x23 : ¬ p true 0 2) (_x29 : ¬ p true 1 3) (_x25 : p true 0 4) (_x34 : p true 2 4) (_x14 : ¬ p false 2 5) (_x16 : p false 3 4) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h4 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h5 : ¬ p true 1 6 := fun t => c18081 h t _x23 _x29 _x25 _x34 _x14 _x16 _x19 _x31
  have h6 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h5)
  have h7 : ¬ p false 0 6 := fun t => c18084 h t h6 h4 h0 _x25 _x14 _x16 _x19 _x31
  have h8 : p true 0 6 := Classical.byContradiction (fun t => c6 h h7 t)
  have h9 : ¬ p true 0 1 := fun t => c411 h h8 t _x31 h3 _x34 h2
  have h10 : ¬ p true 1 2 := fun t => c483 h h8 _x25 h3 _x31 t h2
  have h11 : ¬ p true 1 4 := fun t => c471 h h8 _x25 t _x31 h1 h2
  have h12 : p true 3 5 := Classical.byContradiction (fun t => c18087 h t h11 h10 h9 h7 h5 h4 _x25 _x14 _x16 h2 h3)
  have h13 : ¬ p true 0 3 := fun t => c695 h h8 t h12 h3 _x34 h2
  have h14 : ¬ p true 2 3 := fun t => c725 h h8 _x25 h3 h12 t h2
  have h15 : ¬ p true 3 4 := fun t => c719 h h8 _x25 t h12 h1 h2
  have h16 : ¬ p true 3 6 := fun t => c711 h h8 _x25 _x34 h1 h12 t
  exact c1255 h h9 h10 h11 h5 h13 h14 h15 h16
theorem c18089 (_x38 : p true 3 5) (_x30 : ¬ p true 1 4) (_x28 : ¬ p true 1 2) (_x22 : ¬ p true 0 1) (_x27 : p true 0 6) (_x32 : ¬ p true 1 6) (_x23 : p true 0 2) (_x25 : p true 0 4) (_x34 : p true 2 4) (_x35 : p true 2 5) (_x36 : p true 2 6) (_x40 : p true 4 5) : False := by
  have h0 : ¬ p true 0 3 := fun t => c695 h _x27 t _x38 _x40 _x34 _x36
  have h1 : ¬ p true 2 3 := fun t => c725 h _x27 _x25 _x40 _x38 t _x36
  have h2 : ¬ p true 3 4 := fun t => c719 h _x27 _x25 t _x38 _x35 _x36
  have h3 : ¬ p true 3 6 := fun t => c661 h _x25 _x23 _x36 t _x38 _x40
  exact c1255 h _x22 _x28 _x30 _x32 h0 h1 h2 h3
theorem c18090 (_x39 : ¬ p true 3 6) (_x24 : ¬ p true 0 3) (_x38 : ¬ p true 3 5) (_x30 : ¬ p true 1 4) (_x28 : ¬ p true 1 2) (_x22 : ¬ p true 0 1) (_x27 : p true 0 6) (_x32 : ¬ p true 1 6) (_x23 : p true 0 2) (_x16 : p false 3 4) (_x36 : p true 2 6) (_x40 : p true 4 5) : False := by
  have h0 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h2 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c1254 h _x22 _x28 _x30 _x32 _x24 t _x38 _x39)
  have h4 : p true 3 4 := Classical.byContradiction (fun t => c1253 h _x22 _x28 _x30 _x32 _x24 t _x38 _x39)
  have h5 : ¬ p true 5 6 := fun t => c623 h _x27 _x23 h3 h4 _x40 t
  have h6 : ¬ p true 0 5 := fun t => c741 h _x27 t _x40 h4 h3 _x36
  have h7 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h5)
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h6)
  exact c516 h h8 h1 h0 _x16 h2 h7
theorem c18091 (_x24 : ¬ p true 0 3) (_x38 : ¬ p true 3 5) (_x30 : ¬ p true 1 4) (_x28 : ¬ p true 1 2) (_x22 : ¬ p true 0 1) (_x27 : p true 0 6) (_x32 : ¬ p true 1 6) (_x23 : p true 0 2) (_x25 : p true 0 4) (_x35 : p true 2 5) (_x16 : p false 3 4) (_x36 : p true 2 6) (_x40 : p true 4 5) : False := by
  have h0 : p true 3 6 := Classical.byContradiction (fun t => c18090 h t _x24 _x38 _x30 _x28 _x22 _x27 _x32 _x23 _x16 _x36 _x40)
  have h1 : ¬ p true 3 4 := fun t => c651 h _x27 _x23 _x35 _x40 t h0
  have h2 : ¬ p true 2 3 := fun t => c723 h _x27 _x25 _x40 _x35 t h0
  exact c1256 h _x22 _x28 _x30 _x32 _x24 h2 h1 _x38
theorem c18092 (_x27 : p true 0 6) (_x23 : p true 0 2) (_x25 : p true 0 4) (_x34 : p true 2 4) (_x14 : ¬ p false 2 5) (_x16 : p false 3 4) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h3 : ¬ p true 1 6 := fun t => c461 h _x25 _x23 h2 t _x31 h1
  have h4 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h3)
  have h5 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h6 : ¬ p true 0 1 := fun t => c411 h _x27 t _x31 h1 _x34 h2
  have h7 : ¬ p true 1 2 := fun t => c483 h _x27 _x25 h1 _x31 t h2
  have h8 : ¬ p true 1 4 := fun t => c471 h _x27 _x25 t _x31 h5 h2
  have h9 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h6)
  have h10 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h8)
  have h11 : ¬ p true 3 5 := fun t => c18089 h t h8 h7 h6 _x27 h3 _x23 _x25 _x34 h5 h2 h1
  have h12 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h11)
  have h13 : p true 0 3 := Classical.byContradiction (fun t => c18091 h t h11 h8 h7 h6 _x27 h3 _x23 _x25 h5 _x16 h2 h1)
  have h14 : ¬ p true 3 4 := fun t => c687 h _x27 h13 t h1 h5 h2
  have h15 : ¬ p true 3 6 := fun t => c701 h _x25 h13 t h2 h5 h1
  have h16 : p true 2 3 := Classical.byContradiction (fun t => c1252 h h6 h7 h8 h3 t h14 h11 h15)
  have h17 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h15)
  have h18 : ¬ p true 5 6 := fun t => c681 h _x25 h13 h16 h2 t h1
  have h19 : ¬ p true 4 6 := fun t => c675 h _x27 h13 h16 h5 h1 t
  have h20 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h18)
  have h21 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h19)
  have h22 : ¬ p false 0 6 := fun t => c514 h t h9 h10 _x16 h12 h20
  have h23 : ¬ p false 2 6 := fun t => c786 h h10 h0 t h20 h12 _x16
  have h24 : ¬ p false 0 5 := fun t => c516 h t h9 h10 _x16 h17 h20
  have h25 : ¬ p false 0 4 := fun t => c546 h t h9 h4 h20 h12 _x16
  have h26 : ¬ p false 2 4 := fun t => c754 h h4 h0 t _x16 h12 h20
  have h27 : ¬ p false 2 3 := fun t => c748 h h10 h0 t h12 h20 h21
  have h28 : ¬ p false 0 3 := fun t => c524 h t h9 h10 h21 h20 h12
  exact c912 h h28 h25 h24 h22 h27 h26 _x14 h23
theorem c18093 (_x30 : ¬ p true 1 4) (_x22 : ¬ p true 0 1) (_x39 : ¬ p true 3 6) (_x24 : p true 0 3) (_x38 : ¬ p true 3 5) (_x6 : p false 0 6) (_x32 : ¬ p true 1 6) (_x25 : p true 0 4) (_x34 : p true 2 4) (_x16 : p false 3 4) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h3 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h5 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h6 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h7 : ¬ p false 0 5 := fun t => c616 h _x6 t h2 _x16 h6 h3
  have h8 : ¬ p false 5 6 := fun t => c514 h _x6 h1 h6 _x16 h2 t
  have h9 : p true 0 5 := Classical.byContradiction (fun t => c5 h h7 t)
  have h10 : p true 5 6 := Classical.byContradiction (fun t => c21 h h8 t)
  have h11 : ¬ p true 3 4 := fun t => c685 h h9 _x24 t _x34 h4 h10
  have h12 : ¬ p true 2 3 := fun t => c681 h _x25 _x24 t h4 h10 h5
  have h13 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h12)
  have h14 : p true 1 2 := Classical.byContradiction (fun t => c1252 h _x22 t _x30 _x32 h12 h11 _x38 _x39)
  have h15 : ¬ p false 4 6 := fun t => c142 h _x6 h1 h0 h13 _x16 t
  have h16 : ¬ p true 4 6 := fun t => c489 h h9 _x25 t h4 h14 _x31
  exact c20 h h15 h16
theorem c18094 (_x22 : ¬ p true 0 1) (_x24 : p true 0 3) (_x38 : ¬ p true 3 5) (_x6 : p false 0 6) (_x23 : p true 0 2) (_x25 : p true 0 4) (_x34 : p true 2 4) (_x35 : p true 2 5) (_x16 : p false 3 4) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h3 : ¬ p true 3 6 := fun t => c701 h _x25 _x24 t h2 _x35 h1
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h5 : ¬ p true 1 6 := fun t => c461 h _x25 _x23 h2 t _x31 h1
  have h6 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c18093 h t _x22 h3 _x24 _x38 _x6 h5 _x25 _x34 _x16 _x19 _x31)
  have h8 : ¬ p true 5 6 := fun t => c465 h _x25 _x23 h2 t _x31 h7
  have h9 : ¬ p true 2 3 := fun t => c121 h _x25 _x24 t _x35 _x31 h7
  have h10 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h8)
  have h11 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h9)
  exact c262 h _x6 h6 h0 h11 h4 h10
theorem c18095 (_x24 : p true 0 3) (_x38 : ¬ p true 3 5) (_x27 : ¬ p true 0 6) (_x23 : p true 0 2) (_x29 : ¬ p true 1 3) (_x25 : p true 0 4) (_x34 : p true 2 4) (_x35 : p true 2 5) (_x16 : p false 3 4) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h3 : ¬ p true 1 6 := fun t => c461 h _x25 _x23 h2 t _x31 h1
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c18094 h t _x24 _x38 h0 _x23 _x25 _x34 _x35 _x16 _x19 _x31)
  have h5 : ¬ p true 4 6 := fun t => c413 h _x23 h4 _x31 h1 t h2
  have h6 : ¬ p true 5 6 := fun t => c415 h _x25 h4 _x31 t h2 _x34
  have h7 : ¬ p true 2 3 := fun t => c67 h _x24 h4 _x31 h1 _x34 t
  have h8 : ¬ p true 3 4 := fun t => c61 h _x24 h4 _x31 _x35 _x34 t
  exact c1739 h _x29 h7 h8 _x38 _x27 h3 h5 h6
theorem c18096 (_x22 : p true 0 1) (_x24 : ¬ p true 0 3) (_x38 : ¬ p true 3 5) (_x27 : ¬ p true 0 6) (_x23 : p true 0 2) (_x29 : ¬ p true 1 3) (_x25 : p true 0 4) (_x34 : p true 2 4) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h2 : ¬ p true 1 6 := fun t => c461 h _x25 _x23 h1 t _x31 h0
  have h3 : ¬ p true 4 6 := fun t => c413 h _x23 _x22 _x31 h0 t h1
  have h4 : ¬ p true 5 6 := fun t => c415 h _x25 _x22 _x31 t h1 _x34
  have h5 : p true 2 3 := Classical.byContradiction (fun t => c1754 h _x24 _x29 t _x38 _x27 h2 h3 h4)
  have h6 : p true 3 4 := Classical.byContradiction (fun t => c1749 h _x24 _x29 t _x38 _x27 h2 h3 h4)
  exact c69 h _x23 _x22 _x31 h0 h6 h5
theorem c18097 (_x42 : ¬ p true 5 6) (_x33 : p true 2 3) (_x1 : p false 0 1) (_x24 : ¬ p true 0 3) (_x38 : ¬ p true 3 5) (_x2 : ¬ p false 0 2) (_x27 : ¬ p true 0 6) (_x32 : ¬ p true 1 6) (_x23 : p true 0 2) (_x29 : ¬ p true 1 3) (_x14 : ¬ p false 2 5) (_x16 : p false 3 4) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h4 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h6 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h7 : ¬ p false 1 4 := fun t => c514 h h3 _x1 t _x16 h2 h6
  have h8 : ¬ p false 2 3 := fun t => c262 h h3 _x1 h0 t h2 h6
  have h9 : ¬ p false 0 4 := fun t => c546 h t _x1 h4 h6 h2 _x16
  have h10 : ¬ p false 2 6 := fun t => c272 h h1 _x1 h0 t h6 h2
  have h11 : p true 1 4 := Classical.byContradiction (fun t => c9 h h7 t)
  have h12 : p false 4 6 := Classical.byContradiction (fun t => c1469 h _x2 h8 _x14 h10 h9 h7 _x19 t)
  have h13 : ¬ p false 0 5 := fun t => c542 h t _x1 h4 h12 _x16 h2
  have h14 : p true 0 5 := Classical.byContradiction (fun t => c5 h h13 t)
  have h15 : ¬ p true 4 6 := fun t => c463 h h14 _x23 h5 t h11 _x31
  have h16 : ¬ p true 3 4 := fun t => c87 h h14 _x23 _x33 t h11 _x31
  exact c1749 h _x24 _x29 h16 _x38 _x27 _x32 h15 _x42
theorem c18098 (_x33 : p true 2 3) (_x22 : ¬ p true 0 1) (_x24 : ¬ p true 0 3) (_x38 : ¬ p true 3 5) (_x27 : ¬ p true 0 6) (_x23 : p true 0 2) (_x29 : ¬ p true 1 3) (_x25 : p true 0 4) (_x14 : ¬ p false 2 5) (_x16 : p false 3 4) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h5 : ¬ p true 1 6 := fun t => c461 h _x25 _x23 h4 t _x31 h3
  have h6 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h5)
  have h7 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h8 : ¬ p false 2 4 := fun t => c244 h h2 h7 _x16 t h0 h6
  have h9 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h10 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h11 : ¬ p false 0 2 := fun t => c18084 h h2 h6 t h10 _x25 _x14 _x16 _x19 _x31
  have h12 : p true 5 6 := Classical.byContradiction (fun t => c18097 h t _x33 h1 _x24 _x38 h11 _x27 h5 _x23 _x29 _x14 _x16 _x19 _x31)
  have h13 : ¬ p true 3 6 := fun t => c633 h _x25 _x23 _x33 t h12 h3
  have h14 : ¬ p true 1 4 := fun t => c465 h _x25 _x23 h4 h12 _x31 t
  have h15 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h14)
  have h16 : ¬ p false 0 5 := fun t => c616 h h2 t h9 _x16 h15 h6
  have h17 : ¬ p false 5 6 := fun t => c514 h h2 h1 h15 _x16 h9 t
  have h18 : ¬ p false 2 6 := fun t => c242 h h2 h7 _x16 h15 h0 t
  have h19 : p true 0 5 := Classical.byContradiction (fun t => c5 h h16 t)
  have h20 : ¬ p true 3 4 := fun t => c717 h h19 _x25 t _x33 h4 h12
  have h21 : p true 1 2 := Classical.byContradiction (fun t => c1253 h _x22 t h14 h5 _x24 h20 _x38 h13)
  have h22 : p false 4 6 := Classical.byContradiction (fun t => c14254 h _x14 _x24 t h19 _x25 h12 h18 h20 h21)
  have h23 : ¬ p false 2 3 := fun t => c142 h h2 h1 h0 t _x16 h22
  have h24 : ¬ p false 1 5 := fun t => c526 h h2 h1 t h9 _x16 h22
  exact c1519 h h11 h23 h8 h18 h16 h24 _x19 h17
theorem c18099 (_x38 : ¬ p true 3 5) (_x29 : ¬ p true 1 3) (_x25 : p true 0 4) (_x34 : p true 2 4) (_x14 : ¬ p false 2 5) (_x16 : p false 3 4) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c18088 h t _x29 _x25 _x34 _x14 _x16 _x19 _x31)
  have h2 : ¬ p true 0 6 := fun t => c18092 h t h1 _x25 _x34 _x14 _x16 _x19 _x31
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h2)
  have h4 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h6 : ¬ p true 1 6 := fun t => c461 h _x25 h1 h5 t _x31 h4
  have h7 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h6)
  have h8 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h9 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h10 : ¬ p true 0 3 := fun t => c18095 h t _x38 h2 h1 _x29 _x25 _x34 h8 _x16 _x19 _x31
  have h11 : ¬ p true 0 1 := fun t => c18096 h t h10 _x38 h2 h1 _x29 _x25 _x34 _x19 _x31
  have h12 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h11)
  have h13 : ¬ p true 2 3 := fun t => c18098 h t h11 h10 _x38 h2 h1 _x29 _x25 _x14 _x16 _x19 _x31
  have h14 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h13)
  have h15 : ¬ p false 4 6 := fun t => c142 h h3 h12 h0 h14 _x16 t
  have h16 : ¬ p false 0 5 := fun t => c380 h h3 t h9 h14 h0 h7
  have h17 : ¬ p false 5 6 := fun t => c262 h h3 h12 h0 h14 h9 t
  have h18 : p true 4 6 := Classical.byContradiction (fun t => c20 h h15 t)
  have h19 : p true 0 5 := Classical.byContradiction (fun t => c5 h h16 t)
  have h20 : p true 5 6 := Classical.byContradiction (fun t => c21 h h17 t)
  have h21 : ¬ p true 1 2 := fun t => c437 h _x25 h1 t _x31 h20 h18
  have h22 : ¬ p true 1 4 := fun t => c463 h h19 h1 h5 h18 t _x31
  have h23 : p true 3 4 := Classical.byContradiction (fun t => c1256 h h11 h21 h22 h6 h10 h13 t _x38)
  have h24 : p true 3 6 := Classical.byContradiction (fun t => c1254 h h11 h21 h22 h6 h10 h13 _x38 t)
  exact c659 h h19 h1 h5 h24 h23 h4
theorem c18100 (_x42 : p true 5 6) (_x41 : p true 4 6) (_x33 : ¬ p true 2 3) (_x22 : ¬ p true 0 1) (_x24 : ¬ p true 0 3) (_x39 : ¬ p true 3 6) (_x38 : p true 3 5) (_x32 : ¬ p true 1 6) (_x23 : p true 0 2) (_x25 : p true 0 4) (_x36 : p true 2 6) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p true 3 4 := fun t => c667 h _x25 _x23 _x36 _x42 _x38 t
  have h1 : ¬ p true 1 4 := fun t => c465 h _x25 _x23 _x36 _x42 _x31 t
  have h2 : ¬ p true 1 2 := fun t => c437 h _x25 _x23 t _x31 _x42 _x41
  exact c1255 h _x22 h2 h1 _x32 _x24 _x33 h0 _x39
theorem c18101 (_x33 : ¬ p true 2 3) (_x22 : ¬ p true 0 1) (_x24 : ¬ p true 0 3) (_x39 : ¬ p true 3 6) (_x38 : p true 3 5) (_x6 : p false 0 6) (_x32 : ¬ p true 1 6) (_x23 : p true 0 2) (_x25 : p true 0 4) (_x16 : p false 3 4) (_x36 : p true 2 6) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h2 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h3 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h4 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h5 : ¬ p false 4 6 := fun t => c142 h _x6 h1 h0 h4 _x16 t
  have h6 : p true 4 6 := Classical.byContradiction (fun t => c20 h h5 t)
  have h7 : ¬ p true 5 6 := fun t => c18100 h t h6 _x33 _x22 _x24 _x39 _x38 _x32 _x23 _x25 _x36 _x31
  have h8 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h7)
  have h9 : ¬ p false 0 5 := fun t => c356 h t h2 h4 h0 h3 h8
  have h10 : p true 0 5 := Classical.byContradiction (fun t => c5 h h9 t)
  have h11 : ¬ p true 1 4 := fun t => c463 h h10 _x23 _x36 h6 t _x31
  have h12 : ¬ p true 3 4 := fun t => c663 h h10 _x23 _x36 h6 t _x38
  have h13 : ¬ p true 1 2 := fun t => c489 h h10 _x25 h6 _x36 t _x31
  exact c8147 h _x24 h11 _x32 h12 _x22 h13 _x36 _x39 _x25 h6 h10
theorem c18102 (_x21 : p false 5 6) (_x9 : p false 1 4) (_x33 : p true 2 3) (_x1 : p false 0 1) (_x13 : ¬ p false 2 4) (_x3 : p false 0 3) (_x18 : p false 3 6) (_x38 : p true 3 5) (_x2 : ¬ p false 0 2) (_x6 : p false 0 6) (_x25 : p true 0 4) (_x16 : p false 3 4) (_x36 : p true 2 6) (_x19 : ¬ p false 4 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 2 6 := fun t => c242 h _x6 _x3 _x16 _x9 h0 t
  have h2 : ¬ p false 0 5 := fun t => c516 h t _x1 _x9 _x16 _x18 _x21
  have h3 : ¬ p false 3 5 := fun t => c514 h _x6 _x1 _x9 _x16 t _x21
  have h4 : ¬ p false 1 5 := fun t => c562 h _x6 _x3 _x16 _x9 t _x21
  have h5 : p true 0 5 := Classical.byContradiction (fun t => c5 h h2 t)
  have h6 : p false 2 3 := Classical.byContradiction (fun t => c1521 h _x2 t _x13 h1 h2 h4 h3 _x19)
  have h7 : ¬ p true 4 6 := fun t => c727 h h5 _x25 t _x36 _x33 _x38
  have h8 : ¬ p false 4 6 := fun t => c142 h _x6 _x1 h0 h6 _x16 t
  exact c20 h h8 h7
theorem c18103 (_x5 : ¬ p false 0 5) (_x20 : p false 4 6) (_x21 : ¬ p false 5 6) (_x15 : ¬ p false 2 6) (_x1 : p false 0 1) (_x13 : ¬ p false 2 4) (_x2 : ¬ p false 0 2) (_x6 : p false 0 6) (_x16 : p false 3 4) (_x19 : ¬ p false 4 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 2 3 := fun t => c142 h _x6 _x1 h0 t _x16 _x20
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c1518 h _x2 h1 _x13 _x15 _x5 t _x19 _x21)
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c1519 h _x2 h1 _x13 _x15 _x5 t _x19 _x21)
  exact c526 h _x6 _x1 h3 h2 _x16 _x20
theorem c18104 (_x22 : ¬ p true 0 1) (_x24 : ¬ p true 0 3) (_x38 : p true 3 5) (_x2 : ¬ p false 0 2) (_x6 : p false 0 6) (_x23 : p true 0 2) (_x25 : p true 0 4) (_x16 : p false 3 4) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c18078 h t _x19 _x31)
  have h3 : ¬ p true 1 6 := fun t => c461 h _x25 _x23 h2 t _x31 h1
  have h4 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h3)
  have h5 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h6 : ¬ p false 2 4 := fun t => c244 h _x6 h5 _x16 t h0 h4
  have h7 : ¬ p true 3 6 := fun t => c661 h _x25 _x23 h2 t _x38 h1
  have h8 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h7)
  have h9 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h10 : p true 2 3 := Classical.byContradiction (fun t => c18101 h t _x22 _x24 h7 _x38 _x6 h3 _x23 _x25 _x16 h2 _x31)
  have h11 : ¬ p true 1 4 := fun t => c89 h _x25 _x23 h10 _x38 _x31 t
  have h12 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h11)
  have h13 : ¬ p false 2 6 := fun t => c242 h _x6 h5 _x16 h12 h0 t
  have h14 : ¬ p false 5 6 := fun t => c18102 h t h12 h10 h9 h6 h5 h8 _x38 _x2 _x6 _x25 _x16 h2 _x19
  have h15 : p true 5 6 := Classical.byContradiction (fun t => c21 h h14 t)
  have h16 : ¬ p true 4 6 := fun t => c629 h _x25 _x23 h10 _x38 h15 t
  have h17 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h16)
  have h18 : ¬ p false 2 3 := fun t => c142 h _x6 h9 h0 t _x16 h17
  have h19 : p false 0 5 := Classical.byContradiction (fun t => c18103 h t h17 h14 h13 h9 h6 _x2 _x6 _x16 _x19)
  have h20 : ¬ p false 3 5 := fun t => c616 h _x6 h19 t _x16 h12 h4
  have h21 : ¬ p false 1 5 := fun t => c582 h h19 h5 h8 h17 h12 t
  exact c1517 h _x2 h18 h6 h13 h21 h20 _x19 h14
end A5.SevenCert
