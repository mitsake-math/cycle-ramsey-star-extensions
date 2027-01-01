import A5Seven039
namespace A5.SevenCert
variable {p : Coloring} (h : Bad p)
include h
theorem c8920 (_x24 : p true 0 3) (_x18 : p false 3 6) (_x32 : p true 1 6) (_x30 : ¬ p true 1 4) (_x36 : p true 2 6) (_x34 : p true 2 4) (_x17 : p false 3 5) (_x27 : p true 0 6) (_x31 : ¬ p true 1 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h1 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h1)
  have h3 : ¬ p true 2 5 := fun t => c353 h _x26 _x24 _x29 _x32 _x36 t
  have h4 : ¬ p true 1 2 := fun t => c8918 h t _x24 h3 _x32 _x30 _x36 _x34 _x27 _x31 _x26 _x29
  have h5 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h3)
  have h6 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h4)
  exact c768 h h0 h6 h5 _x17 _x18 h2
theorem c8921 (_x23 : ¬ p true 0 2) (_x31 : ¬ p true 1 5) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h2 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h2)
  have h4 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h5 : ¬ p false 0 6 := fun t => c8874 h t _x23 _x31 _x40 _x26 _x29
  have h6 : p true 0 6 := Classical.byContradiction (fun t => c6 h h5 t)
  have h7 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t h5 _x29)
  have h8 : p true 2 4 := Classical.byContradiction (fun t => c8898 h t _x23 _x31 _x40 _x26 _x29)
  have h9 : ¬ p false 2 6 := fun t => c8905 h t _x23 _x31 _x40 _x26 _x29
  have h10 : p true 2 6 := Classical.byContradiction (fun t => c15 h h9 t)
  have h11 : ¬ p true 1 4 := fun t => c8907 h t _x23 _x31 _x40 _x26 _x29
  have h12 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h11)
  have h13 : ¬ p false 1 6 := fun t => c8915 h t h12 h9 h8 h5 h4 h0 h1 _x26 _x29
  have h14 : p true 1 6 := Classical.byContradiction (fun t => c11 h h13 t)
  have h15 : ¬ p true 3 6 := fun t => c8919 h t _x23 _x31 _x40 _x26 _x29
  have h16 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h15)
  have h17 : ¬ p true 0 3 := fun t => c8920 h t h16 h14 h11 h10 h8 h7 h6 _x31 _x26 _x29
  have h18 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h17)
  have h19 : ¬ p false 2 4 := fun t => c92 h h18 h4 t h12 h0 h7
  have h20 : ¬ p false 1 2 := fun t => c76 h h18 h4 t h12 h1 h7
  have h21 : ¬ p false 2 5 := fun t => c652 h h18 h4 t h1 h3 h16
  have h22 : ¬ p false 0 1 := fun t => c532 h h18 t h0 h1 h3 h16
  have h23 : ¬ p false 0 5 := fun t => c582 h t h18 h16 h3 h12 h0
  have h24 : p true 2 5 := Classical.byContradiction (fun t => c14 h h21 t)
  have h25 : p false 0 4 := Classical.byContradiction (fun t => c918 h h22 t h23 h5 h20 h19 h21 h9)
  have h26 : ¬ p true 2 3 := fun t => c377 h h6 _x26 h24 t _x29 h14
  have h27 : ¬ p false 2 3 := fun t => c88 h h25 h4 t h7 h0 h12
  exact c12 h h27 h26
theorem c8922 (_x21 : p false 5 6) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) (_x12 : p false 2 3) (_x7 : ¬ p false 1 2) (_x5 : ¬ p false 0 5) (_x1 : ¬ p false 0 1) (_x6 : ¬ p false 0 6) (_x3 : p false 0 3) (_x9 : p false 1 4) (_x18 : p false 3 6) (_x10 : p false 1 5) : False := by
  have h0 : ¬ p false 0 4 := fun t => c584 h t _x3 _x18 _x21 _x10 _x9
  have h1 : ¬ p false 2 4 := fun t => c828 h _x10 _x9 t _x12 _x18 _x21
  exact c918 h _x1 h0 _x5 _x6 _x7 h1 _x14 _x15
theorem c8923 (_x25 : p true 0 4) (_x42 : p true 5 6) (_x33 : ¬ p true 2 3) (_x24 : ¬ p true 0 3) (_x35 : p true 2 5) (_x22 : p true 0 1) (_x38 : ¬ p true 3 5) (_x39 : ¬ p true 3 6) (_x32 : p true 1 6) (_x23 : p true 0 2) (_x40 : ¬ p true 4 5) (_x41 : ¬ p true 4 6) : False := by
  have h0 : ¬ p true 1 4 := fun t => c457 h _x25 _x23 _x35 _x42 _x32 t
  have h1 : ¬ p true 2 4 := fun t => c427 h _x25 _x22 _x32 _x42 _x35 t
  exact c1642 h _x24 _x33 _x38 _x39 h0 h1 _x40 _x41
theorem c8924 (_x35 : p true 2 5) (_x7 : ¬ p false 1 2) (_x3 : p false 0 3) (_x9 : p false 1 4) (_x36 : p true 2 6) (_x39 : ¬ p true 3 6) (_x32 : p true 1 6) (_x31 : ¬ p true 1 5) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h3 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h3)
  have h5 : ¬ p false 0 1 := fun t => c532 h _x3 t h2 h1 h4 h0
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h h5 t)
  have h7 : p true 0 2 := Classical.byContradiction (fun t => c8921 h t _x31 _x40 _x26 _x29)
  have h8 : ¬ p true 3 5 := fun t => c339 h _x26 h7 _x36 _x32 _x29 t
  have h9 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h8)
  have h10 : ¬ p false 0 6 := fun t => c570 h t _x3 h9 h2 _x9 h4
  have h11 : p true 0 6 := Classical.byContradiction (fun t => c6 h h10 t)
  have h12 : ¬ p false 0 5 := fun t => c582 h t _x3 h0 h4 _x9 h2
  have h13 : ¬ p true 0 3 := fun t => c353 h _x26 t _x29 _x32 _x36 _x35
  have h14 : ¬ p true 2 3 := fun t => c377 h h11 _x26 _x35 t _x29 _x32
  have h15 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h14)
  have h16 : ¬ p false 2 6 := fun t => c846 h h2 _x9 h4 t h15 h9
  have h17 : ¬ p false 2 5 := fun t => c848 h h2 _x9 h4 h0 h15 t
  have h18 : ¬ p false 5 6 := fun t => c8922 h t h17 h16 h15 _x7 h12 h5 h10 _x3 _x9 h0 h2
  have h19 : p true 5 6 := Classical.byContradiction (fun t => c21 h h18 t)
  have h20 : ¬ p true 0 4 := fun t => c8923 h t h19 h14 h13 _x35 h6 h8 _x39 _x32 h7 _x40 h3
  have h21 : p true 2 4 := Classical.byContradiction (fun t => c1643 h h13 h14 h8 _x39 h20 t _x40 h3)
  have h22 : p true 1 4 := Classical.byContradiction (fun t => c1644 h h13 h14 h8 _x39 h20 t _x40 h3)
  exact c497 h h11 _x26 _x35 h21 h22 _x32
theorem c8925 (_x7 : ¬ p false 1 2) (_x3 : p false 0 3) (_x9 : p false 1 4) (_x36 : p true 2 6) (_x39 : ¬ p true 3 6) (_x32 : p true 1 6) (_x31 : ¬ p true 1 5) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c8921 h t _x31 _x40 _x26 _x29)
  have h2 : ¬ p true 3 5 := fun t => c339 h _x26 h1 _x36 _x32 _x29 t
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h2)
  have h4 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h4)
  have h6 : ¬ p false 0 6 := fun t => c570 h t _x3 h3 h0 _x9 h5
  have h7 : p true 0 6 := Classical.byContradiction (fun t => c6 h h6 t)
  have h8 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h9 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h10 : ¬ p true 2 5 := fun t => c8924 h t _x7 _x3 _x9 _x36 _x39 _x32 _x31 _x40 _x26 _x29
  have h11 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h10)
  have h12 : ¬ p false 2 3 := fun t => c848 h h0 _x9 h5 h8 t h11
  have h13 : p true 2 3 := Classical.byContradiction (fun t => c12 h h12 t)
  have h14 : ¬ p true 5 6 := fun t => c325 h _x26 h1 h13 _x29 _x32 t
  have h15 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h14)
  have h16 : ¬ p false 0 4 := fun t => c584 h t _x3 h8 h15 h0 _x9
  have h17 : p true 0 4 := Classical.byContradiction (fun t => c4 h h16 t)
  have h18 : ¬ p true 1 4 := fun t => c253 h h7 h17 t _x29 h13 _x36
  have h19 : ¬ p true 2 4 := fun t => c257 h h7 h17 t h13 _x29 _x32
  exact c8886 h h9 h18 h10 h14 _x36 h19 h7 _x31 _x26 _x29
theorem c8926 (_x3 : p false 0 3) (_x9 : p false 1 4) (_x36 : p true 2 6) (_x39 : ¬ p true 3 6) (_x32 : p true 1 6) (_x31 : ¬ p true 1 5) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c8921 h t _x31 _x40 _x26 _x29)
  have h1 : ¬ p true 3 5 := fun t => c339 h _x26 h0 _x36 _x32 _x29 t
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h1)
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h4 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h6 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h6)
  have h8 : ¬ p false 0 6 := fun t => c570 h t _x3 h2 h4 _x9 h7
  have h9 : p true 0 6 := Classical.byContradiction (fun t => c6 h h8 t)
  have h10 : p false 1 2 := Classical.byContradiction (fun t => c8925 h t _x3 _x9 _x36 _x39 _x32 _x31 _x40 _x26 _x29)
  have h11 : ¬ p false 2 3 := fun t => c750 h h4 h10 t h3 h7 h5
  have h12 : ¬ p false 2 5 := fun t => c768 h _x9 h10 t h2 h3 h7
  have h13 : p true 2 3 := Classical.byContradiction (fun t => c12 h h11 t)
  have h14 : p true 2 5 := Classical.byContradiction (fun t => c14 h h12 t)
  exact c377 h h9 _x26 h14 h13 _x29 _x32
theorem c8927 (_x34 : p true 2 4) (_x27 : p true 0 6) (_x28 : p true 1 2) (_x24 : p true 0 3) (_x36 : p true 2 6) (_x32 : p true 1 6) (_x31 : ¬ p true 1 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 2 5 := fun t => c353 h _x26 _x24 _x29 _x32 _x36 t
  have h1 : ¬ p true 1 4 := fun t => c231 h _x27 _x24 _x29 t _x34 _x36
  exact c8918 h _x28 _x24 h0 _x32 h1 _x36 _x34 _x27 _x31 _x26 _x29
theorem c8928 (_x27 : p true 0 6) (_x33 : p true 2 3) (_x28 : p true 1 2) (_x24 : p true 0 3) (_x36 : p true 2 6) (_x32 : p true 1 6) (_x23 : p true 0 2) (_x31 : ¬ p true 1 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 5 6 := fun t => c349 h _x26 _x24 _x29 _x28 _x36 t
  have h1 : ¬ p true 2 5 := fun t => c353 h _x26 _x24 _x29 _x32 _x36 t
  have h2 : ¬ p true 3 5 := fun t => c339 h _x26 _x23 _x36 _x32 _x29 t
  have h3 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h4 : ¬ p true 2 4 := fun t => c8927 h t _x27 _x28 _x24 _x36 _x32 _x31 _x26 _x29
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c8884 h h1 h2 _x28 t h0 _x36 h4 _x27 _x31 h3 _x29)
  have h6 : ¬ p true 3 4 := fun t => c221 h _x24 _x23 _x36 _x32 h5 t
  have h7 : ¬ p true 0 4 := fun t => c241 h t _x24 _x33 _x36 _x32 h5
  exact c1792 h h7 h4 h6 h3 _x31 h1 h2 h0
theorem c8929 (_x9 : p false 1 4) (_x36 : p true 2 6) (_x39 : ¬ p true 3 6) (_x32 : p true 1 6) (_x31 : ¬ p true 1 5) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c8921 h t _x31 _x40 _x26 _x29)
  have h1 : ¬ p true 3 5 := fun t => c339 h _x26 h0 _x36 _x32 _x29 t
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h1)
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h4 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h5 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h5)
  have h7 : ¬ p false 0 3 := fun t => c8926 h t _x9 _x36 _x39 _x32 _x31 _x40 _x26 _x29
  have h8 : p true 0 3 := Classical.byContradiction (fun t => c3 h h7 t)
  have h9 : ¬ p true 2 5 := fun t => c353 h _x26 h8 _x29 _x32 _x36 t
  have h10 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h9)
  have h11 : ¬ p false 1 2 := fun t => c768 h _x9 t h10 h2 h3 h6
  have h12 : ¬ p false 2 3 := fun t => c848 h h4 _x9 h6 h3 t h10
  have h13 : p true 1 2 := Classical.byContradiction (fun t => c7 h h11 t)
  have h14 : p true 2 3 := Classical.byContradiction (fun t => c12 h h12 t)
  have h15 : ¬ p true 5 6 := fun t => c349 h _x26 h8 _x29 h13 _x36 t
  have h16 : ¬ p true 0 6 := fun t => c8928 h t h14 h13 h8 _x36 _x32 h0 _x31 _x26 _x29
  have h17 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h16)
  have h18 : ¬ p false 0 4 := fun t => c590 h h17 t _x9 h4 h2 h3
  have h19 : p true 0 4 := Classical.byContradiction (fun t => c4 h h18 t)
  have h20 : ¬ p true 2 4 := fun t => c233 h h19 h8 _x29 _x32 _x36 t
  have h21 : ¬ p true 1 4 := fun t => c241 h h19 h8 h14 _x36 _x32 t
  have h22 : ¬ p true 3 4 := fun t => c219 h h19 h0 _x36 _x32 _x29 t
  exact c1787 h h21 h20 h22 h5 _x31 h9 h1 h15
theorem c8930 (_x13 : p false 2 4) (_x7 : ¬ p false 1 2) (_x16 : p false 3 4) (_x3 : ¬ p false 0 3) (_x14 : p false 2 5) (_x6 : p false 0 6) (_x9 : ¬ p false 1 4) (_x17 : p false 3 5) (_x18 : p false 3 6) (_x10 : p false 1 5) (_x20 : p false 4 6) : False := by
  have h0 : ¬ p false 0 2 := fun t => c646 h _x6 t _x14 _x17 _x16 _x20
  have h1 : ¬ p false 1 3 := fun t => c822 h _x10 t _x18 _x20 _x13 _x14
  have h2 : ¬ p false 1 6 := fun t => c852 h t _x10 _x14 _x13 _x16 _x18
  have h3 : ¬ p false 0 4 := fun t => c710 h _x6 t _x13 _x14 _x17 _x18
  have h4 : ¬ p false 0 5 := fun t => c732 h _x6 t _x14 _x13 _x16 _x18
  exact c885 h h0 _x3 h3 h4 _x7 h1 _x9 h2
theorem c8931 (_x7 : ¬ p false 1 2) (_x16 : p false 3 4) (_x3 : ¬ p false 0 3) (_x14 : p false 2 5) (_x6 : p false 0 6) (_x9 : ¬ p false 1 4) (_x17 : p false 3 5) (_x36 : p true 2 6) (_x18 : p false 3 6) (_x32 : p true 1 6) (_x10 : p false 1 5) (_x19 : p false 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h0)
  have h2 : ¬ p false 0 2 := fun t => c646 h _x6 t _x14 _x17 _x16 h1
  have h3 : ¬ p false 0 1 := fun t => c526 h _x6 t _x10 _x17 _x16 h1
  have h4 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h6 : ¬ p true 5 6 := fun t => c349 h _x26 h4 _x29 h5 _x36 t
  have h7 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h6)
  have h8 : ¬ p false 2 4 := fun t => c8930 h t _x7 _x16 _x3 _x14 _x6 _x9 _x17 _x18 _x10 h1
  have h9 : p true 2 4 := Classical.byContradiction (fun t => c13 h h8 t)
  have h10 : ¬ p true 0 4 := fun t => c233 h t h4 _x29 _x32 _x36 h9
  have h11 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h10)
  have h12 : ¬ p false 1 6 := fun t => c598 h _x6 h11 _x16 _x17 _x10 t
  have h13 : ¬ p false 1 3 := fun t => c602 h _x6 h11 _x19 _x10 t _x18
  have h14 : ¬ p false 2 3 := fun t => c714 h _x6 h11 _x16 t _x14 h7
  have h15 : ¬ p false 2 6 := fun t => c718 h _x6 h11 _x16 _x17 _x14 t
  exact c1180 h h3 h13 _x9 h12 h2 h14 h8 h15
theorem c8932 (_x3 : ¬ p false 0 3) (_x14 : p false 2 5) (_x6 : p false 0 6) (_x9 : ¬ p false 1 4) (_x36 : p true 2 6) (_x18 : p false 3 6) (_x32 : p true 1 6) (_x23 : p true 0 2) (_x10 : p false 1 5) (_x19 : p false 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h1 : ¬ p true 3 5 := fun t => c339 h _x26 _x23 _x36 _x32 _x29 t
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h1)
  have h3 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h3)
  have h5 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h6 : ¬ p true 3 4 := fun t => c221 h h5 _x23 _x36 _x32 h0 t
  have h7 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h6)
  have h8 : ¬ p false 0 1 := fun t => c526 h _x6 t _x10 h2 h7 h4
  have h9 : ¬ p false 0 2 := fun t => c646 h _x6 t _x14 h2 h7 h4
  have h10 : p false 1 2 := Classical.byContradiction (fun t => c8931 h t h7 _x3 _x14 _x6 _x9 h2 _x36 _x18 _x32 _x10 _x19 _x26 _x29)
  have h11 : ¬ p false 2 6 := fun t => c778 h _x10 h10 t _x18 h7 _x19
  have h12 : ¬ p false 2 4 := fun t => c762 h _x10 h10 t h4 _x18 h2
  have h13 : ¬ p false 2 3 := fun t => c750 h _x10 h10 t _x18 h4 _x19
  have h14 : ¬ p false 1 3 := fun t => c772 h t h10 _x14 _x19 h4 _x18
  have h15 : ¬ p false 1 6 := fun t => c766 h t h10 _x14 h2 h7 h4
  exact c1180 h h8 h14 _x9 h15 h9 h13 h12 h11
theorem c8933 (_x14 : p false 2 5) (_x6 : p false 0 6) (_x9 : ¬ p false 1 4) (_x36 : p true 2 6) (_x18 : p false 3 6) (_x32 : p true 1 6) (_x23 : p true 0 2) (_x10 : p false 1 5) (_x19 : p false 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h1 : ¬ p true 3 5 := fun t => c339 h _x26 _x23 _x36 _x32 _x29 t
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h1)
  have h3 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h3)
  have h5 : p false 0 3 := Classical.byContradiction (fun t => c8932 h t _x14 _x6 _x9 _x36 _x18 _x32 _x23 _x10 _x19 _x26 _x29)
  have h6 : ¬ p false 0 1 := fun t => c532 h h5 t _x10 _x19 h4 _x18
  have h7 : ¬ p false 1 3 := fun t => c554 h _x6 h5 t _x10 _x19 h4
  have h8 : ¬ p false 2 4 := fun t => c690 h _x6 h5 h2 _x14 t h4
  have h9 : ¬ p false 0 2 := fun t => c652 h h5 t _x14 _x19 h4 _x18
  have h10 : ¬ p false 2 3 := fun t => c674 h _x6 h5 t _x14 _x19 h4
  have h11 : p true 0 1 := Classical.byContradiction (fun t => c1 h h6 t)
  have h12 : p true 2 4 := Classical.byContradiction (fun t => c13 h h8 t)
  have h13 : p true 2 3 := Classical.byContradiction (fun t => c12 h h10 t)
  have h14 : ¬ p true 5 6 := fun t => c397 h _x26 h11 h0 h12 _x36 t
  have h15 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h14)
  have h16 : ¬ p false 3 4 := fun t => c7363 h t h7 _x10 h10 h4 _x19 h15 _x14 h5 h8 _x6 _x9
  have h17 : p true 3 4 := Classical.byContradiction (fun t => c16 h h16 t)
  have h18 : ¬ p true 0 4 := fun t => c179 h t h11 _x32 _x36 h13 h17
  have h19 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h18)
  have h20 : ¬ p false 2 6 := fun t => c692 h h19 h5 h2 _x14 t h4
  exact c7450 h h5 h7 _x10 h20 h10 h9 h4 h19 _x19 _x18 h8 _x9
theorem c8935 (_x34 : ¬ p true 2 4) (_x11 : ¬ p false 1 6) (_x8 : ¬ p false 1 3) (_x1 : ¬ p false 0 1) (_x25 : ¬ p true 0 4) (_x24 : ¬ p true 0 3) (_x14 : ¬ p false 2 5) (_x6 : p false 0 6) (_x9 : ¬ p false 1 4) (_x38 : ¬ p true 3 5) (_x39 : ¬ p true 3 6) (_x32 : p true 1 6) (_x23 : p true 0 2) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h2 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h4 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h5 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h6 : p true 2 3 := Classical.byContradiction (fun t => c1643 h _x24 t _x38 _x39 _x25 _x34 _x40 h4)
  have h7 : ¬ p false 0 2 := fun t => c638 h _x6 t h5 h3 h1 h2
  have h8 : ¬ p false 2 6 := fun t => c694 h _x6 h0 h1 h3 h5 t
  have h9 : ¬ p true 5 6 := fun t => c325 h _x26 _x23 h6 _x29 _x32 t
  have h10 : p false 2 3 := Classical.byContradiction (fun t => c1179 h _x1 _x8 _x9 _x11 h7 t _x14 h8)
  have h11 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h9)
  exact c670 h _x6 h0 h10 h5 h3 h11
theorem c8936 (_x13 : p false 2 4) (_x21 : p false 5 6) (_x11 : ¬ p false 1 6) (_x8 : ¬ p false 1 3) (_x1 : ¬ p false 0 1) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x14 : ¬ p false 2 5) (_x6 : p false 0 6) (_x9 : ¬ p false 1 4) (_x17 : p false 3 5) (_x18 : p false 3 6) (_x19 : p false 4 5) : False := by
  have h0 : ¬ p false 0 2 := fun t => c638 h _x6 t _x13 _x19 _x17 _x18
  have h1 : ¬ p false 2 6 := fun t => c694 h _x6 _x3 _x17 _x19 _x13 t
  have h2 : ¬ p false 2 3 := fun t => c706 h _x6 _x4 _x13 t _x17 _x21
  exact c1179 h _x1 _x8 _x9 _x11 h0 h2 _x14 h1
theorem c8937 (_x2 : ¬ p false 0 2) (_x13 : ¬ p false 2 4) (_x11 : ¬ p false 1 6) (_x8 : ¬ p false 1 3) (_x1 : ¬ p false 0 1) (_x4 : p false 0 4) (_x14 : ¬ p false 2 5) (_x6 : p false 0 6) (_x9 : ¬ p false 1 4) (_x17 : p false 3 5) (_x19 : p false 4 5) : False := by
  have h0 : p false 2 6 := Classical.byContradiction (fun t => c1178 h _x1 _x8 _x9 _x11 _x2 _x13 _x14 t)
  have h1 : p false 2 3 := Classical.byContradiction (fun t => c1181 h _x1 _x8 _x9 _x11 _x2 t _x13 _x14)
  exact c724 h _x6 _x4 _x19 _x17 h1 h0
theorem c8938 (_x6 : p false 0 6) (_x36 : p true 2 6) (_x39 : ¬ p true 3 6) (_x32 : p true 1 6) (_x31 : ¬ p true 1 5) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 1 4 := fun t => c8929 h t _x36 _x39 _x32 _x31 _x40 _x26 _x29
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c9 h h0 t)
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c8921 h t _x31 _x40 _x26 _x29)
  have h3 : ¬ p true 3 5 := fun t => c339 h _x26 h2 _x36 _x32 _x29 t
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h3)
  have h5 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h6 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h7 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h8 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h9 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h8)
  have h10 : ¬ p false 2 5 := fun t => c8933 h t _x6 h0 _x36 h5 _x32 h2 h6 h7 _x26 _x29
  have h11 : p true 2 5 := Classical.byContradiction (fun t => c14 h h10 t)
  have h12 : ¬ p true 0 3 := fun t => c353 h _x26 t _x29 _x32 _x36 h11
  have h13 : ¬ p true 0 4 := fun t => c473 h _x26 t h1 _x32 _x36 h11
  have h14 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h12)
  have h15 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h13)
  have h16 : ¬ p false 0 1 := fun t => c532 h h14 t h6 h7 h9 h5
  have h17 : ¬ p false 1 3 := fun t => c554 h _x6 h14 t h6 h7 h9
  have h18 : ¬ p false 1 6 := fun t => c580 h h15 h14 h5 t h6 h7
  have h19 : p true 0 1 := Classical.byContradiction (fun t => c1 h h16 t)
  have h20 : p true 2 4 := Classical.byContradiction (fun t => c8935 h t h18 h17 h16 h13 h12 h10 _x6 h0 h3 _x39 _x32 h2 _x40 _x26 _x29)
  have h21 : ¬ p true 5 6 := fun t => c397 h _x26 h19 h1 h20 _x36 t
  have h22 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h21)
  have h23 : ¬ p false 2 4 := fun t => c8936 h t h22 h18 h17 h16 h15 h14 h10 _x6 h0 h4 h5 h7
  have h24 : p false 0 2 := Classical.byContradiction (fun t => c8937 h t h23 h18 h17 h16 h15 h10 _x6 h0 h4 h7)
  have h25 : ¬ p false 2 6 := fun t => c664 h h14 h24 t h9 h7 h4
  have h26 : ¬ p false 2 3 := fun t => c632 h h15 h24 t h5 h22 h7
  exact c1177 h h16 h17 h0 h18 h26 h23 h10 h25
theorem c8939 (_x35 : p true 2 5) (_x27 : p true 0 6) (_x30 : p true 1 4) (_x38 : ¬ p true 3 5) (_x36 : p true 2 6) (_x39 : ¬ p true 3 6) (_x32 : p true 1 6) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h1 : ¬ p true 0 3 := fun t => c353 h _x26 t _x29 _x32 _x36 _x35
  have h2 : ¬ p true 2 3 := fun t => c377 h _x27 _x26 _x35 t _x29 _x32
  have h3 : ¬ p true 2 4 := fun t => c497 h _x27 _x26 _x35 t _x30 _x32
  have h4 : ¬ p true 0 4 := fun t => c473 h _x26 t _x30 _x32 _x36 _x35
  exact c1643 h h1 h2 _x38 _x39 h4 h3 _x40 h0
theorem c8940 (_x34 : ¬ p true 2 4) (_x24 : ¬ p true 0 3) (_x25 : ¬ p true 0 4) (_x14 : p false 2 5) (_x38 : ¬ p true 3 5) (_x39 : ¬ p true 3 6) (_x32 : p true 1 6) (_x23 : p true 0 2) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h2 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h3 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h5 : p true 2 3 := Classical.byContradiction (fun t => c1643 h _x24 t _x38 _x39 _x25 _x34 _x40 h3)
  have h6 : ¬ p false 5 6 := fun t => c704 h h1 h0 h2 t _x14 h4
  have h7 : ¬ p true 5 6 := fun t => c325 h _x26 _x23 h5 _x29 _x32 t
  exact c21 h h6 h7
theorem c8941 (_x24 : ¬ p true 0 3) (_x25 : ¬ p true 0 4) (_x36 : p true 2 6) (_x39 : ¬ p true 3 6) (_x32 : p true 1 6) (_x31 : ¬ p true 1 5) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c8921 h t _x31 _x40 _x26 _x29)
  have h1 : ¬ p true 3 5 := fun t => c339 h _x26 h0 _x36 _x32 _x29 t
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h1)
  have h3 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h3)
  have h5 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h6 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h7 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h8 : ¬ p false 0 1 := fun t => c528 h h7 t h5 h2 h6 h4
  have h9 : p true 0 1 := Classical.byContradiction (fun t => c1 h h8 t)
  have h10 : ¬ p false 1 4 := fun t => c8929 h t _x36 _x39 _x32 _x31 _x40 _x26 _x29
  have h11 : p true 1 4 := Classical.byContradiction (fun t => c9 h h10 t)
  have h12 : ¬ p false 0 6 := fun t => c8938 h t _x36 _x39 _x32 _x31 _x40 _x26 _x29
  have h13 : p true 0 6 := Classical.byContradiction (fun t => c6 h h12 t)
  have h14 : ¬ p true 2 5 := fun t => c8939 h t h13 h11 h1 _x36 _x39 _x32 _x40 _x26 _x29
  have h15 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h14)
  have h16 : ¬ p false 0 2 := fun t => c648 h h7 t h15 h2 h6 h4
  have h17 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h18 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h19 : ¬ p false 2 6 := fun t => c692 h h7 h18 h2 h15 t h4
  have h20 : ¬ p false 1 6 := fun t => c580 h h7 h18 h6 t h5 h17
  have h21 : p true 2 4 := Classical.byContradiction (fun t => c8940 h t _x24 _x25 h15 h1 _x39 _x32 h0 _x40 _x26 _x29)
  have h22 : ¬ p true 5 6 := fun t => c397 h _x26 h9 h11 h21 _x36 t
  have h23 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h22)
  have h24 : ¬ p false 2 3 := fun t => c676 h h7 h18 t h15 h23 h4
  have h25 : ¬ p false 2 4 := fun t => c704 h h7 h18 h6 h23 h15 t
  have h26 : ¬ p false 1 3 := fun t => c556 h h7 h18 t h5 h23 h4
  exact c1180 h h8 h26 h10 h20 h16 h24 h25 h19
theorem c8942 (_x25 : ¬ p true 0 4) (_x36 : p true 2 6) (_x39 : ¬ p true 3 6) (_x32 : p true 1 6) (_x31 : ¬ p true 1 5) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c8921 h t _x31 _x40 _x26 _x29)
  have h1 : ¬ p true 3 5 := fun t => c339 h _x26 h0 _x36 _x32 _x29 t
  have h2 : ¬ p false 1 4 := fun t => c8929 h t _x36 _x39 _x32 _x31 _x40 _x26 _x29
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c9 h h2 t)
  have h4 : ¬ p false 0 6 := fun t => c8938 h t _x36 _x39 _x32 _x31 _x40 _x26 _x29
  have h5 : p true 0 6 := Classical.byContradiction (fun t => c6 h h4 t)
  have h6 : ¬ p true 2 5 := fun t => c8939 h t h5 h3 h1 _x36 _x39 _x32 _x40 _x26 _x29
  have h7 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h1)
  have h8 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h9 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h10 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h11 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h10)
  have h12 : p true 0 3 := Classical.byContradiction (fun t => c8941 h t _x25 _x36 _x39 _x32 _x31 _x40 _x26 _x29)
  have h13 : ¬ p true 3 4 := fun t => c221 h h12 h0 _x36 _x32 h3 t
  have h14 : ¬ p true 2 4 := fun t => c231 h h5 h12 _x29 h3 t _x36
  have h15 : p true 5 6 := Classical.byContradiction (fun t => c1792 h _x25 h14 h13 h10 _x31 h6 h1 t)
  have h16 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h14)
  have h17 : ¬ p true 1 2 := fun t => c349 h _x26 h12 _x29 t _x36 h15
  have h18 : ¬ p false 1 2 := fun t => c762 h h9 t h16 h11 h8 h7
  exact c7 h h18 h17
theorem c8943 (_x3 : p false 0 3) (_x8 : ¬ p false 1 3) (_x13 : p false 2 4) (_x21 : p false 5 6) (_x11 : ¬ p false 1 6) (_x7 : ¬ p false 1 2) (_x14 : p false 2 5) (_x6 : ¬ p false 0 6) (_x9 : ¬ p false 1 4) (_x18 : p false 3 6) (_x19 : p false 4 5) (_x20 : p false 4 6) : False := by
  have h0 : ¬ p false 0 2 := fun t => c652 h _x3 t _x14 _x19 _x20 _x18
  have h1 : ¬ p false 0 4 := fun t => c704 h t _x3 _x18 _x21 _x14 _x13
  have h2 : ¬ p false 0 5 := fun t => c702 h t _x3 _x18 _x20 _x13 _x14
  exact c870 h h0 h1 h2 _x6 _x7 _x8 _x9 _x11
theorem c8944 (_x36 : p true 2 6) (_x39 : ¬ p true 3 6) (_x32 : p true 1 6) (_x31 : ¬ p true 1 5) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c8921 h t _x31 _x40 _x26 _x29)
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h4 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h4)
  have h6 : ¬ p true 3 5 := fun t => c339 h _x26 h1 _x36 _x32 _x29 t
  have h7 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h6)
  have h8 : ¬ p false 1 4 := fun t => c8929 h t _x36 _x39 _x32 _x31 _x40 _x26 _x29
  have h9 : p true 1 4 := Classical.byContradiction (fun t => c9 h h8 t)
  have h10 : ¬ p false 0 6 := fun t => c8938 h t _x36 _x39 _x32 _x31 _x40 _x26 _x29
  have h11 : p true 0 6 := Classical.byContradiction (fun t => c6 h h10 t)
  have h12 : ¬ p true 2 5 := fun t => c8939 h t h11 h9 h6 _x36 _x39 _x32 _x40 _x26 _x29
  have h13 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h12)
  have h14 : p true 0 4 := Classical.byContradiction (fun t => c8942 h t _x36 _x39 _x32 _x31 _x40 _x26 _x29)
  have h15 : ¬ p true 2 3 := fun t => c253 h h11 h14 h9 _x29 t _x36
  have h16 : ¬ p true 3 4 := fun t => c219 h h14 h1 _x36 _x32 _x29 t
  have h17 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h15)
  have h18 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h16)
  have h19 : ¬ p false 1 2 := fun t => c750 h h2 t h17 h0 h5 h3
  have h20 : ¬ p false 1 6 := fun t => c850 h t h2 h13 h17 h18 h5
  have h21 : p true 1 2 := Classical.byContradiction (fun t => c7 h h19 t)
  have h22 : ¬ p true 5 6 := fun t => c469 h _x26 h14 h9 h21 _x36 t
  have h23 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h22)
  have h24 : p true 0 3 := Classical.byContradiction (fun t => c1692 h t h15 h16 _x39 _x31 h12 _x40 h22)
  have h25 : ¬ p true 2 4 := fun t => c231 h h11 h24 _x29 h9 t _x36
  have h26 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h25)
  have h27 : ¬ p false 1 3 := fun t => c822 h h2 t h0 h5 h26 h13
  have h28 : ¬ p false 0 3 := fun t => c8943 h t h27 h26 h23 h20 h19 h13 h10 h8 h0 h3 h5
  have h29 : ¬ p false 0 2 := fun t => c8893 h h22 h12 h18 h8 _x36 h28 h25 h7 h11 t _x31 h3 _x26 _x29
  have h30 : p false 0 4 := Classical.byContradiction (fun t => c880 h h29 h28 t h10 h19 h27 h8 h20)
  have h31 : p false 0 5 := Classical.byContradiction (fun t => c875 h h29 h28 t h10 h19 h27 h8 h20)
  exact c708 h h31 h30 h26 h17 h0 h23
theorem c8945 (_x4 : p false 0 4) (_x3 : ¬ p false 0 3) (_x7 : ¬ p false 1 2) (_x14 : p false 2 5) (_x13 : p false 2 4) (_x15 : p false 2 6) (_x18 : p false 3 6) (_x32 : p true 1 6) (_x23 : p true 0 2) (_x10 : p false 1 5) (_x19 : p false 4 5) (_x20 : p false 4 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 1 3 := fun t => c818 h _x10 t _x18 _x15 _x13 _x19
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c8388 h _x15 t _x14 _x19 _x4 _x10 _x29)
  have h2 : ¬ p false 0 2 := fun t => c648 h _x4 t _x14 h1 _x18 _x20
  have h3 : ¬ p false 0 6 := fun t => c710 h t _x4 _x13 _x14 h1 _x18
  have h4 : ¬ p false 1 4 := fun t => c832 h _x10 t _x13 _x15 _x18 h1
  have h5 : ¬ p false 0 5 := fun t => c712 h t _x4 _x13 _x15 _x18 h1
  have h6 : p true 0 6 := Classical.byContradiction (fun t => c6 h h3 t)
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c9 h h4 t)
  have h8 : ¬ p false 2 3 := fun t => c5085 h h0 h4 h3 h2 h5 _x18 _x3 _x13 _x19 _x7 t
  have h9 : p false 1 6 := Classical.byContradiction (fun t => c875 h h2 _x3 h5 h3 _x7 h0 h4 t)
  have h10 : p true 2 3 := Classical.byContradiction (fun t => c12 h h8 t)
  have h11 : ¬ p false 3 4 := fun t => c856 h h9 _x10 h1 t _x13 _x15
  have h12 : ¬ p true 3 4 := fun t => c207 h h6 _x23 h10 t h7 _x32
  exact c16 h h11 h12
theorem c8946 (_x16 : p false 3 4) (_x2 : ¬ p false 0 2) (_x17 : p false 3 5) (_x9 : ¬ p false 1 4) (_x4 : ¬ p false 0 4) (_x3 : ¬ p false 0 3) (_x7 : ¬ p false 1 2) (_x14 : p false 2 5) (_x8 : ¬ p false 1 3) (_x13 : p false 2 4) (_x15 : p false 2 6) (_x18 : p false 3 6) (_x10 : p false 1 5) (_x20 : p false 4 6) : False := by
  have h0 : ¬ p false 1 6 := fun t => c856 h t _x10 _x17 _x16 _x13 _x15
  have h1 : ¬ p false 0 6 := fun t => c8930 h _x13 _x7 _x16 _x3 _x14 t _x9 _x17 _x18 _x10 _x20
  exact c880 h _x2 _x3 _x4 h1 _x7 _x8 _x9 h0
theorem c8947 (_x2 : ¬ p false 0 2) (_x17 : p false 3 5) (_x9 : ¬ p false 1 4) (_x4 : ¬ p false 0 4) (_x3 : ¬ p false 0 3) (_x7 : ¬ p false 1 2) (_x35 : ¬ p true 2 5) (_x21 : p false 5 6) (_x13 : p false 2 4) (_x36 : ¬ p true 2 6) (_x39 : ¬ p true 3 6) (_x32 : p true 1 6) (_x23 : p true 0 2) (_x31 : ¬ p true 1 5) (_x40 : ¬ p true 4 5) (_x41 : ¬ p true 4 6) (_x26 : p true 0 5) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h6 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h7 : ¬ p false 1 3 := fun t => c818 h h6 t h3 h5 _x13 h4
  have h8 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h9 : ¬ p false 3 4 := fun t => c8946 h t _x2 _x17 _x9 _x4 _x3 _x7 h2 h7 _x13 h5 h3 h6 h8
  have h10 : p true 3 4 := Classical.byContradiction (fun t => c16 h h9 t)
  have h11 : ¬ p true 3 5 := fun t => c75 h _x26 _x23 h1 h0 h10 t
  have h12 : p true 0 6 := Classical.byContradiction (fun t => c1888 h _x31 _x35 h11 _x40 t _x36 _x39 _x41)
  have h13 : ¬ p true 2 3 := fun t => c207 h h12 _x23 t h10 h0 _x32
  have h14 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h13)
  have h15 : ¬ p false 1 6 := fun t => c854 h t h6 _x17 h14 _x13 h8
  have h16 : p false 0 5 := Classical.byContradiction (fun t => c5107 h h15 h8 h3 h5 _x4 _x2 _x3 t h2 h4 _x21 _x7 h14)
  have h17 : p false 0 6 := Classical.byContradiction (fun t => c5094 h h7 h15 _x4 _x2 h3 h8 t _x3 h2 _x7 h14)
  exact c734 h h17 h16 _x17 h14 _x13 h8
theorem c8948 (_x9 : ¬ p false 1 4) (_x3 : ¬ p false 0 3) (_x7 : ¬ p false 1 2) (_x35 : ¬ p true 2 5) (_x21 : p false 5 6) (_x13 : p false 2 4) (_x39 : ¬ p true 3 6) (_x32 : p true 1 6) (_x31 : ¬ p true 1 5) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h0)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h4 : p true 0 2 := Classical.byContradiction (fun t => c8921 h t _x31 _x40 _x26 _x29)
  have h5 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h6 : ¬ p true 2 6 := fun t => c8944 h t _x39 _x32 _x31 _x40 _x26 _x29
  have h7 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h6)
  have h8 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h9 : ¬ p false 0 4 := fun t => c8945 h t _x3 _x7 h8 _x13 h7 h5 _x32 h4 h3 h2 h1 _x29
  have h10 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h11 : ¬ p false 1 3 := fun t => c818 h h3 t h5 h7 _x13 h2
  have h12 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h13 : p false 3 5 := Classical.byContradiction (fun t => c7932 h h10 _x29 _x9 t)
  have h14 : p false 0 2 := Classical.byContradiction (fun t => c8947 h t h13 _x9 h9 _x3 _x7 _x35 _x21 _x13 h6 _x39 _x32 h4 _x31 _x40 h0 _x26)
  have h15 : ¬ p false 0 5 := fun t => c642 h t h14 _x13 h1 h5 h13
  have h16 : ¬ p false 0 6 := fun t => c638 h t h14 _x13 h2 h13 h5
  have h17 : p true 0 6 := Classical.byContradiction (fun t => c6 h h16 t)
  have h18 : p false 1 6 := Classical.byContradiction (fun t => c865 h _x3 h9 h15 h16 _x7 h11 _x9 t)
  have h19 : ¬ p false 3 4 := fun t => c856 h h18 h3 h13 t _x13 h7
  have h20 : ¬ p false 2 3 := fun t => c858 h h18 h3 h2 _x13 t h5
  have h21 : p true 3 4 := Classical.byContradiction (fun t => c16 h h19 t)
  have h22 : p true 2 3 := Classical.byContradiction (fun t => c12 h h20 t)
  exact c207 h h17 h4 h22 h21 h12 _x32
theorem c8949 (_x3 : ¬ p false 0 3) (_x7 : ¬ p false 1 2) (_x35 : ¬ p true 2 5) (_x21 : p false 5 6) (_x13 : p false 2 4) (_x39 : ¬ p true 3 6) (_x32 : p true 1 6) (_x31 : ¬ p true 1 5) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h1 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h3 : ¬ p true 2 6 := fun t => c8944 h t _x39 _x32 _x31 _x40 _x26 _x29
  have h4 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h3)
  have h5 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h6 : ¬ p false 1 3 := fun t => c818 h h5 t h1 h4 _x13 h2
  have h7 : p true 0 2 := Classical.byContradiction (fun t => c8921 h t _x31 _x40 _x26 _x29)
  have h8 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h9 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h8)
  have h10 : ¬ p false 0 4 := fun t => c8945 h t _x3 _x7 h0 _x13 h4 h1 _x32 h7 h5 h2 h9 _x29
  have h11 : p false 1 4 := Classical.byContradiction (fun t => c8948 h t _x3 _x7 _x35 _x21 _x13 _x39 _x32 _x31 _x40 _x26 _x29)
  have h12 : ¬ p false 3 5 := fun t => c832 h h5 h11 _x13 h4 h1 t
  have h13 : ¬ p false 3 4 := fun t => c840 h h5 h11 t h1 h4 h0
  have h14 : ¬ p false 2 3 := fun t => c828 h h5 h11 _x13 t h1 _x21
  have h15 : p false 0 6 := Classical.byContradiction (fun t => c6727 h h12 t _x29)
  have h16 : p false 0 1 := Classical.byContradiction (fun t => c8444 h h11 h6 h13 h10 t h14 h15 h12 h4 _x21 _x13 h5)
  exact c394 h h15 h16 h11 _x13 h0 _x21
theorem c8950 (_x9 : p false 1 4) (_x5 : ¬ p false 0 5) (_x4 : ¬ p false 0 4) (_x2 : ¬ p false 0 2) (_x1 : ¬ p false 0 1) (_x14 : p false 2 5) (_x21 : p false 5 6) (_x8 : ¬ p false 1 3) (_x13 : p false 2 4) (_x15 : p false 2 6) (_x18 : p false 3 6) (_x10 : p false 1 5) : False := by
  have h0 : ¬ p false 3 5 := fun t => c832 h _x10 _x9 _x13 _x15 _x18 t
  have h1 : ¬ p false 3 4 := fun t => c840 h _x10 _x9 t _x18 _x15 _x14
  have h2 : ¬ p false 2 3 := fun t => c828 h _x10 _x9 _x13 t _x18 _x21
  exact c986 h _x1 _x2 _x4 _x5 _x8 h2 h1 h0
theorem c8951 (_x7 : ¬ p false 1 2) (_x35 : ¬ p true 2 5) (_x21 : p false 5 6) (_x13 : p false 2 4) (_x39 : ¬ p true 3 6) (_x32 : p true 1 6) (_x31 : ¬ p true 1 5) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h1 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h3 : ¬ p true 2 6 := fun t => c8944 h t _x39 _x32 _x31 _x40 _x26 _x29
  have h4 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h3)
  have h5 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h6 : ¬ p false 1 3 := fun t => c818 h h5 t h1 h4 _x13 h2
  have h7 : p true 0 2 := Classical.byContradiction (fun t => c8921 h t _x31 _x40 _x26 _x29)
  have h8 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h9 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h8)
  have h10 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h11 : p false 0 3 := Classical.byContradiction (fun t => c8949 h t _x7 _x35 _x21 _x13 _x39 _x32 _x31 _x40 _x26 _x29)
  have h12 : ¬ p false 0 1 := fun t => c532 h h11 t h5 h2 h9 h1
  have h13 : ¬ p false 0 2 := fun t => c652 h h11 t h0 h2 h9 h1
  have h14 : ¬ p false 0 4 := fun t => c704 h t h11 h1 _x21 h0 _x13
  have h15 : ¬ p false 0 5 := fun t => c702 h t h11 h1 h9 _x13 h0
  have h16 : ¬ p false 1 4 := fun t => c8950 h t h15 h14 h13 h12 h0 _x21 h6 _x13 h4 h1 h5
  have h17 : p true 1 4 := Classical.byContradiction (fun t => c9 h h16 t)
  have h18 : p false 3 5 := Classical.byContradiction (fun t => c7932 h h10 _x29 h16 t)
  have h19 : ¬ p false 0 6 := fun t => c690 h t h11 h18 h0 _x13 h9
  have h20 : p true 0 6 := Classical.byContradiction (fun t => c6 h h19 t)
  have h21 : p false 1 6 := Classical.byContradiction (fun t => c870 h h13 h14 h15 h19 _x7 h6 h16 t)
  have h22 : ¬ p false 3 4 := fun t => c856 h h21 h5 h18 t _x13 h4
  have h23 : ¬ p false 2 3 := fun t => c858 h h21 h5 h2 _x13 t h1
  have h24 : p true 3 4 := Classical.byContradiction (fun t => c16 h h22 t)
  have h25 : p true 2 3 := Classical.byContradiction (fun t => c12 h h23 t)
  exact c207 h h20 h7 h25 h24 h17 _x32
theorem c8952 (_x35 : ¬ p true 2 5) (_x21 : p false 5 6) (_x13 : p false 2 4) (_x39 : ¬ p true 3 6) (_x32 : p true 1 6) (_x31 : ¬ p true 1 5) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h2 : ¬ p true 2 6 := fun t => c8944 h t _x39 _x32 _x31 _x40 _x26 _x29
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h2)
  have h4 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h5 : ¬ p false 1 3 := fun t => c818 h h4 t h0 h3 _x13 h1
  have h6 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h6)
  have h8 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h9 : p false 1 2 := Classical.byContradiction (fun t => c8951 h t _x35 _x21 _x13 _x39 _x32 _x31 _x40 _x26 _x29)
  have h10 : ¬ p false 3 4 := fun t => c778 h h4 h9 h3 h0 t h1
  have h11 : ¬ p false 3 5 := fun t => c762 h h4 h9 _x13 h7 h0 t
  have h12 : ¬ p false 2 3 := fun t => c750 h h4 h9 t h0 h7 h1
  have h13 : p false 0 6 := Classical.byContradiction (fun t => c6727 h h11 t _x29)
  have h14 : ¬ p false 0 4 := fun t => c8388 h h3 h11 h8 h1 t h4 _x29
  have h15 : ¬ p false 0 1 := fun t => c406 h h13 t h4 h8 _x13 h7
  have h16 : ¬ p false 0 2 := fun t => c434 h h13 t h9 h4 h1 h7
  have h17 : ¬ p false 0 5 := fun t => c490 h h13 t h4 h9 _x13 h7
  exact c986 h h15 h16 h14 h17 h5 h12 h10 h11
theorem c8953 (_x16 : ¬ p false 3 4) (_x4 : ¬ p false 0 4) (_x35 : p true 2 5) (_x21 : p false 5 6) (_x13 : p false 2 4) (_x15 : p false 2 6) (_x18 : p false 3 6) (_x23 : p true 0 2) (_x10 : p false 1 5) (_x19 : p false 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h1 : ¬ p false 1 3 := fun t => c818 h _x10 t _x18 _x15 _x13 _x19
  have h2 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h2)
  have h4 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h5 : ¬ p true 1 2 := fun t => c139 h _x26 h0 h4 _x29 t _x35
  have h6 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h5)
  have h7 : ¬ p false 3 5 := fun t => c762 h _x10 h6 _x13 h3 _x18 t
  have h8 : ¬ p false 2 3 := fun t => c750 h _x10 h6 t _x18 h3 _x19
  have h9 : p true 3 5 := Classical.byContradiction (fun t => c17 h h7 t)
  have h10 : p false 0 6 := Classical.byContradiction (fun t => c6727 h h7 t _x29)
  have h11 : ¬ p true 1 4 := fun t => c103 h h0 _x23 _x35 h9 _x29 t
  have h12 : ¬ p false 0 1 := fun t => c410 h h10 t _x10 _x19 _x13 _x15
  have h13 : ¬ p false 1 4 := fun t => c8444 h t h1 _x16 _x4 h12 h8 h10 h7 _x15 _x21 _x13 _x10
  exact c9 h h13 h11
theorem c8954 (_x38 : p true 3 5) (_x37 : ¬ p true 3 4) (_x25 : p true 0 4) (_x35 : p true 2 5) (_x42 : ¬ p true 5 6) (_x34 : ¬ p true 2 4) (_x36 : ¬ p true 2 6) (_x39 : ¬ p true 3 6) (_x32 : p true 1 6) (_x23 : p true 0 2) (_x40 : ¬ p true 4 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 1 4 := fun t => c103 h _x25 _x23 _x35 _x38 _x29 t
  have h1 : ¬ p true 0 6 := fun t => c335 h t _x23 _x35 _x38 _x29 _x32
  exact c1838 h h0 _x34 _x37 _x40 h1 _x36 _x39 _x42
theorem c8955 (_x6 : p false 0 6) (_x11 : ¬ p false 1 6) (_x9 : ¬ p false 1 4) (_x17 : p false 3 5) (_x7 : ¬ p false 1 2) (_x16 : p false 3 4) (_x4 : ¬ p false 0 4) (_x8 : ¬ p false 1 3) (_x13 : p false 2 4) (_x15 : p false 2 6) (_x18 : p false 3 6) (_x19 : p false 4 5) : False := by
  have h0 : ¬ p false 0 3 := fun t => c694 h _x6 t _x17 _x19 _x13 _x15
  have h1 : ¬ p false 0 2 := fun t => c638 h _x6 t _x13 _x19 _x17 _x18
  have h2 : ¬ p false 0 5 := fun t => c736 h _x6 t _x17 _x16 _x13 _x15
  exact c885 h h1 h0 _x4 h2 _x7 _x8 _x9 _x11
theorem c8956 (_x4 : ¬ p false 0 4) (_x42 : ¬ p true 5 6) (_x34 : ¬ p true 2 4) (_x39 : ¬ p true 3 6) (_x32 : p true 1 6) (_x31 : ¬ p true 1 5) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c8952 h t h1 h0 _x39 _x32 _x31 _x40 _x26 _x29)
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h5 : ¬ p true 2 6 := fun t => c8944 h t _x39 _x32 _x31 _x40 _x26 _x29
  have h6 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h5)
  have h7 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h8 : ¬ p false 1 3 := fun t => c818 h h7 t h3 h6 h0 h4
  have h9 : p true 0 2 := Classical.byContradiction (fun t => c8921 h t _x31 _x40 _x26 _x29)
  have h10 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h11 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h10)
  have h12 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h13 : p false 3 4 := Classical.byContradiction (fun t => c8953 h t _x4 h2 h1 h0 h6 h3 h9 h7 h4 _x26 _x29)
  have h14 : ¬ p false 1 2 := fun t => c778 h h7 t h6 h3 h13 h4
  have h15 : p true 1 2 := Classical.byContradiction (fun t => c7 h h14 t)
  have h16 : ¬ p true 3 4 := fun t => c139 h _x26 h12 t _x29 h15 h2
  have h17 : ¬ p true 3 5 := fun t => c8954 h t h16 h12 h2 _x42 _x34 h5 _x39 _x32 h9 _x40 _x29
  have h18 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h17)
  have h19 : ¬ p false 1 4 := fun t => c832 h h7 t h0 h6 h3 h18
  have h20 : ¬ p false 1 6 := fun t => c856 h t h7 h18 h13 h0 h6
  have h21 : p true 1 4 := Classical.byContradiction (fun t => c9 h h19 t)
  have h22 : ¬ p true 2 3 := fun t => c133 h _x26 h12 h21 _x29 t h2
  have h23 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h22)
  have h24 : ¬ p false 0 6 := fun t => c8955 h t h20 h19 h18 h14 h13 _x4 h8 h0 h6 h3 h4
  have h25 : p false 0 2 := Classical.byContradiction (fun t => c8766 h h6 h20 h4 h0 h13 h24 t h9 h14 h1 h23 h7)
  have h26 : ¬ p false 0 3 := fun t => c664 h t h25 h6 h11 h4 h18
  have h27 : ¬ p false 0 5 := fun t => c642 h t h25 h0 h11 h3 h18
  exact c5129 h h26 h20 h4 _x4 h19 h8 h13 h27 h1 h14 h23
theorem c8957 (_x17 : p false 3 5) (_x4 : p false 0 4) (_x35 : p true 2 5) (_x42 : ¬ p true 5 6) (_x34 : ¬ p true 2 4) (_x36 : ¬ p true 2 6) (_x39 : ¬ p true 3 6) (_x32 : p true 1 6) (_x10 : p false 1 5) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h1 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h5 : ¬ p false 1 3 := fun t => c818 h _x10 t h1 h3 h4 h2
  have h6 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h6)
  have h8 : ¬ p false 1 4 := fun t => c832 h _x10 t h4 h3 h1 _x17
  have h9 : ¬ p false 1 2 := fun t => c762 h _x10 t h4 h7 h1 _x17
  have h10 : ¬ p false 0 5 := fun t => c712 h t _x4 h4 h3 h1 _x17
  have h11 : ¬ p false 0 2 := fun t => c660 h _x4 t h3 h1 _x17 h2
  have h12 : ¬ p false 0 3 := fun t => c696 h _x4 t _x17 h0 h3 h4
  have h13 : p true 1 4 := Classical.byContradiction (fun t => c9 h h8 t)
  have h14 : p true 1 2 := Classical.byContradiction (fun t => c7 h h9 t)
  have h15 : p true 0 3 := Classical.byContradiction (fun t => c3 h h12 t)
  have h16 : ¬ p true 3 4 := fun t => c123 h _x26 h15 t h13 h14 _x35
  have h17 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h16)
  have h18 : ¬ p false 1 6 := fun t => c856 h t _x10 _x17 h17 h4 h3
  have h19 : p false 0 6 := Classical.byContradiction (fun t => c875 h h11 h12 h10 t h9 h5 h8 h18)
  have h20 : ¬ p false 2 3 := fun t => c706 h h19 _x4 h4 t _x17 h0
  have h21 : p true 2 3 := Classical.byContradiction (fun t => c12 h h20 t)
  have h22 : ¬ p true 0 6 := fun t => c377 h t _x26 _x35 h21 _x29 _x32
  have h23 : ¬ p true 0 4 := fun t => c133 h _x26 t h13 _x29 h21 _x35
  exact c1843 h h23 _x34 h16 _x40 h22 _x36 _x39 _x42
theorem c8958 (_x37 : ¬ p true 3 4) (_x38 : p true 3 5) (_x35 : p true 2 5) (_x42 : ¬ p true 5 6) (_x34 : ¬ p true 2 4) (_x36 : ¬ p true 2 6) (_x39 : ¬ p true 3 6) (_x32 : p true 1 6) (_x23 : p true 0 2) (_x40 : ¬ p true 4 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 6 := fun t => c335 h t _x23 _x35 _x38 _x29 _x32
  have h1 : ¬ p true 0 4 := fun t => c8954 h _x38 _x37 t _x35 _x42 _x34 _x36 _x39 _x32 _x23 _x40 _x29
  exact c1843 h h1 _x34 _x37 _x40 h0 _x36 _x39 _x42
theorem c8959 (_x42 : ¬ p true 5 6) (_x34 : ¬ p true 2 4) (_x39 : ¬ p true 3 6) (_x32 : p true 1 6) (_x31 : ¬ p true 1 5) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : ¬ p true 2 6 := fun t => c8944 h t _x39 _x32 _x31 _x40 _x26 _x29
  have h2 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c8921 h t _x31 _x40 _x26 _x29)
  have h4 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h5 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h6 : p true 2 5 := Classical.byContradiction (fun t => c8952 h t h5 h0 _x39 _x32 _x31 _x40 _x26 _x29)
  have h7 : p false 0 4 := Classical.byContradiction (fun t => c8956 h t _x42 _x34 _x39 _x32 _x31 _x40 _x26 _x29)
  have h8 : ¬ p false 3 5 := fun t => c8957 h t h7 h6 _x42 _x34 h1 _x39 _x32 h4 _x40 _x26 _x29
  have h9 : p true 3 5 := Classical.byContradiction (fun t => c17 h h8 t)
  have h10 : p false 0 6 := Classical.byContradiction (fun t => c6727 h h8 t _x29)
  have h11 : ¬ p true 0 6 := fun t => c335 h t h3 h6 h9 _x29 _x32
  have h12 : ¬ p false 1 2 := fun t => c474 h h10 h7 h0 t h4 h5
  have h13 : p true 1 2 := Classical.byContradiction (fun t => c7 h h12 t)
  have h14 : p false 1 4 := Classical.byContradiction (fun t => c7932 h h13 _x29 t h8)
  have h15 : ¬ p false 0 3 := fun t => c584 h h7 t h2 h5 h4 h14
  have h16 : p true 0 3 := Classical.byContradiction (fun t => c3 h h15 t)
  have h17 : p true 3 4 := Classical.byContradiction (fun t => c8958 h t h9 h6 _x42 _x34 h1 _x39 _x32 h3 _x40 _x29)
  have h18 : ¬ p true 0 4 := fun t => c139 h _x26 t h17 _x29 h13 h6
  have h19 : ¬ p true 1 4 := fun t => c123 h _x26 h16 h17 t h13 h6
  exact c1853 h h18 h19 _x34 _x40 h11 h1 _x39 _x42
theorem c8960 (_x35 : p true 2 5) (_x30 : p true 1 4) (_x33 : ¬ p true 2 3) (_x42 : p true 5 6) (_x34 : ¬ p true 2 4) (_x39 : ¬ p true 3 6) (_x32 : p true 1 6) (_x23 : p true 0 2) (_x40 : ¬ p true 4 5) (_x41 : ¬ p true 4 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h1 : ¬ p true 3 5 := fun t => c5792 h h0 _x29 t _x23
  have h2 : ¬ p true 0 3 := fun t => c337 h t _x23 _x35 _x42 _x32 _x29
  have h3 : ¬ p true 0 4 := fun t => c457 h t _x23 _x35 _x42 _x32 _x30
  exact c1643 h h2 _x33 h1 _x39 h3 _x34 _x40 _x41
theorem c8961 (_x4 : p false 0 4) (_x14 : p false 2 5) (_x17 : p false 3 5) (_x7 : ¬ p false 1 2) (_x13 : p false 2 4) (_x15 : p false 2 6) (_x18 : p false 3 6) (_x32 : p true 1 6) (_x23 : p true 0 2) (_x10 : p false 1 5) (_x19 : p false 4 5) (_x20 : p false 4 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 0 3 := fun t => c692 h _x4 t _x17 _x14 _x15 _x20
  exact c8945 h _x4 h0 _x7 _x14 _x13 _x15 _x18 _x32 _x23 _x10 _x19 _x20 _x29
theorem c8962 (_x3 : ¬ p false 0 3) (_x6 : ¬ p false 0 6) (_x16 : p false 3 4) (_x4 : ¬ p false 0 4) (_x14 : p false 2 5) (_x17 : p false 3 5) (_x11 : ¬ p false 1 6) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) (_x8 : ¬ p false 1 3) (_x13 : p false 2 4) (_x15 : p false 2 6) (_x18 : p false 3 6) (_x10 : p false 1 5) (_x20 : p false 4 6) : False := by
  have h0 : ¬ p false 1 4 := fun t => c832 h _x10 t _x13 _x15 _x18 _x17
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c8946 h _x16 t _x17 h0 _x4 _x3 _x7 _x14 _x8 _x13 _x15 _x18 _x10 _x20)
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5102 h _x8 _x11 _x4 _x20 _x18 _x6 _x3 t _x14 _x7 _x12)
  exact c642 h h2 h1 _x13 _x20 _x18 _x17
theorem c8963 (_x34 : ¬ p true 2 4) (_x39 : ¬ p true 3 6) (_x32 : p true 1 6) (_x31 : ¬ p true 1 5) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 2 6 := fun t => c8944 h t _x39 _x32 _x31 _x40 _x26 _x29
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h0)
  have h2 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c8921 h t _x31 _x40 _x26 _x29)
  have h4 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h6 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h6)
  have h8 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h9 : ¬ p false 1 3 := fun t => c818 h h4 t h2 h1 h8 h5
  have h10 : p true 5 6 := Classical.byContradiction (fun t => c8959 h t _x34 _x39 _x32 _x31 _x40 _x26 _x29)
  have h11 : ¬ p true 2 3 := fun t => c325 h _x26 h3 t _x29 _x32 h10
  have h12 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h11)
  have h13 : ¬ p false 1 2 := fun t => c750 h h4 t h12 h2 h7 h5
  have h14 : ¬ p true 3 5 := fun t => c5792 h h12 _x29 t h3
  have h15 : ¬ p false 1 6 := fun t => c858 h t h4 h5 h8 h12 h2
  have h16 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h14)
  have h17 : ¬ p false 1 4 := fun t => c832 h h4 t h8 h1 h2 h16
  have h18 : p true 1 4 := Classical.byContradiction (fun t => c9 h h17 t)
  have h19 : ¬ p true 2 5 := fun t => c8960 h t h18 h11 h10 _x34 _x39 _x32 h3 _x40 h6 _x29
  have h20 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h19)
  have h21 : ¬ p false 0 4 := fun t => c8961 h t h20 h16 h13 h8 h1 h2 _x32 h3 h4 h5 h7 _x29
  have h22 : p true 0 4 := Classical.byContradiction (fun t => c4 h h21 t)
  have h23 : ¬ p true 3 4 := fun t => c597 h _x26 h22 t _x29 _x32 h10
  have h24 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h23)
  have h25 : ¬ p false 0 6 := fun t => c8955 h t h15 h17 h16 h13 h24 h21 h9 h8 h1 h2 h5
  have h26 : p false 0 3 := Classical.byContradiction (fun t => c8962 h t h25 h24 h21 h20 h16 h15 h13 h12 h9 h8 h1 h2 h4 h7)
  have h27 : ¬ p false 0 2 := fun t => c652 h h26 t h20 h5 h7 h2
  have h28 : ¬ p false 0 5 := fun t => c702 h t h26 h2 h7 h8 h20
  exact c870 h h27 h21 h28 h25 h13 h9 h17 h15
theorem c8964 (_x3 : p false 0 3) (_x11 : ¬ p false 1 6) (_x4 : ¬ p false 0 4) (_x9 : ¬ p false 1 4) (_x8 : ¬ p false 1 3) (_x7 : ¬ p false 1 2) (_x16 : p false 3 4) (_x14 : p false 2 5) (_x15 : p false 2 6) (_x18 : p false 3 6) (_x19 : p false 4 5) (_x20 : p false 4 6) : False := by
  have h0 : ¬ p false 0 2 := fun t => c652 h _x3 t _x14 _x19 _x20 _x18
  have h1 : ¬ p false 0 6 := fun t => c686 h t _x3 _x16 _x19 _x14 _x15
  have h2 : ¬ p false 0 5 := fun t => c688 h t _x3 _x16 _x20 _x15 _x14
  exact c870 h h0 _x4 h2 h1 _x7 _x8 _x9 _x11
theorem c8965 (_x4 : ¬ p false 0 4) (_x21 : p false 5 6) (_x16 : p false 3 4) (_x27 : p true 0 6) (_x14 : p false 2 5) (_x34 : p true 2 4) (_x15 : p false 2 6) (_x18 : p false 3 6) (_x32 : p true 1 6) (_x10 : p false 1 5) (_x19 : p false 4 5) (_x20 : p false 4 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 1 4 := fun t => c840 h _x10 t _x16 _x18 _x15 _x14
  have h1 : ¬ p false 1 3 := fun t => c808 h _x10 t _x16 _x20 _x15 _x14
  have h2 : ¬ p false 1 2 := fun t => c778 h _x10 t _x15 _x18 _x16 _x19
  have h3 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h4 : ¬ p true 2 3 := fun t => c257 h _x27 h3 _x34 t _x29 _x32
  have h5 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h4)
  have h6 : ¬ p false 1 6 := fun t => c850 h t _x10 _x14 h5 _x16 _x20
  have h7 : ¬ p false 0 3 := fun t => c8964 h t h6 _x4 h0 h1 h2 _x16 _x14 _x15 _x18 _x19 _x20
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c5129 h h7 h6 _x19 _x4 h0 h1 _x16 t _x21 h2 h5)
  have h9 : ¬ p false 0 2 := fun t => c630 h h8 t h5 _x18 _x20 _x19
  have h10 : ¬ p false 0 6 := fun t => c740 h t h8 _x19 _x16 h5 _x15
  exact c880 h h9 h7 _x4 h10 h2 h1 h0 h6
theorem c8966 (_x38 : ¬ p true 3 5) (_x35 : ¬ p true 2 5) (_x39 : ¬ p true 3 6) (_x32 : p true 1 6) (_x31 : ¬ p true 1 5) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c8963 h t _x39 _x32 _x31 _x40 _x26 _x29)
  have h2 : ¬ p true 2 6 := fun t => c8944 h t _x39 _x32 _x31 _x40 _x26 _x29
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h2)
  have h4 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h5 : p true 0 2 := Classical.byContradiction (fun t => c8921 h t _x31 _x40 _x26 _x29)
  have h6 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h7 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h8 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h9 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h8)
  have h10 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h11 : p true 0 6 := Classical.byContradiction (fun t => c1888 h _x31 _x35 _x38 _x40 t h2 _x39 h8)
  have h12 : ¬ p true 3 4 := fun t => c215 h h11 h5 h1 t _x29 _x32
  have h13 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h12)
  have h14 : ¬ p false 1 2 := fun t => c778 h h6 t h3 h4 h13 h7
  have h15 : ¬ p false 1 3 := fun t => c808 h h6 t h13 h9 h3 h0
  have h16 : ¬ p false 1 4 := fun t => c840 h h6 t h13 h4 h3 h0
  have h17 : p true 1 4 := Classical.byContradiction (fun t => c9 h h16 t)
  have h18 : ¬ p true 5 6 := fun t => c445 h _x26 h5 h1 h17 _x32 t
  have h19 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h18)
  have h20 : p false 0 4 := Classical.byContradiction (fun t => c8965 h t h19 h13 h11 h0 h1 h3 h4 _x32 h6 h7 h9 _x29)
  have h21 : ¬ p false 0 2 := fun t => c660 h h20 t h3 h4 h10 h7
  have h22 : ¬ p false 0 3 := fun t => c692 h h20 t h10 h0 h3 h9
  have h23 : ¬ p false 0 6 := fun t => c718 h t h20 h13 h10 h0 h3
  have h24 : ¬ p false 0 5 := fun t => c720 h t h20 h13 h4 h3 h0
  have h25 : p true 0 3 := Classical.byContradiction (fun t => c3 h h22 t)
  have h26 : p false 1 6 := Classical.byContradiction (fun t => c875 h h21 h22 h24 h23 h14 h15 h16 t)
  have h27 : ¬ p true 2 3 := fun t => c239 h h11 h25 t h1 h17 _x32
  have h28 : ¬ p false 2 3 := fun t => c850 h h26 h6 h0 t h13 h9
  exact c12 h h28 h27
theorem c8967 (_x35 : ¬ p true 2 5) (_x39 : ¬ p true 3 6) (_x32 : p true 1 6) (_x31 : ¬ p true 1 5) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 4 := Classical.byContradiction (fun t => c8963 h t _x39 _x32 _x31 _x40 _x26 _x29)
  have h1 : ¬ p true 2 6 := fun t => c8944 h t _x39 _x32 _x31 _x40 _x26 _x29
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h1)
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h4 : p true 0 2 := Classical.byContradiction (fun t => c8921 h t _x31 _x40 _x26 _x29)
  have h5 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h7 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h8 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h7)
  have h9 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h10 : p true 3 5 := Classical.byContradiction (fun t => c8966 h t _x35 _x39 _x32 _x31 _x40 _x26 _x29)
  have h11 : ¬ p false 2 3 := fun t => c5792 h t _x29 h10 h4
  have h12 : ¬ p true 1 4 := fun t => c91 h _x26 h4 h0 t _x29 h10
  have h13 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h12)
  have h14 : ¬ p false 3 4 := fun t => c840 h h5 h13 t h3 h2 h9
  have h15 : ¬ p false 1 3 := fun t => c820 h h13 t h3 h2 h9 h6
  have h16 : p true 3 4 := Classical.byContradiction (fun t => c16 h h14 t)
  have h17 : ¬ p true 0 6 := fun t => c215 h t h4 h0 h16 _x29 _x32
  have h18 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h17)
  have h19 : ¬ p false 0 4 := fun t => c470 h h18 t h13 h5 h9 h2
  have h20 : ¬ p false 0 1 := fun t => c398 h h18 t h13 h6 h9 h2
  have h21 : ¬ p false 0 2 := fun t => c8872 h h0 h12 h18 t h5 _x40 _x26 _x29
  have h22 : p true 0 4 := Classical.byContradiction (fun t => c4 h h19 t)
  have h23 : ¬ p true 1 2 := fun t => c135 h _x26 h22 h0 t _x29 h10
  have h24 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h23)
  have h25 : ¬ p false 3 5 := fun t => c768 h h13 h24 h9 t h3 h8
  have h26 : ¬ p false 0 5 := fun t => c494 h h18 t h9 h24 h13 h8
  exact c986 h h20 h21 h19 h26 h15 h11 h14 h25
theorem c8968 (_x7 : p false 1 2) (_x25 : p true 0 4) (_x35 : p true 2 5) (_x34 : p true 2 4) (_x36 : ¬ p true 2 6) (_x39 : ¬ p true 3 6) (_x32 : p true 1 6) (_x23 : p true 0 2) (_x31 : ¬ p true 1 5) (_x19 : p false 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h1 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h3 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h3)
  have h5 : ¬ p false 3 4 := fun t => c778 h h2 _x7 h0 h1 t _x19
  have h6 : ¬ p false 2 3 := fun t => c750 h h2 _x7 t h1 h4 _x19
  have h7 : p true 3 4 := Classical.byContradiction (fun t => c16 h h5 t)
  have h8 : p true 2 3 := Classical.byContradiction (fun t => c12 h h6 t)
  have h9 : ¬ p true 0 6 := fun t => c215 h t _x23 _x34 h7 _x29 _x32
  have h10 : ¬ p true 0 1 := fun t => c39 h _x26 t _x29 h7 _x34 _x35
  have h11 : ¬ p true 1 2 := fun t => c139 h _x26 _x25 h7 _x29 t _x35
  have h12 : ¬ p true 1 4 := fun t => c133 h _x26 _x25 t _x29 h8 _x35
  exact c1401 h h10 h11 h12 _x31 h9 _x36 _x39 h3
theorem c8969 (_x33 : p true 2 3) (_x21 : p false 5 6) (_x17 : p false 3 5) (_x7 : ¬ p false 1 2) (_x4 : ¬ p false 0 4) (_x35 : p true 2 5) (_x15 : p false 2 6) (_x18 : p false 3 6) (_x32 : p true 1 6) (_x10 : p false 1 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : ¬ p true 3 4 := fun t => c139 h _x26 h0 t _x29 h1 _x35
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h2)
  have h4 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h4)
  have h6 : ¬ p true 0 6 := fun t => c377 h t _x26 _x35 _x33 _x29 _x32
  have h7 : ¬ p true 1 4 := fun t => c133 h _x26 h0 t _x29 _x33 _x35
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h6)
  have h9 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h7)
  have h10 : ¬ p false 0 1 := fun t => c526 h h8 t _x10 _x17 h3 h5
  have h11 : ¬ p false 0 3 := fun t => c570 h h8 t _x17 _x10 h9 h5
  have h12 : ¬ p false 2 5 := fun t => c840 h _x10 h9 h3 _x18 _x15 t
  have h13 : ¬ p false 0 5 := fun t => c612 h h8 t _x10 h9 h3 _x18
  have h14 : ¬ p false 2 4 := fun t => c832 h _x10 h9 t _x15 _x18 _x17
  exact c6900 h _x7 h11 h13 h9 _x10 h14 _x21 h12 _x4 h10 h3
theorem c8970 (_x4 : ¬ p false 0 4) (_x35 : p true 2 5) (_x34 : p true 2 4) (_x36 : ¬ p true 2 6) (_x39 : ¬ p true 3 6) (_x32 : p true 1 6) (_x23 : p true 0 2) (_x31 : ¬ p true 1 5) (_x19 : p false 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h1 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h3 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h3)
  have h5 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h6 : ¬ p false 1 2 := fun t => c8968 h t h5 _x35 _x34 _x36 _x39 _x32 _x23 _x31 _x19 _x26 _x29
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c7 h h6 t)
  have h8 : ¬ p true 3 5 := fun t => c135 h _x26 h5 _x34 h7 _x29 t
  have h9 : ¬ p true 3 4 := fun t => c139 h _x26 h5 t _x29 h7 _x35
  have h10 : ¬ p true 5 6 := fun t => c477 h _x26 h5 _x34 h7 _x32 t
  have h11 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h8)
  have h12 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h10)
  have h13 : ¬ p true 2 3 := fun t => c8969 h t h12 h11 h6 _x4 _x35 h0 h1 _x32 h2 _x26 _x29
  have h14 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h13)
  have h15 : ¬ p false 1 4 := fun t => c846 h h2 t h4 h0 h14 h11
  have h16 : p true 1 4 := Classical.byContradiction (fun t => c9 h h15 t)
  have h17 : ¬ p true 0 3 := fun t => c111 h _x26 t _x29 h16 _x34 _x35
  have h18 : ¬ p true 0 6 := fun t => c497 h t _x26 _x35 _x34 h16 _x32
  exact c1743 h h17 h13 h9 h8 h18 _x36 h3 h10
theorem c8971 (_x12 : p false 2 3) (_x4 : p false 0 4) (_x35 : p true 2 5) (_x34 : p true 2 4) (_x15 : p false 2 6) (_x32 : p true 1 6) (_x23 : p true 0 2) (_x10 : p false 1 5) (_x19 : p false 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h0)
  have h2 : ¬ p true 3 5 := fun t => c5792 h _x12 _x29 t _x23
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h2)
  have h4 : ¬ p false 1 4 := fun t => c846 h _x10 t h1 _x15 _x12 h3
  have h5 : ¬ p false 0 6 := fun t => c724 h t _x4 _x19 h3 _x12 _x15
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c9 h h4 t)
  have h7 : p true 0 6 := Classical.byContradiction (fun t => c6 h h5 t)
  exact c497 h h7 _x26 _x35 _x34 h6 _x32
theorem c8972 (_x30 : p true 1 4) (_x21 : p false 5 6) (_x6 : p false 0 6) (_x12 : ¬ p false 2 3) (_x4 : p false 0 4) (_x35 : p true 2 5) (_x34 : p true 2 4) (_x15 : p false 2 6) (_x18 : p false 3 6) (_x23 : p true 0 2) (_x10 : p false 1 5) (_x19 : p false 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 1 3 := fun t => c602 h _x6 _x4 _x19 _x10 t _x18
  have h1 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h1)
  have h3 : ¬ p true 3 5 := fun t => c91 h _x26 _x23 _x34 _x30 _x29 t
  have h4 : ¬ p true 0 3 := fun t => c111 h _x26 t _x29 _x30 _x34 _x35
  have h5 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h3)
  have h6 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h4)
  have h7 : ¬ p false 0 1 := fun t => c528 h _x4 t _x10 h5 _x18 h2
  have h8 : ¬ p false 0 2 := fun t => c660 h _x4 t _x15 _x18 h5 _x19
  have h9 : ¬ p false 1 4 := fun t => c590 h _x6 _x4 t _x10 h5 _x18
  have h10 : ¬ p false 2 4 := fun t => c696 h _x4 h6 h5 _x21 _x15 t
  have h11 : ¬ p false 2 5 := fun t => c692 h _x4 h6 h5 t _x15 h2
  have h12 : ¬ p false 1 6 := fun t => c580 h _x4 h6 _x18 t _x10 _x19
  exact c1181 h h7 h0 h9 h12 h8 _x12 h10 h11
theorem c8973 (_x7 : ¬ p false 1 2) (_x17 : ¬ p false 3 5) (_x14 : ¬ p false 2 5) (_x3 : ¬ p false 0 3) (_x30 : ¬ p true 1 4) (_x8 : ¬ p false 1 3) (_x42 : ¬ p true 5 6) (_x27 : ¬ p true 0 6) (_x35 : p true 2 5) (_x34 : p true 2 4) (_x36 : ¬ p true 2 6) (_x39 : ¬ p true 3 6) (_x10 : p false 1 5) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h2 : ¬ p false 0 2 := fun t => c8872 h _x34 _x30 h1 t _x10 _x40 _x26 _x29
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h4 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h7 : ¬ p true 0 4 := fun t => c135 h _x26 t _x34 h6 _x29 h0
  have h8 : p true 3 4 := Classical.byContradiction (fun t => c1848 h h7 _x30 t _x40 _x27 _x36 _x39 _x42)
  have h9 : ¬ p true 0 1 := fun t => c39 h _x26 t _x29 h8 _x34 _x35
  have h10 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h9)
  have h11 : ¬ p false 2 4 := fun t => c410 h h1 h10 _x10 h5 t h3
  have h12 : ¬ p false 3 4 := fun t => c530 h h1 h10 _x10 h5 t h4
  exact c1436 h h2 _x7 h11 _x14 _x3 _x8 h12 _x17
theorem c8974 (_x39 : ¬ p true 3 6) (_x32 : p true 1 6) (_x31 : ¬ p true 1 5) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c8921 h t _x31 _x40 _x26 _x29)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h4 : ¬ p true 2 6 := fun t => c8944 h t _x39 _x32 _x31 _x40 _x26 _x29
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h4)
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c8963 h t _x39 _x32 _x31 _x40 _x26 _x29)
  have h7 : p true 2 5 := Classical.byContradiction (fun t => c8967 h t _x39 _x32 _x31 _x40 _x26 _x29)
  have h8 : p false 0 4 := Classical.byContradiction (fun t => c8970 h t h7 h6 h4 _x39 _x32 h0 _x31 h2 _x26 _x29)
  have h9 : ¬ p false 2 3 := fun t => c8971 h t h8 h7 h6 h5 _x32 h0 h1 h2 _x26 _x29
  have h10 : p true 2 3 := Classical.byContradiction (fun t => c12 h h9 t)
  have h11 : ¬ p true 0 6 := fun t => c377 h t _x26 h7 h10 _x29 _x32
  have h12 : ¬ p true 5 6 := fun t => c325 h _x26 h0 h10 _x29 _x32 t
  have h13 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h11)
  have h14 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h12)
  have h15 : ¬ p false 1 3 := fun t => c602 h h13 h8 h2 h1 t h3
  have h16 : ¬ p true 1 4 := fun t => c8972 h t h14 h13 h9 h8 h7 h6 h5 h3 h0 h1 h2 _x26 _x29
  have h17 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h16)
  have h18 : ¬ p false 0 3 := fun t => c584 h h8 t h3 h14 h1 h17
  have h19 : ¬ p false 2 5 := fun t => c470 h h13 h8 h17 h1 t h5
  have h20 : ¬ p false 3 5 := fun t => c590 h h13 h8 h17 h1 t h3
  have h21 : p false 1 2 := Classical.byContradiction (fun t => c8973 h t h20 h19 h18 h16 h15 h12 h11 h7 h6 h4 _x39 h1 _x40 _x26 _x29)
  exact c482 h h13 h8 h2 h1 h21 h5
theorem c8975 (_x33 : p true 2 3) (_x15 : p false 2 6) (_x4 : p false 0 4) (_x35 : p true 2 5) (_x32 : p true 1 6) (_x31 : ¬ p true 1 5) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 6 := Classical.byContradiction (fun t => c8974 h t _x32 _x31 _x40 _x26 _x29)
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c8921 h t _x31 _x40 _x26 _x29)
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h4 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h4)
  have h6 : ¬ p true 0 6 := fun t => c377 h t _x26 _x35 _x33 _x29 _x32
  have h7 : ¬ p true 0 1 := fun t => c303 h _x26 t _x32 h0 _x33 _x35
  have h8 : ¬ p true 5 6 := fun t => c325 h _x26 h1 _x33 _x29 _x32 t
  have h9 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h6)
  have h10 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h7)
  have h11 : ¬ p false 1 2 := fun t => c482 h h9 _x4 h3 h2 t _x15
  have h12 : p true 1 2 := Classical.byContradiction (fun t => c7 h h11 t)
  have h13 : ¬ p true 3 5 := fun t => c319 h _x26 h1 h12 _x32 h0 t
  have h14 : ¬ p true 0 3 := fun t => c367 h _x26 t h0 _x32 h12 _x35
  have h15 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h13)
  have h16 : p true 0 4 := Classical.byContradiction (fun t => c1093 h h7 h14 t h6 _x31 h13 _x40 h8)
  have h17 : ¬ p false 3 4 := fun t => c526 h h9 h10 h2 h15 t h5
  have h18 : ¬ p true 3 4 := fun t => c199 h h16 h1 h12 _x32 h0 t
  exact c16 h h17 h18
theorem c8976 (_x15 : p false 2 6) (_x4 : p false 0 4) (_x35 : p true 2 5) (_x32 : p true 1 6) (_x31 : ¬ p true 1 5) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 6 := Classical.byContradiction (fun t => c8974 h t _x32 _x31 _x40 _x26 _x29)
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c8921 h t _x31 _x40 _x26 _x29)
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h4 : ¬ p true 2 3 := fun t => c8975 h t _x15 _x4 _x35 _x32 _x31 _x40 _x26 _x29
  have h5 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h4)
  have h6 : ¬ p true 3 5 := fun t => c5792 h h5 _x29 t h1
  have h7 : ¬ p true 2 4 := fun t => c8971 h h5 _x4 _x35 t _x15 _x32 h1 h2 h3 _x26 _x29
  have h8 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h6)
  have h9 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h7)
  have h10 : ¬ p false 0 6 := fun t => c724 h t _x4 h3 h8 h5 _x15
  have h11 : ¬ p false 0 1 := fun t => c62 h _x4 t h2 h8 h5 h9
  have h12 : p true 0 6 := Classical.byContradiction (fun t => c6 h h10 t)
  have h13 : p true 0 1 := Classical.byContradiction (fun t => c1 h h11 t)
  have h14 : ¬ p true 1 2 := fun t => c375 h h12 _x26 _x35 t _x29 h0
  have h15 : ¬ p true 2 6 := fun t => c283 h _x26 h13 _x29 h0 t _x35
  have h16 : ¬ p true 5 6 := fun t => c285 h h1 h13 _x29 h0 t _x35
  exact c1537 h h14 h4 h7 h15 _x31 h6 _x40 h16
theorem c8977 (_x28 : p true 1 2) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x32 : p true 1 6) (_x31 : ¬ p true 1 5) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 6 := Classical.byContradiction (fun t => c8974 h t _x32 _x31 _x40 _x26 _x29)
  have h1 : ¬ p true 0 1 := fun t => c283 h _x26 t _x29 h0 _x36 _x35
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h1)
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c8921 h t _x31 _x40 _x26 _x29)
  have h4 : ¬ p true 3 5 := fun t => c339 h _x26 h3 _x36 _x32 _x29 t
  have h5 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h4)
  have h6 : ¬ p true 0 3 := fun t => c353 h _x26 t _x29 _x32 _x36 _x35
  have h7 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h8 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h9 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h8)
  have h10 : ¬ p true 0 6 := fun t => c375 h t _x26 _x35 _x28 _x29 h0
  have h11 : ¬ p true 5 6 := fun t => c313 h _x26 h3 _x28 _x29 h0 t
  have h12 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h10)
  have h13 : p true 0 4 := Classical.byContradiction (fun t => c1093 h h1 h6 t h10 _x31 h4 _x40 h11)
  have h14 : ¬ p false 3 4 := fun t => c526 h h12 h2 h7 h5 t h9
  have h15 : ¬ p true 3 4 := fun t => c199 h h13 h3 _x28 _x32 h0 t
  exact c16 h h14 h15
theorem c8978 (_x4 : p false 0 4) (_x35 : p true 2 5) (_x32 : p true 1 6) (_x31 : ¬ p true 1 5) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 6 := Classical.byContradiction (fun t => c8974 h t _x32 _x31 _x40 _x26 _x29)
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c8921 h t _x31 _x40 _x26 _x29)
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h4 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h4)
  have h6 : ¬ p false 2 6 := fun t => c8976 h t _x4 _x35 _x32 _x31 _x40 _x26 _x29
  have h7 : p true 2 6 := Classical.byContradiction (fun t => c15 h h6 t)
  have h8 : ¬ p true 3 5 := fun t => c339 h _x26 h1 h7 _x32 _x29 t
  have h9 : ¬ p true 0 3 := fun t => c353 h _x26 t _x29 _x32 h7 _x35
  have h10 : ¬ p true 0 1 := fun t => c283 h _x26 t _x29 h0 h7 _x35
  have h11 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h8)
  have h12 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h9)
  have h13 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h10)
  have h14 : ¬ p true 1 2 := fun t => c8977 h t h7 _x35 _x32 _x31 _x40 _x26 _x29
  have h15 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h14)
  have h16 : ¬ p false 2 3 := fun t => c24 h _x4 h13 h15 t h11 h3
  have h17 : ¬ p false 2 4 := fun t => c126 h _x4 h12 h11 h2 h15 t
  have h18 : p true 2 3 := Classical.byContradiction (fun t => c12 h h16 t)
  have h19 : p true 2 4 := Classical.byContradiction (fun t => c13 h h17 t)
  have h20 : ¬ p true 0 6 := fun t => c377 h t _x26 _x35 h18 _x29 _x32
  have h21 : ¬ p true 5 6 := fun t => c325 h _x26 h1 h18 _x29 _x32 t
  have h22 : ¬ p true 1 4 := fun t => c8555 h t h10 h8 h20 _x35 h21 h12 h19 h18 _x31 _x26 _x29
  have h23 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h20)
  have h24 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h22)
  exact c570 h h23 h12 h11 h2 h24 h5
theorem c8979 (_x36 : p true 2 6) (_x35 : p true 2 5) (_x32 : p true 1 6) (_x31 : ¬ p true 1 5) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 0 4 := fun t => c8978 h t _x35 _x32 _x31 _x40 _x26 _x29
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c4 h h0 t)
  have h2 : p true 3 6 := Classical.byContradiction (fun t => c8974 h t _x32 _x31 _x40 _x26 _x29)
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c8921 h t _x31 _x40 _x26 _x29)
  have h4 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h5 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h5)
  have h7 : ¬ p true 3 5 := fun t => c339 h _x26 h3 _x36 _x32 _x29 t
  have h8 : ¬ p true 0 3 := fun t => c353 h _x26 t _x29 _x32 _x36 _x35
  have h9 : ¬ p true 0 1 := fun t => c283 h _x26 t _x29 h2 _x36 _x35
  have h10 : ¬ p true 1 2 := fun t => c8977 h t _x36 _x35 _x32 _x31 _x40 _x26 _x29
  have h11 : ¬ p true 1 4 := fun t => c473 h _x26 h1 t _x32 _x36 _x35
  have h12 : ¬ p true 3 4 := fun t => c721 h _x26 h1 t h2 _x36 _x35
  have h13 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h7)
  have h14 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h8)
  have h15 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h11)
  have h16 : p true 2 3 := Classical.byContradiction (fun t => c1261 h h9 h10 h11 _x31 h8 t h12 h7)
  have h17 : ¬ p false 0 6 := fun t => c570 h t h14 h13 h4 h15 h6
  have h18 : ¬ p true 0 6 := fun t => c377 h t _x26 _x35 h16 _x29 _x32
  exact c6 h h17 h18
theorem c8980 (_x22 : ¬ p true 0 1) (_x42 : ¬ p true 5 6) (_x24 : p true 0 3) (_x28 : ¬ p true 1 2) (_x27 : ¬ p true 0 6) (_x36 : ¬ p true 2 6) (_x35 : p true 2 5) (_x31 : ¬ p true 1 5) (_x19 : p false 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h3 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h4 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c1399 h _x22 _x28 t _x31 _x27 _x36 h3 _x42)
  have h6 : ¬ p false 2 4 := fun t => c410 h h0 h4 h2 _x19 t h1
  have h7 : ¬ p true 2 4 := fun t => c111 h _x26 _x24 _x29 h5 t _x35
  exact c13 h h6 h7
theorem c8981 (_x28 : ¬ p true 1 2) (_x38 : ¬ p true 3 5) (_x17 : p false 3 5) (_x27 : ¬ p true 0 6) (_x35 : p true 2 5) (_x32 : p true 1 6) (_x31 : ¬ p true 1 5) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h1 : ¬ p true 2 6 := fun t => c8979 h t _x35 _x32 _x31 _x40 _x26 _x29
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h1)
  have h3 : ¬ p false 0 4 := fun t => c8978 h t _x35 _x32 _x31 _x40 _x26 _x29
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c4 h h3 t)
  have h5 : p true 3 6 := Classical.byContradiction (fun t => c8974 h t _x32 _x31 _x40 _x26 _x29)
  have h6 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h7 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h8 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h9 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h8)
  have h10 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h11 : ¬ p false 3 4 := fun t => c782 h h6 h10 h2 h9 t _x17
  have h12 : ¬ p false 0 3 := fun t => c362 h h0 t _x17 h6 h10 h2
  have h13 : p true 3 4 := Classical.byContradiction (fun t => c16 h h11 t)
  have h14 : p true 0 3 := Classical.byContradiction (fun t => c3 h h12 t)
  have h15 : ¬ p true 5 6 := fun t => c597 h _x26 h4 h13 _x29 _x32 t
  have h16 : p true 0 1 := Classical.byContradiction (fun t => c8980 h t h15 h14 _x28 _x27 h1 _x35 _x31 h7 _x26 _x29)
  have h17 : ¬ p true 2 4 := fun t => c39 h _x26 h16 _x29 h13 t _x35
  have h18 : ¬ p true 2 3 := fun t => c303 h _x26 h16 _x32 h5 t _x35
  exact c1537 h _x28 h18 h17 h1 _x31 _x38 _x40 h15
theorem c8982 (_x38 : ¬ p true 3 5) (_x17 : p false 3 5) (_x27 : ¬ p true 0 6) (_x35 : p true 2 5) (_x32 : p true 1 6) (_x31 : ¬ p true 1 5) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h1 : ¬ p true 2 6 := fun t => c8979 h t _x35 _x32 _x31 _x40 _x26 _x29
  have h2 : ¬ p false 0 4 := fun t => c8978 h t _x35 _x32 _x31 _x40 _x26 _x29
  have h3 : p true 0 4 := Classical.byContradiction (fun t => c4 h h2 t)
  have h4 : p true 3 6 := Classical.byContradiction (fun t => c8974 h t _x32 _x31 _x40 _x26 _x29)
  have h5 : p true 0 2 := Classical.byContradiction (fun t => c8921 h t _x31 _x40 _x26 _x29)
  have h6 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h7 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h8 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h7)
  have h9 : p true 1 2 := Classical.byContradiction (fun t => c8981 h t _x38 _x17 _x27 _x35 _x32 _x31 _x40 _x26 _x29)
  have h10 : ¬ p true 5 6 := fun t => c313 h _x26 h5 h9 _x29 h4 t
  have h11 : ¬ p true 0 3 := fun t => c367 h _x26 t h4 _x32 h9 _x35
  have h12 : ¬ p true 3 4 := fun t => c199 h h3 h5 h9 _x32 h4 t
  have h13 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h11)
  have h14 : p true 2 3 := Classical.byContradiction (fun t => c1743 h h11 t h12 _x38 _x27 h1 h7 h10)
  have h15 : ¬ p false 1 4 := fun t => c570 h h0 h13 _x17 h6 t h8
  have h16 : ¬ p true 1 4 := fun t => c209 h h3 h5 h14 h4 _x32 t
  exact c9 h h15 h16
theorem c8983 (_x38 : p true 3 5) (_x27 : ¬ p true 0 6) (_x36 : ¬ p true 2 6) (_x25 : p true 0 4) (_x35 : p true 2 5) (_x39 : p true 3 6) (_x32 : p true 1 6) (_x23 : p true 0 2) (_x31 : ¬ p true 1 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h1 : ¬ p false 2 3 := fun t => c5792 h t _x29 _x38 _x23
  have h2 : ¬ p true 0 1 := fun t => c305 h _x23 t _x32 _x39 _x38 _x35
  have h3 : ¬ p true 1 2 := fun t => c319 h _x26 _x23 t _x32 _x39 _x38
  have h4 : ¬ p true 1 4 := fun t => c593 h _x26 _x25 t _x32 _x39 _x38
  have h5 : p true 2 3 := Classical.byContradiction (fun t => c12 h h1 t)
  have h6 : p true 5 6 := Classical.byContradiction (fun t => c1399 h h2 h3 h4 _x31 _x27 _x36 h0 t)
  exact c325 h _x26 _x23 h5 _x29 _x32 h6
theorem c8984 (_x27 : ¬ p true 0 6) (_x35 : p true 2 5) (_x32 : p true 1 6) (_x31 : ¬ p true 1 5) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 2 6 := fun t => c8979 h t _x35 _x32 _x31 _x40 _x26 _x29
  have h1 : ¬ p false 0 4 := fun t => c8978 h t _x35 _x32 _x31 _x40 _x26 _x29
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c4 h h1 t)
  have h3 : p true 3 6 := Classical.byContradiction (fun t => c8974 h t _x32 _x31 _x40 _x26 _x29)
  have h4 : p true 0 2 := Classical.byContradiction (fun t => c8921 h t _x31 _x40 _x26 _x29)
  have h5 : ¬ p true 3 5 := fun t => c8983 h t _x27 h0 h2 _x35 h3 _x32 h4 _x31 _x26 _x29
  have h6 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h5)
  exact c8982 h h5 h6 _x27 _x35 _x32 _x31 _x40 _x26 _x29
theorem c8985 (_x35 : p true 2 5) (_x32 : p true 1 6) (_x31 : ¬ p true 1 5) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 6 := Classical.byContradiction (fun t => c8974 h t _x32 _x31 _x40 _x26 _x29)
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c8921 h t _x31 _x40 _x26 _x29)
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h3 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h3)
  have h5 : ¬ p false 0 4 := fun t => c8978 h t _x35 _x32 _x31 _x40 _x26 _x29
  have h6 : p true 0 4 := Classical.byContradiction (fun t => c4 h h5 t)
  have h7 : ¬ p true 2 6 := fun t => c8979 h t _x35 _x32 _x31 _x40 _x26 _x29
  have h8 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h7)
  have h9 : p true 0 6 := Classical.byContradiction (fun t => c8984 h t _x35 _x32 _x31 _x40 _x26 _x29)
  have h10 : ¬ p true 3 5 := fun t => c335 h h9 h1 _x35 t _x29 _x32
  have h11 : ¬ p true 2 3 := fun t => c377 h h9 _x26 _x35 t _x29 _x32
  have h12 : ¬ p true 1 2 := fun t => c375 h h9 _x26 _x35 t _x29 h0
  have h13 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h10)
  have h14 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h11)
  have h15 : ¬ p false 1 4 := fun t => c846 h h2 t h4 h8 h14 h13
  have h16 : p true 1 4 := Classical.byContradiction (fun t => c9 h h15 t)
  have h17 : ¬ p true 2 4 := fun t => c211 h h9 h1 t h16 _x29 h0
  have h18 : ¬ p true 5 6 := fun t => c589 h _x26 h6 h16 _x29 h0 t
  exact c1537 h h12 h11 h17 h7 _x31 h10 _x40 h18
theorem c8986 (_x1 : p false 0 1) (_x4 : ¬ p false 0 4) (_x12 : ¬ p false 2 3) (_x18 : ¬ p false 3 6) (_x13 : p false 2 4) (_x8 : ¬ p false 1 3) (_x16 : ¬ p false 3 4) (_x7 : p false 1 2) (_x15 : p false 2 6) (_x10 : p false 1 5) (_x19 : p false 4 5) (_x20 : p false 4 6) : False := by
  have h0 : ¬ p false 0 2 := fun t => c412 h t _x1 _x10 _x19 _x20 _x15
  have h1 : ¬ p false 0 6 := fun t => c410 h t _x1 _x10 _x19 _x13 _x15
  have h2 : ¬ p false 0 5 := fun t => c390 h t _x1 _x7 _x15 _x20 _x19
  exact c965 h h0 _x4 h2 h1 _x8 _x12 _x16 _x18
theorem c8987 (_x4 : ¬ p false 0 4) (_x12 : ¬ p false 2 3) (_x9 : p false 1 4) (_x18 : ¬ p false 3 6) (_x21 : p false 5 6) (_x13 : p false 2 4) (_x8 : ¬ p false 1 3) (_x16 : ¬ p false 3 4) (_x7 : p false 1 2) (_x15 : p false 2 6) (_x14 : p false 2 5) (_x10 : p false 1 5) (_x19 : p false 4 5) (_x20 : p false 4 6) : False := by
  have h0 : ¬ p false 0 1 := fun t => c8986 h t _x4 _x12 _x18 _x13 _x8 _x16 _x7 _x15 _x10 _x19 _x20
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c5794 h _x8 h0 _x4 _x16 _x18 t _x19 _x7 _x10 _x20 _x12)
  have h2 : ¬ p false 0 6 := fun t => c494 h t h1 _x14 _x7 _x9 _x20
  have h3 : ¬ p false 0 2 := fun t => c432 h h1 t _x7 _x9 _x20 _x21
  exact c980 h h0 h3 _x4 h2 _x8 _x12 _x16 _x18
theorem c8988 (_x12 : ¬ p false 2 3) (_x9 : p false 1 4) (_x20 : p false 4 6) (_x18 : ¬ p false 3 6) (_x21 : p false 5 6) (_x13 : p false 2 4) (_x8 : ¬ p false 1 3) (_x16 : ¬ p false 3 4) (_x7 : p false 1 2) (_x15 : p false 2 6) (_x14 : p false 2 5) (_x10 : p false 1 5) (_x19 : p false 4 5) : False := by
  have h0 : p false 0 4 := Classical.byContradiction (fun t => c8987 h t _x12 _x9 _x18 _x21 _x13 _x8 _x16 _x7 _x15 _x14 _x10 _x19 _x20)
  have h1 : ¬ p false 0 1 := fun t => c408 h h0 t _x10 _x14 _x15 _x20
  have h2 : ¬ p false 0 6 := fun t => c482 h t h0 _x19 _x10 _x7 _x15
  have h3 : ¬ p false 0 5 := fun t => c488 h t h0 _x20 _x15 _x7 _x10
  have h4 : ¬ p false 0 2 := fun t => c436 h h0 t _x7 _x10 _x21 _x20
  exact c5806 h h2 h4 _x16 _x18 h1 _x14 _x20 _x15 h3 _x9 _x12
theorem c8989 (_x28 : ¬ p true 1 2) (_x38 : ¬ p true 3 5) (_x17 : p false 3 5) (_x25 : p true 0 4) (_x36 : ¬ p true 2 6) (_x27 : p true 0 6) (_x32 : p true 1 6) (_x31 : ¬ p true 1 5) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h1 : ¬ p true 2 5 := fun t => c8985 h t _x32 _x31 _x40 _x26 _x29
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h1)
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c8921 h t _x31 _x40 _x26 _x29)
  have h4 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h6 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h6)
  have h8 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h9 : ¬ p false 3 4 := fun t => c782 h h4 h8 h0 h7 t _x17
  have h10 : ¬ p false 1 3 := fun t => c784 h t h8 h0 h7 h5 _x17
  have h11 : p true 3 4 := Classical.byContradiction (fun t => c16 h h9 t)
  have h12 : ¬ p true 2 4 := fun t => c215 h _x27 h3 t h11 _x29 _x32
  have h13 : ¬ p true 5 6 := fun t => c597 h _x26 _x25 h11 _x29 _x32 t
  have h14 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h12)
  have h15 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h13)
  have h16 : p true 2 3 := Classical.byContradiction (fun t => c1537 h _x28 t h12 _x36 _x31 _x38 _x40 h13)
  have h17 : ¬ p false 3 6 := fun t => c762 h h4 h8 h14 h7 t _x17
  have h18 : ¬ p true 1 4 := fun t => c207 h _x27 h3 h16 h11 t _x32
  have h19 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h18)
  have h20 : ¬ p false 2 3 := fun t => c846 h h4 h19 h7 h0 t _x17
  exact c8988 h h20 h19 h7 h17 h15 h14 h10 h9 h8 h0 h2 h4 h5
theorem c8990 (_x4 : p false 0 4) (_x9 : ¬ p false 1 4) (_x12 : p false 2 3) (_x11 : ¬ p false 1 6) (_x7 : ¬ p false 1 2) (_x8 : ¬ p false 1 3) (_x16 : p false 3 4) (_x13 : p false 2 4) (_x21 : p false 5 6) (_x17 : p false 3 5) (_x15 : p false 2 6) (_x14 : p false 2 5) (_x20 : p false 4 6) : False := by
  have h0 : ¬ p false 0 3 := fun t => c692 h _x4 t _x17 _x14 _x15 _x20
  have h1 : ¬ p false 0 6 := fun t => c706 h t _x4 _x13 _x12 _x17 _x21
  have h2 : ¬ p false 0 5 := fun t => c716 h t _x4 _x16 _x12 _x15 _x21
  have h3 : ¬ p false 0 2 := fun t => c628 h _x4 t _x12 _x17 _x21 _x20
  exact c875 h h3 h0 h2 h1 _x7 _x8 _x9 _x11
theorem c8991 (_x2 : p false 0 2) (_x4 : ¬ p false 0 4) (_x9 : ¬ p false 1 4) (_x12 : p false 2 3) (_x11 : ¬ p false 1 6) (_x7 : ¬ p false 1 2) (_x8 : ¬ p false 1 3) (_x16 : p false 3 4) (_x21 : p false 5 6) (_x17 : p false 3 5) (_x15 : p false 2 6) (_x19 : p false 4 5) (_x20 : p false 4 6) : False := by
  have h0 : ¬ p false 0 3 := fun t => c664 h t _x2 _x15 _x20 _x19 _x17
  have h1 : ¬ p false 0 5 := fun t => c624 h t _x2 _x12 _x16 _x20 _x21
  exact c5129 h h0 _x11 _x19 _x4 _x9 _x8 _x16 h1 _x21 _x7 _x12
theorem c8992 (_x38 : ¬ p true 3 5) (_x17 : p false 3 5) (_x25 : p true 0 4) (_x36 : ¬ p true 2 6) (_x27 : p true 0 6) (_x32 : p true 1 6) (_x31 : ¬ p true 1 5) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h1 : ¬ p true 2 5 := fun t => c8985 h t _x32 _x31 _x40 _x26 _x29
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h1)
  have h3 : p true 3 6 := Classical.byContradiction (fun t => c8974 h t _x32 _x31 _x40 _x26 _x29)
  have h4 : p true 0 2 := Classical.byContradiction (fun t => c8921 h t _x31 _x40 _x26 _x29)
  have h5 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h7 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h8 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h7)
  have h9 : p true 1 2 := Classical.byContradiction (fun t => c8989 h t _x38 _x17 _x25 _x36 _x27 _x32 _x31 _x40 _x26 _x29)
  have h10 : ¬ p true 5 6 := fun t => c313 h _x26 h4 h9 _x29 h3 t
  have h11 : ¬ p true 2 4 := fun t => c255 h _x27 _x25 t h9 _x29 h3
  have h12 : ¬ p true 3 4 := fun t => c199 h _x25 h4 h9 _x32 h3 t
  have h13 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h10)
  have h14 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h11)
  have h15 : p true 1 4 := Classical.byContradiction (fun t => c1787 h t h11 h12 h7 _x31 h1 _x38 h10)
  have h16 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h12)
  have h17 : ¬ p false 1 3 := fun t => c804 h h5 t h16 h14 h0 h13
  have h18 : ¬ p true 2 3 := fun t => c209 h _x25 h4 t h3 _x32 h15
  have h19 : ¬ p false 1 2 := fun t => c782 h h5 t h0 h8 h16 _x17
  have h20 : ¬ p false 1 6 := fun t => c856 h t h5 _x17 h16 h14 h0
  have h21 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h18)
  have h22 : ¬ p false 1 4 := fun t => c846 h h5 t h8 h0 h21 _x17
  have h23 : ¬ p false 0 4 := fun t => c8990 h t h22 h21 h20 h19 h17 h16 h14 h13 _x17 h0 h2 h8
  have h24 : ¬ p false 0 2 := fun t => c8991 h t h23 h22 h21 h20 h19 h17 h16 h13 _x17 h0 h6 h8
  have h25 : p false 0 6 := Classical.byContradiction (fun t => c8766 h h0 h20 h6 h14 h16 t h24 h4 h19 h13 h21 h5)
  have h26 : ¬ p false 0 3 := fun t => c674 h h25 t h21 h2 h6 h8
  have h27 : ¬ p false 0 5 := fun t => c730 h h25 t h2 h21 h16 h8
  exact c5129 h h26 h20 h6 h23 h22 h17 h16 h27 h13 h19 h21
theorem c8993 (_x17 : p false 3 5) (_x25 : p true 0 4) (_x36 : ¬ p true 2 6) (_x27 : p true 0 6) (_x32 : p true 1 6) (_x31 : ¬ p true 1 5) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h1 : ¬ p true 2 5 := fun t => c8985 h t _x32 _x31 _x40 _x26 _x29
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h1)
  have h3 : p true 3 6 := Classical.byContradiction (fun t => c8974 h t _x32 _x31 _x40 _x26 _x29)
  have h4 : p true 0 2 := Classical.byContradiction (fun t => c8921 h t _x31 _x40 _x26 _x29)
  have h5 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h7 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h8 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h7)
  have h9 : p true 3 5 := Classical.byContradiction (fun t => c8992 h t _x17 _x25 _x36 _x27 _x32 _x31 _x40 _x26 _x29)
  have h10 : ¬ p false 2 3 := fun t => c5792 h t _x29 h9 h4
  have h11 : ¬ p true 1 2 := fun t => c319 h _x26 h4 t _x32 h3 h9
  have h12 : ¬ p true 1 4 := fun t => c593 h _x26 _x25 t _x32 h3 h9
  have h13 : p true 2 3 := Classical.byContradiction (fun t => c12 h h10 t)
  have h14 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h11)
  have h15 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h12)
  have h16 : ¬ p true 5 6 := fun t => c325 h _x26 h4 h13 _x29 _x32 t
  have h17 : ¬ p true 2 4 := fun t => c257 h _x27 _x25 t h13 _x29 _x32
  have h18 : ¬ p false 3 4 := fun t => c782 h h5 h14 h0 h8 t _x17
  have h19 : ¬ p false 1 3 := fun t => c784 h t h14 h0 h8 h6 _x17
  have h20 : ¬ p false 3 6 := fun t => c768 h h15 h14 h2 _x17 t h8
  have h21 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h16)
  have h22 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h17)
  exact c8988 h h10 h15 h8 h20 h21 h22 h19 h18 h14 h0 h2 h5 h6
theorem c8994 (_x25 : p true 0 4) (_x36 : ¬ p true 2 6) (_x27 : p true 0 6) (_x32 : p true 1 6) (_x31 : ¬ p true 1 5) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h1 : ¬ p true 2 5 := fun t => c8985 h t _x32 _x31 _x40 _x26 _x29
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h1)
  have h3 : p true 3 6 := Classical.byContradiction (fun t => c8974 h t _x32 _x31 _x40 _x26 _x29)
  have h4 : p true 0 2 := Classical.byContradiction (fun t => c8921 h t _x31 _x40 _x26 _x29)
  have h5 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h7 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h8 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h7)
  have h9 : ¬ p false 3 5 := fun t => c8993 h t _x25 _x36 _x27 _x32 _x31 _x40 _x26 _x29
  have h10 : p true 3 5 := Classical.byContradiction (fun t => c17 h h9 t)
  have h11 : p false 0 6 := Classical.byContradiction (fun t => c6727 h h9 t _x29)
  have h12 : ¬ p false 0 4 := fun t => c8388 h h0 h9 h2 h6 t h5 _x29
  have h13 : ¬ p false 2 3 := fun t => c5792 h t _x29 h10 h4
  have h14 : ¬ p true 1 2 := fun t => c319 h _x26 h4 t _x32 h3 h10
  have h15 : ¬ p true 1 4 := fun t => c593 h _x26 _x25 t _x32 h3 h10
  have h16 : p true 2 3 := Classical.byContradiction (fun t => c12 h h13 t)
  have h17 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h14)
  have h18 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h15)
  have h19 : ¬ p true 5 6 := fun t => c325 h _x26 h4 h16 _x29 _x32 t
  have h20 : ¬ p true 2 4 := fun t => c257 h _x27 _x25 t h16 _x29 _x32
  have h21 : ¬ p false 0 2 := fun t => c434 h h11 t h17 h5 h6 h8
  have h22 : ¬ p false 0 1 := fun t => c386 h h11 t h17 h2 h6 h8
  have h23 : ¬ p false 0 5 := fun t => c494 h h11 t h2 h17 h18 h8
  have h24 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h19)
  have h25 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h20)
  have h26 : p false 3 4 := Classical.byContradiction (fun t => c8442 h t h21 h23 h18 h2 h12 h22 h13 h9 h24 h25)
  have h27 : ¬ p false 1 3 := fun t => c6083 h t h5 h24 h0 h17 h3 h26 h4 h10 _x27
  have h28 : ¬ p false 3 6 := fun t => c756 h h5 h17 h25 h26 t h24
  exact c984 h h22 h21 h12 h23 h27 h13 h9 h28
theorem c8995 (_x7 : p false 1 2) (_x2 : ¬ p false 0 2) (_x9 : p false 1 4) (_x12 : ¬ p false 2 3) (_x17 : p false 3 5) (_x4 : p false 0 4) (_x15 : p false 2 6) (_x14 : p false 2 5) (_x10 : p false 1 5) (_x20 : p false 4 6) : False := by
  have h0 : ¬ p false 0 6 := fun t => c470 h t _x4 _x9 _x10 _x14 _x15
  have h1 : ¬ p false 0 1 := fun t => c408 h _x4 t _x10 _x14 _x15 _x20
  have h2 : ¬ p false 3 4 := fun t => c782 h _x10 _x7 _x15 _x20 t _x17
  have h3 : ¬ p false 0 5 := fun t => c488 h t _x4 _x20 _x15 _x7 _x10
  have h4 : ¬ p false 3 6 := fun t => c768 h _x9 _x7 _x14 _x17 t _x20
  exact c5806 h h0 _x2 h2 h4 h1 _x14 _x20 _x15 h3 _x9 _x12
theorem c8996 (_x37 : p true 3 4) (_x38 : ¬ p true 3 5) (_x28 : p true 1 2) (_x42 : ¬ p true 5 6) (_x25 : ¬ p true 0 4) (_x27 : p true 0 6) (_x35 : ¬ p true 2 5) (_x39 : p true 3 6) (_x32 : p true 1 6) (_x23 : p true 0 2) (_x31 : ¬ p true 1 5) (_x41 : ¬ p true 4 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 2 4 := fun t => c215 h _x27 _x23 t _x37 _x29 _x32
  have h1 : ¬ p true 1 4 := fun t => c195 h _x27 _x23 _x28 t _x37 _x39
  exact c1802 h _x25 h1 h0 _x41 _x31 _x35 _x38 _x42
theorem c8997 (_x38 : ¬ p true 3 5) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x42 : ¬ p true 5 6) (_x25 : ¬ p true 0 4) (_x27 : p true 0 6) (_x35 : ¬ p true 2 5) (_x39 : p true 3 6) (_x32 : p true 1 6) (_x23 : p true 0 2) (_x31 : ¬ p true 1 5) (_x41 : ¬ p true 4 6) : False := by
  have h0 : ¬ p true 3 4 := fun t => c8996 h t _x38 _x28 _x42 _x25 _x27 _x35 _x39 _x32 _x23 _x31 _x41 _x29
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c1797 h _x25 t h0 _x41 _x31 _x35 _x38 _x42)
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c1792 h _x25 t h0 _x41 _x31 _x35 _x38 _x42)
  exact c211 h _x27 _x23 h2 h1 _x29 _x39
theorem c8998 (_x28 : p true 1 2) (_x42 : ¬ p true 5 6) (_x25 : ¬ p true 0 4) (_x27 : p true 0 6) (_x35 : ¬ p true 2 5) (_x39 : p true 3 6) (_x32 : p true 1 6) (_x23 : p true 0 2) (_x31 : ¬ p true 1 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h1 : ¬ p true 3 5 := fun t => c319 h _x26 _x23 _x28 _x32 _x39 t
  exact c8997 h h1 _x28 _x29 _x42 _x25 _x27 _x35 _x39 _x32 _x23 _x31 h0
theorem c8999 (_x12 : ¬ p false 2 3) (_x17 : p false 3 5) (_x25 : ¬ p true 0 4) (_x15 : p false 2 6) (_x27 : p true 0 6) (_x35 : ¬ p true 2 5) (_x39 : p true 3 6) (_x32 : p true 1 6) (_x23 : p true 0 2) (_x31 : ¬ p true 1 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h3 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h3)
  have h5 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h6 : ¬ p true 5 6 := fun t => c325 h _x26 _x23 h5 _x29 _x32 t
  have h7 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h6)
  have h8 : ¬ p true 1 2 := fun t => c8998 h t h6 _x25 _x27 _x35 _x39 _x32 _x23 _x31 _x26 _x29
  have h9 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h8)
  have h10 : ¬ p false 3 4 := fun t => c782 h h2 h9 _x15 h4 t _x17
  have h11 : ¬ p false 0 2 := fun t => c436 h h0 t h9 h2 h7 h4
  have h12 : p true 3 4 := Classical.byContradiction (fun t => c16 h h10 t)
  have h13 : ¬ p false 1 4 := fun t => c8995 h h9 h11 t _x12 _x17 h0 _x15 h1 h2 h4
  have h14 : ¬ p true 1 4 := fun t => c207 h _x27 _x23 h5 h12 t _x32
  exact c9 h h13 h14
theorem c9000 (_x42 : ¬ p true 5 6) (_x36 : ¬ p true 2 6) (_x27 : p true 0 6) (_x32 : p true 1 6) (_x31 : ¬ p true 1 5) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c8921 h t _x31 _x40 _x26 _x29)
  have h1 : p true 3 6 := Classical.byContradiction (fun t => c8974 h t _x32 _x31 _x40 _x26 _x29)
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h5 : ¬ p true 2 5 := fun t => c8985 h t _x32 _x31 _x40 _x26 _x29
  have h6 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h5)
  have h7 : ¬ p true 0 4 := fun t => c8994 h t _x36 _x27 _x32 _x31 _x40 _x26 _x29
  have h8 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h7)
  have h9 : p false 3 5 := Classical.byContradiction (fun t => c8388 h h2 t h6 h4 h8 h3 _x29)
  have h10 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h11 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h10)
  have h12 : p false 2 3 := Classical.byContradiction (fun t => c8999 h t h9 h7 h2 _x27 h5 h1 _x32 h0 _x31 _x26 _x29)
  have h13 : ¬ p false 1 4 := fun t => c846 h h3 t h11 h2 h12 h9
  have h14 : p true 1 4 := Classical.byContradiction (fun t => c9 h h13 t)
  have h15 : ¬ p true 2 4 := fun t => c211 h _x27 h0 t h14 _x29 h1
  have h16 : ¬ p true 3 5 := fun t => c5792 h h12 _x29 t h0
  have h17 : ¬ p true 1 2 := fun t => c8998 h t _x42 h7 _x27 h5 h1 _x32 h0 _x31 _x26 _x29
  have h18 : p true 3 4 := Classical.byContradiction (fun t => c1792 h h7 h15 t h10 _x31 h5 h16 _x42)
  have h19 : p true 2 3 := Classical.byContradiction (fun t => c1537 h h17 t h15 _x36 _x31 h16 _x40 _x42)
  exact c207 h _x27 h0 h19 h18 h14 _x32
theorem c9001 (_x36 : ¬ p true 2 6) (_x27 : p true 0 6) (_x32 : p true 1 6) (_x31 : ¬ p true 1 5) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 2 5 := fun t => c8985 h t _x32 _x31 _x40 _x26 _x29
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h0)
  have h2 : p true 3 6 := Classical.byContradiction (fun t => c8974 h t _x32 _x31 _x40 _x26 _x29)
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c8921 h t _x31 _x40 _x26 _x29)
  have h4 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h6 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h6)
  have h8 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h9 : ¬ p true 0 4 := fun t => c8994 h t _x36 _x27 _x32 _x31 _x40 _x26 _x29
  have h10 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h9)
  have h11 : ¬ p false 0 1 := fun t => c408 h h10 t h4 h1 h8 h7
  have h12 : p false 3 5 := Classical.byContradiction (fun t => c8388 h h8 t h1 h5 h10 h4 _x29)
  have h13 : p true 0 1 := Classical.byContradiction (fun t => c1 h h11 t)
  have h14 : p false 2 3 := Classical.byContradiction (fun t => c8999 h t h12 h9 h8 _x27 h0 h2 _x32 h3 _x31 _x26 _x29)
  have h15 : ¬ p false 1 4 := fun t => c846 h h4 t h7 h8 h14 h12
  have h16 : p true 1 4 := Classical.byContradiction (fun t => c9 h h15 t)
  have h17 : p true 5 6 := Classical.byContradiction (fun t => c9000 h t _x36 _x27 _x32 _x31 _x40 _x26 _x29)
  have h18 : ¬ p true 3 4 := fun t => c517 h _x26 h13 h16 t h2 h17
  have h19 : ¬ p true 1 2 := fun t => c313 h _x26 h3 t _x29 h2 h17
  have h20 : ¬ p true 2 3 := fun t => c325 h _x26 h3 t _x29 _x32 h17
  exact c1488 h h19 h20 h0 _x36 h9 h18 _x40 h6
theorem c9002 (_x16 : p false 3 4) (_x1 : ¬ p false 0 1) (_x3 : ¬ p false 0 3) (_x11 : ¬ p false 1 6) (_x18 : ¬ p false 3 6) (_x12 : p false 2 3) (_x7 : p false 1 2) (_x4 : p false 0 4) (_x17 : p false 3 5) (_x10 : p false 1 5) (_x20 : p false 4 6) : False := by
  have h0 : ¬ p false 2 6 := fun t => c782 h _x10 _x7 t _x20 _x16 _x17
  have h1 : ¬ p false 5 6 := fun t => c744 h _x10 _x7 _x12 _x16 _x20 t
  have h2 : ¬ p false 0 2 := fun t => c78 h _x4 t _x7 _x10 _x17 _x16
  have h3 : ¬ p false 0 5 := fun t => c140 h t _x4 _x16 _x12 _x7 _x10
  exact c1130 h _x1 h2 _x3 h3 _x11 h0 _x18 h1
theorem c9003 (_x42 : p true 5 6) (_x4 : p false 0 4) (_x36 : p true 2 6) (_x39 : p true 3 6) (_x32 : p true 1 6) (_x23 : p true 0 2) (_x10 : p false 1 5) (_x19 : p false 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 3 5 := fun t => c339 h _x26 _x23 _x36 _x32 _x29 t
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h0)
  have h2 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h2)
  have h4 : ¬ p true 1 2 := fun t => c313 h _x26 _x23 t _x29 _x39 _x42
  have h5 : ¬ p true 2 3 := fun t => c325 h _x26 _x23 t _x29 _x32 _x42
  have h6 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h4)
  have h7 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h5)
  have h8 : ¬ p false 3 6 := fun t => c750 h _x10 h6 h7 t h3 _x19
  have h9 : ¬ p false 1 6 := fun t => c746 h t h6 h7 h1 _x19 h3
  have h10 : ¬ p false 0 3 := fun t => c116 h _x4 t h7 h6 _x10 _x19
  have h11 : ¬ p false 0 1 := fun t => c24 h _x4 t h6 h7 h1 _x19
  have h12 : p true 0 3 := Classical.byContradiction (fun t => c3 h h10 t)
  have h13 : ¬ p false 3 4 := fun t => c9002 h t h11 h10 h9 h8 h7 h6 _x4 h1 _x10 h3
  have h14 : p true 3 4 := Classical.byContradiction (fun t => c16 h h13 t)
  have h15 : ¬ p true 1 4 := fun t => c221 h h12 _x23 _x36 _x32 t h14
  have h16 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h15)
  have h17 : ¬ p false 2 6 := fun t => c846 h _x10 h16 h3 t h7 h1
  have h18 : ¬ p false 5 6 := fun t => c748 h h16 h6 h7 h1 t h3
  have h19 : ¬ p false 0 5 := fun t => c130 h t _x4 h16 h6 h7 h1
  have h20 : ¬ p false 0 2 := fun t => c88 h _x4 t h7 h1 _x10 h16
  exact c1130 h h11 h20 h10 h19 h9 h17 h8 h18
theorem c9004 (_x25 : ¬ p true 0 4) (_x36 : p true 2 6) (_x27 : p true 0 6) (_x35 : ¬ p true 2 5) (_x39 : p true 3 6) (_x32 : p true 1 6) (_x23 : p true 0 2) (_x31 : ¬ p true 1 5) (_x19 : p false 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 3 5 := fun t => c339 h _x26 _x23 _x36 _x32 _x29 t
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h3 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h3)
  have h5 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h6 : ¬ p true 5 6 := fun t => c9003 h t h5 _x36 _x39 _x32 _x23 h2 _x19 _x26 _x29
  have h7 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h6)
  have h8 : ¬ p true 1 2 := fun t => c8998 h t h6 _x25 _x27 _x35 _x39 _x32 _x23 _x31 _x26 _x29
  have h9 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h8)
  have h10 : ¬ p false 0 1 := fun t => c388 h h5 t h9 h1 h7 h4
  have h11 : p true 0 1 := Classical.byContradiction (fun t => c1 h h10 t)
  have h12 : p true 1 4 := Classical.byContradiction (fun t => c6830 h _x35 _x25 _x36 h0 h11 t _x23 h6 _x27 _x29)
  have h13 : ¬ p true 2 4 := fun t => c211 h _x27 _x23 t h12 _x29 _x39
  have h14 : ¬ p true 3 4 := fun t => c173 h _x23 h11 h12 t _x39 _x36
  exact c1792 h _x25 h13 h14 h3 _x31 _x35 h0 h6
theorem c9005 (_x4 : p false 0 4) (_x7 : p false 1 2) (_x25 : p true 0 4) (_x36 : p true 2 6) (_x35 : ¬ p true 2 5) (_x39 : p true 3 6) (_x32 : p true 1 6) (_x23 : p true 0 2) (_x31 : ¬ p true 1 5) (_x19 : p false 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 3 4 := fun t => c219 h _x25 _x23 _x36 _x32 _x29 t
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h0)
  have h2 : ¬ p true 1 4 := fun t => c223 h _x25 _x23 _x36 _x39 _x29 t
  have h3 : ¬ p true 3 5 := fun t => c339 h _x26 _x23 _x36 _x32 _x29 t
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h3)
  have h5 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h6 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h7 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h8 : ¬ p true 5 6 := fun t => c9003 h t _x4 _x36 _x39 _x32 _x23 h6 _x19 _x26 _x29
  have h9 : ¬ p false 0 1 := fun t => c30 h _x4 t _x7 h5 h4 h1
  have h10 : p true 2 4 := Classical.byContradiction (fun t => c1787 h h2 t h0 h7 _x31 _x35 h3 h8)
  have h11 : p true 0 1 := Classical.byContradiction (fun t => c1 h h9 t)
  exact c163 h _x25 h11 _x29 _x39 _x36 h10
theorem c9006 (_x1 : ¬ p false 0 1) (_x7 : p false 1 2) (_x25 : p true 0 4) (_x36 : p true 2 6) (_x35 : ¬ p true 2 5) (_x39 : p true 3 6) (_x32 : p true 1 6) (_x23 : p true 0 2) (_x31 : ¬ p true 1 5) (_x19 : p false 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 0 4 := fun t => c9005 h t _x7 _x25 _x36 _x35 _x39 _x32 _x23 _x31 _x19 _x26 _x29
  have h1 : ¬ p true 3 4 := fun t => c219 h _x25 _x23 _x36 _x32 _x29 t
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h1)
  have h3 : ¬ p true 3 5 := fun t => c339 h _x26 _x23 _x36 _x32 _x29 t
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h3)
  have h5 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h6 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h6)
  have h8 : ¬ p false 1 6 := fun t => c766 h t _x7 h5 h4 h2 h7
  have h9 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h10 : ¬ p false 2 6 := fun t => c782 h h9 _x7 t h7 h2 h4
  have h11 : ¬ p true 1 4 := fun t => c223 h _x25 _x23 _x36 _x39 _x29 t
  have h12 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h11)
  have h13 : ¬ p false 3 6 := fun t => c768 h h12 _x7 h5 h4 t h7
  have h14 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h15 : ¬ p true 2 4 := fun t => c163 h _x25 h14 _x29 _x39 _x36 t
  have h16 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h15)
  have h17 : p true 5 6 := Classical.byContradiction (fun t => c1787 h h11 h15 h1 h6 _x31 _x35 h3 t)
  have h18 : ¬ p true 2 3 := fun t => c325 h _x26 _x23 t _x29 _x32 h17
  have h19 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h18)
  have h20 : ¬ p false 5 6 := fun t => c748 h h12 _x7 h19 h4 t h7
  have h21 : p false 0 2 := Classical.byContradiction (fun t => c8663 h h10 _x19 _x1 h2 h5 _x7 h4 t h12 h16 h19 h9)
  have h22 : ¬ p false 0 3 := fun t => c92 h t h21 h16 h12 h9 h4
  have h23 : ¬ p false 0 5 := fun t => c74 h t h21 _x7 h12 h2 h4
  exact c1120 h _x1 h22 h0 h23 h8 h10 h13 h20
theorem c9007 (_x7 : p false 1 2) (_x25 : p true 0 4) (_x36 : p true 2 6) (_x35 : ¬ p true 2 5) (_x39 : p true 3 6) (_x32 : p true 1 6) (_x23 : p true 0 2) (_x31 : ¬ p true 1 5) (_x19 : p false 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 3 4 := fun t => c219 h _x25 _x23 _x36 _x32 _x29 t
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h0)
  have h2 : ¬ p true 1 4 := fun t => c223 h _x25 _x23 _x36 _x39 _x29 t
  have h3 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h2)
  have h4 : ¬ p true 3 5 := fun t => c339 h _x26 _x23 _x36 _x32 _x29 t
  have h5 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h4)
  have h6 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h7 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h8 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h9 : ¬ p false 0 4 := fun t => c9005 h t _x7 _x25 _x36 _x35 _x39 _x32 _x23 _x31 _x19 _x26 _x29
  have h10 : p false 0 1 := Classical.byContradiction (fun t => c9006 h t _x7 _x25 _x36 _x35 _x39 _x32 _x23 _x31 _x19 _x26 _x29)
  have h11 : ¬ p false 0 2 := fun t => c52 h t h10 h3 h1 h5 h6
  have h12 : ¬ p false 0 3 := fun t => c32 h t h10 _x7 h6 _x19 h1
  have h13 : p true 0 3 := Classical.byContradiction (fun t => c3 h h12 t)
  have h14 : ¬ p true 2 4 := fun t => c233 h _x25 h13 _x29 _x32 _x36 t
  have h15 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h14)
  have h16 : p true 5 6 := Classical.byContradiction (fun t => c1787 h h2 h14 h0 h8 _x31 _x35 h4 t)
  have h17 : ¬ p false 0 5 := fun t => c26 h t h10 _x7 h15 h1 h5
  have h18 : ¬ p true 2 3 := fun t => c325 h _x26 _x23 t _x29 _x32 h16
  have h19 : ¬ p false 2 3 := fun t => c8668 h _x19 h12 h9 h17 h1 h6 _x7 h5 h11 h3 h15 t h7
  exact c12 h h19 h18
theorem c9008 (_x36 : p true 2 6) (_x27 : p true 0 6) (_x29 : p true 1 3) (_x35 : ¬ p true 2 5) (_x39 : p true 3 6) (_x32 : p true 1 6) (_x23 : p true 0 2) (_x31 : ¬ p true 1 5) (_x19 : p false 4 5) (_x26 : p true 0 5) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c9004 h t _x36 _x27 _x35 _x39 _x32 _x23 _x31 _x19 _x26 _x29)
  have h1 : ¬ p true 1 4 := fun t => c223 h h0 _x23 _x36 _x39 _x29 t
  have h2 : ¬ p false 1 2 := fun t => c9007 h t h0 _x36 _x35 _x39 _x32 _x23 _x31 _x19 _x26 _x29
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h h2 t)
  have h4 : ¬ p true 5 6 := fun t => c313 h _x26 _x23 h3 _x29 _x39 t
  have h5 : ¬ p true 2 4 := fun t => c255 h _x27 h0 t h3 _x29 _x39
  exact c8886 h h3 h1 _x35 h4 _x36 h5 _x27 _x31 _x26 _x29
theorem c9009 (_x27 : p true 0 6) (_x32 : p true 1 6) (_x31 : ¬ p true 1 5) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 2 5 := fun t => c8985 h t _x32 _x31 _x40 _x26 _x29
  have h1 : p true 3 6 := Classical.byContradiction (fun t => c8974 h t _x32 _x31 _x40 _x26 _x29)
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c8921 h t _x31 _x40 _x26 _x29)
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c9001 h t _x27 _x32 _x31 _x40 _x26 _x29)
  exact c9008 h h4 _x27 _x29 h0 h1 _x32 h2 _x31 h3 _x26
theorem c9010 (_x25 : p true 0 4) (_x36 : p true 2 6) (_x6 : p false 0 6) (_x35 : ¬ p true 2 5) (_x39 : p true 3 6) (_x32 : p true 1 6) (_x23 : p true 0 2) (_x31 : ¬ p true 1 5) (_x19 : p false 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 3 5 := fun t => c339 h _x26 _x23 _x36 _x32 _x29 t
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h0)
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h3 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h3)
  have h5 : ¬ p true 1 4 := fun t => c223 h _x25 _x23 _x36 _x39 _x29 t
  have h6 : ¬ p true 3 4 := fun t => c219 h _x25 _x23 _x36 _x32 _x29 t
  have h7 : ¬ p false 1 2 := fun t => c9007 h t _x25 _x36 _x35 _x39 _x32 _x23 _x31 _x19 _x26 _x29
  have h8 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h5)
  have h9 : p true 1 2 := Classical.byContradiction (fun t => c7 h h7 t)
  have h10 : ¬ p false 0 3 := fun t => c570 h _x6 t h1 h2 h8 h4
  have h11 : ¬ p true 5 6 := fun t => c313 h _x26 _x23 h9 _x29 _x39 t
  have h12 : p true 0 3 := Classical.byContradiction (fun t => c3 h h10 t)
  have h13 : p true 2 4 := Classical.byContradiction (fun t => c1787 h h5 t h6 h3 _x31 _x35 h0 h11)
  exact c233 h _x25 h12 _x29 _x32 _x36 h13
theorem c9011 (_x30 : ¬ p true 1 4) (_x7 : ¬ p false 1 2) (_x42 : ¬ p true 5 6) (_x25 : ¬ p true 0 4) (_x38 : ¬ p true 3 5) (_x6 : p false 0 6) (_x35 : ¬ p true 2 5) (_x39 : p true 3 6) (_x32 : p true 1 6) (_x23 : p true 0 2) (_x31 : ¬ p true 1 5) (_x41 : ¬ p true 4 6) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h4 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h6 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h7 : p true 3 4 := Classical.byContradiction (fun t => c1797 h _x25 _x30 t _x41 _x31 _x35 _x38 _x42)
  have h8 : p true 2 4 := Classical.byContradiction (fun t => c1802 h _x25 _x30 t _x41 _x31 _x35 _x38 _x42)
  have h9 : ¬ p false 0 2 := fun t => c450 h _x6 t h3 h4 h6 h5
  have h10 : ¬ p false 0 3 := fun t => c570 h _x6 t h2 h4 h6 h5
  have h11 : ¬ p false 2 6 := fun t => c470 h _x6 h1 h6 h4 h3 t
  have h12 : ¬ p false 3 6 := fun t => c590 h _x6 h1 h6 h4 h2 t
  have h13 : ¬ p false 1 3 := fun t => c586 h _x6 h1 h6 t h2 h0
  have h14 : ¬ p true 0 1 := fun t => c185 h _x23 t _x32 _x39 h7 h8
  have h15 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h14)
  have h16 : ¬ p false 3 4 := fun t => c526 h _x6 h15 h4 h2 t h5
  have h17 : ¬ p false 2 4 := fun t => c406 h _x6 h15 h4 h3 t h5
  exact c1430 h h9 _x7 h17 h11 h10 h13 h16 h12
theorem c9012 (_x34 : p true 2 4) (_x30 : p true 1 4) (_x21 : p false 5 6) (_x25 : ¬ p true 0 4) (_x38 : ¬ p true 3 5) (_x27 : ¬ p true 0 6) (_x35 : ¬ p true 2 5) (_x39 : p true 3 6) (_x32 : p true 1 6) (_x23 : p true 0 2) (_x31 : ¬ p true 1 5) (_x40 : ¬ p true 4 5) (_x20 : p false 4 6) : False := by
  have h0 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h4 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h6 : ¬ p true 0 3 := fun t => c213 h t _x23 _x34 _x30 _x32 _x39
  have h7 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h6)
  have h8 : p true 0 1 := Classical.byContradiction (fun t => c1096 h t h6 _x25 _x27 _x31 _x35 _x38 _x40)
  have h9 : ¬ p false 1 3 := fun t => c554 h h2 h7 t h4 h5 _x20
  have h10 : ¬ p false 1 4 := fun t => c570 h h2 h7 h1 h4 t _x20
  have h11 : ¬ p false 2 4 := fun t => c690 h h2 h7 h1 h3 t _x20
  have h12 : ¬ p false 2 3 := fun t => c676 h h0 h7 t h3 _x21 _x20
  have h13 : ¬ p true 3 4 := fun t => c185 h _x23 h8 _x32 _x39 t _x34
  have h14 : ¬ p false 3 4 := fun t => c7363 h t h9 h4 h12 _x20 h5 _x21 h3 h7 h11 h2 h10
  exact c16 h h14 h13
theorem c9013 (_x30 : p true 1 4) (_x42 : ¬ p true 5 6) (_x25 : ¬ p true 0 4) (_x38 : ¬ p true 3 5) (_x36 : p true 2 6) (_x27 : ¬ p true 0 6) (_x35 : ¬ p true 2 5) (_x39 : p true 3 6) (_x32 : p true 1 6) (_x23 : p true 0 2) (_x31 : ¬ p true 1 5) (_x40 : ¬ p true 4 5) (_x41 : ¬ p true 4 6) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h5 : ¬ p true 2 4 := fun t => c9012 h t _x30 h0 _x25 _x38 _x27 _x35 _x39 _x32 _x23 _x31 _x40 h4
  have h6 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h5)
  have h7 : p true 3 4 := Classical.byContradiction (fun t => c1792 h _x25 h5 t _x41 _x31 _x35 _x38 _x42)
  have h8 : ¬ p false 0 1 := fun t => c406 h h1 t h3 h2 h6 h4
  have h9 : ¬ p true 0 1 := fun t => c173 h _x23 t _x30 h7 _x39 _x36
  exact c1 h h8 h9
theorem c9014 (_x36 : p true 2 6) (_x32 : p true 1 6) (_x31 : ¬ p true 1 5) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 6 := fun t => c9009 h t _x32 _x31 _x40 _x26 _x29
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h0)
  have h2 : ¬ p true 2 5 := fun t => c8985 h t _x32 _x31 _x40 _x26 _x29
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h2)
  have h4 : p true 3 6 := Classical.byContradiction (fun t => c8974 h t _x32 _x31 _x40 _x26 _x29)
  have h5 : p true 0 2 := Classical.byContradiction (fun t => c8921 h t _x31 _x40 _x26 _x29)
  have h6 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h7 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h8 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h9 : ¬ p true 3 5 := fun t => c339 h _x26 h5 _x36 _x32 _x29 t
  have h10 : ¬ p true 0 4 := fun t => c9010 h t _x36 h1 h2 h4 _x32 h5 _x31 h7 _x26 _x29
  have h11 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h10)
  have h12 : ¬ p true 5 6 := fun t => c9003 h t h11 _x36 h4 _x32 h5 h6 h7 _x26 _x29
  have h13 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h12)
  have h14 : ¬ p true 1 4 := fun t => c9013 h t h12 h10 h9 _x36 h0 h2 h4 _x32 h5 _x31 _x40 h8
  have h15 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h14)
  have h16 : p false 1 2 := Classical.byContradiction (fun t => c9011 h h14 t h12 h10 h9 h1 h2 h4 _x32 h5 _x31 h8)
  exact c466 h h1 h11 h15 h16 h3 h13
theorem c9015 (_x16 : p false 3 4) (_x17 : p false 3 5) (_x28 : p true 1 2) (_x3 : ¬ p false 0 3) (_x18 : p false 3 6) (_x15 : p false 2 6) (_x6 : p false 0 6) (_x14 : p false 2 5) (_x39 : p true 3 6) (_x32 : p true 1 6) (_x10 : p false 1 5) (_x20 : p false 4 6) : False := by
  have h0 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h1 : ¬ p false 0 4 := fun t => c718 h _x6 t _x16 _x17 _x14 _x15
  have h2 : ¬ p false 1 2 := fun t => c782 h _x10 t _x15 _x20 _x16 _x17
  have h3 : ¬ p false 1 4 := fun t => c840 h _x10 t _x16 _x18 _x15 _x14
  have h4 : ¬ p false 2 4 := fun t => c8930 h t h2 _x16 _x3 _x14 _x6 h3 _x17 _x18 _x10 _x20
  have h5 : p true 0 4 := Classical.byContradiction (fun t => c4 h h1 t)
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c13 h h4 t)
  exact c247 h h5 h0 _x39 _x32 _x28 h6
theorem c9016 (_x28 : p true 1 2) (_x3 : ¬ p false 0 3) (_x22 : p true 0 1) (_x18 : p false 3 6) (_x15 : p false 2 6) (_x6 : p false 0 6) (_x14 : p false 2 5) (_x39 : p true 3 6) (_x32 : p true 1 6) (_x23 : p true 0 2) (_x10 : p false 1 5) (_x20 : p false 4 6) (_x26 : p true 0 5) : False := by
  have h0 : ¬ p true 3 5 := fun t => c319 h _x26 _x23 _x28 _x32 _x39 t
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h0)
  have h2 : ¬ p false 3 4 := fun t => c9015 h t h1 _x28 _x3 _x18 _x15 _x6 _x14 _x39 _x32 _x10 _x20
  have h3 : p true 3 4 := Classical.byContradiction (fun t => c16 h h2 t)
  have h4 : ¬ p true 0 4 := fun t => c199 h t _x23 _x28 _x32 _x39 h3
  have h5 : ¬ p true 2 4 := fun t => c185 h _x23 _x22 _x32 _x39 h3 t
  have h6 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h4)
  have h7 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h5)
  exact c710 h _x6 h6 h7 _x14 h1 _x18
theorem c9017 (_x7 : p false 1 2) (_x1 : ¬ p false 0 1) (_x18 : p false 3 6) (_x15 : p false 2 6) (_x6 : p false 0 6) (_x14 : p false 2 5) (_x39 : p true 3 6) (_x32 : p true 1 6) (_x23 : p true 0 2) (_x10 : p false 1 5) (_x19 : p false 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h1)
  have h3 : ¬ p false 3 4 := fun t => c778 h _x10 _x7 _x15 _x18 t _x19
  have h4 : ¬ p false 0 4 := fun t => c482 h _x6 t _x19 _x10 _x7 _x15
  have h5 : ¬ p false 2 3 := fun t => c750 h _x10 _x7 t _x18 h2 _x19
  have h6 : ¬ p false 1 3 := fun t => c772 h t _x7 _x14 _x19 h2 _x18
  have h7 : p true 3 4 := Classical.byContradiction (fun t => c16 h h3 t)
  have h8 : p true 0 4 := Classical.byContradiction (fun t => c4 h h4 t)
  have h9 : p true 2 3 := Classical.byContradiction (fun t => c12 h h5 t)
  have h10 : ¬ p true 5 6 := fun t => c597 h _x26 h8 h7 _x29 _x32 t
  have h11 : ¬ p true 2 4 := fun t => c185 h _x23 h0 _x32 _x39 h7 t
  have h12 : ¬ p true 1 4 := fun t => c209 h h8 _x23 h9 _x39 _x32 t
  have h13 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h10)
  have h14 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h11)
  have h15 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h12)
  have h16 : p false 3 5 := Classical.byContradiction (fun t => c8444 h h15 h6 h3 h4 _x1 h5 _x6 t _x15 h13 h14 _x10)
  exact c832 h _x10 h15 h14 _x15 _x18 h16
theorem c9018 (_x1 : ¬ p false 0 1) (_x18 : p false 3 6) (_x15 : p false 2 6) (_x6 : p false 0 6) (_x14 : p false 2 5) (_x39 : p true 3 6) (_x32 : p true 1 6) (_x23 : p true 0 2) (_x10 : p false 1 5) (_x19 : p false 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h0)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : ¬ p false 1 2 := fun t => c9017 h t _x1 _x18 _x15 _x6 _x14 _x39 _x32 _x23 _x10 _x19 _x26 _x29
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h h3 t)
  have h5 : ¬ p true 3 5 := fun t => c319 h _x26 _x23 h4 _x32 _x39 t
  have h6 : p false 0 3 := Classical.byContradiction (fun t => c9016 h h4 t h2 _x18 _x15 _x6 _x14 _x39 _x32 _x23 _x10 h1 _x26)
  have h7 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h5)
  have h8 : ¬ p false 0 4 := fun t => c692 h t h6 h7 _x14 _x15 h1
  have h9 : ¬ p false 2 4 := fun t => c694 h _x6 h6 h7 _x19 t _x15
  have h10 : ¬ p false 2 3 := fun t => c674 h _x6 h6 t _x14 _x19 h1
  have h11 : p true 0 4 := Classical.byContradiction (fun t => c4 h h8 t)
  have h12 : p true 2 4 := Classical.byContradiction (fun t => c13 h h9 t)
  have h13 : p true 2 3 := Classical.byContradiction (fun t => c12 h h10 t)
  exact c183 h h11 h2 _x32 _x39 h13 h12
theorem c9019 (_x18 : p false 3 6) (_x15 : p false 2 6) (_x6 : p false 0 6) (_x14 : p false 2 5) (_x39 : p true 3 6) (_x32 : p true 1 6) (_x23 : p true 0 2) (_x10 : p false 1 5) (_x19 : p false 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h0)
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c9018 h t _x18 _x15 _x6 _x14 _x39 _x32 _x23 _x10 _x19 _x26 _x29)
  have h3 : ¬ p false 0 4 := fun t => c408 h t h2 _x10 _x14 _x15 h1
  have h4 : ¬ p false 2 4 := fun t => c410 h _x6 h2 _x10 _x19 t _x15
  have h5 : ¬ p false 1 2 := fun t => c386 h _x6 h2 t _x14 _x19 h1
  have h6 : ¬ p false 0 3 := fun t => c532 h t h2 _x10 _x19 h1 _x18
  have h7 : p true 0 4 := Classical.byContradiction (fun t => c4 h h3 t)
  have h8 : p true 2 4 := Classical.byContradiction (fun t => c13 h h4 t)
  have h9 : p true 1 2 := Classical.byContradiction (fun t => c7 h h5 t)
  have h10 : p true 0 3 := Classical.byContradiction (fun t => c3 h h6 t)
  exact c247 h h7 h10 _x39 _x32 h9 h8
theorem c9020 (_x25 : ¬ p true 0 4) (_x42 : ¬ p true 5 6) (_x38 : ¬ p true 3 5) (_x3 : ¬ p false 0 3) (_x15 : p false 2 6) (_x27 : ¬ p true 0 6) (_x35 : ¬ p true 2 5) (_x39 : p true 3 6) (_x32 : p true 1 6) (_x23 : p true 0 2) (_x31 : ¬ p true 1 5) (_x40 : ¬ p true 4 5) (_x41 : ¬ p true 4 6) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h4 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h7 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h8 : ¬ p false 1 2 := fun t => c482 h h2 h7 h5 h4 t _x15
  have h9 : ¬ p false 2 4 := fun t => c8493 h _x15 _x3 h5 h1 h2 h7 h3 t h4
  have h10 : p true 1 4 := Classical.byContradiction (fun t => c9011 h t h8 _x42 _x25 _x38 h2 _x35 _x39 _x32 _x23 _x31 _x41)
  have h11 : p true 2 4 := Classical.byContradiction (fun t => c13 h h9 t)
  exact c9012 h h11 h10 h0 _x25 _x38 _x27 _x35 _x39 _x32 _x23 _x31 _x40 h6
theorem c9021 (_x28 : p true 1 2) (_x3 : ¬ p false 0 3) (_x32 : p true 1 6) (_x31 : ¬ p true 1 5) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h1 : ¬ p true 2 6 := fun t => c9014 h t _x32 _x31 _x40 _x26 _x29
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h1)
  have h3 : ¬ p true 0 6 := fun t => c9009 h t _x32 _x31 _x40 _x26 _x29
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h3)
  have h5 : ¬ p true 2 5 := fun t => c8985 h t _x32 _x31 _x40 _x26 _x29
  have h6 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h5)
  have h7 : p true 3 6 := Classical.byContradiction (fun t => c8974 h t _x32 _x31 _x40 _x26 _x29)
  have h8 : p true 0 2 := Classical.byContradiction (fun t => c8921 h t _x31 _x40 _x26 _x29)
  have h9 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h10 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h11 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h12 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h11)
  have h13 : ¬ p true 3 5 := fun t => c319 h _x26 h8 _x28 _x32 h7 t
  have h14 : ¬ p true 5 6 := fun t => c313 h _x26 h8 _x28 _x29 h7 t
  have h15 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h13)
  have h16 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h14)
  have h17 : p true 0 4 := Classical.byContradiction (fun t => c9020 h t h14 h13 _x3 h2 h3 h5 h7 _x32 h8 _x31 _x40 h11)
  have h18 : ¬ p true 2 4 := fun t => c247 h h17 h0 h7 _x32 _x28 t
  have h19 : ¬ p true 3 4 := fun t => c199 h h17 h8 _x28 _x32 h7 t
  have h20 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h18)
  have h21 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h19)
  have h22 : p true 1 4 := Classical.byContradiction (fun t => c1787 h t h18 h19 h11 _x31 h5 h13 h14)
  have h23 : ¬ p false 1 6 := fun t => c856 h t h9 h15 h21 h20 h2
  have h24 : ¬ p false 0 4 := fun t => c8493 h h2 _x3 h10 h15 h4 t h6 h20 h9
  have h25 : ¬ p false 0 5 := fun t => c736 h h4 t h15 h21 h20 h2
  have h26 : ¬ p false 1 3 := fun t => c804 h h9 t h21 h20 h2 h16
  have h27 : ¬ p false 0 2 := fun t => c646 h h4 t h6 h15 h21 h12
  have h28 : ¬ p false 1 2 := fun t => c782 h h9 t h2 h12 h21 h15
  have h29 : ¬ p true 2 3 := fun t => c209 h h17 h8 t h7 _x32 h22
  have h30 : p false 1 4 := Classical.byContradiction (fun t => c885 h h27 _x3 h24 h25 h28 h26 t h23)
  have h31 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h29)
  have h32 : ¬ p false 0 1 := fun t => c406 h h4 t h9 h6 h20 h12
  exact c8656 h h2 _x3 h25 h32 h21 h15 h27 h30 h20 h31 h9
theorem c9022 (_x16 : p false 3 4) (_x5 : ¬ p false 0 5) (_x12 : ¬ p false 2 3) (_x1 : ¬ p false 0 1) (_x2 : ¬ p false 0 2) (_x4 : ¬ p false 0 4) (_x7 : p false 1 2) (_x18 : ¬ p false 3 6) (_x15 : p false 2 6) (_x14 : p false 2 5) (_x10 : p false 1 5) (_x20 : p false 4 6) : False := by
  have h0 : ¬ p false 3 5 := fun t => c782 h _x10 _x7 _x15 _x20 _x16 t
  have h1 : ¬ p false 1 3 := fun t => c808 h _x10 t _x16 _x20 _x15 _x14
  exact c984 h _x1 _x2 _x4 _x5 h1 _x12 h0 _x18
theorem c9023 (_x38 : p true 3 5) (_x7 : p false 1 2) (_x24 : p true 0 3) (_x36 : ¬ p true 2 6) (_x6 : p false 0 6) (_x35 : ¬ p true 2 5) (_x39 : p true 3 6) (_x32 : p true 1 6) (_x23 : p true 0 2) (_x10 : p false 1 5) (_x19 : p false 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h1 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h1)
  have h3 : ¬ p false 0 1 := fun t => c386 h _x6 t _x7 h0 _x19 h2
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h h3 t)
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h6 : ¬ p false 0 4 := fun t => c482 h _x6 t _x19 _x10 _x7 h5
  have h7 : p true 0 4 := Classical.byContradiction (fun t => c4 h h6 t)
  have h8 : ¬ p false 0 2 := fun t => c434 h _x6 t _x7 _x10 _x19 h2
  have h9 : ¬ p false 3 6 := fun t => c9019 h t h5 _x6 h0 _x39 _x32 _x23 _x10 _x19 _x26 _x29
  have h10 : ¬ p false 2 3 := fun t => c5792 h t _x29 _x38 _x23
  have h11 : ¬ p true 1 4 := fun t => c593 h _x26 h7 t _x32 _x39 _x38
  have h12 : p true 2 3 := Classical.byContradiction (fun t => c12 h h10 t)
  have h13 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h11)
  have h14 : ¬ p true 5 6 := fun t => c5637 h _x32 _x35 t h11 h7 _x36 h4 _x24 _x29 _x23 _x38
  have h15 : ¬ p true 2 4 := fun t => c183 h h7 h4 _x32 _x39 h12 t
  have h16 : ¬ p false 0 5 := fun t => c494 h _x6 t h0 _x7 h13 h2
  have h17 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h14)
  have h18 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h15)
  have h19 : ¬ p false 3 4 := fun t => c9022 h t h16 h10 h3 h8 h6 _x7 h9 h5 h0 _x10 h2
  have h20 : p false 1 3 := Classical.byContradiction (fun t => c8988 h h10 h13 h2 h9 h17 h18 t h19 _x7 h5 h0 _x10 _x19)
  have h21 : p false 3 5 := Classical.byContradiction (fun t => c982 h h3 h8 h6 h16 h10 h19 t h9)
  exact c816 h h13 h20 h21 h17 h5 h18
theorem c9024 (_x3 : ¬ p false 0 3) (_x32 : p true 1 6) (_x31 : ¬ p true 1 5) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c8921 h t _x31 _x40 _x26 _x29)
  have h3 : p true 3 6 := Classical.byContradiction (fun t => c8974 h t _x32 _x31 _x40 _x26 _x29)
  have h4 : ¬ p true 2 5 := fun t => c8985 h t _x32 _x31 _x40 _x26 _x29
  have h5 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h4)
  have h6 : ¬ p true 0 6 := fun t => c9009 h t _x32 _x31 _x40 _x26 _x29
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h6)
  have h8 : ¬ p true 2 6 := fun t => c9014 h t _x32 _x31 _x40 _x26 _x29
  have h9 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h8)
  have h10 : ¬ p false 3 6 := fun t => c9019 h t h9 h7 h5 h3 _x32 h2 h1 h0 _x26 _x29
  have h11 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h12 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h11)
  have h13 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h14 : ¬ p true 1 2 := fun t => c9021 h t _x3 _x32 _x31 _x40 _x26 _x29
  have h15 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h14)
  have h16 : ¬ p false 0 4 := fun t => c482 h h7 t h0 h1 h15 h9
  have h17 : ¬ p false 0 2 := fun t => c434 h h7 t h15 h1 h0 h12
  have h18 : ¬ p false 0 1 := fun t => c386 h h7 t h15 h5 h0 h12
  have h19 : p true 0 4 := Classical.byContradiction (fun t => c4 h h16 t)
  have h20 : p true 0 1 := Classical.byContradiction (fun t => c1 h h18 t)
  have h21 : ¬ p true 3 5 := fun t => c9023 h t h15 h13 h8 h7 h4 h3 _x32 h2 h1 h0 _x26 _x29
  have h22 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h21)
  have h23 : ¬ p false 3 4 := fun t => c782 h h1 h15 h9 h12 t h22
  have h24 : ¬ p false 1 3 := fun t => c784 h t h15 h9 h12 h0 h22
  have h25 : p true 3 4 := Classical.byContradiction (fun t => c16 h h23 t)
  have h26 : ¬ p true 5 6 := fun t => c597 h _x26 h19 h25 _x29 _x32 t
  have h27 : ¬ p true 2 4 := fun t => c185 h h2 h20 _x32 h3 h25 t
  have h28 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h26)
  have h29 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h27)
  have h30 : p true 2 3 := Classical.byContradiction (fun t => c1537 h h14 t h27 h8 _x31 h21 _x40 h26)
  have h31 : ¬ p false 0 5 := fun t => c490 h h7 t h1 h15 h29 h12
  have h32 : ¬ p true 1 4 := fun t => c209 h h19 h2 h30 h3 _x32 t
  have h33 : p false 2 3 := Classical.byContradiction (fun t => c985 h h18 h17 h16 h31 h24 t h23 h10)
  have h34 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h32)
  exact c748 h h34 h15 h33 h22 h28 h12
theorem c9025 (_x28 : p true 1 2) (_x37 : p true 3 4) (_x3 : p false 0 3) (_x15 : p false 2 6) (_x14 : p false 2 5) (_x39 : p true 3 6) (_x32 : p true 1 6) (_x23 : p true 0 2) (_x20 : p false 4 6) (_x26 : p true 0 5) : False := by
  have h0 : ¬ p true 3 5 := fun t => c319 h _x26 _x23 _x28 _x32 _x39 t
  have h1 : ¬ p true 0 4 := fun t => c199 h t _x23 _x28 _x32 _x39 _x37
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h0)
  have h3 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h1)
  exact c692 h h3 _x3 h2 _x14 _x15 _x20
theorem c9026 (_x32 : p true 1 6) (_x31 : ¬ p true 1 5) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c8921 h t _x31 _x40 _x26 _x29)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h3 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h3)
  have h5 : p true 3 6 := Classical.byContradiction (fun t => c8974 h t _x32 _x31 _x40 _x26 _x29)
  have h6 : ¬ p true 2 5 := fun t => c8985 h t _x32 _x31 _x40 _x26 _x29
  have h7 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h6)
  have h8 : ¬ p true 0 6 := fun t => c9009 h t _x32 _x31 _x40 _x26 _x29
  have h9 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h8)
  have h10 : ¬ p true 2 6 := fun t => c9014 h t _x32 _x31 _x40 _x26 _x29
  have h11 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h10)
  have h12 : ¬ p false 3 6 := fun t => c9019 h t h11 h9 h7 h5 _x32 h0 h1 h2 _x26 _x29
  have h13 : p false 0 3 := Classical.byContradiction (fun t => c9024 h t _x32 _x31 _x40 _x26 _x29)
  have h14 : ¬ p false 1 3 := fun t => c554 h h9 h13 t h1 h2 h4
  have h15 : ¬ p false 3 4 := fun t => c686 h h9 h13 t h2 h7 h11
  have h16 : ¬ p false 2 3 := fun t => c674 h h9 h13 t h7 h2 h4
  have h17 : p true 3 4 := Classical.byContradiction (fun t => c16 h h15 t)
  have h18 : ¬ p true 1 2 := fun t => c9025 h t h17 h13 h11 h7 h5 _x32 h0 h4 _x26
  have h19 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h18)
  have h20 : ¬ p false 0 4 := fun t => c482 h h9 t h2 h1 h19 h11
  have h21 : ¬ p false 0 1 := fun t => c386 h h9 t h19 h7 h2 h4
  have h22 : ¬ p false 3 5 := fun t => c362 h h9 h13 t h1 h19 h11
  have h23 : p false 0 5 := Classical.byContradiction (fun t => c5794 h h14 h21 h20 h15 h12 t h2 h19 h1 h4 h16)
  have h24 : ¬ p false 1 4 := fun t => c494 h h9 h23 h7 h19 t h4
  exact c7935 h h3 _x40 h0 h23 h5 _x29 h24 h22
theorem c9027 (_x37 : ¬ p true 3 4) (_x36 : ¬ p true 2 6) (_x25 : ¬ p true 0 4) (_x39 : ¬ p true 3 6) (_x33 : p true 2 3) (_x38 : p true 3 5) (_x22 : p true 0 1) (_x28 : p true 1 2) (_x24 : p true 0 3) (_x35 : p true 2 5) (_x32 : ¬ p true 1 6) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 4 := Classical.byContradiction (fun t => c7790 h _x22 _x40 _x38 _x33 _x37 _x25 _x35 _x26 _x24 t _x28 _x29)
  have h1 : ¬ p true 1 4 := fun t => c111 h _x26 _x24 _x29 t h0 _x35
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c1851 h _x25 h1 _x37 _x40 t _x32 _x36 _x39)
  have h3 : p true 5 6 := Classical.byContradiction (fun t => c1847 h _x25 h1 _x37 _x40 _x32 _x36 _x39 t)
  exact c347 h h2 _x24 _x29 _x28 _x35 h3
theorem c9028 (_x36 : ¬ p true 2 6) (_x25 : ¬ p true 0 4) (_x29 : p true 1 3) (_x39 : ¬ p true 3 6) (_x33 : p true 2 3) (_x38 : p true 3 5) (_x22 : p true 0 1) (_x28 : p true 1 2) (_x24 : p true 0 3) (_x35 : p true 2 5) (_x32 : ¬ p true 1 6) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) : False := by
  have h0 : p true 3 4 := Classical.byContradiction (fun t => c9027 h t _x36 _x25 _x39 _x33 _x38 _x22 _x28 _x24 _x35 _x32 _x40 _x26 _x29)
  have h1 : ¬ p true 2 4 := fun t => c39 h _x26 _x22 _x29 h0 t _x35
  have h2 : ¬ p true 1 4 := fun t => c123 h _x26 _x24 h0 t _x28 _x35
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c8241 h _x32 h2 t _x33 h1 _x22 _x39 _x36 _x28 _x25 _x26)
  have h4 : p true 5 6 := Classical.byContradiction (fun t => c1852 h _x25 h2 h1 _x40 _x32 _x36 _x39 t)
  exact c347 h h3 _x24 _x29 _x28 _x35 h4
theorem c9029 (_x37 : ¬ p true 3 4) (_x36 : p true 2 6) (_x25 : ¬ p true 0 4) (_x39 : ¬ p true 3 6) (_x38 : p true 3 5) (_x22 : p true 0 1) (_x28 : p true 1 2) (_x24 : p true 0 3) (_x35 : p true 2 5) (_x23 : p true 0 2) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 2 3 := fun t => c5792 h t _x29 _x38 _x23
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c12 h h0 t)
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c8172 h _x38 _x40 _x37 t _x36 _x23 _x22 _x39 _x35 _x25 _x26 _x29)
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c7790 h _x22 _x40 _x38 h1 _x37 _x25 _x35 _x26 _x24 t _x28 _x29)
  exact c91 h _x26 _x23 h3 h2 _x29 _x38
theorem c9030 (_x25 : ¬ p true 0 4) (_x39 : ¬ p true 3 6) (_x38 : p true 3 5) (_x22 : p true 0 1) (_x28 : p true 1 2) (_x24 : p true 0 3) (_x35 : p true 2 5) (_x31 : ¬ p true 1 5) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c8921 h t _x31 _x40 _x26 _x29)
  have h1 : ¬ p false 2 3 := fun t => c5792 h t _x29 _x38 h0
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c12 h h1 t)
  have h3 : ¬ p true 1 6 := fun t => c9026 h t _x31 _x40 _x26 _x29
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c9028 h t _x25 _x29 _x39 h2 _x38 _x22 _x28 _x24 _x35 h3 _x40 _x26)
  have h5 : ¬ p true 0 6 := fun t => c379 h t _x26 _x38 _x29 _x28 h4
  have h6 : ¬ p true 5 6 := fun t => c273 h _x24 _x22 _x28 h4 t _x38
  have h7 : p true 3 4 := Classical.byContradiction (fun t => c9029 h t h4 _x25 _x39 _x38 _x22 _x28 _x24 _x35 h0 _x40 _x26 _x29)
  have h8 : ¬ p true 2 4 := fun t => c39 h _x26 _x22 _x29 h7 t _x35
  have h9 : ¬ p true 1 4 := fun t => c123 h _x26 _x24 h7 t _x28 _x35
  exact c1854 h _x25 h9 h8 _x40 h5 h3 _x39 h6
theorem c9031 (_x36 : ¬ p true 2 6) (_x34 : ¬ p true 2 4) (_x30 : ¬ p true 1 4) (_x37 : ¬ p true 3 4) (_x39 : ¬ p true 3 6) (_x33 : p true 2 3) (_x38 : p true 3 5) (_x22 : p true 0 1) (_x28 : p true 1 2) (_x32 : ¬ p true 1 6) (_x40 : ¬ p true 4 5) : False := by
  have h0 : p true 5 6 := Classical.byContradiction (fun t => c1837 h _x30 _x34 _x37 _x40 _x32 _x36 _x39 t)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c1841 h _x30 _x34 _x37 _x40 t _x32 _x36 _x39)
  exact c263 h h1 _x22 _x28 _x33 _x38 h0
theorem c9032 (_x39 : ¬ p true 3 6) (_x38 : p true 3 5) (_x22 : p true 0 1) (_x28 : p true 1 2) (_x24 : p true 0 3) (_x35 : p true 2 5) (_x31 : ¬ p true 1 5) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c8921 h t _x31 _x40 _x26 _x29)
  have h1 : ¬ p false 2 3 := fun t => c5792 h t _x29 _x38 h0
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c12 h h1 t)
  have h3 : ¬ p true 1 6 := fun t => c9026 h t _x31 _x40 _x26 _x29
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c9030 h t _x39 _x38 _x22 _x28 _x24 _x35 _x31 _x40 _x26 _x29)
  have h5 : ¬ p true 3 4 := fun t => c139 h _x26 h4 t _x29 _x28 _x35
  have h6 : ¬ p true 1 4 := fun t => c133 h _x26 h4 t _x29 h2 _x35
  have h7 : ¬ p true 2 4 := fun t => c135 h _x26 h4 t _x28 _x29 _x38
  have h8 : p true 2 6 := Classical.byContradiction (fun t => c9031 h t h7 h6 h5 _x39 h2 _x38 _x22 _x28 h3 _x40)
  have h9 : ¬ p true 0 6 := fun t => c379 h t _x26 _x38 _x29 _x28 h8
  have h10 : ¬ p true 5 6 := fun t => c273 h _x24 _x22 _x28 h8 t _x38
  exact c1839 h h6 h7 h5 _x40 h9 h3 _x39 h10
theorem c9033 (_x37 : ¬ p true 3 4) (_x25 : ¬ p true 0 4) (_x36 : ¬ p true 2 6) (_x42 : ¬ p true 5 6) (_x27 : ¬ p true 0 6) (_x33 : p true 2 3) (_x38 : p true 3 5) (_x22 : p true 0 1) (_x28 : p true 1 2) (_x24 : p true 0 3) (_x35 : p true 2 5) (_x32 : ¬ p true 1 6) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 4 := Classical.byContradiction (fun t => c7790 h _x22 _x40 _x38 _x33 _x37 _x25 _x35 _x26 _x24 t _x28 _x29)
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c1850 h _x25 t _x37 _x40 _x27 _x32 _x36 _x42)
  exact c111 h _x26 _x24 _x29 h1 h0 _x35
theorem c9034 (_x25 : ¬ p true 0 4) (_x36 : ¬ p true 2 6) (_x29 : p true 1 3) (_x42 : ¬ p true 5 6) (_x27 : ¬ p true 0 6) (_x33 : p true 2 3) (_x38 : p true 3 5) (_x22 : p true 0 1) (_x28 : p true 1 2) (_x24 : p true 0 3) (_x35 : p true 2 5) (_x32 : ¬ p true 1 6) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) : False := by
  have h0 : p true 3 4 := Classical.byContradiction (fun t => c9033 h t _x25 _x36 _x42 _x27 _x33 _x38 _x22 _x28 _x24 _x35 _x32 _x40 _x26 _x29)
  have h1 : ¬ p true 2 4 := fun t => c39 h _x26 _x22 _x29 h0 t _x35
  have h2 : ¬ p true 1 4 := fun t => c123 h _x26 _x24 h0 t _x28 _x35
  exact c1855 h _x25 h2 h1 _x40 _x27 _x32 _x36 _x42
theorem c9035 (_x36 : ¬ p true 2 6) (_x42 : ¬ p true 5 6) (_x29 : p true 1 3) (_x26 : p true 0 5) (_x27 : ¬ p true 0 6) (_x33 : p true 2 3) (_x38 : p true 3 5) (_x22 : p true 0 1) (_x28 : p true 1 2) (_x24 : p true 0 3) (_x35 : p true 2 5) (_x32 : ¬ p true 1 6) (_x40 : ¬ p true 4 5) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c9034 h t _x36 _x29 _x42 _x27 _x33 _x38 _x22 _x28 _x24 _x35 _x32 _x40 _x26)
  have h1 : ¬ p true 3 4 := fun t => c139 h _x26 h0 t _x29 _x28 _x35
  have h2 : ¬ p true 1 4 := fun t => c133 h _x26 h0 t _x29 _x33 _x35
  have h3 : ¬ p true 2 4 := fun t => c135 h _x26 h0 t _x28 _x29 _x38
  exact c1840 h h2 h3 h1 _x40 _x27 _x32 _x36 _x42
theorem c9036 (_x38 : p true 3 5) (_x22 : p true 0 1) (_x28 : p true 1 2) (_x24 : p true 0 3) (_x35 : p true 2 5) (_x31 : ¬ p true 1 5) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 1 6 := fun t => c9026 h t _x31 _x40 _x26 _x29
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c8921 h t _x31 _x40 _x26 _x29)
  have h2 : ¬ p false 2 3 := fun t => c5792 h t _x29 _x38 h1
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c12 h h2 t)
  have h4 : p true 3 6 := Classical.byContradiction (fun t => c9032 h t _x38 _x22 _x28 _x24 _x35 _x31 _x40 _x26 _x29)
  have h5 : ¬ p true 0 6 := fun t => c375 h t _x26 _x35 _x28 _x29 h4
  have h6 : ¬ p true 5 6 := fun t => c313 h _x26 h1 _x28 _x29 h4 t
  have h7 : ¬ p true 2 6 := fun t => c283 h _x26 _x22 _x29 h4 t _x35
  exact c9035 h h7 h6 _x29 _x26 h5 h3 _x38 _x22 _x28 _x24 _x35 h0 _x40
theorem c9037 (_x4 : p false 0 4) (_x18 : p false 3 6) (_x6 : p false 0 6) (_x17 : p false 3 5) (_x28 : p true 1 2) (_x24 : p true 0 3) (_x35 : p true 2 5) (_x11 : p false 1 6) (_x10 : p false 1 5) (_x26 : p true 0 5) : False := by
  have h0 : ¬ p false 3 4 := fun t => c598 h _x6 _x4 t _x17 _x10 _x11
  have h1 : ¬ p false 1 4 := fun t => c590 h _x6 _x4 t _x10 _x17 _x18
  have h2 : p true 3 4 := Classical.byContradiction (fun t => c16 h h0 t)
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c9 h h1 t)
  exact c123 h _x26 _x24 h2 h3 _x28 _x35
theorem c9038 (_x18 : p false 3 6) (_x6 : p false 0 6) (_x17 : p false 3 5) (_x1 : ¬ p false 0 1) (_x28 : p true 1 2) (_x3 : ¬ p false 0 3) (_x14 : ¬ p false 2 5) (_x15 : p false 2 6) (_x11 : p false 1 6) (_x10 : p false 1 5) (_x19 : p false 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : ¬ p false 0 4 := fun t => c9037 h t _x18 _x6 _x17 _x28 h0 h1 _x11 _x10 _x26
  have h3 : p true 0 4 := Classical.byContradiction (fun t => c4 h h2 t)
  have h4 : ¬ p true 3 4 := fun t => c139 h _x26 h3 t _x29 _x28 h1
  have h5 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h4)
  have h6 : ¬ p false 1 2 := fun t => c778 h _x10 t _x15 _x18 h5 _x19
  have h7 : ¬ p false 2 3 := fun t => c860 h _x11 _x10 _x19 h5 t _x15
  have h8 : ¬ p false 2 4 := fun t => c856 h _x11 _x10 _x17 h5 t _x15
  have h9 : p true 2 3 := Classical.byContradiction (fun t => c12 h h7 t)
  have h10 : p false 0 5 := Classical.byContradiction (fun t => c936 h _x1 _x3 h2 t h6 h7 h8 _x14)
  have h11 : ¬ p true 1 4 := fun t => c133 h _x26 h3 t _x29 h9 h1
  have h12 : ¬ p false 1 4 := fun t => c612 h _x6 h10 _x10 t h5 _x18
  exact c9 h h12 h11
theorem c9039 (_x25 : ¬ p true 0 4) (_x36 : ¬ p true 2 6) (_x42 : ¬ p true 5 6) (_x27 : ¬ p true 0 6) (_x6 : p false 0 6) (_x22 : p true 0 1) (_x28 : p true 1 2) (_x24 : p true 0 3) (_x35 : p true 2 5) (_x31 : ¬ p true 1 5) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 3 5 := fun t => c9036 h t _x22 _x28 _x24 _x35 _x31 _x40 _x26 _x29
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h0)
  have h2 : ¬ p true 1 6 := fun t => c9026 h t _x31 _x40 _x26 _x29
  have h3 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h2)
  have h4 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h5 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h6 : ¬ p false 3 4 := fun t => c598 h _x6 h5 t h1 h4 h3
  have h7 : p true 3 4 := Classical.byContradiction (fun t => c16 h h6 t)
  have h8 : ¬ p true 2 4 := fun t => c39 h _x26 _x22 _x29 h7 t _x35
  have h9 : ¬ p true 1 4 := fun t => c123 h _x26 _x24 h7 t _x28 _x35
  exact c1855 h _x25 h9 h8 _x40 _x27 h2 _x36 _x42
theorem c9040 (_x6 : p false 0 6) (_x1 : ¬ p false 0 1) (_x28 : p true 1 2) (_x3 : ¬ p false 0 3) (_x14 : ¬ p false 2 5) (_x15 : p false 2 6) (_x31 : ¬ p true 1 5) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : ¬ p true 3 5 := fun t => c9036 h t h2 _x28 h1 h0 _x31 _x40 _x26 _x29
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h3)
  have h5 : ¬ p true 1 6 := fun t => c9026 h t _x31 _x40 _x26 _x29
  have h6 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h5)
  have h7 : p true 0 2 := Classical.byContradiction (fun t => c8921 h t _x31 _x40 _x26 _x29)
  have h8 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h9 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h10 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h11 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h10)
  have h12 : ¬ p false 3 6 := fun t => c9038 h t _x6 h4 _x1 _x28 _x3 _x14 _x15 h6 h8 h9 _x26 _x29
  have h13 : p true 3 6 := Classical.byContradiction (fun t => c18 h h12 t)
  have h14 : ¬ p true 0 6 := fun t => c375 h t _x26 h0 _x28 _x29 h13
  have h15 : ¬ p true 5 6 := fun t => c313 h _x26 h7 _x28 _x29 h13 t
  have h16 : ¬ p true 2 6 := fun t => c283 h _x26 h2 _x29 h13 t h0
  have h17 : p true 0 4 := Classical.byContradiction (fun t => c9039 h t h16 h15 h14 _x6 h2 _x28 h1 h0 _x31 _x40 _x26 _x29)
  have h18 : ¬ p true 3 4 := fun t => c139 h _x26 h17 t _x29 _x28 h0
  have h19 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h18)
  have h20 : ¬ p false 2 3 := fun t => c860 h h6 h8 h9 h19 t _x15
  have h21 : ¬ p false 1 2 := fun t => c782 h h8 t _x15 h11 h19 h4
  have h22 : ¬ p false 2 4 := fun t => c856 h h6 h8 h4 h19 t _x15
  have h23 : ¬ p false 0 4 := fun t => c598 h _x6 t h19 h4 h8 h6
  have h24 : p true 2 3 := Classical.byContradiction (fun t => c12 h h20 t)
  have h25 : p false 0 5 := Classical.byContradiction (fun t => c936 h _x1 _x3 h23 t h21 h20 h22 _x14)
  have h26 : ¬ p true 1 4 := fun t => c133 h _x26 h17 t _x29 h24 h0
  have h27 : ¬ p false 1 4 := fun t => c616 h _x6 h25 h4 h19 t h6
  exact c9 h h27 h26
theorem c9041 (_x37 : ¬ p true 3 4) (_x36 : ¬ p true 2 6) (_x25 : ¬ p true 0 4) (_x42 : ¬ p true 5 6) (_x39 : ¬ p true 3 6) (_x24 : p true 0 3) (_x35 : p true 2 5) (_x32 : ¬ p true 1 6) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 4 := Classical.byContradiction (fun t => c1842 h _x25 t _x37 _x40 _x32 _x36 _x39 _x42)
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c1847 h _x25 t _x37 _x40 _x32 _x36 _x39 _x42)
  exact c111 h _x26 _x24 _x29 h1 h0 _x35
theorem c9042 (_x36 : ¬ p true 2 6) (_x25 : ¬ p true 0 4) (_x42 : ¬ p true 5 6) (_x39 : ¬ p true 3 6) (_x22 : p true 0 1) (_x28 : p true 1 2) (_x24 : p true 0 3) (_x35 : p true 2 5) (_x15 : p false 2 6) (_x31 : ¬ p true 1 5) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 3 5 := fun t => c9036 h t _x22 _x28 _x24 _x35 _x31 _x40 _x26 _x29
  have h1 : ¬ p true 1 6 := fun t => c9026 h t _x31 _x40 _x26 _x29
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c8921 h t _x31 _x40 _x26 _x29)
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h4 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h5 : p true 3 4 := Classical.byContradiction (fun t => c9041 h t _x36 _x25 _x42 _x39 _x24 _x35 h1 _x40 _x26 _x29)
  have h6 : ¬ p true 2 4 := fun t => c6781 h h0 h1 h4 _x39 _x36 t _x22 _x40 _x31 h5 _x29
  have h7 : ¬ p true 1 4 := fun t => c123 h _x26 _x24 h5 t _x28 _x35
  exact c8462 h _x39 h7 _x36 _x15 _x25 _x42 h2 h1 h5 h6 h3 _x29
theorem c9043 (_x16 : p false 3 4) (_x4 : p false 0 4) (_x18 : p false 3 6) (_x6 : ¬ p false 0 6) (_x17 : p false 3 5) (_x1 : ¬ p false 0 1) (_x3 : ¬ p false 0 3) (_x14 : ¬ p false 2 5) (_x15 : p false 2 6) (_x11 : p false 1 6) (_x10 : p false 1 5) (_x19 : p false 4 5) : False := by
  have h0 : ¬ p false 1 2 := fun t => c778 h _x10 t _x15 _x18 _x16 _x19
  have h1 : ¬ p false 2 3 := fun t => c860 h _x11 _x10 _x19 _x16 t _x15
  have h2 : ¬ p false 2 4 := fun t => c856 h _x11 _x10 _x17 _x16 t _x15
  have h3 : ¬ p false 0 5 := fun t => c600 h t _x4 _x16 _x18 _x11 _x10
  exact c926 h _x1 _x3 h3 _x6 h0 h1 h2 _x14
theorem c9044 (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) (_x28 : p true 1 2) (_x3 : ¬ p false 0 3) (_x14 : ¬ p false 2 5) (_x15 : p false 2 6) (_x31 : ¬ p true 1 5) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h2 : ¬ p false 0 6 := fun t => c9040 h t _x1 _x28 _x3 _x14 _x15 _x31 _x40 _x26 _x29
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c6 h h2 t)
  have h4 : ¬ p true 5 6 := fun t => c347 h h3 h1 _x29 _x28 h0 t
  have h5 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h4)
  have h6 : ¬ p true 3 6 := fun t => c375 h h3 _x26 h0 _x28 _x29 t
  have h7 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h6)
  have h8 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h9 : ¬ p true 3 5 := fun t => c9036 h t h8 _x28 h1 h0 _x31 _x40 _x26 _x29
  have h10 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h9)
  have h11 : ¬ p true 1 6 := fun t => c9026 h t _x31 _x40 _x26 _x29
  have h12 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h11)
  have h13 : p true 0 2 := Classical.byContradiction (fun t => c8921 h t _x31 _x40 _x26 _x29)
  have h14 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h15 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h16 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h17 : p true 2 6 := Classical.byContradiction (fun t => c9042 h t _x25 h4 h6 h8 _x28 h1 h0 _x15 _x31 _x40 _x26 _x29)
  have h18 : ¬ p false 3 4 := fun t => c9043 h t h16 h7 h2 h10 _x1 _x3 _x14 _x15 h12 h14 h15
  have h19 : p true 3 4 := Classical.byContradiction (fun t => c16 h h18 t)
  have h20 : p true 1 4 := Classical.byContradiction (fun t => c6832 h h19 h8 _x26 h0 _x25 h17 h9 t h13 h5 h3 _x29)
  exact c123 h _x26 h1 h19 h20 _x28 h0
theorem c9045 (_x1 : ¬ p false 0 1) (_x28 : p true 1 2) (_x3 : ¬ p false 0 3) (_x14 : ¬ p false 2 5) (_x15 : p false 2 6) (_x31 : ¬ p true 1 5) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : ¬ p true 1 6 := fun t => c9026 h t _x31 _x40 _x26 _x29
  have h3 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h2)
  have h4 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h7 : ¬ p true 3 5 := fun t => c9036 h t h6 _x28 h0 h1 _x31 _x40 _x26 _x29
  have h8 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h7)
  have h9 : ¬ p false 0 6 := fun t => c9040 h t _x1 _x28 _x3 _x14 _x15 _x31 _x40 _x26 _x29
  have h10 : p true 0 6 := Classical.byContradiction (fun t => c6 h h9 t)
  have h11 : ¬ p true 3 6 := fun t => c375 h h10 _x26 h1 _x28 _x29 t
  have h12 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h11)
  have h13 : p true 0 4 := Classical.byContradiction (fun t => c9044 h t _x1 _x28 _x3 _x14 _x15 _x31 _x40 _x26 _x29)
  have h14 : ¬ p true 3 4 := fun t => c139 h _x26 h13 t _x29 _x28 h1
  have h15 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h14)
  have h16 : ¬ p false 1 2 := fun t => c778 h h4 t _x15 h12 h15 h5
  have h17 : ¬ p false 2 3 := fun t => c860 h h3 h4 h5 h15 t _x15
  have h18 : ¬ p false 2 4 := fun t => c856 h h3 h4 h8 h15 t _x15
  have h19 : ¬ p false 0 4 := fun t => c9043 h h15 t h12 h9 h8 _x1 _x3 _x14 _x15 h3 h4 h5
  exact c931 h _x1 _x3 h19 h9 h16 h17 h18 _x14
theorem c9046 (_x18 : p false 3 6) (_x16 : p false 3 4) (_x4 : p false 0 4) (_x1 : p false 0 1) (_x10 : p false 1 5) (_x19 : p false 4 5) (_x20 : p false 4 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 3 5 := fun t => c528 h _x4 _x1 _x10 t _x18 _x20
  have h1 : ¬ p false 0 6 := fun t => c530 h t _x1 _x10 _x19 _x16 _x18
  exact c6727 h h0 h1 _x29
theorem c9047 (_x16 : p false 3 4) (_x4 : p false 0 4) (_x1 : p false 0 1) (_x28 : p true 1 2) (_x3 : ¬ p false 0 3) (_x14 : ¬ p false 2 5) (_x15 : p false 2 6) (_x11 : p false 1 6) (_x23 : p true 0 2) (_x10 : p false 1 5) (_x19 : p false 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h1)
  have h3 : ¬ p false 3 6 := fun t => c9046 h t _x16 _x4 _x1 _x10 _x19 h2 _x29
  have h4 : p true 3 6 := Classical.byContradiction (fun t => c18 h h3 t)
  have h5 : ¬ p true 0 6 := fun t => c375 h t _x26 h0 _x28 _x29 h4
  have h6 : ¬ p true 5 6 := fun t => c313 h _x26 _x23 _x28 _x29 h4 t
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h5)
  have h8 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h6)
  have h9 : ¬ p false 2 4 := fun t => c410 h h7 _x1 _x10 _x19 t _x15
  have h10 : ¬ p false 1 2 := fun t => c482 h h7 _x4 _x19 _x10 t _x15
  have h11 : ¬ p false 3 5 := fun t => c598 h h7 _x4 _x16 t _x10 _x11
  exact c7392 h h10 _x19 _x10 _x4 h8 _x14 _x11 _x3 h3 _x28 h9 _x29 h11
theorem c9048 (_x18 : p false 3 6) (_x16 : ¬ p false 3 4) (_x4 : p false 0 4) (_x1 : p false 0 1) (_x3 : ¬ p false 0 3) (_x14 : ¬ p false 2 5) (_x15 : p false 2 6) (_x10 : p false 1 5) (_x19 : p false 4 5) (_x20 : p false 4 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 0 2 := fun t => c412 h t _x1 _x10 _x19 _x20 _x15
  have h1 : ¬ p false 3 5 := fun t => c528 h _x4 _x1 _x10 t _x18 _x20
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6727 h h1 t _x29)
  have h3 : ¬ p false 2 4 := fun t => c410 h h2 _x1 _x10 _x19 t _x15
  have h4 : ¬ p false 1 2 := fun t => c482 h h2 _x4 _x19 _x10 t _x15
  have h5 : ¬ p false 1 3 := fun t => c602 h h2 _x4 _x19 _x10 t _x18
  exact c1436 h h0 h4 h3 _x14 _x3 h5 _x16 h1
theorem c9049 (_x4 : p false 0 4) (_x1 : p false 0 1) (_x28 : p true 1 2) (_x3 : ¬ p false 0 3) (_x14 : ¬ p false 2 5) (_x15 : p false 2 6) (_x11 : p false 1 6) (_x23 : p true 0 2) (_x10 : p false 1 5) (_x19 : p false 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h0)
  have h2 : ¬ p false 0 2 := fun t => c412 h t _x1 _x10 _x19 h1 _x15
  have h3 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h5 : ¬ p false 3 4 := fun t => c9047 h t _x4 _x1 _x28 _x3 _x14 _x15 _x11 _x23 _x10 _x19 _x26 _x29
  have h6 : p true 3 4 := Classical.byContradiction (fun t => c16 h h5 t)
  have h7 : ¬ p true 1 4 := fun t => c123 h _x26 h3 h6 t _x28 h4
  have h8 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h7)
  have h9 : ¬ p false 3 6 := fun t => c9048 h t h5 _x4 _x1 _x3 _x14 _x15 _x10 _x19 h1 _x29
  have h10 : p true 3 6 := Classical.byContradiction (fun t => c18 h h9 t)
  have h11 : ¬ p true 0 6 := fun t => c375 h t _x26 h4 _x28 _x29 h10
  have h12 : ¬ p true 5 6 := fun t => c313 h _x26 _x23 _x28 _x29 h10 t
  have h13 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h11)
  have h14 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h12)
  have h15 : ¬ p false 2 4 := fun t => c410 h h13 _x1 _x10 _x19 t _x15
  have h16 : ¬ p false 1 2 := fun t => c482 h h13 _x4 _x19 _x10 t _x15
  have h17 : p false 3 5 := Classical.byContradiction (fun t => c7392 h h16 _x19 _x10 _x4 h14 _x14 _x11 _x3 h9 _x28 h15 _x29 t)
  have h18 : ¬ p false 1 3 := fun t => c586 h h13 _x4 h8 t h17 h14
  exact c1435 h h2 h16 h15 _x14 _x3 h18 h5 h9
theorem c9050 (_x39 : ¬ p true 3 6) (_x30 : ¬ p true 1 4) (_x12 : ¬ p false 2 3) (_x16 : p false 3 4) (_x4 : ¬ p false 0 4) (_x1 : p false 0 1) (_x28 : p true 1 2) (_x3 : ¬ p false 0 3) (_x14 : ¬ p false 2 5) (_x11 : p false 1 6) (_x31 : ¬ p true 1 5) (_x19 : p false 4 5) (_x41 : ¬ p true 4 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h4 : ¬ p false 0 6 := fun t => c530 h t _x1 h2 _x19 _x16 h3
  have h5 : ¬ p false 0 5 := fun t => c538 h t _x1 _x11 h3 _x16 _x19
  have h6 : p true 0 6 := Classical.byContradiction (fun t => c6 h h4 t)
  have h7 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t h4 _x29)
  have h8 : p true 5 6 := Classical.byContradiction (fun t => c6842 h h7 h4 h5 _x3 _x4 _x12 _x14 t _x31 _x39 _x41 _x30)
  exact c347 h h6 h0 _x29 _x28 h1 h8
theorem c9051 (_x28 : p true 1 2) (_x3 : ¬ p false 0 3) (_x14 : ¬ p false 2 5) (_x15 : p false 2 6) (_x31 : ¬ p true 1 5) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : ¬ p true 1 6 := fun t => c9026 h t _x31 _x40 _x26 _x29
  have h2 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h1)
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c8921 h t _x31 _x40 _x26 _x29)
  have h4 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h6 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h6)
  have h8 : p false 0 1 := Classical.byContradiction (fun t => c9045 h t _x28 _x3 _x14 _x15 _x31 _x40 _x26 _x29)
  have h9 : ¬ p false 0 4 := fun t => c9049 h t h8 _x28 _x3 _x14 _x15 h2 h3 h4 h5 _x26 _x29
  have h10 : p true 0 4 := Classical.byContradiction (fun t => c4 h h9 t)
  have h11 : ¬ p true 3 4 := fun t => c139 h _x26 h10 t _x29 _x28 h0
  have h12 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h11)
  have h13 : ¬ p false 2 3 := fun t => c860 h h2 h4 h5 h12 t _x15
  have h14 : p true 2 3 := Classical.byContradiction (fun t => c12 h h13 t)
  have h15 : ¬ p true 1 4 := fun t => c133 h _x26 h10 t _x29 h14 h0
  have h16 : p true 3 6 := Classical.byContradiction (fun t => c9050 h t h15 h13 h12 h9 h8 _x28 _x3 _x14 h2 _x31 h5 h6 _x29)
  have h17 : ¬ p true 0 6 := fun t => c375 h t _x26 h0 _x28 _x29 h16
  have h18 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h17)
  have h19 : ¬ p false 2 4 := fun t => c410 h h18 h8 h4 h5 t _x15
  have h20 : ¬ p false 3 5 := fun t => c526 h h18 h8 h4 t h12 h7
  have h21 : p true 2 4 := Classical.byContradiction (fun t => c13 h h19 t)
  have h22 : p true 3 5 := Classical.byContradiction (fun t => c17 h h20 t)
  exact c135 h _x26 h10 h21 _x28 _x29 h22
theorem c9052 (_x1 : ¬ p false 0 1) (_x8 : ¬ p false 1 3) (_x12 : ¬ p false 2 3) (_x16 : ¬ p false 3 4) (_x5 : ¬ p false 0 5) (_x6 : ¬ p false 0 6) (_x2 : ¬ p false 0 2) (_x7 : p false 1 2) (_x35 : p true 2 5) (_x10 : p false 1 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t _x6 _x29)
  have h2 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h2)
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h5 : p false 3 6 := Classical.byContradiction (fun t => c975 h _x1 _x2 _x5 _x6 _x8 _x12 _x16 t)
  have h6 : ¬ p true 2 4 := fun t => c39 h _x26 h4 _x29 h0 t _x35
  have h7 : ¬ p false 2 4 := fun t => c762 h _x10 _x7 t h3 h5 h1
  exact c13 h h7 h6
theorem c9053 (_x25 : ¬ p true 0 4) (_x28 : ¬ p true 1 2) (_x24 : p true 0 3) (_x35 : p true 2 5) (_x15 : p false 2 6) (_x31 : ¬ p true 1 5) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h1 : ¬ p true 1 6 := fun t => c9026 h t _x31 _x40 _x26 _x29
  have h2 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h1)
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h5 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h5)
  have h7 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h8 : ¬ p false 0 2 := fun t => c460 h h7 t _x15 h2 h3 h4
  have h9 : ¬ p false 0 6 := fun t => c482 h t h7 h4 h3 h0 _x15
  have h10 : ¬ p false 0 5 := fun t => c488 h t h7 h6 _x15 h0 h3
  have h11 : p true 0 6 := Classical.byContradiction (fun t => c6 h h9 t)
  have h12 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t h9 _x29)
  have h13 : ¬ p false 3 4 := fun t => c782 h h3 h0 _x15 h6 t h12
  have h14 : ¬ p false 2 3 := fun t => c746 h h2 h0 t h12 h4 h6
  have h15 : ¬ p false 1 3 := fun t => c784 h t h0 _x15 h6 h4 h12
  have h16 : p true 3 4 := Classical.byContradiction (fun t => c16 h h13 t)
  have h17 : p true 2 3 := Classical.byContradiction (fun t => c12 h h14 t)
  have h18 : p false 0 1 := Classical.byContradiction (fun t => c9052 h t h15 h14 h13 h10 h9 h8 h0 _x35 h3 _x26 _x29)
  have h19 : ¬ p false 5 6 := fun t => c392 h h7 h18 h0 _x15 t h4
  have h20 : p true 5 6 := Classical.byContradiction (fun t => c21 h h19 t)
  have h21 : ¬ p true 0 1 := fun t => c275 h h11 t _x29 h17 _x35 h20
  have h22 : ¬ p true 2 4 := fun t => c683 h h11 _x24 h16 t _x35 h20
  exact c1299 h h21 _x28 _x31 h1 _x25 h22 _x40 h5
theorem c9054 (_x37 : ¬ p true 3 4) (_x1 : ¬ p false 0 1) (_x25 : p true 0 4) (_x7 : p false 1 2) (_x35 : p true 2 5) (_x15 : p false 2 6) (_x31 : ¬ p true 1 5) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : ¬ p true 1 6 := fun t => c9026 h t _x31 _x40 _x26 _x29
  have h2 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h1)
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c8921 h t _x31 _x40 _x26 _x29)
  have h4 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h6 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h6)
  have h8 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h9 : ¬ p false 2 3 := fun t => c860 h h2 h4 h5 h8 t _x15
  have h10 : ¬ p false 3 6 := fun t => c778 h h4 _x7 _x15 t h8 h5
  have h11 : ¬ p false 3 5 := fun t => c782 h h4 _x7 _x15 h7 h8 t
  have h12 : p true 2 3 := Classical.byContradiction (fun t => c12 h h9 t)
  have h13 : p true 3 6 := Classical.byContradiction (fun t => c18 h h10 t)
  have h14 : p true 3 5 := Classical.byContradiction (fun t => c17 h h11 t)
  have h15 : p false 0 6 := Classical.byContradiction (fun t => c6727 h h11 t _x29)
  have h16 : ¬ p true 1 4 := fun t => c133 h _x26 _x25 t _x29 h12 _x35
  have h17 : ¬ p true 5 6 := fun t => c285 h h3 h0 _x29 h13 t _x35
  have h18 : ¬ p true 2 6 := fun t => c283 h _x26 h0 _x29 h13 t _x35
  have h19 : ¬ p true 2 4 := fun t => c43 h _x25 h0 _x29 h14 _x35 t
  have h20 : ¬ p false 0 4 := fun t => c482 h h15 t h5 h4 _x7 _x15
  have h21 : ¬ p false 0 2 := fun t => c434 h h15 t _x7 h4 h5 h7
  have h22 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h16)
  have h23 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h17)
  have h24 : p true 0 6 := Classical.byContradiction (fun t => c1840 h h16 h19 _x37 _x40 t h1 h18 h17)
  have h25 : ¬ p false 0 5 := fun t => c498 h h15 t h5 h22 _x7 _x15
  have h26 : ¬ p false 1 3 := fun t => c6083 h t h4 h23 _x15 _x7 h13 h8 h3 h14 h24
  exact c984 h _x1 h21 h20 h25 h26 h9 h11 h10
theorem c9055 (_x18 : p false 3 6) (_x13 : p false 2 4) (_x1 : ¬ p false 0 1) (_x7 : p false 1 2) (_x15 : p false 2 6) (_x10 : p false 1 5) (_x19 : p false 4 5) (_x20 : p false 4 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 3 4 := fun t => c778 h _x10 _x7 _x15 _x18 t _x19
  have h1 : ¬ p false 2 3 := fun t => c750 h _x10 _x7 t _x18 _x20 _x19
  have h2 : ¬ p false 3 5 := fun t => c762 h _x10 _x7 _x13 _x20 _x18 t
  have h3 : ¬ p false 1 3 := fun t => c818 h _x10 t _x18 _x15 _x13 _x19
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6727 h h2 t _x29)
  have h5 : ¬ p false 0 4 := fun t => c482 h h4 t _x19 _x10 _x7 _x15
  have h6 : ¬ p false 0 2 := fun t => c434 h h4 t _x7 _x10 _x19 _x20
  have h7 : ¬ p false 0 5 := fun t => c490 h h4 t _x10 _x7 _x13 _x20
  exact c986 h _x1 h6 h5 h7 h3 h1 h0 h2
theorem c9056 (_x16 : p false 3 4) (_x6 : p false 0 6) (_x21 : p false 5 6) (_x18 : ¬ p false 3 6) (_x13 : p false 2 4) (_x1 : ¬ p false 0 1) (_x7 : p false 1 2) (_x15 : p false 2 6) (_x11 : p false 1 6) (_x10 : p false 1 5) (_x19 : p false 4 5) (_x20 : p false 4 6) : False := by
  have h0 : ¬ p false 0 5 := fun t => c490 h _x6 t _x10 _x7 _x13 _x20
  have h1 : ¬ p false 0 2 := fun t => c434 h _x6 t _x7 _x10 _x19 _x20
  have h2 : ¬ p false 0 4 := fun t => c482 h _x6 t _x19 _x10 _x7 _x15
  have h3 : ¬ p false 2 3 := fun t => c860 h _x11 _x10 _x19 _x16 t _x15
  have h4 : ¬ p false 3 5 := fun t => c782 h _x10 _x7 _x15 _x20 _x16 t
  have h5 : ¬ p false 1 3 := fun t => c804 h _x10 t _x16 _x13 _x15 _x21
  exact c984 h _x1 h1 h2 h0 h5 h3 h4 _x18
theorem c9057 (_x17 : ¬ p false 3 5) (_x16 : ¬ p false 3 4) (_x5 : ¬ p false 0 5) (_x2 : ¬ p false 0 2) (_x4 : ¬ p false 0 4) (_x18 : ¬ p false 3 6) (_x1 : ¬ p false 0 1) (_x23 : p true 0 2) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : p false 2 3 := Classical.byContradiction (fun t => c982 h _x1 _x2 _x4 _x5 t _x16 _x17 _x18)
  exact c5792 h h1 _x29 h0 _x23
theorem c9058 (_x6 : p false 0 6) (_x21 : p false 5 6) (_x13 : p false 2 4) (_x1 : ¬ p false 0 1) (_x7 : p false 1 2) (_x15 : p false 2 6) (_x11 : p false 1 6) (_x23 : p true 0 2) (_x10 : p false 1 5) (_x19 : p false 4 5) (_x20 : p false 4 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 3 6 := fun t => c9055 h t _x13 _x1 _x7 _x15 _x10 _x19 _x20 _x29
  have h1 : ¬ p false 0 4 := fun t => c482 h _x6 t _x19 _x10 _x7 _x15
  have h2 : ¬ p false 0 2 := fun t => c434 h _x6 t _x7 _x10 _x19 _x20
  have h3 : ¬ p false 0 5 := fun t => c490 h _x6 t _x10 _x7 _x13 _x20
  have h4 : ¬ p false 3 4 := fun t => c9056 h t _x6 _x21 h0 _x13 _x1 _x7 _x15 _x11 _x10 _x19 _x20
  have h5 : p false 3 5 := Classical.byContradiction (fun t => c9057 h t h4 h3 h2 h1 h0 _x1 _x23 _x29)
  have h6 : ¬ p false 2 3 := fun t => c746 h _x11 _x7 t h5 _x19 _x20
  have h7 : ¬ p false 1 3 := fun t => c784 h t _x7 _x15 _x20 _x19 h5
  exact c5845 h h7 _x7 h4 h2 _x19 h1 h3 _x1 _x13 _x11 h6
theorem c9059 (_x1 : ¬ p false 0 1) (_x25 : p true 0 4) (_x7 : p false 1 2) (_x35 : p true 2 5) (_x15 : p false 2 6) (_x31 : ¬ p true 1 5) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 1 6 := fun t => c9026 h t _x31 _x40 _x26 _x29
  have h1 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h0)
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c8921 h t _x31 _x40 _x26 _x29)
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h5 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h5)
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h8 : p true 3 4 := Classical.byContradiction (fun t => c9054 h t _x1 _x25 _x7 _x35 _x15 _x31 _x40 _x26 _x29)
  have h9 : ¬ p true 2 4 := fun t => c39 h _x26 h7 _x29 h8 t _x35
  have h10 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h9)
  have h11 : ¬ p false 3 6 := fun t => c9055 h t h10 _x1 _x7 _x15 h3 h4 h6 _x29
  have h12 : p true 3 6 := Classical.byContradiction (fun t => c18 h h11 t)
  have h13 : ¬ p true 5 6 := fun t => c285 h h2 h7 _x29 h12 t _x35
  have h14 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h13)
  have h15 : ¬ p false 0 6 := fun t => c9058 h t h14 h10 _x1 _x7 _x15 h1 h2 h3 h4 h6 _x29
  have h16 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t h15 _x29)
  have h17 : ¬ p false 3 4 := fun t => c782 h h3 _x7 _x15 h6 t h16
  have h18 : ¬ p false 2 3 := fun t => c746 h h1 _x7 t h16 h4 h6
  have h19 : ¬ p false 1 3 := fun t => c784 h t _x7 _x15 h6 h4 h16
  have h20 : p true 2 3 := Classical.byContradiction (fun t => c12 h h18 t)
  have h21 : ¬ p true 1 4 := fun t => c133 h _x26 _x25 t _x29 h20 _x35
  have h22 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h21)
  have h23 : ¬ p false 0 2 := fun t => c8897 h h13 h21 h19 h22 _x15 _x1 h9 h16 h15 t _x31 h5 _x26
  have h24 : p false 0 4 := Classical.byContradiction (fun t => c8453 h h15 h18 h19 h22 h4 h11 t h17 _x15 h14 h1 h10)
  have h25 : p false 0 5 := Classical.byContradiction (fun t => c9052 h _x1 h19 h18 h17 t h15 h23 _x7 _x35 h3 _x26 _x29)
  exact c488 h h25 h24 h6 _x15 _x7 h3
theorem c9060 (_x16 : p false 3 4) (_x1 : p false 0 1) (_x25 : p true 0 4) (_x28 : ¬ p true 1 2) (_x24 : p true 0 3) (_x35 : p true 2 5) (_x15 : p false 2 6) (_x11 : p false 1 6) (_x31 : ¬ p true 1 5) (_x19 : p false 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h2 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h2)
  have h4 : ¬ p false 2 3 := fun t => c860 h _x11 h1 _x19 _x16 t _x15
  have h5 : ¬ p false 3 6 := fun t => c778 h h1 h0 _x15 t _x16 _x19
  have h6 : ¬ p false 3 5 := fun t => c782 h h1 h0 _x15 h3 _x16 t
  have h7 : p true 2 3 := Classical.byContradiction (fun t => c12 h h4 t)
  have h8 : p true 3 6 := Classical.byContradiction (fun t => c18 h h5 t)
  have h9 : p true 3 5 := Classical.byContradiction (fun t => c17 h h6 t)
  have h10 : p false 0 6 := Classical.byContradiction (fun t => c6727 h h6 t _x29)
  have h11 : ¬ p true 1 4 := fun t => c133 h _x26 _x25 t _x29 h7 _x35
  have h12 : ¬ p false 2 4 := fun t => c410 h h10 _x1 h1 _x19 t _x15
  have h13 : p true 2 4 := Classical.byContradiction (fun t => c13 h h12 t)
  have h14 : ¬ p true 2 6 := fun t => c713 h _x26 _x25 h13 t h8 h9
  have h15 : ¬ p true 5 6 := fun t => c705 h _x25 _x24 h8 t _x35 h13
  have h16 : ¬ p true 0 6 := fun t => c711 h t _x25 h13 _x35 h9 h8
  exact c2663 h _x31 h11 h14 h2 _x28 h16 h15 _x35 h9 _x25 h13
theorem c9061 (_x42 : ¬ p true 5 6) (_x38 : p true 3 5) (_x39 : ¬ p true 3 6) (_x22 : ¬ p true 0 1) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) (_x25 : p true 0 4) (_x28 : ¬ p true 1 2) (_x35 : p true 2 5) (_x31 : ¬ p true 1 5) (_x41 : ¬ p true 4 6) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c1397 h _x22 _x28 _x30 _x31 t _x39 _x41 _x42)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c1398 h _x22 _x28 _x30 _x31 t _x39 _x41 _x42)
  exact c719 h h1 _x25 _x37 _x38 _x35 h0
theorem c9062 (_x39 : ¬ p true 3 6) (_x22 : ¬ p true 0 1) (_x30 : ¬ p true 1 4) (_x34 : p true 2 4) (_x6 : p false 0 6) (_x37 : p true 3 4) (_x1 : p false 0 1) (_x25 : p true 0 4) (_x28 : ¬ p true 1 2) (_x35 : p true 2 5) (_x23 : p true 0 2) (_x31 : ¬ p true 1 5) (_x19 : p false 4 5) (_x41 : ¬ p true 4 6) (_x26 : p true 0 5) : False := by
  have h0 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h1 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h4 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h5 : ¬ p false 2 3 := fun t => c750 h h2 h1 t h4 h3 _x19
  have h6 : ¬ p false 3 5 := fun t => c518 h _x6 _x1 h0 _x19 t h4
  have h7 : p true 2 3 := Classical.byContradiction (fun t => c12 h h5 t)
  have h8 : p true 3 5 := Classical.byContradiction (fun t => c17 h h6 t)
  have h9 : p true 5 6 := Classical.byContradiction (fun t => c9061 h t h8 _x39 _x22 _x30 _x37 _x25 _x28 _x35 _x31 _x41)
  have h10 : ¬ p true 0 6 := fun t => c707 h t _x25 _x34 h7 h8 h9
  have h11 : ¬ p true 2 6 := fun t => c717 h _x26 _x25 _x37 h7 t h9
  exact c5483 h h11 h10 _x37 _x26 _x28 _x31 _x34 _x30 _x41 _x22 _x23
theorem c9063 (_x6 : p false 0 6) (_x37 : p true 3 4) (_x1 : p false 0 1) (_x25 : p true 0 4) (_x28 : ¬ p true 1 2) (_x24 : p true 0 3) (_x35 : p true 2 5) (_x15 : p false 2 6) (_x23 : p true 0 2) (_x31 : ¬ p true 1 5) (_x19 : p false 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h1 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h2 : ¬ p false 2 4 := fun t => c410 h _x6 _x1 h0 _x19 t _x15
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c13 h h2 t)
  have h4 : ¬ p true 1 4 := fun t => c111 h _x26 _x24 _x29 t h3 _x35
  have h5 : ¬ p true 0 1 := fun t => c39 h _x26 t _x29 _x37 h3 _x35
  have h6 : p true 3 6 := Classical.byContradiction (fun t => c9062 h t h5 h4 h3 _x6 _x37 _x1 _x25 _x28 _x35 _x23 _x31 _x19 h1 _x26)
  have h7 : ¬ p true 0 6 := fun t => c733 h t _x26 _x35 h3 _x37 h6
  have h8 : ¬ p true 2 6 := fun t => c721 h _x26 _x25 _x37 h6 t _x35
  have h9 : ¬ p true 5 6 := fun t => c655 h _x25 _x23 _x35 t h6 _x37
  exact c8980 h h5 h9 _x24 _x28 h7 h8 _x35 _x31 _x19 _x26 _x29
theorem c9064 (_x3 : ¬ p false 0 3) (_x14 : ¬ p false 2 5) (_x15 : p false 2 6) (_x31 : ¬ p true 1 5) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : ¬ p true 1 6 := fun t => c9026 h t _x31 _x40 _x26 _x29
  have h2 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h1)
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c8921 h t _x31 _x40 _x26 _x29)
  have h4 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h6 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h6)
  have h8 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h9 : ¬ p true 1 2 := fun t => c9051 h t _x3 _x14 _x15 _x31 _x40 _x26 _x29
  have h10 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h9)
  have h11 : p true 0 4 := Classical.byContradiction (fun t => c9053 h t h9 h8 h0 _x15 _x31 _x40 _x26 _x29)
  have h12 : p false 0 1 := Classical.byContradiction (fun t => c9059 h t h11 h10 h0 _x15 _x31 _x40 _x26 _x29)
  have h13 : ¬ p false 0 2 := fun t => c412 h t h12 h4 h5 h7 _x15
  have h14 : ¬ p false 0 5 := fun t => c390 h t h12 h10 _x15 h7 h5
  have h15 : ¬ p false 3 4 := fun t => c9060 h t h12 h11 h9 h8 h0 _x15 h2 _x31 h5 _x26 _x29
  have h16 : p true 3 4 := Classical.byContradiction (fun t => c16 h h15 t)
  have h17 : ¬ p false 0 6 := fun t => c9063 h t h16 h12 h11 h9 h8 h0 _x15 h3 _x31 h5 _x26 _x29
  have h18 : p true 0 6 := Classical.byContradiction (fun t => c6 h h17 t)
  have h19 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t h17 _x29)
  have h20 : ¬ p false 2 3 := fun t => c746 h h2 h10 t h19 h5 h7
  have h21 : ¬ p false 1 3 := fun t => c784 h t h10 _x15 h7 h5 h19
  have h22 : p true 2 3 := Classical.byContradiction (fun t => c12 h h20 t)
  have h23 : ¬ p true 1 4 := fun t => c133 h _x26 h11 t _x29 h22 h0
  have h24 : ¬ p true 5 6 := fun t => c715 h h18 h11 h16 h22 h0 t
  have h25 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h23)
  have h26 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h24)
  have h27 : ¬ p false 3 6 := fun t => c780 h h25 h10 _x15 t h19 h5
  have h28 : ¬ p false 0 4 := fun t => c392 h t h12 h10 _x15 h26 h5
  exact c965 h h13 h28 h14 h17 h21 h20 h15 h27
theorem c9065 (_x16 : p false 3 4) (_x1 : ¬ p false 0 1) (_x3 : p false 0 3) (_x14 : ¬ p false 2 5) (_x15 : p false 2 6) (_x11 : p false 1 6) (_x10 : p false 1 5) (_x19 : p false 4 5) (_x20 : p false 4 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 0 6 := fun t => c566 h t _x3 _x16 _x19 _x10 _x11
  have h1 : ¬ p false 0 5 := fun t => c568 h t _x3 _x16 _x20 _x11 _x10
  have h2 : ¬ p false 2 3 := fun t => c860 h _x11 _x10 _x19 _x16 t _x15
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t h0 _x29)
  have h4 : ¬ p false 1 2 := fun t => c782 h _x10 t _x15 _x20 _x16 h3
  have h5 : ¬ p false 2 4 := fun t => c856 h _x11 _x10 h3 _x16 t _x15
  have h6 : ¬ p false 0 4 := fun t => c572 h t _x3 h3 _x10 _x11 _x20
  exact c921 h _x1 h6 h1 h0 h4 h2 h5 _x14
theorem c9066 (_x1 : ¬ p false 0 1) (_x28 : p true 1 2) (_x14 : ¬ p false 2 5) (_x15 : p false 2 6) (_x31 : ¬ p true 1 5) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 3 := Classical.byContradiction (fun t => c9064 h t _x14 _x15 _x31 _x40 _x26 _x29)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : ¬ p true 1 6 := fun t => c9026 h t _x31 _x40 _x26 _x29
  have h3 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h2)
  have h4 : p true 0 2 := Classical.byContradiction (fun t => c8921 h t _x31 _x40 _x26 _x29)
  have h5 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h7 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h8 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h7)
  have h9 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h10 : ¬ p false 3 4 := fun t => c9065 h t _x1 h0 _x14 _x15 h3 h5 h6 h8 _x29
  have h11 : p true 3 4 := Classical.byContradiction (fun t => c16 h h10 t)
  have h12 : ¬ p true 0 4 := fun t => c139 h _x26 t h11 _x29 _x28 h1
  have h13 : ¬ p true 2 4 := fun t => c39 h _x26 h9 _x29 h11 t h1
  have h14 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h12)
  have h15 : ¬ p false 3 5 := fun t => c572 h h14 h0 t h5 h3 h8
  have h16 : ¬ p false 3 6 := fun t => c580 h h14 h0 t h3 h5 h6
  have h17 : p true 3 5 := Classical.byContradiction (fun t => c17 h h15 t)
  have h18 : p true 3 6 := Classical.byContradiction (fun t => c18 h h16 t)
  have h19 : ¬ p true 2 6 := fun t => c271 h _x26 h9 _x28 t h18 h17
  have h20 : ¬ p true 1 4 := fun t => c75 h _x26 h4 _x28 t h11 h17
  have h21 : ¬ p true 0 6 := fun t => c375 h t _x26 h1 _x28 _x29 h18
  have h22 : ¬ p true 5 6 := fun t => c313 h _x26 h4 _x28 _x29 h18 t
  exact c1855 h h12 h20 h13 _x40 h21 h2 h19 h22
theorem c9067 (_x28 : p true 1 2) (_x14 : ¬ p false 2 5) (_x15 : p false 2 6) (_x31 : ¬ p true 1 5) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 3 := Classical.byContradiction (fun t => c9064 h t _x14 _x15 _x31 _x40 _x26 _x29)
  have h1 : ¬ p true 1 6 := fun t => c9026 h t _x31 _x40 _x26 _x29
  have h2 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h1)
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c8921 h t _x31 _x40 _x26 _x29)
  have h4 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h6 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h6)
  have h8 : p false 0 1 := Classical.byContradiction (fun t => c9066 h t _x28 _x14 _x15 _x31 _x40 _x26 _x29)
  have h9 : ¬ p false 0 2 := fun t => c412 h t h8 h4 h5 h7 _x15
  have h10 : ¬ p false 3 6 := fun t => c532 h h0 h8 h4 h5 h7 t
  have h11 : ¬ p false 3 5 := fun t => c544 h h0 h8 h2 h7 h5 t
  have h12 : p true 3 6 := Classical.byContradiction (fun t => c18 h h10 t)
  have h13 : p true 3 5 := Classical.byContradiction (fun t => c17 h h11 t)
  have h14 : p false 0 6 := Classical.byContradiction (fun t => c6727 h h11 t _x29)
  have h15 : ¬ p true 5 6 := fun t => c313 h _x26 h3 _x28 _x29 h12 t
  have h16 : ¬ p false 2 4 := fun t => c410 h h14 h8 h4 h5 t _x15
  have h17 : ¬ p false 1 3 := fun t => c554 h h14 h0 t h4 h5 h7
  have h18 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h15)
  have h19 : p true 2 4 := Classical.byContradiction (fun t => c13 h h16 t)
  have h20 : ¬ p false 0 4 := fun t => c7351 h _x14 h9 h5 h17 t h4 h2 h18 h0 h10 h16 h14 h11
  have h21 : ¬ p true 0 4 := fun t => c135 h _x26 t h19 _x28 _x29 h13
  exact c4 h h20 h21
theorem c9068 (_x4 : p false 0 4) (_x7 : p false 1 2) (_x3 : p false 0 3) (_x15 : p false 2 6) (_x11 : p false 1 6) (_x10 : p false 1 5) (_x19 : p false 4 5) (_x20 : p false 4 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 3 5 := fun t => c572 h _x4 _x3 t _x10 _x11 _x20
  have h1 : ¬ p false 0 6 := fun t => c482 h t _x4 _x19 _x10 _x7 _x15
  exact c6727 h h0 h1 _x29
theorem c9069 (_x14 : ¬ p false 2 5) (_x15 : p false 2 6) (_x31 : ¬ p true 1 5) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 1 6 := fun t => c9026 h t _x31 _x40 _x26 _x29
  have h1 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h0)
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c8921 h t _x31 _x40 _x26 _x29)
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h5 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h5)
  have h7 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h8 : p false 0 3 := Classical.byContradiction (fun t => c9064 h t _x14 _x15 _x31 _x40 _x26 _x29)
  have h9 : ¬ p true 1 2 := fun t => c9067 h t _x14 _x15 _x31 _x40 _x26 _x29
  have h10 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h9)
  have h11 : ¬ p false 0 4 := fun t => c9068 h t h10 h8 _x15 h1 h3 h4 h6 _x29
  have h12 : p true 0 4 := Classical.byContradiction (fun t => c4 h h11 t)
  have h13 : p false 0 1 := Classical.byContradiction (fun t => c9059 h t h12 h10 h7 _x15 _x31 _x40 _x26 _x29)
  have h14 : ¬ p false 3 6 := fun t => c532 h h8 h13 h3 h4 h6 t
  have h15 : ¬ p false 3 5 := fun t => c544 h h8 h13 h1 h6 h4 t
  have h16 : ¬ p false 3 4 := fun t => c152 h h8 h13 h10 _x15 h6 t
  have h17 : p true 3 6 := Classical.byContradiction (fun t => c18 h h14 t)
  have h18 : p true 3 5 := Classical.byContradiction (fun t => c17 h h15 t)
  have h19 : p false 0 6 := Classical.byContradiction (fun t => c6727 h h15 t _x29)
  have h20 : p true 3 4 := Classical.byContradiction (fun t => c16 h h16 t)
  have h21 : ¬ p true 5 6 := fun t => c655 h h12 h2 h7 t h17 h20
  have h22 : ¬ p true 2 6 := fun t => c721 h _x26 h12 h20 h17 t h7
  have h23 : ¬ p true 1 4 := fun t => c103 h h12 h2 h7 h18 _x29 t
  have h24 : ¬ p false 2 4 := fun t => c410 h h19 h13 h3 h4 t _x15
  have h25 : ¬ p true 0 6 := fun t => c5844 h h8 h0 h12 h20 t _x29 h2 h18
  have h26 : p true 2 4 := Classical.byContradiction (fun t => c13 h h24 t)
  exact c2663 h _x31 h23 h22 h5 h9 h25 h21 h7 h18 h12 h26
theorem c9070 (_x4 : p false 0 4) (_x17 : p false 3 5) (_x35 : p true 2 5) (_x6 : p false 0 6) (_x28 : p true 1 2) (_x24 : p true 0 3) (_x14 : p false 2 5) (_x15 : p false 2 6) (_x10 : p false 1 5) (_x26 : p true 0 5) : False := by
  have h0 : ¬ p false 1 4 := fun t => c470 h _x6 _x4 t _x10 _x14 _x15
  have h1 : ¬ p false 3 4 := fun t => c718 h _x6 _x4 t _x17 _x14 _x15
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c9 h h0 t)
  have h3 : p true 3 4 := Classical.byContradiction (fun t => c16 h h1 t)
  exact c123 h _x26 _x24 h3 h2 _x28 _x35
theorem c9071 (_x35 : p true 2 5) (_x6 : p false 0 6) (_x28 : p true 1 2) (_x24 : p true 0 3) (_x22 : p true 0 1) (_x15 : p false 2 6) (_x31 : ¬ p true 1 5) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 5 := Classical.byContradiction (fun t => c9069 h t _x15 _x31 _x40 _x26 _x29)
  have h1 : ¬ p true 1 6 := fun t => c9026 h t _x31 _x40 _x26 _x29
  have h2 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h1)
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h4 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h4)
  have h6 : ¬ p true 3 5 := fun t => c9036 h t _x22 _x28 _x24 _x35 _x31 _x40 _x26 _x29
  have h7 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h6)
  have h8 : ¬ p false 0 4 := fun t => c9070 h t h7 _x35 _x6 _x28 _x24 h0 _x15 h3 _x26
  have h9 : p true 0 4 := Classical.byContradiction (fun t => c4 h h8 t)
  have h10 : ¬ p true 3 4 := fun t => c139 h _x26 h9 t _x29 _x28 _x35
  have h11 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h10)
  have h12 : ¬ p false 2 3 := fun t => c850 h h2 h3 h0 t h11 h5
  have h13 : ¬ p false 1 4 := fun t => c838 h h2 t h11 h7 h0 _x15
  have h14 : p true 2 3 := Classical.byContradiction (fun t => c12 h h12 t)
  have h15 : p true 1 4 := Classical.byContradiction (fun t => c9 h h13 t)
  exact c133 h _x26 h9 h15 _x29 h14 _x35
theorem c9072 (_x16 : p false 3 4) (_x5 : ¬ p false 0 5) (_x2 : ¬ p false 0 2) (_x12 : ¬ p false 2 3) (_x9 : p false 1 4) (_x4 : ¬ p false 0 4) (_x17 : ¬ p false 3 5) (_x1 : ¬ p false 0 1) (_x14 : p false 2 5) (_x15 : p false 2 6) (_x10 : p false 1 5) (_x20 : p false 4 6) : False := by
  have h0 : ¬ p false 1 3 := fun t => c808 h _x10 t _x16 _x20 _x15 _x14
  have h1 : ¬ p false 3 6 := fun t => c840 h _x10 _x9 _x16 t _x15 _x14
  exact c984 h _x1 _x2 _x4 _x5 h0 _x12 _x17 h1
theorem c9073 (_x17 : ¬ p false 3 5) (_x6 : p false 0 6) (_x28 : p true 1 2) (_x1 : ¬ p false 0 1) (_x14 : p false 2 5) (_x15 : p false 2 6) (_x11 : p false 1 6) (_x23 : p true 0 2) (_x10 : p false 1 5) (_x19 : p false 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h0)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : ¬ p false 0 4 := fun t => c8388 h _x15 _x17 _x14 _x19 t _x10 _x29
  have h4 : p false 1 4 := Classical.byContradiction (fun t => c7932 h _x28 _x29 t _x17)
  have h5 : ¬ p false 2 3 := fun t => c5792 h t _x29 h2 _x23
  have h6 : p true 0 4 := Classical.byContradiction (fun t => c4 h h3 t)
  have h7 : ¬ p false 0 2 := fun t => c450 h _x6 t _x14 _x10 h4 h1
  have h8 : ¬ p true 2 4 := fun t => c135 h _x26 h6 t _x28 _x29 h2
  have h9 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h8)
  have h10 : ¬ p false 0 5 := fun t => c496 h _x6 t _x14 h9 h4 _x11
  have h11 : ¬ p false 3 4 := fun t => c9072 h t h10 h7 h5 h4 h3 _x17 _x1 _x14 _x15 _x10 h1
  have h12 : p false 3 6 := Classical.byContradiction (fun t => c9057 h _x17 h11 h10 h7 h3 t _x1 _x23 _x29)
  have h13 : p false 1 3 := Classical.byContradiction (fun t => c986 h _x1 h7 h3 h10 t h5 h11 _x17)
  exact c818 h _x10 h13 h12 _x15 h9 _x19
theorem c9074 (_x39 : ¬ p true 3 6) (_x38 : ¬ p true 3 5) (_x30 : p true 1 4) (_x33 : p true 2 3) (_x25 : p true 0 4) (_x35 : ¬ p true 2 5) (_x32 : ¬ p true 1 6) (_x31 : ¬ p true 1 5) (_x40 : ¬ p true 4 5) (_x41 : ¬ p true 4 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c1889 h _x31 _x35 _x38 _x40 t _x32 _x39 _x41)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c1887 h _x31 _x35 _x38 _x40 _x32 t _x39 _x41)
  exact c253 h h0 _x25 _x30 _x29 _x33 h1
theorem c9075 (_x16 : p false 3 4) (_x17 : p false 3 5) (_x35 : ¬ p true 2 5) (_x6 : p false 0 6) (_x28 : p true 1 2) (_x15 : p false 2 6) (_x31 : ¬ p true 1 5) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 5 := Classical.byContradiction (fun t => c9069 h t _x15 _x31 _x40 _x26 _x29)
  have h1 : ¬ p true 1 6 := fun t => c9026 h t _x31 _x40 _x26 _x29
  have h2 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h1)
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c8921 h t _x31 _x40 _x26 _x29)
  have h4 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h5 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h5)
  have h7 : ¬ p false 0 4 := fun t => c718 h _x6 t _x16 _x17 h0 _x15
  have h8 : ¬ p false 2 3 := fun t => c850 h h2 h4 h0 t _x16 h6
  have h9 : ¬ p false 1 4 := fun t => c838 h h2 t _x16 _x17 h0 _x15
  have h10 : p true 0 4 := Classical.byContradiction (fun t => c4 h h7 t)
  have h11 : p true 2 3 := Classical.byContradiction (fun t => c12 h h8 t)
  have h12 : p true 1 4 := Classical.byContradiction (fun t => c9 h h9 t)
  have h13 : ¬ p true 3 5 := fun t => c131 h _x26 h10 h12 _x28 h11 t
  have h14 : p true 3 6 := Classical.byContradiction (fun t => c9074 h t h13 h12 h11 h10 _x35 h1 _x31 _x40 h5 _x29)
  have h15 : ¬ p true 0 6 := fun t => c251 h t h10 h12 _x28 h11 h14
  have h16 : ¬ p true 2 6 := fun t => c223 h h10 h3 t h14 _x29 h12
  exact c1890 h _x31 _x35 h13 _x40 h15 h1 h16 h5
theorem c9076 (_x4 : p false 0 4) (_x37 : p true 3 4) (_x6 : p false 0 6) (_x28 : p true 1 2) (_x24 : p true 0 3) (_x22 : p true 0 1) (_x15 : p false 2 6) (_x31 : ¬ p true 1 5) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 2 5 := fun t => c9071 h t _x6 _x28 _x24 _x22 _x15 _x31 _x40 _x26 _x29
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c9069 h t _x15 _x31 _x40 _x26 _x29)
  have h2 : ¬ p true 1 6 := fun t => c9026 h t _x31 _x40 _x26 _x29
  have h3 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h2)
  have h4 : p true 0 2 := Classical.byContradiction (fun t => c8921 h t _x31 _x40 _x26 _x29)
  have h5 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h6 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h7 : ¬ p false 1 4 := fun t => c470 h _x6 _x4 t h5 h1 _x15
  have h8 : ¬ p false 2 4 := fun t => c478 h _x6 _x4 t h1 h5 h3
  have h9 : p true 1 4 := Classical.byContradiction (fun t => c9 h h7 t)
  have h10 : p true 2 4 := Classical.byContradiction (fun t => c13 h h8 t)
  have h11 : ¬ p true 3 5 := fun t => c75 h _x26 h4 _x28 h9 _x37 t
  have h12 : ¬ p true 0 6 := fun t => c6774 h _x28 h2 _x24 h0 h11 h10 _x22 _x40 _x31 _x37 t _x29
  have h13 : p true 2 6 := Classical.byContradiction (fun t => c1890 h _x31 h0 h11 _x40 h12 h2 t h6)
  have h14 : p true 3 6 := Classical.byContradiction (fun t => c1889 h _x31 h0 h11 _x40 h12 h2 t h6)
  exact c173 h h4 _x22 h9 _x37 h14 h13
theorem c9077 (_x38 : p true 3 5) (_x4 : ¬ p false 0 4) (_x16 : ¬ p false 3 4) (_x17 : p false 3 5) (_x6 : p false 0 6) (_x28 : p true 1 2) (_x1 : ¬ p false 0 1) (_x14 : p false 2 5) (_x11 : p false 1 6) (_x23 : p true 0 2) (_x10 : p false 1 5) (_x19 : p false 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h2 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h2)
  have h4 : ¬ p false 2 3 := fun t => c5792 h t _x29 _x38 _x23
  have h5 : ¬ p true 2 4 := fun t => c135 h _x26 h0 t _x28 _x29 _x38
  have h6 : ¬ p true 1 4 := fun t => c75 h _x26 _x23 _x28 t h1 _x38
  have h7 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h5)
  have h8 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h6)
  have h9 : ¬ p false 0 5 := fun t => c496 h _x6 t _x14 h7 h8 _x11
  have h10 : ¬ p false 1 3 := fun t => c810 h _x11 t _x17 _x14 h7 h3
  have h11 : ¬ p false 3 6 := fun t => c830 h _x11 h8 h7 _x14 _x17 t
  have h12 : ¬ p false 0 2 := fun t => c446 h _x6 t h7 _x19 _x10 _x11
  exact c985 h _x1 h12 _x4 h9 h10 h4 _x16 h11
theorem c9078 (_x39 : ¬ p true 3 6) (_x38 : ¬ p true 3 5) (_x25 : p true 0 4) (_x37 : p true 3 4) (_x35 : ¬ p true 2 5) (_x28 : p true 1 2) (_x32 : ¬ p true 1 6) (_x31 : ¬ p true 1 5) (_x40 : ¬ p true 4 5) (_x41 : ¬ p true 4 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c1889 h _x31 _x35 _x38 _x40 t _x32 _x39 _x41)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c1887 h _x31 _x35 _x38 _x40 _x32 t _x39 _x41)
  exact c259 h h0 _x25 _x37 _x29 _x28 h1
theorem c9079 (_x6 : p false 0 6) (_x28 : p true 1 2) (_x24 : p true 0 3) (_x1 : ¬ p false 0 1) (_x15 : p false 2 6) (_x31 : ¬ p true 1 5) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c9069 h t _x15 _x31 _x40 _x26 _x29)
  have h2 : ¬ p true 1 6 := fun t => c9026 h t _x31 _x40 _x26 _x29
  have h3 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h2)
  have h4 : p true 0 2 := Classical.byContradiction (fun t => c8921 h t _x31 _x40 _x26 _x29)
  have h5 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h7 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h8 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h7)
  have h9 : ¬ p true 2 5 := fun t => c9071 h t _x6 _x28 _x24 h0 _x15 _x31 _x40 _x26 _x29
  have h10 : p false 3 5 := Classical.byContradiction (fun t => c9073 h t _x6 _x28 _x1 h1 _x15 h3 h4 h5 h6 _x26 _x29)
  have h11 : ¬ p false 3 4 := fun t => c9075 h t h10 h9 _x6 _x28 _x15 _x31 _x40 _x26 _x29
  have h12 : p true 3 4 := Classical.byContradiction (fun t => c16 h h11 t)
  have h13 : ¬ p false 0 4 := fun t => c9076 h t h12 _x6 _x28 _x24 h0 _x15 _x31 _x40 _x26 _x29
  have h14 : p true 0 4 := Classical.byContradiction (fun t => c4 h h13 t)
  have h15 : ¬ p true 3 5 := fun t => c9077 h t h13 h11 h10 _x6 _x28 _x1 h1 h3 h4 h5 h6 _x26 _x29
  have h16 : p true 3 6 := Classical.byContradiction (fun t => c9078 h t h15 h14 h12 h9 _x28 h2 _x31 _x40 h7 _x29)
  have h17 : ¬ p true 5 6 := fun t => c313 h _x26 h4 _x28 _x29 h16 t
  have h18 : ¬ p true 2 6 := fun t => c151 h h14 h0 _x28 t h16 h12
  have h19 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h17)
  have h20 : p true 0 6 := Classical.byContradiction (fun t => c1890 h _x31 h9 h15 _x40 t h2 h18 h7)
  have h21 : ¬ p true 2 4 := fun t => c255 h h20 h14 t _x28 _x29 h16
  have h22 : ¬ p true 1 4 := fun t => c195 h h20 h4 _x28 t h12 h16
  have h23 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h21)
  have h24 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h22)
  have h25 : ¬ p false 0 5 := fun t => c496 h _x6 t h1 h23 h24 h3
  have h26 : ¬ p false 1 3 := fun t => c810 h h3 t h10 h1 h23 h8
  have h27 : ¬ p false 0 2 := fun t => c446 h _x6 t h23 h6 h5 h3
  have h28 : ¬ p false 2 3 := fun t => c854 h h3 h5 h10 t h23 h8
  have h29 : ¬ p false 3 6 := fun t => c8950 h h24 h25 h13 h27 _x1 h1 h19 h26 h23 _x15 t h5
  exact c985 h _x1 h27 h13 h25 h26 h28 h11 h29
theorem c9080 (_x16 : p false 3 4) (_x6 : ¬ p false 0 6) (_x24 : p true 0 3) (_x22 : p true 0 1) (_x15 : p false 2 6) (_x31 : ¬ p true 1 5) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t _x6 _x29)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c9069 h t _x15 _x31 _x40 _x26 _x29)
  have h3 : ¬ p true 1 6 := fun t => c9026 h t _x31 _x40 _x26 _x29
  have h4 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h3)
  have h5 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h6 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h7 : ¬ p false 1 4 := fun t => c838 h h4 t _x16 h0 h2 _x15
  have h8 : ¬ p false 2 4 := fun t => c856 h h4 h5 h0 _x16 t _x15
  have h9 : p true 1 4 := Classical.byContradiction (fun t => c9 h h7 t)
  have h10 : p true 2 4 := Classical.byContradiction (fun t => c13 h h8 t)
  have h11 : ¬ p true 2 5 := fun t => c111 h _x26 _x24 _x29 h9 h10 t
  have h12 : ¬ p true 2 6 := fun t => c231 h h1 _x24 _x29 h9 h10 t
  exact c8904 h h3 h12 h11 _x16 h9 _x22 h10 h1 _x31 _x40 h6 _x26
theorem c9081 (_x35 : p true 2 5) (_x37 : p true 3 4) (_x27 : p true 0 6) (_x28 : p true 1 2) (_x24 : p true 0 3) (_x22 : p true 0 1) (_x31 : ¬ p true 1 5) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 1 6 := fun t => c9026 h t _x31 _x40 _x26 _x29
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c8921 h t _x31 _x40 _x26 _x29)
  have h2 : ¬ p true 3 5 := fun t => c9036 h t _x22 _x28 _x24 _x35 _x31 _x40 _x26 _x29
  have h3 : ¬ p true 3 6 := fun t => c375 h _x27 _x26 _x35 _x28 _x29 t
  have h4 : ¬ p true 5 6 := fun t => c347 h _x27 _x24 _x29 _x28 _x35 t
  have h5 : ¬ p true 1 4 := fun t => c123 h _x26 _x24 _x37 t _x28 _x35
  have h6 : ¬ p true 2 4 := fun t => c39 h _x26 _x22 _x29 _x37 t _x35
  have h7 : ¬ p true 0 4 := fun t => c139 h _x26 t _x37 _x29 _x28 _x35
  have h8 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h4)
  have h9 : p true 2 6 := Classical.byContradiction (fun t => c1852 h h7 h5 h6 _x40 h0 t h3 h4)
  exact c6832 h _x37 _x22 _x26 _x35 h7 h9 h2 h5 h1 h8 _x27 _x29
theorem c9082 (_x38 : p true 3 5) (_x2 : ¬ p false 0 2) (_x4 : p false 0 4) (_x16 : ¬ p false 3 4) (_x6 : ¬ p false 0 6) (_x28 : p true 1 2) (_x1 : ¬ p false 0 1) (_x14 : p false 2 5) (_x15 : p false 2 6) (_x11 : p false 1 6) (_x23 : p true 0 2) (_x10 : p false 1 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t _x6 _x29)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h3)
  have h5 : ¬ p false 2 3 := fun t => c5792 h t _x29 _x38 _x23
  have h6 : ¬ p true 1 4 := fun t => c75 h _x26 _x23 _x28 t h0 _x38
  have h7 : ¬ p true 2 4 := fun t => c27 h _x26 h2 _x28 t h0 _x38
  have h8 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h6)
  have h9 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h7)
  have h10 : ¬ p false 0 5 := fun t => c472 h t _x4 h8 _x11 _x15 _x14
  have h11 : ¬ p false 3 6 := fun t => c832 h _x10 h8 h9 _x15 t h1
  exact c5806 h _x6 _x2 _x16 h11 _x1 _x14 h4 _x15 h10 h8 h5
theorem c9083 (_x4 : p false 0 4) (_x28 : p true 1 2) (_x24 : p true 0 3) (_x1 : ¬ p false 0 1) (_x15 : p false 2 6) (_x31 : ¬ p true 1 5) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : ¬ p false 0 6 := fun t => c9079 h t _x28 _x24 _x1 _x15 _x31 _x40 _x26 _x29
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c6 h h1 t)
  have h3 : ¬ p false 3 4 := fun t => c9080 h t h1 _x24 h0 _x15 _x31 _x40 _x26 _x29
  have h4 : p true 3 4 := Classical.byContradiction (fun t => c16 h h3 t)
  have h5 : ¬ p true 2 5 := fun t => c9081 h t h4 h2 _x28 _x24 h0 _x31 _x40 _x26 _x29
  have h6 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t h1 _x29)
  have h7 : p false 2 5 := Classical.byContradiction (fun t => c9069 h t _x15 _x31 _x40 _x26 _x29)
  have h8 : ¬ p true 1 6 := fun t => c9026 h t _x31 _x40 _x26 _x29
  have h9 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h8)
  have h10 : p true 0 2 := Classical.byContradiction (fun t => c8921 h t _x31 _x40 _x26 _x29)
  have h11 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h12 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h13 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h14 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h13)
  have h15 : ¬ p false 0 2 := fun t => c460 h _x4 t _x15 h9 h11 h12
  have h16 : ¬ p true 3 5 := fun t => c9082 h t h15 _x4 h3 h1 _x28 _x1 h7 _x15 h9 h10 h11 _x26 _x29
  have h17 : ¬ p true 2 4 := fun t => c6774 h _x28 h8 _x24 h5 h16 t h0 _x40 _x31 h4 h2 _x29
  have h18 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h17)
  have h19 : ¬ p false 1 3 := fun t => c810 h h9 t h6 h7 h18 h14
  have h20 : ¬ p false 0 5 := fun t => c480 h t _x4 h18 _x15 h9 h11
  have h21 : ¬ p false 2 3 := fun t => c854 h h9 h11 h6 t h18 h14
  have h22 : p false 3 6 := Classical.byContradiction (fun t => c975 h _x1 h15 h20 h1 h19 h21 h3 t)
  have h23 : ¬ p false 1 4 := fun t => c830 h h9 t h18 h7 h6 h22
  have h24 : p true 1 4 := Classical.byContradiction (fun t => c9 h h23 t)
  have h25 : ¬ p true 3 6 := fun t => c195 h h2 h10 _x28 h24 h4 t
  have h26 : ¬ p true 2 6 := fun t => c243 h h2 _x24 h4 h24 _x28 t
  exact c1887 h _x31 h5 h16 _x40 h8 h26 h25 h13
theorem c9084 (_x38 : p true 3 5) (_x4 : ¬ p false 0 4) (_x16 : ¬ p false 3 4) (_x6 : ¬ p false 0 6) (_x28 : p true 1 2) (_x14 : p false 2 5) (_x15 : p false 2 6) (_x11 : p false 1 6) (_x23 : p true 0 2) (_x10 : p false 1 5) (_x19 : p false 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t _x6 _x29)
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h4 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h4)
  have h6 : ¬ p false 2 3 := fun t => c5792 h t _x29 _x38 _x23
  have h7 : ¬ p true 2 4 := fun t => c135 h _x26 h0 t _x28 _x29 _x38
  have h8 : ¬ p true 1 4 := fun t => c75 h _x26 _x23 _x28 t h1 _x38
  have h9 : ¬ p true 5 6 := fun t => c311 h h3 _x23 _x28 _x29 _x38 t
  have h10 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h7)
  have h11 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h8)
  have h12 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h9)
  have h13 : ¬ p false 1 3 := fun t => c810 h _x11 t h2 _x14 h10 h5
  have h14 : ¬ p false 3 6 := fun t => c832 h _x10 h11 h10 _x15 t h2
  exact c8453 h _x6 h6 h13 h11 _x19 h14 _x4 _x16 _x15 h12 _x11 h10
theorem c9085 (_x28 : p true 1 2) (_x24 : p true 0 3) (_x1 : ¬ p false 0 1) (_x15 : p false 2 6) (_x31 : ¬ p true 1 5) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c9069 h t _x15 _x31 _x40 _x26 _x29)
  have h2 : ¬ p true 1 6 := fun t => c9026 h t _x31 _x40 _x26 _x29
  have h3 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h2)
  have h4 : p true 0 2 := Classical.byContradiction (fun t => c8921 h t _x31 _x40 _x26 _x29)
  have h5 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h7 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h8 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h7)
  have h9 : ¬ p false 0 6 := fun t => c9079 h t _x28 _x24 _x1 _x15 _x31 _x40 _x26 _x29
  have h10 : p true 0 6 := Classical.byContradiction (fun t => c6 h h9 t)
  have h11 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t h9 _x29)
  have h12 : ¬ p false 3 4 := fun t => c9080 h t h9 _x24 h0 _x15 _x31 _x40 _x26 _x29
  have h13 : p true 3 4 := Classical.byContradiction (fun t => c16 h h12 t)
  have h14 : ¬ p true 2 5 := fun t => c9081 h t h13 h10 _x28 _x24 h0 _x31 _x40 _x26 _x29
  have h15 : ¬ p false 0 4 := fun t => c9083 h t _x28 _x24 _x1 _x15 _x31 _x40 _x26 _x29
  have h16 : p true 0 4 := Classical.byContradiction (fun t => c4 h h15 t)
  have h17 : ¬ p true 3 5 := fun t => c9084 h t h15 h12 h9 _x28 h1 _x15 h3 h4 h5 h6 _x26 _x29
  have h18 : ¬ p true 2 4 := fun t => c6774 h _x28 h2 _x24 h14 h17 t h0 _x40 _x31 h13 h10 _x29
  have h19 : p true 3 6 := Classical.byContradiction (fun t => c9078 h t h17 h16 h13 h14 _x28 h2 _x31 _x40 h7 _x29)
  have h20 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h18)
  have h21 : ¬ p true 1 4 := fun t => c195 h h10 h4 _x28 t h13 h19
  have h22 : ¬ p false 1 3 := fun t => c810 h h3 t h11 h1 h20 h8
  have h23 : ¬ p false 2 3 := fun t => c854 h h3 h5 h11 t h20 h8
  have h24 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h21)
  have h25 : p false 3 6 := Classical.byContradiction (fun t => c8452 h _x1 h9 h23 h22 h24 h6 t h15 h12 _x15 h3)
  exact c832 h h5 h24 h20 _x15 h25 h11
theorem c9086 (_x16 : p false 3 4) (_x6 : p false 0 6) (_x7 : p false 1 2) (_x1 : ¬ p false 0 1) (_x14 : p false 2 5) (_x15 : p false 2 6) (_x11 : p false 1 6) (_x23 : p true 0 2) (_x10 : p false 1 5) (_x40 : ¬ p true 4 5) (_x41 : ¬ p true 4 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h1 : ¬ p false 0 4 := fun t => c482 h _x6 t h0 _x10 _x7 _x15
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h3 : ¬ p false 0 2 := fun t => c434 h _x6 t _x7 _x10 h0 h2
  have h4 : ¬ p false 3 5 := fun t => c766 h _x11 _x7 _x14 t _x16 h2
  have h5 : ¬ p false 2 3 := fun t => c850 h _x11 _x10 _x14 t _x16 h2
  have h6 : ¬ p false 3 6 := fun t => c770 h _x11 _x7 _x14 h0 _x16 t
  have h7 : p true 3 6 := Classical.byContradiction (fun t => c18 h h6 t)
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c9022 h _x16 t h5 _x1 h3 h1 _x7 h6 _x15 _x14 _x10 h2)
  have h9 : ¬ p false 1 4 := fun t => c494 h _x6 h8 _x14 _x7 t h2
  exact c7935 h _x41 _x40 _x23 h8 h7 _x29 h9 h4
theorem c9087 (_x13 : p false 2 4) (_x17 : ¬ p false 3 5) (_x16 : ¬ p false 3 4) (_x6 : p false 0 6) (_x7 : p false 1 2) (_x1 : ¬ p false 0 1) (_x15 : p false 2 6) (_x23 : p true 0 2) (_x10 : p false 1 5) (_x19 : p false 4 5) (_x20 : p false 4 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 0 4 := fun t => c482 h _x6 t _x19 _x10 _x7 _x15
  have h1 : ¬ p false 0 2 := fun t => c434 h _x6 t _x7 _x10 _x19 _x20
  have h2 : ¬ p false 0 5 := fun t => c490 h _x6 t _x10 _x7 _x13 _x20
  have h3 : ¬ p false 3 6 := fun t => c9055 h t _x13 _x1 _x7 _x15 _x10 _x19 _x20 _x29
  exact c9057 h _x17 _x16 h2 h1 h0 h3 _x1 _x23 _x29
theorem c9088 (_x17 : ¬ p false 3 5) (_x16 : ¬ p false 3 4) (_x6 : p false 0 6) (_x28 : ¬ p true 1 2) (_x1 : ¬ p false 0 1) (_x14 : p false 2 5) (_x15 : p false 2 6) (_x23 : p true 0 2) (_x10 : p false 1 5) (_x19 : p false 4 5) (_x20 : p false 4 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h1 : ¬ p false 0 4 := fun t => c482 h _x6 t _x19 _x10 h0 _x15
  have h2 : ¬ p false 0 2 := fun t => c434 h _x6 t h0 _x10 _x19 _x20
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h4 : ¬ p false 2 3 := fun t => c5792 h t _x29 h3 _x23
  have h5 : ¬ p false 2 4 := fun t => c9087 h t _x17 _x16 _x6 h0 _x1 _x15 _x23 _x10 _x19 _x20 _x29
  have h6 : p false 1 4 := Classical.byContradiction (fun t => c7246 h _x1 _x28 h5 _x29 t _x17)
  have h7 : ¬ p false 0 5 := fun t => c494 h _x6 t _x14 h0 h6 _x20
  have h8 : p false 3 6 := Classical.byContradiction (fun t => c9057 h _x17 _x16 h7 h2 h1 t _x1 _x23 _x29)
  have h9 : p false 1 3 := Classical.byContradiction (fun t => c986 h _x1 h2 h1 h7 t h4 _x16 _x17)
  exact c772 h h9 h0 _x14 _x19 _x20 h8
theorem c9089 (_x18 : p false 3 6) (_x38 : p true 3 5) (_x17 : p false 3 5) (_x7 : p false 1 2) (_x14 : p false 2 5) (_x23 : p true 0 2) (_x10 : p false 1 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h0)
  have h2 : ¬ p false 2 4 := fun t => c762 h _x10 _x7 t h1 _x18 _x17
  have h3 : ¬ p false 1 4 := fun t => c768 h t _x7 _x14 _x17 _x18 h1
  have h4 : p true 2 4 := Classical.byContradiction (fun t => c13 h h2 t)
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c9 h h3 t)
  exact c91 h _x26 _x23 h4 h5 _x29 _x38
theorem c9090 (_x38 : p true 3 5) (_x8 : ¬ p false 1 3) (_x12 : ¬ p false 2 3) (_x17 : p false 3 5) (_x16 : ¬ p false 3 4) (_x4 : ¬ p false 0 4) (_x6 : p false 0 6) (_x7 : p false 1 2) (_x1 : ¬ p false 0 1) (_x14 : p false 2 5) (_x23 : p true 0 2) (_x10 : p false 1 5) (_x19 : p false 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h2 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h2)
  have h4 : ¬ p false 0 2 := fun t => c434 h _x6 t _x7 _x10 _x19 h3
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h6 : ¬ p false 3 6 := fun t => c9089 h t _x38 _x17 _x7 _x14 _x23 _x10 _x26 _x29
  have h7 : p true 3 6 := Classical.byContradiction (fun t => c18 h h6 t)
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c985 h _x1 h4 _x4 t _x8 _x12 _x16 h6)
  have h9 : ¬ p false 2 4 := fun t => c490 h _x6 h8 _x10 _x7 t h3
  have h10 : p true 2 6 := Classical.byContradiction (fun t => c5578 h _x6 h8 h7 _x10 h2 h0 _x19 t h5 _x7 _x29 _x23 _x38)
  have h11 : p true 2 4 := Classical.byContradiction (fun t => c13 h h9 t)
  exact c713 h _x26 h1 h11 h10 h7 _x38
theorem c9091 (_x18 : p false 3 6) (_x38 : ¬ p true 3 5) (_x17 : p false 3 5) (_x35 : ¬ p true 2 5) (_x25 : p true 0 4) (_x7 : p false 1 2) (_x22 : p true 0 1) (_x14 : p false 2 5) (_x32 : ¬ p true 1 6) (_x23 : p true 0 2) (_x31 : ¬ p true 1 5) (_x40 : ¬ p true 4 5) (_x41 : ¬ p true 4 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h3 : ¬ p false 2 3 := fun t => c746 h h0 _x7 t _x17 h1 h2
  have h4 : p true 2 3 := Classical.byContradiction (fun t => c12 h h3 t)
  have h5 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h6 : ¬ p false 2 4 := fun t => c762 h h5 _x7 t h2 _x18 _x17
  have h7 : ¬ p false 1 4 := fun t => c768 h t _x7 _x14 _x17 _x18 h2
  have h8 : p true 2 4 := Classical.byContradiction (fun t => c13 h h6 t)
  have h9 : p true 1 4 := Classical.byContradiction (fun t => c9 h h7 t)
  have h10 : p true 3 6 := Classical.byContradiction (fun t => c9074 h t _x38 h9 h4 _x25 _x35 _x32 _x31 _x40 _x41 _x29)
  have h11 : ¬ p true 0 6 := fun t => c211 h t _x23 h8 h9 _x29 h10
  have h12 : ¬ p true 2 6 := fun t => c163 h _x25 _x22 _x29 h10 t h8
  exact c1890 h _x31 _x35 _x38 _x40 h11 _x32 h12 _x41
theorem c9092 (_x6 : p false 0 6) (_x28 : ¬ p true 1 2) (_x1 : ¬ p false 0 1) (_x15 : p false 2 6) (_x31 : ¬ p true 1 5) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c9069 h t _x15 _x31 _x40 _x26 _x29)
  have h3 : ¬ p true 1 6 := fun t => c9026 h t _x31 _x40 _x26 _x29
  have h4 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h3)
  have h5 : p true 0 2 := Classical.byContradiction (fun t => c8921 h t _x31 _x40 _x26 _x29)
  have h6 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h7 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h8 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h9 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h8)
  have h10 : ¬ p false 0 2 := fun t => c434 h _x6 t h0 h6 h7 h9
  have h11 : ¬ p false 0 4 := fun t => c482 h _x6 t h7 h6 h0 _x15
  have h12 : p true 0 4 := Classical.byContradiction (fun t => c4 h h11 t)
  have h13 : ¬ p true 2 5 := fun t => c9059 h _x1 h12 h0 t _x15 _x31 _x40 _x26 _x29
  have h14 : ¬ p false 3 4 := fun t => c9086 h t _x6 h0 _x1 h2 _x15 h4 h5 h6 _x40 h8 _x29
  have h15 : p false 3 5 := Classical.byContradiction (fun t => c9088 h t h14 _x6 _x28 _x1 h2 _x15 h5 h6 h7 h9 _x29)
  have h16 : ¬ p false 2 3 := fun t => c746 h h4 h0 t h15 h7 h9
  have h17 : ¬ p false 1 3 := fun t => c784 h t h0 _x15 h9 h7 h15
  have h18 : ¬ p true 3 5 := fun t => c9090 h t h17 h16 h15 h14 h11 _x6 h0 _x1 h2 h5 h6 h7 _x26 _x29
  have h19 : ¬ p false 3 6 := fun t => c9091 h t h18 h15 h13 h12 h0 h1 h2 h3 h5 _x31 _x40 h8 _x29
  have h20 : p true 3 6 := Classical.byContradiction (fun t => c18 h h19 t)
  have h21 : p false 0 5 := Classical.byContradiction (fun t => c985 h _x1 h10 h11 t h17 h16 h14 h19)
  have h22 : ¬ p false 1 4 := fun t => c494 h _x6 h21 h2 h0 t h9
  have h23 : ¬ p false 2 4 := fun t => c490 h _x6 h21 h6 h0 t h9
  have h24 : p true 1 4 := Classical.byContradiction (fun t => c9 h h22 t)
  have h25 : p true 2 4 := Classical.byContradiction (fun t => c13 h h23 t)
  have h26 : ¬ p true 2 6 := fun t => c223 h h12 h5 t h20 _x29 h24
  have h27 : ¬ p true 0 6 := fun t => c211 h t h5 h25 h24 _x29 h20
  exact c1890 h _x31 h13 h18 _x40 h27 h3 h26 h8
theorem c9093 (_x4 : p false 0 4) (_x24 : p true 0 3) (_x1 : ¬ p false 0 1) (_x15 : p false 2 6) (_x31 : ¬ p true 1 5) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 1 2 := fun t => c9085 h t _x24 _x1 _x15 _x31 _x40 _x26 _x29
  have h1 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h0)
  have h2 : ¬ p true 1 6 := fun t => c9026 h t _x31 _x40 _x26 _x29
  have h3 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h2)
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h5 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h5)
  have h7 : ¬ p false 0 6 := fun t => c9092 h t h0 _x1 _x15 _x31 _x40 _x26 _x29
  have h8 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t h7 _x29)
  have h9 : ¬ p false 2 3 := fun t => c746 h h3 h1 t h8 h4 h6
  have h10 : p true 2 3 := Classical.byContradiction (fun t => c12 h h9 t)
  have h11 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h12 : ¬ p false 3 4 := fun t => c9080 h t h7 _x24 h11 _x15 _x31 _x40 _x26 _x29
  have h13 : p true 3 4 := Classical.byContradiction (fun t => c16 h h12 t)
  have h14 : ¬ p false 1 3 := fun t => c784 h t h1 _x15 h6 h4 h8
  have h15 : p true 0 6 := Classical.byContradiction (fun t => c6 h h7 t)
  have h16 : p false 2 5 := Classical.byContradiction (fun t => c9069 h t _x15 _x31 _x40 _x26 _x29)
  have h17 : p true 0 2 := Classical.byContradiction (fun t => c8921 h t _x31 _x40 _x26 _x29)
  have h18 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h19 : ¬ p false 0 2 := fun t => c460 h _x4 t _x15 h3 h18 h4
  have h20 : ¬ p false 0 5 := fun t => c486 h t _x4 h6 h3 h1 h16
  have h21 : ¬ p false 1 4 := fun t => c8995 h h1 h19 t h9 h8 _x4 _x15 h16 h18 h6
  have h22 : p false 3 6 := Classical.byContradiction (fun t => c975 h _x1 h19 h20 h7 h14 h9 h12 t)
  have h23 : p true 1 4 := Classical.byContradiction (fun t => c9 h h21 t)
  have h24 : ¬ p false 2 4 := fun t => c762 h h18 h1 t h6 h22 h8
  have h25 : ¬ p true 3 5 := fun t => c9089 h h22 t h8 h1 h16 h17 h18 _x26 _x29
  have h26 : ¬ p true 2 6 := fun t => c171 h h15 h11 h23 h13 h10 t
  have h27 : p true 2 4 := Classical.byContradiction (fun t => c13 h h24 t)
  have h28 : p true 3 6 := Classical.byContradiction (fun t => c6781 h h25 h2 h5 t h26 h27 h11 _x40 _x31 h13 _x29)
  exact c211 h h15 h17 h27 h23 _x29 h28
theorem c9094 (_x18 : ¬ p false 3 6) (_x4 : ¬ p false 0 4) (_x8 : ¬ p false 1 3) (_x12 : ¬ p false 2 3) (_x16 : ¬ p false 3 4) (_x6 : ¬ p false 0 6) (_x7 : p false 1 2) (_x1 : ¬ p false 0 1) (_x11 : p false 1 6) (_x10 : p false 1 5) (_x19 : p false 4 5) (_x20 : p false 4 6) : False := by
  have h0 : p false 0 2 := Classical.byContradiction (fun t => c980 h _x1 t _x4 _x6 _x8 _x12 _x16 _x18)
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c5794 h _x8 _x1 _x4 _x16 _x18 t _x19 _x7 _x10 _x20 _x12)
  exact c438 h h1 h0 _x7 _x11 _x20 _x19
theorem c9095 (_x24 : p true 0 3) (_x1 : ¬ p false 0 1) (_x15 : p false 2 6) (_x31 : ¬ p true 1 5) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c9069 h t _x15 _x31 _x40 _x26 _x29)
  have h2 : ¬ p true 1 6 := fun t => c9026 h t _x31 _x40 _x26 _x29
  have h3 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h2)
  have h4 : p true 0 2 := Classical.byContradiction (fun t => c8921 h t _x31 _x40 _x26 _x29)
  have h5 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h7 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h8 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h7)
  have h9 : ¬ p true 1 2 := fun t => c9085 h t _x24 _x1 _x15 _x31 _x40 _x26 _x29
  have h10 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h9)
  have h11 : ¬ p false 0 6 := fun t => c9092 h t h9 _x1 _x15 _x31 _x40 _x26 _x29
  have h12 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t h11 _x29)
  have h13 : ¬ p false 3 4 := fun t => c9080 h t h11 _x24 h0 _x15 _x31 _x40 _x26 _x29
  have h14 : ¬ p false 2 3 := fun t => c746 h h3 h10 t h12 h6 h8
  have h15 : ¬ p false 1 3 := fun t => c784 h t h10 _x15 h8 h6 h12
  have h16 : ¬ p false 0 4 := fun t => c9093 h t _x24 _x1 _x15 _x31 _x40 _x26 _x29
  have h17 : p true 0 4 := Classical.byContradiction (fun t => c4 h h16 t)
  have h18 : ¬ p true 2 5 := fun t => c9059 h _x1 h17 h10 t _x15 _x31 _x40 _x26 _x29
  have h19 : p false 3 6 := Classical.byContradiction (fun t => c9094 h t h16 h15 h14 h13 h11 h10 _x1 h3 h5 h6 h8)
  have h20 : ¬ p true 3 5 := fun t => c9089 h h19 t h12 h10 h1 h4 h5 _x26 _x29
  exact c9091 h h19 h20 h12 h18 h17 h10 h0 h1 h2 h4 _x31 _x40 h7 _x29
theorem c9096 (_x6 : p false 0 6) (_x1 : ¬ p false 0 1) (_x15 : p false 2 6) (_x31 : ¬ p true 1 5) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 3 := fun t => c9095 h t _x1 _x15 _x31 _x40 _x26 _x29
  have h1 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h0)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c9069 h t _x15 _x31 _x40 _x26 _x29)
  have h4 : ¬ p true 1 6 := fun t => c9026 h t _x31 _x40 _x26 _x29
  have h5 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h4)
  have h6 : p true 0 2 := Classical.byContradiction (fun t => c8921 h t _x31 _x40 _x26 _x29)
  have h7 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h8 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h9 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h10 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h9)
  have h11 : ¬ p false 3 4 := fun t => c566 h _x6 h1 t h8 h7 h5
  have h12 : p true 1 2 := Classical.byContradiction (fun t => c9092 h _x6 t _x1 _x15 _x31 _x40 _x26 _x29)
  have h13 : p true 3 4 := Classical.byContradiction (fun t => c16 h h11 t)
  have h14 : p false 3 5 := Classical.byContradiction (fun t => c9073 h t _x6 h12 _x1 h3 _x15 h5 h6 h7 h8 _x26 _x29)
  have h15 : ¬ p false 0 4 := fun t => c692 h t h1 h14 h3 _x15 h10
  have h16 : ¬ p false 2 4 := fun t => c694 h _x6 h1 h14 h8 t _x15
  have h17 : ¬ p false 1 4 := fun t => c570 h _x6 h1 h14 h7 t h10
  have h18 : p true 0 4 := Classical.byContradiction (fun t => c4 h h15 t)
  have h19 : ¬ p true 3 5 := fun t => c9077 h t h15 h11 h14 _x6 h12 _x1 h3 h5 h6 h7 h8 _x26 _x29
  have h20 : p true 2 4 := Classical.byContradiction (fun t => c13 h h16 t)
  have h21 : p true 1 4 := Classical.byContradiction (fun t => c9 h h17 t)
  have h22 : ¬ p true 2 5 := fun t => c139 h _x26 h18 h13 _x29 h12 t
  have h23 : p true 3 6 := Classical.byContradiction (fun t => c9078 h t h19 h18 h13 h22 h12 h4 _x31 _x40 h9 _x29)
  have h24 : ¬ p true 2 6 := fun t => c163 h h18 h2 _x29 h23 t h20
  have h25 : ¬ p true 0 6 := fun t => c195 h t h6 h12 h21 h13 h23
  exact c1890 h _x31 h22 h19 _x40 h25 h4 h24 h9
theorem c9097 (_x16 : p false 3 4) (_x1 : ¬ p false 0 1) (_x15 : p false 2 6) (_x31 : ¬ p true 1 5) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h0)
  have h2 : ¬ p true 0 3 := fun t => c9095 h t _x1 _x15 _x31 _x40 _x26 _x29
  have h3 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h2)
  have h4 : p false 2 5 := Classical.byContradiction (fun t => c9069 h t _x15 _x31 _x40 _x26 _x29)
  have h5 : ¬ p false 0 6 := fun t => c9096 h t _x1 _x15 _x31 _x40 _x26 _x29
  have h6 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t h5 _x29)
  have h7 : ¬ p false 0 4 := fun t => c692 h t h3 h6 h4 _x15 h1
  have h8 : p true 0 4 := Classical.byContradiction (fun t => c4 h h7 t)
  have h9 : p true 0 6 := Classical.byContradiction (fun t => c6 h h5 t)
  have h10 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h11 : ¬ p true 1 6 := fun t => c9026 h t _x31 _x40 _x26 _x29
  have h12 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h11)
  have h13 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h14 : ¬ p false 2 3 := fun t => c850 h h12 h13 h4 t _x16 h1
  have h15 : ¬ p false 1 4 := fun t => c838 h h12 t _x16 h6 h4 _x15
  have h16 : ¬ p false 2 4 := fun t => c856 h h12 h13 h6 _x16 t _x15
  have h17 : p true 2 3 := Classical.byContradiction (fun t => c12 h h14 t)
  have h18 : p true 1 4 := Classical.byContradiction (fun t => c9 h h15 t)
  have h19 : p true 2 4 := Classical.byContradiction (fun t => c13 h h16 t)
  have h20 : ¬ p true 2 5 := fun t => c133 h _x26 h8 h18 _x29 h17 t
  have h21 : p true 2 6 := Classical.byContradiction (fun t => c8904 h h11 t h20 _x16 h18 h10 h19 h9 _x31 _x40 h0 _x26)
  exact c253 h h9 h8 h18 _x29 h17 h21
theorem c9098 (_x28 : p true 1 2) (_x1 : ¬ p false 0 1) (_x15 : p false 2 6) (_x31 : ¬ p true 1 5) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 0 6 := fun t => c9096 h t _x1 _x15 _x31 _x40 _x26 _x29
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c6 h h0 t)
  have h2 : ¬ p true 1 6 := fun t => c9026 h t _x31 _x40 _x26 _x29
  have h3 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h3)
  have h5 : ¬ p true 0 3 := fun t => c9095 h t _x1 _x15 _x31 _x40 _x26 _x29
  have h6 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h5)
  have h7 : p false 2 5 := Classical.byContradiction (fun t => c9069 h t _x15 _x31 _x40 _x26 _x29)
  have h8 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t h0 _x29)
  have h9 : ¬ p false 0 4 := fun t => c692 h t h6 h8 h7 _x15 h4
  have h10 : p true 0 4 := Classical.byContradiction (fun t => c4 h h9 t)
  have h11 : p true 0 2 := Classical.byContradiction (fun t => c8921 h t _x31 _x40 _x26 _x29)
  have h12 : ¬ p false 3 4 := fun t => c9097 h t _x1 _x15 _x31 _x40 _x26 _x29
  have h13 : p true 3 4 := Classical.byContradiction (fun t => c16 h h12 t)
  have h14 : ¬ p true 3 5 := fun t => c5844 h h6 h2 h10 h13 h1 _x29 h11 t
  have h15 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h2)
  have h16 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h17 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h18 : ¬ p true 2 5 := fun t => c139 h _x26 h10 h13 _x29 _x28 t
  have h19 : p true 3 6 := Classical.byContradiction (fun t => c9078 h t h14 h10 h13 h18 _x28 h2 _x31 _x40 h3 _x29)
  have h20 : ¬ p true 5 6 := fun t => c313 h _x26 h11 _x28 _x29 h19 t
  have h21 : ¬ p true 2 4 := fun t => c255 h h1 h10 t _x28 _x29 h19
  have h22 : ¬ p true 1 4 := fun t => c195 h h1 h11 _x28 t h13 h19
  have h23 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h20)
  have h24 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h21)
  have h25 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h22)
  have h26 : ¬ p false 1 3 := fun t => c810 h h15 t h8 h7 h24 h4
  have h27 : ¬ p false 2 3 := fun t => c854 h h15 h16 h8 t h24 h4
  have h28 : p false 3 6 := Classical.byContradiction (fun t => c8453 h h0 h27 h26 h25 h17 t h9 h12 _x15 h23 h15 h24)
  exact c830 h h15 h25 h24 h7 h8 h28
theorem c9099 (_x1 : ¬ p false 0 1) (_x15 : p false 2 6) (_x31 : ¬ p true 1 5) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 5 := Classical.byContradiction (fun t => c9069 h t _x15 _x31 _x40 _x26 _x29)
  have h1 : ¬ p true 1 6 := fun t => c9026 h t _x31 _x40 _x26 _x29
  have h2 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h1)
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c8921 h t _x31 _x40 _x26 _x29)
  have h4 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h6 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h6)
  have h8 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h9 : ¬ p true 0 3 := fun t => c9095 h t _x1 _x15 _x31 _x40 _x26 _x29
  have h10 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h9)
  have h11 : ¬ p false 0 6 := fun t => c9096 h t _x1 _x15 _x31 _x40 _x26 _x29
  have h12 : p true 0 6 := Classical.byContradiction (fun t => c6 h h11 t)
  have h13 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t h11 _x29)
  have h14 : ¬ p false 0 4 := fun t => c692 h t h10 h13 h0 _x15 h7
  have h15 : p true 0 4 := Classical.byContradiction (fun t => c4 h h14 t)
  have h16 : ¬ p false 3 4 := fun t => c9097 h t _x1 _x15 _x31 _x40 _x26 _x29
  have h17 : p true 3 4 := Classical.byContradiction (fun t => c16 h h16 t)
  have h18 : ¬ p true 3 5 := fun t => c5844 h h10 h1 h15 h17 h12 _x29 h3 t
  have h19 : ¬ p true 1 2 := fun t => c9098 h t _x1 _x15 _x31 _x40 _x26 _x29
  have h20 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h19)
  have h21 : ¬ p false 2 3 := fun t => c746 h h2 h20 t h13 h5 h7
  have h22 : ¬ p false 1 3 := fun t => c784 h t h20 _x15 h7 h5 h13
  have h23 : p false 3 6 := Classical.byContradiction (fun t => c9094 h t h14 h22 h21 h16 h11 h20 _x1 h2 h4 h5 h7)
  have h24 : ¬ p true 2 5 := fun t => c9059 h _x1 h15 h20 t _x15 _x31 _x40 _x26 _x29
  exact c9091 h h23 h18 h13 h24 h15 h20 h8 h0 h1 h3 _x31 _x40 h6 _x29
theorem c9100 (_x17 : ¬ p false 3 5) (_x1 : p false 0 1) (_x14 : p false 2 5) (_x15 : p false 2 6) (_x10 : p false 1 5) (_x19 : p false 4 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h1 : ¬ p false 2 4 := fun t => c410 h h0 _x1 _x10 _x19 t _x15
  have h2 : ¬ p false 1 4 := fun t => c398 h h0 _x1 t _x19 _x14 _x15
  exact c7543 h h1 _x29 h2 _x17
theorem c9101 (_x16 : p false 3 4) (_x15 : p false 2 6) (_x31 : ¬ p true 1 5) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c9069 h t _x15 _x31 _x40 _x26 _x29)
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c9099 h t _x15 _x31 _x40 _x26 _x29)
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c9100 h t h3 h2 _x15 h1 h0 _x29)
  have h5 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h5)
  have h7 : ¬ p false 0 4 := fun t => c408 h t h3 h1 h2 _x15 h6
  have h8 : p true 0 4 := Classical.byContradiction (fun t => c4 h h7 t)
  have h9 : ¬ p true 1 6 := fun t => c9026 h t _x31 _x40 _x26 _x29
  have h10 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h9)
  have h11 : p true 0 2 := Classical.byContradiction (fun t => c8921 h t _x31 _x40 _x26 _x29)
  have h12 : ¬ p false 2 3 := fun t => c850 h h10 h1 h2 t _x16 h6
  have h13 : p true 2 3 := Classical.byContradiction (fun t => c12 h h12 t)
  have h14 : ¬ p false 0 6 := fun t => c526 h t h3 h1 h4 _x16 h6
  have h15 : ¬ p false 1 2 := fun t => c766 h h10 t h2 h4 _x16 h6
  have h16 : ¬ p false 1 4 := fun t => c838 h h10 t _x16 h4 h2 _x15
  have h17 : ¬ p false 2 4 := fun t => c856 h h10 h1 h4 _x16 t _x15
  have h18 : p true 0 6 := Classical.byContradiction (fun t => c6 h h14 t)
  have h19 : p true 1 2 := Classical.byContradiction (fun t => c7 h h15 t)
  have h20 : p true 1 4 := Classical.byContradiction (fun t => c9 h h16 t)
  have h21 : p true 2 4 := Classical.byContradiction (fun t => c13 h h17 t)
  have h22 : ¬ p true 2 5 := fun t => c133 h _x26 h8 h20 _x29 h13 t
  have h23 : ¬ p true 3 5 := fun t => c131 h _x26 h8 h20 h19 h13 t
  have h24 : p true 3 6 := Classical.byContradiction (fun t => c9074 h t h23 h20 h13 h8 h22 h9 _x31 _x40 h5 _x29)
  exact c211 h h18 h11 h21 h20 _x29 h24
theorem c9102 (_x6 : p false 0 6) (_x15 : p false 2 6) (_x31 : ¬ p true 1 5) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h1 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h1)
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c9099 h t _x15 _x31 _x40 _x26 _x29)
  have h4 : ¬ p true 1 6 := fun t => c9026 h t _x31 _x40 _x26 _x29
  have h5 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h4)
  have h6 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h7 : p false 2 5 := Classical.byContradiction (fun t => c9069 h t _x15 _x31 _x40 _x26 _x29)
  have h8 : p false 3 5 := Classical.byContradiction (fun t => c9100 h t h3 h7 _x15 h6 h0 _x29)
  have h9 : ¬ p false 0 3 := fun t => c544 h t h3 h5 h2 h0 h8
  have h10 : p true 0 3 := Classical.byContradiction (fun t => c3 h h9 t)
  have h11 : ¬ p false 0 4 := fun t => c408 h t h3 h6 h7 _x15 h2
  have h12 : p true 0 4 := Classical.byContradiction (fun t => c4 h h11 t)
  have h13 : p true 0 2 := Classical.byContradiction (fun t => c8921 h t _x31 _x40 _x26 _x29)
  have h14 : ¬ p false 2 4 := fun t => c410 h _x6 h3 h6 h0 t _x15
  have h15 : ¬ p false 1 2 := fun t => c386 h _x6 h3 t h7 h0 h2
  have h16 : ¬ p false 1 4 := fun t => c398 h _x6 h3 t h0 h7 _x15
  have h17 : ¬ p false 2 3 := fun t => c290 h _x6 h3 h6 h8 t _x15
  have h18 : p true 2 4 := Classical.byContradiction (fun t => c13 h h14 t)
  have h19 : p true 1 2 := Classical.byContradiction (fun t => c7 h h15 t)
  have h20 : p true 1 4 := Classical.byContradiction (fun t => c9 h h16 t)
  have h21 : p true 2 3 := Classical.byContradiction (fun t => c12 h h17 t)
  have h22 : ¬ p true 3 5 := fun t => c135 h _x26 h12 h18 h19 _x29 t
  have h23 : ¬ p true 2 5 := fun t => c111 h _x26 h10 _x29 h20 h18 t
  have h24 : p true 3 6 := Classical.byContradiction (fun t => c9074 h t h22 h20 h21 h12 h23 h4 _x31 _x40 h1 _x29)
  have h25 : ¬ p true 0 6 := fun t => c211 h t h13 h18 h20 _x29 h24
  have h26 : ¬ p true 2 6 := fun t => c223 h h12 h13 t h24 _x29 h20
  exact c1890 h _x31 h23 h22 _x40 h25 h4 h26 h1
theorem c9103 (_x28 : p true 1 2) (_x15 : p false 2 6) (_x31 : ¬ p true 1 5) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 0 6 := fun t => c9102 h t _x15 _x31 _x40 _x26 _x29
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c6 h h0 t)
  have h2 : ¬ p false 3 4 := fun t => c9101 h t _x15 _x31 _x40 _x26 _x29
  have h3 : p true 3 4 := Classical.byContradiction (fun t => c16 h h2 t)
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h5 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h6 : p false 2 5 := Classical.byContradiction (fun t => c9069 h t _x15 _x31 _x40 _x26 _x29)
  have h7 : p false 0 1 := Classical.byContradiction (fun t => c9099 h t _x15 _x31 _x40 _x26 _x29)
  have h8 : p false 3 5 := Classical.byContradiction (fun t => c9100 h t h7 h6 _x15 h5 h4 _x29)
  have h9 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h10 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h9)
  have h11 : ¬ p false 0 4 := fun t => c408 h t h7 h5 h6 _x15 h10
  have h12 : p true 0 4 := Classical.byContradiction (fun t => c4 h h11 t)
  have h13 : ¬ p true 1 6 := fun t => c9026 h t _x31 _x40 _x26 _x29
  have h14 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h13)
  have h15 : p true 0 2 := Classical.byContradiction (fun t => c8921 h t _x31 _x40 _x26 _x29)
  have h16 : ¬ p true 3 5 := fun t => c9084 h t h11 h2 h0 _x28 h6 _x15 h14 h15 h5 h4 _x26 _x29
  have h17 : ¬ p true 2 5 := fun t => c139 h _x26 h12 h3 _x29 _x28 t
  have h18 : p true 3 6 := Classical.byContradiction (fun t => c9078 h t h16 h12 h3 h17 _x28 h13 _x31 _x40 h9 _x29)
  have h19 : ¬ p true 5 6 := fun t => c313 h _x26 h15 _x28 _x29 h18 t
  have h20 : ¬ p true 2 4 := fun t => c255 h h1 h12 t _x28 _x29 h18
  have h21 : ¬ p true 1 4 := fun t => c195 h h1 h15 _x28 t h3 h18
  have h22 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h19)
  have h23 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h20)
  have h24 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h21)
  have h25 : ¬ p false 1 3 := fun t => c810 h h14 t h8 h6 h23 h10
  have h26 : ¬ p false 2 3 := fun t => c854 h h14 h5 h8 t h23 h10
  have h27 : p false 3 6 := Classical.byContradiction (fun t => c8453 h h0 h26 h25 h24 h4 t h11 h2 _x15 h22 h14 h23)
  exact c830 h h14 h24 h23 h6 h8 h27
theorem c9104 (_x15 : p false 2 6) (_x31 : ¬ p true 1 5) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 1 6 := fun t => c9026 h t _x31 _x40 _x26 _x29
  have h1 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h0)
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c8921 h t _x31 _x40 _x26 _x29)
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h5 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h5)
  have h7 : p false 2 5 := Classical.byContradiction (fun t => c9069 h t _x15 _x31 _x40 _x26 _x29)
  have h8 : p false 0 1 := Classical.byContradiction (fun t => c9099 h t _x15 _x31 _x40 _x26 _x29)
  have h9 : ¬ p false 0 2 := fun t => c412 h t h8 h3 h4 h6 _x15
  have h10 : ¬ p false 0 4 := fun t => c408 h t h8 h3 h7 _x15 h6
  have h11 : p true 0 4 := Classical.byContradiction (fun t => c4 h h10 t)
  have h12 : p false 3 5 := Classical.byContradiction (fun t => c9100 h t h8 h7 _x15 h3 h4 _x29)
  have h13 : ¬ p false 0 3 := fun t => c544 h t h8 h1 h6 h4 h12
  have h14 : p true 0 3 := Classical.byContradiction (fun t => c3 h h13 t)
  have h15 : ¬ p false 3 4 := fun t => c9101 h t _x15 _x31 _x40 _x26 _x29
  have h16 : ¬ p false 0 6 := fun t => c9102 h t _x15 _x31 _x40 _x26 _x29
  have h17 : p true 0 6 := Classical.byContradiction (fun t => c6 h h16 t)
  have h18 : ¬ p true 1 2 := fun t => c9103 h t _x15 _x31 _x40 _x26 _x29
  have h19 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h18)
  have h20 : ¬ p false 2 3 := fun t => c746 h h1 h19 t h12 h4 h6
  have h21 : ¬ p false 1 3 := fun t => c784 h t h19 _x15 h6 h4 h12
  have h22 : ¬ p false 0 5 := fun t => c390 h t h8 h19 _x15 h6 h4
  have h23 : p true 2 3 := Classical.byContradiction (fun t => c12 h h20 t)
  have h24 : p false 3 6 := Classical.byContradiction (fun t => c965 h h9 h10 h22 h16 h21 h20 h15 t)
  have h25 : ¬ p false 2 4 := fun t => c762 h h3 h19 t h6 h24 h12
  have h26 : ¬ p false 1 4 := fun t => c768 h t h19 h7 h12 h24 h6
  have h27 : ¬ p true 3 5 := fun t => c9089 h h24 t h12 h19 h7 h2 h3 _x26 _x29
  have h28 : p true 2 4 := Classical.byContradiction (fun t => c13 h h25 t)
  have h29 : p true 1 4 := Classical.byContradiction (fun t => c9 h h26 t)
  have h30 : ¬ p true 2 5 := fun t => c111 h _x26 h14 _x29 h29 h28 t
  have h31 : p true 3 6 := Classical.byContradiction (fun t => c9074 h t h27 h29 h23 h11 h30 h0 _x31 _x40 h5 _x29)
  exact c211 h h17 h2 h28 h29 _x29 h31
theorem c9105 (_x28 : p true 1 2) (_x22 : p true 0 1) (_x17 : ¬ p false 3 5) (_x35 : p true 2 5) (_x31 : ¬ p true 1 5) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 2 6 := fun t => c9104 h t _x31 _x40 _x26 _x29
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c15 h h0 t)
  have h2 : ¬ p true 3 6 := fun t => c283 h _x26 _x22 _x29 t h1 _x35
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h2)
  have h4 : p true 0 2 := Classical.byContradiction (fun t => c8921 h t _x31 _x40 _x26 _x29)
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h6 : ¬ p false 2 3 := fun t => c5792 h t _x29 h5 h4
  have h7 : p true 2 3 := Classical.byContradiction (fun t => c12 h h6 t)
  have h8 : ¬ p true 5 6 := fun t => c277 h _x26 _x22 _x29 h7 h1 t
  have h9 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h8)
  have h10 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h11 : ¬ p true 1 6 := fun t => c9026 h t _x31 _x40 _x26 _x29
  have h12 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h11)
  have h13 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h14 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h15 : p false 1 4 := Classical.byContradiction (fun t => c7932 h _x28 _x29 t _x17)
  have h16 : ¬ p true 0 3 := fun t => c9036 h h5 _x22 _x28 t _x35 _x31 _x40 _x26 _x29
  have h17 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h16)
  have h18 : ¬ p false 3 4 := fun t => c566 h h10 h17 t h14 h13 h12
  have h19 : ¬ p false 0 4 := fun t => c584 h t h17 h3 h9 h13 h15
  have h20 : p true 3 4 := Classical.byContradiction (fun t => c16 h h18 t)
  have h21 : p true 0 4 := Classical.byContradiction (fun t => c4 h h19 t)
  exact c139 h _x26 h21 h20 _x29 _x28 _x35
theorem c9106 (_x34 : p true 2 4) (_x39 : ¬ p true 3 6) (_x27 : ¬ p true 0 6) (_x42 : ¬ p true 5 6) (_x22 : p true 0 1) (_x33 : p true 2 3) (_x38 : p true 3 5) (_x35 : p true 2 5) (_x32 : ¬ p true 1 6) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 1 4 := fun t => c47 h _x26 _x22 t _x34 _x33 _x38
  have h1 : ¬ p true 3 4 := fun t => c39 h _x26 _x22 _x29 t _x34 _x35
  have h2 : ¬ p true 0 4 := fun t => c43 h t _x22 _x29 _x38 _x35 _x34
  exact c1849 h h2 h0 h1 _x40 _x27 _x32 _x39 _x42
theorem c9107 (_x1 : ¬ p false 0 1) (_x17 : ¬ p false 3 5) (_x35 : p true 2 5) (_x31 : ¬ p true 1 5) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c8921 h t _x31 _x40 _x26 _x29)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : ¬ p false 2 3 := fun t => c5792 h t _x29 h1 h0
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c12 h h2 t)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h5 : ¬ p false 2 6 := fun t => c9104 h t _x31 _x40 _x26 _x29
  have h6 : p true 2 6 := Classical.byContradiction (fun t => c15 h h5 t)
  have h7 : ¬ p true 1 6 := fun t => c9026 h t _x31 _x40 _x26 _x29
  have h8 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h9 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h10 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h11 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h10)
  have h12 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h13 : ¬ p true 5 6 := fun t => c277 h _x26 h12 _x29 h3 h6 t
  have h14 : ¬ p true 0 6 := fun t => c279 h t h12 _x29 h1 _x35 h6
  have h15 : ¬ p true 3 6 := fun t => c283 h _x26 h12 _x29 t h6 _x35
  have h16 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h13)
  have h17 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h15)
  have h18 : ¬ p true 1 2 := fun t => c9105 h t h12 _x17 _x35 _x31 _x40 _x26 _x29
  have h19 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h18)
  have h20 : ¬ p false 0 2 := fun t => c434 h h4 t h19 h8 h9 h11
  have h21 : ¬ p true 2 4 := fun t => c9106 h t h15 h14 h13 h12 h3 h1 _x35 h7 _x40 _x26 _x29
  have h22 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h21)
  have h23 : ¬ p false 0 5 := fun t => c490 h h4 t h8 h19 h22 h11
  have h24 : ¬ p false 0 4 := fun t => c474 h h4 t h22 h19 h8 h16
  have h25 : ¬ p false 3 4 := fun t => c756 h h8 h19 h22 t h17 h16
  have h26 : ¬ p false 1 3 := fun t => c760 h t h19 h22 h9 h16 h17
  exact c986 h _x1 h20 h24 h23 h26 h2 h25 _x17
theorem c9108 (_x13 : p false 2 4) (_x21 : p false 5 6) (_x16 : p false 3 4) (_x1 : p false 0 1) (_x6 : p false 0 6) (_x17 : ¬ p false 3 5) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) (_x11 : p false 1 6) (_x10 : p false 1 5) (_x19 : p false 4 5) : False := by
  have h0 : ¬ p false 1 3 := fun t => c502 h _x6 _x1 t _x16 _x19 _x21
  have h1 : ¬ p false 3 6 := fun t => c530 h _x6 _x1 _x10 _x19 _x16 t
  have h2 : ¬ p false 0 3 := fun t => c566 h _x6 t _x16 _x19 _x10 _x11
  have h3 : ¬ p false 1 2 := fun t => c382 h _x6 _x1 t _x13 _x19 _x21
  have h4 : ¬ p false 0 2 := fun t => c446 h _x6 t _x13 _x19 _x10 _x11
  exact c1424 h h4 h3 _x14 _x15 h2 h0 _x17 h1
theorem c9109 (_x21 : p false 5 6) (_x16 : p false 3 4) (_x17 : ¬ p false 3 5) (_x14 : ¬ p false 2 5) (_x31 : ¬ p true 1 5) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h3 : ¬ p true 1 6 := fun t => c9026 h t _x31 _x40 _x26 _x29
  have h4 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h3)
  have h5 : ¬ p false 0 3 := fun t => c566 h h1 t _x16 h2 h0 h4
  have h6 : p true 0 3 := Classical.byContradiction (fun t => c3 h h5 t)
  have h7 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h8 : p false 0 1 := Classical.byContradiction (fun t => c9107 h t _x17 h7 _x31 _x40 _x26 _x29)
  have h9 : ¬ p false 3 6 := fun t => c530 h h1 h8 h0 h2 _x16 t
  have h10 : ¬ p false 2 6 := fun t => c9104 h t _x31 _x40 _x26 _x29
  have h11 : ¬ p false 1 3 := fun t => c502 h h1 h8 t _x16 h2 _x21
  have h12 : ¬ p false 2 4 := fun t => c9108 h t _x21 _x16 h8 h1 _x17 _x14 h10 h4 h0 h2
  have h13 : p true 2 4 := Classical.byContradiction (fun t => c13 h h12 t)
  have h14 : p false 0 2 := Classical.byContradiction (fun t => c1419 h t h12 _x14 h10 h5 h11 _x17 h9)
  have h15 : p true 1 4 := Classical.byContradiction (fun t => c8872 h h13 t h1 h14 h0 _x40 _x26 _x29)
  exact c111 h _x26 h6 _x29 h15 h13 h7
theorem c9110 (_x25 : ¬ p true 0 4) (_x28 : ¬ p true 1 2) (_x42 : p true 5 6) (_x22 : ¬ p true 0 1) (_x39 : p true 3 6) (_x32 : ¬ p true 1 6) (_x23 : p true 0 2) (_x31 : ¬ p true 1 5) (_x40 : ¬ p true 4 5) (_x41 : ¬ p true 4 6) (_x26 : p true 0 5) : False := by
  have h0 : p true 3 4 := Classical.byContradiction (fun t => c1298 h _x22 _x28 _x31 _x32 _x25 t _x40 _x41)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c1299 h _x22 _x28 _x31 _x32 _x25 t _x40 _x41)
  exact c637 h _x26 _x23 h1 h0 _x39 _x42
theorem c9111 (_x16 : p false 3 4) (_x17 : ¬ p false 3 5) (_x14 : ¬ p false 2 5) (_x31 : ¬ p true 1 5) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c9107 h t _x17 h0 _x31 _x40 _x26 _x29)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h4 : ¬ p false 2 6 := fun t => c9104 h t _x31 _x40 _x26 _x29
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c15 h h4 t)
  have h6 : ¬ p true 1 6 := fun t => c9026 h t _x31 _x40 _x26 _x29
  have h7 : p true 0 2 := Classical.byContradiction (fun t => c8921 h t _x31 _x40 _x26 _x29)
  have h8 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h9 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h10 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h11 : ¬ p false 3 6 := fun t => c530 h h2 h1 h8 h9 _x16 t
  have h12 : p true 3 6 := Classical.byContradiction (fun t => c18 h h11 t)
  have h13 : ¬ p true 0 1 := fun t => c283 h _x26 t _x29 h12 h5 h0
  have h14 : ¬ p false 5 6 := fun t => c9109 h t _x16 _x17 _x14 _x31 _x40 _x26 _x29
  have h15 : p true 5 6 := Classical.byContradiction (fun t => c21 h h14 t)
  have h16 : ¬ p true 1 2 := fun t => c313 h _x26 h7 t _x29 h12 h15
  have h17 : p true 0 4 := Classical.byContradiction (fun t => c9110 h t h16 h15 h13 h12 h6 h7 _x31 _x40 h10 _x26)
  have h18 : ¬ p true 3 4 := fun t => c667 h h17 h7 h5 h15 h3 t
  have h19 : ¬ p true 2 4 := fun t => c713 h _x26 h17 t h5 h12 h3
  exact c1297 h h13 h16 _x31 h6 h19 h18 _x40 h10
theorem c9112 (_x13 : p false 2 4) (_x21 : p false 5 6) (_x8 : ¬ p false 1 3) (_x3 : ¬ p false 0 3) (_x4 : p false 0 4) (_x16 : ¬ p false 3 4) (_x1 : p false 0 1) (_x6 : p false 0 6) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) (_x11 : p false 1 6) (_x10 : p false 1 5) (_x19 : p false 4 5) : False := by
  have h0 : ¬ p false 1 2 := fun t => c382 h _x6 _x1 t _x13 _x19 _x21
  have h1 : ¬ p false 0 2 := fun t => c446 h _x6 t _x13 _x19 _x10 _x11
  exact c5154 h h1 _x8 _x14 _x1 _x4 _x15 _x16 _x11 _x19 _x3 h0
theorem c9113 (_x18 : p false 3 6) (_x28 : p true 1 2) (_x17 : ¬ p false 3 5) (_x14 : ¬ p false 2 5) (_x31 : ¬ p true 1 5) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : ¬ p false 3 4 := fun t => c9111 h t _x17 _x14 _x31 _x40 _x26 _x29
  have h2 : p true 3 4 := Classical.byContradiction (fun t => c16 h h1 t)
  have h3 : ¬ p true 0 4 := fun t => c139 h _x26 t h2 _x29 _x28 h0
  have h4 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h3)
  have h5 : p true 0 2 := Classical.byContradiction (fun t => c8921 h t _x31 _x40 _x26 _x29)
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h7 : ¬ p true 1 4 := fun t => c75 h _x26 h5 _x28 t h2 h6
  have h8 : p false 0 1 := Classical.byContradiction (fun t => c9107 h t _x17 h0 _x31 _x40 _x26 _x29)
  have h9 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h10 : ¬ p false 2 6 := fun t => c9104 h t _x31 _x40 _x26 _x29
  have h11 : p true 2 6 := Classical.byContradiction (fun t => c15 h h10 t)
  have h12 : ¬ p true 1 6 := fun t => c9026 h t _x31 _x40 _x26 _x29
  have h13 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h12)
  have h14 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h15 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h16 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h17 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h16)
  have h18 : ¬ p false 0 3 := fun t => c532 h t h8 h14 h15 h17 _x18
  have h19 : ¬ p false 1 3 := fun t => c602 h h9 h4 h15 h14 t _x18
  have h20 : p true 0 3 := Classical.byContradiction (fun t => c3 h h18 t)
  have h21 : ¬ p true 5 6 := fun t => c349 h _x26 h20 _x29 _x28 h11 t
  have h22 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h21)
  have h23 : ¬ p false 2 4 := fun t => c9112 h t h22 h19 h18 h4 h1 h8 h9 _x14 h10 h13 h14 h15
  have h24 : p true 2 4 := Classical.byContradiction (fun t => c13 h h23 t)
  have h25 : p false 0 2 := Classical.byContradiction (fun t => c1421 h t h23 _x14 h10 h18 h19 h1 _x17)
  exact c8872 h h24 h7 h9 h25 h14 _x40 _x26 _x29
theorem c9114 (_x13 : p false 2 4) (_x21 : p false 5 6) (_x18 : ¬ p false 3 6) (_x4 : p false 0 4) (_x16 : ¬ p false 3 4) (_x1 : p false 0 1) (_x6 : p false 0 6) (_x17 : ¬ p false 3 5) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) (_x11 : p false 1 6) (_x10 : p false 1 5) (_x19 : p false 4 5) (_x20 : p false 4 6) : False := by
  have h0 : ¬ p false 1 2 := fun t => c382 h _x6 _x1 t _x13 _x19 _x21
  have h1 : ¬ p false 0 2 := fun t => c446 h _x6 t _x13 _x19 _x10 _x11
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c1422 h h1 h0 _x14 _x15 t _x16 _x17 _x18)
  have h3 : p false 0 3 := Classical.byContradiction (fun t => c1423 h h1 h0 _x14 _x15 t _x16 _x17 _x18)
  exact c556 h _x4 h3 h2 _x10 _x21 _x20
theorem c9115 (_x28 : p true 1 2) (_x17 : ¬ p false 3 5) (_x14 : ¬ p false 2 5) (_x31 : ¬ p true 1 5) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 3 4 := fun t => c9111 h t _x17 _x14 _x31 _x40 _x26 _x29
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c16 h h0 t)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c9107 h t _x17 h2 _x31 _x40 _x26 _x29)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h6 : ¬ p false 2 6 := fun t => c9104 h t _x31 _x40 _x26 _x29
  have h7 : ¬ p true 1 6 := fun t => c9026 h t _x31 _x40 _x26 _x29
  have h8 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h7)
  have h9 : p true 0 2 := Classical.byContradiction (fun t => c8921 h t _x31 _x40 _x26 _x29)
  have h10 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h11 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h12 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h13 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h12)
  have h14 : ¬ p true 0 4 := fun t => c139 h _x26 t h1 _x29 _x28 h2
  have h15 : ¬ p true 1 4 := fun t => c75 h _x26 h9 _x28 t h1 h5
  have h16 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h14)
  have h17 : ¬ p false 3 6 := fun t => c9113 h t _x28 _x17 _x14 _x31 _x40 _x26 _x29
  have h18 : p true 3 6 := Classical.byContradiction (fun t => c18 h h17 t)
  have h19 : ¬ p true 5 6 := fun t => c313 h _x26 h9 _x28 _x29 h18 t
  have h20 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h19)
  have h21 : ¬ p false 2 4 := fun t => c9114 h t h20 h17 h16 h0 h3 h4 _x17 _x14 h6 h8 h10 h11 h13
  have h22 : p true 2 4 := Classical.byContradiction (fun t => c13 h h21 t)
  have h23 : p false 0 2 := Classical.byContradiction (fun t => c5967 h h17 _x14 h16 h21 h6 t h11 h20 h8 h0 _x17)
  exact c8872 h h22 h15 h4 h23 h10 _x40 _x26 _x29
theorem c9116 (_x34 : ¬ p true 2 4) (_x28 : ¬ p true 1 2) (_x37 : p true 3 4) (_x1 : p false 0 1) (_x6 : p false 0 6) (_x38 : p true 3 5) (_x31 : ¬ p true 1 5) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c8921 h t _x31 _x40 _x26 _x29)
  have h2 : ¬ p false 2 3 := fun t => c5792 h t _x29 _x38 h1
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c12 h h2 t)
  have h4 : ¬ p false 2 6 := fun t => c9104 h t _x31 _x40 _x26 _x29
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c15 h h4 t)
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h7 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h8 : ¬ p false 5 6 := fun t => c382 h _x6 _x1 h0 h7 h6 t
  have h9 : p true 5 6 := Classical.byContradiction (fun t => c21 h h8 t)
  have h10 : ¬ p true 0 1 := fun t => c277 h _x26 t _x29 h3 h5 h9
  have h11 : ¬ p true 0 4 := fun t => c717 h _x26 t _x37 h3 h5 h9
  exact c6060 h _x34 h11 h10 _x40 _x28 _x31 h5 _x26 h1 _x38 _x29
theorem c9117 (_x18 : p false 3 6) (_x27 : ¬ p true 0 6) (_x34 : p true 2 4) (_x28 : ¬ p true 1 2) (_x16 : ¬ p false 3 4) (_x1 : p false 0 1) (_x17 : ¬ p false 3 5) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) (_x31 : ¬ p true 1 5) (_x19 : p false 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h2 : ¬ p true 0 1 := fun t => c39 h _x26 t _x29 h1 _x34 h0
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h4 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h5 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h5)
  have h7 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h8 : ¬ p false 0 2 := fun t => c434 h h3 t h7 h4 _x19 h6
  have h9 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h10 : ¬ p false 0 3 := fun t => c532 h t _x1 h4 _x19 h6 _x18
  have h11 : p true 0 3 := Classical.byContradiction (fun t => c3 h h10 t)
  have h12 : ¬ p true 1 4 := fun t => c111 h _x26 h11 _x29 t _x34 h0
  have h13 : ¬ p true 5 6 := fun t => c685 h _x26 h11 h1 _x34 h9 t
  have h14 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h13)
  have h15 : p true 3 6 := Classical.byContradiction (fun t => c1398 h h2 _x28 h12 _x31 _x27 t h5 h13)
  have h16 : ¬ p false 2 4 := fun t => c382 h h3 _x1 h7 t _x19 h14
  have h17 : ¬ p true 0 4 := fun t => c721 h _x26 t h1 h15 h9 h0
  have h18 : p false 1 3 := Classical.byContradiction (fun t => c1421 h h8 h16 _x14 _x15 h10 t _x16 _x17)
  have h19 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h17)
  exact c602 h h3 h19 _x19 h4 h18 _x18
theorem c9118 (_x17 : ¬ p false 3 5) (_x14 : ¬ p false 2 5) (_x31 : ¬ p true 1 5) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : ¬ p false 2 6 := fun t => c9104 h t _x31 _x40 _x26 _x29
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h h1 t)
  have h3 : ¬ p true 1 6 := fun t => c9026 h t _x31 _x40 _x26 _x29
  have h4 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h3)
  have h5 : p true 0 2 := Classical.byContradiction (fun t => c8921 h t _x31 _x40 _x26 _x29)
  have h6 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h7 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h8 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h9 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h8)
  have h10 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h11 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h12 : p false 0 1 := Classical.byContradiction (fun t => c9107 h t _x17 h0 _x31 _x40 _x26 _x29)
  have h13 : ¬ p false 3 4 := fun t => c9111 h t _x17 _x14 _x31 _x40 _x26 _x29
  have h14 : p true 3 4 := Classical.byContradiction (fun t => c16 h h13 t)
  have h15 : ¬ p true 1 2 := fun t => c9115 h t _x17 _x14 _x31 _x40 _x26 _x29
  have h16 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h15)
  have h17 : ¬ p false 0 2 := fun t => c434 h h11 t h16 h6 h7 h9
  have h18 : p true 2 4 := Classical.byContradiction (fun t => c9116 h t h15 h14 h12 h11 h10 _x31 _x40 _x26 _x29)
  have h19 : ¬ p true 0 6 := fun t => c5946 h h2 h15 h18 h13 h5 _x17 t _x29
  have h20 : ¬ p false 3 6 := fun t => c9117 h t h19 h18 h15 h13 h12 _x17 _x14 h1 _x31 h7 _x26 _x29
  have h21 : p true 3 6 := Classical.byContradiction (fun t => c18 h h20 t)
  have h22 : ¬ p true 0 4 := fun t => c721 h _x26 t h14 h21 h2 h0
  have h23 : ¬ p true 5 6 := fun t => c637 h _x26 h5 h18 h14 h21 t
  have h24 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h22)
  have h25 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h23)
  have h26 : p false 2 4 := Classical.byContradiction (fun t => c5967 h h20 _x14 h24 t h1 h17 h7 h25 h4 h13 _x17)
  exact c9114 h h26 h25 h20 h24 h13 h12 h11 _x17 _x14 h1 h4 h6 h7 h9
theorem c9119 (_x13 : p false 2 4) (_x21 : p false 5 6) (_x3 : ¬ p false 0 3) (_x16 : p false 3 4) (_x6 : p false 0 6) (_x1 : ¬ p false 0 1) (_x17 : p false 3 5) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) (_x11 : p false 1 6) (_x10 : p false 1 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 0 4 := fun t => c598 h _x6 t _x16 _x17 _x10 _x11
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c4 h h0 t)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h5 : ¬ p true 3 6 := fun t => c283 h _x26 h4 _x29 t h3 h2
  have h6 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h5)
  have h7 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h8 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h7)
  have h9 : ¬ p false 1 2 := fun t => c754 h _x11 t _x13 _x16 _x17 _x21
  have h10 : ¬ p false 2 3 := fun t => c854 h _x11 _x10 _x17 t _x13 h8
  have h11 : p false 0 5 := Classical.byContradiction (fun t => c934 h _x1 _x3 h0 t h9 h10 _x14 _x15)
  have h12 : p true 2 3 := Classical.byContradiction (fun t => c12 h h10 t)
  have h13 : ¬ p false 1 4 := fun t => c612 h _x6 h11 _x10 t _x16 h6
  have h14 : ¬ p true 1 4 := fun t => c133 h _x26 h1 t _x29 h12 h2
  exact c9 h h13 h14
theorem c9120 (_x21 : p false 5 6) (_x16 : p false 3 4) (_x6 : p false 0 6) (_x1 : ¬ p false 0 1) (_x17 : p false 3 5) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) (_x11 : p false 1 6) (_x10 : p false 1 5) (_x19 : p false 4 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 0 3 := fun t => c566 h _x6 t _x16 _x19 _x10 _x11
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c3 h h0 t)
  have h2 : ¬ p false 0 4 := fun t => c598 h _x6 t _x16 _x17 _x10 _x11
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h6 : ¬ p true 3 6 := fun t => c283 h _x26 h5 _x29 t h4 h3
  have h7 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h6)
  have h8 : ¬ p false 2 4 := fun t => c9119 h t _x21 h0 _x16 _x6 _x1 _x17 _x14 _x15 _x11 _x10 _x26 _x29
  have h9 : p true 2 4 := Classical.byContradiction (fun t => c13 h h8 t)
  have h10 : ¬ p true 1 4 := fun t => c111 h _x26 h1 _x29 t h9 h3
  have h11 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h10)
  have h12 : ¬ p false 0 5 := fun t => c616 h _x6 t _x17 _x16 h11 _x11
  have h13 : p false 2 3 := Classical.byContradiction (fun t => c932 h _x1 h0 h2 h12 t h8 _x14 _x15)
  have h14 : p false 1 2 := Classical.byContradiction (fun t => c6900 h t h0 h12 h11 _x10 h8 _x21 _x14 h2 _x1 _x16)
  exact c752 h h11 h14 h13 h7 _x21 _x19
end A5.SevenCert
