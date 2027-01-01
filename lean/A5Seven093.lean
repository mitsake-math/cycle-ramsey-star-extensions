import A5Seven092
namespace A5.SevenCert
variable {p : Coloring} (h : Bad p)
include h
theorem c20109 (_x15 : p false 2 6) (_x1 : ¬ p false 0 1) (_x23 : ¬ p true 0 2) (_x22 : p true 0 1) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 0 6 := fun t => c20103 h t _x34 _x39 _x37
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h1)
  have h3 : ¬ p false 1 3 := fun t => c20108 h t _x15 _x1 _x23 _x22 _x34 _x39 _x37
  have h4 : p true 1 3 := Classical.byContradiction (fun t => c8 h h3 t)
  have h5 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t h1 h4)
  have h6 : p false 0 3 := Classical.byContradiction (fun t => c11931 h t h1 h4)
  exact c19016 h h0 h2 h5 h6 _x15
theorem c20110 (_x17 : p false 3 5) (_x1 : ¬ p false 0 1) (_x23 : ¬ p true 0 2) (_x22 : p true 0 1) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h3 : ¬ p false 2 6 := fun t => c20109 h t _x1 _x23 _x22 _x34 _x39 _x37
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c15 h h3 t)
  have h5 : ¬ p true 1 3 := fun t => c19507 h t h2 _x22 _x34 h4 _x39 _x37
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h5)
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h8 : ¬ p true 0 3 := fun t => c169 h t _x22 h7 _x34 h4 _x39
  have h9 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h8)
  have h10 : ¬ p false 0 4 := fun t => c18026 h t h9 h2 h6
  have h11 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h12 : ¬ p true 1 2 := fun t => c151 h h11 _x22 t h4 _x39 _x37
  have h13 : ¬ p true 0 6 := fun t => c20103 h t _x34 _x39 _x37
  have h14 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h13)
  have h15 : ¬ p false 3 6 := fun t => c19013 h h1 h14 t _x17 h2
  have h16 : ¬ p false 5 6 := fun t => c18976 h t h14 _x17 h2 h6
  have h17 : ¬ p false 1 4 := fun t => c19522 h h9 h11 h13 _x17 _x23 _x22 _x34 h4 t _x39 _x37
  have h18 : p true 5 6 := Classical.byContradiction (fun t => c21 h h16 t)
  have h19 : ¬ p true 0 5 := fun t => c517 h t _x22 h7 _x37 _x39 h18
  have h20 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h19)
  have h21 : p true 1 6 := Classical.byContradiction (fun t => c899 h _x23 h8 h19 h13 h12 h5 h0 t)
  have h22 : ¬ p true 2 5 := fun t => c427 h h11 _x22 h21 h18 t _x34
  have h23 : ¬ p true 2 3 := fun t => c183 h h11 _x22 h21 _x39 t _x34
  have h24 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h22)
  have h25 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h23)
  have h26 : ¬ p false 1 6 := fun t => c358 h h14 h9 h25 h24 h1 t
  have h27 : ¬ p false 4 5 := fun t => c20032 h h9 _x17 h20 h25 h2 h6 t h24
  have h28 : p false 3 4 := Classical.byContradiction (fun t => c15005 h h26 h3 h1 t h27 h10 h24 h16 h2 h17 h6)
  have h29 : p false 2 4 := Classical.byContradiction (fun t => c20005 h t h15 h26 h16 h20 h3 h2 _x17 h10 h27)
  exact c18922 h h1 h28 h29 h9 h20
theorem c20111 (_x1 : ¬ p false 0 1) (_x23 : ¬ p true 0 2) (_x22 : p true 0 1) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h3 : ¬ p true 0 6 := fun t => c20103 h t _x34 _x39 _x37
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h3)
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h6 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h7 : ¬ p false 2 6 := fun t => c20109 h t _x1 _x23 _x22 _x34 _x39 _x37
  have h8 : p true 2 6 := Classical.byContradiction (fun t => c15 h h7 t)
  have h9 : ¬ p true 0 3 := fun t => c169 h t _x22 h5 _x34 h8 _x39
  have h10 : ¬ p true 1 3 := fun t => c19507 h t h2 _x22 _x34 h8 _x39 _x37
  have h11 : ¬ p true 1 2 := fun t => c151 h h6 _x22 t h8 _x39 _x37
  have h12 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h10)
  have h13 : ¬ p false 3 5 := fun t => c20110 h t _x1 _x23 _x22 _x34 _x39 _x37
  have h14 : p true 3 5 := Classical.byContradiction (fun t => c17 h h13 t)
  have h15 : ¬ p true 0 5 := fun t => c713 h t h6 _x34 h8 _x39 h14
  have h16 : p true 1 6 := Classical.byContradiction (fun t => c899 h _x23 h9 h15 h3 h11 h10 h0 t)
  have h17 : ¬ p true 2 3 := fun t => c183 h h6 _x22 h16 _x39 t _x34
  have h18 : ¬ p true 5 6 := fun t => c547 h h6 _x22 h16 t h14 _x37
  have h19 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h17)
  have h20 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h18)
  exact c322 h h4 h2 h19 h12 h1 h20
theorem c20112 (_x38 : p true 3 5) (_x36 : p true 2 6) (_x23 : ¬ p true 0 2) (_x22 : p true 0 1) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h3 : ¬ p true 1 3 := fun t => c19507 h t h2 _x22 _x34 _x36 _x39 _x37
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h3)
  have h5 : p true 0 4 := Classical.byContradiction (fun t => c19931 h _x36 _x22 t _x34 _x39 _x37)
  have h6 : ¬ p true 1 2 := fun t => c151 h h5 _x22 t _x36 _x39 _x37
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h8 : ¬ p true 0 3 := fun t => c169 h t _x22 h7 _x34 _x36 _x39
  have h9 : ¬ p true 0 6 := fun t => c20103 h t _x34 _x39 _x37
  have h10 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h9)
  have h11 : ¬ p true 0 5 := fun t => c713 h t h5 _x34 _x36 _x39 _x38
  have h12 : p true 1 6 := Classical.byContradiction (fun t => c899 h _x23 h8 h11 h9 h6 h3 h0 t)
  have h13 : ¬ p true 2 3 := fun t => c183 h h5 _x22 h12 _x39 t _x34
  have h14 : ¬ p true 5 6 := fun t => c547 h h5 _x22 h12 t _x38 _x37
  have h15 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h13)
  have h16 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h14)
  exact c322 h h10 h2 h15 h4 h1 h16
theorem c20113 (_x36 : p true 2 6) (_x23 : ¬ p true 0 2) (_x22 : p true 0 1) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c20111 h t _x23 _x22 _x34 _x39 _x37)
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h4 : ¬ p true 0 6 := fun t => c20103 h t _x34 _x39 _x37
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h4)
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h7 : p true 0 4 := Classical.byContradiction (fun t => c19931 h _x36 _x22 t _x34 _x39 _x37)
  have h8 : ¬ p true 0 3 := fun t => c169 h t _x22 h6 _x34 _x36 _x39
  have h9 : ¬ p true 1 3 := fun t => c19507 h t h3 _x22 _x34 _x36 _x39 _x37
  have h10 : ¬ p true 1 2 := fun t => c151 h h7 _x22 t _x36 _x39 _x37
  have h11 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h8)
  have h12 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h9)
  have h13 : ¬ p true 3 5 := fun t => c20112 h t _x36 _x23 _x22 _x34 _x39 _x37
  have h14 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h13)
  have h15 : ¬ p false 5 6 := fun t => c18976 h t h5 h14 h3 h12
  have h16 : p true 5 6 := Classical.byContradiction (fun t => c21 h h15 t)
  have h17 : ¬ p true 0 5 := fun t => c517 h t _x22 h6 _x37 _x39 h16
  have h18 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h17)
  have h19 : p true 1 6 := Classical.byContradiction (fun t => c899 h _x23 h8 h17 h4 h10 h9 h0 t)
  have h20 : ¬ p true 2 3 := fun t => c183 h h7 _x22 h19 _x39 t _x34
  have h21 : ¬ p true 2 5 := fun t => c427 h h7 _x22 h19 h16 t _x34
  have h22 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h20)
  have h23 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h21)
  exact c18896 h h1 h18 h11 h3 h12 h23 h22 h2
theorem c20114 (_x17 : p false 3 5) (_x8 : p false 1 3) (_x15 : p false 2 6) (_x2 : p false 0 2) (_x22 : p true 0 1) (_x6 : p false 0 6) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h1 : ¬ p false 5 6 := fun t => c18976 h t _x6 _x17 _x2 _x8
  have h2 : ¬ p false 0 5 := fun t => c18911 h _x6 _x15 _x8 t _x17
  have h3 : p true 5 6 := Classical.byContradiction (fun t => c21 h h1 t)
  have h4 : p true 0 5 := Classical.byContradiction (fun t => c5 h h2 t)
  exact c517 h h4 _x22 h0 _x37 _x39 h3
theorem c20115 (_x26 : p true 0 5) (_x38 : p true 3 5) (_x8 : p false 1 3) (_x2 : p false 0 2) (_x22 : p true 0 1) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 0 6 := fun t => c20103 h t _x34 _x39 _x37
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h1)
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h4 : ¬ p true 5 6 := fun t => c517 h _x26 _x22 h3 _x37 _x39 t
  have h5 : ¬ p true 2 3 := fun t => c47 h _x26 _x22 h3 _x34 t _x38
  have h6 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h4)
  have h7 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h5)
  exact c322 h h2 _x2 h7 _x8 h0 h6
theorem c20116 (_x32 : p true 1 6) (_x14 : p false 2 5) (_x24 : p true 0 3) (_x21 : p false 5 6) (_x33 : p true 2 3) (_x1 : p false 0 1) (_x22 : p true 0 1) (_x34 : p true 2 4) (_x39 : p true 3 6) : False := by
  have h0 : ¬ p true 0 4 := fun t => c183 h t _x22 _x32 _x39 _x33 _x34
  have h1 : ¬ p true 4 6 := fun t => c187 h _x24 _x22 _x32 t _x34 _x33
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h0)
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h1)
  exact c18903 h h3 _x21 _x1 h2 _x14
theorem c20117 (_x21 : p false 5 6) (_x5 : p false 0 5) (_x17 : ¬ p false 3 5) (_x8 : p false 1 3) (_x15 : p false 2 6) (_x1 : p false 0 1) (_x2 : p false 0 2) (_x22 : p true 0 1) (_x27 : ¬ p true 0 6) (_x34 : p true 2 4) (_x30 : p true 1 4) (_x39 : p true 3 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h2 : ¬ p false 2 3 := fun t => c372 h h1 _x5 h0 _x8 t _x15
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c12 h h2 t)
  have h4 : ¬ p false 3 6 := fun t => c342 h _x5 _x2 _x15 t _x8 h0
  have h5 : ¬ p false 0 3 := fun t => c344 h t _x2 _x15 _x21 h0 _x8
  have h6 : ¬ p true 2 5 := fun t => c20104 h _x21 t _x8 _x15 _x2 _x22 h1 _x34 _x30
  have h7 : p true 0 3 := Classical.byContradiction (fun t => c3 h h5 t)
  have h8 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h6)
  have h9 : ¬ p true 1 6 := fun t => c20116 h t h8 h7 _x21 h3 _x1 _x22 _x34 _x39
  have h10 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h9)
  have h11 : ¬ p false 4 5 := fun t => c20107 h t _x5 h10 h2 h5 h8 _x8 _x2 h1
  have h12 : p false 0 4 := Classical.byContradiction (fun t => c19993 h _x5 _x17 h4 _x21 h10 h5 _x2 _x1 _x8 t h11)
  exact c18422 h h12 _x21 h10 h8 h5 _x27 _x5 _x17 h11
theorem c20118 (_x8 : p false 1 3) (_x23 : ¬ p true 0 2) (_x22 : p true 0 1) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 1 5 := fun t => c19482 h t
  have h2 : ¬ p true 2 6 := fun t => c20113 h t _x23 _x22 _x34 _x39 _x37
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h2)
  have h4 : p false 0 1 := Classical.byContradiction (fun t => c20111 h t _x23 _x22 _x34 _x39 _x37)
  have h5 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h6 : ¬ p true 0 6 := fun t => c20103 h t _x34 _x39 _x37
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h6)
  have h8 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h9 : ¬ p false 3 5 := fun t => c20114 h t _x8 h3 h5 _x22 h7 _x39 _x37
  have h10 : p true 3 5 := Classical.byContradiction (fun t => c17 h h9 t)
  have h11 : ¬ p true 1 3 := fun t => c11418 h h9 h6 t
  have h12 : ¬ p true 0 5 := fun t => c20115 h t h10 _x8 h5 _x22 _x34 _x39 _x37
  have h13 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h12)
  have h14 : ¬ p false 2 3 := fun t => c372 h h7 h13 h0 _x8 t h3
  have h15 : p true 2 3 := Classical.byContradiction (fun t => c12 h h14 t)
  have h16 : ¬ p false 5 6 := fun t => c20117 h t h13 h9 _x8 h3 h4 h5 _x22 h6 _x34 h8 _x39
  have h17 : p true 5 6 := Classical.byContradiction (fun t => c21 h h16 t)
  have h18 : ¬ p true 0 3 := fun t => c20106 h h17 t _x8 h3 h5 _x22 h7 _x39 _x37
  have h19 : ¬ p true 1 6 := fun t => c827 h t h8 _x34 h15 h10 h17
  have h20 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h18)
  have h21 : p true 1 2 := Classical.byContradiction (fun t => c899 h _x23 h18 h12 h6 t h11 h1 h19)
  have h22 : p true 0 4 := Classical.byContradiction (fun t => c17407 h t h20 h5)
  have h23 : ¬ p true 2 5 := fun t => c775 h h8 h21 t h17 _x39 _x37
  exact c7587 h h15 h2 h6 h23 h12 h22 _x22 h19 _x39 _x34 h21 h10
theorem c20119 (_x23 : ¬ p true 0 2) (_x22 : p true 0 1) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 0 6 := fun t => c20103 h t _x34 _x39 _x37
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h1)
  have h3 : ¬ p true 2 6 := fun t => c20113 h t _x23 _x22 _x34 _x39 _x37
  have h4 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h3)
  have h5 : ¬ p false 1 3 := fun t => c20118 h t _x23 _x22 _x34 _x39 _x37
  have h6 : p true 1 3 := Classical.byContradiction (fun t => c8 h h5 t)
  have h7 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t h1 h6)
  have h8 : p false 0 3 := Classical.byContradiction (fun t => c11931 h t h1 h6)
  exact c19016 h h0 h2 h7 h8 h4
theorem c20120 (_x3 : p false 0 3) (_x15 : p false 2 6) (_x23 : p true 0 2) (_x22 : p true 0 1) (_x27 : ¬ p true 0 6) (_x30 : p true 1 4) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h2 : ¬ p false 3 5 := fun t => c19016 h h0 h1 t _x3 _x15
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h h2 t)
  have h4 : ¬ p true 1 3 := fun t => c11418 h h2 _x27 t
  have h5 : ¬ p true 2 5 := fun t => c53 h _x23 _x22 _x30 _x37 h3 t
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h4)
  have h7 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h5)
  exact c350 h h1 _x3 h6 h0 h7 _x15
theorem c20121 (_x42 : p true 5 6) (_x38 : p true 3 5) (_x22 : p true 0 1) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c20119 h t _x22 _x34 _x39 _x37)
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h2 : ¬ p true 2 5 := fun t => c53 h h0 _x22 h1 _x37 _x38 t
  have h3 : ¬ p true 0 6 := fun t => c20103 h t _x34 _x39 _x37
  have h4 : ¬ p true 2 6 := fun t => c173 h h0 _x22 h1 _x37 _x39 t
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h4)
  have h6 : ¬ p false 0 3 := fun t => c20120 h t h5 h0 _x22 h3 h1 _x37
  have h7 : p true 0 3 := Classical.byContradiction (fun t => c3 h h6 t)
  have h8 : ¬ p true 0 5 := fun t => c637 h t h0 _x34 _x37 _x39 _x42
  have h9 : ¬ p true 4 5 := fun t => c641 h h7 h0 _x34 t _x42 _x39
  have h10 : ¬ p true 4 6 := fun t => c525 h h7 _x22 h1 t _x42 _x38
  exact c11512 h h2 _x37 h8 h10 h7 _x22 h1 h0 h9 _x34 h3
theorem c20122 (_x26 : ¬ p true 0 5) (_x38 : p true 3 5) (_x22 : p true 0 1) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c20119 h t _x22 _x34 _x39 _x37)
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h3 : ¬ p true 2 5 := fun t => c53 h h1 _x22 h2 _x37 _x38 t
  have h4 : ¬ p true 0 6 := fun t => c20103 h t _x34 _x39 _x37
  have h5 : ¬ p true 2 6 := fun t => c173 h h1 _x22 h2 _x37 _x39 t
  have h6 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h5)
  have h7 : ¬ p false 0 3 := fun t => c20120 h t h6 h1 _x22 h4 h2 _x37
  have h8 : ¬ p true 1 3 := fun t => c11931 h h7 h4 t
  have h9 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h8)
  have h10 : p true 0 3 := Classical.byContradiction (fun t => c3 h h7 t)
  have h11 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h4)
  have h12 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h13 : ¬ p false 2 3 := fun t => c372 h h11 h12 h0 h9 t h6
  have h14 : p true 2 3 := Classical.byContradiction (fun t => c12 h h13 t)
  have h15 : ¬ p true 4 6 := fun t => c177 h h1 _x22 h2 t _x39 h14
  have h16 : ¬ p true 4 5 := fun t => c57 h h1 _x22 h2 t _x38 h14
  exact c11512 h h3 _x37 _x26 h15 h10 _x22 h2 h1 h16 _x34 h4
theorem c20123 (_x38 : p true 3 5) (_x22 : p true 0 1) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 0 6 := fun t => c20103 h t _x34 _x39 _x37
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c20119 h t _x22 _x34 _x39 _x37)
  have h4 : ¬ p true 2 6 := fun t => c173 h h3 _x22 h2 _x37 _x39 t
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h4)
  have h6 : ¬ p false 0 3 := fun t => c20120 h t h5 h3 _x22 h1 h2 _x37
  have h7 : ¬ p true 1 3 := fun t => c11931 h h6 h1 t
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h7)
  have h9 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h1)
  have h10 : ¬ p true 2 5 := fun t => c53 h h3 _x22 h2 _x37 _x38 t
  have h11 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h10)
  have h12 : ¬ p true 5 6 := fun t => c20121 h t _x38 _x22 _x34 _x39 _x37
  have h13 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h12)
  have h14 : p true 0 5 := Classical.byContradiction (fun t => c20122 h t _x38 _x22 _x34 _x39 _x37)
  have h15 : ¬ p true 4 6 := fun t => c643 h h14 h3 _x34 t _x39 _x38
  have h16 : ¬ p true 2 3 := fun t => c47 h h14 _x22 h2 _x34 t _x38
  have h17 : ¬ p false 0 2 := fun t => c20115 h h14 _x38 h8 t _x22 _x34 _x39 _x37
  have h18 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h15)
  have h19 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h16)
  have h20 : ¬ p false 2 4 := fun t => c792 h h0 h8 h19 t h18 h13
  have h21 : ¬ p false 3 4 := fun t => c18890 h h0 h18 h19 h13 t
  have h22 : ¬ p false 1 4 := fun t => c796 h t h8 h19 h11 h13 h18
  have h23 : ¬ p false 4 5 := fun t => c798 h h0 h8 h19 h5 h18 t
  have h24 : ¬ p false 0 1 := fun t => c274 h h9 t h8 h19 h11 h13
  exact c15241 h h21 h19 h22 h23 h0 h20 h24 h17 h5 h6 h8
theorem c20124 (_x14 : p false 2 5) (_x22 : p true 0 1) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c20119 h t _x22 _x34 _x39 _x37)
  have h1 : ¬ p true 0 6 := fun t => c20103 h t _x34 _x39 _x37
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h1)
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h4 : ¬ p true 2 6 := fun t => c173 h h0 _x22 h3 _x37 _x39 t
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h4)
  have h6 : ¬ p false 0 3 := fun t => c20120 h t h5 h0 _x22 h1 h3 _x37
  have h7 : ¬ p true 1 3 := fun t => c11931 h h6 h1 t
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h7)
  have h9 : ¬ p true 3 5 := fun t => c20123 h t _x22 _x34 _x39 _x37
  have h10 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h9)
  have h11 : ¬ p false 0 5 := fun t => c18911 h h2 h5 h8 t h10
  have h12 : p true 0 5 := Classical.byContradiction (fun t => c5 h h11 t)
  have h13 : ¬ p true 5 6 := fun t => c637 h h12 h0 _x34 _x37 _x39 t
  have h14 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h13)
  have h15 : ¬ p false 0 2 := fun t => c20114 h h10 h8 h5 t _x22 h2 _x39 _x37
  have h16 : ¬ p true 1 6 := fun t => c185 h h0 _x22 t _x39 _x37 _x34
  have h17 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h16)
  have h18 : ¬ p false 0 1 := fun t => c278 h h2 t h8 h10 _x14 h5
  have h19 : ¬ p false 4 6 := fun t => c17566 h h2 t h14 h17 _x14 h10 h8 h5
  have h20 : p true 4 6 := Classical.byContradiction (fun t => c20 h h19 t)
  have h21 : ¬ p true 2 3 := fun t => c177 h h0 _x22 h3 h20 _x39 t
  have h22 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h21)
  have h23 : p false 3 4 := Classical.byContradiction (fun t => c12239 h h17 h15 h8 h14 t h22 h11 h10 h6 h5 h18 h19)
  have h24 : p false 4 5 := Classical.byContradiction (fun t => c20024 h h0 h10 h22 h18 h8 t _x14 _x34 _x39 _x37)
  exact c18986 h h22 h14 h17 h23 h24
theorem c20125 (_x22 : p true 0 1) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 0 6 := fun t => c20103 h t _x34 _x39 _x37
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h1)
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h4 : p true 0 2 := Classical.byContradiction (fun t => c20119 h t _x22 _x34 _x39 _x37)
  have h5 : ¬ p true 2 6 := fun t => c173 h h4 _x22 h3 _x37 _x39 t
  have h6 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h5)
  have h7 : ¬ p false 0 3 := fun t => c20120 h t h6 h4 _x22 h1 h3 _x37
  have h8 : p true 0 3 := Classical.byContradiction (fun t => c3 h h7 t)
  have h9 : ¬ p true 1 3 := fun t => c11931 h h7 h1 t
  have h10 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h9)
  have h11 : ¬ p true 3 5 := fun t => c20123 h t _x22 _x34 _x39 _x37
  have h12 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h11)
  have h13 : ¬ p false 0 5 := fun t => c18911 h h2 h6 h10 t h12
  have h14 : ¬ p false 0 2 := fun t => c20114 h h12 h10 h6 t _x22 h2 _x39 _x37
  have h15 : p true 0 5 := Classical.byContradiction (fun t => c5 h h13 t)
  have h16 : ¬ p true 5 6 := fun t => c637 h h15 h4 _x34 _x37 _x39 t
  have h17 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h16)
  have h18 : ¬ p false 2 5 := fun t => c20124 h t _x22 _x34 _x39 _x37
  have h19 : p true 2 5 := Classical.byContradiction (fun t => c14 h h18 t)
  have h20 : ¬ p true 4 6 := fun t => c703 h h15 h8 _x39 t _x34 h19
  have h21 : ¬ p true 2 3 := fun t => c51 h h15 _x22 h3 _x37 t h19
  have h22 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h20)
  have h23 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h21)
  have h24 : ¬ p false 2 4 := fun t => c792 h h0 h10 h23 t h22 h17
  have h25 : ¬ p false 3 4 := fun t => c18890 h h0 h22 h23 h17 t
  have h26 : ¬ p false 1 4 := fun t => c846 h h0 t h22 h6 h23 h12
  have h27 : ¬ p false 4 5 := fun t => c19024 h h22 h6 h12 t h10
  have h28 : ¬ p false 0 1 := fun t => c290 h h2 t h0 h12 h23 h6
  exact c15241 h h25 h23 h26 h27 h0 h24 h28 h14 h6 h7 h10
theorem c20126 (_x15 : p false 2 6) (_x8 : p false 1 3) (_x41 : ¬ p true 4 6) (_x17 : p false 3 5) (_x23 : p true 0 2) (_x22 : ¬ p true 0 1) (_x27 : ¬ p true 0 6) (_x34 : p true 2 4) (_x30 : p true 1 4) (_x39 : p true 3 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 1 5 := fun t => c19482 h t
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h5 : ¬ p false 4 5 := fun t => c506 h h4 h3 _x8 _x17 t h2
  have h6 : p true 4 5 := Classical.byContradiction (fun t => c19 h h5 t)
  have h7 : ¬ p false 0 3 := fun t => c19016 h h0 h4 _x17 t _x15
  have h8 : ¬ p false 2 3 := fun t => c290 h h4 h3 h0 _x17 t _x15
  have h9 : ¬ p false 0 5 := fun t => c18911 h h4 _x15 _x8 t _x17
  have h10 : p true 0 3 := Classical.byContradiction (fun t => c3 h h7 t)
  have h11 : ¬ p true 1 3 := fun t => c11931 h h7 _x27 t
  have h12 : p true 2 3 := Classical.byContradiction (fun t => c12 h h8 t)
  have h13 : p true 0 5 := Classical.byContradiction (fun t => c5 h h9 t)
  have h14 : ¬ p true 5 6 := fun t => c641 h h10 _x23 _x34 h6 t _x39
  have h15 : ¬ p true 1 2 := fun t => c115 h h13 h10 h12 t _x30 h6
  have h16 : ¬ p true 2 6 := fun t => c699 h h13 h10 _x39 t _x34 h6
  exact c1404 h _x22 h15 h11 h1 _x27 h16 _x41 h14
theorem c20127 (_x12 : ¬ p false 2 3) (_x5 : p false 0 5) (_x15 : ¬ p false 2 6) (_x19 : ¬ p false 4 5) (_x8 : p false 1 3) (_x16 : ¬ p false 3 4) (_x20 : p false 4 6) (_x35 : p true 2 5) (_x17 : p false 3 5) (_x23 : p true 0 2) (_x6 : p false 0 6) (_x30 : p true 1 4) (_x39 : p true 3 6) : False := by
  have h0 : ¬ p false 1 4 := fun t => c614 h _x6 _x5 _x17 _x8 t _x20
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h4 : ¬ p true 1 6 := fun t => c843 h t _x30 h2 _x35 h3 _x39
  have h5 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h4)
  have h6 : ¬ p false 0 4 := fun t => c606 h _x5 t _x20 h5 _x8 _x17
  have h7 : p true 0 4 := Classical.byContradiction (fun t => c4 h h6 t)
  have h8 : ¬ p true 5 6 := fun t => c633 h h7 _x23 h3 _x39 t h2
  have h9 : ¬ p true 0 3 := fun t => c701 h h7 t _x39 h1 _x35 h2
  have h10 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h8)
  have h11 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h9)
  have h12 : ¬ p false 0 2 := fun t => c18976 h h10 _x6 _x17 t _x8
  have h13 : ¬ p false 2 5 := fun t => c18974 h h10 _x6 t _x8 h11
  exact c1471 h h12 _x12 h13 _x15 h6 h0 _x16 _x19
theorem c20128 (_x8 : p false 1 3) (_x41 : ¬ p true 4 6) (_x35 : p true 2 5) (_x17 : p false 3 5) (_x23 : p true 0 2) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 0 1 := fun t => c20125 h t _x34 _x39 _x37
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h1)
  have h3 : ¬ p true 0 6 := fun t => c20103 h t _x34 _x39 _x37
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h3)
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h6 : ¬ p false 3 4 := fun t => c526 h h4 h2 h0 _x17 t h5
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h8 : ¬ p false 4 5 := fun t => c506 h h4 h2 _x8 _x17 t h5
  have h9 : p true 4 5 := Classical.byContradiction (fun t => c19 h h8 t)
  have h10 : ¬ p false 2 6 := fun t => c20126 h t _x8 _x41 _x17 _x23 h1 h3 _x34 h7 _x39
  have h11 : p true 2 6 := Classical.byContradiction (fun t => c15 h h10 t)
  have h12 : ¬ p true 0 5 := fun t => c659 h t _x23 h11 _x39 _x37 h9
  have h13 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h12)
  have h14 : ¬ p false 2 4 := fun t => c18928 h h0 h5 h4 t h13
  have h15 : ¬ p false 1 4 := fun t => c614 h h4 h13 _x17 _x8 t h5
  have h16 : p false 2 3 := Classical.byContradiction (fun t => c20127 h t h13 h10 h8 _x8 h6 h5 _x35 _x17 _x23 h4 h7 _x39)
  have h17 : ¬ p false 1 6 := fun t => c18887 h h4 h16 t h13 _x17
  have h18 : ¬ p false 5 6 := fun t => c18975 h h4 t h16 _x17 h2
  have h19 : ¬ p false 3 6 := fun t => c18918 h h0 h4 h13 t h16
  exact c1812 h h15 h14 h6 h8 h17 h10 h19 h18
theorem c20129 (_x29 : p true 1 3) (_x35 : p true 2 5) (_x17 : p false 3 5) (_x27 : ¬ p true 0 6) (_x30 : p true 1 4) (_x39 : p true 3 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t _x27 _x29)
  have h3 : p false 0 3 := Classical.byContradiction (fun t => c11931 h t _x27 _x29)
  have h4 : ¬ p true 2 6 := fun t => c821 h _x30 _x29 _x39 t _x35 h2
  have h5 : ¬ p false 2 6 := fun t => c19016 h h0 h1 _x17 h3 t
  exact c15 h h5 h4
theorem c20130 (_x12 : p false 2 3) (_x5 : p false 0 5) (_x15 : ¬ p false 2 6) (_x35 : p true 2 5) (_x17 : p false 3 5) (_x23 : p true 0 2) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h2 : ¬ p true 0 6 := fun t => c20103 h t _x34 _x39 _x37
  have h3 : ¬ p true 1 3 := fun t => c20129 h t _x35 _x17 h2 h1 _x39
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h3)
  have h5 : ¬ p true 0 1 := fun t => c20125 h t _x34 _x39 _x37
  have h6 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h5)
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h2)
  have h8 : ¬ p false 5 6 := fun t => c18975 h h7 t _x12 _x17 h6
  have h9 : ¬ p false 3 6 := fun t => c18918 h h0 h7 _x5 t _x12
  have h10 : p true 5 6 := Classical.byContradiction (fun t => c21 h h8 t)
  have h11 : ¬ p true 0 4 := fun t => c655 h t _x23 _x35 h10 _x39 _x37
  have h12 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h11)
  have h13 : ¬ p false 2 4 := fun t => c18938 h t _x5 h4 h12 _x17
  have h14 : ¬ p false 3 4 := fun t => c18927 h h0 t _x12 _x5 h12
  exact c19217 h h9 h7 h6 h13 _x12 _x17 _x15 _x5 h14 h12
theorem c20131 (_x4 : p false 0 4) (_x21 : p false 5 6) (_x11 : p false 1 6) (_x3 : p false 0 3) (_x40 : p true 4 5) (_x15 : ¬ p false 2 6) (_x8 : p false 1 3) (_x17 : p false 3 5) (_x1 : p false 0 1) (_x6 : p false 0 6) (_x39 : p true 3 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 2 5 := fun t => c19017 h _x6 _x3 _x11 t _x17
  have h2 : ¬ p false 4 6 := fun t => c508 h _x4 _x1 _x8 _x17 _x21 t
  exact c16341 h _x17 _x39 _x40 _x3 h2 _x6 _x11 h0 _x8 _x15 h1 _x4
theorem c20132 (_x20 : ¬ p false 4 6) (_x16 : ¬ p false 3 4) (_x4 : ¬ p false 0 4) (_x2 : ¬ p false 0 2) (_x11 : p false 1 6) (_x12 : ¬ p false 2 3) (_x3 : p false 0 3) (_x15 : ¬ p false 2 6) (_x8 : p false 1 3) (_x17 : p false 3 5) (_x23 : p true 0 2) (_x6 : p false 0 6) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p false 2 5 := fun t => c19017 h _x6 _x3 _x11 t _x17
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h2 : p false 1 4 := Classical.byContradiction (fun t => c1470 h _x2 _x12 h0 _x15 _x4 t _x16 _x20)
  exact c19491 h _x6 _x3 _x8 _x20 _x17 _x11 _x23 h1 h2 _x39 _x37
theorem c20133 (_x16 : ¬ p false 3 4) (_x40 : p true 4 5) (_x15 : ¬ p false 2 6) (_x35 : p true 2 5) (_x17 : p false 3 5) (_x23 : p true 0 2) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 0 6 := fun t => c20103 h t _x34 _x39 _x37
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h0)
  have h2 : ¬ p true 0 1 := fun t => c20125 h t _x34 _x39 _x37
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h2)
  have h4 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h5 : ¬ p true 1 3 := fun t => c20129 h t _x35 _x17 h0 h4 _x39
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h5)
  have h7 : p true 4 6 := Classical.byContradiction (fun t => c20128 h h6 t _x35 _x17 _x23 _x34 _x39 _x37)
  have h8 : ¬ p true 0 3 := fun t => c653 h t _x23 _x35 _x40 h7 _x39
  have h9 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h8)
  have h10 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h11 : ¬ p true 0 5 := fun t => c659 h t _x23 h10 _x39 _x37 _x40
  have h12 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h11)
  have h13 : ¬ p false 2 3 := fun t => c20130 h t h12 _x15 _x35 _x17 _x23 _x34 _x39 _x37
  have h14 : p true 2 3 := Classical.byContradiction (fun t => c12 h h13 t)
  have h15 : ¬ p true 1 6 := fun t => c843 h t h4 _x40 _x35 h14 _x39
  have h16 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h15)
  have h17 : ¬ p true 5 6 := fun t => c13339 h h7 _x39 t h0 _x35 h4 _x34 _x37 h14
  have h18 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h17)
  have h19 : ¬ p false 0 4 := fun t => c20131 h t h18 h16 h9 _x40 _x15 h6 _x17 h3 h1 _x39
  have h20 : ¬ p false 0 2 := fun t => c18976 h h18 h1 _x17 t h6
  have h21 : p false 4 6 := Classical.byContradiction (fun t => c20132 h t _x16 h19 h20 h16 h13 h9 _x15 h6 _x17 _x23 h1 _x39 _x37)
  have h22 : ¬ p false 4 5 := fun t => c506 h h1 h3 h6 _x17 t h21
  exact c20127 h h13 h12 _x15 h22 h6 _x16 h21 _x35 _x17 _x23 h1 h4 _x39
theorem c20134 (_x40 : p true 4 5) (_x15 : ¬ p false 2 6) (_x35 : p true 2 5) (_x17 : p false 3 5) (_x23 : p true 0 2) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h2 : ¬ p true 0 6 := fun t => c20103 h t _x34 _x39 _x37
  have h3 : ¬ p true 1 3 := fun t => c20129 h t _x35 _x17 h2 h1 _x39
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h3)
  have h5 : p true 4 6 := Classical.byContradiction (fun t => c20128 h h4 t _x35 _x17 _x23 _x34 _x39 _x37)
  have h6 : ¬ p true 0 1 := fun t => c20125 h t _x34 _x39 _x37
  have h7 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h6)
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h2)
  have h9 : ¬ p true 0 3 := fun t => c653 h t _x23 _x35 _x40 h5 _x39
  have h10 : ¬ p true 0 5 := fun t => c659 h t _x23 h0 _x39 _x37 _x40
  have h11 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h9)
  have h12 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h10)
  have h13 : ¬ p false 2 3 := fun t => c20130 h t h12 _x15 _x35 _x17 _x23 _x34 _x39 _x37
  have h14 : p true 2 3 := Classical.byContradiction (fun t => c12 h h13 t)
  have h15 : ¬ p true 1 6 := fun t => c843 h t h1 _x40 _x35 h14 _x39
  have h16 : ¬ p true 5 6 := fun t => c13339 h h5 _x39 t h2 _x35 h1 _x34 _x37 h14
  have h17 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h15)
  have h18 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h16)
  have h19 : ¬ p false 2 5 := fun t => c19017 h h8 h11 h17 t _x17
  have h20 : ¬ p false 0 2 := fun t => c18976 h h18 h8 _x17 t h4
  have h21 : ¬ p false 0 4 := fun t => c20131 h t h18 h17 h11 _x40 _x15 h4 _x17 h7 h8 _x39
  have h22 : p false 3 4 := Classical.byContradiction (fun t => c20133 h t _x40 _x15 _x35 _x17 _x23 _x34 _x39 _x37)
  have h23 : ¬ p false 4 5 := fun t => c502 h h8 h7 h4 h22 t h18
  have h24 : ¬ p false 4 6 := fun t => c504 h h12 h7 h4 h22 t h18
  have h25 : ¬ p false 1 4 := fun t => c514 h h8 h7 t h22 _x17 h18
  exact c1469 h h20 h13 h19 _x15 h21 h25 h23 h24
theorem c20135 (_x4 : ¬ p false 0 4) (_x15 : ¬ p false 2 6) (_x35 : p true 2 5) (_x17 : p false 3 5) (_x23 : p true 0 2) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h1 : ¬ p true 0 6 := fun t => c20103 h t _x34 _x39 _x37
  have h2 : ¬ p true 1 3 := fun t => c20129 h t _x35 _x17 h1 h0 _x39
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h2)
  have h4 : ¬ p true 0 1 := fun t => c20125 h t _x34 _x39 _x37
  have h5 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h4)
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h1)
  have h7 : ¬ p true 4 5 := fun t => c20134 h t _x15 _x35 _x17 _x23 _x34 _x39 _x37
  have h8 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h7)
  have h9 : ¬ p false 4 6 := fun t => c506 h h6 h5 h3 _x17 h8 t
  have h10 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h11 : p true 4 6 := Classical.byContradiction (fun t => c20128 h h3 t _x35 _x17 _x23 _x34 _x39 _x37)
  have h12 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h13 : ¬ p true 3 5 := fun t => c649 h h12 _x23 _x35 t _x39 h11
  have h14 : ¬ p true 5 6 := fun t => c655 h h12 _x23 _x35 t _x39 _x37
  have h15 : ¬ p true 0 5 := fun t => c721 h t h12 _x37 _x39 h10 _x35
  have h16 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h14)
  have h17 : ¬ p false 0 2 := fun t => c18976 h h16 h6 _x17 t h3
  have h18 : ¬ p false 2 3 := fun t => c18975 h h6 h16 t _x17 h5
  have h19 : ¬ p false 3 4 := fun t => c502 h h6 h5 h3 t h8 h16
  have h20 : p true 2 3 := Classical.byContradiction (fun t => c12 h h18 t)
  have h21 : ¬ p true 1 6 := fun t => c209 h h12 _x23 h20 _x39 t h0
  have h22 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h21)
  have h23 : p true 1 2 := Classical.byContradiction (fun t => c1353 h h4 t h2 h21 h15 h13 h7 h14)
  have h24 : ¬ p false 0 3 := fun t => c20132 h h9 h19 _x4 h17 h22 h18 t _x15 h3 _x17 _x23 h6 _x39 _x37
  have h25 : ¬ p true 0 3 := fun t => c197 h t _x23 h23 h0 h11 _x39
  exact c3 h h24 h25
theorem c20136 (_x15 : ¬ p false 2 6) (_x35 : p true 2 5) (_x17 : p false 3 5) (_x23 : p true 0 2) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h2 : ¬ p true 0 6 := fun t => c20103 h t _x34 _x39 _x37
  have h3 : ¬ p true 1 3 := fun t => c20129 h t _x35 _x17 h2 h1 _x39
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h3)
  have h5 : p true 4 6 := Classical.byContradiction (fun t => c20128 h h4 t _x35 _x17 _x23 _x34 _x39 _x37)
  have h6 : ¬ p true 0 1 := fun t => c20125 h t _x34 _x39 _x37
  have h7 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h6)
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h2)
  have h9 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h10 : ¬ p true 4 5 := fun t => c20134 h t _x15 _x35 _x17 _x23 _x34 _x39 _x37
  have h11 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h10)
  have h12 : p false 0 4 := Classical.byContradiction (fun t => c20135 h t _x15 _x35 _x17 _x23 _x34 _x39 _x37)
  have h13 : ¬ p false 2 3 := fun t => c18899 h t h12 h7 _x17 h11
  have h14 : ¬ p false 1 6 := fun t => c604 h h8 h12 h11 _x17 h4 t
  have h15 : p true 2 3 := Classical.byContradiction (fun t => c12 h h13 t)
  have h16 : p true 1 6 := Classical.byContradiction (fun t => c11 h h14 t)
  have h17 : ¬ p true 5 6 := fun t => c13339 h h5 _x39 t h2 _x35 h1 _x34 _x37 h15
  have h18 : p true 0 4 := Classical.byContradiction (fun t => c10448 h h16 h6 t h0 h9 _x23 h10 h17 _x37 h1 _x35 h2)
  exact c209 h h18 _x23 h15 _x39 h16 h1
theorem c20137 (_x35 : p true 2 5) (_x17 : p false 3 5) (_x23 : p true 0 2) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 0 6 := fun t => c20103 h t _x34 _x39 _x37
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h1)
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h4 : ¬ p true 1 3 := fun t => c20129 h t _x35 _x17 h1 h3 _x39
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h4)
  have h6 : p true 4 6 := Classical.byContradiction (fun t => c20128 h h5 t _x35 _x17 _x23 _x34 _x39 _x37)
  have h7 : p false 2 6 := Classical.byContradiction (fun t => c20136 h t _x35 _x17 _x23 _x34 _x39 _x37)
  have h8 : ¬ p false 0 3 := fun t => c19016 h h0 h2 _x17 t h7
  have h9 : ¬ p false 0 5 := fun t => c18911 h h2 h7 h5 t _x17
  have h10 : p true 0 3 := Classical.byContradiction (fun t => c3 h h8 t)
  have h11 : p true 0 5 := Classical.byContradiction (fun t => c5 h h9 t)
  exact c703 h h11 h10 _x39 h6 _x34 _x35
theorem c20138 (_x26 : p true 0 5) (_x3 : ¬ p false 0 3) (_x41 : p true 4 6) (_x36 : p true 2 6) (_x35 : ¬ p true 2 5) (_x23 : p true 0 2) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h2 : ¬ p true 1 2 := fun t => c197 h h1 _x23 t h0 _x41 _x39
  have h3 : ¬ p true 1 6 := fun t => c213 h h1 _x23 _x34 h0 t _x39
  have h4 : ¬ p true 0 6 := fun t => c20103 h t _x34 _x39 _x37
  have h5 : ¬ p true 1 3 := fun t => c11931 h _x3 h4 t
  have h6 : ¬ p true 0 1 := fun t => c20125 h t _x34 _x39 _x37
  have h7 : ¬ p true 5 6 := fun t => c637 h _x26 _x23 _x34 _x37 _x39 t
  have h8 : ¬ p true 4 5 := fun t => c699 h _x26 h1 _x39 _x36 _x34 t
  have h9 : ¬ p true 3 5 := fun t => c643 h _x26 _x23 _x34 _x41 _x39 t
  exact c1352 h h6 h2 h5 h3 _x35 h9 h8 h7
theorem c20139 (_x3 : ¬ p false 0 3) (_x41 : p true 4 6) (_x36 : p true 2 6) (_x35 : ¬ p true 2 5) (_x23 : p true 0 2) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 0 1 := fun t => c20125 h t _x34 _x39 _x37
  have h1 : ¬ p true 0 6 := fun t => c20103 h t _x34 _x39 _x37
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h3 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h4 : ¬ p true 1 3 := fun t => c11931 h _x3 h1 t
  have h5 : ¬ p true 1 6 := fun t => c213 h h3 _x23 _x34 h2 t _x39
  have h6 : ¬ p true 1 2 := fun t => c197 h h3 _x23 t h2 _x41 _x39
  have h7 : ¬ p true 0 5 := fun t => c20138 h t _x3 _x41 _x36 _x35 _x23 _x34 _x39 _x37
  have h8 : ¬ p true 4 5 := fun t => c18311 h _x23 h7 _x35 h5 h3 h4 h0 h6 _x41 _x37 _x36 t
  have h9 : p true 5 6 := Classical.byContradiction (fun t => c1354 h h0 h6 h4 h5 h7 _x35 h8 t)
  have h10 : p true 3 5 := Classical.byContradiction (fun t => c1356 h h0 h6 h4 h5 h7 _x35 t h8)
  exact c645 h h3 _x23 _x34 _x41 h9 h10
theorem c20140 (_x19 : p false 4 5) (_x5 : p false 0 5) (_x11 : ¬ p false 1 6) (_x21 : ¬ p false 5 6) (_x3 : p false 0 3) (_x15 : ¬ p false 2 6) (_x8 : p false 1 3) (_x18 : ¬ p false 3 6) (_x14 : p false 2 5) (_x23 : p true 0 2) (_x1 : p false 0 1) (_x30 : p true 1 4) (_x39 : p true 3 6) : False := by
  have h0 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h1 : ¬ p false 2 4 := fun t => c18921 h _x3 t _x8 _x19 _x5
  have h2 : ¬ p false 3 4 := fun t => c18898 h _x1 t _x3 _x14 _x19
  have h3 : ¬ p false 0 4 := fun t => c19010 h _x3 t _x8 _x14 _x19
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c4 h h3 t)
  have h5 : p false 1 4 := Classical.byContradiction (fun t => c1832 h h3 t h1 h2 _x11 _x15 _x18 _x21)
  have h6 : ¬ p true 2 3 := fun t => c209 h h4 _x23 t _x39 h0 _x30
  have h7 : ¬ p false 2 3 := fun t => c18919 h h5 t _x3 _x5 _x19
  exact c12 h h7 h6
theorem c20141 (_x4 : ¬ p false 0 4) (_x19 : ¬ p false 4 5) (_x5 : p false 0 5) (_x3 : p false 0 3) (_x8 : p false 1 3) (_x14 : p false 2 5) (_x17 : p false 3 5) (_x23 : p true 0 2) (_x1 : p false 0 1) (_x6 : p false 0 6) (_x39 : p true 3 6) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h1 : ¬ p false 5 6 := fun t => c18974 h t _x6 _x14 _x8 _x3
  have h2 : p true 5 6 := Classical.byContradiction (fun t => c21 h h1 t)
  have h3 : ¬ p false 1 6 := fun t => c19017 h _x6 _x3 t _x14 _x17
  have h4 : ¬ p false 2 6 := fun t => c278 h _x6 _x1 _x8 _x17 _x14 t
  have h5 : ¬ p false 3 6 := fun t => c19015 h _x6 t _x14 _x17 _x1
  have h6 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h7 : ¬ p true 2 3 := fun t => c633 h h6 _x23 t _x39 h2 h0
  have h8 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h7)
  have h9 : ¬ p false 2 4 := fun t => c20007 h t h3 h1 h8 _x5 h4 _x17 _x1 _x4 _x19 _x14
  have h10 : p false 3 4 := Classical.byContradiction (fun t => c18301 h _x6 _x3 h9 h1 _x1 _x8 _x14 _x17 t _x19)
  have h11 : p false 1 4 := Classical.byContradiction (fun t => c1827 h _x4 t h9 _x19 h3 h4 h5 h1)
  exact c19031 h h10 h11 _x5 _x3 _x14
theorem c20142 (_x3 : p false 0 3) (_x8 : p false 1 3) (_x17 : p false 3 5) (_x23 : p true 0 2) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 0 6 := fun t => c20103 h t _x34 _x39 _x37
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h0)
  have h2 : ¬ p true 2 5 := fun t => c20137 h t _x17 _x23 _x34 _x39 _x37
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h2)
  have h4 : ¬ p true 0 1 := fun t => c20125 h t _x34 _x39 _x37
  have h5 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h4)
  have h6 : ¬ p false 2 6 := fun t => c278 h h1 h5 _x8 _x17 h3 t
  have h7 : ¬ p false 3 6 := fun t => c19015 h h1 t h3 _x17 h5
  have h8 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h9 : ¬ p false 5 6 := fun t => c18974 h t h1 h3 _x8 _x3
  have h10 : ¬ p false 1 6 := fun t => c19017 h h1 _x3 t h3 _x17
  have h11 : p true 5 6 := Classical.byContradiction (fun t => c21 h h9 t)
  have h12 : ¬ p true 0 5 := fun t => c637 h t _x23 _x34 _x37 _x39 h11
  have h13 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h12)
  have h14 : ¬ p false 4 5 := fun t => c20140 h t h13 h10 h9 _x3 h6 _x8 h7 h3 _x23 h5 h8 _x39
  have h15 : p false 0 4 := Classical.byContradiction (fun t => c20141 h t h14 h13 _x3 _x8 h3 _x17 _x23 h5 h1 _x39)
  have h16 : ¬ p false 2 4 := fun t => c42 h h15 h5 _x8 _x17 h3 t
  have h17 : ¬ p false 3 4 := fun t => c18995 h h15 t _x17 h3 h5
  exact c18301 h h1 _x3 h16 h9 h5 _x8 h3 _x17 h17 h14
theorem c20143 (_x8 : p false 1 3) (_x17 : p false 3 5) (_x23 : p true 0 2) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 2 5 := fun t => c20137 h t _x17 _x23 _x34 _x39 _x37
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h0)
  have h2 : ¬ p true 0 1 := fun t => c20125 h t _x34 _x39 _x37
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h2)
  have h4 : ¬ p true 0 6 := fun t => c20103 h t _x34 _x39 _x37
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h4)
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h7 : ¬ p false 2 6 := fun t => c278 h h5 h3 _x8 _x17 h1 t
  have h8 : p true 2 6 := Classical.byContradiction (fun t => c15 h h7 t)
  have h9 : ¬ p false 0 3 := fun t => c20142 h t _x8 _x17 _x23 _x34 _x39 _x37
  have h10 : p true 0 3 := Classical.byContradiction (fun t => c3 h h9 t)
  have h11 : ¬ p true 1 3 := fun t => c11931 h h9 h4 t
  have h12 : ¬ p true 4 6 := fun t => c20139 h h9 t h8 h0 _x23 _x34 _x39 _x37
  have h13 : ¬ p true 1 6 := fun t => c213 h h10 _x23 _x34 h6 t _x39
  have h14 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h12)
  have h15 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h13)
  have h16 : ¬ p false 4 5 := fun t => c506 h h5 h3 _x8 _x17 t h14
  have h17 : p true 4 5 := Classical.byContradiction (fun t => c19 h h16 t)
  have h18 : ¬ p true 0 5 := fun t => c659 h t _x23 h8 _x39 _x37 h17
  have h19 : ¬ p true 5 6 := fun t => c641 h h10 _x23 _x34 h17 t _x39
  have h20 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h18)
  have h21 : ¬ p false 0 4 := fun t => c606 h h20 t h14 h15 _x8 _x17
  have h22 : p true 0 4 := Classical.byContradiction (fun t => c4 h h21 t)
  have h23 : ¬ p true 3 5 := fun t => c661 h h22 _x23 h8 _x39 t h17
  have h24 : ¬ p true 1 2 := fun t => c249 h h22 h10 _x39 h8 t h6
  exact c1355 h h2 h24 h11 h13 h18 h0 h23 h19
theorem c20144 (_x17 : p false 3 5) (_x23 : p true 0 2) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 1 5 := fun t => c19482 h t
  have h2 : ¬ p true 0 1 := fun t => c20125 h t _x34 _x39 _x37
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h2)
  have h4 : ¬ p true 0 6 := fun t => c20103 h t _x34 _x39 _x37
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h4)
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h7 : ¬ p true 2 5 := fun t => c20137 h t _x17 _x23 _x34 _x39 _x37
  have h8 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h7)
  have h9 : ¬ p false 3 6 := fun t => c19015 h h5 t h8 _x17 h3
  have h10 : ¬ p false 1 3 := fun t => c20143 h t _x17 _x23 _x34 _x39 _x37
  have h11 : p true 1 3 := Classical.byContradiction (fun t => c8 h h10 t)
  have h12 : ¬ p true 0 5 := fun t => c10284 h t h11
  have h13 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t h4 h11)
  have h14 : p false 0 3 := Classical.byContradiction (fun t => c11931 h t h4 h11)
  have h15 : ¬ p false 2 4 := fun t => c11192 h t h4 h11
  have h16 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h12)
  have h17 : ¬ p false 2 6 := fun t => c19016 h h0 h5 _x17 h14 t
  have h18 : ¬ p false 1 6 := fun t => c19017 h h5 h14 t h8 _x17
  have h19 : p true 2 6 := Classical.byContradiction (fun t => c15 h h17 t)
  have h20 : p true 1 6 := Classical.byContradiction (fun t => c11 h h18 t)
  have h21 : ¬ p true 0 4 := fun t => c223 h t _x23 h19 _x39 h11 h6
  have h22 : ¬ p true 0 3 := fun t => c213 h t _x23 _x34 h6 h20 _x39
  have h23 : ¬ p true 3 5 := fun t => c815 h h20 h11 t h13 _x34 h19
  have h24 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h21)
  have h25 : p true 5 6 := Classical.byContradiction (fun t => c1095 h h2 h22 h21 h4 h1 h7 h23 t)
  have h26 : ¬ p false 3 4 := fun t => c18995 h h24 t _x17 h8 h3
  have h27 : ¬ p false 2 3 := fun t => c19217 h h9 h5 h3 h15 t _x17 h17 h16 h26 h24
  have h28 : ¬ p true 2 3 := fun t => c801 h h6 h11 t h19 h25 h13
  exact c12 h h27 h28
theorem c20145 (_x3 : p false 0 3) (_x14 : p false 2 5) (_x15 : ¬ p false 2 6) (_x23 : p true 0 2) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h3 : ¬ p true 0 6 := fun t => c20103 h t _x34 _x39 _x37
  have h4 : ¬ p false 3 5 := fun t => c20144 h t _x23 _x34 _x39 _x37
  have h5 : ¬ p true 1 3 := fun t => c11418 h h4 h3 t
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h5)
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c17 h h4 t)
  have h8 : ¬ p true 0 1 := fun t => c20125 h t _x34 _x39 _x37
  have h9 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h8)
  have h10 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h3)
  have h11 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h12 : ¬ p false 5 6 := fun t => c18974 h t h10 _x14 h6 _x3
  have h13 : p true 5 6 := Classical.byContradiction (fun t => c21 h h12 t)
  have h14 : ¬ p true 0 5 := fun t => c637 h t _x23 _x34 _x37 _x39 h13
  have h15 : ¬ p true 0 3 := fun t => c19597 h h7 t h13 h10 h6 _x3 _x34 h2 _x39
  have h16 : ¬ p true 0 4 := fun t => c667 h t _x23 h2 h13 h7 _x37
  have h17 : ¬ p true 1 2 := fun t => c787 h h11 t h2 h13 h7 _x37
  have h18 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h14)
  have h19 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h16)
  have h20 : ¬ p false 0 2 := fun t => c17407 h h16 _x3 t
  have h21 : p true 1 6 := Classical.byContradiction (fun t => c889 h h15 h16 h14 h3 h17 h5 h0 t)
  have h22 : ¬ p false 3 6 := fun t => c18915 h t h10 _x14 h6 h18
  have h23 : ¬ p false 1 4 := fun t => c16865 h _x3 h4 h20 _x37 t h6 h10 h1 _x14 h19
  have h24 : ¬ p false 2 4 := fun t => c112 h h19 _x3 h6 h1 _x14 t
  have h25 : ¬ p false 2 3 := fun t => c12663 h _x14 h24 _x3 _x15 h23 h22 t h19 h1 h9 h6 h10
  have h26 : ¬ p true 2 3 := fun t => c827 h h21 h11 _x34 t h7 h13
  exact c12 h h25 h26
theorem c20146 (_x35 : ¬ p true 2 5) (_x15 : ¬ p false 2 6) (_x23 : p true 0 2) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h1 : ¬ p false 3 5 := fun t => c20144 h t _x23 _x34 _x39 _x37
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h h1 t)
  have h3 : ¬ p true 0 1 := fun t => c20125 h t _x34 _x39 _x37
  have h4 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h3)
  have h5 : ¬ p true 0 6 := fun t => c20103 h t _x34 _x39 _x37
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h5)
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h8 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h9 : ¬ p false 0 3 := fun t => c20145 h t h8 _x15 _x23 _x34 _x39 _x37
  have h10 : p true 0 3 := Classical.byContradiction (fun t => c3 h h9 t)
  have h11 : ¬ p true 4 6 := fun t => c20139 h h9 t h0 _x35 _x23 _x34 _x39 _x37
  have h12 : ¬ p true 1 6 := fun t => c213 h h10 _x23 _x34 h7 t _x39
  have h13 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h11)
  have h14 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h12)
  have h15 : ¬ p false 4 5 := fun t => c18892 h h13 h6 h8 h4 t
  have h16 : p true 4 5 := Classical.byContradiction (fun t => c19 h h15 t)
  have h17 : ¬ p true 0 5 := fun t => c659 h t _x23 h0 _x39 _x37 h16
  have h18 : ¬ p true 0 4 := fun t => c661 h t _x23 h0 _x39 h2 h16
  have h19 : ¬ p true 5 6 := fun t => c641 h h10 _x23 _x34 h16 t _x39
  have h20 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h17)
  have h21 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h18)
  have h22 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h19)
  exact c18422 h h21 h22 h14 h8 h9 h5 h20 h1 h15
theorem c20147 (_x14 : p false 2 5) (_x4 : p false 0 4) (_x5 : p false 0 5) (_x24 : p true 0 3) (_x11 : p false 1 6) (_x36 : p true 2 6) (_x38 : p true 3 5) (_x23 : p true 0 2) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p false 4 6 := fun t => c18941 h t _x5 _x14 _x11 _x4
  have h1 : ¬ p false 4 5 := fun t => c18950 h _x6 _x4 _x11 _x14 t
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c20 h h0 t)
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c19 h h1 t)
  exact c665 h _x24 _x23 _x36 h2 h3 _x38
theorem c20148 (_x40 : p true 4 5) (_x14 : ¬ p false 2 5) (_x4 : p false 0 4) (_x5 : p false 0 5) (_x3 : ¬ p false 0 3) (_x35 : p true 2 5) (_x15 : ¬ p false 2 6) (_x8 : p false 1 3) (_x17 : ¬ p false 3 5) (_x23 : p true 0 2) (_x6 : p false 0 6) (_x34 : p true 2 4) (_x39 : p true 3 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h2 : ¬ p true 4 6 := fun t => c653 h h1 _x23 _x35 _x40 t _x39
  have h3 : ¬ p true 5 6 := fun t => c641 h h1 _x23 _x34 _x40 t _x39
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h2)
  have h5 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h3)
  have h6 : ¬ p false 2 4 := fun t => c18928 h h0 h4 _x6 t _x5
  have h7 : ¬ p false 3 4 := fun t => c610 h _x6 _x5 h0 _x8 t h4
  have h8 : ¬ p false 0 2 := fun t => c18971 h h0 h4 _x4 h5 t
  have h9 : ¬ p false 3 6 := fun t => c608 h _x5 _x4 h4 t _x8 h0
  exact c1418 h h8 h6 _x14 _x15 _x3 h7 _x17 h9
theorem c20149 (_x4 : p false 0 4) (_x5 : p false 0 5) (_x3 : ¬ p false 0 3) (_x11 : p false 1 6) (_x35 : p true 2 5) (_x15 : ¬ p false 2 6) (_x8 : p false 1 3) (_x17 : ¬ p false 3 5) (_x23 : p true 0 2) (_x6 : p false 0 6) (_x34 : p true 2 4) (_x39 : p true 3 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h4 : ¬ p false 2 5 := fun t => c20147 h t _x4 _x5 h1 _x11 h2 h3 _x23 _x6
  have h5 : ¬ p true 4 5 := fun t => c20148 h t h4 _x4 _x5 _x3 _x35 _x15 _x8 _x17 _x23 _x6 _x34 _x39
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h5)
  have h7 : ¬ p false 2 4 := fun t => c18930 h _x6 t _x11 h6 _x5
  have h8 : ¬ p false 3 4 := fun t => c620 h _x6 _x5 h6 t _x8 _x11
  have h9 : ¬ p false 3 6 := fun t => c602 h _x6 _x4 h6 h0 _x8 t
  have h10 : p false 0 2 := Classical.byContradiction (fun t => c1418 h t h7 h4 _x15 _x3 h8 _x17 h9)
  have h11 : ¬ p false 4 6 := fun t => c16972 h t h6 _x5 h9 _x11 _x6 _x17 h8 h4 h0 _x15 _x8
  have h12 : ¬ p false 5 6 := fun t => c18972 h _x4 t _x11 h10 h6
  have h13 : p true 4 6 := Classical.byContradiction (fun t => c20 h h11 t)
  have h14 : p true 5 6 := Classical.byContradiction (fun t => c21 h h12 t)
  exact c645 h h1 _x23 _x34 h13 h14 h3
theorem c20150 (_x5 : p false 0 5) (_x3 : ¬ p false 0 3) (_x11 : p false 1 6) (_x35 : p true 2 5) (_x15 : ¬ p false 2 6) (_x8 : p false 1 3) (_x17 : ¬ p false 3 5) (_x23 : p true 0 2) (_x1 : p false 0 1) (_x6 : p false 0 6) (_x34 : p true 2 4) (_x39 : p true 3 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : ¬ p false 0 4 := fun t => c20149 h t _x5 _x3 _x11 _x35 _x15 _x8 _x17 _x23 _x6 _x34 _x39
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c4 h h3 t)
  have h5 : ¬ p true 4 6 := fun t => c649 h h4 _x23 _x35 h2 _x39 t
  have h6 : ¬ p true 4 5 := fun t => c661 h h4 _x23 h1 _x39 h2 t
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h5)
  have h8 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h6)
  have h9 : ¬ p false 2 4 := fun t => c18928 h h0 h7 _x6 t _x5
  have h10 : ¬ p false 3 4 := fun t => c610 h _x6 _x5 h0 _x8 t h7
  have h11 : ¬ p false 0 2 := fun t => c18893 h h0 h7 h8 _x6 t
  have h12 : ¬ p false 3 6 := fun t => c510 h _x5 _x1 _x8 t h7 h8
  have h13 : ¬ p false 2 5 := fun t => c18892 h h7 _x6 t _x1 h8
  exact c1418 h h11 h9 h13 _x15 _x3 h10 _x17 h12
theorem c20151 (_x3 : ¬ p false 0 3) (_x15 : ¬ p false 2 6) (_x23 : p true 0 2) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h1 : ¬ p false 3 5 := fun t => c20144 h t _x23 _x34 _x39 _x37
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h h1 t)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c20146 h t _x15 _x23 _x34 _x39 _x37)
  have h4 : ¬ p true 1 6 := fun t => c831 h t h0 _x34 h3 h2 _x39
  have h5 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h4)
  have h6 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h7 : ¬ p true 0 6 := fun t => c20103 h t _x34 _x39 _x37
  have h8 : ¬ p true 1 3 := fun t => c11418 h h1 h7 t
  have h9 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h8)
  have h10 : ¬ p true 0 1 := fun t => c20125 h t _x34 _x39 _x37
  have h11 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h10)
  have h12 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h7)
  have h13 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h14 : ¬ p false 0 5 := fun t => c20150 h t _x3 h5 h3 _x15 h9 h1 _x23 h11 h12 _x34 _x39
  have h15 : p true 0 5 := Classical.byContradiction (fun t => c5 h h14 t)
  have h16 : ¬ p true 5 6 := fun t => c637 h h15 _x23 _x34 _x37 _x39 t
  have h17 : ¬ p true 4 5 := fun t => c699 h h15 h13 _x39 h6 _x34 t
  have h18 : ¬ p true 4 6 := fun t => c643 h h15 _x23 _x34 t _x39 h2
  have h19 : ¬ p true 0 4 := fun t => c721 h h15 t _x37 _x39 h6 h3
  have h20 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h16)
  have h21 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h17)
  have h22 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h18)
  have h23 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h19)
  have h24 : ¬ p false 2 4 := fun t => c18949 h h12 h20 h11 h21 t
  have h25 : ¬ p false 3 4 := fun t => c502 h h12 h11 h9 t h21 h20
  have h26 : ¬ p false 3 6 := fun t => c512 h h23 h11 h9 t h20 h21
  have h27 : ¬ p false 0 2 := fun t => c18972 h h23 h20 h5 t h21
  have h28 : ¬ p false 2 5 := fun t => c18903 h h22 h20 h11 h23 t
  exact c1418 h h27 h24 h28 _x15 _x3 h25 h1 h26
theorem c20152 (_x26 : p true 0 5) (_x15 : ¬ p false 2 6) (_x23 : p true 0 2) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 0 3 := Classical.byContradiction (fun t => c20151 h t _x15 _x23 _x34 _x39 _x37)
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h2 : ¬ p false 3 5 := fun t => c20144 h t _x23 _x34 _x39 _x37
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h h2 t)
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c20146 h t _x15 _x23 _x34 _x39 _x37)
  have h5 : ¬ p true 1 6 := fun t => c831 h t h1 _x34 h4 h3 _x39
  have h6 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h5)
  have h7 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h8 : ¬ p true 0 6 := fun t => c20103 h t _x34 _x39 _x37
  have h9 : ¬ p true 1 3 := fun t => c11418 h h2 h8 t
  have h10 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h9)
  have h11 : ¬ p true 5 6 := fun t => c637 h _x26 _x23 _x34 _x37 _x39 t
  have h12 : ¬ p true 4 5 := fun t => c659 h _x26 _x23 h7 _x39 _x37 t
  have h13 : ¬ p true 0 4 := fun t => c721 h _x26 t _x37 _x39 h7 h4
  have h14 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h11)
  have h15 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h12)
  have h16 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h13)
  exact c560 h h16 h0 h10 h6 h14 h15
theorem c20153 (_x19 : p false 4 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x11 : p false 1 6) (_x35 : p true 2 5) (_x8 : p false 1 3) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 0 6 := fun t => c20103 h t _x34 _x39 _x37
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h1)
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h4 : ¬ p false 4 6 := fun t => c554 h h2 _x3 _x8 h0 _x19 t
  have h5 : ¬ p false 2 3 := fun t => c19012 h h0 _x3 t _x4 _x19
  have h6 : ¬ p false 5 6 := fun t => c560 h _x4 _x3 _x8 _x11 t _x19
  have h7 : p true 4 6 := Classical.byContradiction (fun t => c20 h h4 t)
  have h8 : p true 2 3 := Classical.byContradiction (fun t => c12 h h5 t)
  have h9 : p true 5 6 := Classical.byContradiction (fun t => c21 h h6 t)
  exact c13339 h h7 _x39 h9 h1 _x35 h3 _x34 _x37 h8
theorem c20154 (_x4 : p false 0 4) (_x15 : ¬ p false 2 6) (_x23 : p true 0 2) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : ¬ p true 0 5 := fun t => c20152 h t _x15 _x23 _x34 _x39 _x37
  have h3 : p false 0 3 := Classical.byContradiction (fun t => c20151 h t _x15 _x23 _x34 _x39 _x37)
  have h4 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h5 : ¬ p false 3 5 := fun t => c20144 h t _x23 _x34 _x39 _x37
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h h5 t)
  have h7 : p true 2 5 := Classical.byContradiction (fun t => c20146 h t _x15 _x23 _x34 _x39 _x37)
  have h8 : ¬ p true 1 6 := fun t => c831 h t h4 _x34 h7 h6 _x39
  have h9 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h8)
  have h10 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h11 : ¬ p true 0 6 := fun t => c20103 h t _x34 _x39 _x37
  have h12 : ¬ p true 1 3 := fun t => c11418 h h5 h11 t
  have h13 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h12)
  have h14 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h11)
  have h15 : ¬ p false 4 5 := fun t => c20153 h t _x4 h3 h9 h7 h13 _x34 _x39 _x37
  have h16 : p true 4 5 := Classical.byContradiction (fun t => c19 h h15 t)
  have h17 : ¬ p true 0 4 := fun t => c661 h t _x23 h10 _x39 h6 h16
  have h18 : ¬ p true 1 2 := fun t => c781 h h4 t h10 _x39 h6 h16
  have h19 : p true 0 3 := Classical.byContradiction (fun t => c889 h t h17 h2 h11 h18 h12 h0 h8)
  have h20 : ¬ p true 5 6 := fun t => c19597 h h6 h19 t h14 h13 h3 _x34 h10 _x39
  have h21 : ¬ p true 4 6 := fun t => c653 h h19 _x23 h7 h16 t _x39
  have h22 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h20)
  have h23 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h21)
  exact c556 h _x4 h3 h13 h1 h22 h23
theorem c20155 (_x15 : ¬ p false 2 6) (_x23 : p true 0 2) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 0 6 := fun t => c20103 h t _x34 _x39 _x37
  have h2 : ¬ p false 3 5 := fun t => c20144 h t _x23 _x34 _x39 _x37
  have h3 : ¬ p true 1 3 := fun t => c11418 h h2 h1 t
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h3)
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17 h h2 t)
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h1)
  have h7 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h8 : p true 2 5 := Classical.byContradiction (fun t => c20146 h t _x15 _x23 _x34 _x39 _x37)
  have h9 : p false 0 3 := Classical.byContradiction (fun t => c20151 h t _x15 _x23 _x34 _x39 _x37)
  have h10 : ¬ p false 0 4 := fun t => c20154 h t _x15 _x23 _x34 _x39 _x37
  have h11 : p true 0 4 := Classical.byContradiction (fun t => c4 h h10 t)
  have h12 : ¬ p true 4 6 := fun t => c649 h h11 _x23 h8 h5 _x39 t
  have h13 : ¬ p true 4 5 := fun t => c661 h h11 _x23 h7 _x39 h5 t
  have h14 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h12)
  have h15 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h13)
  exact c554 h h6 h9 h4 h0 h15 h14
theorem c20156 (_x25 : p true 0 4) (_x3 : p false 0 3) (_x23 : p true 0 2) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 1 5 := fun t => c19482 h t
  have h2 : ¬ p true 0 6 := fun t => c20103 h t _x34 _x39 _x37
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h2)
  have h4 : ¬ p false 3 5 := fun t => c20144 h t _x23 _x34 _x39 _x37
  have h5 : ¬ p true 1 3 := fun t => c11418 h h4 h2 t
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h5)
  have h7 : p false 2 6 := Classical.byContradiction (fun t => c20155 h t _x23 _x34 _x39 _x37)
  have h8 : ¬ p false 2 5 := fun t => c350 h h3 _x3 h6 h0 t h7
  have h9 : p true 2 5 := Classical.byContradiction (fun t => c14 h h8 t)
  have h10 : p true 3 5 := Classical.byContradiction (fun t => c17 h h4 t)
  have h11 : ¬ p true 0 1 := fun t => c20125 h t _x34 _x39 _x37
  have h12 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h13 : ¬ p true 4 6 := fun t => c649 h _x25 _x23 h9 h10 _x39 t
  have h14 : ¬ p true 5 6 := fun t => c655 h _x25 _x23 h9 t _x39 _x37
  have h15 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h13)
  have h16 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h14)
  have h17 : ¬ p false 4 5 := fun t => c554 h h3 _x3 h6 h0 t h15
  have h18 : ¬ p false 0 5 := fun t => c18940 h _x3 h16 h7 h6 t
  have h19 : p true 4 5 := Classical.byContradiction (fun t => c19 h h17 t)
  have h20 : p true 0 5 := Classical.byContradiction (fun t => c5 h h18 t)
  have h21 : ¬ p true 2 6 := fun t => c661 h _x25 _x23 t _x39 h10 h19
  have h22 : ¬ p true 1 2 := fun t => c75 h h20 _x23 t h12 _x37 h10
  exact c1404 h h11 h22 h5 h1 h2 h21 h13 h14
theorem c20157 (_x3 : p false 0 3) (_x23 : p true 0 2) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 1 5 := fun t => c19482 h t
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c20155 h t _x23 _x34 _x39 _x37)
  have h3 : ¬ p true 0 6 := fun t => c20103 h t _x34 _x39 _x37
  have h4 : ¬ p false 3 5 := fun t => c20144 h t _x23 _x34 _x39 _x37
  have h5 : ¬ p true 1 3 := fun t => c11418 h h4 h3 t
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h5)
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c17 h h4 t)
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h3)
  have h9 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h10 : ¬ p false 2 5 := fun t => c350 h h8 _x3 h6 h0 t h2
  have h11 : p true 2 5 := Classical.byContradiction (fun t => c14 h h10 t)
  have h12 : ¬ p true 1 6 := fun t => c831 h t h9 _x34 h11 h7 _x39
  have h13 : ¬ p true 0 4 := fun t => c20156 h t _x3 _x23 _x34 _x39 _x37
  have h14 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h13)
  have h15 : ¬ p false 4 6 := fun t => c19009 h t _x3 h2 h14 h6
  have h16 : ¬ p false 4 5 := fun t => c18951 h h0 h2 t h8 h14
  have h17 : p true 4 6 := Classical.byContradiction (fun t => c20 h h15 t)
  have h18 : p true 4 5 := Classical.byContradiction (fun t => c19 h h16 t)
  have h19 : ¬ p true 0 5 := fun t => c643 h t _x23 _x34 h17 _x39 h7
  have h20 : ¬ p true 1 2 := fun t => c769 h h9 t h11 h7 _x39 h17
  have h21 : ¬ p true 0 3 := fun t => c653 h t _x23 h11 h18 h17 _x39
  exact c889 h h21 h13 h19 h3 h20 h5 h1 h12
theorem c20158 (_x41 : ¬ p true 4 6) (_x4 : p false 0 4) (_x23 : p true 0 2) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h3 : ¬ p false 3 5 := fun t => c20144 h t _x23 _x34 _x39 _x37
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h h3 t)
  have h5 : ¬ p false 0 3 := fun t => c20157 h t _x23 _x34 _x39 _x37
  have h6 : p true 0 3 := Classical.byContradiction (fun t => c3 h h5 t)
  have h7 : ¬ p true 0 6 := fun t => c20103 h t _x34 _x39 _x37
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h7)
  have h9 : p false 2 6 := Classical.byContradiction (fun t => c20155 h t _x23 _x34 _x39 _x37)
  have h10 : ¬ p false 4 5 := fun t => c18951 h h1 h9 t h8 _x4
  have h11 : p true 4 5 := Classical.byContradiction (fun t => c19 h h10 t)
  have h12 : ¬ p true 1 2 := fun t => c77 h h6 _x23 t h2 h11 h4
  have h13 : ¬ p true 1 3 := fun t => c11418 h h3 h7 t
  have h14 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h13)
  have h15 : ¬ p true 5 6 := fun t => c17452 h t _x34 h4 _x39 _x4 _x23 h14 h9 h11
  have h16 : ¬ p true 0 1 := fun t => c20125 h t _x34 _x39 _x37
  have h17 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h18 : p true 2 6 := Classical.byContradiction (fun t => c1404 h h16 h12 h13 h0 h7 t _x41 h15)
  have h19 : ¬ p false 0 5 := fun t => c18909 h h17 h1 h9 t _x4
  have h20 : ¬ p true 0 5 := fun t => c659 h t _x23 h18 _x39 _x37 h11
  exact c5 h h19 h20
theorem c20159 (_x4 : p false 0 4) (_x23 : p true 0 2) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h2 : ¬ p false 0 3 := fun t => c20157 h t _x23 _x34 _x39 _x37
  have h3 : p true 0 3 := Classical.byContradiction (fun t => c3 h h2 t)
  have h4 : ¬ p true 1 6 := fun t => c213 h h3 _x23 _x34 h1 t _x39
  have h5 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h4)
  have h6 : p false 2 6 := Classical.byContradiction (fun t => c20155 h t _x23 _x34 _x39 _x37)
  have h7 : ¬ p true 0 6 := fun t => c20103 h t _x34 _x39 _x37
  have h8 : ¬ p false 3 5 := fun t => c20144 h t _x23 _x34 _x39 _x37
  have h9 : ¬ p true 1 3 := fun t => c11418 h h8 h7 t
  have h10 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h9)
  have h11 : p true 3 5 := Classical.byContradiction (fun t => c17 h h8 t)
  have h12 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h7)
  have h13 : ¬ p false 4 5 := fun t => c18951 h h0 h6 t h12 _x4
  have h14 : p true 4 5 := Classical.byContradiction (fun t => c19 h h13 t)
  have h15 : ¬ p true 5 6 := fun t => c17452 h t _x34 h11 _x39 _x4 _x23 h10 h6 h14
  have h16 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h15)
  have h17 : p true 4 6 := Classical.byContradiction (fun t => c20158 h t _x4 _x23 _x34 _x39 _x37)
  have h18 : ¬ p true 0 5 := fun t => c643 h t _x23 _x34 h17 _x39 h11
  have h19 : ¬ p true 2 5 := fun t => c653 h h3 _x23 t h14 h17 _x39
  have h20 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h18)
  have h21 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h19)
  exact c18422 h _x4 h16 h5 h21 h2 h7 h20 h8 h13
theorem c20160 (_x19 : ¬ p false 4 5) (_x18 : ¬ p false 3 6) (_x12 : ¬ p false 2 3) (_x14 : p false 2 5) (_x5 : p false 0 5) (_x21 : p false 5 6) (_x4 : ¬ p false 0 4) (_x11 : p false 1 6) (_x3 : ¬ p false 0 3) (_x15 : p false 2 6) (_x17 : ¬ p false 3 5) (_x1 : p false 0 1) (_x6 : p false 0 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c17793 h _x11 _x12 _x19 _x3 _x21 _x18 _x17 _x6 t _x1 _x14)
  have h2 : ¬ p false 2 4 := fun t => c18928 h h0 h1 _x6 t _x5
  have h3 : ¬ p false 1 4 := fun t => c402 h _x5 _x1 t h1 _x15 _x14
  exact c1621 h _x3 _x12 _x17 _x18 _x4 h3 h2 _x19
theorem c20161 (_x18 : ¬ p false 3 6) (_x12 : ¬ p false 2 3) (_x6 : p false 0 6) (_x14 : p false 2 5) (_x5 : p false 0 5) (_x21 : p false 5 6) (_x4 : ¬ p false 0 4) (_x11 : p false 1 6) (_x3 : ¬ p false 0 3) (_x15 : p false 2 6) (_x17 : ¬ p false 3 5) (_x1 : p false 0 1) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c20160 h t _x18 _x12 _x14 _x5 _x21 _x4 _x11 _x3 _x15 _x17 _x1 _x6)
  have h2 : ¬ p false 2 4 := fun t => c410 h _x6 _x1 h0 h1 t _x15
  have h3 : ¬ p false 1 4 := fun t => c398 h _x6 _x1 t h1 _x14 _x15
  have h4 : ¬ p false 4 6 := fun t => c18892 h t _x6 _x14 _x1 h1
  exact c1620 h _x3 _x12 _x17 _x18 _x4 h3 h2 h4
theorem c20162 (_x40 : p true 4 5) (_x4 : ¬ p false 0 4) (_x3 : ¬ p false 0 3) (_x15 : p false 2 6) (_x17 : ¬ p false 3 5) (_x23 : p true 0 2) (_x22 : ¬ p true 0 1) (_x27 : ¬ p true 0 6) (_x34 : p true 2 4) (_x30 : p true 1 4) (_x39 : p true 3 6) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h3 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h4 : ¬ p true 1 6 := fun t => c213 h h3 _x23 _x34 _x30 t _x39
  have h5 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h4)
  have h6 : ¬ p true 1 3 := fun t => c11418 h _x17 _x27 t
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h6)
  have h8 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h9 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h10 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h11 : ¬ p true 1 2 := fun t => c77 h h3 _x23 t _x30 _x40 h8
  have h12 : ¬ p true 5 6 := fun t => c641 h h3 _x23 _x34 _x40 t _x39
  have h13 : ¬ p true 2 6 := fun t => c661 h h2 _x23 t _x39 h8 _x40
  have h14 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h12)
  have h15 : p true 4 6 := Classical.byContradiction (fun t => c1404 h _x22 h11 h6 h0 _x27 h13 t h12)
  have h16 : ¬ p true 0 5 := fun t => c643 h t _x23 _x34 h15 _x39 h8
  have h17 : ¬ p true 2 5 := fun t => c653 h h3 _x23 t _x40 h15 _x39
  have h18 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h16)
  have h19 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h17)
  have h20 : ¬ p false 2 3 := fun t => c372 h h10 h18 h1 h7 t _x15
  have h21 : ¬ p false 3 6 := fun t => c18915 h t h10 h19 h7 h18
  exact c20161 h h21 h20 h10 h19 h18 h14 _x4 h5 _x3 _x15 _x17 h9
theorem c20163 (_x41 : p true 4 6) (_x40 : ¬ p true 4 5) (_x25 : p true 0 4) (_x24 : p true 0 3) (_x29 : ¬ p true 1 3) (_x38 : p true 3 5) (_x23 : p true 0 2) (_x22 : ¬ p true 0 1) (_x34 : p true 2 4) (_x30 : p true 1 4) (_x39 : p true 3 6) : False := by
  have h0 : ¬ p true 1 6 := fun t => c213 h _x24 _x23 _x34 _x30 t _x39
  have h1 : ¬ p true 0 5 := fun t => c643 h t _x23 _x34 _x41 _x39 _x38
  have h2 : ¬ p true 1 2 := fun t => c197 h _x24 _x23 t _x30 _x41 _x39
  have h3 : ¬ p true 5 6 := fun t => c645 h _x24 _x23 _x34 _x41 t _x38
  have h4 : ¬ p true 2 5 := fun t => c649 h _x25 _x23 t _x38 _x39 _x41
  exact c1354 h _x22 h2 _x29 h0 h1 h4 _x40 h3
theorem c20164 (_x23 : p true 0 2) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : ¬ p true 0 1 := fun t => c20125 h t _x34 _x39 _x37
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h1)
  have h3 : ¬ p true 0 6 := fun t => c20103 h t _x34 _x39 _x37
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h3)
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h6 : ¬ p false 3 5 := fun t => c20144 h t _x23 _x34 _x39 _x37
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c17 h h6 t)
  have h8 : ¬ p true 1 3 := fun t => c11418 h h6 h3 t
  have h9 : p false 2 6 := Classical.byContradiction (fun t => c20155 h t _x23 _x34 _x39 _x37)
  have h10 : ¬ p false 0 3 := fun t => c20157 h t _x23 _x34 _x39 _x37
  have h11 : p true 0 3 := Classical.byContradiction (fun t => c3 h h10 t)
  have h12 : ¬ p false 0 4 := fun t => c20159 h t _x23 _x34 _x39 _x37
  have h13 : p true 0 4 := Classical.byContradiction (fun t => c4 h h12 t)
  have h14 : ¬ p true 4 5 := fun t => c20162 h t h12 h10 h9 h6 _x23 h1 h3 _x34 h5 _x39
  have h15 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h14)
  have h16 : ¬ p true 4 6 := fun t => c20163 h t h14 h13 h11 h8 h7 _x23 h1 _x34 h5 _x39
  have h17 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h16)
  have h18 : ¬ p false 0 5 := fun t => c18907 h h17 h9 t h15 h2
  have h19 : ¬ p false 2 5 := fun t => c18892 h h17 h4 t h2 h15
  have h20 : p true 0 5 := Classical.byContradiction (fun t => c5 h h18 t)
  have h21 : p true 2 5 := Classical.byContradiction (fun t => c14 h h19 t)
  have h22 : ¬ p true 5 6 := fun t => c637 h h20 _x23 _x34 _x37 _x39 t
  have h23 : ¬ p true 1 2 := fun t => c75 h h20 _x23 t h5 _x37 h7
  have h24 : ¬ p true 2 6 := fun t => c721 h h20 h13 _x37 _x39 t h21
  exact c1404 h h1 h23 h8 h0 h3 h24 h16 h22
theorem c20165 (_x26 : p true 0 5) (_x28 : ¬ p true 1 2) (_x35 : p true 2 5) (_x3 : ¬ p false 0 3) (_x25 : p true 0 4) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h2 : ¬ p true 5 6 := fun t => c705 h _x25 h1 _x39 t _x35 _x34
  have h3 : ¬ p true 0 6 := fun t => c20103 h t _x34 _x39 _x37
  have h4 : ¬ p true 1 3 := fun t => c11931 h _x3 h3 t
  have h5 : ¬ p true 0 1 := fun t => c20125 h t _x34 _x39 _x37
  have h6 : ¬ p true 4 6 := fun t => c703 h _x26 h1 _x39 t _x34 _x35
  have h7 : ¬ p true 2 6 := fun t => c721 h _x26 _x25 _x37 _x39 t _x35
  exact c1404 h h5 _x28 h4 h0 h3 h7 h6 h2
theorem c20166 (_x35 : p true 2 5) (_x17 : ¬ p false 3 5) (_x3 : ¬ p false 0 3) (_x4 : ¬ p false 0 4) (_x15 : p false 2 6) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : ¬ p true 0 6 := fun t => c20103 h t _x34 _x39 _x37
  have h3 : ¬ p true 1 3 := fun t => c11931 h _x3 h2 t
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h3)
  have h5 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h6 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h7 : ¬ p true 0 2 := fun t => c20164 h t _x34 _x39 _x37
  have h8 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h7)
  have h9 : ¬ p true 0 1 := fun t => c20125 h t _x34 _x39 _x37
  have h10 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h9)
  have h11 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h2)
  have h12 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h13 : ¬ p true 1 6 := fun t => c831 h t h12 _x34 _x35 h1 _x39
  have h14 : ¬ p true 5 6 := fun t => c705 h h6 h5 _x39 t _x35 _x34
  have h15 : ¬ p true 1 2 := fun t => c129 h h6 h5 h1 _x35 t h12
  have h16 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h13)
  have h17 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h14)
  have h18 : ¬ p true 0 5 := fun t => c20165 h t h15 _x35 _x3 h6 _x34 _x39 _x37
  have h19 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h18)
  have h20 : ¬ p false 3 6 := fun t => c342 h h19 h8 _x15 t h4 h0
  have h21 : p false 4 5 := Classical.byContradiction (fun t => c19993 h h19 _x17 h20 h17 h16 _x3 h8 h10 h4 _x4 t)
  have h22 : ¬ p false 2 4 := fun t => c410 h h11 h10 h0 h21 t _x15
  have h23 : ¬ p false 4 6 := fun t => c18893 h h0 t h21 h11 h8
  exact c18491 h _x15 h17 h19 h4 _x3 h16 h23 h22 h8 h21
theorem c20167 (_x19 : p false 4 5) (_x20 : ¬ p false 4 6) (_x21 : p false 5 6) (_x12 : ¬ p false 2 3) (_x18 : ¬ p false 3 6) (_x17 : ¬ p false 3 5) (_x3 : ¬ p false 0 3) (_x4 : ¬ p false 0 4) (_x15 : p false 2 6) (_x2 : p false 0 2) (_x1 : p false 0 1) (_x6 : p false 0 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 2 4 := fun t => c410 h _x6 _x1 h0 _x19 t _x15
  have h2 : ¬ p false 1 4 := fun t => c18946 h t _x6 _x21 _x19 _x2
  exact c1620 h _x3 _x12 _x17 _x18 _x4 h2 h1 _x20
theorem c20168 (_x20 : ¬ p false 4 6) (_x21 : p false 5 6) (_x12 : ¬ p false 2 3) (_x5 : p false 0 5) (_x18 : ¬ p false 3 6) (_x17 : ¬ p false 3 5) (_x3 : ¬ p false 0 3) (_x4 : ¬ p false 0 4) (_x15 : p false 2 6) (_x2 : p false 0 2) (_x1 : p false 0 1) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p false 4 5 := fun t => c20167 h t _x20 _x21 _x12 _x18 _x17 _x3 _x4 _x15 _x2 _x1 _x6
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c1619 h _x3 _x12 _x17 _x18 _x4 t h0 _x20)
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c1618 h _x3 _x12 _x17 _x18 _x4 t h0 _x20)
  exact c396 h _x5 _x1 h1 h2 _x15 _x21
theorem c20169 (_x20 : p false 4 6) (_x12 : ¬ p false 2 3) (_x5 : p false 0 5) (_x18 : ¬ p false 3 6) (_x14 : p false 2 5) (_x17 : ¬ p false 3 5) (_x3 : ¬ p false 0 3) (_x4 : ¬ p false 0 4) (_x15 : p false 2 6) (_x2 : p false 0 2) (_x1 : p false 0 1) (_x6 : p false 0 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 4 5 := fun t => c412 h _x2 _x1 h0 t _x20 _x15
  have h2 : ¬ p false 2 4 := fun t => c18928 h h0 _x20 _x6 t _x5
  have h3 : ¬ p false 1 4 := fun t => c402 h _x5 _x1 t _x20 _x15 _x14
  exact c1621 h _x3 _x12 _x17 _x18 _x4 h3 h2 h1
theorem c20170 (_x5 : p false 0 5) (_x17 : ¬ p false 3 5) (_x3 : ¬ p false 0 3) (_x4 : ¬ p false 0 4) (_x15 : p false 2 6) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 0 6 := fun t => c20103 h t _x34 _x39 _x37
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h1)
  have h3 : ¬ p true 1 3 := fun t => c11931 h _x3 h1 t
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h3)
  have h5 : ¬ p true 0 2 := fun t => c20164 h t _x34 _x39 _x37
  have h6 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h5)
  have h7 : ¬ p true 2 5 := fun t => c20166 h t _x17 _x3 _x4 _x15 _x34 _x39 _x37
  have h8 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h7)
  have h9 : ¬ p false 3 6 := fun t => c330 h h2 h6 h8 h0 h4 t
  have h10 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h11 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h12 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h13 : ¬ p true 0 1 := fun t => c20125 h t _x34 _x39 _x37
  have h14 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h13)
  have h15 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h16 : ¬ p false 2 3 := fun t => c372 h h2 _x5 h0 h4 t _x15
  have h17 : ¬ p false 4 6 := fun t => c20169 h t h16 _x5 h9 h8 _x17 _x3 _x4 _x15 h6 h14 h2
  have h18 : p true 4 6 := Classical.byContradiction (fun t => c20 h h17 t)
  have h19 : ¬ p false 5 6 := fun t => c20168 h h17 t h16 _x5 h9 _x17 _x3 _x4 _x15 h6 h14 h2
  have h20 : p true 5 6 := Classical.byContradiction (fun t => c21 h h19 t)
  have h21 : ¬ p true 4 5 := fun t => c2332 h _x37 h10 h20 h18 t _x39
  have h22 : ¬ p true 1 6 := fun t => c577 h h12 h11 h10 h20 t h15
  have h23 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h21)
  have h24 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h22)
  exact c20107 h h23 _x5 h24 h16 _x3 h8 h4 h6 h2
theorem c20171 (_x20 : ¬ p false 4 6) (_x12 : ¬ p false 2 3) (_x11 : p false 1 6) (_x21 : p false 5 6) (_x18 : ¬ p false 3 6) (_x14 : p false 2 5) (_x17 : ¬ p false 3 5) (_x3 : ¬ p false 0 3) (_x4 : ¬ p false 0 4) (_x15 : p false 2 6) (_x2 : p false 0 2) (_x1 : p false 0 1) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p false 4 5 := fun t => c20167 h t _x20 _x21 _x12 _x18 _x17 _x3 _x4 _x15 _x2 _x1 _x6
  exact c17793 h _x11 _x12 h0 _x3 _x21 _x18 _x17 _x6 _x20 _x1 _x14
theorem c20172 (_x12 : ¬ p false 2 3) (_x11 : p false 1 6) (_x6 : p false 0 6) (_x21 : p false 5 6) (_x18 : ¬ p false 3 6) (_x14 : p false 2 5) (_x17 : ¬ p false 3 5) (_x3 : ¬ p false 0 3) (_x4 : ¬ p false 0 4) (_x15 : p false 2 6) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c20171 h t _x12 _x11 _x21 _x18 _x14 _x17 _x3 _x4 _x15 _x2 _x1 _x6)
  have h2 : ¬ p false 4 5 := fun t => c412 h _x2 _x1 h0 t h1 _x15
  have h3 : ¬ p false 2 4 := fun t => c416 h _x2 _x1 h0 _x21 h1 t
  have h4 : ¬ p false 1 4 := fun t => c404 h _x2 _x1 t h1 _x21 _x14
  exact c1621 h _x3 _x12 _x17 _x18 _x4 h4 h3 h2
theorem c20173 (_x17 : ¬ p false 3 5) (_x3 : ¬ p false 0 3) (_x4 : ¬ p false 0 4) (_x15 : p false 2 6) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 0 6 := fun t => c20103 h t _x34 _x39 _x37
  have h2 : ¬ p true 1 3 := fun t => c11931 h _x3 h1 t
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h2)
  have h4 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h5 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h6 : ¬ p true 0 2 := fun t => c20164 h t _x34 _x39 _x37
  have h7 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h6)
  have h8 : ¬ p true 0 1 := fun t => c20125 h t _x34 _x39 _x37
  have h9 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h8)
  have h10 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h1)
  have h11 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h12 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h13 : ¬ p true 2 5 := fun t => c20166 h t _x17 _x3 _x4 _x15 _x34 _x39 _x37
  have h14 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h13)
  have h15 : ¬ p false 3 6 := fun t => c330 h h10 h7 h14 h0 h3 t
  have h16 : ¬ p false 0 5 := fun t => c20170 h t _x17 _x3 _x4 _x15 _x34 _x39 _x37
  have h17 : p true 0 5 := Classical.byContradiction (fun t => c5 h h16 t)
  have h18 : ¬ p true 5 6 := fun t => c20045 h t h4 h13 h17 h6 h5 _x34 _x39 _x37
  have h19 : ¬ p true 1 6 := fun t => c593 h h17 h5 h11 t _x39 h12
  have h20 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h18)
  have h21 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h19)
  have h22 : ¬ p false 2 3 := fun t => c322 h h10 h7 t h3 h0 h20
  exact c20172 h h22 h21 h10 h20 h15 h14 _x17 _x3 _x4 _x15 h7 h9
theorem c20174 (_x3 : ¬ p false 0 3) (_x4 : ¬ p false 0 4) (_x15 : p false 2 6) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h2 : ¬ p true 0 2 := fun t => c20164 h t _x34 _x39 _x37
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h2)
  have h4 : ¬ p true 0 1 := fun t => c20125 h t _x34 _x39 _x37
  have h5 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h4)
  have h6 : ¬ p true 0 6 := fun t => c20103 h t _x34 _x39 _x37
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h6)
  have h8 : ¬ p true 1 3 := fun t => c11931 h _x3 h6 t
  have h9 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h8)
  have h10 : p false 3 5 := Classical.byContradiction (fun t => c20173 h t _x3 _x4 _x15 _x34 _x39 _x37)
  have h11 : ¬ p false 5 6 := fun t => c18976 h t h7 h10 h3 h9
  have h12 : ¬ p false 2 3 := fun t => c290 h h7 h5 h0 h10 t _x15
  have h13 : ¬ p false 0 5 := fun t => c18911 h h7 _x15 h9 t h10
  have h14 : p true 5 6 := Classical.byContradiction (fun t => c21 h h11 t)
  have h15 : p true 2 3 := Classical.byContradiction (fun t => c12 h h12 t)
  have h16 : p true 0 5 := Classical.byContradiction (fun t => c5 h h13 t)
  exact c709 h h16 h1 _x34 h15 _x39 h14
theorem c20175 (_x4 : ¬ p false 0 4) (_x15 : p false 2 6) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : ¬ p true 0 2 := fun t => c20164 h t _x34 _x39 _x37
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h2)
  have h4 : ¬ p true 0 6 := fun t => c20103 h t _x34 _x39 _x37
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h4)
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h7 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h8 : p false 0 3 := Classical.byContradiction (fun t => c20174 h t _x4 _x15 _x34 _x39 _x37)
  have h9 : ¬ p false 3 5 := fun t => c19016 h h1 h5 t h8 _x15
  have h10 : p true 3 5 := Classical.byContradiction (fun t => c17 h h9 t)
  have h11 : ¬ p true 1 3 := fun t => c11418 h h9 h4 t
  have h12 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h11)
  have h13 : ¬ p false 2 5 := fun t => c350 h h5 h8 h12 h1 t _x15
  have h14 : ¬ p false 5 6 := fun t => c344 h h8 h3 _x15 t h1 h12
  have h15 : p true 2 5 := Classical.byContradiction (fun t => c14 h h13 t)
  have h16 : p true 5 6 := Classical.byContradiction (fun t => c21 h h14 t)
  have h17 : ¬ p true 1 6 := fun t => c831 h t h6 _x34 h15 h10 _x39
  have h18 : ¬ p true 1 2 := fun t => c775 h h6 t h15 h16 _x39 _x37
  have h19 : ¬ p true 0 3 := fun t => c705 h h7 t _x39 h16 h15 _x34
  have h20 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h17)
  have h21 : p true 0 5 := Classical.byContradiction (fun t => c899 h h2 h19 t h4 h18 h11 h0 h17)
  have h22 : ¬ p true 2 3 := fun t => c709 h h21 h7 _x34 t _x39 h16
  have h23 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h22)
  have h24 : ¬ p false 0 5 := fun t => c372 h h5 t h1 h12 h23 _x15
  have h25 : ¬ p false 1 4 := fun t => c13079 h h8 h3 h12 h20 h23 _x15 h5 h1 t
  have h26 : p false 3 4 := Classical.byContradiction (fun t => c18045 h h24 h5 h25 t h8 h13 h3 h12 _x15)
  have h27 : p false 2 4 := Classical.byContradiction (fun t => c18900 h h9 h8 h13 h24 _x4 t h25 h3 h20 h14)
  exact c214 h h5 h3 h27 h26 h12 h20
theorem c20176 (_x21 : ¬ p false 5 6) (_x38 : p true 3 5) (_x15 : p false 2 6) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 0 6 := fun t => c20103 h t _x34 _x39 _x37
  have h2 : ¬ p true 0 1 := fun t => c20125 h t _x34 _x39 _x37
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h2)
  have h4 : ¬ p true 0 2 := fun t => c20164 h t _x34 _x39 _x37
  have h5 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h4)
  have h6 : p false 0 4 := Classical.byContradiction (fun t => c20175 h t _x15 _x34 _x39 _x37)
  have h7 : ¬ p false 0 3 := fun t => c4881 h h6 t h3 h5
  have h8 : ¬ p true 1 3 := fun t => c11931 h h7 h1 t
  have h9 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h8)
  have h10 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h1)
  have h11 : ¬ p false 4 5 := fun t => c18951 h h0 _x15 t h10 h6
  have h12 : p true 4 5 := Classical.byContradiction (fun t => c19 h h11 t)
  have h13 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h14 : ¬ p true 4 6 := fun t => c2332 h _x37 _x38 h13 t h12 _x39
  have h15 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h14)
  have h16 : ¬ p false 2 5 := fun t => c408 h h6 h3 h0 t _x15 h15
  have h17 : ¬ p false 3 6 := fun t => c19004 h h15 t h5 h9 h6
  have h18 : ¬ p false 2 3 := fun t => c17592 h h6 t h15 h9 _x15
  have h19 : ¬ p false 0 5 := fun t => c18909 h h15 h0 _x15 t h6
  exact c16318 h h5 h19 h7 _x21 h17 h18 h15 h10 h0 h9 h16
theorem c20177 (_x17 : ¬ p false 3 5) (_x15 : p false 2 6) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 0 6 := fun t => c20103 h t _x34 _x39 _x37
  have h2 : ¬ p true 0 1 := fun t => c20125 h t _x34 _x39 _x37
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h2)
  have h4 : ¬ p true 0 2 := fun t => c20164 h t _x34 _x39 _x37
  have h5 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h4)
  have h6 : p false 0 4 := Classical.byContradiction (fun t => c20175 h t _x15 _x34 _x39 _x37)
  have h7 : ¬ p false 0 3 := fun t => c4881 h h6 t h3 h5
  have h8 : ¬ p true 1 3 := fun t => c11931 h h7 h1 t
  have h9 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h8)
  have h10 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h1)
  have h11 : ¬ p false 4 5 := fun t => c18951 h h0 _x15 t h10 h6
  have h12 : p true 4 5 := Classical.byContradiction (fun t => c19 h h11 t)
  have h13 : p true 0 3 := Classical.byContradiction (fun t => c3 h h7 t)
  have h14 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h15 : p false 5 6 := Classical.byContradiction (fun t => c20176 h t h14 _x15 _x34 _x39 _x37)
  have h16 : ¬ p false 2 4 := fun t => c18970 h h0 h15 h6 t h10
  have h17 : ¬ p false 2 3 := fun t => c322 h h10 h5 t h9 h0 h15
  have h18 : ¬ p false 4 6 := fun t => c18971 h h0 t h6 h15 h5
  have h19 : ¬ p false 1 4 := fun t => c464 h h6 h5 _x15 h15 h0 t
  have h20 : p true 4 6 := Classical.byContradiction (fun t => c20 h h18 t)
  have h21 : p false 3 6 := Classical.byContradiction (fun t => c1617 h h7 h17 _x17 t h19 h16 h11 h18)
  have h22 : ¬ p false 0 5 := fun t => c18418 h h21 h6 h9 _x39 t h5 h14 _x37 h12
  have h23 : ¬ p false 2 5 := fun t => c330 h h10 h5 t h0 h9 h21
  have h24 : p true 0 5 := Classical.byContradiction (fun t => c5 h h22 t)
  have h25 : p true 2 5 := Classical.byContradiction (fun t => c14 h h23 t)
  exact c703 h h24 h13 _x39 h20 _x34 h25
theorem c20178 (_x15 : p false 2 6) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 0 2 := fun t => c20164 h t _x34 _x39 _x37
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h1)
  have h3 : ¬ p true 0 1 := fun t => c20125 h t _x34 _x39 _x37
  have h4 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h3)
  have h5 : ¬ p true 0 6 := fun t => c20103 h t _x34 _x39 _x37
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h5)
  have h7 : p false 0 4 := Classical.byContradiction (fun t => c20175 h t _x15 _x34 _x39 _x37)
  have h8 : ¬ p false 0 3 := fun t => c4881 h h7 t h4 h2
  have h9 : ¬ p false 4 5 := fun t => c18951 h h0 _x15 t h6 h7
  have h10 : ¬ p true 1 3 := fun t => c11931 h h8 h5 t
  have h11 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h10)
  have h12 : ¬ p false 3 4 := fun t => c18964 h t _x15 h7 h6 h11
  have h13 : p false 3 5 := Classical.byContradiction (fun t => c20177 h t _x15 _x34 _x39 _x37)
  have h14 : ¬ p false 3 6 := fun t => c19013 h h0 h6 t h13 h2
  have h15 : ¬ p false 5 6 := fun t => c18976 h t h6 h13 h2 h11
  have h16 : ¬ p false 2 3 := fun t => c290 h h6 h4 h0 h13 t _x15
  have h17 : ¬ p false 2 5 := fun t => c278 h h6 h4 h11 h13 t _x15
  have h18 : ¬ p false 0 5 := fun t => c18911 h h6 _x15 h11 t h13
  exact c1668 h h8 h16 h12 h14 h18 h17 h9 h15
theorem c20179 (_x17 : p false 3 5) (_x4 : p false 0 4) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 1 5 := fun t => c19482 h t
  have h2 : ¬ p true 0 6 := fun t => c20103 h t _x34 _x39 _x37
  have h3 : ¬ p true 0 1 := fun t => c20125 h t _x34 _x39 _x37
  have h4 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h3)
  have h5 : ¬ p true 0 2 := fun t => c20164 h t _x34 _x39 _x37
  have h6 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h5)
  have h7 : ¬ p false 0 3 := fun t => c4881 h _x4 t h4 h6
  have h8 : ¬ p true 1 3 := fun t => c11931 h h7 h2 t
  have h9 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h8)
  have h10 : p true 0 3 := Classical.byContradiction (fun t => c3 h h7 t)
  have h11 : ¬ p false 2 6 := fun t => c20178 h t _x34 _x39 _x37
  have h12 : p true 2 6 := Classical.byContradiction (fun t => c15 h h11 t)
  have h13 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h2)
  have h14 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h15 : ¬ p false 3 6 := fun t => c19013 h h0 h13 t _x17 h6
  have h16 : ¬ p false 5 6 := fun t => c18976 h t h13 _x17 h6 h9
  have h17 : ¬ p false 4 5 := fun t => c18992 h _x4 _x17 h9 t h6
  have h18 : ¬ p false 3 4 := fun t => c18994 h h0 t h6 _x17 _x4
  have h19 : p true 5 6 := Classical.byContradiction (fun t => c21 h h16 t)
  have h20 : p true 4 5 := Classical.byContradiction (fun t => c19 h h17 t)
  have h21 : ¬ p true 0 5 := fun t => c685 h t h10 _x37 _x34 h12 h19
  have h22 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h21)
  have h23 : ¬ p false 2 4 := fun t => c18938 h t h22 h9 _x4 _x17
  have h24 : ¬ p false 2 3 := fun t => c19217 h h15 h13 h4 h23 t _x17 h11 h22 h18 _x4
  have h25 : p true 2 3 := Classical.byContradiction (fun t => c12 h h24 t)
  have h26 : ¬ p true 1 2 := fun t => c753 h h14 t h25 _x39 h19 h20
  have h27 : ¬ p true 0 4 := fun t => c681 h t h10 h25 h12 h19 h20
  have h28 : p true 1 6 := Classical.byContradiction (fun t => c894 h h5 h27 h21 h2 h26 h8 h1 t)
  have h29 : ¬ p true 2 5 := fun t => c843 h h28 h14 h20 t h25 _x39
  have h30 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h29)
  have h31 : ¬ p false 1 4 := fun t => c102 h _x4 h6 h30 _x17 h9 t
  have h32 : ¬ p false 1 6 := fun t => c334 h h13 h6 h30 _x17 h9 t
  exact c1812 h h31 h23 h18 h17 h32 h11 h15 h16
theorem c20180 (_x42 : p true 5 6) (_x38 : p true 3 5) (_x29 : ¬ p true 1 3) (_x24 : p true 0 3) (_x4 : p false 0 4) (_x15 : ¬ p false 2 6) (_x23 : ¬ p true 0 2) (_x27 : ¬ p true 0 6) (_x34 : p true 2 4) (_x30 : p true 1 4) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h4 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h6 : ¬ p true 0 5 := fun t => c685 h t _x24 _x37 _x34 h3 _x42
  have h7 : ¬ p true 0 4 := fun t => c697 h t _x24 _x38 _x42 h3 _x34
  have h8 : ¬ p true 1 2 := fun t => c787 h _x30 t h3 _x42 _x38 _x37
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h6)
  have h10 : p true 1 6 := Classical.byContradiction (fun t => c894 h _x23 h7 h6 _x27 h8 _x29 h0 t)
  have h11 : ¬ p true 2 3 := fun t => c827 h h10 _x30 _x34 t _x38 _x42
  have h12 : ¬ p true 2 5 := fun t => c839 h h10 _x30 _x37 _x38 t h3
  have h13 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h11)
  have h14 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h12)
  have h15 : ¬ p false 3 6 := fun t => c18918 h h1 h5 h9 t h13
  have h16 : ¬ p false 3 4 := fun t => c18927 h h1 t h13 h9 _x4
  have h17 : ¬ p false 2 4 := fun t => c136 h h9 _x4 t h13 h2 h1
  have h18 : ¬ p false 1 4 := fun t => c132 h h9 _x4 t h2 h13 h14
  have h19 : ¬ p false 1 6 := fun t => c376 h h5 h9 h14 h13 h2 t
  exact c2077 h h4 _x15 h19 h18 h17 h13 h15 h5 h1 h16 h2 _x4
theorem c20181 (_x32 : p true 1 6) (_x33 : p true 2 3) (_x42 : ¬ p true 5 6) (_x38 : p true 3 5) (_x24 : p true 0 3) (_x36 : p true 2 6) (_x23 : ¬ p true 0 2) (_x22 : ¬ p true 0 1) (_x27 : ¬ p true 0 6) (_x30 : p true 1 4) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : ¬ p true 0 4 := fun t => c241 h t _x24 _x33 _x36 _x32 _x30
  have h2 : ¬ p true 4 5 := fun t => c845 h _x32 _x30 t _x38 _x33 _x36
  have h3 : ¬ p true 2 5 := fun t => c839 h _x32 _x30 _x37 _x38 t _x36
  exact c1099 h _x22 _x23 h1 _x27 h0 h3 h2 _x42
theorem c20182 (_x4 : p false 0 4) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 1 5 := fun t => c19482 h t
  have h2 : ¬ p false 2 6 := fun t => c20178 h t _x34 _x39 _x37
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c15 h h2 t)
  have h4 : ¬ p true 0 2 := fun t => c20164 h t _x34 _x39 _x37
  have h5 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h4)
  have h6 : ¬ p true 0 1 := fun t => c20125 h t _x34 _x39 _x37
  have h7 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h6)
  have h8 : ¬ p true 0 6 := fun t => c20103 h t _x34 _x39 _x37
  have h9 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h8)
  have h10 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h11 : ¬ p false 0 3 := fun t => c4881 h _x4 t h7 h5
  have h12 : p true 0 3 := Classical.byContradiction (fun t => c3 h h11 t)
  have h13 : ¬ p true 1 3 := fun t => c11931 h h11 h8 t
  have h14 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h13)
  have h15 : ¬ p false 3 5 := fun t => c20179 h t _x4 _x34 _x39 _x37
  have h16 : p true 3 5 := Classical.byContradiction (fun t => c17 h h15 t)
  have h17 : ¬ p true 5 6 := fun t => c20180 h t h16 h13 h12 _x4 h2 h4 h8 _x34 h10 _x37
  have h18 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h17)
  have h19 : ¬ p false 2 3 := fun t => c322 h h9 h5 t h14 h0 h18
  have h20 : ¬ p false 4 6 := fun t => c18971 h h0 t _x4 h18 h5
  have h21 : p true 2 3 := Classical.byContradiction (fun t => c12 h h19 t)
  have h22 : ¬ p true 1 6 := fun t => c20181 h t h21 h17 h16 h12 h3 h4 h6 h8 h10 _x37
  have h23 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h22)
  have h24 : ¬ p false 4 5 := fun t => c18972 h _x4 h18 h23 h5 t
  have h25 : p true 4 5 := Classical.byContradiction (fun t => c19 h h24 t)
  have h26 : ¬ p true 0 5 := fun t => c699 h t h12 _x39 h3 _x34 h25
  have h27 : ¬ p true 1 2 := fun t => c781 h h10 t h3 _x39 h16 h25
  have h28 : p true 0 4 := Classical.byContradiction (fun t => c894 h h4 t h26 h8 h27 h13 h1 h22)
  have h29 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h26)
  have h30 : p false 2 5 := Classical.byContradiction (fun t => c12544 h h16 t h2 h28 h5 h7 h20)
  exact c18422 h _x4 h18 h23 h30 h11 h8 h29 h15 h24
theorem c20183 (_x3 : ¬ p false 0 3) (_x11 : p false 1 6) (_x21 : p false 5 6) (_x12 : ¬ p false 2 3) (_x5 : p false 0 5) (_x8 : p false 1 3) (_x17 : ¬ p false 3 5) (_x4 : ¬ p false 0 4) (_x2 : p false 0 2) (_x1 : p false 0 1) (_x6 : p false 0 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 3 6 := fun t => c18917 h _x5 t _x2 _x8 _x21
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c19993 h _x5 _x17 h1 _x21 _x11 _x3 _x2 _x1 _x8 _x4 t)
  have h3 : ¬ p false 2 4 := fun t => c18930 h _x6 t _x11 h2 _x5
  have h4 : ¬ p false 4 6 := fun t => c18893 h h0 t h2 _x6 _x2
  have h5 : ¬ p false 1 4 := fun t => c18946 h t _x6 _x21 h2 _x2
  exact c1620 h _x3 _x12 _x17 h1 _x4 h5 h3 h4
theorem c20184 (_x24 : p true 0 3) (_x12 : ¬ p false 2 3) (_x17 : ¬ p false 3 5) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h2 : ¬ p false 0 4 := fun t => c20182 h t _x34 _x39 _x37
  have h3 : p true 0 4 := Classical.byContradiction (fun t => c4 h h2 t)
  have h4 : ¬ p false 2 6 := fun t => c20178 h t _x34 _x39 _x37
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c15 h h4 t)
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h7 : ¬ p true 0 5 := fun t => c713 h t h3 _x34 h5 _x39 h6
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h7)
  have h9 : ¬ p true 0 6 := fun t => c20103 h t _x34 _x39 _x37
  have h10 : ¬ p true 1 3 := fun t => c11418 h _x17 h9 t
  have h11 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h10)
  have h12 : ¬ p true 0 2 := fun t => c20164 h t _x34 _x39 _x37
  have h13 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h12)
  have h14 : ¬ p true 0 1 := fun t => c20125 h t _x34 _x39 _x37
  have h15 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h14)
  have h16 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h9)
  have h17 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h18 : ¬ p true 1 2 := fun t => c249 h h3 _x24 _x39 h5 t h17
  have h19 : ¬ p true 5 6 := fun t => c697 h h3 _x24 h6 t h5 _x34
  have h20 : ¬ p true 1 6 := fun t => c241 h h3 _x24 h1 h5 t h17
  have h21 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h19)
  have h22 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h20)
  have h23 : p false 0 3 := Classical.byContradiction (fun t => c20183 h t h22 h21 _x12 h8 h11 _x17 h2 h13 h15 h16)
  have h24 : ¬ p false 2 5 := fun t => c336 h h23 h13 t h21 h22 h11
  have h25 : p true 2 5 := Classical.byContradiction (fun t => c14 h h24 t)
  have h26 : p false 4 6 := Classical.byContradiction (fun t => c12544 h h6 h24 h4 h3 h13 h15 t)
  have h27 : ¬ p true 4 5 := fun t => c16971 h t _x39 h20 h10 h18 h6 _x37 h25 h5 h3
  have h28 : ¬ p false 4 5 := fun t => c554 h h16 h23 h11 h0 t h26
  exact c19 h h28 h27
theorem c20185 (_x14 : ¬ p false 2 5) (_x24 : ¬ p true 0 3) (_x17 : ¬ p false 3 5) (_x25 : p true 0 4) (_x15 : ¬ p false 2 6) (_x23 : ¬ p true 0 2) (_x1 : p false 0 1) (_x27 : ¬ p true 0 6) (_x34 : p true 2 4) (_x30 : p true 1 4) (_x39 : p true 3 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 1 5 := fun t => c19482 h t
  have h2 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h3 : ¬ p true 1 3 := fun t => c11418 h _x17 _x27 t
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h3)
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h7 : ¬ p true 0 5 := fun t => c713 h t _x25 _x34 h5 _x39 h6
  have h8 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h9 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h10 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h11 : p false 4 6 := Classical.byContradiction (fun t => c12544 h h6 _x14 _x15 _x25 h8 _x1 t)
  have h12 : ¬ p true 1 6 := fun t => c831 h t _x30 _x34 h10 h6 _x39
  have h13 : ¬ p false 4 5 := fun t => c554 h h9 h2 h4 h0 t h11
  have h14 : p true 1 2 := Classical.byContradiction (fun t => c899 h _x23 _x24 h7 _x27 t h3 h1 h12)
  have h15 : p true 4 5 := Classical.byContradiction (fun t => c19 h h13 t)
  exact c781 h _x30 h14 h5 _x39 h6 h15
theorem c20186 (_x12 : ¬ p false 2 3) (_x17 : ¬ p false 3 5) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : ¬ p true 0 6 := fun t => c20103 h t _x34 _x39 _x37
  have h2 : ¬ p true 1 3 := fun t => c11418 h _x17 h1 t
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h2)
  have h4 : ¬ p false 0 4 := fun t => c20182 h t _x34 _x39 _x37
  have h5 : p true 0 4 := Classical.byContradiction (fun t => c4 h h4 t)
  have h6 : ¬ p false 2 6 := fun t => c20178 h t _x34 _x39 _x37
  have h7 : p true 2 6 := Classical.byContradiction (fun t => c15 h h6 t)
  have h8 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h9 : ¬ p true 0 5 := fun t => c713 h t h5 _x34 h7 _x39 h8
  have h10 : ¬ p true 0 2 := fun t => c20164 h t _x34 _x39 _x37
  have h11 : ¬ p true 0 1 := fun t => c20125 h t _x34 _x39 _x37
  have h12 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h11)
  have h13 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h1)
  have h14 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h15 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h16 : ¬ p true 0 3 := fun t => c20184 h t _x12 _x17 _x34 _x39 _x37
  have h17 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h16)
  have h18 : p false 2 5 := Classical.byContradiction (fun t => c20185 h t h16 _x17 h5 h6 h10 h12 h1 _x34 h14 _x39)
  have h19 : ¬ p false 5 6 := fun t => c18974 h t h13 h18 h3 h17
  have h20 : p true 5 6 := Classical.byContradiction (fun t => c21 h h19 t)
  have h21 : ¬ p true 1 2 := fun t => c787 h h14 t h7 h20 h8 _x37
  have h22 : ¬ p true 1 6 := fun t => c827 h t h14 _x34 h15 h8 h20
  exact c899 h h10 h16 h9 h1 h21 h2 h0 h22
theorem c20187 (_x17 : ¬ p false 3 5) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 0 4 := fun t => c20182 h t _x34 _x39 _x37
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c4 h h1 t)
  have h3 : ¬ p false 2 6 := fun t => c20178 h t _x34 _x39 _x37
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c15 h h3 t)
  have h5 : ¬ p true 0 2 := fun t => c20164 h t _x34 _x39 _x37
  have h6 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h5)
  have h7 : ¬ p true 0 1 := fun t => c20125 h t _x34 _x39 _x37
  have h8 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h7)
  have h9 : ¬ p true 0 6 := fun t => c20103 h t _x34 _x39 _x37
  have h10 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h9)
  have h11 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h12 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h13 : ¬ p true 1 3 := fun t => c11418 h _x17 h9 t
  have h14 : ¬ p true 0 5 := fun t => c713 h t h2 _x34 h4 _x39 h12
  have h15 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h13)
  have h16 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h14)
  have h17 : p false 2 3 := Classical.byContradiction (fun t => c20186 h t _x17 _x34 _x39 _x37)
  have h18 : ¬ p false 5 6 := fun t => c322 h h10 h6 h17 h15 h0 t
  have h19 : p true 5 6 := Classical.byContradiction (fun t => c21 h h18 t)
  have h20 : ¬ p true 0 3 := fun t => c697 h h2 t h12 h19 h4 _x34
  have h21 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h20)
  have h22 : p false 2 5 := Classical.byContradiction (fun t => c20185 h t h20 _x17 h2 h3 h5 h8 h9 _x34 h11 _x39)
  exact c18896 h h0 h16 h21 h6 h15 h22 h17 h8
theorem c20188 (_x9 : ¬ p false 1 4) (_x8 : p false 1 3) (_x21 : ¬ p false 5 6) (_x11 : ¬ p false 1 6) (_x12 : p false 2 3) (_x18 : ¬ p false 3 6) (_x17 : p false 3 5) (_x4 : ¬ p false 0 4) (_x15 : ¬ p false 2 6) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c12560 h _x21 _x11 _x17 _x18 _x15 t _x9 _x4 _x2 _x1 _x8)
  have h2 : ¬ p false 4 5 := fun t => c68 h _x2 _x1 h0 t h1 _x12
  have h3 : ¬ p false 2 4 := fun t => c64 h _x2 _x1 h0 _x17 h1 t
  exact c1827 h _x4 _x9 h3 h2 _x11 _x15 _x18 _x21
theorem c20189 (_x8 : p false 1 3) (_x12 : p false 2 3) (_x17 : p false 3 5) (_x4 : ¬ p false 0 4) (_x15 : ¬ p false 2 6) (_x2 : p false 0 2) (_x1 : p false 0 1) (_x6 : p false 0 6) (_x30 : p true 1 4) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 5 6 := fun t => c18975 h _x6 t _x12 _x17 _x1
  have h2 : p true 5 6 := Classical.byContradiction (fun t => c21 h h1 t)
  have h3 : ¬ p false 1 6 := fun t => c326 h _x6 _x2 _x12 _x17 h0 t
  have h4 : p true 1 6 := Classical.byContradiction (fun t => c11 h h3 t)
  have h5 : ¬ p false 3 6 := fun t => c19013 h h0 _x6 t _x17 _x2
  have h6 : p false 1 4 := Classical.byContradiction (fun t => c20188 h t _x8 h1 h3 _x12 h5 _x17 _x4 _x15 _x2 _x1)
  have h7 : ¬ p false 0 3 := fun t => c19600 h _x17 _x2 _x6 _x8 t _x1 h6
  have h8 : ¬ p false 4 5 := fun t => c56 h _x2 _x1 h6 t _x17 _x12
  have h9 : p true 0 3 := Classical.byContradiction (fun t => c3 h h7 t)
  have h10 : ¬ p false 0 5 := fun t => c20006 h h5 h3 h1 _x12 t _x15 _x2 _x17 _x1 _x4 h8
  have h11 : ¬ p true 0 5 := fun t => c565 h t h9 _x37 _x30 h4 h2
  exact c5 h h10 h11
theorem c20190 (_x12 : p false 2 3) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 0 6 := fun t => c20103 h t _x34 _x39 _x37
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h1)
  have h3 : ¬ p true 0 2 := fun t => c20164 h t _x34 _x39 _x37
  have h4 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h3)
  have h5 : p false 3 5 := Classical.byContradiction (fun t => c20187 h t _x34 _x39 _x37)
  have h6 : ¬ p false 3 6 := fun t => c19013 h h0 h2 t h5 h4
  have h7 : ¬ p false 0 4 := fun t => c20182 h t _x34 _x39 _x37
  have h8 : ¬ p false 2 6 := fun t => c20178 h t _x34 _x39 _x37
  have h9 : p true 2 6 := Classical.byContradiction (fun t => c15 h h8 t)
  have h10 : ¬ p true 0 1 := fun t => c20125 h t _x34 _x39 _x37
  have h11 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h10)
  have h12 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h13 : ¬ p false 1 6 := fun t => c326 h h2 h4 _x12 h5 h0 t
  have h14 : ¬ p false 5 6 := fun t => c18975 h h2 t _x12 h5 h11
  have h15 : p true 5 6 := Classical.byContradiction (fun t => c21 h h14 t)
  have h16 : ¬ p false 1 3 := fun t => c20189 h t _x12 h5 h7 h8 h4 h11 h2 h12 _x37
  have h17 : p true 1 3 := Classical.byContradiction (fun t => c8 h h16 t)
  have h18 : ¬ p true 0 5 := fun t => c10284 h t h17
  have h19 : p false 0 3 := Classical.byContradiction (fun t => c11931 h t h1 h17)
  have h20 : ¬ p false 2 4 := fun t => c11192 h t h1 h17
  have h21 : ¬ p true 2 5 := fun t => c825 h h12 h17 _x39 h15 t _x34
  have h22 : ¬ p false 1 4 := fun t => c19634 h h1 h7 h17 h19 h11 _x34 h9 t _x37
  have h23 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h18)
  have h24 : p false 4 5 := Classical.byContradiction (fun t => c20005 h h20 h6 h13 h14 h23 h8 h4 h5 h7 t)
  have h25 : p false 3 4 := Classical.byContradiction (fun t => c1832 h h7 h22 h20 t h13 h8 h6 h14)
  have h26 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h21)
  exact c18898 h h11 h25 h19 h26 h24
theorem c20191 (_x29 : p true 1 3) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p false 2 3 := fun t => c20190 h t _x34 _x39 _x37
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c12 h h0 t)
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c20187 h t _x34 _x39 _x37)
  have h3 : ¬ p false 0 4 := fun t => c20182 h t _x34 _x39 _x37
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c4 h h3 t)
  have h5 : ¬ p false 2 6 := fun t => c20178 h t _x34 _x39 _x37
  have h6 : p true 2 6 := Classical.byContradiction (fun t => c15 h h5 t)
  have h7 : ¬ p true 0 6 := fun t => c20103 h t _x34 _x39 _x37
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h7)
  have h9 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h10 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t h7 _x29)
  have h11 : p false 0 3 := Classical.byContradiction (fun t => c11931 h t h7 _x29)
  have h12 : ¬ p true 2 5 := fun t => c20129 h _x29 t h2 h7 h9 _x39
  have h13 : ¬ p true 1 6 := fun t => c13337 h h6 h10 h4 _x29 _x37 t _x34 h1
  have h14 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h12)
  have h15 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h13)
  exact c19017 h h8 h11 h15 h14 h2
theorem c20192 (_x35 : p true 2 5) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : ¬ p false 2 3 := fun t => c20190 h t _x34 _x39 _x37
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c12 h h1 t)
  have h3 : ¬ p false 0 4 := fun t => c20182 h t _x34 _x39 _x37
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c4 h h3 t)
  have h5 : ¬ p true 0 2 := fun t => c20164 h t _x34 _x39 _x37
  have h6 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h5)
  have h7 : ¬ p true 0 6 := fun t => c20103 h t _x34 _x39 _x37
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h7)
  have h9 : p false 3 5 := Classical.byContradiction (fun t => c20187 h t _x34 _x39 _x37)
  have h10 : ¬ p true 1 3 := fun t => c20191 h t _x34 _x39 _x37
  have h11 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h10)
  have h12 : ¬ p false 5 6 := fun t => c18976 h t h8 h9 h6 h11
  have h13 : p true 5 6 := Classical.byContradiction (fun t => c21 h h12 t)
  have h14 : ¬ p true 0 5 := fun t => c709 h t h4 _x34 h2 _x39 h13
  have h15 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h16 : ¬ p true 0 3 := fun t => c705 h h4 t _x39 h13 _x35 _x34
  have h17 : ¬ p true 1 2 := fun t => c775 h h15 t _x35 h13 _x39 _x37
  have h18 : ¬ p true 1 6 := fun t => c835 h t h15 _x37 h2 _x35 h13
  exact c899 h h5 h16 h14 h7 h17 h10 h0 h18
theorem c20193 (_x3 : p false 0 3) (_x14 : p false 2 5) (_x8 : p false 1 3) (_x17 : p false 3 5) (_x4 : ¬ p false 0 4) (_x15 : ¬ p false 2 6) (_x2 : p false 0 2) (_x1 : p false 0 1) (_x6 : p false 0 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 5 6 := fun t => c18976 h t _x6 _x17 _x2 _x8
  have h2 : ¬ p false 3 6 := fun t => c19013 h h0 _x6 t _x17 _x2
  have h3 : ¬ p false 1 4 := fun t => c19600 h _x17 _x2 _x6 _x8 _x3 _x1 t
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c19999 h h1 _x3 _x2 _x17 _x1 _x8 _x4 t _x14)
  have h5 : ¬ p false 1 6 := fun t => c19017 h _x6 _x3 t _x14 _x17
  have h6 : ¬ p false 3 4 := fun t => c18898 h _x1 t _x3 _x14 h4
  exact c12560 h h1 h5 _x17 h2 _x15 h6 h3 _x4 _x2 _x1 _x8
theorem c20194 (_x34 : p true 2 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h1 : ¬ p true 0 6 := fun t => c20103 h t _x34 _x39 _x37
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h1)
  have h3 : ¬ p true 0 1 := fun t => c20125 h t _x34 _x39 _x37
  have h4 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h3)
  have h5 : ¬ p true 0 2 := fun t => c20164 h t _x34 _x39 _x37
  have h6 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h5)
  have h7 : ¬ p false 2 6 := fun t => c20178 h t _x34 _x39 _x37
  have h8 : p true 2 6 := Classical.byContradiction (fun t => c15 h h7 t)
  have h9 : ¬ p false 0 4 := fun t => c20182 h t _x34 _x39 _x37
  have h10 : p true 0 4 := Classical.byContradiction (fun t => c4 h h9 t)
  have h11 : p false 3 5 := Classical.byContradiction (fun t => c20187 h t _x34 _x39 _x37)
  have h12 : ¬ p false 2 3 := fun t => c20190 h t _x34 _x39 _x37
  have h13 : p true 2 3 := Classical.byContradiction (fun t => c12 h h12 t)
  have h14 : ¬ p true 1 3 := fun t => c20191 h t _x34 _x39 _x37
  have h15 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h14)
  have h16 : ¬ p true 2 5 := fun t => c20192 h t _x34 _x39 _x37
  have h17 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h16)
  have h18 : ¬ p false 0 3 := fun t => c20193 h t h17 h15 h11 h9 h7 h6 h4 h2
  have h19 : ¬ p false 1 6 := fun t => c334 h h2 h6 h17 h11 h15 t
  have h20 : p true 0 3 := Classical.byContradiction (fun t => c3 h h18 t)
  have h21 : p true 1 6 := Classical.byContradiction (fun t => c11 h h19 t)
  exact c241 h h10 h20 h13 h8 h21 h0
theorem c20195 (_x3 : ¬ p false 0 3) (_x17 : p false 3 5) (_x23 : ¬ p true 0 2) (_x14 : p false 2 5) (_x6 : p false 0 6) (_x8 : p false 1 3) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 1 5 := fun t => c19482 h t
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h3 : ¬ p false 1 6 := fun t => c334 h _x6 h2 _x14 _x17 _x8 t
  have h4 : p true 1 6 := Classical.byContradiction (fun t => c11 h h3 t)
  have h5 : ¬ p false 5 6 := fun t => c18976 h t _x6 _x17 h2 _x8
  have h6 : p true 5 6 := Classical.byContradiction (fun t => c21 h h5 t)
  have h7 : ¬ p false 3 6 := fun t => c330 h _x6 h2 _x14 h0 _x8 t
  have h8 : ¬ p true 2 4 := fun t => c20194 h t _x39 _x37
  have h9 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h8)
  have h10 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h11 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h12 : ¬ p true 0 5 := fun t => c565 h t h11 _x37 h10 h4 h6
  have h13 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h12)
  have h14 : ¬ p false 2 6 := fun t => c18911 h _x6 t _x8 h13 _x17
  have h15 : ¬ p false 0 4 := fun t => c18938 h h9 h13 _x8 t _x17
  have h16 : ¬ p false 1 4 := fun t => c90 h h13 h2 h9 t _x8 _x17
  have h17 : ¬ p false 4 6 := fun t => c18928 h h0 t _x6 h9 h13
  have h18 : ¬ p false 3 4 := fun t => c94 h h13 h2 h9 t _x8 h0
  have h19 : p true 2 6 := Classical.byContradiction (fun t => c15 h h14 t)
  have h20 : p true 0 4 := Classical.byContradiction (fun t => c4 h h15 t)
  have h21 : ¬ p false 0 1 := fun t => c12560 h h5 h3 _x17 h7 h14 h18 h16 h15 h2 t _x8
  have h22 : p false 4 5 := Classical.byContradiction (fun t => c1822 h h15 h16 h18 t h3 h14 h7 h5)
  have h23 : ¬ p true 2 3 := fun t => c241 h h20 h11 t h19 h4 h10
  have h24 : ¬ p true 1 2 := fun t => c249 h h20 h11 _x39 h19 t h10
  have h25 : ¬ p true 3 5 := fun t => c577 h h20 h11 t h6 h4 h10
  have h26 : ¬ p true 4 5 := fun t => c17375 h h5 h9 _x3 t h2 h22 _x14 h17 h14 _x8 h21
  exact c1561 h _x23 h24 h23 h8 h12 h1 h25 h26
theorem c20196 (_x17 : p false 3 5) (_x23 : ¬ p true 0 2) (_x14 : p false 2 5) (_x6 : p false 0 6) (_x8 : p false 1 3) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h2 : ¬ p true 2 4 := fun t => c20194 h t _x39 _x37
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h2)
  have h4 : ¬ p false 5 6 := fun t => c18976 h t _x6 _x17 h1 _x8
  have h5 : ¬ p false 1 6 := fun t => c334 h _x6 h1 _x14 _x17 _x8 t
  have h6 : p true 1 6 := Classical.byContradiction (fun t => c11 h h5 t)
  have h7 : p false 0 3 := Classical.byContradiction (fun t => c20195 h t _x17 _x23 _x14 _x6 _x8 _x39 _x37)
  have h8 : ¬ p false 2 6 := fun t => c19016 h h0 _x6 _x17 h7 t
  have h9 : ¬ p false 0 4 := fun t => c18026 h t h7 h1 _x8
  have h10 : ¬ p false 4 5 := fun t => c96 h h7 h1 h3 t h0 _x8
  have h11 : ¬ p false 1 4 := fun t => c92 h h7 h1 h3 t h0 _x17
  have h12 : ¬ p false 0 1 := fun t => c20193 h h7 _x14 _x8 _x17 h9 h8 h1 t _x6
  have h13 : p true 4 5 := Classical.byContradiction (fun t => c19 h h10 t)
  have h14 : p false 3 4 := Classical.byContradiction (fun t => c15005 h h5 h8 h0 t h10 h9 _x14 h4 h1 h11 _x8)
  have h15 : p true 0 1 := Classical.byContradiction (fun t => c1 h h12 t)
  have h16 : ¬ p true 0 5 := fun t => c539 h t h15 h6 _x39 _x37 h13
  have h17 : ¬ p false 0 5 := fun t => c18922 h h0 h14 h3 h7 t
  exact c5 h h17 h16
theorem c20197 (_x3 : p false 0 3) (_x23 : ¬ p true 0 2) (_x14 : p false 2 5) (_x6 : p false 0 6) (_x8 : p false 1 3) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 3 5 := fun t => c20196 h t _x23 _x14 _x6 _x8 _x39 _x37
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h h1 t)
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h4 : ¬ p true 2 4 := fun t => c20194 h t _x39 _x37
  have h5 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h4)
  have h6 : ¬ p false 4 5 := fun t => c96 h _x3 h3 h5 t h0 _x8
  have h7 : ¬ p false 4 6 := fun t => c18961 h t _x6 h5 _x3 _x8
  have h8 : ¬ p false 5 6 := fun t => c18974 h t _x6 _x14 _x8 _x3
  have h9 : p true 4 5 := Classical.byContradiction (fun t => c19 h h6 t)
  have h10 : p true 4 6 := Classical.byContradiction (fun t => c20 h h7 t)
  have h11 : p true 5 6 := Classical.byContradiction (fun t => c21 h h8 t)
  exact c2332 h _x37 h2 h11 h10 h9 _x39
theorem c20198 (_x40 : p true 4 5) (_x42 : p true 5 6) (_x24 : p true 0 3) (_x38 : p true 3 5) (_x14 : p false 2 5) (_x6 : p false 0 6) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 2 4 := fun t => c20194 h t _x39 _x37
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h1)
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h4 : ¬ p true 4 6 := fun t => c2332 h _x37 _x38 _x42 t _x40 _x39
  have h5 : ¬ p true 0 1 := fun t => c521 h _x24 t h3 _x40 _x42 _x39
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h4)
  have h7 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h5)
  exact c406 h _x6 h7 h0 _x14 h2 h6
theorem c20199 (_x21 : ¬ p false 5 6) (_x23 : ¬ p true 0 2) (_x14 : p false 2 5) (_x6 : p false 0 6) (_x8 : p false 1 3) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 0 3 := fun t => c20197 h t _x23 _x14 _x6 _x8 _x39 _x37
  have h2 : p true 0 3 := Classical.byContradiction (fun t => c3 h h1 t)
  have h3 : ¬ p false 3 5 := fun t => c20196 h t _x23 _x14 _x6 _x8 _x39 _x37
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h h3 t)
  have h5 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h6 : ¬ p true 2 4 := fun t => c20194 h t _x39 _x37
  have h7 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h6)
  have h8 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h9 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h10 : ¬ p true 4 5 := fun t => c20198 h t h9 h2 h4 _x14 _x6 _x39 _x37
  have h11 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h10)
  have h12 : ¬ p false 1 6 := fun t => c446 h _x6 h5 h7 h11 h0 t
  have h13 : p true 1 6 := Classical.byContradiction (fun t => c11 h h12 t)
  have h14 : ¬ p true 0 5 := fun t => c565 h t h2 _x37 h8 h13 h9
  have h15 : ¬ p true 0 4 := fun t => c577 h t h2 h4 h9 h13 h8
  have h16 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h14)
  have h17 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h15)
  have h18 : ¬ p false 3 4 := fun t => c94 h h16 h5 h7 t _x8 h0
  exact c19772 h _x6 h18 h16 h11 h17 h1 _x21 h3 h7
theorem c20200 (_x19 : p false 4 5) (_x33 : p true 2 3) (_x21 : p false 5 6) (_x24 : p true 0 3) (_x38 : p true 3 5) (_x23 : ¬ p true 0 2) (_x6 : p false 0 6) (_x34 : ¬ p true 2 4) (_x30 : p true 1 4) (_x39 : p true 3 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 1 5 := fun t => c19482 h t
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h3 : ¬ p false 0 4 := fun t => c18970 h h0 _x21 t h2 _x6
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c4 h h3 t)
  have h5 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h6 : ¬ p false 1 6 := fun t => c446 h _x6 h5 h2 _x19 h0 t
  have h7 : ¬ p false 0 1 := fun t => c18949 h _x6 _x21 t _x19 h2
  have h8 : ¬ p false 4 6 := fun t => c18893 h h0 t _x19 _x6 h5
  have h9 : p true 1 6 := Classical.byContradiction (fun t => c11 h h6 t)
  have h10 : p true 0 1 := Classical.byContradiction (fun t => c1 h h7 t)
  have h11 : p true 4 6 := Classical.byContradiction (fun t => c20 h h8 t)
  have h12 : ¬ p true 5 6 := fun t => c577 h h4 _x24 _x38 t h9 _x30
  have h13 : ¬ p true 0 5 := fun t => c593 h t h4 _x30 h9 _x39 _x38
  have h14 : ¬ p true 2 6 := fun t => c241 h h4 _x24 _x33 t h9 _x30
  have h15 : ¬ p true 1 2 := fun t => c237 h h4 _x24 _x33 t h9 h11
  have h16 : ¬ p true 4 5 := fun t => c541 h h4 h10 h9 _x39 _x38 t
  exact c1549 h _x23 h15 _x34 h14 h13 h1 h16 h12
theorem c20201 (_x23 : ¬ p true 0 2) (_x14 : p false 2 5) (_x27 : ¬ p true 0 6) (_x8 : p false 1 3) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h2 : ¬ p true 2 4 := fun t => c20194 h t _x39 _x37
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h2)
  have h4 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h5 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h6 : ¬ p false 3 6 := fun t => c330 h h1 h5 _x14 h0 _x8 t
  have h7 : ¬ p false 3 5 := fun t => c20196 h t _x23 _x14 h1 _x8 _x39 _x37
  have h8 : p true 3 5 := Classical.byContradiction (fun t => c17 h h7 t)
  have h9 : ¬ p false 0 3 := fun t => c20197 h t _x23 _x14 h1 _x8 _x39 _x37
  have h10 : p true 0 3 := Classical.byContradiction (fun t => c3 h h9 t)
  have h11 : p false 5 6 := Classical.byContradiction (fun t => c20199 h t _x23 _x14 h1 _x8 _x39 _x37)
  have h12 : ¬ p false 0 4 := fun t => c18970 h h0 h11 t h3 h1
  have h13 : ¬ p false 2 3 := fun t => c322 h h1 h5 t _x8 h0 h11
  have h14 : ¬ p false 1 4 := fun t => c442 h h1 h5 h3 t h0 h11
  have h15 : p true 0 4 := Classical.byContradiction (fun t => c4 h h12 t)
  have h16 : p true 2 3 := Classical.byContradiction (fun t => c12 h h13 t)
  have h17 : ¬ p false 4 5 := fun t => c20200 h t h16 h11 h10 h8 _x23 h1 h2 h4 _x39
  have h18 : p true 4 5 := Classical.byContradiction (fun t => c19 h h17 t)
  have h19 : p false 4 6 := Classical.byContradiction (fun t => c1619 h h9 h13 h7 h6 h12 h14 h17 t)
  have h20 : ¬ p false 0 1 := fun t => c416 h h5 t h0 h11 h19 h3
  have h21 : ¬ p false 0 5 := fun t => c18928 h h0 h19 h1 h3 t
  have h22 : p true 0 1 := Classical.byContradiction (fun t => c1 h h20 t)
  have h23 : p true 0 5 := Classical.byContradiction (fun t => c5 h h21 t)
  have h24 : ¬ p true 1 6 := fun t => c541 h h15 h22 t _x39 h8 h18
  have h25 : ¬ p true 1 2 := fun t => c23 h h23 h22 t h16 _x37 h18
  have h26 : p true 4 6 := Classical.byContradiction (fun t => c16640 h h4 h25 h2 h16 h23 h24 t _x37 _x23 _x39 _x27 h22)
  exact c523 h h23 h22 h4 h26 _x39 h8
theorem c20202 (_x2 : p false 0 2) (_x17 : ¬ p false 3 5) (_x38 : p true 3 5) (_x19 : ¬ p false 4 5) (_x21 : p false 5 6) (_x3 : ¬ p false 0 3) (_x23 : p true 0 2) (_x14 : p false 2 5) (_x6 : p false 0 6) (_x8 : p false 1 3) (_x13 : p false 2 4) (_x30 : p true 1 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h2 : ¬ p false 0 4 := fun t => c18970 h h0 _x21 t _x13 _x6
  have h3 : ¬ p false 3 6 := fun t => c330 h _x6 _x2 _x14 h0 _x8 t
  have h4 : ¬ p false 2 3 := fun t => c322 h _x6 _x2 t _x8 h0 _x21
  have h5 : ¬ p false 1 4 := fun t => c442 h _x6 _x2 _x13 t h0 _x21
  have h6 : p true 2 3 := Classical.byContradiction (fun t => c12 h h4 t)
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c1619 h _x3 h4 _x17 h3 h2 h5 _x19 t)
  have h8 : ¬ p true 0 1 := fun t => c57 h _x23 t _x30 h1 _x38 h6
  have h9 : ¬ p false 0 1 := fun t => c416 h _x2 t h0 _x21 h7 _x13
  exact c1 h h9 h8
theorem c20203 (_x20 : p false 4 6) (_x2 : ¬ p false 0 2) (_x17 : ¬ p false 3 5) (_x16 : ¬ p false 3 4) (_x21 : p false 5 6) (_x14 : p false 2 5) (_x6 : p false 0 6) (_x8 : p false 1 3) (_x13 : p false 2 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 0 4 := fun t => c18970 h h0 _x21 t _x13 _x6
  have h2 : ¬ p false 0 1 := fun t => c406 h _x6 t h0 _x14 _x13 _x20
  have h3 : ¬ p false 2 3 := fun t => c792 h h0 _x8 t _x13 _x20 _x21
  have h4 : ¬ p false 0 5 := fun t => c18928 h h0 _x20 _x6 _x13 t
  have h5 : ¬ p false 3 6 := fun t => c822 h h0 _x8 t _x20 _x13 _x14
  exact c982 h h2 _x2 h1 h4 h3 _x16 _x17 h5
theorem c20204 (_x22 : p true 0 1) (_x41 : p true 4 6) (_x38 : p true 3 5) (_x40 : p true 4 5) (_x25 : p true 0 4) (_x23 : p true 0 2) (_x14 : p false 2 5) (_x6 : p false 0 6) (_x8 : p false 1 3) (_x30 : p true 1 4) (_x39 : p true 3 6) : False := by
  have h0 : ¬ p true 1 6 := fun t => c541 h _x25 _x22 t _x39 _x38 _x40
  have h1 : ¬ p true 2 3 := fun t => c57 h _x23 _x22 _x30 _x40 _x38 t
  have h2 : ¬ p true 0 5 := fun t => c523 h t _x22 _x30 _x41 _x39 _x38
  have h3 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h0)
  have h4 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h1)
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  exact c376 h _x6 h5 _x14 h4 _x8 h3
theorem c20205 (_x17 : ¬ p false 3 5) (_x38 : p true 3 5) (_x19 : ¬ p false 4 5) (_x21 : p false 5 6) (_x3 : ¬ p false 0 3) (_x23 : p true 0 2) (_x14 : p false 2 5) (_x6 : p false 0 6) (_x8 : p false 1 3) (_x13 : p false 2 4) (_x30 : p true 1 4) (_x39 : p true 3 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 0 4 := fun t => c18970 h h0 _x21 t _x13 _x6
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c4 h h1 t)
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h4 : ¬ p true 2 6 := fun t => c661 h h2 _x23 t _x39 _x38 h3
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h4)
  have h6 : ¬ p false 3 4 := fun t => c804 h h0 _x8 t _x13 h5 _x21
  have h7 : ¬ p false 0 2 := fun t => c20202 h t _x17 _x38 _x19 _x21 _x3 _x23 _x14 _x6 _x8 _x13 _x30
  have h8 : ¬ p false 4 6 := fun t => c20203 h t h7 _x17 h6 _x21 _x14 _x6 _x8 _x13
  have h9 : p true 4 6 := Classical.byContradiction (fun t => c20 h h8 t)
  have h10 : ¬ p true 0 1 := fun t => c20204 h t h9 _x38 h3 h2 _x23 _x14 _x6 _x8 _x30 _x39
  have h11 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h10)
  have h12 : ¬ p false 1 4 := fun t => c394 h _x6 h11 t _x13 _x14 _x21
  have h13 : ¬ p false 2 3 := fun t => c274 h _x6 h11 _x8 t _x14 _x21
  have h14 : p false 3 6 := Classical.byContradiction (fun t => c1619 h _x3 h13 _x17 t h1 h12 _x19 h8)
  have h15 : p true 2 3 := Classical.byContradiction (fun t => c12 h h13 t)
  have h16 : ¬ p false 0 5 := fun t => c282 h t h11 _x8 h14 h5 _x14
  have h17 : ¬ p true 0 5 := fun t => c631 h t _x23 h15 _x39 h9 h3
  exact c5 h h16 h17
theorem c20206 (_x38 : p true 3 5) (_x19 : ¬ p false 4 5) (_x21 : p false 5 6) (_x3 : ¬ p false 0 3) (_x23 : p true 0 2) (_x14 : p false 2 5) (_x6 : p false 0 6) (_x8 : p false 1 3) (_x13 : p false 2 4) (_x30 : p true 1 4) (_x39 : p true 3 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h2 : ¬ p false 0 4 := fun t => c18970 h h0 _x21 t _x13 _x6
  have h3 : p true 0 4 := Classical.byContradiction (fun t => c4 h h2 t)
  have h4 : ¬ p true 2 6 := fun t => c661 h h3 _x23 t _x39 _x38 h1
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h4)
  have h6 : ¬ p false 3 4 := fun t => c804 h h0 _x8 t _x13 h5 _x21
  have h7 : p false 3 5 := Classical.byContradiction (fun t => c20205 h t _x38 _x19 _x21 _x3 _x23 _x14 _x6 _x8 _x13 _x30 _x39)
  have h8 : ¬ p false 0 2 := fun t => c18976 h _x21 _x6 h7 t _x8
  have h9 : ¬ p false 1 4 := fun t => c816 h t _x8 h7 _x21 h5 _x13
  have h10 : ¬ p false 4 6 := fun t => c18980 h t _x21 _x8 _x13 h7
  have h11 : ¬ p false 0 1 := fun t => c278 h _x6 t _x8 h7 _x14 h5
  have h12 : ¬ p false 0 5 := fun t => c18911 h _x6 h5 _x8 t h7
  exact c1033 h h11 h8 _x3 h12 h9 h6 _x19 h10
theorem c20207 (_x1 : ¬ p false 0 1) (_x17 : p false 3 5) (_x19 : ¬ p false 4 5) (_x21 : p false 5 6) (_x3 : ¬ p false 0 3) (_x23 : p true 0 2) (_x6 : p false 0 6) (_x8 : p false 1 3) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 2 4 := fun t => c20194 h t _x39 _x37
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h1)
  have h3 : ¬ p false 4 6 := fun t => c18980 h t _x21 _x8 h2 _x17
  have h4 : ¬ p false 0 2 := fun t => c18976 h _x21 _x6 _x17 t _x8
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h7 : ¬ p true 2 6 := fun t => c173 h _x23 h6 h5 _x37 _x39 t
  have h8 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h7)
  have h9 : ¬ p false 3 4 := fun t => c804 h h0 _x8 t h2 h8 _x21
  have h10 : ¬ p false 1 4 := fun t => c816 h t _x8 _x17 _x21 h8 h2
  have h11 : ¬ p false 0 5 := fun t => c18911 h _x6 h8 _x8 t _x17
  exact c1033 h _x1 h4 _x3 h11 h10 h9 _x19 h3
theorem c20208 (_x19 : ¬ p false 4 5) (_x21 : p false 5 6) (_x3 : ¬ p false 0 3) (_x35 : ¬ p true 2 5) (_x23 : p true 0 2) (_x14 : p false 2 5) (_x6 : p false 0 6) (_x29 : ¬ p true 1 3) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 2 4 := fun t => c20194 h t _x39 _x37
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h1)
  have h3 : ¬ p false 0 4 := fun t => c18970 h h0 _x21 t h2 _x6
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c4 h h3 t)
  have h5 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h8 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h9 : ¬ p true 3 5 := fun t => c20206 h t _x19 _x21 _x3 _x23 _x14 _x6 h6 h2 h7 _x39
  have h10 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h9)
  have h11 : ¬ p false 4 6 := fun t => c18980 h t _x21 h6 h2 h10
  have h12 : p true 4 6 := Classical.byContradiction (fun t => c20 h h11 t)
  have h13 : ¬ p true 1 2 := fun t => c197 h h5 _x23 t h7 h12 _x39
  have h14 : p false 0 1 := Classical.byContradiction (fun t => c20207 h t h10 _x19 _x21 _x3 _x23 _x6 h6 _x39 _x37)
  have h15 : ¬ p false 2 6 := fun t => c278 h _x6 h14 h6 h10 _x14 t
  have h16 : ¬ p false 2 3 := fun t => c274 h _x6 h14 h6 t _x14 _x21
  have h17 : p true 2 6 := Classical.byContradiction (fun t => c15 h h15 t)
  have h18 : p true 2 3 := Classical.byContradiction (fun t => c12 h h16 t)
  have h19 : ¬ p true 0 1 := fun t => c173 h _x23 t h7 _x37 _x39 h17
  have h20 : ¬ p true 1 6 := fun t => c241 h h4 h5 h18 h17 t h7
  have h21 : ¬ p true 0 5 := fun t => c679 h t h5 h18 h17 h12 h8
  exact c18311 h _x23 h21 _x35 h20 h5 _x29 h19 h13 h12 _x37 h17 h8
theorem c20209 (_x38 : ¬ p true 3 5) (_x19 : p false 4 5) (_x21 : p false 5 6) (_x23 : p true 0 2) (_x14 : p false 2 5) (_x6 : p false 0 6) (_x29 : ¬ p true 1 3) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 1 5 := fun t => c19482 h t
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h3 : ¬ p true 2 4 := fun t => c20194 h t _x39 _x37
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h3)
  have h5 : ¬ p false 0 1 := fun t => c18949 h _x6 _x21 t _x19 h4
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h h5 t)
  have h7 : ¬ p true 2 6 := fun t => c173 h _x23 h6 h2 _x37 _x39 t
  have h8 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h7)
  have h9 : ¬ p false 0 4 := fun t => c18970 h h0 _x21 t h4 _x6
  have h10 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h11 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h12 : ¬ p false 4 6 := fun t => c18980 h t _x21 h10 h4 h11
  have h13 : ¬ p false 0 5 := fun t => c18911 h _x6 h8 h10 t h11
  have h14 : ¬ p false 1 6 := fun t => c814 h t h10 h11 _x19 h4 h8
  have h15 : p true 4 6 := Classical.byContradiction (fun t => c20 h h12 t)
  have h16 : p true 0 5 := Classical.byContradiction (fun t => c5 h h13 t)
  have h17 : ¬ p true 1 2 := fun t => c12242 h h13 h9 h11 _x14 h1 h7 h0 h5 h12 t _x29 _x6
  have h18 : p true 1 6 := Classical.byContradiction (fun t => c11 h h14 t)
  have h19 : ¬ p true 2 3 := fun t => c177 h _x23 h6 h2 h15 _x39 t
  have h20 : ¬ p true 5 6 := fun t => c517 h h16 h6 h2 _x37 _x39 t
  have h21 : p true 4 5 := Classical.byContradiction (fun t => c1537 h h17 h19 h3 h7 h1 _x38 t h20)
  exact c539 h h16 h6 h18 _x39 _x37 h21
theorem c20210 (_x41 : p true 4 6) (_x38 : p true 3 5) (_x36 : ¬ p true 2 6) (_x22 : p true 0 1) (_x25 : p true 0 4) (_x24 : p true 0 3) (_x23 : p true 0 2) (_x14 : p false 2 5) (_x6 : p false 0 6) (_x8 : p false 1 3) (_x34 : ¬ p true 2 4) (_x30 : p true 1 4) (_x39 : p true 3 6) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : ¬ p true 1 2 := fun t => c197 h _x24 _x23 t _x30 _x41 _x39
  have h2 : ¬ p true 4 5 := fun t => c20204 h _x22 _x41 _x38 t _x25 _x23 _x14 _x6 _x8 _x30 _x39
  have h3 : ¬ p true 2 3 := fun t => c177 h _x23 _x22 _x30 _x41 _x39 t
  have h4 : ¬ p true 5 6 := fun t => c525 h _x24 _x22 _x30 _x41 t _x38
  have h5 : ¬ p true 0 5 := fun t => c523 h t _x22 _x30 _x41 _x39 _x38
  exact c1539 h h1 h3 _x34 _x36 h5 h0 h2 h4
theorem c20211 (_x21 : p false 5 6) (_x3 : ¬ p false 0 3) (_x35 : ¬ p true 2 5) (_x23 : p true 0 2) (_x14 : p false 2 5) (_x6 : p false 0 6) (_x29 : ¬ p true 1 3) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : ¬ p true 2 4 := fun t => c20194 h t _x39 _x37
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h3)
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h6 : ¬ p false 0 4 := fun t => c18970 h h0 _x21 t h4 _x6
  have h7 : p true 0 4 := Classical.byContradiction (fun t => c4 h h6 t)
  have h8 : p false 4 5 := Classical.byContradiction (fun t => c20208 h t _x21 _x3 _x35 _x23 _x14 _x6 _x29 _x39 _x37)
  have h9 : ¬ p false 0 1 := fun t => c18949 h _x6 _x21 t h8 h4
  have h10 : p true 0 1 := Classical.byContradiction (fun t => c1 h h9 t)
  have h11 : ¬ p true 2 6 := fun t => c173 h _x23 h10 h5 _x37 _x39 t
  have h12 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h11)
  have h13 : ¬ p false 3 4 := fun t => c804 h h0 h2 t h4 h12 _x21
  have h14 : p true 3 5 := Classical.byContradiction (fun t => c20209 h t h8 _x21 _x23 _x14 _x6 _x29 _x39 _x37)
  have h15 : ¬ p true 4 6 := fun t => c20210 h t h14 h11 h10 h7 h1 _x23 _x14 _x6 h2 h3 h5 _x39
  have h16 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h15)
  have h17 : ¬ p false 3 5 := fun t => c19024 h h16 h12 t h8 h2
  have h18 : ¬ p false 0 2 := fun t => c18893 h h0 h16 h8 _x6 t
  exact c20203 h h16 h18 h17 h13 _x21 _x14 _x6 h2 h4
theorem c20212 (_x20 : p false 4 6) (_x42 : p true 5 6) (_x14 : p false 2 5) (_x6 : p false 0 6) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 2 4 := fun t => c20194 h t _x39 _x37
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h1)
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h4 : ¬ p false 0 1 := fun t => c406 h _x6 t h0 _x14 h2 _x20
  have h5 : ¬ p false 0 5 := fun t => c18928 h h0 _x20 _x6 h2 t
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h h4 t)
  have h7 : p true 0 5 := Classical.byContradiction (fun t => c5 h h5 t)
  exact c517 h h7 h6 h3 _x37 _x39 _x42
theorem c20213 (_x38 : p true 3 5) (_x19 : p false 4 5) (_x42 : p true 5 6) (_x24 : p true 0 3) (_x23 : p true 0 2) (_x14 : p false 2 5) (_x6 : p false 0 6) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 4 6 := fun t => c20212 h t _x42 _x14 _x6 _x39 _x37
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c20 h h1 t)
  have h3 : ¬ p true 2 4 := fun t => c20194 h t _x39 _x37
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h3)
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h6 : ¬ p true 0 1 := fun t => c525 h _x24 t h5 h2 _x42 _x38
  have h7 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h6)
  have h8 : ¬ p false 2 6 := fun t => c410 h _x6 h7 h0 _x19 h4 t
  have h9 : p true 2 6 := Classical.byContradiction (fun t => c15 h h8 t)
  have h10 : ¬ p true 0 4 := fun t => c667 h t _x23 h9 _x42 _x38 _x37
  have h11 : ¬ p true 1 6 := fun t => c221 h _x24 _x23 h9 t h5 _x37
  have h12 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h10)
  have h13 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h11)
  exact c478 h _x6 h12 h4 _x14 h0 h13
theorem c20214 (_x1 : p false 0 1) (_x19 : p false 4 5) (_x21 : ¬ p false 5 6) (_x3 : ¬ p false 0 3) (_x23 : p true 0 2) (_x14 : p false 2 5) (_x6 : p false 0 6) (_x8 : p false 1 3) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h2 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h3 : ¬ p true 3 5 := fun t => c20213 h t _x19 h2 h1 _x23 _x14 _x6 _x39 _x37
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h3)
  have h5 : ¬ p false 4 6 := fun t => c20212 h t h2 _x14 _x6 _x39 _x37
  have h6 : ¬ p true 2 4 := fun t => c20194 h t _x39 _x37
  have h7 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h6)
  have h8 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h9 : ¬ p false 2 6 := fun t => c410 h _x6 _x1 h0 _x19 h7 t
  have h10 : ¬ p false 0 2 := fun t => c44 h t _x1 _x8 h4 _x19 h7
  have h11 : ¬ p false 0 4 := fun t => c42 h t _x1 _x8 h4 _x14 h7
  have h12 : ¬ p false 3 6 := fun t => c19015 h _x6 t _x14 h4 _x1
  have h13 : p true 2 6 := Classical.byContradiction (fun t => c15 h h9 t)
  have h14 : p false 0 5 := Classical.byContradiction (fun t => c1112 h h10 _x3 h11 t h9 h12 h5 _x21)
  have h15 : ¬ p true 1 6 := fun t => c221 h h1 _x23 h13 t h8 _x37
  have h16 : ¬ p false 1 6 := fun t => c18930 h _x6 h7 t _x19 h14
  exact c11 h h16 h15
theorem c20215 (_x19 : p false 4 5) (_x21 : ¬ p false 5 6) (_x3 : ¬ p false 0 3) (_x23 : p true 0 2) (_x14 : p false 2 5) (_x6 : p false 0 6) (_x8 : p false 1 3) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h3 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h4 : ¬ p false 4 6 := fun t => c20212 h t h3 _x14 _x6 _x39 _x37
  have h5 : p true 4 6 := Classical.byContradiction (fun t => c20 h h4 t)
  have h6 : ¬ p true 1 2 := fun t => c197 h h1 _x23 t h2 h5 _x39
  have h7 : ¬ p true 2 4 := fun t => c20194 h t _x39 _x37
  have h8 : ¬ p true 3 5 := fun t => c20213 h t _x19 h3 h1 _x23 _x14 _x6 _x39 _x37
  have h9 : ¬ p false 0 1 := fun t => c20214 h t _x19 _x21 _x3 _x23 _x14 _x6 _x8 _x39 _x37
  have h10 : p true 0 1 := Classical.byContradiction (fun t => c1 h h9 t)
  have h11 : ¬ p true 2 6 := fun t => c173 h _x23 h10 h2 _x37 _x39 t
  have h12 : ¬ p true 4 5 := fun t => c521 h h1 h10 h2 t h3 _x39
  have h13 : ¬ p true 0 5 := fun t => c517 h t h10 h2 _x37 _x39 h3
  have h14 : ¬ p true 2 3 := fun t => c177 h _x23 h10 h2 h5 _x39 t
  exact c1541 h h6 h14 h7 h11 h13 h0 h8 h12
theorem c20216 (_x3 : ¬ p false 0 3) (_x35 : ¬ p true 2 5) (_x23 : p true 0 2) (_x14 : p false 2 5) (_x6 : p false 0 6) (_x29 : ¬ p true 1 3) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h2 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h3 : ¬ p false 5 6 := fun t => c20211 h t _x3 _x35 _x23 _x14 _x6 _x29 _x39 _x37
  have h4 : p true 5 6 := Classical.byContradiction (fun t => c21 h h3 t)
  have h5 : ¬ p false 4 5 := fun t => c20215 h t h3 _x3 _x23 _x14 _x6 h0 _x39 _x37
  have h6 : p true 4 5 := Classical.byContradiction (fun t => c19 h h5 t)
  have h7 : ¬ p true 0 1 := fun t => c521 h h2 t h1 h6 h4 _x39
  have h8 : ¬ p true 3 5 := fun t => c20198 h h6 h4 h2 t _x14 _x6 _x39 _x37
  have h9 : ¬ p true 2 6 := fun t => c669 h h2 _x23 t h4 h6 _x37
  have h10 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h7)
  have h11 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h8)
  have h12 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h9)
  exact c278 h _x6 h10 h0 h11 _x14 h12
theorem c20217 (_x3 : p false 0 3) (_x23 : p true 0 2) (_x14 : p false 2 5) (_x6 : p false 0 6) (_x8 : p false 1 3) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 2 4 := fun t => c20194 h t _x39 _x37
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h1)
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h4 : ¬ p false 2 6 := fun t => c350 h _x6 _x3 _x8 h0 _x14 t
  have h5 : ¬ p false 0 4 := fun t => c112 h t _x3 _x8 h0 _x14 h2
  have h6 : ¬ p false 5 6 := fun t => c18974 h t _x6 _x14 _x8 _x3
  have h7 : p true 2 6 := Classical.byContradiction (fun t => c15 h h4 t)
  have h8 : p true 0 4 := Classical.byContradiction (fun t => c4 h h5 t)
  have h9 : p true 5 6 := Classical.byContradiction (fun t => c21 h h6 t)
  have h10 : ¬ p true 0 1 := fun t => c173 h _x23 t h3 _x37 _x39 h7
  have h11 : ¬ p true 3 5 := fun t => c667 h h8 _x23 h7 h9 t _x37
  have h12 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h10)
  have h13 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h11)
  have h14 : ¬ p false 1 4 := fun t => c48 h _x3 h12 t h2 _x14 h13
  have h15 : ¬ p false 3 4 := fun t => c60 h _x3 h12 h0 _x14 h2 t
  have h16 : ¬ p false 3 6 := fun t => c19015 h _x6 t _x14 h13 h12
  have h17 : ¬ p false 4 5 := fun t => c19026 h h12 _x3 t h2 h13
  have h18 : ¬ p false 1 6 := fun t => c19017 h _x6 _x3 t _x14 h13
  exact c1822 h h5 h14 h15 h17 h18 h4 h16 h6
theorem c20218 (_x1 : p false 0 1) (_x35 : p true 2 5) (_x24 : p true 0 3) (_x23 : p true 0 2) (_x14 : p false 2 5) (_x6 : p false 0 6) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 2 4 := fun t => c20194 h t _x39 _x37
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h1)
  have h3 : ¬ p false 4 6 := fun t => c406 h _x6 _x1 h0 _x14 h2 t
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c20 h h3 t)
  have h5 : ¬ p true 4 5 := fun t => c653 h _x24 _x23 _x35 t h4 _x39
  have h6 : ¬ p true 5 6 := fun t => c657 h _x24 _x23 _x35 t h4 _x37
  have h7 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h5)
  have h8 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h6)
  exact c18949 h _x6 h8 _x1 h7 h2
theorem c20219 (_x14 : p false 2 5) (_x27 : ¬ p true 0 6) (_x29 : ¬ p true 1 3) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c20201 h t _x14 _x27 h1 _x39 _x37)
  have h4 : ¬ p false 0 3 := fun t => c20217 h t h3 _x14 h0 h1 _x39 _x37
  have h5 : p true 0 3 := Classical.byContradiction (fun t => c3 h h4 t)
  have h6 : p true 2 5 := Classical.byContradiction (fun t => c20216 h h4 t h3 _x14 h0 _x29 _x39 _x37)
  have h7 : ¬ p false 0 1 := fun t => c20218 h t h6 h5 h3 _x14 h0 _x39 _x37
  have h8 : p true 0 1 := Classical.byContradiction (fun t => c1 h h7 t)
  have h9 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t h7)
  have h10 : ¬ p true 3 5 := fun t => c53 h h3 h8 h2 _x37 t h6
  have h11 : ¬ p true 5 6 := fun t => c655 h h9 h3 h6 t _x39 _x37
  have h12 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h10)
  have h13 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h11)
  have h14 : p false 4 5 := Classical.byContradiction (fun t => c20207 h h7 h12 t h13 h4 h3 h0 h1 _x39 _x37)
  exact c20209 h h10 h14 h13 h3 _x14 h0 _x29 _x39 _x37
theorem c20220 (_x23 : p true 0 2) (_x19 : p false 4 5) (_x1 : ¬ p false 0 1) (_x35 : p true 2 5) (_x27 : ¬ p true 0 6) (_x8 : p false 1 3) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h4 : ¬ p true 2 4 := fun t => c20194 h t _x39 _x37
  have h5 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h4)
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h7 : ¬ p true 2 6 := fun t => c173 h _x23 h2 h6 _x37 _x39 t
  have h8 : ¬ p true 3 5 := fun t => c53 h _x23 h2 h6 _x37 t _x35
  have h9 : ¬ p true 5 6 := fun t => c655 h h1 _x23 _x35 t _x39 _x37
  have h10 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h7)
  have h11 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h8)
  have h12 : ¬ p false 0 3 := fun t => c20120 h t h10 _x23 h2 _x27 h6 _x37
  have h13 : ¬ p false 0 5 := fun t => c18911 h h3 h10 _x8 t h11
  have h14 : ¬ p false 1 6 := fun t => c814 h t _x8 h11 _x19 h5 h10
  have h15 : p true 0 3 := Classical.byContradiction (fun t => c3 h h12 t)
  have h16 : p true 0 5 := Classical.byContradiction (fun t => c5 h h13 t)
  have h17 : p true 1 6 := Classical.byContradiction (fun t => c11 h h14 t)
  have h18 : ¬ p true 1 2 := fun t => c123 h h16 h15 _x37 h6 t _x35
  have h19 : ¬ p true 2 3 := fun t => c51 h h16 h2 h6 _x37 t _x35
  have h20 : ¬ p true 4 5 := fun t => c539 h h16 h2 h17 _x39 _x37 t
  exact c1537 h h18 h19 h4 h7 h0 h8 h20 h9
theorem c20221 (_x19 : p false 4 5) (_x21 : p false 5 6) (_x1 : ¬ p false 0 1) (_x35 : p true 2 5) (_x27 : ¬ p true 0 6) (_x8 : p false 1 3) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h2 : ¬ p true 2 4 := fun t => c20194 h t _x39 _x37
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h2)
  have h4 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h5 : ¬ p true 0 2 := fun t => c20220 h t _x19 _x1 _x35 _x27 _x8 _x39 _x37
  have h6 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h5)
  have h7 : ¬ p false 3 5 := fun t => c18976 h _x21 h1 t h6 _x8
  have h8 : ¬ p false 2 3 := fun t => c322 h h1 h6 t _x8 h0 _x21
  have h9 : ¬ p false 0 3 := fun t => c96 h t h6 h3 _x19 h0 _x8
  have h10 : p true 3 5 := Classical.byContradiction (fun t => c17 h h7 t)
  have h11 : p true 2 3 := Classical.byContradiction (fun t => c12 h h8 t)
  have h12 : p true 0 3 := Classical.byContradiction (fun t => c3 h h9 t)
  exact c20200 h _x19 h11 _x21 h12 h10 h5 h1 h2 h4 _x39
theorem c20222 (_x23 : ¬ p true 0 2) (_x21 : p false 5 6) (_x1 : ¬ p false 0 1) (_x27 : ¬ p true 0 6) (_x29 : ¬ p true 1 3) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 1 5 := fun t => c19482 h t
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : ¬ p false 2 5 := fun t => c20219 h t _x27 _x29 _x39 _x37
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c14 h h3 t)
  have h5 : ¬ p false 4 5 := fun t => c20221 h t _x21 _x1 h4 _x27 h2 _x39 _x37
  have h6 : p true 4 5 := Classical.byContradiction (fun t => c19 h h5 t)
  have h7 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h8 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h9 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h10 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h11 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h12 : ¬ p false 3 5 := fun t => c18976 h _x21 h9 t h11 h2
  have h13 : ¬ p false 2 3 := fun t => c322 h h9 h11 t h2 h0 _x21
  have h14 : p true 3 5 := Classical.byContradiction (fun t => c17 h h12 t)
  have h15 : p true 2 3 := Classical.byContradiction (fun t => c12 h h13 t)
  have h16 : ¬ p true 1 2 := fun t => c31 h h7 h8 t h4 h14 _x37
  have h17 : ¬ p true 1 6 := fun t => c541 h h7 h8 t _x39 h14 h6
  have h18 : ¬ p true 0 3 := fun t => c55 h t h8 h10 h6 h4 h15
  have h19 : ¬ p true 0 5 := fun t => c51 h t h8 h10 _x37 h15 h4
  exact c899 h _x23 h18 h19 _x27 h16 _x29 h1 h17
theorem c20223 (_x21 : p false 5 6) (_x1 : ¬ p false 0 1) (_x27 : ¬ p true 0 6) (_x29 : ¬ p true 1 3) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : ¬ p false 2 5 := fun t => c20219 h t _x27 _x29 _x39 _x37
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h h1 t)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h6 : ¬ p false 4 5 := fun t => c20221 h t _x21 _x1 h2 _x27 h4 _x39 _x37
  have h7 : p true 0 2 := Classical.byContradiction (fun t => c20222 h t _x21 _x1 _x27 _x29 _x39 _x37)
  have h8 : ¬ p true 2 6 := fun t => c173 h h7 h0 h5 _x37 _x39 t
  have h9 : ¬ p true 3 5 := fun t => c53 h h7 h0 h5 _x37 t h2
  have h10 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h8)
  have h11 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h9)
  have h12 : ¬ p false 0 3 := fun t => c20120 h t h10 h7 h0 _x27 h5 _x37
  exact c20207 h _x1 h11 h6 _x21 h12 h7 h3 h4 _x39 _x37
theorem c20224 (_x40 : p true 4 5) (_x36 : p true 2 6) (_x26 : ¬ p true 0 5) (_x28 : ¬ p true 1 2) (_x23 : ¬ p true 0 2) (_x42 : p true 5 6) (_x25 : p true 0 4) (_x22 : p true 0 1) (_x35 : p true 2 5) (_x27 : ¬ p true 0 6) (_x29 : ¬ p true 1 3) (_x30 : p true 1 4) (_x39 : p true 3 6) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : ¬ p true 0 3 := fun t => c521 h t _x22 _x30 _x40 _x42 _x39
  have h2 : ¬ p true 1 6 := fun t => c421 h _x25 _x22 t _x36 _x35 _x40
  exact c899 h _x23 h1 _x26 _x27 _x28 _x29 h0 h2
theorem c20225 (_x33 : p true 2 3) (_x1 : ¬ p false 0 1) (_x27 : ¬ p true 0 6) (_x29 : ¬ p true 1 3) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 1 5 := fun t => c19482 h t
  have h2 : ¬ p true 2 4 := fun t => c20194 h t _x39 _x37
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h2)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h7 : ¬ p false 5 6 := fun t => c20223 h t _x1 _x27 _x29 _x39 _x37
  have h8 : p true 5 6 := Classical.byContradiction (fun t => c21 h h7 t)
  have h9 : ¬ p true 0 5 := fun t => c517 h t h5 h6 _x37 _x39 h8
  have h10 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h9)
  have h11 : ¬ p false 4 6 := fun t => c18928 h h0 t h4 h3 h10
  have h12 : p true 4 6 := Classical.byContradiction (fun t => c20 h h11 t)
  have h13 : ¬ p false 2 5 := fun t => c20219 h t _x27 _x29 _x39 _x37
  have h14 : p true 2 5 := Classical.byContradiction (fun t => c14 h h13 t)
  have h15 : ¬ p true 1 2 := fun t => c775 h h6 t h14 h8 _x39 _x37
  have h16 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h17 : ¬ p true 0 2 := fun t => c655 h h16 t h14 h8 _x39 _x37
  have h18 : ¬ p true 1 6 := fun t => c835 h t h6 _x37 _x33 h14 h8
  have h19 : ¬ p true 0 3 := fun t => c677 h h16 t _x33 h14 h8 h12
  exact c3024 h h17 h18 h1 _x27 h15 _x29 h19 _x39 h12 h14 _x33
theorem c20226 (_x1 : ¬ p false 0 1) (_x27 : ¬ p true 0 6) (_x29 : ¬ p true 1 3) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : ¬ p false 2 5 := fun t => c20219 h t _x27 _x29 _x39 _x37
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h h2 t)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h6 : ¬ p true 2 4 := fun t => c20194 h t _x39 _x37
  have h7 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h6)
  have h8 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h9 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h10 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h11 : ¬ p false 5 6 := fun t => c20223 h t _x1 _x27 _x29 _x39 _x37
  have h12 : p true 5 6 := Classical.byContradiction (fun t => c21 h h11 t)
  have h13 : ¬ p true 0 2 := fun t => c655 h h10 t h3 h12 _x39 _x37
  have h14 : ¬ p true 1 2 := fun t => c775 h h8 t h3 h12 _x39 _x37
  have h15 : ¬ p true 0 5 := fun t => c517 h t h9 h8 _x37 _x39 h12
  have h16 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h13)
  have h17 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h15)
  have h18 : ¬ p true 2 3 := fun t => c20225 h t _x1 _x27 _x29 _x39 _x37
  have h19 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h18)
  have h20 : ¬ p false 2 6 := fun t => c372 h h4 h17 h1 h5 h19 t
  have h21 : p true 2 6 := Classical.byContradiction (fun t => c15 h h20 t)
  have h22 : ¬ p true 4 5 := fun t => c20224 h t h21 h15 h14 h13 h12 h10 h9 h3 _x27 _x29 h8 _x39
  have h23 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h22)
  have h24 : p true 3 5 := Classical.byContradiction (fun t => c1561 h h13 h14 h18 h6 h15 h0 t h22)
  have h25 : ¬ p false 1 6 := fun t => c446 h h4 h16 h7 h23 h1 t
  have h26 : ¬ p true 1 6 := fun t => c547 h h10 h9 t h12 h24 _x37
  exact c11 h h25 h26
theorem c20227 (_x19 : p false 4 5) (_x25 : p true 0 4) (_x2 : p false 0 2) (_x1 : p false 0 1) (_x14 : ¬ p false 2 5) (_x6 : p false 0 6) (_x8 : p false 1 3) (_x13 : p false 2 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 2 6 := fun t => c410 h _x6 _x1 h0 _x19 _x13 t
  have h2 : ¬ p false 3 5 := fun t => c44 h _x2 _x1 _x8 t _x19 _x13
  have h3 : ¬ p false 4 6 := fun t => c18893 h h0 t _x19 _x6 _x2
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h h2 t)
  exact c12544 h h4 _x14 h1 _x25 _x2 _x1 h3
theorem c20228 (_x15 : ¬ p false 2 6) (_x38 : p true 3 5) (_x25 : p true 0 4) (_x2 : p false 0 2) (_x27 : ¬ p true 0 6) (_x29 : ¬ p true 1 3) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 2 4 := fun t => c20194 h t _x39 _x37
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h0)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h4 : ¬ p false 2 5 := fun t => c20219 h t _x27 _x29 _x39 _x37
  have h5 : p false 0 1 := Classical.byContradiction (fun t => c20226 h t _x27 _x29 _x39 _x37)
  have h6 : ¬ p false 4 5 := fun t => c20227 h t _x25 _x2 h5 h4 h3 h2 h1
  have h7 : p true 4 5 := Classical.byContradiction (fun t => c19 h h6 t)
  have h8 : p true 2 5 := Classical.byContradiction (fun t => c14 h h4 t)
  have h9 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h10 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h11 : p false 4 6 := Classical.byContradiction (fun t => c12544 h _x38 h4 _x15 _x25 _x2 h5 t)
  have h12 : ¬ p true 1 2 := fun t => c15263 h h1 _x2 h5 h7 h10 h11 h3 h9 _x37 h2 t
  have h13 : ¬ p true 1 6 := fun t => c839 h t h9 _x37 _x38 h8 h10
  exact c16971 h h7 _x39 h13 _x29 h12 _x38 _x37 h8 h10 _x25
theorem c20229 (_x20 : p false 4 6) (_x16 : ¬ p false 3 4) (_x19 : ¬ p false 4 5) (_x2 : p false 0 2) (_x1 : p false 0 1) (_x14 : ¬ p false 2 5) (_x6 : p false 0 6) (_x8 : p false 1 3) (_x13 : p false 2 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 0 3 := fun t => c18961 h _x20 _x6 _x13 t _x8
  have h2 : ¬ p false 5 6 := fun t => c416 h _x2 _x1 h0 t _x20 _x13
  have h3 : ¬ p false 2 3 := fun t => c154 h _x6 _x1 _x8 t _x13 _x20
  have h4 : ¬ p false 0 5 := fun t => c18928 h h0 _x20 _x6 _x13 t
  have h5 : ¬ p false 3 6 := fun t => c164 h _x2 _x1 _x8 t _x20 _x13
  exact c1668 h h1 h3 _x16 h5 h4 _x14 _x19 h2
theorem c20230 (_x38 : p true 3 5) (_x25 : p true 0 4) (_x2 : p false 0 2) (_x27 : ¬ p true 0 6) (_x29 : ¬ p true 1 3) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 2 4 := fun t => c20194 h t _x39 _x37
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h1)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h5 : ¬ p false 2 5 := fun t => c20219 h t _x27 _x29 _x39 _x37
  have h6 : p false 0 1 := Classical.byContradiction (fun t => c20226 h t _x27 _x29 _x39 _x37)
  have h7 : ¬ p false 4 5 := fun t => c20227 h t _x25 _x2 h6 h5 h4 h3 h2
  have h8 : p true 4 5 := Classical.byContradiction (fun t => c19 h h7 t)
  have h9 : p true 2 5 := Classical.byContradiction (fun t => c14 h h5 t)
  have h10 : p false 2 6 := Classical.byContradiction (fun t => c20228 h t _x38 _x25 _x2 _x27 _x29 _x39 _x37)
  have h11 : ¬ p false 3 4 := fun t => c158 h h4 h6 h3 t h2 h10
  have h12 : ¬ p false 4 6 := fun t => c20229 h t h11 h7 _x2 h6 h5 h4 h3 h2
  have h13 : p true 4 6 := Classical.byContradiction (fun t => c20 h h12 t)
  have h14 : ¬ p true 5 6 := fun t => c2332 h _x37 _x38 t h13 h8 _x39
  have h15 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h14)
  have h16 : ¬ p false 0 4 := fun t => c18970 h h0 h15 t h2 h4
  have h17 : ¬ p false 3 5 := fun t => c18976 h h15 h4 t _x2 h3
  have h18 : ¬ p false 2 3 := fun t => c322 h h4 _x2 t h3 h0 h15
  have h19 : ¬ p false 1 4 := fun t => c442 h h4 _x2 h2 t h0 h15
  have h20 : ¬ p false 0 3 := fun t => c344 h t _x2 h10 h15 h0 h3
  have h21 : p true 2 3 := Classical.byContradiction (fun t => c12 h h18 t)
  have h22 : p false 3 6 := Classical.byContradiction (fun t => c1619 h h20 h18 h17 t h16 h19 h7 h12)
  have h23 : ¬ p true 0 5 := fun t => c729 h t _x25 h13 _x39 h21 h9
  have h24 : ¬ p false 0 5 := fun t => c342 h t _x2 h10 h22 h3 h0
  exact c5 h h24 h23
theorem c20231 (_x15 : p false 2 6) (_x16 : ¬ p false 3 4) (_x18 : ¬ p false 3 6) (_x21 : ¬ p false 5 6) (_x17 : p false 3 5) (_x19 : ¬ p false 4 5) (_x1 : p false 0 1) (_x14 : ¬ p false 2 5) (_x6 : p false 0 6) (_x8 : p false 1 3) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 0 5 := fun t => c18911 h _x6 _x15 _x8 t _x17
  have h2 : ¬ p false 0 3 := fun t => c19016 h h0 _x6 _x17 t _x15
  have h3 : ¬ p false 2 3 := fun t => c290 h _x6 _x1 h0 _x17 t _x15
  exact c1668 h h2 h3 _x16 _x18 h1 _x14 _x19 _x21
theorem c20232 (_x25 : p true 0 4) (_x2 : p false 0 2) (_x27 : ¬ p true 0 6) (_x29 : ¬ p true 1 3) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c20226 h t _x27 _x29 _x39 _x37)
  have h2 : ¬ p false 2 5 := fun t => c20219 h t _x27 _x29 _x39 _x37
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h h2 t)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h6 : ¬ p true 2 4 := fun t => c20194 h t _x39 _x37
  have h7 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h6)
  have h8 : ¬ p false 4 5 := fun t => c20227 h t _x25 _x2 h1 h2 h4 h5 h7
  have h9 : p true 4 5 := Classical.byContradiction (fun t => c19 h h8 t)
  have h10 : ¬ p true 3 5 := fun t => c20230 h t _x25 _x2 _x27 _x29 _x39 _x37
  have h11 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h10)
  have h12 : ¬ p false 5 6 := fun t => c18976 h t h4 h11 _x2 h5
  have h13 : ¬ p false 3 6 := fun t => c19013 h h0 h4 t h11 _x2
  have h14 : ¬ p false 3 4 := fun t => c64 h _x2 h1 h0 h11 t h7
  have h15 : ¬ p false 4 6 := fun t => c20229 h t h14 h8 _x2 h1 h2 h4 h5 h7
  have h16 : ¬ p false 2 6 := fun t => c20231 h t h14 h13 h12 h11 h8 h1 h2 h4 h5
  have h17 : p true 2 6 := Classical.byContradiction (fun t => c15 h h16 t)
  have h18 : ¬ p false 0 3 := fun t => c5002 h h13 h15 h2 h16 t _x2 h1
  have h19 : ¬ p true 0 3 := fun t => c701 h _x25 t _x39 h17 h3 h9
  exact c3 h h18 h19
theorem c20233 (_x16 : ¬ p false 3 4) (_x19 : ¬ p false 4 5) (_x36 : p true 2 6) (_x3 : ¬ p false 0 3) (_x4 : p false 0 4) (_x2 : p false 0 2) (_x1 : p false 0 1) (_x14 : ¬ p false 2 5) (_x6 : p false 0 6) (_x8 : p false 1 3) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h2 : ¬ p true 2 4 := fun t => c20194 h t _x39 _x37
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h2)
  have h4 : ¬ p false 5 6 := fun t => c18970 h h0 t _x4 h3 _x6
  have h5 : p true 5 6 := Classical.byContradiction (fun t => c21 h h4 t)
  have h6 : ¬ p false 4 6 := fun t => c20229 h t _x16 _x19 _x2 _x1 _x14 _x6 _x8 h3
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c18353 h t _x3 _x4 h4 _x8 _x2 _x1 _x14 _x16 _x36 _x19)
  have h8 : p true 4 6 := Classical.byContradiction (fun t => c20 h h6 t)
  have h9 : ¬ p false 3 5 := fun t => c18938 h h3 h7 _x8 _x4 t
  have h10 : ¬ p true 3 5 := fun t => c2332 h _x37 t h5 h8 h1 _x39
  exact c17 h h9 h10
theorem c20234 (_x19 : ¬ p false 4 5) (_x15 : ¬ p false 2 6) (_x3 : ¬ p false 0 3) (_x4 : p false 0 4) (_x2 : p false 0 2) (_x1 : p false 0 1) (_x14 : ¬ p false 2 5) (_x6 : p false 0 6) (_x8 : p false 1 3) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h2 : ¬ p true 2 4 := fun t => c20194 h t _x39 _x37
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h2)
  have h4 : ¬ p false 3 6 := fun t => c18965 h t _x6 _x4 _x8 h3
  have h5 : p false 3 4 := Classical.byContradiction (fun t => c20233 h t _x19 h1 _x3 _x4 _x2 _x1 _x14 _x6 _x8 _x39 _x37)
  have h6 : ¬ p false 1 6 := fun t => c214 h _x6 _x2 h3 h5 _x8 t
  have h7 : ¬ p false 3 5 := fun t => c18994 h h0 h5 _x2 t _x4
  have h8 : ¬ p false 0 5 := fun t => c94 h t _x2 h3 h5 _x8 h0
  have h9 : ¬ p false 4 6 := fun t => c18962 h t _x6 _x8 h5 _x2
  exact c1867 h h8 _x14 h7 _x19 h6 _x15 h4 h9
theorem c20235 (_x15 : ¬ p false 2 6) (_x3 : ¬ p false 0 3) (_x4 : p false 0 4) (_x2 : p false 0 2) (_x1 : p false 0 1) (_x14 : ¬ p false 2 5) (_x6 : p false 0 6) (_x8 : p false 1 3) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : ¬ p true 2 4 := fun t => c20194 h t _x39 _x37
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h2)
  have h4 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c20234 h t _x15 _x3 _x4 _x2 _x1 _x14 _x6 _x8 _x39 _x37)
  have h7 : ¬ p false 3 5 := fun t => c44 h _x2 _x1 _x8 t h6 h3
  have h8 : ¬ p false 1 6 := fun t => c446 h _x6 _x2 h3 h6 h0 t
  have h9 : p true 3 5 := Classical.byContradiction (fun t => c17 h h7 t)
  have h10 : p true 1 6 := Classical.byContradiction (fun t => c11 h h8 t)
  exact c839 h h10 h4 _x37 h9 h1 h5
theorem c20236 (_x2 : p false 0 2) (_x27 : ¬ p true 0 6) (_x29 : ¬ p true 1 3) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c20226 h t _x27 _x29 _x39 _x37)
  have h2 : ¬ p false 2 5 := fun t => c20219 h t _x27 _x29 _x39 _x37
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h5 : ¬ p true 2 4 := fun t => c20194 h t _x39 _x37
  have h6 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h5)
  have h7 : ¬ p true 0 4 := fun t => c20232 h t _x2 _x27 _x29 _x39 _x37
  have h8 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h7)
  have h9 : ¬ p false 0 3 := fun t => c17407 h h7 t _x2
  have h10 : ¬ p false 5 6 := fun t => c18970 h h0 t h8 h6 h3
  have h11 : ¬ p false 3 6 := fun t => c18965 h t h3 h8 h4 h6
  have h12 : p true 5 6 := Classical.byContradiction (fun t => c21 h h10 t)
  have h13 : p false 2 6 := Classical.byContradiction (fun t => c20235 h t h9 h8 _x2 h1 h2 h3 h4 _x39 _x37)
  have h14 : ¬ p false 4 5 := fun t => c410 h h3 h1 h0 t h6 h13
  have h15 : ¬ p false 3 4 := fun t => c158 h h3 h1 h4 t h6 h13
  have h16 : p true 4 5 := Classical.byContradiction (fun t => c19 h h14 t)
  have h17 : ¬ p false 4 6 := fun t => c20229 h t h15 h14 _x2 h1 h2 h3 h4 h6
  have h18 : ¬ p false 3 5 := fun t => c20231 h h13 h15 h11 h10 t h14 h1 h2 h3 h4
  have h19 : p true 4 6 := Classical.byContradiction (fun t => c20 h h17 t)
  have h20 : p true 3 5 := Classical.byContradiction (fun t => c17 h h18 t)
  exact c2332 h _x37 h20 h12 h19 h16 _x39
theorem c20237 (_x15 : p false 2 6) (_x4 : p false 0 4) (_x1 : p false 0 1) (_x14 : ¬ p false 2 5) (_x6 : p false 0 6) (_x8 : p false 1 3) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 2 4 := fun t => c20194 h t _x39 _x37
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h1)
  have h3 : ¬ p false 5 6 := fun t => c18970 h h0 t _x4 h2 _x6
  have h4 : p true 5 6 := Classical.byContradiction (fun t => c21 h h3 t)
  have h5 : ¬ p false 3 6 := fun t => c18965 h t _x6 _x4 _x8 h2
  have h6 : ¬ p false 4 5 := fun t => c410 h _x6 _x1 h0 t h2 _x15
  have h7 : ¬ p false 3 4 := fun t => c158 h _x6 _x1 _x8 t h2 _x15
  have h8 : p true 4 5 := Classical.byContradiction (fun t => c19 h h6 t)
  have h9 : ¬ p false 3 5 := fun t => c20231 h _x15 h7 h5 h3 t h6 _x1 _x14 _x6 _x8
  have h10 : p true 3 5 := Classical.byContradiction (fun t => c17 h h9 t)
  have h11 : ¬ p true 4 6 := fun t => c2332 h _x37 h10 h4 t h8 _x39
  have h12 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h11)
  have h13 : ¬ p false 0 3 := fun t => c18961 h h12 _x6 h2 t _x8
  have h14 : ¬ p false 2 3 := fun t => c154 h _x6 _x1 _x8 t h2 h12
  have h15 : ¬ p false 0 5 := fun t => c18928 h h0 h12 _x6 h2 t
  exact c1668 h h13 h14 h7 h5 h15 _x14 h6 h3
theorem c20238 (_x40 : p true 4 5) (_x25 : ¬ p true 0 4) (_x27 : ¬ p true 0 6) (_x29 : ¬ p true 1 3) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h4 : ¬ p false 2 5 := fun t => c20219 h t _x27 _x29 _x39 _x37
  have h5 : p false 0 1 := Classical.byContradiction (fun t => c20226 h t _x27 _x29 _x39 _x37)
  have h6 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h7 : ¬ p false 2 6 := fun t => c20237 h t h6 h5 h4 h3 h2 _x39 _x37
  have h8 : p true 2 6 := Classical.byContradiction (fun t => c15 h h7 t)
  have h9 : p true 2 5 := Classical.byContradiction (fun t => c14 h h4 t)
  have h10 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h11 : ¬ p true 2 4 := fun t => c20194 h t _x39 _x37
  have h12 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h11)
  have h13 : ¬ p false 5 6 := fun t => c18970 h h1 t h6 h12 h3
  have h14 : p true 5 6 := Classical.byContradiction (fun t => c21 h h13 t)
  have h15 : ¬ p true 1 2 := fun t => c775 h h10 t h9 h14 _x39 _x37
  have h16 : ¬ p false 0 2 := fun t => c20236 h t _x27 _x29 _x39 _x37
  have h17 : p true 0 2 := Classical.byContradiction (fun t => c2 h h16 t)
  have h18 : ¬ p true 0 3 := fun t => c669 h t h17 h8 h14 _x40 _x37
  have h19 : ¬ p true 0 5 := fun t => c659 h t h17 h8 _x39 _x37 _x40
  have h20 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h18)
  have h21 : p true 1 6 := Classical.byContradiction (fun t => c889 h h18 _x25 h19 _x27 h15 _x29 h0 t)
  have h22 : ¬ p false 3 5 := fun t => c19003 h h1 h20 h6 t h12
  have h23 : ¬ p true 3 5 := fun t => c839 h h21 h10 _x37 t h9 h8
  exact c17 h h22 h23
theorem c20239 (_x25 : ¬ p true 0 4) (_x27 : ¬ p true 0 6) (_x29 : ¬ p true 1 3) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 1 5 := fun t => c19482 h t
  have h2 : ¬ p false 0 2 := fun t => c20236 h t _x27 _x29 _x39 _x37
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c2 h h2 t)
  have h4 : p false 0 1 := Classical.byContradiction (fun t => c20226 h t _x27 _x29 _x39 _x37)
  have h5 : ¬ p false 2 5 := fun t => c20219 h t _x27 _x29 _x39 _x37
  have h6 : p true 2 5 := Classical.byContradiction (fun t => c14 h h5 t)
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h9 : ¬ p true 2 4 := fun t => c20194 h t _x39 _x37
  have h10 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h9)
  have h11 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h12 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h13 : ¬ p false 5 6 := fun t => c18970 h h0 t h12 h10 h7
  have h14 : p true 5 6 := Classical.byContradiction (fun t => c21 h h13 t)
  have h15 : ¬ p true 1 2 := fun t => c775 h h11 t h6 h14 _x39 _x37
  have h16 : ¬ p false 2 6 := fun t => c20237 h t h12 h4 h5 h7 h8 _x39 _x37
  have h17 : p true 2 6 := Classical.byContradiction (fun t => c15 h h16 t)
  have h18 : ¬ p true 0 1 := fun t => c173 h h3 t h11 _x37 _x39 h17
  have h19 : ¬ p true 4 5 := fun t => c20238 h t _x25 _x27 _x29 _x39 _x37
  have h20 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h19)
  have h21 : p true 4 6 := Classical.byContradiction (fun t => c1309 h h18 h15 _x29 h1 _x25 h9 h19 t)
  have h22 : ¬ p true 0 3 := fun t => c657 h t h3 h6 h14 h21 _x37
  have h23 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h22)
  have h24 : ¬ p false 3 5 := fun t => c19026 h h4 h23 h20 h10 t
  have h25 : ¬ p true 3 5 := fun t => c19776 h h19 h23 h14 t h6 _x29 h9 h17 _x39 _x37
  exact c17 h h24 h25
theorem c20240 (_x3 : p false 0 3) (_x25 : p true 0 4) (_x2 : ¬ p false 0 2) (_x35 : p true 2 5) (_x6 : p false 0 6) (_x8 : p false 1 3) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 2 4 := fun t => c20194 h t _x39 _x37
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h1)
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h4 : ¬ p true 5 6 := fun t => c655 h _x25 h3 _x35 t _x39 _x37
  have h5 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h4)
  have h6 : ¬ p false 0 4 := fun t => c18970 h h0 h5 t h2 _x6
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h8 : ¬ p false 4 6 := fun t => c18961 h t _x6 h2 _x3 _x8
  have h9 : ¬ p false 2 3 := fun t => c18977 h h0 h5 _x6 _x3 t
  have h10 : p true 4 6 := Classical.byContradiction (fun t => c20 h h8 t)
  have h11 : p true 2 3 := Classical.byContradiction (fun t => c12 h h9 t)
  have h12 : ¬ p true 3 5 := fun t => c649 h _x25 h3 _x35 t _x39 h10
  have h13 : ¬ p true 1 6 := fun t => c209 h _x25 h3 h11 _x39 t h7
  have h14 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h12)
  have h15 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h13)
  have h16 : ¬ p false 2 6 := fun t => c19016 h h0 _x6 h14 _x3 t
  have h17 : ¬ p false 3 4 := fun t => c18960 h t _x6 _x3 h2 h15
  exact c20132 h h8 h17 h6 _x2 h15 h9 _x3 h16 _x8 h14 h3 _x6 _x39 _x37
theorem c20241 (_x27 : ¬ p true 0 6) (_x29 : ¬ p true 1 3) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : ¬ p true 2 4 := fun t => c20194 h t _x39 _x37
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h2)
  have h4 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h6 : ¬ p false 2 5 := fun t => c20219 h t _x27 _x29 _x39 _x37
  have h7 : p true 2 5 := Classical.byContradiction (fun t => c14 h h6 t)
  have h8 : p false 0 1 := Classical.byContradiction (fun t => c20226 h t _x27 _x29 _x39 _x37)
  have h9 : ¬ p false 0 2 := fun t => c20236 h t _x27 _x29 _x39 _x37
  have h10 : p true 0 2 := Classical.byContradiction (fun t => c2 h h9 t)
  have h11 : p true 0 4 := Classical.byContradiction (fun t => c20239 h t _x27 _x29 _x39 _x37)
  have h12 : ¬ p true 5 6 := fun t => c655 h h11 h10 h7 t _x39 _x37
  have h13 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h12)
  have h14 : ¬ p false 4 5 := fun t => c18949 h h5 h13 h8 t h3
  have h15 : p true 4 5 := Classical.byContradiction (fun t => c19 h h14 t)
  have h16 : ¬ p false 0 3 := fun t => c20240 h t h11 h9 h7 h5 h1 _x39 _x37
  have h17 : p true 0 3 := Classical.byContradiction (fun t => c3 h h16 t)
  have h18 : ¬ p true 4 6 := fun t => c653 h h17 h10 h7 h15 t _x39
  have h19 : ¬ p true 2 6 := fun t => c701 h h11 h17 _x39 t h7 h15
  have h20 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h18)
  have h21 : ¬ p false 3 5 := fun t => c18980 h h20 h13 h1 h3 t
  have h22 : p true 3 5 := Classical.byContradiction (fun t => c17 h h21 t)
  have h23 : ¬ p true 0 1 := fun t => c53 h h10 t h4 _x37 h22 h7
  have h24 : ¬ p true 1 2 := fun t => c129 h h11 h17 h22 h7 t h4
  exact c1404 h h23 h24 _x29 h0 _x27 h19 h18 h12
theorem c20242 (_x35 : p true 2 5) (_x23 : p true 0 2) (_x17 : ¬ p false 3 5) (_x25 : p true 0 4) (_x29 : ¬ p true 1 3) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c20241 h t _x29 _x39 _x37)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : ¬ p true 2 4 := fun t => c20194 h t _x39 _x37
  have h5 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h4)
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h7 : ¬ p true 4 5 := fun t => c651 h h2 _x23 _x35 t _x37 _x39
  have h8 : ¬ p true 2 6 := fun t => c719 h h2 _x25 _x37 h1 _x35 t
  have h9 : ¬ p true 5 6 := fun t => c655 h _x25 _x23 _x35 t _x39 _x37
  have h10 : ¬ p true 0 1 := fun t => c53 h _x23 t h6 _x37 h1 _x35
  have h11 : ¬ p true 4 6 := fun t => c647 h h2 _x23 _x35 h1 _x37 t
  have h12 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h7)
  have h13 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h8)
  have h14 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h9)
  have h15 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h10)
  have h16 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h11)
  have h17 : ¬ p false 0 4 := fun t => c19916 h t h14 h3 h12 h13
  have h18 : ¬ p false 3 4 := fun t => c18989 h h14 t h12 h13 h3
  have h19 : ¬ p false 0 2 := fun t => c416 h t h15 h0 h14 h16 h5
  have h20 : ¬ p false 2 3 := fun t => c792 h h0 h3 t h5 h16 h14
  have h21 : ¬ p false 0 5 := fun t => c18906 h h16 h14 t h5 h15
  exact c14702 h h12 h19 h17 h18 h20 h0 h21 h15 _x17 h13 h5 h3
theorem c20244 (_x4 : p false 0 4) (_x11 : p false 1 6) (_x21 : p false 5 6) (_x14 : p false 2 5) (_x8 : p false 1 3) (_x13 : p false 2 4) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c17144 h _x4 _x8 t)
  exact c426 h _x4 h0 _x11 _x21 _x14 _x13
theorem c20245 (_x2 : ¬ p false 0 2) (_x4 : ¬ p false 0 4) (_x18 : ¬ p false 3 6) (_x12 : ¬ p false 2 3) (_x16 : ¬ p false 3 4) (_x20 : p false 4 6) (_x21 : p false 5 6) (_x6 : ¬ p false 0 6) (_x17 : ¬ p false 3 5) (_x13 : p false 2 4) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c977 h t _x2 _x4 _x6 _x12 _x16 _x17 _x18)
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c962 h _x2 _x4 t _x6 _x12 _x16 _x17 _x18)
  exact c18906 h _x20 _x21 h1 _x13 h0
theorem c20246 (_x20 : p false 4 6) (_x21 : p false 5 6) (_x6 : ¬ p false 0 6) (_x14 : p false 2 5) (_x23 : p true 0 2) (_x17 : ¬ p false 3 5) (_x29 : ¬ p true 1 3) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c20241 h t _x29 _x39 _x37)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : ¬ p true 2 4 := fun t => c20194 h t _x39 _x37
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h3)
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h6 : ¬ p false 3 4 := fun t => c18978 h _x20 _x21 h2 t _x14
  have h7 : ¬ p false 2 3 := fun t => c792 h h0 h2 t h4 _x20 _x21
  have h8 : ¬ p false 3 6 := fun t => c822 h h0 h2 t _x20 h4 _x14
  have h9 : p true 2 3 := Classical.byContradiction (fun t => c12 h h7 t)
  have h10 : ¬ p true 1 6 := fun t => c207 h h1 _x23 h9 _x37 h5 t
  have h11 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h10)
  have h12 : ¬ p false 0 4 := fun t => c20244 h t h11 _x21 _x14 h2 h4
  have h13 : p false 0 2 := Classical.byContradiction (fun t => c20245 h t h12 h8 h7 h6 _x20 _x21 _x6 _x17 h4)
  have h14 : ¬ p false 0 1 := fun t => c416 h h13 t h0 _x21 _x20 h4
  have h15 : ¬ p false 0 5 := fun t => c448 h t h13 h4 _x20 h11 h0
  exact c967 h h14 h12 h15 _x6 h7 h6 _x17 h8
theorem c20247 (_x22 : p true 0 1) (_x41 : p true 4 6) (_x23 : p true 0 2) (_x38 : p true 3 5) (_x24 : p true 0 3) (_x27 : p true 0 6) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h2 : ¬ p true 1 2 := fun t => c195 h _x27 _x23 t h1 _x37 _x39
  have h3 : ¬ p true 2 4 := fun t => c20194 h t _x39 _x37
  have h4 : ¬ p true 0 5 := fun t => c523 h t _x22 h1 _x41 _x39 _x38
  have h5 : ¬ p true 5 6 := fun t => c525 h _x24 _x22 h1 _x41 t _x38
  have h6 : ¬ p true 2 6 := fun t => c173 h _x23 _x22 h1 _x37 _x39 t
  have h7 : ¬ p true 2 3 := fun t => c177 h _x23 _x22 h1 _x41 _x39 t
  have h8 : ¬ p true 4 5 := fun t => c519 h _x27 _x22 h1 t _x38 _x39
  exact c1539 h h2 h7 h3 h6 h4 h0 h8 h5
theorem c20248 (_x19 : p false 4 5) (_x12 : p false 2 3) (_x2 : p false 0 2) (_x1 : p false 0 1) (_x21 : p false 5 6) (_x38 : p true 3 5) (_x29 : ¬ p true 1 3) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c20241 h t _x29 _x39 _x37)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : ¬ p true 2 4 := fun t => c20194 h t _x39 _x37
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h2)
  have h4 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h5 : ¬ p false 1 6 := fun t => c428 h _x2 _x1 t _x21 _x19 h3
  have h6 : ¬ p false 0 5 := fun t => c34 h t _x1 h1 _x12 h3 _x19
  have h7 : p true 1 6 := Classical.byContradiction (fun t => c11 h h5 t)
  have h8 : p true 0 5 := Classical.byContradiction (fun t => c5 h h6 t)
  exact c617 h h0 h8 _x38 _x37 h4 h7
theorem c20249 (_x33 : ¬ p true 2 3) (_x2 : p false 0 2) (_x22 : ¬ p true 0 1) (_x21 : p false 5 6) (_x35 : ¬ p true 2 5) (_x23 : p true 0 2) (_x38 : p true 3 5) (_x24 : p true 0 3) (_x25 : p true 0 4) (_x29 : ¬ p true 1 3) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c20241 h t _x29 _x39 _x37)
  have h3 : ¬ p true 2 4 := fun t => c20194 h t _x39 _x37
  have h4 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h5 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h6 : ¬ p false 4 5 := fun t => c20248 h t h5 _x2 h1 _x21 _x38 _x29 _x39 _x37
  have h7 : p true 4 5 := Classical.byContradiction (fun t => c19 h h6 t)
  have h8 : ¬ p true 1 6 := fun t => c575 h h2 _x24 _x38 h7 h4 t
  have h9 : ¬ p true 2 6 := fun t => c661 h _x25 _x23 t _x39 _x38 h7
  exact c1197 h _x22 _x29 h0 h8 _x33 h3 _x35 h9
theorem c20250 (_x2 : p false 0 2) (_x41 : p true 4 6) (_x21 : p false 5 6) (_x35 : ¬ p true 2 5) (_x23 : p true 0 2) (_x38 : p true 3 5) (_x24 : p true 0 3) (_x25 : p true 0 4) (_x29 : ¬ p true 1 3) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c20241 h t _x29 _x39 _x37)
  have h1 : ¬ p true 0 1 := fun t => c20247 h t _x41 _x23 _x38 _x24 h0 _x39 _x37
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h1)
  have h3 : ¬ p true 2 4 := fun t => c20194 h t _x39 _x37
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h3)
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h6 : p true 2 3 := Classical.byContradiction (fun t => c20249 h t _x2 h1 _x21 _x35 _x23 _x38 _x24 _x25 _x29 _x39 _x37)
  have h7 : ¬ p true 1 6 := fun t => c207 h h0 _x23 h6 _x37 h5 t
  have h8 : ¬ p true 4 5 := fun t => c627 h h0 _x23 h6 _x38 t _x41
  have h9 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h7)
  have h10 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h8)
  exact c428 h _x2 h2 h9 _x21 h10 h4
theorem c20251 (_x33 : p true 2 3) (_x2 : ¬ p false 0 2) (_x22 : ¬ p true 0 1) (_x21 : p false 5 6) (_x6 : ¬ p false 0 6) (_x23 : p true 0 2) (_x17 : ¬ p false 3 5) (_x25 : p true 0 4) (_x29 : ¬ p true 1 3) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h1 : ¬ p true 2 5 := fun t => c20242 h t _x23 _x17 _x25 _x29 _x39 _x37
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h1)
  have h3 : ¬ p false 4 6 := fun t => c20246 h t _x21 _x6 h2 _x23 _x17 _x29 _x39 _x37
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c20 h h3 t)
  have h5 : p true 0 6 := Classical.byContradiction (fun t => c20241 h t _x29 _x39 _x37)
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h7 : ¬ p true 1 2 := fun t => c195 h h5 _x23 t h6 _x37 _x39
  have h8 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h9 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h10 : ¬ p true 2 4 := fun t => c20194 h t _x39 _x37
  have h11 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h10)
  have h12 : ¬ p true 1 6 := fun t => c207 h h5 _x23 _x33 _x37 h6 t
  have h13 : ¬ p true 5 6 := fun t => c629 h _x25 _x23 _x33 h8 t h4
  have h14 : ¬ p true 4 5 := fun t => c627 h h5 _x23 _x33 h8 t h4
  have h15 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h12)
  have h16 : p true 0 5 := Classical.byContradiction (fun t => c1354 h _x22 h7 _x29 h12 t h1 h14 h13)
  have h17 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h14)
  have h18 : ¬ p false 3 4 := fun t => c802 h h15 h9 t h11 h2 _x21
  have h19 : ¬ p false 0 4 := fun t => c20244 h t h15 _x21 h2 h9 h11
  have h20 : ¬ p true 2 6 := fun t => c727 h h16 _x25 h4 t _x33 h8
  have h21 : ¬ p false 3 6 := fun t => c18988 h t _x21 h17 h11 h9
  have h22 : ¬ p false 2 3 := fun t => c790 h h15 h9 t h11 h17 _x21
  have h23 : p false 0 5 := Classical.byContradiction (fun t => c962 h _x2 h19 t _x6 h22 h18 _x17 h21)
  have h24 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h20)
  exact c418 h h23 h0 h15 h24 h11 h17
theorem c20252 (_x19 : p false 4 5) (_x12 : p false 2 3) (_x1 : p false 0 1) (_x21 : p false 5 6) (_x38 : p true 3 5) (_x29 : ¬ p true 1 3) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c20241 h t _x29 _x39 _x37)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : ¬ p true 2 4 := fun t => c20194 h t _x39 _x37
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h2)
  have h4 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h5 : ¬ p false 1 6 := fun t => c790 h t h1 _x12 h3 _x19 _x21
  have h6 : ¬ p false 0 5 := fun t => c34 h t _x1 h1 _x12 h3 _x19
  have h7 : p true 1 6 := Classical.byContradiction (fun t => c11 h h5 t)
  have h8 : p true 0 5 := Classical.byContradiction (fun t => c5 h h6 t)
  exact c617 h h0 h8 _x38 _x37 h4 h7
theorem c20253 (_x21 : p false 5 6) (_x6 : ¬ p false 0 6) (_x23 : p true 0 2) (_x17 : ¬ p false 3 5) (_x24 : p true 0 3) (_x25 : p true 0 4) (_x29 : ¬ p true 1 3) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : ¬ p true 2 5 := fun t => c20242 h t _x23 _x17 _x25 _x29 _x39 _x37
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h1)
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c20241 h t _x29 _x39 _x37)
  have h5 : ¬ p true 2 4 := fun t => c20194 h t _x39 _x37
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h7 : ¬ p false 4 6 := fun t => c20246 h t _x21 _x6 h2 _x23 _x17 _x29 _x39 _x37
  have h8 : p true 4 6 := Classical.byContradiction (fun t => c20 h h7 t)
  have h9 : ¬ p true 0 1 := fun t => c20247 h t h8 _x23 h3 _x24 h4 _x39 _x37
  have h10 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h9)
  have h11 : ¬ p false 0 2 := fun t => c20250 h t h8 _x21 h1 _x23 h3 _x24 _x25 _x29 _x39 _x37
  have h12 : ¬ p true 2 3 := fun t => c20251 h t h11 h9 _x21 _x6 _x23 _x17 _x25 _x29 _x39 _x37
  have h13 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h12)
  have h14 : ¬ p false 4 5 := fun t => c20252 h t h13 h10 _x21 h3 _x29 _x39 _x37
  have h15 : p true 4 5 := Classical.byContradiction (fun t => c19 h h14 t)
  have h16 : ¬ p true 1 6 := fun t => c575 h h4 _x24 h3 h15 h6 t
  have h17 : ¬ p true 2 6 := fun t => c661 h _x25 _x23 t _x39 h3 h15
  exact c1197 h h9 _x29 h0 h16 h12 h5 h1 h17
theorem c20254 (_x23 : p true 0 2) (_x17 : ¬ p false 3 5) (_x3 : ¬ p false 0 3) (_x25 : p true 0 4) (_x29 : ¬ p true 1 3) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c20241 h t _x29 _x39 _x37)
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h6 : ¬ p true 2 4 := fun t => c20194 h t _x39 _x37
  have h7 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h6)
  have h8 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h9 : ¬ p true 2 5 := fun t => c20242 h t _x23 _x17 _x25 _x29 _x39 _x37
  have h10 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h9)
  have h11 : ¬ p false 0 6 := fun t => c20216 h _x3 h9 _x23 h10 t _x29 _x39 _x37
  have h12 : ¬ p false 5 6 := fun t => c20253 h t h11 _x23 _x17 h3 _x25 _x29 _x39 _x37
  have h13 : p true 5 6 := Classical.byContradiction (fun t => c21 h h12 t)
  have h14 : ¬ p true 0 1 := fun t => c515 h h4 t h8 _x37 h2 h13
  have h15 : ¬ p true 2 6 := fun t => c667 h _x25 _x23 t h13 h2 _x37
  have h16 : ¬ p true 1 6 := fun t => c577 h _x25 h3 h2 h13 t h8
  have h17 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h14)
  have h18 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h15)
  have h19 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h16)
  have h20 : p true 2 3 := Classical.byContradiction (fun t => c1197 h h14 _x29 h0 h16 t h6 h9 h15)
  have h21 : ¬ p true 4 6 := fun t => c629 h _x25 _x23 h20 h2 h13 t
  have h22 : ¬ p true 4 5 := fun t => c623 h h4 _x23 h20 _x37 t h13
  have h23 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h21)
  have h24 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h22)
  have h25 : ¬ p false 3 6 := fun t => c822 h h1 h5 t h23 h7 h10
  have h26 : ¬ p false 3 4 := fun t => c808 h h1 h5 t h23 h18 h10
  have h27 : ¬ p false 0 5 := fun t => c18907 h h23 h18 t h24 h17
  have h28 : ¬ p false 0 4 := fun t => c408 h t h17 h1 h10 h18 h23
  exact c13305 h h27 h28 h25 h26 h19 h24 h10 h23 h11 _x17
theorem c20255 (_x21 : ¬ p false 5 6) (_x22 : ¬ p true 0 1) (_x19 : p false 4 5) (_x33 : p true 2 3) (_x1 : p false 0 1) (_x17 : ¬ p false 3 5) (_x3 : ¬ p false 0 3) (_x25 : p true 0 4) (_x29 : ¬ p true 1 3) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : ¬ p true 0 2 := fun t => c20254 h t _x17 _x3 _x25 _x29 _x39 _x37
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h1)
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h4 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h5 : p true 0 6 := Classical.byContradiction (fun t => c20241 h t _x29 _x39 _x37)
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h7 : ¬ p true 2 4 := fun t => c20194 h t _x39 _x37
  have h8 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h7)
  have h9 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h10 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h11 : ¬ p true 2 5 := fun t => c715 h h5 _x25 _x37 _x33 t h10
  have h12 : ¬ p true 1 6 := fun t => c577 h _x25 h4 h3 h10 t h9
  have h13 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h11)
  have h14 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h12)
  have h15 : p true 2 6 := Classical.byContradiction (fun t => c1198 h _x22 _x29 h0 h12 h1 h7 h11 t)
  have h16 : ¬ p false 4 6 := fun t => c424 h h2 _x1 h14 t _x19 h13
  have h17 : ¬ p false 3 4 := fun t => c40 h h2 _x1 h6 t _x19 h13
  have h18 : ¬ p true 0 5 := fun t => c717 h t _x25 _x37 _x33 h15 h10
  have h19 : ¬ p false 0 5 := fun t => c18725 h t h17 h16 _x21 h14 _x1 _x17 _x3 h8 _x19
  exact c5 h h19 h18
theorem c20256 (_x32 : p true 1 6) (_x40 : ¬ p true 4 5) (_x33 : p true 2 3) (_x28 : ¬ p true 1 2) (_x23 : ¬ p true 0 2) (_x38 : p true 3 5) (_x24 : p true 0 3) (_x25 : p true 0 4) (_x27 : p true 0 6) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : ¬ p true 2 4 := fun t => c20194 h t _x39 _x37
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h3 : ¬ p true 0 5 := fun t => c617 h _x27 t _x38 _x37 h2 _x32
  have h4 : ¬ p true 5 6 := fun t => c577 h _x25 _x24 _x38 t _x32 h2
  have h5 : ¬ p true 2 6 := fun t => c241 h _x25 _x24 _x33 t _x32 h2
  exact c1549 h _x23 _x28 h1 h5 h3 h0 _x40 h4
theorem c20257 (_x40 : ¬ p true 4 5) (_x33 : p true 2 3) (_x1 : p false 0 1) (_x17 : ¬ p false 3 5) (_x3 : ¬ p false 0 3) (_x25 : p true 0 4) (_x29 : ¬ p true 1 3) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c20241 h t _x29 _x39 _x37)
  have h2 : ¬ p true 0 2 := fun t => c20254 h t _x17 _x3 _x25 _x29 _x39 _x37
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h2)
  have h4 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h5 : ¬ p true 2 4 := fun t => c20194 h t _x39 _x37
  have h6 : ¬ p true 1 2 := fun t => c15225 h h5 _x1 h3 h0 h1 h4 _x37 _x29 t
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h8 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h5)
  have h9 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h10 : ¬ p true 1 6 := fun t => c20256 h t _x40 _x33 h6 h2 h7 h0 _x25 h1 _x39 _x37
  have h11 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h10)
  have h12 : ¬ p false 5 6 := fun t => c428 h h3 _x1 h11 t h9 h8
  have h13 : p true 5 6 := Classical.byContradiction (fun t => c21 h h12 t)
  have h14 : p true 0 1 := Classical.byContradiction (fun t => c20255 h h12 t h9 _x33 _x1 _x17 _x3 _x25 _x29 _x39 _x37)
  exact c515 h h1 h14 h4 _x37 h7 h13
theorem c20258 (_x33 : p true 2 3) (_x1 : p false 0 1) (_x17 : ¬ p false 3 5) (_x3 : ¬ p false 0 3) (_x25 : p true 0 4) (_x29 : ¬ p true 1 3) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : ¬ p true 0 2 := fun t => c20254 h t _x17 _x3 _x25 _x29 _x39 _x37
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c20241 h t _x29 _x39 _x37)
  have h5 : ¬ p true 2 4 := fun t => c20194 h t _x39 _x37
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h7 : p true 4 5 := Classical.byContradiction (fun t => c20257 h t _x33 _x1 _x17 _x3 _x25 _x29 _x39 _x37)
  have h8 : ¬ p true 0 1 := fun t => c519 h h4 t h6 h7 h2 _x39
  have h9 : ¬ p true 2 5 := fun t => c723 h h4 _x25 h7 t _x33 _x39
  have h10 : ¬ p true 2 6 := fun t => c725 h h4 _x25 h7 h2 _x33 t
  have h11 : ¬ p true 1 6 := fun t => c575 h h4 h3 h2 h7 h6 t
  exact c1198 h h8 _x29 h0 h11 h1 h5 h9 h10
theorem c20259 (_x40 : p true 4 5) (_x33 : ¬ p true 2 3) (_x23 : ¬ p true 0 2) (_x38 : p true 3 5) (_x24 : p true 0 3) (_x25 : p true 0 4) (_x29 : ¬ p true 1 3) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c20241 h t _x29 _x39 _x37)
  have h2 : ¬ p true 2 4 := fun t => c20194 h t _x39 _x37
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h4 : ¬ p true 0 1 := fun t => c519 h h1 t h3 _x40 _x38 _x39
  have h5 : ¬ p true 1 6 := fun t => c575 h h1 _x24 _x38 _x40 h3 t
  have h6 : p true 2 6 := Classical.byContradiction (fun t => c1200 h h4 _x29 h0 h5 _x23 _x33 h2 t)
  have h7 : p true 2 5 := Classical.byContradiction (fun t => c1201 h h4 _x29 h0 h5 _x23 _x33 h2 t)
  exact c719 h h1 _x25 _x37 _x38 h7 h6
theorem c20260 (_x1 : p false 0 1) (_x17 : ¬ p false 3 5) (_x3 : ¬ p false 0 3) (_x25 : p true 0 4) (_x29 : ¬ p true 1 3) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : ¬ p true 0 2 := fun t => c20254 h t _x17 _x3 _x25 _x29 _x39 _x37
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c20241 h t _x29 _x39 _x37)
  have h5 : ¬ p true 2 4 := fun t => c20194 h t _x39 _x37
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h7 : ¬ p true 2 3 := fun t => c20258 h t _x1 _x17 _x3 _x25 _x29 _x39 _x37
  have h8 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h7)
  have h9 : ¬ p true 4 5 := fun t => c20259 h t h7 h1 h2 h3 _x25 _x29 _x39 _x37
  have h10 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h9)
  have h11 : ¬ p false 5 6 := fun t => c20252 h h10 h8 _x1 t h2 _x29 _x39 _x37
  have h12 : p true 5 6 := Classical.byContradiction (fun t => c21 h h11 t)
  have h13 : ¬ p true 0 1 := fun t => c515 h h4 t h6 _x37 h2 h12
  have h14 : ¬ p true 1 6 := fun t => c577 h _x25 h3 h2 h12 t h6
  have h15 : p true 2 6 := Classical.byContradiction (fun t => c1200 h h13 _x29 h0 h14 h1 h7 h5 t)
  have h16 : p true 2 5 := Classical.byContradiction (fun t => c1201 h h13 _x29 h0 h14 h1 h7 h5 t)
  exact c719 h h4 _x25 _x37 h2 h16 h15
theorem c20261 (_x33 : ¬ p true 2 3) (_x42 : ¬ p true 5 6) (_x40 : ¬ p true 4 5) (_x22 : p true 0 1) (_x23 : ¬ p true 0 2) (_x38 : p true 3 5) (_x25 : p true 0 4) (_x8 : p false 1 3) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 1 5 := fun t => c19482 h t
  have h2 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h3 : ¬ p true 2 4 := fun t => c20194 h t _x39 _x37
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h3)
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h6 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h7 : ¬ p false 4 6 := fun t => c792 h h0 _x8 h6 h4 t h2
  have h8 : p true 4 6 := Classical.byContradiction (fun t => c20 h h7 t)
  have h9 : ¬ p true 0 5 := fun t => c523 h t _x22 h5 h8 _x39 _x38
  have h10 : p true 2 6 := Classical.byContradiction (fun t => c1544 h _x23 _x33 h3 t h9 h1 _x40 _x42)
  have h11 : p true 1 2 := Classical.byContradiction (fun t => c1559 h _x23 t _x33 h3 h9 h1 _x40 _x42)
  exact c151 h _x25 _x22 h11 h10 _x39 _x37
theorem c20262 (_x17 : ¬ p false 3 5) (_x3 : ¬ p false 0 3) (_x25 : p true 0 4) (_x29 : ¬ p true 1 3) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c20241 h t _x29 _x39 _x37)
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h5 : ¬ p true 2 4 := fun t => c20194 h t _x39 _x37
  have h6 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h5)
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h8 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h9 : ¬ p true 0 2 := fun t => c20254 h t _x17 _x3 _x25 _x29 _x39 _x37
  have h10 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h9)
  have h11 : ¬ p false 0 1 := fun t => c20260 h t _x17 _x3 _x25 _x29 _x39 _x37
  have h12 : p true 0 1 := Classical.byContradiction (fun t => c1 h h11 t)
  have h13 : ¬ p false 0 4 := fun t => c17144 h t h4 h11
  have h14 : ¬ p true 4 5 := fun t => c519 h h3 h12 h7 t h8 _x39
  have h15 : ¬ p true 5 6 := fun t => c515 h h3 h12 h7 _x37 h8 t
  have h16 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h14)
  have h17 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h15)
  have h18 : ¬ p false 3 6 := fun t => c18988 h t h17 h16 h6 h4
  have h19 : p true 2 3 := Classical.byContradiction (fun t => c20261 h t h15 h14 h12 h9 h8 _x25 h4 _x39 _x37)
  have h20 : ¬ p true 1 2 := fun t => c251 h h3 _x25 h7 t h19 _x39
  have h21 : ¬ p true 2 6 := fun t => c171 h h3 h12 h7 _x37 h19 t
  have h22 : ¬ p true 1 6 := fun t => c20256 h t h14 h19 h20 h9 h8 h2 _x25 h3 _x39 _x37
  have h23 : ¬ p false 0 6 := fun t => c20200 h h16 h19 h17 h2 h8 h9 t h5 h7 _x39
  have h24 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h21)
  have h25 : p true 0 5 := Classical.byContradiction (fun t => c1549 h h9 h20 h5 h21 t h0 h14 h15)
  have h26 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h22)
  have h27 : ¬ p false 3 4 := fun t => c804 h h1 h4 t h6 h24 h17
  have h28 : ¬ p true 4 6 := fun t => c523 h h25 h12 h7 t _x39 h8
  have h29 : ¬ p false 2 3 := fun t => c790 h h26 h4 t h6 h16 h17
  have h30 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h28)
  have h31 : p false 0 5 := Classical.byContradiction (fun t => c967 h h11 h13 t h23 h29 h27 _x17 h18)
  exact c448 h h31 h10 h6 h30 h26 h1
theorem c20263 (_x38 : p true 3 5) (_x33 : p true 2 3) (_x22 : p true 0 1) (_x17 : p false 3 5) (_x24 : p true 0 3) (_x29 : ¬ p true 1 3) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c20241 h t _x29 _x39 _x37)
  have h3 : ¬ p true 2 6 := fun t => c171 h h2 _x22 h1 _x37 _x33 t
  have h4 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h3)
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h6 : ¬ p true 4 5 := fun t => c519 h h2 _x22 h1 t _x38 _x39
  have h7 : ¬ p true 5 6 := fun t => c515 h h2 _x22 h1 _x37 _x38 t
  have h8 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h6)
  have h9 : ¬ p false 4 6 := fun t => c19024 h t h4 _x17 h8 h5
  have h10 : p true 4 6 := Classical.byContradiction (fun t => c20 h h9 t)
  have h11 : ¬ p true 0 5 := fun t => c523 h t _x22 h1 h10 _x39 _x38
  exact c16852 h _x33 h11 h0 h10 _x24 h6 _x39 h3 h7 h1 h2 _x22
theorem c20264 (_x40 : ¬ p true 4 5) (_x38 : ¬ p true 3 5) (_x36 : ¬ p true 2 6) (_x28 : ¬ p true 1 2) (_x33 : p true 2 3) (_x22 : p true 0 1) (_x17 : p false 3 5) (_x8 : p false 1 3) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h2 : ¬ p true 2 4 := fun t => c20194 h t _x39 _x37
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h5 : ¬ p false 4 6 := fun t => c19024 h t h1 _x17 h4 _x8
  have h6 : p true 4 6 := Classical.byContradiction (fun t => c20 h h5 t)
  have h7 : ¬ p true 0 2 := fun t => c177 h t _x22 h3 h6 _x39 _x33
  have h8 : p true 0 5 := Classical.byContradiction (fun t => c1551 h h7 _x28 h2 _x36 t h0 _x38 _x40)
  have h9 : p true 5 6 := Classical.byContradiction (fun t => c1547 h h7 _x28 h2 _x36 h0 _x38 _x40 t)
  exact c517 h h8 _x22 h3 _x37 _x39 h9
theorem c20265 (_x33 : p true 2 3) (_x1 : ¬ p false 0 1) (_x3 : ¬ p false 0 3) (_x25 : p true 0 4) (_x29 : ¬ p true 1 3) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c20262 h t _x3 _x25 _x29 _x39 _x37)
  have h4 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h5 : p true 0 6 := Classical.byContradiction (fun t => c20241 h t _x29 _x39 _x37)
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h7 : ¬ p true 2 4 := fun t => c20194 h t _x39 _x37
  have h8 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h7)
  have h9 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h10 : ¬ p true 1 2 := fun t => c251 h h5 _x25 h9 t _x33 _x39
  have h11 : ¬ p true 2 6 := fun t => c171 h h5 h2 h9 _x37 _x33 t
  have h12 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h11)
  have h13 : ¬ p true 3 5 := fun t => c20263 h t _x33 h2 h3 h4 _x29 _x39 _x37
  have h14 : p true 4 5 := Classical.byContradiction (fun t => c20264 h t h13 h11 h10 _x33 h2 h3 h6 _x39 _x37)
  have h15 : ¬ p true 2 5 := fun t => c723 h h5 _x25 h14 t _x33 _x39
  have h16 : ¬ p true 5 6 := fun t => c521 h h4 h2 h9 h14 t _x39
  have h17 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h15)
  have h18 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h16)
  have h19 : ¬ p false 4 6 := fun t => c18980 h t h18 h6 h8 h3
  have h20 : p true 4 6 := Classical.byContradiction (fun t => c20 h h19 t)
  have h21 : ¬ p true 0 2 := fun t => c177 h t h2 h9 h20 _x39 _x33
  have h22 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h21)
  have h23 : p true 0 5 := Classical.byContradiction (fun t => c1550 h h21 h10 h7 h11 t h0 h13 h16)
  have h24 : ¬ p true 1 6 := fun t => c579 h h23 h4 _x39 t h9 h14
  have h25 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h24)
  have h26 : ¬ p false 4 5 := fun t => c814 h h25 h6 h3 t h8 h12
  exact c15196 h h8 h25 h1 h18 h17 h26 _x1 h22 h12 _x3 h5 h9 h6
theorem c20266 (_x2 : p false 0 2) (_x11 : p false 1 6) (_x15 : p false 2 6) (_x21 : p false 5 6) (_x12 : p false 2 3) (_x1 : ¬ p false 0 1) (_x17 : p false 3 5) (_x3 : ¬ p false 0 3) (_x8 : p false 1 3) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 2 4 := fun t => c20194 h t _x39 _x37
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h0)
  have h2 : ¬ p false 4 5 := fun t => c814 h _x11 _x8 _x17 t h1 _x15
  have h3 : ¬ p false 4 6 := fun t => c18980 h t _x21 _x8 h1 _x17
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h5 : ¬ p false 0 6 := fun t => c20114 h _x17 _x8 _x15 _x2 h4 t _x39 _x37
  exact c17323 h _x12 _x11 _x3 h1 _x21 _x17 _x2 h2 h3 h5 _x8 _x1
theorem c20267 (_x11 : p false 1 6) (_x15 : p false 2 6) (_x21 : p false 5 6) (_x12 : p false 2 3) (_x1 : ¬ p false 0 1) (_x17 : p false 3 5) (_x3 : ¬ p false 0 3) (_x8 : p false 1 3) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 2 4 := fun t => c20194 h t _x39 _x37
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h1)
  have h3 : ¬ p false 3 4 := fun t => c804 h h0 _x8 t h2 _x15 _x21
  have h4 : ¬ p false 1 4 := fun t => c816 h t _x8 _x17 _x21 _x15 h2
  have h5 : ¬ p false 4 6 := fun t => c18980 h t _x21 _x8 h2 _x17
  have h6 : ¬ p false 4 5 := fun t => c814 h _x11 _x8 _x17 t h2 _x15
  have h7 : ¬ p false 0 2 := fun t => c20266 h t _x11 _x15 _x21 _x12 _x1 _x17 _x3 _x8 _x39 _x37
  have h8 : p true 0 2 := Classical.byContradiction (fun t => c2 h h7 t)
  have h9 : p false 0 6 := Classical.byContradiction (fun t => c1028 h _x1 h7 _x3 t h4 h3 h6 h5)
  exact c20207 h _x1 _x17 h6 _x21 _x3 h8 h9 _x8 _x39 _x37
theorem c20268 (_x36 : ¬ p true 2 6) (_x40 : p true 4 5) (_x38 : ¬ p true 3 5) (_x33 : ¬ p true 2 3) (_x1 : ¬ p false 0 1) (_x17 : p false 3 5) (_x3 : ¬ p false 0 3) (_x25 : p true 0 4) (_x8 : p false 1 3) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : ¬ p true 2 4 := fun t => c20194 h t _x39 _x37
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h1)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h4 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h5 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h6 : ¬ p true 5 6 := fun t => c521 h h5 h3 h4 _x40 t _x39
  have h7 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h6)
  have h8 : ¬ p false 4 6 := fun t => c18980 h t h7 _x8 h2 _x17
  have h9 : p true 4 6 := Classical.byContradiction (fun t => c20 h h8 t)
  have h10 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h11 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h12 : ¬ p false 1 6 := fun t => c20267 h t h11 h7 h10 _x1 _x17 _x3 _x8 _x39 _x37
  have h13 : p true 1 6 := Classical.byContradiction (fun t => c11 h h12 t)
  have h14 : ¬ p true 0 5 := fun t => c539 h t h3 h13 _x39 _x37 _x40
  have h15 : ¬ p true 1 2 := fun t => c10846 h h6 _x39 h5 _x25 _x37 _x36 h13 t h3 h9 h1 h14
  exact c1540 h h15 _x33 h1 _x36 h14 h0 _x38 h6
theorem c20269 (_x40 : p true 4 5) (_x38 : ¬ p true 3 5) (_x1 : ¬ p false 0 1) (_x3 : ¬ p false 0 3) (_x25 : p true 0 4) (_x29 : ¬ p true 1 3) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : ¬ p true 2 3 := fun t => c20265 h t _x1 _x3 _x25 _x29 _x39 _x37
  have h2 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h1)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c20262 h t _x3 _x25 _x29 _x39 _x37)
  have h5 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h6 : p true 0 6 := Classical.byContradiction (fun t => c20241 h t _x29 _x39 _x37)
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h8 : ¬ p true 2 4 := fun t => c20194 h t _x39 _x37
  have h9 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h8)
  have h10 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h11 : ¬ p true 5 6 := fun t => c521 h h5 h3 h10 _x40 t _x39
  have h12 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h11)
  have h13 : p true 2 6 := Classical.byContradiction (fun t => c20268 h t _x40 _x38 h1 _x1 h4 _x3 _x25 h7 _x39 _x37)
  have h14 : ¬ p true 0 2 := fun t => c173 h t h3 h10 _x37 _x39 h13
  have h15 : ¬ p true 2 5 := fun t => c399 h h6 h3 h10 _x40 t h13
  have h16 : ¬ p true 1 2 := fun t => c151 h _x25 h3 t h13 _x39 _x37
  have h17 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h14)
  have h18 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h15)
  have h19 : p true 0 5 := Classical.byContradiction (fun t => c1560 h h14 h16 h1 h8 t h0 _x38 h11)
  have h20 : ¬ p false 0 6 := fun t => c18976 h h12 t h4 h17 h7
  have h21 : p false 4 5 := Classical.byContradiction (fun t => c20025 h h19 h17 h2 _x1 h7 t h18 h6 _x39 _x37)
  have h22 : ¬ p true 1 6 := fun t => c579 h h19 h5 _x39 t h10 _x40
  have h23 : p false 2 6 := Classical.byContradiction (fun t => c17382 h _x40 h17 t h20 h7 _x1)
  have h24 : ¬ p false 1 6 := fun t => c814 h t h7 h4 h21 h9 h23
  exact c11 h h24 h22
theorem c20270 (_x36 : p true 2 6) (_x40 : ¬ p true 4 5) (_x38 : ¬ p true 3 5) (_x33 : ¬ p true 2 3) (_x22 : p true 0 1) (_x25 : p true 0 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : ¬ p true 2 4 := fun t => c20194 h t _x39 _x37
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h3 : ¬ p true 0 2 := fun t => c173 h t _x22 h2 _x37 _x39 _x36
  have h4 : ¬ p true 1 2 := fun t => c151 h _x25 _x22 t _x36 _x39 _x37
  have h5 : p true 5 6 := Classical.byContradiction (fun t => c1557 h h3 h4 _x33 h1 h0 _x38 _x40 t)
  have h6 : p true 0 5 := Classical.byContradiction (fun t => c1561 h h3 h4 _x33 h1 t h0 _x38 _x40)
  exact c517 h h6 _x22 h2 _x37 _x39 h5
theorem c20271 (_x26 : ¬ p true 0 5) (_x41 : p true 4 6) (_x36 : ¬ p true 2 6) (_x40 : ¬ p true 4 5) (_x38 : ¬ p true 3 5) (_x33 : ¬ p true 2 3) (_x24 : p true 0 3) (_x34 : ¬ p true 2 4) (_x30 : p true 1 4) (_x39 : p true 3 6) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c1541 h t _x33 _x34 _x36 _x26 h0 _x38 _x40)
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c1546 h t _x33 _x34 _x36 _x26 h0 _x38 _x40)
  exact c197 h _x24 h2 h1 _x30 _x41 _x39
theorem c20272 (_x38 : ¬ p true 3 5) (_x1 : ¬ p false 0 1) (_x3 : ¬ p false 0 3) (_x25 : p true 0 4) (_x29 : ¬ p true 1 3) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 1 5 := fun t => c19482 h t
  have h2 : ¬ p true 2 3 := fun t => c20265 h t _x1 _x3 _x25 _x29 _x39 _x37
  have h3 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h2)
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h5 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h6 : p true 0 6 := Classical.byContradiction (fun t => c20241 h t _x29 _x39 _x37)
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h8 : ¬ p true 2 4 := fun t => c20194 h t _x39 _x37
  have h9 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h10 : ¬ p true 4 5 := fun t => c20269 h t _x38 _x1 _x3 _x25 _x29 _x39 _x37
  have h11 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h10)
  have h12 : ¬ p true 2 6 := fun t => c20270 h t h10 _x38 h2 h4 _x25 _x39 _x37
  have h13 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h12)
  have h14 : ¬ p false 4 6 := fun t => c798 h h0 h7 h3 h13 t h11
  have h15 : p true 4 6 := Classical.byContradiction (fun t => c20 h h14 t)
  have h16 : p true 0 5 := Classical.byContradiction (fun t => c20271 h t h15 h12 h10 _x38 h2 h5 h8 h9 _x39)
  have h17 : ¬ p true 5 6 := fun t => c517 h h16 h4 h9 _x37 _x39 t
  have h18 : p true 0 2 := Classical.byContradiction (fun t => c1542 h t h2 h8 h12 h1 _x38 h10 h17)
  have h19 : p true 1 2 := Classical.byContradiction (fun t => c1537 h t h2 h8 h12 h1 _x38 h10 h17)
  exact c195 h h6 h18 h19 h9 _x37 _x39
theorem c20273 (_x1 : ¬ p false 0 1) (_x3 : ¬ p false 0 3) (_x25 : p true 0 4) (_x29 : ¬ p true 1 3) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 3 5 := Classical.byContradiction (fun t => c20262 h t _x3 _x25 _x29 _x39 _x37)
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c20241 h t _x29 _x39 _x37)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : ¬ p true 2 4 := fun t => c20194 h t _x39 _x37
  have h5 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h4)
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h8 : ¬ p true 2 3 := fun t => c20265 h t _x1 _x3 _x25 _x29 _x39 _x37
  have h9 : p true 3 5 := Classical.byContradiction (fun t => c20272 h t _x1 _x3 _x25 _x29 _x39 _x37)
  have h10 : ¬ p true 4 5 := fun t => c519 h h2 h7 h6 t h9 _x39
  have h11 : ¬ p true 5 6 := fun t => c515 h h2 h7 h6 _x37 h9 t
  have h12 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h11)
  have h13 : p true 0 2 := Classical.byContradiction (fun t => c20261 h h8 h11 h10 h7 t h9 _x25 h3 _x39 _x37)
  have h14 : ¬ p false 4 6 := fun t => c18980 h t h12 h3 h5 h0
  have h15 : ¬ p true 4 6 := fun t => c20247 h h7 t h13 h9 h1 h2 _x39 _x37
  exact c20 h h14 h15
theorem c20274 (_x38 : p true 3 5) (_x22 : p true 0 1) (_x41 : p true 4 6) (_x42 : ¬ p true 5 6) (_x33 : ¬ p true 2 3) (_x24 : p true 0 3) (_x25 : p true 0 4) (_x29 : ¬ p true 1 3) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c20241 h t _x29 _x39 _x37)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h3 : ¬ p true 4 5 := fun t => c519 h h0 _x22 h2 t _x38 _x39
  have h4 : p true 0 2 := Classical.byContradiction (fun t => c20261 h _x33 _x42 h3 _x22 t _x38 _x25 h1 _x39 _x37)
  exact c20247 h _x22 _x41 h4 _x38 _x24 h0 _x39 _x37
theorem c20275 (_x40 : ¬ p true 4 5) (_x38 : ¬ p true 3 5) (_x22 : p true 0 1) (_x41 : p true 4 6) (_x42 : ¬ p true 5 6) (_x33 : ¬ p true 2 3) (_x24 : p true 0 3) (_x25 : p true 0 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : ¬ p true 2 4 := fun t => c20194 h t _x39 _x37
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h3 : ¬ p true 2 6 := fun t => c20270 h t _x40 _x38 _x33 _x22 _x25 _x39 _x37
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c1537 h t _x33 h1 h3 h0 _x38 _x40 _x42)
  have h5 : p true 0 2 := Classical.byContradiction (fun t => c1542 h t _x33 h1 h3 h0 _x38 _x40 _x42)
  exact c197 h _x24 h5 h4 h2 _x41 _x39
theorem c20276 (_x23 : p true 0 2) (_x40 : p true 4 5) (_x38 : ¬ p true 3 5) (_x22 : p true 0 1) (_x42 : ¬ p true 5 6) (_x33 : ¬ p true 2 3) (_x1 : p false 0 1) (_x17 : p false 3 5) (_x3 : ¬ p false 0 3) (_x29 : ¬ p true 1 3) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h3 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h4 : ¬ p false 0 6 := fun t => c18975 h t h3 h2 _x17 _x1
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h6 : ¬ p true 2 4 := fun t => c20194 h t _x39 _x37
  have h7 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h6)
  have h8 : ¬ p false 4 6 := fun t => c18980 h t h3 h5 h7 _x17
  have h9 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h10 : p true 0 6 := Classical.byContradiction (fun t => c20241 h t _x29 _x39 _x37)
  have h11 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h12 : ¬ p true 1 2 := fun t => c195 h h10 _x23 t h11 _x37 _x39
  have h13 : ¬ p true 2 6 := fun t => c173 h _x23 _x22 h11 _x37 _x39 t
  have h14 : p true 0 5 := Classical.byContradiction (fun t => c1540 h h12 _x33 h6 h13 t h0 _x38 _x42)
  have h15 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h13)
  have h16 : ¬ p true 1 6 := fun t => c579 h h14 h9 _x39 t h11 _x40
  have h17 : ¬ p false 0 5 := fun t => c276 h t _x1 h5 h2 h15 h3
  have h18 : ¬ p false 1 4 := fun t => c816 h t h5 _x17 h3 h15 h7
  have h19 : ¬ p false 3 4 := fun t => c804 h h1 h5 t h7 h15 h3
  have h20 : ¬ p false 0 2 := fun t => c280 h t _x1 h5 _x17 h3 h15
  have h21 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h16)
  have h22 : p false 4 5 := Classical.byContradiction (fun t => c1013 h h20 _x3 h17 h4 h18 h19 t h8)
  exact c814 h h21 h5 _x17 h22 h7 h15
theorem c20277 (_x22 : p true 0 1) (_x42 : ¬ p true 5 6) (_x33 : ¬ p true 2 3) (_x3 : ¬ p false 0 3) (_x25 : p true 0 4) (_x29 : ¬ p true 1 3) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c20262 h t _x3 _x25 _x29 _x39 _x37)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : ¬ p true 2 4 := fun t => c20194 h t _x39 _x37
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h3)
  have h5 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h6 : ¬ p false 4 6 := fun t => c18980 h t h5 h2 h4 h1
  have h7 : p true 4 6 := Classical.byContradiction (fun t => c20 h h6 t)
  have h8 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h9 : p false 0 1 := Classical.byContradiction (fun t => c20273 h t _x3 _x25 _x29 _x39 _x37)
  have h10 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h11 : p true 0 6 := Classical.byContradiction (fun t => c20241 h t _x29 _x39 _x37)
  have h12 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h13 : ¬ p true 3 5 := fun t => c20274 h t _x22 h7 _x42 _x33 h10 _x25 _x29 _x39 _x37
  have h14 : p true 4 5 := Classical.byContradiction (fun t => c20275 h t h13 _x22 h7 _x42 _x33 h10 _x25 _x39 _x37)
  have h15 : ¬ p true 0 2 := fun t => c20276 h t h14 h13 _x22 _x42 _x33 h9 h1 _x3 _x29 _x39 _x37
  have h16 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h15)
  have h17 : ¬ p true 1 2 := fun t => c15231 h h14 h9 h16 h10 h11 h12 _x37 _x29 t
  have h18 : ¬ p false 1 6 := fun t => c308 h h16 h9 t h5 h1 h8
  have h19 : p true 0 5 := Classical.byContradiction (fun t => c1560 h h15 h17 _x33 h3 t h0 h13 _x42)
  have h20 : p true 1 6 := Classical.byContradiction (fun t => c11 h h18 t)
  exact c579 h h19 h10 _x39 h20 h12 h14
theorem c20278 (_x23 : ¬ p true 0 2) (_x40 : p true 4 5) (_x38 : ¬ p true 3 5) (_x42 : ¬ p true 5 6) (_x33 : ¬ p true 2 3) (_x1 : p false 0 1) (_x17 : p false 3 5) (_x24 : p true 0 3) (_x29 : ¬ p true 1 3) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h2 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c20241 h t _x29 _x39 _x37)
  have h4 : ¬ p true 2 4 := fun t => c20194 h t _x39 _x37
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h6 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h7 : ¬ p true 1 2 := fun t => c15231 h _x40 _x1 h6 _x24 h3 h5 _x37 _x29 t
  have h8 : ¬ p false 1 6 := fun t => c308 h h6 _x1 t h1 _x17 h2
  have h9 : p true 0 5 := Classical.byContradiction (fun t => c1560 h _x23 h7 _x33 h4 t h0 _x38 _x42)
  have h10 : p true 1 6 := Classical.byContradiction (fun t => c11 h h8 t)
  exact c579 h h9 _x24 _x39 h10 h5 _x40
theorem c20279 (_x26 : p true 0 5) (_x23 : p true 0 2) (_x40 : p true 4 5) (_x22 : ¬ p true 0 1) (_x33 : ¬ p true 2 3) (_x24 : p true 0 3) (_x29 : ¬ p true 1 3) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c20241 h t _x29 _x39 _x37)
  have h2 : ¬ p true 2 5 := fun t => c651 h h1 _x23 t _x40 _x37 _x39
  have h3 : ¬ p true 2 4 := fun t => c20194 h t _x39 _x37
  have h4 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h5 : ¬ p true 2 6 := fun t => c659 h _x26 _x23 t _x39 _x37 _x40
  have h6 : ¬ p true 1 6 := fun t => c579 h _x26 _x24 _x39 t h4 _x40
  exact c1197 h _x22 _x29 h0 h6 _x33 h3 h2 h5
theorem c20280 (_x40 : p true 4 5) (_x38 : ¬ p true 3 5) (_x22 : ¬ p true 0 1) (_x42 : ¬ p true 5 6) (_x33 : ¬ p true 2 3) (_x1 : p false 0 1) (_x17 : p false 3 5) (_x24 : p true 0 3) (_x29 : ¬ p true 1 3) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c20241 h t _x29 _x39 _x37)
  have h2 : ¬ p true 2 4 := fun t => c20194 h t _x39 _x37
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h4 : p true 0 2 := Classical.byContradiction (fun t => c20278 h t _x40 _x38 _x42 _x33 _x1 _x17 _x24 _x29 _x39 _x37)
  have h5 : ¬ p true 1 2 := fun t => c195 h h1 h4 t h3 _x37 _x39
  have h6 : ¬ p true 2 5 := fun t => c651 h h1 h4 t _x40 _x37 _x39
  have h7 : ¬ p true 0 5 := fun t => c20279 h t h4 _x40 _x22 _x33 _x24 _x29 _x39 _x37
  have h8 : p true 1 6 := Classical.byContradiction (fun t => c1355 h _x22 h5 _x29 t h7 h6 _x38 _x42)
  have h9 : p true 2 6 := Classical.byContradiction (fun t => c1540 h h5 _x33 h2 t h7 h0 _x38 _x42)
  exact c221 h _x24 h4 h9 h8 h3 _x37
theorem c20281 (_x38 : ¬ p true 3 5) (_x22 : ¬ p true 0 1) (_x42 : ¬ p true 5 6) (_x33 : ¬ p true 2 3) (_x1 : p false 0 1) (_x17 : p false 3 5) (_x24 : p true 0 3) (_x29 : ¬ p true 1 3) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h2 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c20241 h t _x29 _x39 _x37)
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h5 : ¬ p true 2 4 := fun t => c20194 h t _x39 _x37
  have h6 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h5)
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h8 : ¬ p true 4 5 := fun t => c20280 h t _x38 _x22 _x42 _x33 _x1 _x17 _x24 _x29 _x39 _x37
  have h9 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h8)
  have h10 : ¬ p false 0 2 := fun t => c44 h t _x1 h4 _x17 h9 h6
  have h11 : ¬ p false 1 6 := fun t => c790 h t h4 h2 h6 h9 h1
  have h12 : p true 0 2 := Classical.byContradiction (fun t => c2 h h10 t)
  have h13 : p true 1 6 := Classical.byContradiction (fun t => c11 h h11 t)
  have h14 : ¬ p true 1 2 := fun t => c195 h h3 h12 t h7 _x37 _x39
  have h15 : ¬ p true 2 6 := fun t => c221 h _x24 h12 t h13 h7 _x37
  exact c1537 h h14 _x33 h5 h15 h0 _x38 h8 _x42
theorem c20282 (_x42 : ¬ p true 5 6) (_x33 : ¬ p true 2 3) (_x3 : ¬ p false 0 3) (_x25 : p true 0 4) (_x29 : ¬ p true 1 3) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c20273 h t _x3 _x25 _x29 _x39 _x37)
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c20262 h t _x3 _x25 _x29 _x39 _x37)
  have h4 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h5 : p true 0 6 := Classical.byContradiction (fun t => c20241 h t _x29 _x39 _x37)
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h7 : ¬ p true 2 4 := fun t => c20194 h t _x39 _x37
  have h8 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h7)
  have h9 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h10 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h11 : ¬ p false 4 6 := fun t => c18980 h t h10 h6 h8 h3
  have h12 : p true 4 6 := Classical.byContradiction (fun t => c20 h h11 t)
  have h13 : ¬ p true 0 1 := fun t => c20277 h t _x42 _x33 _x3 _x25 _x29 _x39 _x37
  have h14 : p true 3 5 := Classical.byContradiction (fun t => c20281 h t h13 _x42 _x33 h2 h3 h4 _x29 _x39 _x37)
  have h15 : ¬ p false 4 5 := fun t => c20252 h t h1 h2 h10 h14 _x29 _x39 _x37
  have h16 : p true 4 5 := Classical.byContradiction (fun t => c19 h h15 t)
  have h17 : ¬ p true 1 6 := fun t => c575 h h5 h4 h14 h16 h9 t
  have h18 : p true 0 2 := Classical.byContradiction (fun t => c20259 h h16 _x33 t h14 h4 _x25 _x29 _x39 _x37)
  have h19 : ¬ p true 2 5 := fun t => c647 h h5 h18 t h14 _x37 h12
  have h20 : ¬ p true 2 6 := fun t => c661 h _x25 h18 t _x39 h14 h16
  exact c1197 h h13 _x29 h0 h17 _x33 h7 h19 h20
theorem c20284 (_x19 : p false 4 5) (_x42 : p true 5 6) (_x12 : p false 2 3) (_x1 : p false 0 1) (_x17 : p false 3 5) (_x3 : ¬ p false 0 3) (_x25 : p true 0 4) (_x8 : p false 1 3) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 2 4 := fun t => c20194 h t _x39 _x37
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h1)
  have h3 : ¬ p false 0 4 := fun t => c62 h t _x1 h0 _x17 _x12 h2
  have h4 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h6 : ¬ p false 0 2 := fun t => c44 h t _x1 _x8 _x17 _x19 h2
  have h7 : ¬ p false 0 5 := fun t => c34 h t _x1 _x8 _x12 h2 _x19
  have h8 : p true 0 2 := Classical.byContradiction (fun t => c2 h h6 t)
  have h9 : p true 0 5 := Classical.byContradiction (fun t => c5 h h7 t)
  have h10 : ¬ p true 2 5 := fun t => c655 h _x25 h8 t _x42 _x39 _x37
  have h11 : ¬ p true 1 6 := fun t => c565 h h9 h4 _x37 h5 t _x42
  have h12 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h10)
  have h13 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h11)
  have h14 : ¬ p false 4 6 := fun t => c810 h h13 _x8 _x17 h12 h2 t
  have h15 : ¬ p false 5 6 := fun t => c790 h h13 _x8 _x12 h2 _x19 t
  have h16 : ¬ p false 2 6 := fun t => c814 h h13 _x8 _x17 _x19 h2 t
  have h17 : ¬ p false 3 6 := fun t => c18955 h t h2 _x19 h13 _x17
  exact c1112 h h6 _x3 h3 h7 h16 h17 h14 h15
theorem c20285 (_x23 : p true 0 2) (_x32 : ¬ p true 1 6) (_x40 : p true 4 5) (_x42 : p true 5 6) (_x33 : ¬ p true 2 3) (_x24 : p true 0 3) (_x29 : ¬ p true 1 3) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h2 : ¬ p true 0 1 := fun t => c521 h _x24 t h1 _x40 _x42 _x39
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c20241 h t _x29 _x39 _x37)
  have h4 : ¬ p true 2 4 := fun t => c20194 h t _x39 _x37
  have h5 : ¬ p true 2 5 := fun t => c651 h h3 _x23 t _x40 _x37 _x39
  have h6 : ¬ p true 2 6 := fun t => c669 h _x24 _x23 t _x42 _x40 _x37
  exact c1197 h h2 _x29 h0 _x32 _x33 h4 h5 h6
theorem c20286 (_x32 : ¬ p true 1 6) (_x40 : p true 4 5) (_x42 : p true 5 6) (_x33 : ¬ p true 2 3) (_x24 : p true 0 3) (_x29 : ¬ p true 1 3) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h2 : ¬ p true 0 1 := fun t => c521 h _x24 t h1 _x40 _x42 _x39
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c20241 h t _x29 _x39 _x37)
  have h4 : ¬ p true 2 4 := fun t => c20194 h t _x39 _x37
  have h5 : ¬ p true 0 2 := fun t => c20285 h t _x32 _x40 _x42 _x33 _x24 _x29 _x39 _x37
  have h6 : p true 2 6 := Classical.byContradiction (fun t => c1200 h h2 _x29 h0 _x32 h5 _x33 h4 t)
  have h7 : p true 2 5 := Classical.byContradiction (fun t => c1201 h h2 _x29 h0 _x32 h5 _x33 h4 t)
  exact c687 h h3 _x24 _x37 _x40 h7 h6
theorem c20287 (_x15 : p false 2 6) (_x2 : p false 0 2) (_x5 : p false 0 5) (_x19 : ¬ p false 4 5) (_x12 : p false 2 3) (_x1 : p false 0 1) (_x17 : p false 3 5) (_x8 : p false 1 3) (_x13 : p false 2 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 0 4 := fun t => c62 h t _x1 h0 _x17 _x12 _x13
  have h2 : ¬ p false 5 6 := fun t => c276 h _x5 _x1 _x8 _x12 _x15 t
  have h3 : ¬ p false 0 6 := fun t => c290 h t _x1 h0 _x17 _x12 _x15
  have h4 : ¬ p false 3 6 := fun t => c292 h _x2 _x1 h0 _x17 t _x15
  have h5 : ¬ p false 1 6 := fun t => c298 h _x5 _x1 t _x15 _x12 _x17
  exact c20013 h _x13 h5 _x5 _x12 h4 h3 h2 _x17 _x1 h1 _x19
theorem c20288 (_x2 : p false 0 2) (_x5 : p false 0 5) (_x19 : ¬ p false 4 5) (_x12 : p false 2 3) (_x1 : p false 0 1) (_x17 : p false 3 5) (_x24 : p true 0 3) (_x27 : p true 0 6) (_x8 : p false 1 3) (_x13 : p false 2 4) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h2 : ¬ p false 0 4 := fun t => c62 h t _x1 h0 _x17 _x12 _x13
  have h3 : ¬ p false 2 6 := fun t => c20287 h t _x2 _x5 _x19 _x12 _x1 _x17 _x8 _x13
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c15 h h3 t)
  have h5 : ¬ p true 2 5 := fun t => c687 h _x27 _x24 _x37 h1 t h4
  have h6 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h5)
  have h7 : p false 5 6 := Classical.byContradiction (fun t => c20010 h t _x12 h6 _x5 h3 _x2 _x17 _x1 _x8 h2 _x19)
  have h8 : ¬ p false 1 6 := fun t => c308 h _x2 _x1 t h7 _x17 _x12
  exact c20001 h _x13 _x12 h8 h7 _x5 h3 _x2 _x17 _x1 _x8 h2 _x19
theorem c20289 (_x33 : ¬ p true 2 3) (_x3 : ¬ p false 0 3) (_x25 : p true 0 4) (_x29 : ¬ p true 1 3) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c20273 h t _x3 _x25 _x29 _x39 _x37)
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c20262 h t _x3 _x25 _x29 _x39 _x37)
  have h3 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c20241 h t _x29 _x39 _x37)
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h6 : ¬ p true 2 4 := fun t => c20194 h t _x39 _x37
  have h7 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h6)
  have h8 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h9 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h10 : ¬ p false 0 4 := fun t => c62 h t h1 h0 h2 h9 h7
  have h11 : p true 5 6 := Classical.byContradiction (fun t => c20282 h t _x33 _x3 _x25 _x29 _x39 _x37)
  have h12 : ¬ p false 4 5 := fun t => c20284 h t h11 h9 h1 h2 _x3 _x25 h5 _x39 _x37
  have h13 : p true 4 5 := Classical.byContradiction (fun t => c19 h h12 t)
  have h14 : p true 1 6 := Classical.byContradiction (fun t => c20286 h t h13 h11 _x33 h3 _x29 _x39 _x37)
  have h15 : ¬ p true 0 5 := fun t => c579 h t h3 _x39 h14 h8 h13
  have h16 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h15)
  have h17 : ¬ p false 0 2 := fun t => c20288 h t h16 h12 h9 h1 h2 h3 h4 h5 h7 _x37
  have h18 : p true 0 2 := Classical.byContradiction (fun t => c2 h h17 t)
  have h19 : ¬ p true 2 5 := fun t => c651 h h4 h18 t h13 _x37 _x39
  have h20 : ¬ p true 2 6 := fun t => c669 h h3 h18 t h11 h13 _x37
  have h21 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h19)
  have h22 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h20)
  have h23 : ¬ p false 0 6 := fun t => c20216 h _x3 h19 h18 h21 t _x29 _x39 _x37
  have h24 : ¬ p false 5 6 := fun t => c276 h h16 h1 h5 h9 h22 t
  have h25 : ¬ p false 3 6 := fun t => c282 h h16 h1 h5 t h22 h21
  have h26 : ¬ p false 1 6 := fun t => c298 h h16 h1 t h22 h9 h2
  exact c20013 h h7 h26 h16 h9 h25 h23 h24 h2 h1 h10 h12
theorem c20290 (_x19 : ¬ p false 4 5) (_x42 : p true 5 6) (_x3 : ¬ p false 0 3) (_x25 : p true 0 4) (_x29 : ¬ p true 1 3) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c20262 h t _x3 _x25 _x29 _x39 _x37)
  have h3 : ¬ p true 2 4 := fun t => c20194 h t _x39 _x37
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h3)
  have h5 : p false 0 1 := Classical.byContradiction (fun t => c20273 h t _x3 _x25 _x29 _x39 _x37)
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h7 : p true 2 3 := Classical.byContradiction (fun t => c20289 h t _x3 _x25 _x29 _x39 _x37)
  have h8 : p true 0 6 := Classical.byContradiction (fun t => c20241 h t _x29 _x39 _x37)
  have h9 : ¬ p true 2 5 := fun t => c715 h h8 _x25 _x37 h7 t _x42
  have h10 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h9)
  have h11 : ¬ p false 0 4 := fun t => c42 h t h5 h6 h2 h10 h4
  have h12 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h13 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h14 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h15 : ¬ p true 0 1 := fun t => c521 h h12 t h13 h14 _x42 _x39
  have h16 : ¬ p true 0 2 := fun t => c623 h h8 t h7 _x37 h14 _x42
  have h17 : ¬ p true 2 6 := fun t => c681 h _x25 h12 h7 t _x42 h14
  have h18 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h16)
  have h19 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h17)
  have h20 : p true 1 6 := Classical.byContradiction (fun t => c1198 h h15 _x29 h0 t h16 h3 h9 h17)
  have h21 : ¬ p false 3 4 := fun t => c64 h h18 h5 h1 h2 t h4
  have h22 : ¬ p false 5 6 := fun t => c280 h h18 h5 h6 h2 t h19
  have h23 : ¬ p true 0 5 := fun t => c579 h t h12 _x39 h20 h13 h14
  have h24 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h23)
  have h25 : ¬ p false 1 4 := fun t => c90 h h24 h18 h4 t h6 h2
  exact c15007 h h19 h21 _x19 h11 h5 h10 h22 h2 h18 h24 h25 h6
theorem c20291 (_x42 : p true 5 6) (_x3 : ¬ p false 0 3) (_x25 : p true 0 4) (_x29 : ¬ p true 1 3) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c20241 h t _x29 _x39 _x37)
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c20289 h t _x3 _x25 _x29 _x39 _x37)
  have h3 : ¬ p true 1 2 := fun t => c251 h h0 _x25 h1 t h2 _x39
  have h4 : p false 0 1 := Classical.byContradiction (fun t => c20273 h t _x3 _x25 _x29 _x39 _x37)
  have h5 : p false 3 5 := Classical.byContradiction (fun t => c20262 h t _x3 _x25 _x29 _x39 _x37)
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h7 : ¬ p true 2 4 := fun t => c20194 h t _x39 _x37
  have h8 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h7)
  have h9 : ¬ p true 2 5 := fun t => c715 h h0 _x25 _x37 h2 t _x42
  have h10 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h9)
  have h11 : p false 4 5 := Classical.byContradiction (fun t => c20290 h t _x42 _x3 _x25 _x29 _x39 _x37)
  have h12 : ¬ p false 0 2 := fun t => c44 h t h4 h6 h5 h11 h8
  have h13 : p true 0 2 := Classical.byContradiction (fun t => c2 h h12 t)
  have h14 : ¬ p true 1 6 := fun t => c207 h h0 h13 h2 _x37 h1 t
  have h15 : ¬ p true 4 5 := fun t => c623 h h0 h13 h2 _x37 t _x42
  have h16 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h14)
  have h17 : ¬ p false 2 6 := fun t => c814 h h16 h6 h5 h11 h8 t
  have h18 : ¬ p false 4 6 := fun t => c810 h h16 h6 h5 h10 h8 t
  have h19 : p true 2 6 := Classical.byContradiction (fun t => c15 h h17 t)
  have h20 : p true 4 6 := Classical.byContradiction (fun t => c20 h h18 t)
  have h21 : ¬ p true 3 5 := fun t => c667 h _x25 h13 h19 _x42 t _x37
  have h22 : ¬ p true 0 5 := fun t => c717 h t _x25 _x37 h2 h19 _x42
  exact c18882 h h3 h15 _x29 h22 _x39 h2 h14 h9 h21 h20 h13
theorem c20292 (_x40 : ¬ p true 4 5) (_x26 : ¬ p true 0 5) (_x36 : p true 2 6) (_x22 : ¬ p true 0 1) (_x32 : ¬ p true 1 6) (_x42 : ¬ p true 5 6) (_x28 : ¬ p true 1 2) (_x25 : p true 0 4) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x37 : p true 3 4) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c1354 h _x22 _x28 _x29 _x32 _x26 t _x40 _x42)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c1353 h _x22 _x28 _x29 _x32 _x26 t _x40 _x42)
  exact c719 h _x27 _x25 _x37 h1 h0 _x36
theorem c20293 (_x26 : ¬ p true 0 5) (_x19 : p false 4 5) (_x3 : ¬ p false 0 3) (_x25 : p true 0 4) (_x29 : ¬ p true 1 3) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 3 5 := Classical.byContradiction (fun t => c20262 h t _x3 _x25 _x29 _x39 _x37)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : ¬ p true 2 4 := fun t => c20194 h t _x39 _x37
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h2)
  have h4 : p true 2 3 := Classical.byContradiction (fun t => c20289 h t _x3 _x25 _x29 _x39 _x37)
  have h5 : p true 0 6 := Classical.byContradiction (fun t => c20241 h t _x29 _x39 _x37)
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h7 : p false 0 1 := Classical.byContradiction (fun t => c20273 h t _x3 _x25 _x29 _x39 _x37)
  have h8 : ¬ p false 0 2 := fun t => c44 h t h7 h1 h0 _x19 h3
  have h9 : p true 0 2 := Classical.byContradiction (fun t => c2 h h8 t)
  have h10 : ¬ p true 1 6 := fun t => c207 h h5 h9 h4 _x37 h6 t
  have h11 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h10)
  have h12 : ¬ p false 2 6 := fun t => c814 h h11 h1 h0 _x19 h3 t
  have h13 : p true 2 6 := Classical.byContradiction (fun t => c15 h h12 t)
  have h14 : ¬ p true 5 6 := fun t => c20291 h t _x3 _x25 _x29 _x39 _x37
  have h15 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h14)
  have h16 : ¬ p false 4 6 := fun t => c18980 h t h15 h1 h3 h0
  have h17 : p true 4 6 := Classical.byContradiction (fun t => c20 h h16 t)
  have h18 : ¬ p true 0 1 := fun t => c177 h h9 t h6 h17 _x39 h4
  have h19 : ¬ p true 1 2 := fun t => c251 h h5 _x25 h6 t h4 _x39
  have h20 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h21 : p true 4 5 := Classical.byContradiction (fun t => c20292 h t _x26 h13 h18 h10 h14 h19 _x25 h5 _x29 _x37)
  have h22 : ¬ p true 2 5 := fun t => c723 h h5 _x25 h21 t h4 _x39
  exact c18311 h h9 _x26 h22 h10 h20 _x29 h18 h19 h17 _x37 h13 h21
theorem c20294 (_x19 : p false 4 5) (_x3 : ¬ p false 0 3) (_x25 : p true 0 4) (_x29 : ¬ p true 1 3) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 3 5 := Classical.byContradiction (fun t => c20262 h t _x3 _x25 _x29 _x39 _x37)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : ¬ p true 2 4 := fun t => c20194 h t _x39 _x37
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h2)
  have h4 : ¬ p true 5 6 := fun t => c20291 h t _x3 _x25 _x29 _x39 _x37
  have h5 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h4)
  have h6 : ¬ p false 4 6 := fun t => c18980 h t h5 h1 h3 h0
  have h7 : p true 4 6 := Classical.byContradiction (fun t => c20 h h6 t)
  have h8 : p true 0 6 := Classical.byContradiction (fun t => c20241 h t _x29 _x39 _x37)
  have h9 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h10 : p true 2 3 := Classical.byContradiction (fun t => c20289 h t _x3 _x25 _x29 _x39 _x37)
  have h11 : ¬ p true 1 2 := fun t => c251 h h8 _x25 h9 t h10 _x39
  have h12 : p false 0 1 := Classical.byContradiction (fun t => c20273 h t _x3 _x25 _x29 _x39 _x37)
  have h13 : ¬ p false 0 2 := fun t => c44 h t h12 h1 h0 _x19 h3
  have h14 : p true 0 2 := Classical.byContradiction (fun t => c2 h h13 t)
  have h15 : ¬ p true 1 6 := fun t => c207 h h8 h14 h10 _x37 h9 t
  have h16 : ¬ p true 0 1 := fun t => c177 h h14 t h9 h7 _x39 h10
  have h17 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h15)
  have h18 : ¬ p false 2 6 := fun t => c814 h h17 h1 h0 _x19 h3 t
  have h19 : p true 2 6 := Classical.byContradiction (fun t => c15 h h18 t)
  have h20 : p true 0 5 := Classical.byContradiction (fun t => c20293 h t _x19 _x3 _x25 _x29 _x39 _x37)
  have h21 : ¬ p true 4 5 := fun t => c741 h h8 h20 t _x37 h10 h19
  have h22 : ¬ p true 2 5 := fun t => c731 h h8 h20 t h10 _x37 h7
  have h23 : ¬ p true 3 5 := fun t => c727 h h20 _x25 h7 h19 h10 t
  exact c1352 h h16 h11 _x29 h15 h22 h23 h21 h4
theorem c20295 (_x23 : p true 0 2) (_x35 : ¬ p true 2 5) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x42 : ¬ p true 5 6) (_x28 : ¬ p true 1 2) (_x33 : p true 2 3) (_x29 : ¬ p true 1 3) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c20241 h t _x29 _x39 _x37)
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h2 : ¬ p true 1 6 := fun t => c207 h h0 _x23 _x33 _x37 h1 t
  have h3 : ¬ p true 0 1 := fun t => c177 h _x23 t h1 _x41 _x39 _x33
  have h4 : ¬ p true 0 5 := fun t => c631 h t _x23 _x33 _x39 _x41 _x40
  have h5 : ¬ p true 3 5 := fun t => c627 h h0 _x23 _x33 t _x40 _x41
  exact c1355 h h3 _x28 _x29 h2 h4 _x35 h5 _x42
theorem c20296 (_x3 : ¬ p false 0 3) (_x25 : p true 0 4) (_x29 : ¬ p true 1 3) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c20241 h t _x29 _x39 _x37)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : ¬ p true 2 4 := fun t => c20194 h t _x39 _x37
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h2)
  have h4 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h5 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h6 : p false 3 5 := Classical.byContradiction (fun t => c20262 h t _x3 _x25 _x29 _x39 _x37)
  have h7 : p false 0 1 := Classical.byContradiction (fun t => c20273 h t _x3 _x25 _x29 _x39 _x37)
  have h8 : p true 2 3 := Classical.byContradiction (fun t => c20289 h t _x3 _x25 _x29 _x39 _x37)
  have h9 : ¬ p true 1 2 := fun t => c251 h h0 _x25 h4 t h8 _x39
  have h10 : ¬ p true 5 6 := fun t => c20291 h t _x3 _x25 _x29 _x39 _x37
  have h11 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h10)
  have h12 : ¬ p false 4 6 := fun t => c18980 h t h11 h1 h3 h6
  have h13 : p true 4 6 := Classical.byContradiction (fun t => c20 h h12 t)
  have h14 : ¬ p false 4 5 := fun t => c20294 h t _x3 _x25 _x29 _x39 _x37
  have h15 : p true 4 5 := Classical.byContradiction (fun t => c19 h h14 t)
  have h16 : ¬ p true 2 5 := fun t => c723 h h0 _x25 h15 t h8 _x39
  have h17 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h16)
  have h18 : ¬ p true 0 2 := fun t => c20295 h t h16 h15 h13 h10 h9 h8 _x29 _x39 _x37
  have h19 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h18)
  have h20 : ¬ p false 2 6 := fun t => c280 h h19 h7 h1 h6 h11 t
  have h21 : p true 2 6 := Classical.byContradiction (fun t => c15 h h20 t)
  have h22 : ¬ p true 0 1 := fun t => c171 h h0 t h4 _x37 h8 h21
  have h23 : ¬ p true 1 6 := fun t => c241 h _x25 h5 h8 h21 t h4
  exact c18313 h h8 h23 h5 _x29 h22 h0 h9 h7 h1 h17 h6 _x37 h21 h15
theorem c20297 (_x2 : p false 0 2) (_x21 : p false 5 6) (_x33 : p true 2 3) (_x25 : p true 0 4) (_x29 : ¬ p true 1 3) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 0 3 := Classical.byContradiction (fun t => c20296 h t _x25 _x29 _x39 _x37)
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c20241 h t _x29 _x39 _x37)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : ¬ p true 2 4 := fun t => c20194 h t _x39 _x37
  have h5 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h4)
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h7 : ¬ p false 2 6 := fun t => c344 h h1 _x2 t _x21 h0 h3
  have h8 : ¬ p false 4 5 := fun t => c96 h h1 _x2 h5 t h0 h3
  have h9 : ¬ p false 0 4 := fun t => c18026 h t h1 _x2 h3
  have h10 : p true 2 6 := Classical.byContradiction (fun t => c15 h h7 t)
  have h11 : p true 4 5 := Classical.byContradiction (fun t => c19 h h8 t)
  have h12 : ¬ p true 0 1 := fun t => c171 h h2 t h6 _x37 _x33 h10
  have h13 : ¬ p true 3 5 := fun t => c725 h h2 _x25 h11 t _x33 h10
  have h14 : ¬ p true 2 5 := fun t => c723 h h2 _x25 h11 t _x33 _x39
  have h15 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h12)
  have h16 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h13)
  have h17 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h14)
  exact c20000 h h1 _x2 h17 h16 h15 h3 h9 h8
theorem c20298 (_x40 : p true 4 5) (_x42 : ¬ p true 5 6) (_x33 : p true 2 3) (_x25 : p true 0 4) (_x29 : ¬ p true 1 3) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h1 : ¬ p false 0 2 := fun t => c20297 h t h0 _x33 _x25 _x29 _x39 _x37
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h h1 t)
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c20241 h t _x29 _x39 _x37)
  have h4 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h5 : ¬ p true 1 2 := fun t => c251 h h3 _x25 h4 t _x33 _x39
  have h6 : p false 0 3 := Classical.byContradiction (fun t => c20296 h t _x25 _x29 _x39 _x37)
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h8 : ¬ p true 2 4 := fun t => c20194 h t _x39 _x37
  have h9 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h8)
  have h10 : ¬ p true 2 5 := fun t => c723 h h3 _x25 _x40 t _x33 _x39
  have h11 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h10)
  have h12 : ¬ p true 4 6 := fun t => c20295 h h2 h10 _x40 t _x42 h5 _x33 _x29 _x39 _x37
  have h13 : ¬ p false 0 6 := fun t => c18974 h h0 t h11 h7 h6
  have h14 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h12)
  have h15 : ¬ p false 3 5 := fun t => c18980 h h14 h0 h7 h9 t
  exact c20246 h h14 h0 h13 h11 h2 h15 _x29 _x39 _x37
theorem c20299 (_x17 : p false 3 5) (_x19 : p false 4 5) (_x11 : p false 1 6) (_x23 : p true 0 2) (_x3 : p false 0 3) (_x8 : p false 1 3) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 2 4 := fun t => c20194 h t _x39 _x37
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h0)
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h3 : ¬ p false 0 1 := fun t => c19026 h t _x3 _x19 h1 _x17
  have h4 : ¬ p false 2 6 := fun t => c814 h _x11 _x8 _x17 _x19 h1 t
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h h3 t)
  have h6 : p true 2 6 := Classical.byContradiction (fun t => c15 h h4 t)
  exact c173 h _x23 h5 h2 _x37 _x39 h6
theorem c20300 (_x42 : ¬ p true 5 6) (_x33 : p true 2 3) (_x25 : p true 0 4) (_x29 : ¬ p true 1 3) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 0 3 := Classical.byContradiction (fun t => c20296 h t _x25 _x29 _x39 _x37)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c20241 h t _x29 _x39 _x37)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : ¬ p true 2 4 := fun t => c20194 h t _x39 _x37
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h3)
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h6 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h7 : ¬ p false 0 2 := fun t => c20297 h t h6 _x33 _x25 _x29 _x39 _x37
  have h8 : p true 0 2 := Classical.byContradiction (fun t => c2 h h7 t)
  have h9 : ¬ p true 1 6 := fun t => c207 h h1 h8 _x33 _x37 h5 t
  have h10 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h9)
  have h11 : ¬ p true 4 5 := fun t => c20298 h t _x42 _x33 _x25 _x29 _x39 _x37
  have h12 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h11)
  have h13 : ¬ p false 0 4 := fun t => c560 h t h0 h2 h10 h6 h12
  have h14 : ¬ p false 3 6 := fun t => c18988 h t h6 h12 h4 h2
  have h15 : ¬ p false 0 5 := fun t => c18921 h h0 h4 h2 h12 t
  have h16 : ¬ p false 2 3 := fun t => c790 h h10 h2 t h4 h12 h6
  have h17 : ¬ p false 3 5 := fun t => c20299 h t h12 h10 h8 h0 h2 _x39 _x37
  have h18 : ¬ p true 2 5 := fun t => c20242 h t h8 h17 _x25 _x29 _x39 _x37
  have h19 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h18)
  have h20 : ¬ p false 0 6 := fun t => c18974 h h6 t h19 h2 h0
  have h21 : ¬ p false 3 4 := fun t => c802 h h10 h2 t h4 h19 h6
  exact c962 h h7 h13 h15 h20 h16 h21 h17 h14
theorem c20301 (_x23 : p true 0 2) (_x33 : p true 2 3) (_x25 : p true 0 4) (_x29 : ¬ p true 1 3) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : p false 0 3 := Classical.byContradiction (fun t => c20296 h t _x25 _x29 _x39 _x37)
  have h3 : ¬ p true 2 4 := fun t => c20194 h t _x39 _x37
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h3)
  have h5 : p true 0 6 := Classical.byContradiction (fun t => c20241 h t _x29 _x39 _x37)
  have h6 : p true 5 6 := Classical.byContradiction (fun t => c20300 h t _x33 _x25 _x29 _x39 _x37)
  have h7 : ¬ p true 2 5 := fun t => c715 h h5 _x25 _x37 _x33 t h6
  have h8 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h7)
  have h9 : ¬ p false 0 4 := fun t => c112 h t h2 h1 h0 h8 h4
  have h10 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h11 : ¬ p true 1 6 := fun t => c207 h h5 _x23 _x33 _x37 h10 t
  have h12 : ¬ p true 4 5 := fun t => c623 h h5 _x23 _x33 _x37 t h6
  have h13 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h11)
  have h14 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h12)
  have h15 : ¬ p false 0 2 := fun t => c96 h h2 t h4 h14 h0 h1
  have h16 : ¬ p false 0 5 := fun t => c18921 h h2 h4 h1 h14 t
  have h17 : ¬ p false 3 5 := fun t => c20299 h t h14 h13 _x23 h2 h1 _x39 _x37
  have h18 : p true 0 5 := Classical.byContradiction (fun t => c5 h h16 t)
  have h19 : ¬ p true 0 1 := fun t => c517 h h18 t h10 _x37 _x39 h6
  have h20 : ¬ p true 2 6 := fun t => c717 h h18 _x25 _x37 _x33 t h6
  have h21 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h19)
  have h22 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h20)
  have h23 : ¬ p false 3 4 := fun t => c180 h h2 h21 h13 h22 h4 t
  have h24 : ¬ p false 2 3 := fun t => c66 h h2 h21 h0 h14 h4 t
  exact c14702 h h14 h15 h9 h23 h24 h0 h16 h21 h17 h22 h4 h1
theorem c20302 (_x38 : p true 3 5) (_x33 : p true 2 3) (_x25 : p true 0 4) (_x29 : ¬ p true 1 3) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : p false 0 3 := Classical.byContradiction (fun t => c20296 h t _x25 _x29 _x39 _x37)
  have h4 : ¬ p true 2 4 := fun t => c20194 h t _x39 _x37
  have h5 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h4)
  have h6 : ¬ p true 0 2 := fun t => c20301 h t _x33 _x25 _x29 _x39 _x37
  have h7 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h6)
  have h8 : ¬ p false 4 5 := fun t => c96 h h3 h7 h5 t h1 h2
  have h9 : p true 4 5 := Classical.byContradiction (fun t => c19 h h8 t)
  have h10 : p true 0 6 := Classical.byContradiction (fun t => c20241 h t _x29 _x39 _x37)
  have h11 : p true 5 6 := Classical.byContradiction (fun t => c20300 h t _x33 _x25 _x29 _x39 _x37)
  have h12 : ¬ p true 2 5 := fun t => c715 h h10 _x25 _x37 _x33 t h11
  have h13 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h12)
  have h14 : ¬ p false 0 6 := fun t => c20197 h h3 h6 h13 t h2 _x39 _x37
  have h15 : ¬ p false 0 4 := fun t => c112 h t h3 h2 h1 h13 h5
  have h16 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h17 : ¬ p true 0 1 := fun t => c515 h h10 t h16 _x37 _x38 h11
  have h18 : ¬ p true 2 6 := fun t => c725 h h10 _x25 h9 _x38 _x33 t
  have h19 : ¬ p true 4 6 := fun t => c2371 h h16 h10 _x38 _x39 h9 t h11
  have h20 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h17)
  have h21 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h18)
  have h22 : p true 1 6 := Classical.byContradiction (fun t => c1198 h h17 _x29 h0 t h6 h4 h12 h18)
  have h23 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h19)
  have h24 : ¬ p false 3 4 := fun t => c60 h h3 h20 h1 h13 h5 t
  have h25 : ¬ p false 3 6 := fun t => c19027 h h23 t h20 h3 h5
  have h26 : ¬ p true 0 5 := fun t => c593 h t _x25 h16 h22 _x39 _x38
  have h27 : ¬ p false 1 6 := fun t => c216 h h3 h7 h5 h23 t h2
  have h28 : ¬ p false 1 4 := fun t => c224 h h3 h7 h21 h23 t h2
  have h29 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h26)
  exact c18910 h h28 h29 h25 h15 h3 h24 h27 h14 h8 h2
theorem c20303 (_x33 : p true 2 3) (_x25 : p true 0 4) (_x29 : ¬ p true 1 3) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 0 3 := Classical.byContradiction (fun t => c20296 h t _x25 _x29 _x39 _x37)
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c20241 h t _x29 _x39 _x37)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : ¬ p true 2 4 := fun t => c20194 h t _x39 _x37
  have h5 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h4)
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h7 : p true 5 6 := Classical.byContradiction (fun t => c20300 h t _x33 _x25 _x29 _x39 _x37)
  have h8 : ¬ p true 2 5 := fun t => c715 h h2 _x25 _x37 _x33 t h7
  have h9 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h8)
  have h10 : ¬ p false 0 4 := fun t => c112 h t h1 h3 h0 h9 h5
  have h11 : ¬ p true 0 2 := fun t => c20301 h t _x33 _x25 _x29 _x39 _x37
  have h12 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h11)
  have h13 : ¬ p false 0 6 := fun t => c20197 h h1 h11 h9 t h3 _x39 _x37
  have h14 : ¬ p false 4 5 := fun t => c96 h h1 h12 h5 t h0 h3
  have h15 : ¬ p false 5 6 := fun t => c20297 h h12 t _x33 _x25 _x29 _x39 _x37
  have h16 : p true 4 5 := Classical.byContradiction (fun t => c19 h h14 t)
  have h17 : ¬ p true 3 5 := fun t => c20302 h t _x33 _x25 _x29 _x39 _x37
  have h18 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h17)
  have h19 : ¬ p false 0 1 := fun t => c19999 h h15 h1 h12 h18 t h3 h10 h14 h9
  have h20 : ¬ p false 1 4 := fun t => c92 h h1 h12 h5 t h0 h18
  have h21 : p true 0 1 := Classical.byContradiction (fun t => c1 h h19 t)
  have h22 : p false 2 6 := Classical.byContradiction (fun t => c17382 h h16 h12 t h13 h3 h19)
  have h23 : ¬ p true 0 5 := fun t => c517 h t h21 h6 _x37 _x39 h7
  have h24 : ¬ p false 1 6 := fun t => c340 h h1 h12 h22 t h0 h18
  have h25 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h23)
  have h26 : ¬ p false 3 4 := fun t => c18922 h h0 t h5 h1 h25
  have h27 : ¬ p false 3 6 := fun t => c18923 h h0 t h1 h25 h22
  exact c18910 h h20 h25 h27 h10 h1 h26 h24 h13 h14 h3
theorem c20304 (_x14 : p false 2 5) (_x15 : ¬ p false 2 6) (_x5 : p false 0 5) (_x23 : ¬ p true 0 2) (_x12 : p false 2 3) (_x3 : p false 0 3) (_x8 : p false 1 3) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 2 4 := fun t => c20194 h t _x39 _x37
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h1)
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h4 : ¬ p false 4 5 := fun t => c96 h _x3 h3 h2 t h0 _x8
  have h5 : p true 4 5 := Classical.byContradiction (fun t => c19 h h4 t)
  have h6 : ¬ p false 0 1 := fun t => c18896 h h0 _x5 _x3 h3 _x8 _x14 _x12 t
  have h7 : ¬ p false 0 6 := fun t => c20197 h _x3 _x23 _x14 t _x8 _x39 _x37
  exact c17382 h h5 h3 _x15 h7 _x8 h6
theorem c20305 (_x5 : p false 0 5) (_x11 : ¬ p false 1 6) (_x17 : p false 3 5) (_x23 : ¬ p true 0 2) (_x25 : p true 0 4) (_x29 : ¬ p true 1 3) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 2 4 := fun t => c20194 h t _x39 _x37
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h1)
  have h3 : p false 0 3 := Classical.byContradiction (fun t => c20296 h t _x25 _x29 _x39 _x37)
  have h4 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h5 : ¬ p false 1 4 := fun t => c92 h h3 h4 h2 t h0 _x17
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h7 : ¬ p false 4 5 := fun t => c96 h h3 h4 h2 t h0 h6
  have h8 : p true 4 5 := Classical.byContradiction (fun t => c19 h h7 t)
  have h9 : ¬ p false 0 4 := fun t => c18026 h t h3 h4 h6
  have h10 : ¬ p true 2 3 := fun t => c20303 h t _x25 _x29 _x39 _x37
  have h11 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h10)
  have h12 : p true 0 6 := Classical.byContradiction (fun t => c20241 h t _x29 _x39 _x37)
  have h13 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h14 : ¬ p false 3 4 := fun t => c18922 h h0 t h2 h3 _x5
  have h15 : ¬ p false 2 6 := fun t => c20028 h t h3 _x5 h4 _x17 h11 h6 h9 h7
  have h16 : p true 2 6 := Classical.byContradiction (fun t => c15 h h15 t)
  have h17 : ¬ p false 2 5 := fun t => c20304 h t h15 _x5 _x23 h11 h3 h6 _x39 _x37
  have h18 : p true 2 5 := Classical.byContradiction (fun t => c14 h h17 t)
  have h19 : ¬ p true 0 1 := fun t => c399 h h12 t h13 h8 h18 h16
  have h20 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h19)
  have h21 : ¬ p false 0 6 := fun t => c20189 h h6 h11 _x17 h9 h15 h4 h20 t h13 _x37
  have h22 : ¬ p false 5 6 := fun t => c20001 h h2 h11 _x11 t _x5 h15 h4 _x17 h20 h6 h9 h7
  exact c1825 h h9 h5 h14 h7 h21 _x11 h15 h22
theorem c20306 (_x11 : ¬ p false 1 6) (_x17 : p false 3 5) (_x23 : ¬ p true 0 2) (_x25 : p true 0 4) (_x29 : ¬ p true 1 3) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 2 4 := fun t => c20194 h t _x39 _x37
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h1)
  have h3 : p false 0 3 := Classical.byContradiction (fun t => c20296 h t _x25 _x29 _x39 _x37)
  have h4 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h5 : ¬ p false 1 4 := fun t => c92 h h3 h4 h2 t h0 _x17
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h7 : ¬ p false 4 5 := fun t => c96 h h3 h4 h2 t h0 h6
  have h8 : p true 4 5 := Classical.byContradiction (fun t => c19 h h7 t)
  have h9 : ¬ p false 0 4 := fun t => c18026 h t h3 h4 h6
  have h10 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h11 : ¬ p false 0 5 := fun t => c20305 h t _x11 _x17 _x23 _x25 _x29 _x39 _x37
  have h12 : p true 0 5 := Classical.byContradiction (fun t => c5 h h11 t)
  have h13 : ¬ p true 0 1 := fun t => c539 h h12 t h10 _x39 _x37 h8
  have h14 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h13)
  have h15 : ¬ p false 3 4 := fun t => c64 h h4 h14 h0 _x17 t h2
  have h16 : ¬ p false 2 5 := fun t => c20000 h h3 h4 t _x17 h14 h6 h9 h7
  have h17 : ¬ p true 2 6 := fun t => c19756 h h11 _x17 h16 _x29 h1 t _x39 _x37
  have h18 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h17)
  have h19 : ¬ p false 5 6 := fun t => c344 h h3 h4 h18 t h0 h6
  have h20 : ¬ p false 0 6 := fun t => c18043 h _x17 t h5 h15 h3 h16 h4 h6 h18
  have h21 : ¬ p false 3 6 := fun t => c292 h h4 h14 h0 _x17 t h18
  exact c1824 h h9 h5 h15 h7 h20 _x11 h21 h19
theorem c20307 (_x17 : p false 3 5) (_x23 : ¬ p true 0 2) (_x25 : p true 0 4) (_x29 : ¬ p true 1 3) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : p false 0 3 := Classical.byContradiction (fun t => c20296 h t _x25 _x29 _x39 _x37)
  have h3 : ¬ p true 2 4 := fun t => c20194 h t _x39 _x37
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h3)
  have h5 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h6 : ¬ p false 4 5 := fun t => c96 h h2 h5 h4 t h0 h1
  have h7 : p true 4 5 := Classical.byContradiction (fun t => c19 h h6 t)
  have h8 : ¬ p false 0 4 := fun t => c18026 h t h2 h5 h1
  have h9 : ¬ p true 2 3 := fun t => c20303 h t _x25 _x29 _x39 _x37
  have h10 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h9)
  have h11 : ¬ p false 1 4 := fun t => c92 h h2 h5 h4 t h0 _x17
  have h12 : p false 1 6 := Classical.byContradiction (fun t => c20306 h t _x17 _x23 _x25 _x29 _x39 _x37)
  have h13 : ¬ p false 0 6 := fun t => c326 h t h5 h10 _x17 h0 h12
  have h14 : ¬ p false 5 6 := fun t => c18983 h h2 _x17 h12 t h5
  have h15 : ¬ p false 2 6 := fun t => c340 h h2 h5 t h12 h0 _x17
  have h16 : p false 0 1 := Classical.byContradiction (fun t => c17382 h h7 h5 h15 h13 h1 t)
  have h17 : p true 2 6 := Classical.byContradiction (fun t => c15 h h15 t)
  have h18 : ¬ p false 3 4 := fun t => c64 h h5 h16 h0 _x17 t h4
  have h19 : ¬ p false 2 5 := fun t => c20000 h h2 h5 t _x17 h16 h1 h8 h6
  have h20 : p false 3 6 := Classical.byContradiction (fun t => c1823 h h8 h11 h18 h6 h13 h15 t h14)
  have h21 : p false 0 5 := Classical.byContradiction (fun t => c19756 h t _x17 h19 _x29 h3 h17 _x39 _x37)
  exact c328 h h21 h5 h10 h20 h12 h0
theorem c20308 (_x5 : p false 0 5) (_x1 : p false 0 1) (_x38 : p true 3 5) (_x2 : p false 0 2) (_x12 : p false 2 3) (_x3 : p false 0 3) (_x25 : p true 0 4) (_x8 : p false 1 3) (_x13 : p false 2 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 0 4 := fun t => c18026 h t _x3 _x2 _x8
  have h2 : ¬ p false 4 5 := fun t => c96 h _x3 _x2 _x13 t h0 _x8
  have h3 : ¬ p false 3 4 := fun t => c18922 h h0 t _x13 _x3 _x5
  have h4 : ¬ p false 1 4 := fun t => c118 h _x5 _x3 _x12 _x13 t h0
  have h5 : ¬ p false 2 5 := fun t => c18896 h h0 _x5 _x3 _x2 _x8 t _x12 _x1
  have h6 : p false 2 6 := Classical.byContradiction (fun t => c18180 h t _x12 _x8 _x38 _x1 _x2 _x25 _x13 h5)
  have h7 : ¬ p false 5 6 := fun t => c344 h _x3 _x2 h6 t h0 _x8
  have h8 : ¬ p false 0 6 := fun t => c372 h t _x5 h0 _x8 _x12 h6
  have h9 : ¬ p false 1 6 := fun t => c360 h _x5 _x3 _x12 h6 t h0
  have h10 : ¬ p false 3 6 := fun t => c18923 h h0 t _x3 _x5 h6
  exact c1824 h h1 h4 h3 h2 h8 h9 h10 h7
theorem c20309 (_x23 : ¬ p true 0 2) (_x25 : p true 0 4) (_x29 : ¬ p true 1 3) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 1 5 := fun t => c19482 h t
  have h2 : ¬ p true 2 3 := fun t => c20303 h t _x25 _x29 _x39 _x37
  have h3 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h2)
  have h4 : p false 0 3 := Classical.byContradiction (fun t => c20296 h t _x25 _x29 _x39 _x37)
  have h5 : p true 0 6 := Classical.byContradiction (fun t => c20241 h t _x29 _x39 _x37)
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h7 : ¬ p true 2 4 := fun t => c20194 h t _x39 _x37
  have h8 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h7)
  have h9 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h10 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h11 : ¬ p false 4 5 := fun t => c96 h h4 h10 h8 t h0 h6
  have h12 : p true 4 5 := Classical.byContradiction (fun t => c19 h h11 t)
  have h13 : ¬ p false 3 5 := fun t => c20307 h t _x23 _x25 _x29 _x39 _x37
  have h14 : p true 3 5 := Classical.byContradiction (fun t => c17 h h13 t)
  have h15 : ¬ p true 0 1 := fun t => c519 h h5 t h9 h12 h14 _x39
  have h16 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h15)
  have h17 : ¬ p false 0 5 := fun t => c20308 h t h16 h14 h10 h3 h4 _x25 h6 h8
  have h18 : p true 0 5 := Classical.byContradiction (fun t => c5 h h17 t)
  have h19 : ¬ p true 1 6 := fun t => c617 h h5 h18 h14 _x37 h9 t
  have h20 : p true 2 5 := Classical.byContradiction (fun t => c1201 h h15 _x29 h1 h19 _x23 h2 h7 t)
  have h21 : p true 2 6 := Classical.byContradiction (fun t => c1200 h h15 _x29 h1 h19 _x23 h2 h7 t)
  exact c719 h h5 _x25 _x37 h14 h20 h21
theorem c20310 (_x40 : p true 4 5) (_x35 : ¬ p true 2 5) (_x38 : p true 3 5) (_x23 : p true 0 2) (_x33 : ¬ p true 2 3) (_x25 : p true 0 4) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x34 : ¬ p true 2 4) (_x30 : p true 1 4) (_x39 : p true 3 6) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : ¬ p true 0 1 := fun t => c519 h _x27 t _x30 _x40 _x38 _x39
  have h3 : ¬ p true 2 6 := fun t => c661 h _x25 _x23 t _x39 _x38 _x40
  have h4 : p true 1 6 := Classical.byContradiction (fun t => c1197 h h2 _x29 h0 t _x33 _x34 _x35 h3)
  have h5 : ¬ p true 0 5 := fun t => c593 h t _x25 _x30 h4 _x39 _x38
  have h6 : ¬ p true 0 3 := fun t => c575 h _x27 t _x38 _x40 _x30 h4
  exact c13161 h h1 h2 _x35 h5 _x30 _x39 _x34 h3 _x38 _x33 h6
end A5.SevenCert
